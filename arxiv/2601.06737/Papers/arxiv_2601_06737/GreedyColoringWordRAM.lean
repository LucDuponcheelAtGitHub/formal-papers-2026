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

public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2601_06737.GreedyColoring
import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM O(n² + m) Realizations of Welsh–Powell and DSatur

Implements **Algorithm 2 (Welsh–Powell)** and **Algorithm 3 (DSatur)** (`main.tex:342-393`) as
uniform exact-basis Word-RAM programs (`Cslib.WordRAM.Program .exact R`) via
`Cslib.WordRAM.Realization`, operating on the compressed sparse row (CSR) adjacency-list
encoding `encodeSimpleGraphCSR G` of any `G : SimpleGraph (Fin n)`.

Both programs halt within `C * (n ^ 2 + G.edgeFinset.card + 1)` actual Word-RAM machine
instructions (`O(n² + m)`), writing the exact 1-indexed greedy coloring into memory at
`gcColBase n (2 * G.edgeFinset.card) + v.val`.
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.Algorithms.WordRAM.EdmondsKarp (fillRange fillRange_realizes fillRange_spec
  memoryCost_fillRange_le validHistory_fillRange)
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### CSR Input Encoding for `SimpleGraph (Fin n)` -/

section GraphCSR

/-- Sorted neighbor list of vertex `u` in `G : SimpleGraph (Fin n)`. -/
@[expose]
def graphAdjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    List (Fin n) :=
  (List.finRange n).filter fun v => decide (G.Adj u v)

theorem graphAdjList_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (graphAdjList G u).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_graphAdjList_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    v ∈ graphAdjList G u ↔ G.Adj u v := by
  simp [graphAdjList]

theorem length_graphAdjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (graphAdjList G u).length = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (graphAdjList_nodup G u)]
  congr 1
  ext v
  simp [mem_graphAdjList_iff]

/-- CSR prefix offset `∑_{i < k} deg(i)` for `G : SimpleGraph (Fin n)`. -/
@[expose]
def graphOffset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (((List.finRange n).take k).map fun u => (graphAdjList G u).length).sum

theorem graphOffset_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphOffset G 0 = 0 := by
  simp [graphOffset]

theorem graphOffset_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u : ℕ}
    (hu : u < n) :
    graphOffset G (u + 1) = graphOffset G u + G.degree ⟨u, hu⟩ := by
  have hl : u < (List.finRange n).length := by simpa using hu
  simp [graphOffset, List.take_add_one, List.getElem?_eq_getElem hl, length_graphAdjList]

theorem graphOffset_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {a b : ℕ}
    (hab : a ≤ b) :
    graphOffset G a ≤ graphOffset G b :=
  ((List.take_sublist_take_left hab).map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem graphOffset_n {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphOffset G n = 2 * G.edgeFinset.card := by
  rw [graphOffset, List.take_of_length_le (by simp)]
  simp only [length_graphAdjList, ← Fin.sum_univ_def]
  exact G.sum_degrees_eq_twice_card_edges

theorem graphOffset_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    graphOffset G k ≤ 2 * G.edgeFinset.card := by
  rw [← graphOffset_n G]
  by_cases hk : k ≤ n
  · exact graphOffset_mono G hk
  · rw [graphOffset, List.take_of_length_le (by simp; omega),
      graphOffset, List.take_of_length_le (by simp)]

/-- Flattened adjacency array of `G : SimpleGraph (Fin n)` of length `2 * |E|`. -/
@[expose]
def graphFlatAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  (List.finRange n).flatMap fun u => (graphAdjList G u).map Fin.val

theorem graphFlatAdj_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphFlatAdj G = (List.finRange n).flatMap fun u => (graphAdjList G u).map Fin.val := rfl

theorem length_graphFlatAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphFlatAdj G).length = 2 * G.edgeFinset.card := by
  rw [← graphOffset_n G, graphOffset, List.take_of_length_le (by simp)]
  simp [graphFlatAdj, List.length_flatMap]

private theorem graphFlatAdj_eq_append {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) :
    graphFlatAdj G =
      ((List.finRange n).take u.val).flatMap (fun i => (graphAdjList G i).map Fin.val) ++
        ((graphAdjList G u).map Fin.val ++
          ((List.finRange n).drop (u.val + 1)).flatMap
            (fun i => (graphAdjList G i).map Fin.val)) := by
  have hu : u.val < (List.finRange n).length := by simp
  conv_lhs =>
    rw [graphFlatAdj, ← List.take_append_drop u.val (List.finRange n),
      List.drop_eq_getElem_cons hu]
  simp [List.flatMap_append]

private theorem length_take_graphFlatAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) :
    (((List.finRange n).take k).flatMap (fun i => (graphAdjList G i).map Fin.val)).length =
      graphOffset G k := by
  simp [graphOffset, List.length_flatMap]

theorem graphOffset_add_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n)
    {i : ℕ} (hi : i < (graphAdjList G u).length) :
    graphOffset G u.val + i < 2 * G.edgeFinset.card := by
  rw [← length_graphFlatAdj G, graphFlatAdj_eq_append G u, List.length_append, List.length_append,
    length_take_graphFlatAdj]
  simp only [List.length_map]
  omega

theorem graphFlatAdj_getElem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n)
    {i : ℕ} (hi : i < (graphAdjList G u).length) :
    (graphFlatAdj G)[graphOffset G u.val + i]'(by
      rw [length_graphFlatAdj G]; exact graphOffset_add_lt G u hi) =
      ((graphAdjList G u)[i]'hi).val := by
  simp only [graphFlatAdj_eq_append G u, ← length_take_graphFlatAdj G u.val,
    List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by simp [hi]), List.getElem_map]

/-- Standard CSR word encoding `[n, 2 * m, off 0, …, off n] ++ flatAdj` of length `n + 2m + 3`. -/
@[expose]
def encodeSimpleGraphCSR {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  n :: (2 * G.edgeFinset.card) :: (List.range (n + 1)).map (graphOffset G) ++ graphFlatAdj G

theorem encodeSimpleGraphCSR_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    encodeSimpleGraphCSR G =
      n :: (2 * G.edgeFinset.card) :: (List.range (n + 1)).map (graphOffset G) ++ graphFlatAdj G :=
  rfl

theorem length_encodeSimpleGraphCSR {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (encodeSimpleGraphCSR G).length = n + 2 * G.edgeFinset.card + 3 := by
  simp only [encodeSimpleGraphCSR, List.cons_append, List.length_cons, List.length_append,
    List.length_map, List.length_range, length_graphFlatAdj]
  omega

/-- Base memory address of the CSR vertex offset array (`n + 1` entries). -/
abbrev gcOffBase : ℕ := 3
/-- Base memory address of the flat CSR adjacency array (`2m` entries). -/
abbrev gcAdjBase (n : ℕ) : ℕ := n + 4
/-- Base memory address of the output vertex color array (`n` entries). -/
abbrev gcColBase (n m2 : ℕ) : ℕ := n + m2 + 4
/-- Base memory address of the stamped `used`-color array (`n + 1` entries). -/
abbrev gcUsedBase (n m2 : ℕ) : ℕ := gcColBase n m2 + n
/-- Base memory address of the Welsh–Powell vertex ordering array (`n` entries). -/
abbrev wpOrderBase (n m2 : ℕ) : ℕ := gcUsedBase n m2 + (n + 1)
/-- Scratch allocation size required by the Welsh–Powell Word-RAM program. -/
abbrev wpScratch (n : ℕ) : ℕ := 3 * n + 1
/-- Base memory address of the DSatur vertex saturation-degree array (`n` entries). -/
abbrev dsSatBase (n m2 : ℕ) : ℕ := gcUsedBase n m2 + (n + 1)
/-- Base memory address of the DSatur `n × (n + 1)` seen-neighbor-color table. -/
abbrev dsHasColBase (n m2 : ℕ) : ℕ := dsSatBase n m2 + n
/-- Scratch allocation size required by the DSatur Word-RAM program. -/
abbrev dsScratch (n : ℕ) : ℕ := 3 * n + 1 + n * (n + 1)

theorem gcColBase_def (n m2 : ℕ) : gcColBase n m2 = n + m2 + 4 := rfl

theorem wpScratch_def (n : ℕ) : wpScratch n = 3 * n + 1 := rfl

/-- Total workspace envelope `n² + 5n + m2 + 5`. -/
abbrev gcWorkspace2 (n m2 : ℕ) : ℕ := n * n + 5 * n + m2 + 5

/-- Sufficient word-value bound `n² + 5n + 2m + 6` for Word-RAM greedy coloring. -/
@[expose] def greedyColoringWordBound (n m : ℕ) : ℕ := n * n + 5 * n + 2 * m + 6

theorem gcInit_mem_off {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u : ℕ}
    (hu : u ≤ n) :
    (Memory.State.init (encodeSimpleGraphCSR G)).mem (gcOffBase + u) = graphOffset G u := by
  have henc : encodeSimpleGraphCSR G =
      [n, 2 * G.edgeFinset.card] ++
        ((List.range (n + 1)).map (graphOffset G) ++ graphFlatAdj G) := by
    simp [encodeSimpleGraphCSR]
  have hlt : u < ((List.range (n + 1)).map (graphOffset G)).length := by simp; omega
  change (if gcOffBase + u = 0 then (encodeSimpleGraphCSR G).length
    else (encodeSimpleGraphCSR G).getD (gcOffBase + u - 1) 0) = graphOffset G u
  rw [ite_eq_right (by dsimp [gcOffBase]; omega), henc]
  have hsub : gcOffBase + u - 1 = u + 2 := by dsimp [gcOffBase]; omega
  rw [hsub]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem_map, hu]

theorem gcInit_mem_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n)
    {i : ℕ} (hi : i < (graphAdjList G u).length) :
    (Memory.State.init (encodeSimpleGraphCSR G)).mem
        (gcAdjBase n + (graphOffset G u.val + i)) =
      ((graphAdjList G u)[i]'hi).val := by
  let pre := [n, 2 * G.edgeFinset.card] ++ (List.range (n + 1)).map (graphOffset G)
  have henc : encodeSimpleGraphCSR G = pre ++ graphFlatAdj G := by
    simp [pre, encodeSimpleGraphCSR]
  have hpre : pre.length = n + 3 := by simp [pre]
  have hlt : graphOffset G u.val + i < (graphFlatAdj G).length := by
    rw [length_graphFlatAdj G]; exact graphOffset_add_lt G u hi
  change (if gcAdjBase n + (graphOffset G u.val + i) = 0 then (encodeSimpleGraphCSR G).length
    else (encodeSimpleGraphCSR G).getD (gcAdjBase n + (graphOffset G u.val + i) - 1) 0) = _
  rw [ite_eq_right (by dsimp [gcAdjBase]; omega), henc]
  have hsub : gcAdjBase n + (graphOffset G u.val + i) - 1 =
      pre.length + (graphOffset G u.val + i) := by
    dsimp [gcAdjBase]; omega
  rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact graphFlatAdj_getElem G u hi

theorem inputFits_encodeSimpleGraphCSR {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hw : Fits w (greedyColoringWordBound n G.edgeFinset.card)) :
    InputFits w (encodeSimpleGraphCSR G) := by
  refine ⟨hw.of_le (by
    rw [length_encodeSimpleGraphCSR G]; dsimp [greedyColoringWordBound]; omega), fun x hx => ?_⟩
  simp only [encodeSimpleGraphCSR, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range] at hx
  rcases hx with rfl | rfl | ⟨u, _, rfl⟩ | hx
  · exact hw.of_le (by dsimp [greedyColoringWordBound]; omega)
  · exact hw.of_le (by dsimp [greedyColoringWordBound]; omega)
  · have := graphOffset_le G u
    exact hw.of_le (by dsimp [greedyColoringWordBound]; omega)
  · simp only [graphFlatAdj, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hx
    obtain ⟨_, v, _, rfl⟩ := hx
    have := v.isLt
    exact hw.of_le (by dsimp [greedyColoringWordBound]; omega)

end GraphCSR

/-! ### Shared Neighbor-Color Scan and Mex Subroutines -/

section SharedProgs

local macro "gc_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [greedyColoringWordBound, gcWorkspace2, dsScratch, dsHasColBase,
    dsSatBase, wpScratch, wpOrderBase, gcUsedBase, gcColBase, gcAdjBase, gcOffBase] at *
  first | omega | nlinarith))

/-- Stamps the color of CSR neighbor `idx` into `gcUsedBase` if that neighbor is already colored. -/
@[expose]
def gcMarkStep (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let n := d.1.1.1
  let m2 := d.1.1.2
  let stamp := d.1.2
  let idx := d.2
  let u ← Memory.read (gcAdjBase n + idx)
  let cu ← Memory.read (gcColBase n m2 + u)
  if cu ≠ 0 then
    Memory.write (gcUsedBase n m2 + cu) stamp
    pure (idx + 1)
  else
    pure (idx + 1)

/-- Scans candidate colors `1, 2, ...` in `gcUsedBase` for the smallest color lacking `stamp`. -/
@[expose]
def gcMexStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1.1
  let m2 := d.1.1.2
  let stamp := d.1.2
  let cand := d.2.1
  let ans := d.2.2
  let _ ← Memory.read 0
  if ans = 0 then
    let u ← Memory.read (gcUsedBase n m2 + cand)
    if u = stamp ∧ cand < n then pure (cand + 1, 0) else pure (cand, cand)
  else
    pure (cand, ans)

theorem gcMarkStep_def (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    gcMarkStep d = (do
      let u ← Memory.read (gcAdjBase d.1.1.1 + d.2)
      let cu ← Memory.read (gcColBase d.1.1.1 d.1.1.2 + u)
      if cu ≠ 0 then
        Memory.write (gcUsedBase d.1.1.1 d.1.1.2 + cu) d.1.2
        pure (d.2 + 1)
      else pure (d.2 + 1)) := rfl

theorem gcMexStep_def (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) :
    gcMexStep d = (do
      let _ ← Memory.read 0
      if d.2.2 = 0 then
        let u ← Memory.read (gcUsedBase d.1.1.1 d.1.1.2 + d.2.1)
        if u = d.1.2 ∧ d.2.1 < d.1.1.1 then pure (d.2.1 + 1, 0) else pure (d.2.1, d.2.1)
      else pure (d.2.1, d.2.2)) := rfl

theorem gcMarkStep_realizes :
    Realizes .exact gcMarkStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => Fits w (gcWorkspace2 d.1.1.1 d.1.1.2) ∧
        d.2 < d.1.1.2 ∧
        d.1.2 ≤ d.1.1.1 ∧
        s.mem (gcAdjBase d.1.1.1 + d.2) < d.1.1.1 ∧
        s.mem (gcColBase d.1.1.1 d.1.1.2 + s.mem (gcAdjBase d.1.1.1 + d.2)) ≤ d.1.1.1)
      (fun _ _ => 0) := by
  unfold gcMarkStep
  realize
  all_goals
    obtain ⟨hw, hidx, hst, hu, hcu⟩ := h
    apply hw.of_le; gc_omega

theorem gcMexStep_realizes :
    Realizes .exact gcMexStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (gcWorkspace2 d.1.1.1 d.1.1.2) ∧
        d.2.1 ≤ d.1.1.1 ∧ d.2.2 ≤ d.1.1.1)
      (fun _ _ => 0) := by
  unfold gcMexStep
  realize
  all_goals
    obtain ⟨hw, hc, ha⟩ := h
    apply hw.of_le; gc_omega

theorem clientResult_gcMarkStep (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (gcMarkStep d) = d.2 + 1 := by
  unfold gcMarkStep
  rw [clientResult_bind_read, clientResult_bind_read]
  split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]

theorem memoryCost_gcMarkStep_le (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (gcMarkStep d) s ≤ 3 := by
  unfold gcMarkStep
  refine (memoryCost_read_bind_le (k := 2) fun _ _ =>
    (memoryCost_read_bind_le (k := 1) fun _ _ =>
      memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => by simp) (by simp)).trans
    (by omega)).trans (by omega)

theorem memoryCost_gcMexStep_le (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (gcMexStep d) s ≤ 2 := by
  unfold gcMexStep
  refine (memoryCost_read_bind_le (k := 1) fun _ _ =>
    memoryCost_ite_le
      ((memoryCost_read_bind_le (k := 0) fun _ _ =>
        memoryCost_ite_le (by simp) (by simp)).trans (by omega))
      (by simp)).trans (by omega)

theorem preservesAt_gcMarkStep {a : ℕ} (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State)
    (ha : a < gcUsedBase d.1.1.1 d.1.1.2 ∨ gcUsedBase d.1.1.1 d.1.1.2 + (d.1.1.1 + 1) ≤ a)
    (hcu : s.mem (gcColBase d.1.1.1 d.1.1.2 + s.mem (gcAdjBase d.1.1.1 + d.2)) ≤ d.1.1.1) :
    ((Memory.spec 0).clientState s (gcMarkStep d)).mem a = s.mem a := by
  unfold gcMarkStep
  rw [clientState_bind_read, clientState_bind_read]
  split_ifs with hne
  · rw [clientState_bind_write, clientState_pure]
    exact Function.update_of_ne (by gc_omega) _ _
  · rfl

theorem gcMexStep_state (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (gcMexStep d) = s := by
  unfold gcMexStep
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read]
    split_ifs <;> rfl
  · rfl

end SharedProgs

/-! ### Algorithm 2: Welsh–Powell Word-RAM Program (`O(n² + m)`) -/

section WelshPowellWordRAM

local macro "wp_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [greedyColoringWordBound, gcWorkspace2, wpScratch, wpOrderBase,
    gcUsedBase, gcColBase, gcAdjBase, gcOffBase] at *
  first | omega | nlinarith))

/-- Initializes entry `i` of `wpOrderBase` to vertex `i`. -/
@[expose]
def wpInitOrderStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  Memory.write (wpOrderBase d.1.1 d.1.2 + d.2) d.2
  pure (d.2 + 1)

/-- One comparison-and-shift step of degree-descending insertion sort on `wpOrderBase`. -/
@[expose]
def wpShiftStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1.1
  let m2 := d.1.1.2
  let key := d.1.2
  let done := d.2.1
  let j := d.2.2
  let _ ← Memory.read 0
  if done = 0 ∧ 0 < j then
    let prev ← Memory.read (wpOrderBase n m2 + (j - 1))
    let k0 ← Memory.read (gcOffBase + key)
    let k1 ← Memory.read (gcOffBase + key + 1)
    let p0 ← Memory.read (gcOffBase + prev)
    let p1 ← Memory.read (gcOffBase + prev + 1)
    if p1 - p0 < k1 - k0 then
      Memory.write (wpOrderBase n m2 + j) prev
      pure (0, j - 1)
    else
      pure (1, j)
  else
    pure (done, j)

/-- Outer insertion-sort pass inserting element `i` into the sorted prefix of `wpOrderBase`. -/
@[expose]
def wpInsertOuter (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let n := d.1.1
  let m2 := d.1.2
  let i := d.2
  let key ← Memory.read (wpOrderBase n m2 + i)
  let res ← iterate wpShiftStep ((n, m2), key) i (0, i)
  Memory.write (wpOrderBase n m2 + res.2) key
  pure (i + 1)

/-- Colors the `i`-th vertex in `wpOrderBase` using the smallest unused neighbor color. -/
@[expose]
def wpColorStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let n := d.1.1
  let m2 := d.1.2
  let i := d.2
  let v ← Memory.read (wpOrderBase n m2 + i)
  let start ← Memory.read (gcOffBase + v)
  let stop ← Memory.read (gcOffBase + v + 1)
  let _ ← iterate gcMarkStep ((n, m2), i + 1) (stop - start) start
  let mex ← iterate gcMexStep ((n, m2), i + 1) (stop - start + 1) (1, 0)
  Memory.write (gcColBase n m2 + v) mex.2
  pure (i + 1)

/-- Main Welsh–Powell subroutine sorting vertices by degree and greedily coloring them. -/
@[expose]
def wpMain (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := d.1
  let m2 := d.2
  let _ ← Memory.alloc (wpScratch n)
  fillRange ((gcColBase n m2, 0), n)
  fillRange ((gcUsedBase n m2, 0), n + 1)
  let _ ← iterate wpInitOrderStep (n, m2) n 0
  let _ ← iterate wpInsertOuter (n, m2) n 0
  let _ ← iterate wpColorStep (n, m2) n 0
  pure 0

/-- Top-level Welsh–Powell Word-RAM program reading `(n, 2m)` and invoking `wpMain`. -/
@[expose]
def wpProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let m2 ← Memory.read 2
  wpMain (n, m2)

theorem wpInitOrderStep_def (d : (ℕ × ℕ) × ℕ) :
    wpInitOrderStep d = (do
      Memory.write (wpOrderBase d.1.1 d.1.2 + d.2) d.2
      pure (d.2 + 1)) := rfl

theorem wpShiftStep_def (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) :
    wpShiftStep d = (do
      let _ ← Memory.read 0
      if d.2.1 = 0 ∧ 0 < d.2.2 then
        let prev ← Memory.read (wpOrderBase d.1.1.1 d.1.1.2 + (d.2.2 - 1))
        let k0 ← Memory.read (gcOffBase + d.1.2)
        let k1 ← Memory.read (gcOffBase + d.1.2 + 1)
        let p0 ← Memory.read (gcOffBase + prev)
        let p1 ← Memory.read (gcOffBase + prev + 1)
        if p1 - p0 < k1 - k0 then
          Memory.write (wpOrderBase d.1.1.1 d.1.1.2 + d.2.2) prev
          pure (0, d.2.2 - 1)
        else pure (1, d.2.2)
      else pure (d.2.1, d.2.2)) := rfl

theorem wpInsertOuter_def (d : (ℕ × ℕ) × ℕ) :
    wpInsertOuter d = (do
      let key ← Memory.read (wpOrderBase d.1.1 d.1.2 + d.2)
      let res ← iterate wpShiftStep ((d.1.1, d.1.2), key) d.2 (0, d.2)
      Memory.write (wpOrderBase d.1.1 d.1.2 + res.2) key
      pure (d.2 + 1)) := rfl

theorem wpColorStep_def (d : (ℕ × ℕ) × ℕ) :
    wpColorStep d = (do
      let v ← Memory.read (wpOrderBase d.1.1 d.1.2 + d.2)
      let start ← Memory.read (gcOffBase + v)
      let stop ← Memory.read (gcOffBase + v + 1)
      let _ ← iterate gcMarkStep ((d.1.1, d.1.2), d.2 + 1) (stop - start) start
      let mex ← iterate gcMexStep ((d.1.1, d.1.2), d.2 + 1) (stop - start + 1) (1, 0)
      Memory.write (gcColBase d.1.1 d.1.2 + v) mex.2
      pure (d.2 + 1)) := rfl

theorem wpMain_def (d : ℕ × ℕ) :
    wpMain d = (do
      let _ ← Memory.alloc (wpScratch d.1)
      fillRange ((gcColBase d.1 d.2, 0), d.1)
      fillRange ((gcUsedBase d.1 d.2, 0), d.1 + 1)
      let _ ← iterate wpInitOrderStep (d.1, d.2) d.1 0
      let _ ← iterate wpInsertOuter (d.1, d.2) d.1 0
      let _ ← iterate wpColorStep (d.1, d.2) d.1 0
      pure 0) := rfl

theorem wpProg_def (u : Unit) :
    wpProg u = (do
      let n ← Memory.read 1
      let m2 ← Memory.read 2
      wpMain (n, m2)) := rfl

private theorem wpInitOrderStep_realizes :
    Realizes .exact wpInitOrderStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (gcWorkspace2 d.1.1 d.1.2) ∧ d.2 < d.1.1)
      (fun _ _ => 0) := by
  unfold wpInitOrderStep
  realize
  all_goals
    obtain ⟨hw, hi⟩ := h
    apply hw.of_le; wp_omega

private theorem wpShiftStep_realizes :
    Realizes .exact wpShiftStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => Fits w (gcWorkspace2 d.1.1.1 d.1.1.2) ∧
        d.1.2 < d.1.1.1 ∧
        d.2.2 ≤ d.1.1.1 ∧
        (0 < d.2.2 → s.mem (wpOrderBase d.1.1.1 d.1.1.2 + (d.2.2 - 1)) < d.1.1.1) ∧
        (∀ u < d.1.1.1, s.mem (gcOffBase + u) ≤ s.mem (gcOffBase + u + 1)))
      (fun _ _ => 0) := by
  unfold wpShiftStep
  realize
  all_goals
    obtain ⟨hw, hkey, hj, hprev, hmono⟩ := h
    try (exact hmono _ hkey)
    try (exact hmono _ (hprev ‹_›))
    try omega
  all_goals apply hw.of_le; wp_omega

theorem iterate_inv {δ σ : Type} (body : δ × σ → Memory.Prog σ) (d : δ)
    (P : σ → Memory.State → Prop)
    (hstep : ∀ a s, P a s →
      P ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a)))) :
    ∀ k a s, P a s →
      P ((Memory.spec 0).clientResult s (iterate body d k a))
        ((Memory.spec 0).clientState s (iterate body d k a))
  | 0, _, _, h => h
  | k + 1, a, s, h => by
    rw [iterate, clientResult_bind, clientState_bind]
    exact iterate_inv body d P hstep k _ _ (hstep a s h)

private theorem wpInsertOuter_realizes :
    Realizes .exact wpInsertOuter (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => Fits w (gcWorkspace2 d.1.1 d.1.2) ∧
        d.2 < d.1.1 ∧
        (∀ u ≤ d.2, s.mem (wpOrderBase d.1.1 d.1.2 + u) < d.1.1) ∧
        (∀ u < d.1.1, s.mem (gcOffBase + u) ≤ s.mem (gcOffBase + u + 1)))
      (fun _ _ => 0) := by
  unfold wpInsertOuter
  realize [wpShiftStep_realizes]
  all_goals
    obtain ⟨hw, hi, hord, hmono⟩ := h
    try (apply hw.of_le; wp_omega)
  · refine iterationSafe_of_stepInv _ _ w _ (fun _ p t =>
      p.2 ≤ d.2 ∧
        (∀ u ≤ d.2, t.mem (wpOrderBase d.1.1 d.1.2 + u) < d.1.1) ∧
        (∀ u < d.1.1, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1))) ?_
      ⟨le_rfl, hord, hmono⟩
    intro rem p t ⟨hp2, hord_t, hmono_t⟩
    dsimp only
    have hk_lt : s.mem (wpOrderBase d.1.1 d.1.2 + d.2) < d.1.1 := hord d.2 le_rfl
    refine ⟨⟨hw, hk_lt, by omega, fun hj => hord_t _ (by omega), hmono_t⟩, ?_⟩
    unfold wpShiftStep
    dsimp only
    rw [clientResult_bind_read, clientState_bind_read]
    split_ifs with hc1
    · rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read]
      split_ifs with hc2
      · rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
        dsimp only
        refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
        · by_cases hu_eq : u = p.2
          · subst hu_eq
            rw [Function.update_self]
            exact hord_t _ (by omega)
          · rw [Function.update_of_ne (by wp_omega)]
            exact hord_t u hu
        · rw [Function.update_of_ne (by wp_omega), Function.update_of_ne (by wp_omega)]
          exact hmono_t u hu
      · simp only [clientResult_pure]
        exact ⟨hp2, hord_t, hmono_t⟩
    · simp only [clientResult_pure]
      exact ⟨hp2, hord_t, hmono_t⟩
  · have hres_le : ((Memory.spec 0).clientResult s
        (iterate wpShiftStep ((d.1.1, d.1.2), s.mem (wpOrderBase d.1.1 d.1.2 + d.2)) d.2
          (0, d.2))).2 ≤ d.2 := by
      refine iterate_inv wpShiftStep ((d.1.1, d.1.2), s.mem (wpOrderBase d.1.1 d.1.2 + d.2))
        (fun p _ => p.2 ≤ d.2) (fun p t hp => ?_) d.2 (0, d.2) s le_rfl
      unfold wpShiftStep
      rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
          clientResult_bind_read, clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientResult_pure]; dsimp only; omega
        · rw [clientResult_pure]; exact hp
      · rw [clientResult_pure]; exact hp
    apply hw.of_le; wp_omega

private theorem wpColorStep_realizes :
    Realizes .exact wpColorStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => Fits w (gcWorkspace2 d.1.1 d.1.2) ∧
        d.2 < d.1.1 ∧
        s.mem (wpOrderBase d.1.1 d.1.2 + d.2) < d.1.1 ∧
        s.mem (gcOffBase + s.mem (wpOrderBase d.1.1 d.1.2 + d.2)) ≤
          s.mem (gcOffBase + s.mem (wpOrderBase d.1.1 d.1.2 + d.2) + 1) ∧
        s.mem (gcOffBase + s.mem (wpOrderBase d.1.1 d.1.2 + d.2) + 1) ≤ d.1.2 ∧
        (∀ idx < d.1.2, s.mem (gcAdjBase d.1.1 + idx) < d.1.1) ∧
        (∀ u < d.1.1, s.mem (gcColBase d.1.1 d.1.2 + u) ≤ d.1.1))
      (fun _ _ => 0) := by
  unfold wpColorStep
  realize [gcMarkStep_realizes, gcMexStep_realizes]
  all_goals
    obtain ⟨hw, hi, hv, hle_off, hstop_le, hadj, hcol⟩ := h
    try exact hle_off
    try (apply hw.of_le; wp_omega)
  · refine iterationSafe_of_stepInv _ _ w _ (fun rem idx t =>
      idx + rem ≤ s.mem (gcOffBase + s.mem (wpOrderBase d.1.1 d.1.2 + d.2) + 1) ∧
      (∀ idx' < d.1.2, t.mem (gcAdjBase d.1.1 + idx') < d.1.1) ∧
      (∀ u < d.1.1, t.mem (gcColBase d.1.1 d.1.2 + u) ≤ d.1.1)) ?_
      ⟨by omega, hadj, hcol⟩
    intro rem idx t ⟨hsum, hadj_t, hcol_t⟩
    dsimp only
    have hidx_lt : idx < d.1.2 := by omega
    have hu_lt := hadj_t idx hidx_lt
    refine ⟨⟨hw.of_le (by wp_omega), hw, hidx_lt, by omega, hu_lt, hcol_t _ hu_lt⟩, ?_⟩
    rw [clientResult_gcMarkStep]
    refine ⟨by omega, fun idx' hidx' => ?_, fun u hu => ?_⟩
    · rw [preservesAt_gcMarkStep _ t (Or.inl (by wp_omega)) (hcol_t _ hu_lt)]
      exact hadj_t idx' hidx'
    · rw [preservesAt_gcMarkStep _ t (Or.inl (by wp_omega)) (hcol_t _ hu_lt)]
      exact hcol_t u hu
  · refine iterationSafe_of_stepInv _ _ w _ (fun _ p _ =>
      p.1 ≤ d.1.1 ∧ p.2 ≤ d.1.1) ?_ ⟨by omega, by omega⟩
    intro rem p t ⟨hp1, hp2⟩
    dsimp only
    refine ⟨⟨hw.of_le (by wp_omega), hw, hp1, hp2⟩, ?_⟩
    unfold gcMexStep
    dsimp only
    rw [clientResult_bind_read]
    split_ifs with ha
    · rw [clientResult_bind_read]
      split_ifs with hlt <;> simp only [clientResult_pure]
      · exact ⟨by omega, by omega⟩
      · exact ⟨hp1, hp1⟩
    · simp only [clientResult_pure]; exact ⟨hp1, hp2⟩

theorem clientResult_wpInitOrderStep (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (wpInitOrderStep d) = d.2 + 1 := by
  unfold wpInitOrderStep
  rw [clientResult_bind_write, clientResult_pure]

theorem preservesAt_wpInitOrderStep {a : ℕ} (d : (ℕ × ℕ) × ℕ) (s : Memory.State)
    (ha : a ≠ wpOrderBase d.1.1 d.1.2 + d.2) :
    ((Memory.spec 0).clientState s (wpInitOrderStep d)).mem a = s.mem a := by
  unfold wpInitOrderStep
  rw [clientState_bind_write, clientState_pure]
  exact Function.update_of_ne ha _ _

theorem preservesAt_wpShiftStep {a : ℕ} (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State)
    (ha : a < wpOrderBase d.1.1.1 d.1.1.2 ∨ wpOrderBase d.1.1.1 d.1.1.2 + d.2.2 < a) :
    ((Memory.spec 0).clientState s (wpShiftStep d)).mem a = s.mem a := by
  unfold wpShiftStep
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, clientState_pure]
      exact Function.update_of_ne (by wp_omega) _ _
    · rfl
  · rfl

theorem clientResult_wpInsertOuter (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (wpInsertOuter d) = d.2 + 1 := by
  unfold wpInsertOuter
  rw [clientResult_bind_read, clientResult_bind, clientResult_bind_write, clientResult_pure]

theorem preservesAt_wpInsertOuter {a : ℕ} (d : (ℕ × ℕ) × ℕ) (s : Memory.State)
    (ha : a < wpOrderBase d.1.1 d.1.2 ∨ wpOrderBase d.1.1 d.1.2 + d.2 < a) :
    ((Memory.spec 0).clientState s (wpInsertOuter d)).mem a = s.mem a := by
  unfold wpInsertOuter
  rw [clientState_bind_read, clientState_bind, clientState_bind_write, clientState_pure]
  have hres_le : ((Memory.spec 0).clientResult s
      (iterate wpShiftStep ((d.1.1, d.1.2), s.mem (wpOrderBase d.1.1 d.1.2 + d.2)) d.2
        (0, d.2))).2 ≤ d.2 := by
    refine iterate_inv wpShiftStep ((d.1.1, d.1.2), s.mem (wpOrderBase d.1.1 d.1.2 + d.2))
      (fun p _ => p.2 ≤ d.2) (fun p t hp => ?_) d.2 (0, d.2) s le_rfl
    unfold wpShiftStep
    rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_write, clientResult_pure]; dsimp only; omega
      · rw [clientResult_pure]; exact hp
    · rw [clientResult_pure]; exact hp
  dsimp only
  rw [Function.update_of_ne (by omega)]
  refine (iterate_inv wpShiftStep ((d.1.1, d.1.2), s.mem (wpOrderBase d.1.1 d.1.2 + d.2))
    (fun p t => p.2 ≤ d.2 ∧ t.mem a = s.mem a) (fun p t ⟨hp, hm⟩ => ⟨?_, ?_⟩)
    d.2 (0, d.2) s ⟨le_rfl, rfl⟩).2
  · unfold wpShiftStep
    rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_write, clientResult_pure]; dsimp only; omega
      · rw [clientResult_pure]; exact hp
    · rw [clientResult_pure]; exact hp
  · rw [preservesAt_wpShiftStep _ t (by wp_omega), hm]

theorem clientResult_wpColorStep (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (wpColorStep d) = d.2 + 1 := by
  unfold wpColorStep
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
    clientResult_bind, clientResult_bind, clientResult_bind_write, clientResult_pure]

theorem preservesAt_wpColorStep {a : ℕ} (d : (ℕ × ℕ) × ℕ) (s : Memory.State)
    (ha_col : a < gcColBase d.1.1 d.1.2 ∨
      (gcColBase d.1.1 d.1.2 + d.1.1 ≤ a ∧ a < gcUsedBase d.1.1 d.1.2) ∨
      gcUsedBase d.1.1 d.1.2 + (d.1.1 + 1) ≤ a)
    (hv : s.mem (wpOrderBase d.1.1 d.1.2 + d.2) < d.1.1)
    (hle_off : s.mem (gcOffBase + s.mem (wpOrderBase d.1.1 d.1.2 + d.2)) ≤
      s.mem (gcOffBase + s.mem (wpOrderBase d.1.1 d.1.2 + d.2) + 1))
    (hstop : s.mem (gcOffBase + s.mem (wpOrderBase d.1.1 d.1.2 + d.2) + 1) ≤ d.1.2)
    (hadj : ∀ idx < d.1.2, s.mem (gcAdjBase d.1.1 + idx) < d.1.1)
    (hcol : ∀ u < d.1.1, s.mem (gcColBase d.1.1 d.1.2 + u) ≤ d.1.1) :
    ((Memory.spec 0).clientState s (wpColorStep d)).mem a = s.mem a := by
  unfold wpColorStep
  rw [clientState_bind_read, clientState_bind_read, clientState_bind_read, clientState_bind]
  set v := s.mem (wpOrderBase d.1.1 d.1.2 + d.2)
  set start := s.mem (gcOffBase + v)
  set stop := s.mem (gcOffBase + v + 1)
  have hmark :
      (∀ idx' < d.1.2, ((Memory.spec 0).clientState s
        (iterate gcMarkStep ((d.1.1, d.1.2), d.2 + 1) (stop - start) start)).mem
          (gcAdjBase d.1.1 + idx') < d.1.1) ∧
      (∀ u < d.1.1, ((Memory.spec 0).clientState s
        (iterate gcMarkStep ((d.1.1, d.1.2), d.2 + 1) (stop - start) start)).mem
          (gcColBase d.1.1 d.1.2 + u) ≤ d.1.1) ∧
      ((Memory.spec 0).clientState s
        (iterate gcMarkStep ((d.1.1, d.1.2), d.2 + 1) (stop - start) start)).mem a = s.mem a := by
    have hinv := iterate_invariant_of gcMarkStep ((d.1.1, d.1.2), d.2 + 1)
      (fun rem idx t => idx + rem ≤ stop ∧
        (∀ idx' < d.1.2, t.mem (gcAdjBase d.1.1 + idx') < d.1.1) ∧
        (∀ u < d.1.1, t.mem (gcColBase d.1.1 d.1.2 + u) ≤ d.1.1) ∧ t.mem a = s.mem a)
      (fun rem idx t ⟨hsum, hadjt, hct, hat⟩ => by
        have hidx_lt : idx < d.1.2 := by omega
        have hu_lt := hadjt idx hidx_lt
        rw [clientResult_gcMarkStep]
        refine ⟨by omega, fun idx' hidx' => ?_, fun u hu => ?_, ?_⟩
        · rw [preservesAt_gcMarkStep _ t (Or.inl (by wp_omega)) (hct _ hu_lt)]
          exact hadjt idx' hidx'
        · rw [preservesAt_gcMarkStep _ t (Or.inl (by wp_omega)) (hct _ hu_lt)]
          exact hct u hu
        · have hplace : a < gcUsedBase d.1.1 d.1.2 ∨
              gcUsedBase d.1.1 d.1.2 + (d.1.1 + 1) ≤ a := by
            rcases ha_col with h | ⟨h1, h2⟩ | h
            · exact Or.inl (by wp_omega)
            · exact Or.inl (by wp_omega)
            · exact Or.inr (by wp_omega)
          rw [preservesAt_gcMarkStep _ t hplace (hct _ hu_lt)]
          exact hat)
      (s := s) (n := stop - start) (a := start) ⟨by omega, hadj, hcol, rfl⟩
    exact hinv.2
  rw [clientState_bind, clientState_iterate_eq_of _ _ (fun _ t => gcMexStep_state _ t),
    clientState_bind_write, clientState_pure]
  dsimp only
  rw [Function.update_of_ne (by rcases ha_col with h | ⟨h1, h2⟩ | h <;> wp_omega)]
  exact hmark.2.2

theorem iterate_stepInv_mem_eq {δ σ : Type} (body : δ × σ → Memory.Prog σ) (d : δ)
    (a : ℕ) (hstep : ∀ x t, ((Memory.spec 0).clientState t (body (d, x))).mem a = t.mem a)
    (k : ℕ) (x : σ) (t : Memory.State) :
    ((Memory.spec 0).clientState t (iterate body d k x)).mem a = t.mem a :=
  iterate_inv body d (fun _ t' => t'.mem a = t.mem a)
    (fun y t' hy => (hstep y t').trans hy) k x t rfl

theorem off_le_of_mono {n m2 : ℕ} {t : Memory.State}
    (hmono : ∀ u < n, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1))
    (hdn : t.mem (gcOffBase + n) ≤ m2) :
    ∀ u ≤ n, t.mem (gcOffBase + u) ≤ m2 := by
  intro u hu
  have hk : ∀ k, k ≤ n → t.mem (gcOffBase + (n - k)) ≤ m2 := by
    intro k hk
    induction k with
    | zero => simpa using hdn
    | succ k ih =>
      have hlt : n - (k + 1) < n := by omega
      have hstep := hmono (n - (k + 1)) hlt
      rw [show gcOffBase + (n - (k + 1)) + 1 = gcOffBase + (n - k) by omega] at hstep
      exact hstep.trans (ih (by omega))
  simpa [Nat.sub_sub_self hu] using hk (n - u) (Nat.sub_le n u)

private theorem wpInitOrder_mem_lt (n m2 : ℕ) (s : Memory.State) :
    ∀ u < n, ((Memory.spec 0).clientState s (iterate wpInitOrderStep (n, m2) n 0)).mem
      (wpOrderBase n m2 + u) < n := by
  intro u hu
  have hinv := iterate_invariant_of wpInitOrderStep (n, m2)
    (fun rem idx t => idx + rem = n ∧ ∀ v < idx, t.mem (wpOrderBase n m2 + v) < n)
    (fun rem idx t ⟨hsum, hv⟩ => by
      rw [clientResult_wpInitOrderStep]
      refine ⟨by omega, fun v hv' => ?_⟩
      by_cases hveq : v = idx
      · subst hveq; unfold wpInitOrderStep; rw [clientState_bind_write, clientState_pure]
        dsimp only; rw [Function.update_self]; omega
      · rw [preservesAt_wpInitOrderStep _ t (by wp_omega)]; exact hv v (by omega))
    (s := s) (n := n) (a := 0) ⟨Nat.zero_add n, fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
  exact hinv.2 u (by omega)

private theorem wpInsertOuter_step_ord {n m2 i : ℕ} (hi : i < n) {t : Memory.State}
    (hord : ∀ u < n, t.mem (wpOrderBase n m2 + u) < n) :
    ∀ u < n, ((Memory.spec 0).clientState t (wpInsertOuter ((n, m2), i))).mem
      (wpOrderBase n m2 + u) < n := by
  intro u hu
  by_cases hlt : u ≤ i
  · have hstep := iterate_inv wpShiftStep ((n, m2), t.mem (wpOrderBase n m2 + i))
      (fun p t' => p.2 ≤ i ∧ ∀ v ≤ i, t'.mem (wpOrderBase n m2 + v) < n)
      (fun p t' ⟨hp, ht'⟩ => by
        unfold wpShiftStep
        rw [clientResult_bind_read, clientState_bind_read]
        split_ifs
        · rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
            clientState_bind_read, clientResult_bind_read, clientState_bind_read,
            clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
            clientState_bind_read]
          split_ifs
          · rw [clientResult_bind_write, clientState_bind_write, clientResult_pure,
              clientState_pure]
            dsimp only
            refine ⟨by omega, fun v hv => ?_⟩
            by_cases hvp : v = p.2
            · rw [hvp, Function.update_self]; exact ht' _ (by omega)
            · rw [Function.update_of_ne (by wp_omega)]; exact ht' v hv
          · simp only [clientResult_pure]; exact ⟨hp, ht'⟩
        · simp only [clientResult_pure]; exact ⟨hp, ht'⟩)
      i (0, i) t ⟨le_rfl, fun v _ => hord v (by omega)⟩
    unfold wpInsertOuter
    rw [clientState_bind_read, clientState_bind, clientState_bind_write, clientState_pure]
    dsimp only
    by_cases hueq : u = ((Memory.spec 0).clientResult t
        (iterate wpShiftStep ((n, m2), t.mem (wpOrderBase n m2 + i)) i (0, i))).2
    · rw [hueq, Function.update_self]; exact hord _ hi
    · rw [Function.update_of_ne (by wp_omega)]; exact hstep.2 u hlt
  · rw [preservesAt_wpInsertOuter _ t (Or.inr (by wp_omega))]
    exact hord u hu

private theorem wpColorStep_col_le {n m2 i : ℕ} {t : Memory.State}
    (hcol : ∀ u < n, t.mem (gcColBase n m2 + u) ≤ n) :
    ∀ u < n, ((Memory.spec 0).clientState t (wpColorStep ((n, m2), i))).mem
      (gcColBase n m2 + u) ≤ n := by
  intro u hu
  unfold wpColorStep
  rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
    clientState_bind, clientState_bind]
  dsimp only
  set v := t.mem (wpOrderBase n m2 + i)
  set start := t.mem (gcOffBase + v)
  set stop := t.mem (gcOffBase + v + 1)
  set t1 := (Memory.spec 0).clientState t
    (iterate gcMarkStep ((n, m2), i + 1) (stop - start) start)
  have hm_le : ((Memory.spec 0).clientResult t1 (iterate gcMexStep ((n, m2), i + 1)
      (stop - start + 1) (1, 0))).2 ≤ n := by
    by_cases hn : 1 ≤ n
    · refine (iterate_inv gcMexStep ((n, m2), i + 1) (fun p _ => p.1 ≤ n ∧ p.2 ≤ n)
        (fun p t' ⟨hp1, hp2⟩ => by
          unfold gcMexStep
          rw [clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_read]
            split_ifs with hlt <;> simp only [clientResult_pure]
            · exact ⟨by dsimp only at hlt; omega, by omega⟩
            · exact ⟨hp1, hp1⟩
          · simp only [clientResult_pure]; exact ⟨hp1, hp2⟩)
        (stop - start + 1) (1, 0) t1 ⟨hn, Nat.zero_le _⟩).2
    · omega
  have hmark : ∀ u' < n, t1.mem (gcColBase n m2 + u') ≤ n := by
    refine iterate_inv gcMarkStep ((n, m2), i + 1)
      (fun _ t' => ∀ u' < n, t'.mem (gcColBase n m2 + u') ≤ n)
      (fun idx t' hct u' hu' => by
        unfold gcMarkStep
        rw [clientState_bind_read, clientState_bind_read]
        split_ifs
        · rw [clientState_bind_write, clientState_pure]
          dsimp only
          rw [Function.update_of_ne (by wp_omega)]
          exact hct u' hu'
        · exact hct u' hu')
      (stop - start) start t hcol
  rw [clientState_iterate_eq_of _ _ (fun _ t' => gcMexStep_state _ t'),
    clientState_bind_write, clientState_pure]
  dsimp only
  by_cases huv : u = v
  · rw [huv, Function.update_self]; exact hm_le
  · rw [Function.update_of_ne (by wp_omega)]; exact hmark u hu

private theorem wpMain_realizes :
    Realizes .exact wpMain (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => Fits w (gcWorkspace2 d.1 d.2) ∧
        Fits w (s.frontier + wpScratch d.1) ∧
        gcColBase d.1 d.2 ≤ s.frontier ∧
        (∀ u < d.1, s.mem (gcOffBase + u) ≤ s.mem (gcOffBase + u + 1)) ∧
        s.mem (gcOffBase + d.1) ≤ d.2 ∧
        (∀ idx < d.2, s.mem (gcAdjBase d.1 + idx) < d.1))
      (fun _ _ => 0) := by
  unfold wpMain
  realize
    [fillRange_realizes, wpInitOrderStep_realizes, wpInsertOuter_realizes, wpColorStep_realizes]
  all_goals
    obtain ⟨hw, hfr, hcol_base, hmono, hoff_le, hadj⟩ := h
    try (apply hw.of_le; wp_omega)
  · exact iterationSafe_of_stepInv _ _ w _ (fun rem idx t => idx + rem ≤ d.1)
      (fun rem idx t hsum => by
        dsimp only; exact ⟨⟨hw, by omega⟩, by rw [clientResult_wpInitOrderStep]; omega⟩)
      (by omega)
  · set s1 : Memory.State :=
        { mem := clear s.mem s.frontier (wpScratch d.1), frontier := s.frontier + wpScratch d.1 }
    have hfill1 := fillRange_spec (gcColBase d.1 d.2) 0 d.1 s1
    have hfill2 := fillRange_spec (gcUsedBase d.1 d.2) 0 (d.1 + 1)
      ((Memory.spec 0).clientState s1 (fillRange ((gcColBase d.1 d.2, 0), d.1)))
    refine iterationSafe_of_stepInv _ _ w _ (fun rem i t =>
      i + rem ≤ d.1 ∧
      (∀ u < d.1, t.mem (wpOrderBase d.1 d.2 + u) < d.1) ∧
      (∀ u < d.1, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1))) ?_
      ⟨by omega, wpInitOrder_mem_lt d.1 d.2 _, fun u hu => by
        rw [iterate_stepInv_mem_eq wpInitOrderStep (d.1, d.2) (gcOffBase + u)
              (fun _ t => preservesAt_wpInitOrderStep _ t (by wp_omega)),
            iterate_stepInv_mem_eq wpInitOrderStep (d.1, d.2) (gcOffBase + u + 1)
              (fun _ t => preservesAt_wpInitOrderStep _ t (by wp_omega)),
            hfill2.2 _ (Or.inl (by wp_omega)), hfill2.2 _ (Or.inl (by wp_omega)),
            hfill1.2 _ (Or.inl (by wp_omega)), hfill1.2 _ (Or.inl (by wp_omega))]
        dsimp only [s1]
        rw [clear_of_not_owns (fun hown => by have := hown.1; wp_omega),
            clear_of_not_owns (fun hown => by have := hown.1; wp_omega)]
        exact hmono u hu⟩
    intro rem i t ⟨hsum, hord_t, hmono_t⟩
    dsimp only
    refine ⟨⟨hw, by omega, fun u _ => hord_t u (by omega), hmono_t⟩, ?_⟩
    rw [clientResult_wpInsertOuter]
    exact ⟨by omega, wpInsertOuter_step_ord (by omega) hord_t, fun u hu => by
      rw [preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega)),
        preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))]
      exact hmono_t u hu⟩
  · set s1 : Memory.State :=
        { mem := clear s.mem s.frontier (wpScratch d.1), frontier := s.frontier + wpScratch d.1 }
    have hfill1 := fillRange_spec (gcColBase d.1 d.2) 0 d.1 s1
    set s2 := (Memory.spec 0).clientState s1 (fillRange ((gcColBase d.1 d.2, 0), d.1))
    have hfill2 := fillRange_spec (gcUsedBase d.1 d.2) 0 (d.1 + 1) s2
    set s3 := (Memory.spec 0).clientState s2 (fillRange ((gcUsedBase d.1 d.2, 0), d.1 + 1))
    set s4 := (Memory.spec 0).clientState s3 (iterate wpInitOrderStep (d.1, d.2) d.1 0)
    have hpres_lt_col : ∀ {a : ℕ}, a < gcColBase d.1 d.2 →
        ((Memory.spec 0).clientState s4 (iterate wpInsertOuter (d.1, d.2) d.1 0)).mem a =
          s.mem a := fun {a} ha => by
      rw [iterate_stepInv_mem_eq wpInsertOuter (d.1, d.2) a
            (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
          iterate_stepInv_mem_eq wpInitOrderStep (d.1, d.2) a
            (fun _ t => preservesAt_wpInitOrderStep _ t (by wp_omega)),
          hfill2.2 _ (Or.inl (by wp_omega)), hfill1.2 _ (Or.inl (by wp_omega))]
      dsimp only [s1]
      exact clear_of_not_owns (fun hown => by have : s.frontier ≤ a := hown.1; omega)
    have hord0 := iterate_invariant_of wpInsertOuter (d.1, d.2)
      (fun rem i t => i + rem = d.1 ∧ ∀ u < d.1, t.mem (wpOrderBase d.1 d.2 + u) < d.1)
      (fun rem i t ⟨hsum, h⟩ => by
        rw [clientResult_wpInsertOuter]
        exact ⟨by omega, wpInsertOuter_step_ord (by omega) h⟩)
      (s := s4) ⟨Nat.zero_add d.1, wpInitOrder_mem_lt d.1 d.2 s3⟩
    have hcol0 : ∀ u < d.1, ((Memory.spec 0).clientState s4
        (iterate wpInsertOuter (d.1, d.2) d.1 0)).mem (gcColBase d.1 d.2 + u) ≤ d.1 := by
      intro u hu
      rw [iterate_stepInv_mem_eq wpInsertOuter (d.1, d.2) (gcColBase d.1 d.2 + u)
            (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
          iterate_stepInv_mem_eq wpInitOrderStep (d.1, d.2) (gcColBase d.1 d.2 + u)
            (fun _ t => preservesAt_wpInitOrderStep _ t (by wp_omega)),
          hfill2.2 _ (Or.inl (by wp_omega)), hfill1.1 u hu]
      exact Nat.zero_le _
    refine iterationSafe_of_stepInv _ _ w _ (fun rem i t =>
      i + rem ≤ d.1 ∧
      (∀ u < d.1, t.mem (wpOrderBase d.1 d.2 + u) < d.1) ∧
      (∀ u < d.1, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1)) ∧
      t.mem (gcOffBase + d.1) ≤ d.2 ∧
      (∀ idx < d.2, t.mem (gcAdjBase d.1 + idx) < d.1) ∧
      (∀ u < d.1, t.mem (gcColBase d.1 d.2 + u) ≤ d.1)) ?_
      ⟨by omega, hord0.2, fun u hu => by
        rw [hpres_lt_col (by wp_omega), hpres_lt_col (by wp_omega)]; exact hmono u hu,
        by rw [hpres_lt_col (by wp_omega)]; exact hoff_le,
        fun idx hidx => by rw [hpres_lt_col (by wp_omega)]; exact hadj idx hidx, hcol0⟩
    intro rem i t ⟨hsum, hord_t, hmono_t, hoff_t, hadj_t, hcol_t⟩
    dsimp only
    have hv := hord_t i (by omega)
    have hle_off := hmono_t _ hv
    have hstop_le : t.mem (gcOffBase + t.mem (wpOrderBase d.1 d.2 + i) + 1) ≤ d.2 := by
      simpa [Nat.add_assoc] using
        off_le_of_mono hmono_t hoff_t (t.mem (wpOrderBase d.1 d.2 + i) + 1) (by omega)
    refine ⟨⟨hw, by omega, hv, hle_off, hstop_le, hadj_t, hcol_t⟩, ?_⟩
    rw [clientResult_wpColorStep]
    have hpres_t : ∀ a < gcColBase d.1 d.2,
        ((Memory.spec 0).clientState t (wpColorStep ((d.1, d.2), i))).mem a = t.mem a :=
      fun a ha => preservesAt_wpColorStep _ t (Or.inl ha) hv hle_off hstop_le hadj_t hcol_t
    refine ⟨by omega, fun u hu => ?_, fun u hu => ?_, ?_, fun idx hidx => ?_,
        wpColorStep_col_le hcol_t⟩
    · rw [preservesAt_wpColorStep _ t (Or.inr (Or.inr (by wp_omega))) hv hle_off hstop_le hadj_t
        hcol_t]
      exact hord_t u hu
    · rw [hpres_t _ (by wp_omega), hpres_t _ (by wp_omega)]
      exact hmono_t u hu
    · rw [hpres_t _ (by wp_omega)]
      exact hoff_t
    · rw [hpres_t _ (by wp_omega)]
      exact hadj_t idx hidx

theorem wpProg_realizes :
    Realizes .exact wpProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s => Fits w (gcWorkspace2 (s.mem 1) (s.mem 2)) ∧
        Fits w (s.frontier + wpScratch (s.mem 1)) ∧
        gcColBase (s.mem 1) (s.mem 2) ≤ s.frontier ∧
        (∀ u < s.mem 1, s.mem (gcOffBase + u) ≤ s.mem (gcOffBase + u + 1)) ∧
        s.mem (gcOffBase + s.mem 1) ≤ s.mem 2 ∧
        (∀ idx < s.mem 2, s.mem (gcAdjBase (s.mem 1) + idx) < s.mem 1))
      (fun _ _ => 0) := by
  unfold wpProg
  realize [wpMain_realizes]
  all_goals
    obtain ⟨hw, hfr, hcb, hmono, hoff, hadj⟩ := h
    try exact hw.of_le (by wp_omega)
    try exact hfr
    try exact hcb
    try exact hmono
    try exact hoff
  exact hadj

private abbrev WpReady (w n m2 : ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ gcColBase n m2 + wpScratch n ≤ s.frontier

theorem validHistory_gcMarkStep {w n m2 stamp idx : ℕ} {t : Memory.State}
    (_hwf : Memory.WellFormed w t) (hfr : gcUsedBase n m2 + (n + 1) ≤ t.frontier)
    (hw : Fits w (gcWorkspace2 n m2))
    (hidx : idx < m2) (hst : stamp ≤ n) (hu : t.mem (gcAdjBase n + idx) < n)
    (hcu : t.mem (gcColBase n m2 + t.mem (gcAdjBase n + idx)) ≤ n) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (gcMarkStep (((n, m2), stamp), idx))) := by
  unfold gcMarkStep
  refine validHistory_read_bind (by wp_omega) ?_
  refine validHistory_read_bind (by wp_omega) ?_
  split_ifs
  · exact validHistory_write_bind (by wp_omega) (hw.of_le (by wp_omega))
      (validHistory_pure _ _ _)
  · exact validHistory_pure _ _ _

theorem validHistory_gcMexStep {w n m2 stamp cand ans : ℕ} {t : Memory.State}
    (_hwf : Memory.WellFormed w t) (hfr : gcUsedBase n m2 + (n + 1) ≤ t.frontier)
    (hc : cand ≤ n) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (gcMexStep (((n, m2), stamp), (cand, ans)))) := by
  unfold gcMexStep
  refine validHistory_read_bind (by wp_omega) ?_
  split_ifs
  · refine validHistory_read_bind (by wp_omega) ?_
    split_ifs <;> exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_wpShiftStep {w n m2 key done j : ℕ} {t : Memory.State}
    (ht : WpReady w n m2 t) (hkey : key < n) (hj : j < n)
    (hprev : 0 < j → t.mem (wpOrderBase n m2 + (j - 1)) < n) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (wpShiftStep (((n, m2), key), (done, j)))) := by
  unfold wpShiftStep
  refine validHistory_read_bind (by have := ht.2; wp_omega) ?_
  split_ifs with hc1
  · have hpr := hprev hc1.2
    refine validHistory_read_bind (by have := ht.2; wp_omega) ?_
    refine validHistory_read_bind (by have := ht.2; wp_omega) ?_
    refine validHistory_read_bind (by have := ht.2; wp_omega) ?_
    refine validHistory_read_bind (by have := ht.2; wp_omega) ?_
    refine validHistory_read_bind (by have := ht.2; wp_omega) ?_
    split_ifs
    · exact validHistory_write_bind (by have := ht.2; wp_omega)
        (ht.1.mem_fits _) (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

theorem validHistory_wpMain {w n m2 : ℕ} {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hfr : st.frontier = gcColBase n m2)
    (hw : Fits w (gcWorkspace2 n m2))
    (hmono : ∀ u < n, st.mem (gcOffBase + u) ≤ st.mem (gcOffBase + u + 1))
    (hoff : st.mem (gcOffBase + n) ≤ m2)
    (hadj : ∀ idx < m2, st.mem (gcAdjBase n + idx) < n) :
    (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (wpMain (n, m2))) := by
  unfold wpMain
  dsimp only
  have halloc : (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st (Memory.alloc (wpScratch n))) :=
    validHistory_alloc (by rw [hfr]; exact hw.of_le (by wp_omega))
  refine validHistory_bind_step halloc ?_
  set s1 := (Memory.spec 0).clientState st (Memory.alloc (wpScratch n))
  have hs1 : WpReady w n m2 s1 :=
    ⟨wellFormed_clientState hwf halloc,
      by change gcColBase n m2 + wpScratch n ≤ st.frontier + wpScratch n; rw [hfr]⟩
  have hfill1 := validHistory_fillRange (base := gcColBase n m2) (val := 0) (len := n)
    hs1.1 (by have := hs1.2; wp_omega) (fits_zero w)
  refine validHistory_bind_step hfill1 ?_
  set s2 := (Memory.spec 0).clientState s1 (fillRange ((gcColBase n m2, 0), n))
  have hs2 : WpReady w n m2 s2 := MonotoneMemInv.pres hs1 hfill1
  have hfill2 := validHistory_fillRange (base := gcUsedBase n m2) (val := 0) (len := n + 1)
    hs2.1 (by have := hs2.2; wp_omega) (fits_zero w)
  refine validHistory_bind_step hfill2 ?_
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((gcUsedBase n m2, 0), n + 1))
  have hs3 : WpReady w n m2 s3 := MonotoneMemInv.pres hs2 hfill2
  have hinit : (Memory.spec w).ValidHistory s3
      ((Memory.spec w).clientHistory s3 (iterate wpInitOrderStep (n, m2) n 0)) := by
    refine validHistory_iterate_nat (Inv := WpReady w n m2) n 0 (fun idx hidx t ht => ⟨?_, ?_⟩) hs3
    · unfold wpInitOrderStep
      exact validHistory_write_bind (by have := ht.2; wp_omega)
        (hw.of_le (by wp_omega)) (validHistory_pure _ _ _)
    · exact clientResult_wpInitOrderStep _ t
  refine validHistory_bind_step hinit ?_
  set s4 := (Memory.spec 0).clientState s3 (iterate wpInitOrderStep (n, m2) n 0)
  have hs4 : WpReady w n m2 s4 := MonotoneMemInv.pres hs3 hinit
  have hord4 : ∀ u < n, s4.mem (wpOrderBase n m2 + u) < n := wpInitOrder_mem_lt n m2 s3
  have hpres3 : ∀ a < gcColBase n m2, s3.mem a = st.mem a := fun a ha => by
    have hf1 := fillRange_spec (gcColBase n m2) 0 n s1
    have hf2 := fillRange_spec (gcUsedBase n m2) 0 (n + 1) s2
    rw [hf2.2 _ (Or.inl (by wp_omega)), hf1.2 _ (Or.inl (by wp_omega))]
    exact clear_of_not_owns fun hown => by
      have : st.frontier ≤ a := hown.1
      omega
  have hpres4 : ∀ a < wpOrderBase n m2, s4.mem a = s3.mem a := fun a ha =>
    iterate_stepInv_mem_eq wpInitOrderStep (n, m2) a
      (fun _ t => preservesAt_wpInitOrderStep _ t (by wp_omega)) n 0 s3
  have hsort : (Memory.spec w).ValidHistory s4
      ((Memory.spec w).clientHistory s4 (iterate wpInsertOuter (n, m2) n 0)) := by
    have hloop : ∀ k i t, i + k ≤ n → WpReady w n m2 t →
        (∀ u < n, t.mem (wpOrderBase n m2 + u) < n) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate wpInsertOuter (n, m2) k i)) := by
      intro k
      induction k with
      | zero => intro i t _ _ _; exact validHistory_pure _ _ _
      | succ k ih =>
        intro i t hik ht hord_t
        have hstep : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (wpInsertOuter ((n, m2), i))) := by
          unfold wpInsertOuter
          refine validHistory_read_bind (by have := ht.2; wp_omega) ?_
          set key := t.mem (wpOrderBase n m2 + i)
          have hk_lt : key < n := hord_t i (by omega)
          have hsh : ∀ rem p t', p.2 ≤ i → WpReady w n m2 t' →
              (∀ u ≤ i, t'.mem (wpOrderBase n m2 + u) < n) →
              (Memory.spec w).ValidHistory t'
                ((Memory.spec w).clientHistory t'
                  (iterate wpShiftStep ((n, m2), key) rem p)) := by
            intro rem
            induction rem with
            | zero => intro p t' _ _ _; exact validHistory_pure _ _ _
            | succ rem ih_r =>
              intro p t' hp2 ht' hord'
              have hs_sh : (Memory.spec w).ValidHistory t'
                  ((Memory.spec w).clientHistory t' (wpShiftStep (((n, m2), key), p))) :=
                validHistory_wpShiftStep ht' hk_lt (by omega) (fun hj => hord' _ (by omega))
              refine validHistory_bind_step hs_sh ?_
              refine ih_r _ _ ?_ (MonotoneMemInv.pres ht' hs_sh) ?_
              · unfold wpShiftStep; rw [clientResult_bind_read]
                split_ifs
                · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
                    clientResult_bind_read, clientResult_bind_read]
                  split_ifs
                  · rw [clientResult_bind_write, clientResult_pure]; dsimp only; omega
                  · rw [clientResult_pure]; exact hp2
                · rw [clientResult_pure]; exact hp2
              · intro u hu
                unfold wpShiftStep; rw [clientState_bind_read]
                split_ifs
                · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
                    clientState_bind_read, clientState_bind_read]
                  split_ifs
                  · rw [clientState_bind_write, clientState_pure]; dsimp only
                    by_cases hue : u = p.2
                    · rw [hue, Function.update_self]; exact hord' _ (by omega)
                    · rw [Function.update_of_ne (by wp_omega)]; exact hord' u hu
                  · exact hord' u hu
                · exact hord' u hu
          have hsh_full := hsh i (0, i) t le_rfl ht (fun u _ => hord_t u (by omega))
          refine validHistory_bind_step hsh_full ?_
          have hwf' := MonotoneMemInv.pres ht hsh_full
          have hres_le : ((Memory.spec 0).clientResult t
              (iterate wpShiftStep ((n, m2), key) i (0, i))).2 ≤ i :=
            iterate_inv wpShiftStep ((n, m2), key) (fun q _ => q.2 ≤ i)
              (fun q _ hq => by
                unfold wpShiftStep; rw [clientResult_bind_read]; split_ifs
                · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
                    clientResult_bind_read, clientResult_bind_read]
                  split_ifs
                  · rw [clientResult_bind_write, clientResult_pure]; dsimp only; omega
                  · rw [clientResult_pure]; exact hq
                · rw [clientResult_pure]; exact hq)
              i (0, i) t le_rfl
          exact validHistory_write_bind (by have := hwf'.2; wp_omega) (hw.of_le (by wp_omega))
            (validHistory_pure _ _ _)
        refine validHistory_bind_step hstep ?_
        rw [clientResult_wpInsertOuter]
        exact ih (i + 1) _ (by omega) (MonotoneMemInv.pres ht hstep)
          (wpInsertOuter_step_ord (by omega) hord_t)
    exact hloop n 0 s4 (by omega) hs4 hord4
  refine validHistory_bind_step hsort ?_
  set s5 := (Memory.spec 0).clientState s4 (iterate wpInsertOuter (n, m2) n 0)
  have hs5 : WpReady w n m2 s5 := MonotoneMemInv.pres hs4 hsort
  have hord5 : ∀ u < n, s5.mem (wpOrderBase n m2 + u) < n :=
    (iterate_invariant_of wpInsertOuter (n, m2)
      (fun rem i t => i + rem = n ∧ ∀ u < n, t.mem (wpOrderBase n m2 + u) < n)
      (fun rem i t ⟨hsum, h⟩ => by
        rw [clientResult_wpInsertOuter]
        exact ⟨by omega, wpInsertOuter_step_ord (by omega) h⟩)
      ⟨Nat.zero_add n, hord4⟩).2
  have hpres5 : ∀ a < gcColBase n m2, s5.mem a = st.mem a := fun a ha => by
    rw [iterate_stepInv_mem_eq wpInsertOuter (n, m2) a
      (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
      hpres4 a (by wp_omega), hpres3 a ha]
  have hcol5 : ∀ u < n, s5.mem (gcColBase n m2 + u) ≤ n := fun u hu => by
    rw [iterate_stepInv_mem_eq wpInsertOuter (n, m2) (gcColBase n m2 + u)
      (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
      hpres4 _ (by wp_omega)]
    have hf1 := fillRange_spec (gcColBase n m2) 0 n s1
    have hf2 := fillRange_spec (gcUsedBase n m2) 0 (n + 1) s2
    rw [hf2.2 _ (Or.inl (by wp_omega)), hf1.1 u hu]
    exact Nat.zero_le _
  have hcolor : ∀ k i t, i + k ≤ n → WpReady w n m2 t →
      (∀ u < n, t.mem (wpOrderBase n m2 + u) < n) →
      (∀ u < n, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1)) →
      t.mem (gcOffBase + n) ≤ m2 →
      (∀ idx < m2, t.mem (gcAdjBase n + idx) < n) →
      (∀ u < n, t.mem (gcColBase n m2 + u) ≤ n) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate wpColorStep (n, m2) k i)) := by
    intro k
    induction k with
    | zero => intro i t _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ k ih =>
      intro i t hik ht hord_t hmono_t hoff_t hadj_t hcol_t
      have hv := hord_t i (by omega)
      have hle_off := hmono_t _ hv
      have hstop_le : t.mem (gcOffBase + t.mem (wpOrderBase n m2 + i) + 1) ≤ m2 := by
        simpa [Nat.add_assoc] using
          off_le_of_mono hmono_t hoff_t (t.mem (wpOrderBase n m2 + i) + 1) (by omega)
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (wpColorStep ((n, m2), i))) := by
        unfold wpColorStep
        refine validHistory_read_bind (by have := ht.2; wp_omega) ?_
        refine validHistory_read_bind (by have := ht.2; wp_omega) ?_
        refine validHistory_read_bind (by have := ht.2; wp_omega) ?_
        set v := t.mem (wpOrderBase n m2 + i)
        set start := t.mem (gcOffBase + v)
        set stop := t.mem (gcOffBase + v + 1)
        have hmark : ∀ rem idx t', idx + rem ≤ stop → WpReady w n m2 t' →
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
            have hidx_lt : idx < m2 := by omega
            have hu_lt := hadj' idx hidx_lt
            have hm_step := validHistory_gcMarkStep (stamp := i + 1)
              ht'.1 (by have := ht'.2; wp_omega) hw hidx_lt (by omega) hu_lt (hcol' _ hu_lt)
            refine validHistory_bind_step hm_step ?_
            rw [clientResult_gcMarkStep]
            exact ih_m (idx + 1) _ (by omega) (MonotoneMemInv.pres ht' hm_step)
              (fun idx' hidx' => by
                rw [preservesAt_gcMarkStep _ t' (Or.inl (by wp_omega)) (hcol' _ hu_lt)]
                exact hadj' idx' hidx')
              (fun u hu => by
                rw [preservesAt_gcMarkStep _ t' (Or.inl (by wp_omega)) (hcol' _ hu_lt)]
                exact hcol' u hu)
        have hm_full := hmark (stop - start) start t (by omega) ht hadj_t hcol_t
        refine validHistory_bind_step hm_full ?_
        have ht1 := MonotoneMemInv.pres ht hm_full
        set t1 := (Memory.spec 0).clientState t
          (iterate gcMarkStep ((n, m2), i + 1) (stop - start) start)
        have hmex : ∀ rem p t', p.1 ≤ n → p.2 ≤ n → WpReady w n m2 t' →
            (Memory.spec w).ValidHistory t'
              ((Memory.spec w).clientHistory t' (iterate gcMexStep ((n, m2), i + 1) rem p)) := by
          intro rem
          induction rem with
          | zero => intro p t' _ _ _; exact validHistory_pure _ _ _
          | succ rem ih_x =>
            intro p t' hp1 hp2 ht'
            have hx_step := validHistory_gcMexStep (m2 := m2) (stamp := i + 1) (ans := p.2)
              ht'.1 (by have := ht'.2; wp_omega) hp1
            refine validHistory_bind_step hx_step ?_
            refine ih_x _ _ ?_ ?_ (MonotoneMemInv.pres ht' hx_step) <;>
            · unfold gcMexStep; rw [clientResult_bind_read]; split_ifs
              · rw [clientResult_bind_read]; split_ifs with hlt <;> simp only [clientResult_pure]
                · dsimp only at hlt; omega
                · exact hp1
              · simp only [clientResult_pure]; first | exact hp1 | exact hp2
        have hx_full := hmex (stop - start + 1) (1, 0) t1 (by omega) (by omega) ht1
        refine validHistory_bind_step hx_full ?_
        have ht2 := MonotoneMemInv.pres ht1 hx_full
        have hmex_le : ((Memory.spec 0).clientResult t1
            (iterate gcMexStep ((n, m2), i + 1) (stop - start + 1) (1, 0))).2 ≤ n := by
          refine (iterate_inv gcMexStep ((n, m2), i + 1) (fun p _ => p.1 ≤ n ∧ p.2 ≤ n)
            (fun p t' ⟨hp1, hp2⟩ => by
              unfold gcMexStep; rw [clientResult_bind_read]; split_ifs
              · rw [clientResult_bind_read]; split_ifs with hlt <;> simp only [clientResult_pure]
                · exact ⟨by dsimp only at hlt; omega, by omega⟩
                · exact ⟨hp1, hp1⟩
              · simp only [clientResult_pure]; exact ⟨hp1, hp2⟩)
            (stop - start + 1) (1, 0) t1 ⟨by omega, by omega⟩).2
        exact validHistory_write_bind (by have := ht2.2; wp_omega)
          (hw.of_le (by have := hmex_le; wp_omega)) (validHistory_pure _ _ _)
      refine validHistory_bind_step hstep ?_
      rw [clientResult_wpColorStep]
      have hpres_t : ∀ a < gcColBase n m2,
          ((Memory.spec 0).clientState t (wpColorStep ((n, m2), i))).mem a = t.mem a :=
        fun a ha => preservesAt_wpColorStep _ t (Or.inl ha) hv hle_off hstop_le hadj_t hcol_t
      have hord_next : ∀ u < n,
          ((Memory.spec 0).clientState t (wpColorStep ((n, m2), i))).mem
            (wpOrderBase n m2 + u) < n := fun u hu => by
        rw [preservesAt_wpColorStep _ t (Or.inr (Or.inr (by wp_omega))) hv hle_off hstop_le
          hadj_t hcol_t]
        exact hord_t u hu
      exact ih (i + 1) _ (by omega) (MonotoneMemInv.pres ht hstep) hord_next
        (fun u hu => by
          rw [hpres_t _ (by wp_omega), hpres_t _ (by wp_omega)]
          exact hmono_t u hu)
        (by rw [hpres_t _ (by wp_omega)]; exact hoff_t)
        (fun idx hidx => by rw [hpres_t _ (by wp_omega)]; exact hadj_t idx hidx)
        (wpColorStep_col_le hcol_t)
  refine validHistory_bind_step (hcolor n 0 s5 (by omega) hs5 hord5
    (fun u hu => by rw [hpres5 _ (by wp_omega), hpres5 _ (by wp_omega)]; exact hmono u hu)
    (by rw [hpres5 _ (by wp_omega)]; exact hoff)
    (fun idx hidx => by rw [hpres5 _ (by wp_omega)]; exact hadj idx hidx)
    hcol5) (validHistory_pure _ _ _)

end WelshPowellWordRAM

end Papers.arxiv_2601_06737
