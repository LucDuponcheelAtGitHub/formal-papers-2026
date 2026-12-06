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

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GreedyColoring
public import Papers.arxiv_2601_06737.CourseScheduling
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Greedy Graph Coloring Approximation Algorithms (Welsh–Powell and DSatur)

Formalizes Section 3.4 (`main.tex:338-393`) of Anay Sinhal, Arpana Sinhal, Amit Sinhal, and
Amit Hirawat, *"Algorithmic Reductions: Network Flow and NP-Completeness in Real-World Scheduling
Problems"* (`arXiv:2601.06737`):

- **Smallest unused positive color** (`mexPos`): computable `min {c ∈ ℤ⁺ : c ∉ used}` with
  exact minimality and `≤ used.card + 1` bound.
- **Algorithm 2 — Welsh–Powell Greedy Coloring** (`main.tex:342-364`):
  sorts vertices in non-increasing order of degree (`welshPowellOrder`), colors each vertex with
  the smallest positive color not used by its already-colored neighbors (`welshPowellColoring`),
  produces a valid coloring and valid course schedule using at most `Δ + 1` colors (and satisfying
  the sharper Welsh–Powell bound `χ(v_i) ≤ min(deg(v_i), i) + 1`), in `O(n² + m)` operations
  (`welshPowellSteps_le`; see `WelshPowellWordRAM.lean` for the uniform `Basis.exact` Word-RAM
  realization `exists_welshPowell_wordRAM_program`).
- **Algorithm 3 — DSatur Coloring** (`main.tex:365-393`): dynamically
  selects an uncolored vertex maximizing `(sat[u], deg(u))` (`dsaturPick`), assigns the smallest
  unused positive color, updates neighbor saturation degrees (`dsaturLoop`), maintains the exact
  saturation invariant, produces a valid coloring and valid course schedule using at most `Δ + 1`
  colors (`dsaturColoring_le_maxDegree_add_one`), in `O(n² + m)` operations (`dsaturSteps_le`; see
  `DSaturWordRAM.lean` for the uniform `Basis.exact` Word-RAM realization
  `exists_dsatur_wordRAM_program`).
- **Concrete Separation Witness**: an 8-vertex bipartite tree (`dsaturBeatsWelshPowellGraph`)
  where `welshPowellColoring` uses `3` colors while `dsaturColoring` finds an optimal `2`-coloring
  (`main.tex:392`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_06737

/-! ### Smallest Unused Positive Integer Color (`min {c ∈ ℤ⁺ : c ∉ used}`) -/

section MexPos

/-- Bounded search returning the smallest natural number `≥ start` not in `used`, capped at
`start + fuel`. -/
@[expose]
def firstUnusedFrom (used : Finset ℕ) : ℕ → ℕ → ℕ
  | start, 0 => start
  | start, fuel + 1 =>
    if start ∈ used then firstUnusedFrom used (start + 1) fuel else start

private theorem firstUnusedFrom_spec (used : Finset ℕ) :
    ∀ (start fuel : ℕ),
      start ≤ firstUnusedFrom used start fuel ∧
        firstUnusedFrom used start fuel ≤ start + fuel ∧
        (∀ c, start ≤ c → c < firstUnusedFrom used start fuel → c ∈ used) ∧
        (firstUnusedFrom used start fuel < start + fuel →
          firstUnusedFrom used start fuel ∉ used)
  | start, 0 => by
    dsimp only [firstUnusedFrom]
    refine ⟨le_rfl, le_rfl, fun _ h₁ h₂ => by omega, fun h => by omega⟩
  | start, fuel + 1 => by
    unfold firstUnusedFrom
    split_ifs with hmem
    · obtain ⟨hge, hle, hprev, hnot⟩ := firstUnusedFrom_spec used (start + 1) fuel
      refine ⟨by omega, by omega, fun c hc₁ hc₂ => ?_, fun hlt => hnot (by omega)⟩
      by_cases heq : c = start
      · exact heq ▸ hmem
      · exact hprev c (by omega) hc₂
    · exact ⟨le_rfl, by omega, fun _ h₁ h₂ => by omega, fun _ => hmem⟩

/-- Smallest positive integer `c ≥ 1` not belonging to `used` (`min {c ∈ ℤ⁺ : c ∉ used}`,
Algorithms 2 & 3, `main.tex:355`, `main.tex:380`). -/
@[expose]
def mexPos (used : Finset ℕ) : ℕ :=
  firstUnusedFrom used 1 used.card

/-- `mexPos used` is always a positive integer (`≥ 1`). -/
theorem one_le_mexPos (used : Finset ℕ) : 1 ≤ mexPos used :=
  (firstUnusedFrom_spec used 1 used.card).1

/-- `mexPos used` is at most `used.card + 1`. -/
theorem mexPos_le_card_add_one (used : Finset ℕ) : mexPos used ≤ used.card + 1 := by
  unfold mexPos
  have h := (firstUnusedFrom_spec used 1 used.card).2.1
  omega

/-- Every positive integer strictly below `mexPos used` belongs to `used` (minimality). -/
theorem mem_of_lt_mexPos {used : Finset ℕ} {c : ℕ} (hc₁ : 1 ≤ c) (hc₂ : c < mexPos used) :
    c ∈ used :=
  (firstUnusedFrom_spec used 1 used.card).2.2.1 c hc₁ hc₂

/-- `mexPos used` does not belong to `used`. -/
theorem mexPos_notMem (used : Finset ℕ) : mexPos used ∉ used := by
  obtain ⟨_, hle, hprev, hnot⟩ := firstUnusedFrom_spec used 1 used.card
  by_cases hlt : firstUnusedFrom used 1 used.card < 1 + used.card
  · exact hnot hlt
  · have heq : firstUnusedFrom used 1 used.card = 1 + used.card := by omega
    have hsub : Finset.Ico 1 (1 + used.card) ⊆ used := by
      intro c hc
      rw [Finset.mem_Ico] at hc
      exact hprev c hc.1 (heq ▸ hc.2)
    have hcard : used.card ≤ (Finset.Ico 1 (1 + used.card)).card := by
      rw [Nat.card_Ico]
      omega
    have hset : Finset.Ico 1 (1 + used.card) = used :=
      Finset.eq_of_subset_of_card_le hsub hcard
    rw [mexPos, heq, ← hset, Finset.mem_Ico]
    omega

end MexPos

/-! ### General Sequential Greedy Coloring -/

section NeighborColors

variable {V : Type*} [Fintype V]

/-- Set of colors currently assigned to already-colored neighbors of `v` under partial coloring
`col : V → Option ℕ` (`main.tex:354`, `main.tex:379`). -/
@[expose]
def neighborColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option ℕ) (v : V) : Finset ℕ :=
  (G.neighborFinset v).biUnion fun u => (col u).toFinset

theorem neighborColors_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option ℕ) (v : V) :
    neighborColors G col v = (G.neighborFinset v).biUnion fun u => (col u).toFinset := rfl

/-- Membership characterization for `neighborColors`. -/
theorem mem_neighborColors_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option ℕ) (v : V) (c : ℕ) :
    c ∈ neighborColors G col v ↔ ∃ u : V, G.Adj v u ∧ col u = some c := by
  simp [neighborColors]

/-- The number of colors appearing in the neighborhood of `v` is at most `G.degree v`. -/
theorem card_neighborColors_le_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option ℕ) (v : V) :
    (neighborColors G col v).card ≤ G.degree v := by
  calc (neighborColors G col v).card
      ≤ ∑ u ∈ G.neighborFinset v, ((col u).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ G.neighborFinset v, 1 := by
        refine Finset.sum_le_sum fun u _ => ?_
        cases col u <;> simp
    _ = G.degree v := by simp [SimpleGraph.card_neighborFinset_eq_degree]

/-- The number of colors appearing in the neighborhood of `v` is also at most the number of
currently colored vertices. -/
theorem card_neighborColors_le_card_colored (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option ℕ) (v : V) :
    (neighborColors G col v).card ≤ (Finset.univ.filter fun u : V => (col u).isSome).card := by
  have hsub : neighborColors G col v ⊆
      (Finset.univ.filter fun u : V => (col u).isSome).biUnion (fun u => (col u).toFinset) := by
    intro c hc
    rw [mem_neighborColors_iff] at hc
    obtain ⟨u, _, hcol⟩ := hc
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hcol]⟩,
      Option.mem_toFinset.mpr hcol⟩
  calc (neighborColors G col v).card
      ≤ ((Finset.univ.filter fun u : V => (col u).isSome).biUnion
          (fun u => (col u).toFinset)).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u : V => (col u).isSome), ((col u).toFinset).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : V => (col u).isSome), 1 := by
        refine Finset.sum_le_sum fun u _ => ?_
        cases col u <;> simp
    _ = (Finset.univ.filter fun u : V => (col u).isSome).card := by simp

end NeighborColors

section SequentialGreedy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Result of a greedy coloring run: the vertex coloring `V → ℕ` and the exact number of
elementary loop operations executed. -/
structure GreedyColoringResult (V : Type*) where
  /-- Assigned positive integer colors. -/
  coloring : V → ℕ
  /-- Total elementary operations counted during execution. -/
  steps : ℕ

/-- Sequential greedy coloring loop along a vertex list `order`, accumulating partial coloring
`col` and loop operation count `steps` (`degree v` neighbor scans + `c` mex probes per vertex). -/
@[expose]
def greedyLoop (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → (V → Option ℕ) → ℕ → (V → Option ℕ) × ℕ
  | [], col, steps => (col, steps)
  | v :: vs, col, steps =>
    let used := neighborColors G col v
    let c := mexPos used
    greedyLoop G vs (Function.update col v (some c)) (steps + G.degree v + c)

theorem greedyLoop_nil (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option ℕ) (steps : ℕ) :
    greedyLoop G [] col steps = (col, steps) := rfl

theorem greedyLoop_cons (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (vs : List V) (col : V → Option ℕ) (steps : ℕ) :
    greedyLoop G (v :: vs) col steps =
      let used := neighborColors G col v
      let c := mexPos used
      greedyLoop G vs (Function.update col v (some c)) (steps + G.degree v + c) := rfl

private structure GreedyInv (G : SimpleGraph V) [DecidableRel G.Adj]
    (rem : List V) (col : V → Option ℕ) : Prop where
  nodup : rem.Nodup
  uncolored_iff : ∀ u : V, u ∈ rem ↔ col u = none
  valid : ∀ u w cu cw, G.Adj u w → col u = some cu → col w = some cw → cu ≠ cw
  pos_le : ∀ u c, col u = some c → 1 ≤ c ∧ c ≤ G.degree u + 1

private theorem greedyLoop_preserves (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (rem : List V) (col : V → Option ℕ) (steps : ℕ),
      GreedyInv G rem col →
      let out := greedyLoop G rem col steps
      (∀ u, ∃ c, out.1 u = some c ∧ 1 ≤ c ∧ c ≤ G.degree u + 1) ∧
        (∀ u w cu cw, G.Adj u w → out.1 u = some cu → out.1 w = some cw → cu ≠ cw) ∧
        out.2 ≤ steps + ∑ v ∈ rem.toFinset, (2 * G.degree v + 1)
  | [], col, steps, hinv => by
    simp only [greedyLoop, List.toFinset_nil, Finset.sum_empty, add_zero]
    refine ⟨fun u => ?_, hinv.valid, le_rfl⟩
    cases hcol : col u with
    | none => exact absurd ((hinv.uncolored_iff u).mpr hcol) (by simp)
    | some c => exact ⟨c, rfl, hinv.pos_le u c hcol⟩
  | v :: vs, col, steps, hinv => by
    simp only [greedyLoop]
    set used := neighborColors G col v
    set c := mexPos used
    set col' := Function.update col v (some c)
    have hv_notMem : v ∉ vs := (List.nodup_cons.mp hinv.nodup).1
    have hvs_nodup : vs.Nodup := (List.nodup_cons.mp hinv.nodup).2
    have hc_pos : 1 ≤ c := one_le_mexPos used
    have hc_le : c ≤ G.degree v + 1 :=
      (mexPos_le_card_add_one used).trans
        (Nat.add_le_add_right (card_neighborColors_le_degree G col v) 1)
    have hinv' : GreedyInv G vs col' := by
      refine ⟨hvs_nodup, fun u => ?_, fun u w cu cw hadj hu hw => ?_, fun u cu hu => ?_⟩
      · by_cases huv : u = v
        · subst huv
          simp [col', hv_notMem]
        · rw [show col' u = col u from Function.update_of_ne huv _ _]
          have hmem := hinv.uncolored_iff u
          simp only [List.mem_cons, huv, false_or] at hmem
          exact hmem
      · by_cases huv : u = v
        · subst u
          have hwv : w ≠ v := (G.ne_of_adj hadj).symm
          dsimp only [col'] at hu hw
          rw [Function.update_self] at hu
          rw [Function.update_of_ne hwv] at hw
          obtain rfl := Option.some.inj hu
          intro heq
          subst heq
          exact mexPos_notMem used ((mem_neighborColors_iff G col v _).mpr ⟨w, hadj, hw⟩)
        · by_cases hwv : w = v
          · subst w
            dsimp only [col'] at hu hw
            rw [Function.update_of_ne huv] at hu
            rw [Function.update_self] at hw
            obtain rfl := Option.some.inj hw
            intro heq
            subst heq
            exact mexPos_notMem used ((mem_neighborColors_iff G col v _).mpr ⟨u, hadj.symm, hu⟩)
          · dsimp only [col'] at hu hw
            rw [Function.update_of_ne huv] at hu
            rw [Function.update_of_ne hwv] at hw
            exact hinv.valid u w cu cw hadj hu hw
      · by_cases huv : u = v
        · subst huv
          dsimp only [col'] at hu
          rw [Function.update_self] at hu
          obtain rfl := Option.some.inj hu
          exact ⟨hc_pos, hc_le⟩
        · dsimp only [col'] at hu
          rw [Function.update_of_ne huv] at hu
          exact hinv.pos_le u cu hu
    obtain ⟨hall, hval, hsteps⟩ := greedyLoop_preserves G vs col' (steps + G.degree v + c) hinv'
    refine ⟨hall, hval, ?_⟩
    have hsum : ∑ x ∈ (v :: vs).toFinset, (2 * G.degree x + 1) =
        (2 * G.degree v + 1) + ∑ x ∈ vs.toFinset, (2 * G.degree x + 1) := by
      rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hv_notMem)]
    rw [hsum]
    omega

/-- Bound on the color assigned to the `i`-th vertex of `order` in `greedyLoop`: it is at most
`min (G.degree v) i + 1` (the Welsh–Powell 1967 bound `[b5]`). -/
private theorem greedyLoop_getElem_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (rem : List V) (col : V → Option ℕ) (steps : ℕ),
      rem.Nodup →
      (∀ u, u ∈ rem ↔ col u = none) →
      ∀ (i : ℕ) (hi : i < rem.length) (c : ℕ),
        (greedyLoop G rem col steps).1 rem[i] = some c →
        c ≤ min (G.degree rem[i])
          ((Finset.univ.filter fun u : V => (col u).isSome).card + i) + 1
  | [], _, _, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | v :: vs, col, steps, hnodup, huncol, 0, _, c, hcol => by
    have hv_notMem : v ∉ vs := (List.nodup_cons.mp hnodup).1
    have hstay : ∀ (l : List V) (f : V → Option ℕ) (s : ℕ),
        v ∉ l → (greedyLoop G l f s).1 v = f v := by
      intro l
      induction l with
      | nil => intro f s _; rfl
      | cons x xs ih =>
        intro f s hnot
        have hxv : v ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
        have hxs : v ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
        dsimp only [greedyLoop]
        rw [ih _ _ hxs, Function.update_of_ne hxv]
    simp only [List.getElem_cons_zero, greedyLoop] at hcol ⊢
    rw [hstay vs _ _ hv_notMem, Function.update_self] at hcol
    obtain rfl := Option.some.inj hcol
    have h1 := card_neighborColors_le_degree G col v
    have h2 := card_neighborColors_le_card_colored G col v
    have h3 := mexPos_le_card_add_one (neighborColors G col v)
    omega
  | v :: vs, col, steps, hnodup, huncol, i + 1, hi, c, hcol => by
    have hv_notMem : v ∉ vs := (List.nodup_cons.mp hnodup).1
    have hvs_nodup : vs.Nodup := (List.nodup_cons.mp hnodup).2
    set col' := Function.update col v (some (mexPos (neighborColors G col v)))
    have huncol' : ∀ u, u ∈ vs ↔ col' u = none := fun u => by
      by_cases huv : u = v
      · subst huv; simp [col', hv_notMem]
      · rw [show col' u = col u from Function.update_of_ne huv _ _]
        simpa [huv] using huncol u
    have hcard_col' : (Finset.univ.filter fun u : V => (col' u).isSome).card =
        (Finset.univ.filter fun u : V => (col u).isSome).card + 1 := by
      have hv_none : col v = none := (huncol v).mp List.mem_cons_self
      have hset : (Finset.univ.filter fun u : V => (col' u).isSome) =
          insert v (Finset.univ.filter fun u : V => (col u).isSome) := by
        ext u
        by_cases huv : u = v
        · subst huv; simp [col']
        · simp [col', huv]
      rw [hset, Finset.card_insert_of_notMem (by simp [hv_none])]
    simp only [List.getElem_cons_succ, greedyLoop] at hcol ⊢
    have hih := greedyLoop_getElem_le G vs col' (steps + G.degree v +
      mexPos (neighborColors G col v)) hvs_nodup huncol' i (Nat.lt_of_succ_lt_succ hi) c hcol
    rw [hcard_col'] at hih
    omega

end SequentialGreedy

/-! ### Algorithm 2: Welsh–Powell Greedy Coloring -/

section WelshPowell

/-- Insert `x` into a non-increasing `deg`-sorted list `ys`, returning the updated list and the
exact number of pairwise degree comparisons performed. -/
@[expose]
def wpInsert {V : Type*} (deg : V → ℕ) (x : V) : List V → List V × ℕ
  | [] => ([x], 0)
  | y :: ys =>
    if deg y < deg x then (x :: y :: ys, 1)
    else
      let res := wpInsert deg x ys
      (y :: res.1, res.2 + 1)

theorem wpInsert_nil {V : Type*} (deg : V → ℕ) (x : V) :
    wpInsert deg x [] = ([x], 0) := rfl

theorem wpInsert_cons {V : Type*} (deg : V → ℕ) (x y : V) (ys : List V) :
    wpInsert deg x (y :: ys) =
      if deg y < deg x then (x :: y :: ys, 1)
      else
        let res := wpInsert deg x ys
        (y :: res.1, res.2 + 1) := rfl

private theorem wpInsert_perm {V : Type*} (deg : V → ℕ) (x : V) (ys : List V) :
    (wpInsert deg x ys).1.Perm (x :: ys) := by
  induction ys with
  | nil => simp [wpInsert]
  | cons y ys ih =>
    unfold wpInsert
    split_ifs
    · exact List.Perm.refl _
    · exact ((ih.cons y).trans (List.Perm.swap x y ys))

private theorem wpInsert_steps_le {V : Type*} (deg : V → ℕ) (x : V) (ys : List V) :
    (wpInsert deg x ys).2 ≤ ys.length := by
  induction ys with
  | nil => simp [wpInsert]
  | cons y ys ih =>
    unfold wpInsert
    split_ifs <;> simp only [List.length_cons] <;> omega

private theorem wpInsert_pairwise {V : Type*} (deg : V → ℕ) (x : V) (ys : List V)
    (hys : ys.Pairwise (fun u v => deg v ≤ deg u)) :
    (wpInsert deg x ys).1.Pairwise (fun u v => deg v ≤ deg u) := by
  induction ys with
  | nil => simp [wpInsert]
  | cons y ys ih =>
    unfold wpInsert
    split_ifs with hlt
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, hys⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact Nat.le_of_lt hlt
      · exact ((List.pairwise_cons.mp hys).1 z hmem).trans (Nat.le_of_lt hlt)
    · rw [List.pairwise_cons] at hys ⊢
      refine ⟨fun z hz => ?_, ih hys.2⟩
      have hmem := (wpInsert_perm deg x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hys_mem
      · omega
      · exact hys.1 z hys_mem

/-- Left-to-right insertion sort by non-increasing `deg`, accumulating exact pairwise degree
comparison steps. -/
@[expose]
def wpSortAux {V : Type*} (deg : V → ℕ) : List V → List V × ℕ → List V × ℕ
  | [], acc => acc
  | x :: xs, acc =>
    let r := wpInsert deg x acc.1
    wpSortAux deg xs (r.1, acc.2 + r.2)

theorem wpSortAux_nil {V : Type*} (deg : V → ℕ) (acc : List V × ℕ) :
    wpSortAux deg [] acc = acc := rfl

theorem wpSortAux_cons {V : Type*} (deg : V → ℕ) (x : V) (xs : List V) (acc : List V × ℕ) :
    wpSortAux deg (x :: xs) acc =
      let r := wpInsert deg x acc.1
      wpSortAux deg xs (r.1, acc.2 + r.2) := rfl

private theorem wpSortAux_perm {V : Type*} (deg : V → ℕ) :
    ∀ (xs : List V) (acc : List V × ℕ), (wpSortAux deg xs acc).1.Perm (xs ++ acc.1)
  | [], acc => List.Perm.refl _
  | x :: xs, acc => by
    dsimp only [wpSortAux]
    exact (wpSortAux_perm deg xs _).trans
      ((List.Perm.append_left xs (wpInsert_perm deg x acc.1)).trans List.perm_middle)

private theorem wpSortAux_pairwise {V : Type*} (deg : V → ℕ) :
    ∀ (xs : List V) (acc : List V × ℕ),
      acc.1.Pairwise (fun u v => deg v ≤ deg u) →
      (wpSortAux deg xs acc).1.Pairwise (fun u v => deg v ≤ deg u)
  | [], _, hacc => hacc
  | x :: xs, acc, hacc =>
    wpSortAux_pairwise deg xs _ (wpInsert_pairwise deg x acc.1 hacc)

private theorem wpSortAux_steps_le {V : Type*} (deg : V → ℕ) :
    ∀ (xs : List V) (acc : List V × ℕ),
      (wpSortAux deg xs acc).2 ≤
        acc.2 + xs.length * acc.1.length + xs.length * (xs.length - 1) / 2
  | [], acc => by simp [wpSortAux]
  | x :: xs, acc => by
    dsimp only [wpSortAux]
    have hih := wpSortAux_steps_le deg xs
      ((wpInsert deg x acc.1).1, acc.2 + (wpInsert deg x acc.1).2)
    have hlen : (wpInsert deg x acc.1).1.length = acc.1.length + 1 := by
      simpa using (wpInsert_perm deg x acc.1).length_eq
    have hst : (wpInsert deg x acc.1).2 ≤ acc.1.length := wpInsert_steps_le deg x acc.1
    rw [hlen] at hih
    have hdiv : 2 * xs.length + xs.length * (xs.length - 1) = (xs.length + 1) * xs.length := by
      cases hm : xs.length with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    have htri : xs.length + xs.length * (xs.length - 1) / 2 =
        (xs.length + 1) * xs.length / 2 := by
      rw [← hdiv, Nat.mul_add_div (by omega)]
    have hdist : (xs.length + 1) * acc.1.length = xs.length * acc.1.length + acc.1.length := by
      ring
    have hk : xs.length * (acc.1.length + 1) = xs.length * acc.1.length + xs.length := by ring
    simp only [List.length_cons, Nat.add_sub_cancel]
    omega

/-- Insertion sort on `List.finRange n` in non-increasing degree order, returning the sorted
vertex list together with the exact number of pairwise degree comparisons (`≤ n(n-1)/2`). -/
@[expose]
def welshPowellSort {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n) × ℕ :=
  wpSortAux (fun v => G.degree v) (List.finRange n) ([], 0)

theorem welshPowellSort_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    welshPowellSort G = wpSortAux (fun v => G.degree v) (List.finRange n) ([], 0) := rfl

/-- Exact comparison-count bound for `welshPowellSort G`: at most `n * (n - 1) / 2` degree
comparisons. -/
theorem welshPowellSort_steps_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (welshPowellSort G).2 ≤ n * (n - 1) / 2 := by
  simpa [welshPowellSort, List.length_finRange] using
    wpSortAux_steps_le (fun v => G.degree v) (List.finRange n) ([], 0)

/-- Degree-descending vertex ordering for Welsh–Powell (`main.tex:352`):
`deg(v₁) ≥ deg(v₂) ≥ … ≥ deg(vₙ)`. -/
@[expose]
def welshPowellOrder {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (Fin n) :=
  (welshPowellSort G).1

theorem welshPowellOrder_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    welshPowellOrder G = (welshPowellSort G).1 := rfl

/-- `welshPowellOrder G` is a permutation of `List.finRange n`. -/
theorem welshPowellOrder_perm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (welshPowellOrder G).Perm (List.finRange n) := by
  simpa [welshPowellOrder, welshPowellSort] using
    wpSortAux_perm (fun v => G.degree v) (List.finRange n) ([], 0)

/-- `welshPowellOrder G` has no duplicate vertices. -/
theorem welshPowellOrder_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (welshPowellOrder G).Nodup :=
  (welshPowellOrder_perm G).nodup_iff.mpr (List.nodup_finRange n)

/-- Every vertex belongs to `welshPowellOrder G`. -/
theorem mem_welshPowellOrder {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    v ∈ welshPowellOrder G :=
  (welshPowellOrder_perm G).mem_iff.mpr (List.mem_finRange v)

/-- `welshPowellOrder G` has length `n`. -/
theorem length_welshPowellOrder {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (welshPowellOrder G).length = n := by
  rw [(welshPowellOrder_perm G).length_eq, List.length_finRange]

/-- Line 1 of Algorithm 2 (`main.tex:352`): vertices in `welshPowellOrder G` are sorted in
non-increasing order of degree (`deg(v_i) ≥ deg(v_j)` for `i < j`). -/
theorem welshPowellOrder_pairwise_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (welshPowellOrder G).Pairwise (fun u v => G.degree v ≤ G.degree u) :=
  wpSortAux_pairwise (fun v => G.degree v) (List.finRange n) ([], 0) List.Pairwise.nil

/-- **Algorithm 2** (`main.tex:346-359`): runs Welsh–Powell greedy coloring on
`G : SimpleGraph (Fin n)`, returning both the coloring `χ : Fin n → ℤ⁺` and total elementary
step count (exact insertion-sort degree comparisons plus greedy loop steps). -/
@[expose]
def welshPowell {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    GreedyColoringResult (Fin n) :=
  let out := greedyLoop G (welshPowellOrder G) (fun _ => none) (welshPowellSort G).2
  { coloring := fun v => (out.1 v).getD 0
    steps := out.2 }

/-- The vertex coloring produced by Algorithm 2 (Welsh–Powell). -/
@[expose]
def welshPowellColoring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Fin n → ℕ :=
  (welshPowell G).coloring

private theorem welshPowell_init_inv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    GreedyInv G (welshPowellOrder G) (fun _ => none) :=
  ⟨welshPowellOrder_nodup G, fun u => ⟨fun _ => rfl, fun _ => mem_welshPowellOrder G u⟩,
    fun _ _ _ _ _ h _ => (by cases h), fun _ _ h => (by cases h)⟩

/-- Every vertex receives a positive integer color `≥ 1` from Welsh–Powell (`main.tex:351`). -/
theorem welshPowellColoring_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    1 ≤ welshPowellColoring G v := by
  obtain ⟨hall, _, _⟩ :=
    greedyLoop_preserves G _ _ (welshPowellSort G).2 (welshPowell_init_inv G)
  obtain ⟨c, hc, hpos, _⟩ := hall v
  simpa [welshPowellColoring, welshPowell, hc] using hpos

/-- Welsh–Powell produces a valid proper graph coloring (`main.tex:351`). -/
theorem welshPowellColoring_valid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) :
    welshPowellColoring G u ≠ welshPowellColoring G v := by
  obtain ⟨hall, hval, _⟩ :=
    greedyLoop_preserves G _ _ (welshPowellSort G).2 (welshPowell_init_inv G)
  obtain ⟨cu, hcu, _, _⟩ := hall u
  obtain ⟨cv, hcv, _, _⟩ := hall v
  simpa [welshPowellColoring, welshPowell, hcu, hcv] using hval u v cu cv huv hcu hcv

/-- Every vertex `v` receives a color at most `deg(v) + 1` under Welsh–Powell. -/
theorem welshPowellColoring_le_degree_add_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    welshPowellColoring G v ≤ G.degree v + 1 := by
  obtain ⟨hall, _, _⟩ :=
    greedyLoop_preserves G _ _ (welshPowellSort G).2 (welshPowell_init_inv G)
  obtain ⟨c, hc, _, hle⟩ := hall v
  simpa [welshPowellColoring, welshPowell, hc] using hle

/-- **Approximation guarantee for Welsh–Powell** (`main.tex:361`): every vertex receives a color in
`{1, …, Δ(G) + 1}`. -/
theorem welshPowellColoring_le_maxDegree_add_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    welshPowellColoring G v ≤ G.maxDegree + 1 :=
  (welshPowellColoring_le_degree_add_one G v).trans
    (Nat.add_le_add_right (G.degree_le_maxDegree v) 1)

/-- **Welsh–Powell distinct-color count bound** (`main.tex:361`): Welsh–Powell uses at most
`Δ(G) + 1` distinct colors. -/
theorem card_image_welshPowellColoring_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Finset.univ.image (welshPowellColoring G)).card ≤ G.maxDegree + 1 := by
  have hsub : Finset.univ.image (welshPowellColoring G) ⊆ Finset.Icc 1 (G.maxDegree + 1) := by
    intro c hc
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_Icc.mpr
      ⟨welshPowellColoring_pos G v, welshPowellColoring_le_maxDegree_add_one G v⟩
  calc (Finset.univ.image (welshPowellColoring G)).card
      ≤ (Finset.Icc 1 (G.maxDegree + 1)).card := Finset.card_le_card hsub
    _ = G.maxDegree + 1 := by simp

/-- **Sharpened Welsh–Powell bound** (`[b5]`, Welsh & Powell 1967): the `i`-th vertex in the
degree-descending ordering receives a color at most `min (deg(v_i)) i + 1`. -/
theorem welshPowellColoring_getElem_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : ℕ) (hi : i < (welshPowellOrder G).length) :
    welshPowellColoring G ((welshPowellOrder G)[i]) ≤
      min (G.degree ((welshPowellOrder G)[i])) i + 1 := by
  obtain ⟨hall, _, _⟩ :=
    greedyLoop_preserves G _ _ (welshPowellSort G).2 (welshPowell_init_inv G)
  obtain ⟨c, hc, _, _⟩ := hall ((welshPowellOrder G)[i])
  have hbound := greedyLoop_getElem_le G (welshPowellOrder G) (fun _ => none)
    (welshPowellSort G).2
    (welshPowellOrder_nodup G) (fun u => ⟨fun _ => rfl, fun _ => mem_welshPowellOrder G u⟩)
    i hi c hc
  simpa [welshPowellColoring, welshPowell, hc] using hbound

/-- Package `welshPowellColoring G` as a Mathlib `G.Coloring (Fin (G.maxDegree + 1))`. -/
def welshPowellToColoring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.Coloring (Fin (G.maxDegree + 1)) :=
  SimpleGraph.Coloring.mk
    (fun v => ⟨welshPowellColoring G v - 1, by
      have hpos := welshPowellColoring_pos G v
      have hle := welshPowellColoring_le_maxDegree_add_one G v
      omega⟩)
    fun {u v} huv heq => by
      have hu := welshPowellColoring_pos G u
      have hv := welshPowellColoring_pos G v
      have hval : welshPowellColoring G u - 1 = welshPowellColoring G v - 1 :=
        congrArg Fin.val heq
      exact welshPowellColoring_valid G huv (by omega)

/-- Welsh–Powell yields a valid 1-indexed `(Δ(G) + 1)`-slot schedule for the corresponding Course
Scheduling instance (`CourseConflict.ofSimpleGraph G`). -/
theorem welshPowell_isValidSlotAssignment {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (CourseConflict.ofSimpleGraph G).IsValidSlotAssignment (G.maxDegree + 1)
      (welshPowellColoring G) :=
  (isValidSlotAssignment_ofSimpleGraph_iff G (G.maxDegree + 1) (welshPowellColoring G)).mpr
    ⟨fun v => ⟨welshPowellColoring_pos G v, welshPowellColoring_le_maxDegree_add_one G v⟩,
      fun _ _ huv => welshPowellColoring_valid G huv⟩

/-- **Time complexity bound for Welsh–Powell** (`main.tex:363`): total elementary operations are
bounded by `n² + 4m + n`, i.e., `O(n² + m)` where `n = |V|` and `m = |E|`. -/
theorem welshPowellSteps_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (welshPowell G).steps ≤ n ^ 2 + 4 * G.edgeFinset.card + n := by
  obtain ⟨_, _, hsteps⟩ :=
    greedyLoop_preserves G _ _ (welshPowellSort G).2 (welshPowell_init_inv G)
  have hfinset : (welshPowellOrder G).toFinset = Finset.univ := by
    ext v
    simp [mem_welshPowellOrder G v]
  rw [hfinset] at hsteps
  have hsum : ∑ v : Fin n, (2 * G.degree v + 1) = 4 * G.edgeFinset.card + n := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  rw [hsum] at hsteps
  have hsort : (welshPowellSort G).2 ≤ n ^ 2 := by
    have hs := welshPowellSort_steps_le G
    have htri : n * (n - 1) / 2 ≤ n * n :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    rw [Nat.pow_two]
    exact hs.trans htri
  change (greedyLoop G (welshPowellOrder G) (fun _ => none) (welshPowellSort G).2).2 ≤ _
  omega

/-- Minimum time slots for a course conflict graph `G` never exceed `Δ(G) + 1`, bridging
`CourseConflict.minTimeSlots` directly to `SimpleGraph.chromaticNumber_le_maxDegree_add_one`
(`main.tex:361`). -/
theorem minTimeSlots_ofSimpleGraph_le_maxDegree_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (CourseConflict.ofSimpleGraph G).minTimeSlots ≤ G.maxDegree + 1 := by
  rw [minTimeSlots_ofSimpleGraph]
  exact G.chromaticNumber_le_maxDegree_add_one

end WelshPowell

/-! ### Algorithm 3: DSatur Coloring -/

section DSatur

/-- Lexicographic strict preference `(sat[u], deg(u)) > (sat[v], deg(v))` for DSatur vertex
selection (Algorithm 3, line 4, `main.tex:378`). -/
@[expose]
def dsaturBetter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sat : Fin n → ℕ) (u v : Fin n) : Bool :=
  decide (sat v < sat u ∨ (sat v = sat u ∧ G.degree v < G.degree u))

theorem dsaturBetter_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sat : Fin n → ℕ) (u v : Fin n) :
    dsaturBetter G sat u v =
      decide (sat v < sat u ∨ (sat v = sat u ∧ G.degree v < G.degree u)) := rfl

/-- Scan a nonempty list `best :: us` to select a vertex maximizing `(sat[u], deg(u))`
(`arg max_{u ∈ U} (sat[u], deg(u))`, Algorithm 3, line 4, `main.tex:378`). -/
@[expose]
def dsaturPick {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sat : Fin n → ℕ) : Fin n → List (Fin n) → Fin n
  | best, [] => best
  | best, u :: us =>
    if dsaturBetter G sat u best then dsaturPick G sat u us else dsaturPick G sat best us

theorem dsaturPick_nil {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sat : Fin n → ℕ) (best : Fin n) :
    dsaturPick G sat best [] = best := rfl

theorem dsaturPick_cons {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sat : Fin n → ℕ) (best u : Fin n) (us : List (Fin n)) :
    dsaturPick G sat best (u :: us) =
      if dsaturBetter G sat u best then dsaturPick G sat u us else dsaturPick G sat best us := rfl

/-- `dsaturPick` always returns a member of `best :: us`. -/
theorem dsaturPick_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sat : Fin n → ℕ) (best : Fin n) (us : List (Fin n)) :
    dsaturPick G sat best us ∈ best :: us := by
  induction us generalizing best with
  | nil => simp [dsaturPick]
  | cons u us ih =>
    unfold dsaturPick
    split_ifs
    · exact List.mem_cons_of_mem best (ih u)
    · rcases List.mem_cons.mp (ih best) with hEq | hmem
      · rw [hEq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem u hmem)

/-- `dsaturPick` maximizes `(sat[u], deg(u))` lexicographically over all vertices in `best :: us`
(`main.tex:378`). -/
theorem dsaturPick_isMax {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sat : Fin n → ℕ) (best : Fin n) (us : List (Fin n)) :
    ∀ u ∈ best :: us,
      sat u < sat (dsaturPick G sat best us) ∨
        (sat u = sat (dsaturPick G sat best us) ∧
          G.degree u ≤ G.degree (dsaturPick G sat best us)) := by
  induction us generalizing best with
  | nil =>
    intro u hu
    rw [List.mem_singleton] at hu
    rw [hu]
    exact Or.inr ⟨rfl, le_rfl⟩
  | cons w ws ih =>
    intro u hu
    by_cases hbet : dsaturBetter G sat w best = true
    · have hp : dsaturPick G sat best (w :: ws) = dsaturPick G sat w ws := by
        simp [dsaturPick, hbet]
      rw [hp]
      simp only [dsaturBetter, decide_eq_true_eq] at hbet
      rcases List.mem_cons.mp hu with hEq | hrest
      · rw [hEq]
        have hw := ih w w List.mem_cons_self
        omega
      · exact ih w u hrest
    · have hp : dsaturPick G sat best (w :: ws) = dsaturPick G sat best ws := by
        simp [dsaturPick, hbet]
      rw [hp]
      simp only [dsaturBetter, decide_eq_true_eq, not_or, not_lt, not_and] at hbet
      rcases List.mem_cons.mp hu with hEq | hrest
      · rw [hEq]
        exact ih best best List.mem_cons_self
      · rcases List.mem_cons.mp hrest with hEq | hws
        · rw [hEq]
          have hb := ih best best List.mem_cons_self
          omega
        · exact ih best u (List.mem_cons_of_mem best hws)

/-- Main `while U ≠ ∅` loop of **Algorithm 3 (DSatur)** (`main.tex:377-386`):
dynamically selects `v = argmax_{u ∈ U} (sat[u], deg(u))`, colors `v` with the smallest unused
positive color, removes `v` from `U`, updates neighbor saturation sets in `U`, and accumulates the
exact operation count (`|U|` argmax comparisons + `deg(v)` used-color scan + `c` mex probes +
`deg(v)` saturation updates). Structurally recursive on `fuel` (initialized to `|V| = n`). -/
@[expose]
def dsaturLoop {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → List (Fin n) → (Fin n → Option ℕ) → (Fin n → Finset ℕ) → ℕ → GreedyColoringResult (Fin n)
  | 0, _, col, _, steps =>
    { coloring := fun v => (col v).getD 0
      steps := steps }
  | _ + 1, [], col, _, steps =>
    { coloring := fun v => (col v).getD 0
      steps := steps }
  | fuel + 1, u₀ :: us, col, satColors, steps =>
    let v := dsaturPick G (fun u => (satColors u).card) u₀ us
    let used := neighborColors G col v
    let c := mexPos used
    let col' := Function.update col v (some c)
    let rem := (u₀ :: us).erase v
    let satColors' := fun u =>
      if u ∈ rem ∧ G.Adj v u then insert c (satColors u) else satColors u
    let stepWork := (u₀ :: us).length + G.degree v + c + G.degree v
    dsaturLoop G fuel rem col' satColors' (steps + stepWork)

theorem dsaturLoop_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (uncolored : List (Fin n)) (col : Fin n → Option ℕ) (satColors : Fin n → Finset ℕ)
    (steps : ℕ) :
    dsaturLoop G 0 uncolored col satColors steps =
      { coloring := fun v => (col v).getD 0, steps := steps } := rfl

theorem dsaturLoop_succ_nil {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fuel : ℕ) (col : Fin n → Option ℕ) (satColors : Fin n → Finset ℕ) (steps : ℕ) :
    dsaturLoop G (fuel + 1) [] col satColors steps =
      { coloring := fun v => (col v).getD 0, steps := steps } := rfl

theorem dsaturLoop_succ_cons {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fuel : ℕ) (u₀ : Fin n) (us : List (Fin n)) (col : Fin n → Option ℕ)
    (satColors : Fin n → Finset ℕ) (steps : ℕ) :
    dsaturLoop G (fuel + 1) (u₀ :: us) col satColors steps =
      let v := dsaturPick G (fun u => (satColors u).card) u₀ us
      let used := neighborColors G col v
      let c := mexPos used
      let col' := Function.update col v (some c)
      let rem := (u₀ :: us).erase v
      let satColors' := fun u =>
        if u ∈ rem ∧ G.Adj v u then insert c (satColors u) else satColors u
      let stepWork := (u₀ :: us).length + G.degree v + c + G.degree v
      dsaturLoop G fuel rem col' satColors' (steps + stepWork) := rfl

/-- **Algorithm 3 (DSatur Coloring)** (`main.tex:369-388`): initializes
saturation sets to `∅` (`sat[v] = 0`) and `U = V`, then runs `dsaturLoop` for `n` steps. -/
@[expose]
def dsatur {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    GreedyColoringResult (Fin n) :=
  dsaturLoop G n (List.finRange n) (fun _ => none) (fun _ => ∅) 0

theorem dsatur_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    dsatur G = dsaturLoop G n (List.finRange n) (fun _ => none) (fun _ => ∅) 0 := rfl

/-- The vertex coloring produced by Algorithm 3 (DSatur). -/
@[expose]
def dsaturColoring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Fin n → ℕ :=
  (dsatur G).coloring

theorem dsaturColoring_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    dsaturColoring G = (dsatur G).coloring := rfl

private structure DSaturInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (uncolored : List (Fin n)) (col : Fin n → Option ℕ) (satColors : Fin n → Finset ℕ) : Prop where
  nodup : uncolored.Nodup
  uncolored_iff : ∀ u : Fin n, u ∈ uncolored ↔ col u = none
  valid : ∀ u w cu cw, G.Adj u w → col u = some cu → col w = some cw → cu ≠ cw
  pos_le : ∀ u c, col u = some c → 1 ≤ c ∧ c ≤ G.degree u + 1
  sat_eq : ∀ u ∈ uncolored, satColors u = neighborColors G col u

private theorem dsaturLoop_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (uncolored : List (Fin n)) (col : Fin n → Option ℕ)
      (satColors : Fin n → Finset ℕ) (steps : ℕ),
      uncolored.length = k →
      DSaturInv G uncolored col satColors →
      let res := dsaturLoop G k uncolored col satColors steps
      (∀ v, 1 ≤ res.coloring v ∧ res.coloring v ≤ G.degree v + 1) ∧
        (∀ u v, G.Adj u v → res.coloring u ≠ res.coloring v) ∧
        res.steps ≤ steps + k * (k + 1) / 2 + ∑ v ∈ uncolored.toFinset, (3 * G.degree v + 1)
  | 0, uncolored, col, satColors, steps, hlen, hinv => by
    obtain rfl : uncolored = [] := List.eq_nil_of_length_eq_zero hlen
    simp only [dsaturLoop, Nat.zero_mul, Nat.zero_div, add_zero, List.toFinset_nil,
      Finset.sum_empty]
    refine ⟨fun v => ?_, fun u v huv => ?_, le_rfl⟩
    · cases hcol : col v with
      | none => exact absurd ((hinv.uncolored_iff v).mpr hcol) (by simp)
      | some c => simpa using hinv.pos_le v c hcol
    · cases hu : col u with
      | none => exact absurd ((hinv.uncolored_iff u).mpr hu) (by simp)
      | some cu =>
        cases hv : col v with
        | none => exact absurd ((hinv.uncolored_iff v).mpr hv) (by simp)
        | some cv => simpa using hinv.valid u v cu cv huv hu hv
  | k + 1, uncolored, col, satColors, steps, hlen, hinv => by
    rcases uncolored with _ | ⟨u₀, us⟩
    · simp at hlen
    simp only [dsaturLoop]
    set v := dsaturPick G (fun u => (satColors u).card) u₀ us
    have hv_mem : v ∈ u₀ :: us := dsaturPick_mem G (fun u => (satColors u).card) u₀ us
    set used := neighborColors G col v
    set c := mexPos used
    set col' := Function.update col v (some c)
    set rem := (u₀ :: us).erase v
    set satColors' := fun u =>
      if u ∈ rem ∧ G.Adj v u then insert c (satColors u) else satColors u
    have hrem_len : rem.length = k := by
      have h1 : rem.length = (u₀ :: us).length - 1 := List.length_erase_of_mem hv_mem
      omega
    have hrem_nodup : rem.Nodup := hinv.nodup.erase v
    have hmem_rem : ∀ u, u ∈ rem ↔ u ≠ v ∧ u ∈ u₀ :: us := fun u =>
      hinv.nodup.mem_erase_iff
    have hc_pos : 1 ≤ c := one_le_mexPos used
    have hc_le : c ≤ G.degree v + 1 :=
      (mexPos_le_card_add_one used).trans
        (Nat.add_le_add_right (card_neighborColors_le_degree G col v) 1)
    have hinv' : DSaturInv G rem col' satColors' := by
      refine ⟨hrem_nodup, fun u => ?_, fun u w cu cw hadj hu hw => ?_, fun u cu hu => ?_,
        fun u hu => ?_⟩
      · rw [hmem_rem u]
        by_cases huv : u = v
        · subst huv; simp [col']
        · rw [show col' u = col u from Function.update_of_ne huv _ _]
          simp [huv, hinv.uncolored_iff u]
      · by_cases huv : u = v
        · subst u
          have hwv : w ≠ v := (G.ne_of_adj hadj).symm
          dsimp only [col'] at hu hw
          rw [Function.update_self] at hu
          rw [Function.update_of_ne hwv] at hw
          obtain rfl := Option.some.inj hu
          intro heq
          subst heq
          exact mexPos_notMem used ((mem_neighborColors_iff G col v _).mpr ⟨w, hadj, hw⟩)
        · by_cases hwv : w = v
          · subst w
            dsimp only [col'] at hu hw
            rw [Function.update_of_ne huv] at hu
            rw [Function.update_self] at hw
            obtain rfl := Option.some.inj hw
            intro heq
            subst heq
            exact mexPos_notMem used ((mem_neighborColors_iff G col v _).mpr ⟨u, hadj.symm, hu⟩)
          · dsimp only [col'] at hu hw
            rw [Function.update_of_ne huv] at hu
            rw [Function.update_of_ne hwv] at hw
            exact hinv.valid u w cu cw hadj hu hw
      · by_cases huv : u = v
        · subst huv
          dsimp only [col'] at hu
          rw [Function.update_self] at hu
          obtain rfl := Option.some.inj hu
          exact ⟨hc_pos, hc_le⟩
        · dsimp only [col'] at hu
          rw [Function.update_of_ne huv] at hu
          exact hinv.pos_le u cu hu
      · have hu_orig : u ∈ u₀ :: us := ((hmem_rem u).mp hu).2
        have hsat_u : satColors u = neighborColors G col u := hinv.sat_eq u hu_orig
        ext x
        by_cases hadj : G.Adj v u
        · simp only [satColors', hu, hadj, and_self, ↓reduceIte, Finset.mem_insert, hsat_u,
            mem_neighborColors_iff]
          constructor
          · rintro (rfl | ⟨w, huw, hw⟩)
            · exact ⟨v, hadj.symm, Function.update_self v (some c) col⟩
            · by_cases hwv : w = v
              · subst hwv
                have hv_none : col v = none := (hinv.uncolored_iff v).mp hv_mem
                rw [hv_none] at hw
                cases hw
              · exact ⟨w, huw, by dsimp only [col']; rw [Function.update_of_ne hwv]; exact hw⟩
          · rintro ⟨w, huw, hw⟩
            by_cases hwv : w = v
            · subst hwv
              dsimp only [col'] at hw
              rw [Function.update_self] at hw
              exact Or.inl (Option.some.inj hw).symm
            · dsimp only [col'] at hw
              rw [Function.update_of_ne hwv] at hw
              exact Or.inr ⟨w, huw, hw⟩
        · simp only [satColors', hu, hadj, and_false, ↓reduceIte, hsat_u, mem_neighborColors_iff]
          constructor
          · rintro ⟨w, huw, hw⟩
            by_cases hwv : w = v
            · subst hwv; exact absurd huw.symm hadj
            · exact ⟨w, huw, by dsimp only [col']; rw [Function.update_of_ne hwv]; exact hw⟩
          · rintro ⟨w, huw, hw⟩
            by_cases hwv : w = v
            · subst hwv; exact absurd huw.symm hadj
            · dsimp only [col'] at hw
              rw [Function.update_of_ne hwv] at hw
              exact ⟨w, huw, hw⟩
    obtain ⟨hcol_bd, hvalid, hsteps⟩ := dsaturLoop_spec G k rem col' satColors'
      (steps + ((u₀ :: us).length + G.degree v + c + G.degree v)) hrem_len hinv'
    refine ⟨hcol_bd, hvalid, ?_⟩
    have htoFinset : (u₀ :: us).toFinset = insert v rem.toFinset := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_insert, hmem_rem]
      by_cases hxv : x = v
      · subst hxv; simp [hv_mem]
      · simp [hxv]
    have hv_notMem_rem : v ∉ rem.toFinset := by
      simp [List.mem_toFinset, hmem_rem]
    have hsum : ∑ x ∈ (u₀ :: us).toFinset, (3 * G.degree x + 1) =
        (3 * G.degree v + 1) + ∑ x ∈ rem.toFinset, (3 * G.degree x + 1) := by
      rw [htoFinset, Finset.sum_insert hv_notMem_rem]
    have htri : (k + 1) + k * (k + 1) / 2 = (k + 1) * (k + 1 + 1) / 2 := by
      have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      obtain ⟨t, ht⟩ := heven
      have heven2 : (k + 1) * (k + 1 + 1) = 2 * (t + k + 1) := by linarith
      rw [ht, heven2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
      omega
    rw [hsum]
    rw [hlen] at hsteps ⊢
    omega

private theorem dsatur_init_inv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DSaturInv G (List.finRange n) (fun _ => none) (fun _ => ∅) := by
  refine ⟨List.nodup_finRange n, fun u => ⟨fun _ => rfl, fun _ => List.mem_finRange u⟩,
    fun _ _ _ _ _ h _ => (by cases h), fun _ _ h => (by cases h), fun u _ => ?_⟩
  ext x
  simp [mem_neighborColors_iff]

/-- Every vertex receives a positive integer color `≥ 1` from DSatur (`main.tex:374`). -/
theorem dsaturColoring_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    1 ≤ dsaturColoring G v :=
  ((dsaturLoop_spec G n (List.finRange n) (fun _ => none) (fun _ => ∅) 0
    (List.length_finRange) (dsatur_init_inv G)).1 v).1

/-- DSatur produces a valid proper graph coloring (`main.tex:374`). -/
theorem dsaturColoring_valid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) :
    dsaturColoring G u ≠ dsaturColoring G v :=
  (dsaturLoop_spec G n (List.finRange n) (fun _ => none) (fun _ => ∅) 0
    (List.length_finRange) (dsatur_init_inv G)).2.1 u v huv

/-- Every vertex `v` receives a color at most `deg(v) + 1` under DSatur. -/
theorem dsaturColoring_le_degree_add_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    dsaturColoring G v ≤ G.degree v + 1 :=
  ((dsaturLoop_spec G n (List.finRange n) (fun _ => none) (fun _ => ∅) 0
    (List.length_finRange) (dsatur_init_inv G)).1 v).2

/-- **Approximation guarantee for DSatur** (`main.tex:392`): every vertex receives a color in
`{1, …, Δ(G) + 1}`. -/
theorem dsaturColoring_le_maxDegree_add_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    dsaturColoring G v ≤ G.maxDegree + 1 :=
  (dsaturColoring_le_degree_add_one G v).trans
    (Nat.add_le_add_right (G.degree_le_maxDegree v) 1)

/-- **DSatur distinct-color count bound** (`main.tex:392`): DSatur uses at most `Δ(G) + 1` distinct
colors. -/
theorem card_image_dsaturColoring_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Finset.univ.image (dsaturColoring G)).card ≤ G.maxDegree + 1 := by
  have hsub : Finset.univ.image (dsaturColoring G) ⊆ Finset.Icc 1 (G.maxDegree + 1) := by
    intro c hc
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_Icc.mpr ⟨dsaturColoring_pos G v, dsaturColoring_le_maxDegree_add_one G v⟩
  calc (Finset.univ.image (dsaturColoring G)).card
      ≤ (Finset.Icc 1 (G.maxDegree + 1)).card := Finset.card_le_card hsub
    _ = G.maxDegree + 1 := by simp

/-- Package `dsaturColoring G` as a Mathlib `G.Coloring (Fin (G.maxDegree + 1))`. -/
def dsaturToColoring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.Coloring (Fin (G.maxDegree + 1)) :=
  SimpleGraph.Coloring.mk
    (fun v => ⟨dsaturColoring G v - 1, by
      have hpos := dsaturColoring_pos G v
      have hle := dsaturColoring_le_maxDegree_add_one G v
      omega⟩)
    fun {u v} huv heq => by
      have hu := dsaturColoring_pos G u
      have hv := dsaturColoring_pos G v
      have hval : dsaturColoring G u - 1 = dsaturColoring G v - 1 := congrArg Fin.val heq
      exact dsaturColoring_valid G huv (by omega)

/-- DSatur yields a valid 1-indexed `(Δ(G) + 1)`-slot schedule for the corresponding Course
Scheduling instance (`CourseConflict.ofSimpleGraph G`). -/
theorem dsatur_isValidSlotAssignment {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (CourseConflict.ofSimpleGraph G).IsValidSlotAssignment (G.maxDegree + 1)
      (dsaturColoring G) :=
  (isValidSlotAssignment_ofSimpleGraph_iff G (G.maxDegree + 1) (dsaturColoring G)).mpr
    ⟨fun v => ⟨dsaturColoring_pos G v, dsaturColoring_le_maxDegree_add_one G v⟩,
      fun _ _ huv => dsaturColoring_valid G huv⟩

/-- **Time complexity bound for DSatur** (`main.tex:390`): total elementary operations are bounded
by `n(n + 1)/2 + 6m + n`, i.e., `O(n² + m)` where `n = |V|` and `m = |E|`. -/
theorem dsaturSteps_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (dsatur G).steps ≤ n * (n + 1) / 2 + 6 * G.edgeFinset.card + n := by
  have hsteps := (dsaturLoop_spec G n (List.finRange n) (fun _ => none) (fun _ => ∅) 0
    (List.length_finRange) (dsatur_init_inv G)).2.2
  have hfinset : (List.finRange n).toFinset = Finset.univ := by
    ext v
    simp
  rw [hfinset] at hsteps
  have hsum : ∑ v : Fin n, (3 * G.degree v + 1) = 6 * G.edgeFinset.card + n := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  rw [hsum] at hsteps
  change (dsaturLoop G n (List.finRange n) (fun _ => none) (fun _ => ∅) 0).steps ≤ _
  omega

end DSatur

/-! ### Non-Degenerate Intended-Domain Witness (DSatur Strictly Beats Welsh–Powell) -/

section Witness

/-- Concrete 8-vertex bipartite tree (path `0-1-2-3` with two leaves attached to `0` (`4, 5`) and
two leaves attached to `3` (`6, 7`)) separating Welsh–Powell from DSatur (`main.tex:392`):
vertices `0` and `3` both have maximum degree `3` and are non-adjacent, so Welsh–Powell colors
both with color `1` and is forced to use `3` colors on `{1, 2}`, whereas DSatur finds an optimal
`2`-coloring. -/
@[expose]
def dsaturBeatsWelshPowellGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v =>
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 5) ∨
      (u = 3 ∧ v = 6) ∨ (u = 3 ∧ v = 7)

instance instDecidableRelDsaturBeatsWelshPowell :
    DecidableRel dsaturBeatsWelshPowellGraph.Adj := fun u v => by
  dsimp only [dsaturBeatsWelshPowellGraph, SimpleGraph.fromRel]
  infer_instance

private theorem dsaturBeats_neighborFinset :
    dsaturBeatsWelshPowellGraph.neighborFinset 0 = {1, 4, 5} ∧
      dsaturBeatsWelshPowellGraph.neighborFinset 1 = {0, 2} ∧
      dsaturBeatsWelshPowellGraph.neighborFinset 2 = {1, 3} ∧
      dsaturBeatsWelshPowellGraph.neighborFinset 3 = {2, 6, 7} ∧
      dsaturBeatsWelshPowellGraph.neighborFinset 4 = {0} ∧
      dsaturBeatsWelshPowellGraph.neighborFinset 5 = {0} ∧
      dsaturBeatsWelshPowellGraph.neighborFinset 6 = {3} ∧
      dsaturBeatsWelshPowellGraph.neighborFinset 7 = {3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton];
      fin_cases u <;> decide)

private theorem dsaturBeats_degree :
    dsaturBeatsWelshPowellGraph.degree 0 = 3 ∧
      dsaturBeatsWelshPowellGraph.degree 1 = 2 ∧
      dsaturBeatsWelshPowellGraph.degree 2 = 2 ∧
      dsaturBeatsWelshPowellGraph.degree 3 = 3 ∧
      dsaturBeatsWelshPowellGraph.degree 4 = 1 ∧
      dsaturBeatsWelshPowellGraph.degree 5 = 1 ∧
      dsaturBeatsWelshPowellGraph.degree 6 = 1 ∧
      dsaturBeatsWelshPowellGraph.degree 7 = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := dsaturBeats_neighborFinset
  simp only [← SimpleGraph.card_neighborFinset_eq_degree, h0, h1, h2, h3, h4, h5, h6, h7]
  decide

private theorem dsaturLoop_step_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (u₀ : Fin n) (us : List (Fin n)) (col : Fin n → Option ℕ)
    (sat : Fin n → Finset ℕ) (steps : ℕ)
    (v : Fin n) (hv : dsaturPick G (fun u => (sat u).card) u₀ us = v)
    (c : ℕ) (hc : mexPos (neighborColors G col v) = c) :
    dsaturLoop G (k + 1) (u₀ :: us) col sat steps =
      dsaturLoop G k ((u₀ :: us).erase v) (Function.update col v (some c))
        (fun u => if u ∈ (u₀ :: us).erase v ∧ G.Adj v u then insert c (sat u) else sat u)
        (steps + ((u₀ :: us).length + G.degree v + c + G.degree v)) := by
  dsimp only [dsaturLoop]
  rw [hv, hc]

private theorem dsaturBeats_welshPowell_image :
    Finset.univ.image (welshPowellColoring dsaturBeatsWelshPowellGraph) = {1, 2, 3} := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := dsaturBeats_neighborFinset
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := dsaturBeats_degree
  set G := dsaturBeatsWelshPowellGraph
  have hlen : (welshPowellOrder G).length = 8 := length_welshPowellOrder G
  have hnodup : (welshPowellOrder G).Nodup := welshPowellOrder_nodup G
  have hpw : (welshPowellOrder G).Pairwise (fun u v => G.degree v ≤ G.degree u) :=
    welshPowellOrder_pairwise_degree G
  have hmem : ∀ v : Fin 8, v ∈ welshPowellOrder G := mem_welshPowellOrder G
  rcases hord : welshPowellOrder G with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp [hord] at hlen
  · simp [hord] at hlen
  · simp [hord] at hlen
  · simp [hord] at hlen
  · rw [hord] at hnodup hpw hmem
    have hdeg3 : ∀ v : Fin 8, G.degree v = 3 ↔ v = 0 ∨ v = 3 := fun v => by
      fin_cases v <;> simp [G, d0, d1, d2, d3, d4, d5, d6, d7]
    have hdeg_le3 : ∀ v : Fin 8, G.degree v ≤ 3 := fun v => by
      fin_cases v <;> simp [G, d0, d1, d2, d3, d4, d5, d6, d7]
    have hdeg_ge2 : ∀ v : Fin 8, 2 ≤ G.degree v ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := fun v => by
      fin_cases v <;> simp [G, d0, d1, d2, d3, d4, d5, d6, d7]
    have hpwa := (List.pairwise_cons.mp hpw).1
    have hpwb := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1
    have hpwc := (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1
    have hpwd := (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).1
    have ha_deg : G.degree a = 3 := by
      have hge0 : 3 ≤ G.degree a := by
        rcases List.mem_cons.mp (hmem 0) with rfl | hrest0
        · exact le_of_eq d0.symm
        · exact d0 ▸ hpwa 0 hrest0
      exact le_antisymm (hdeg_le3 a) hge0
    have hab : (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
      have ha03 := (hdeg3 a).mp ha_deg
      have ha_ne_b : a ≠ b := fun h => (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_self)
      have hb_deg : G.degree b = 3 := by
        rcases ha03 with rfl | rfl
        · rcases List.mem_cons.mp (hmem 3) with h03 | hmem3
          · cases h03
          · rcases List.mem_cons.mp hmem3 with rfl | hrest3
            · exact d3
            · exact le_antisymm (hdeg_le3 b) (d3 ▸ hpwb 3 hrest3)
        · rcases List.mem_cons.mp (hmem 0) with h30 | hmem0
          · cases h30
          · rcases List.mem_cons.mp hmem0 with rfl | hrest0
            · exact d0
            · exact le_antisymm (hdeg_le3 b) (d0 ▸ hpwb 0 hrest0)
      rcases ha03 with rfl | rfl <;> rcases (hdeg3 b).mp hb_deg with rfl | rfl
      · exact absurd rfl ha_ne_b
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl ha_ne_b
    have hcd : (c = 1 ∧ d = 2) ∨ (c = 2 ∧ d = 1) := by
      have hnot_ab : ∀ x ∈ c :: d :: rest, x ≠ a ∧ x ≠ b := fun x hx =>
        ⟨fun h => (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_of_mem b hx),
         fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (h ▸ hx)⟩
      have h1_in : (1 : Fin 8) ∈ c :: d :: rest := by
        have hm := hmem 1
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using hm
      have h2_in : (2 : Fin 8) ∈ c :: d :: rest := by
        have hm := hmem 2
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using hm
      have hc_ge : 2 ≤ G.degree c := by
        rcases List.mem_cons.mp h1_in with rfl | hrest1
        · exact le_of_eq d1.symm
        · exact d1 ▸ hpwc 1 hrest1
      have hc12 : c = 1 ∨ c = 2 := by
        have hc0123 := (hdeg_ge2 c).mp hc_ge
        have hcab := hnot_ab c List.mem_cons_self
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc0123 with rfl | rfl | rfl | rfl <;>
          simp_all
      have hd_ge : 2 ≤ G.degree d := by
        rcases hc12 with rfl | rfl
        · rcases List.mem_cons.mp h2_in with h12 | hrest2
          · cases h12
          · rcases List.mem_cons.mp hrest2 with rfl | htail2
            · exact le_of_eq d2.symm
            · exact d2 ▸ hpwd 2 htail2
        · rcases List.mem_cons.mp h1_in with h21 | hrest1
          · cases h21
          · rcases List.mem_cons.mp hrest1 with rfl | htail1
            · exact le_of_eq d1.symm
            · exact d1 ▸ hpwd 1 htail1
      have hd12 : d = 1 ∨ d = 2 := by
        have hd0123 := (hdeg_ge2 d).mp hd_ge
        have hdab := hnot_ab d (List.mem_cons_of_mem c List.mem_cons_self)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hd0123 with rfl | rfl | rfl | rfl <;>
          simp_all
      have hc_ne_d : c ≠ d := fun h =>
        (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2).1
          (h ▸ List.mem_cons_self)
      rcases hc12 with rfl | rfl <;> rcases hd12 with rfl | rfl
      · exact absurd rfl hc_ne_d
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hc_ne_d
    have hstay : ∀ (l : List (Fin 8)) (f : Fin 8 → Option ℕ) (s : ℕ) (v : Fin 8),
        v ∉ l → (greedyLoop G l f s).1 v = f v := by
      intro l
      induction l with
      | nil => intro f s v _; rfl
      | cons x xs ih =>
        intro f s v hnot
        have hxv : v ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
        have hxs : v ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
        dsimp only [greedyLoop]
        rw [ih _ _ _ hxs, Function.update_of_ne hxv]
    have ha_not : a ∉ b :: c :: d :: rest := (List.nodup_cons.mp hnodup).1
    have hb_not : b ∉ c :: d :: rest := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
    have hc_not : c ∉ d :: rest :=
      (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2).1
    have hd_not : d ∉ rest :=
      (List.nodup_cons.mp
        (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2).2).1
    have hval_abcd :
        welshPowellColoring G a = 1 ∧ welshPowellColoring G c = 2 ∧
          welshPowellColoring G d = 3 := by
      have ha_not_rest : a ∉ rest := fun h =>
        ha_not (List.mem_cons_of_mem b (List.mem_cons_of_mem c (List.mem_cons_of_mem d h)))
      have hb_not_rest : b ∉ rest := fun h =>
        hb_not (List.mem_cons_of_mem c (List.mem_cons_of_mem d h))
      have hc_not_rest : c ∉ rest := fun h => hc_not (List.mem_cons_of_mem d h)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, ?_, ?_⟩
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 0 ha_not_rest, neighborColors, G, h0, mexPos, firstUnusedFrom]
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 1 hc_not_rest, neighborColors, G, h0, h1, h3, mexPos, firstUnusedFrom]
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 2 hd_not, neighborColors, G, h0, h1, h2, h3, mexPos, firstUnusedFrom]
      · refine ⟨?_, ?_, ?_⟩
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 0 ha_not_rest, neighborColors, G, h0, mexPos, firstUnusedFrom]
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 2 hc_not_rest, neighborColors, G, h0, h2, h3, mexPos, firstUnusedFrom]
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 1 hd_not, neighborColors, G, h0, h1, h2, h3, mexPos, firstUnusedFrom]
      · refine ⟨?_, ?_, ?_⟩
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 3 ha_not_rest, neighborColors, G, h3, mexPos, firstUnusedFrom]
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 1 hc_not_rest, neighborColors, G, h0, h1, h3, mexPos, firstUnusedFrom]
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 2 hd_not, neighborColors, G, h0, h1, h2, h3, mexPos, firstUnusedFrom]
      · refine ⟨?_, ?_, ?_⟩
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 3 ha_not_rest, neighborColors, G, h3, mexPos, firstUnusedFrom]
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 2 hc_not_rest, neighborColors, G, h0, h2, h3, mexPos, firstUnusedFrom]
        · simp [welshPowellColoring, welshPowell, hord, greedyLoop,
            hstay _ _ _ 1 hd_not, neighborColors, G, h0, h1, h2, h3, mexPos, firstUnusedFrom]
    have hval_b : welshPowellColoring G b = 1 := by
      have hb_not_rest : b ∉ rest := fun h =>
        hb_not (List.mem_cons_of_mem c (List.mem_cons_of_mem d h))
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [welshPowellColoring, welshPowell, hord, greedyLoop,
          hstay _ _ _ _ hb_not_rest, neighborColors, G, h0, h3, mexPos, firstUnusedFrom]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      fin_cases v
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; exact hval_abcd.1
        · left; exact hval_b
      · rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; left; exact hval_abcd.2.1
        · right; right; exact hval_abcd.2.2
      · rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; right; exact hval_abcd.2.2
        · right; left; exact hval_abcd.2.1
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; exact hval_b
        · left; exact hval_abcd.1
      · have hpos := welshPowellColoring_pos dsaturBeatsWelshPowellGraph 4
        have hle := welshPowellColoring_le_degree_add_one dsaturBeatsWelshPowellGraph 4
        rw [d4] at hle
        change welshPowellColoring dsaturBeatsWelshPowellGraph 4 = 1 ∨
          welshPowellColoring dsaturBeatsWelshPowellGraph 4 = 2 ∨
          welshPowellColoring dsaturBeatsWelshPowellGraph 4 = 3
        omega
      · have hpos := welshPowellColoring_pos dsaturBeatsWelshPowellGraph 5
        have hle := welshPowellColoring_le_degree_add_one dsaturBeatsWelshPowellGraph 5
        rw [d5] at hle
        change welshPowellColoring dsaturBeatsWelshPowellGraph 5 = 1 ∨
          welshPowellColoring dsaturBeatsWelshPowellGraph 5 = 2 ∨
          welshPowellColoring dsaturBeatsWelshPowellGraph 5 = 3
        omega
      · have hpos := welshPowellColoring_pos dsaturBeatsWelshPowellGraph 6
        have hle := welshPowellColoring_le_degree_add_one dsaturBeatsWelshPowellGraph 6
        rw [d6] at hle
        change welshPowellColoring dsaturBeatsWelshPowellGraph 6 = 1 ∨
          welshPowellColoring dsaturBeatsWelshPowellGraph 6 = 2 ∨
          welshPowellColoring dsaturBeatsWelshPowellGraph 6 = 3
        omega
      · have hpos := welshPowellColoring_pos dsaturBeatsWelshPowellGraph 7
        have hle := welshPowellColoring_le_degree_add_one dsaturBeatsWelshPowellGraph 7
        rw [d7] at hle
        change welshPowellColoring dsaturBeatsWelshPowellGraph 7 = 1 ∨
          welshPowellColoring dsaturBeatsWelshPowellGraph 7 = 2 ∨
          welshPowellColoring dsaturBeatsWelshPowellGraph 7 = 3
        omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, hval_abcd.1⟩
      · exact ⟨c, hval_abcd.2.1⟩
      · exact ⟨d, hval_abcd.2.2⟩

private theorem dsaturBeats_dsaturColoring :
    dsaturColoring dsaturBeatsWelshPowellGraph =
      fun i : Fin 8 =>
        match i.val with
        | 0 => 1
        | 1 => 2
        | 2 => 1
        | 3 => 2
        | 4 => 2
        | 5 => 2
        | _ => 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := dsaturBeats_neighborFinset
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := dsaturBeats_degree
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hadj : ∀ u v : Fin 8,
      dsaturBeatsWelshPowellGraph.Adj u v ↔ v ∈ dsaturBeatsWelshPowellGraph.neighborFinset u :=
    fun u v => (SimpleGraph.mem_neighborFinset dsaturBeatsWelshPowellGraph u v).symm
  have hrun : (dsatur dsaturBeatsWelshPowellGraph).coloring =
      fun i : Fin 8 =>
        match i.val with
        | 0 => 1
        | 1 => 2
        | 2 => 1
        | 3 => 2
        | 4 => 2
        | 5 => 2
        | _ => 1 := by
    unfold dsatur
    rw [hfr]
    -- Step 1: pick 0, color 1
    rw [dsaturLoop_step_eq _ 7 0 [1, 2, 3, 4, 5, 6, 7] _ _ _ 0
      (by simp [dsaturPick, dsaturBetter, d0, d1, d2, d3, d4, d5, d6, d7])
      1 (by simp [neighborColors, h0, mexPos, firstUnusedFrom])]
    -- Step 2: pick 1, color 2
    rw [show ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).erase 0 = [1, 2, 3, 4, 5, 6, 7] by decide]
    rw [dsaturLoop_step_eq _ 6 1 [2, 3, 4, 5, 6, 7] _ _ _ 1
      (by simp [dsaturPick, dsaturBetter, hadj, h0, d1, d2, d3, d4, d5, d6, d7])
      2 (by simp [neighborColors, h1, mexPos, firstUnusedFrom])]
    -- Step 3: pick 2, color 1
    rw [show ([1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).erase 1 = [2, 3, 4, 5, 6, 7] by decide]
    rw [dsaturLoop_step_eq _ 5 2 [3, 4, 5, 6, 7] _ _ _ 2
      (by simp [dsaturPick, dsaturBetter, hadj, h0, h1, d2, d3, d4, d5, d6, d7])
      1 (by simp [neighborColors, h2, mexPos, firstUnusedFrom])]
    -- Step 4: pick 3, color 2
    rw [show ([2, 3, 4, 5, 6, 7] : List (Fin 8)).erase 2 = [3, 4, 5, 6, 7] by decide]
    rw [dsaturLoop_step_eq _ 4 3 [4, 5, 6, 7] _ _ _ 3
      (by simp [dsaturPick, dsaturBetter, hadj, h0, h1, h2, d3, d4, d5, d6, d7])
      2 (by simp [neighborColors, h3, mexPos, firstUnusedFrom])]
    -- Step 5: pick 4, color 2
    rw [show ([3, 4, 5, 6, 7] : List (Fin 8)).erase 3 = [4, 5, 6, 7] by decide]
    rw [dsaturLoop_step_eq _ 3 4 [5, 6, 7] _ _ _ 4
      (by simp [dsaturPick, dsaturBetter, hadj, h0, h1, h2, h3, d4, d5, d6, d7])
      2 (by simp [neighborColors, h4, mexPos, firstUnusedFrom])]
    -- Step 6: pick 5, color 2
    rw [show ([4, 5, 6, 7] : List (Fin 8)).erase 4 = [5, 6, 7] by decide]
    rw [dsaturLoop_step_eq _ 2 5 [6, 7] _ _ _ 5
      (by simp [dsaturPick, dsaturBetter, hadj, h0, h1, h2, h3, h4, d5, d6, d7])
      2 (by simp [neighborColors, h5, mexPos, firstUnusedFrom])]
    -- Step 7: pick 6, color 1
    rw [show ([5, 6, 7] : List (Fin 8)).erase 5 = [6, 7] by decide]
    rw [dsaturLoop_step_eq _ 1 6 [7] _ _ _ 6
      (by simp [dsaturPick, dsaturBetter, hadj, h0, h1, h2, h3, h4, h5, d6, d7])
      1 (by simp [neighborColors, h6, mexPos, firstUnusedFrom])]
    -- Step 8: pick 7, color 1
    rw [show ([6, 7] : List (Fin 8)).erase 6 = [7] by decide]
    rw [dsaturLoop_step_eq _ 0 7 [] _ _ _ 7
      (by simp [dsaturPick])
      1 (by simp [neighborColors, h7, mexPos, firstUnusedFrom])]
    rw [dsaturLoop]
    funext v
    fin_cases v <;> simp
  exact hrun

/-- Non-vacuity and separation witness (`main.tex:392`): on `dsaturBeatsWelshPowellGraph`
(`Δ = 3`, `χ = 2`), `welshPowellColoring` uses `3` colors (`≤ Δ + 1 = 4`) while `dsaturColoring`
uses only `2` colors (strictly fewer than Welsh–Powell). -/
theorem dsatur_beats_welshPowell_witness :
    dsaturBeatsWelshPowellGraph.maxDegree = 3 ∧
      (Finset.univ.image (welshPowellColoring dsaturBeatsWelshPowellGraph)).card = 3 ∧
      (Finset.univ.image (dsaturColoring dsaturBeatsWelshPowellGraph)).card = 2 := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := dsaturBeats_degree
  have huniv : (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by
    ext x
    fin_cases x <;> simp
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine dsaturBeatsWelshPowellGraph.maxDegree_le_of_forall_degree_le 3 fun v => ?_
      fin_cases v <;> simp [d0, d1, d2, d3, d4, d5, d6, d7]
    · exact le_trans (by omega : 3 ≤ dsaturBeatsWelshPowellGraph.degree 0)
        (dsaturBeatsWelshPowellGraph.degree_le_maxDegree 0)
  · rw [dsaturBeats_welshPowell_image]
    decide
  · rw [huniv, dsaturBeats_dsaturColoring]
    simp

end Witness

end Papers.arxiv_2601_06737
