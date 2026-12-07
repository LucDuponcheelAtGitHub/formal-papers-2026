module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Zandomeneghi, Rainhard Dieter
   Findling, Marc Kurz, "Taming the Search Space: Solving and Generating Hitori and Binairo
   Puzzles", arXiv:2608.00768, https://arxiv.org/abs/2608.00768. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00768.BinairoBacktrack
public import Papers.arxiv_2608_00768.BinairoSAT
public import Papers.arxiv_2608_00768.CSP
public import Papers.arxiv_2608_00768.Defs
public import Papers.arxiv_2608_00768.Generators
public import Papers.arxiv_2608_00768.HitoriBacktrack
public import Papers.arxiv_2608_00768.HitoriSAT

import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate Witnesses (`4 × 4` Hitori and Binairo)

Provides concrete, non-degenerate `4 × 4` puzzle instances and machine-checked witnesses
demonstrating joint non-vacuity and interoperability across all formalized layers (definitions,
CSP model counting, SAT encodings, iterative blocking clauses, backtracking solvers, and
generators):

## Main definitions

* `hitoriExample4`, `hitoriExample4Sol`: a `4 × 4` valid Hitori puzzle with unique solution
  containing both black and white cells.
* `hitoriDisconnected4`: a disconnected pre-solution of `hitoriExample4` witnessing the necessity
  of iterative connectivity blocking clauses (`main.tex:202-203, 474-489`).
* `hitoriAmbiguous4`, `hitoriAmbiguous4Alt`: a `4 × 4` Hitori instance with a flip pair resolved
  into `hitoriExample4` by `hitoriForceDuplicate` (`main.tex:288-290`).
* `binairoExample4`, `binairoExample4Sol`: a sparse 5-clue `4 × 4` valid Binairo puzzle with
  unique solution.

## Main results

* `hitoriExample4_valid`: `IsValidHitoriPuzzle hitoriExample4`, together with CSP `modelCountOn`
  equality to `1`, SAT solvability, and up-to-two uniqueness certification.
* `hitoriDisconnected4_pre_not_sol`: proves `IsHitoriPreSolution hitoriExample4 hitoriDisconnected4`
  and `¬ IsHitoriSolution hitoriExample4 hitoriDisconnected4`, with `hitoriBaseCNF` satisfied and
  `blockingClause` separating it from `hitoriExample4Sol`.
* `hitoriAmbiguous4_flipPair_resolved`: proves `IsFlipPair` and that `hitoriForceDuplicate`
  eliminates the alternate solution and yields the uniquely solvable `hitoriExample4`.
* `binairoExample4_valid`: `IsValidBinairoPuzzle binairoExample4`, together with CSP
  `modelCountOn` equality to `1`, SAT solvability, and generator preservation.
* `skipConnected_ring_nonvacuous`: non-degenerate `4 × 4` witness inhabiting the hypotheses of
  `skipConnected_ring_sound`.
-/

namespace Papers.arxiv_2608_00768

public section

/-! ### `4 × 4` Hitori Witnesses -/

/-- Concrete `4 × 4` Hitori puzzle with grid:
```
1 1 2 3
1 2 0 1
1 3 1 2
3 0 3 1
```
-/
@[expose] def hitoriExample4 : HitoriPuzzle 4 where
  grid
    | (0, 0) => 1 | (0, 1) => 1 | (0, 2) => 2 | (0, 3) => 3
    | (1, 0) => 1 | (1, 1) => 2 | (1, 2) => 0 | (1, 3) => 1
    | (2, 0) => 1 | (2, 1) => 3 | (2, 2) => 1 | (2, 3) => 2
    | (3, 0) => 3 | (3, 1) => 0 | (3, 2) => 3 | (3, 3) => 1

/-- Unique solution of `hitoriExample4` with black cells at `(0, 0)`, `(2, 0)`, `(3, 2)`,
`(1, 3)` and all remaining 12 cells white. -/
@[expose] def hitoriExample4Sol : Fin 4 × Fin 4 → HitoriColor
  | (0, 0) => .black
  | (2, 0) => .black
  | (3, 2) => .black
  | (1, 3) => .black
  | _ => .white

private theorem gridGraph_adj_concrete {n : ℕ} {r₁ c₁ r₂ c₂ : Fin n}
    (h : (r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val) ∧ c₁ = c₂ ∨
         (c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val) ∧ r₁ = r₂) :
    (gridGraph n).Adj (r₁, c₁) (r₂, c₂) :=
  (gridGraph_adj_iff).mpr h

private theorem hitoriNoAdjBlack_decide {n : ℕ} (sol : Fin n × Fin n → HitoriColor)
    (h : ∀ u : Fin n × Fin n, sol u = .black →
      ∀ v ∈ gridNeighbors n u, sol v ≠ .black) : HitoriNoAdjBlack sol := by
  rw [hitoriNoAdjBlack_iff]
  intro u v hadj ⟨hu, hv⟩
  exact h u hu v (mem_gridNeighbors_iff.mpr hadj) hv

private theorem hitoriExample4Sol_isSolution :
    IsHitoriSolution hitoriExample4 hitoriExample4Sol := by
  rw [isHitoriSolution_iff, isHitoriPreSolution_iff, hitoriNoDup_iff,
    hitoriNoRowDup_iff, hitoriNoColDup_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · decide
  · decide
  · exact hitoriNoAdjBlack_decide hitoriExample4Sol (by decide)
  · rw [← isHitoriWhiteConnectedBool_eq_true_iff]
    decide

private theorem hitoriExample4_sol_unique {sol : Fin 4 × Fin 4 → HitoriColor}
    (hsol : IsHitoriSolution hitoriExample4 sol) : sol = hitoriExample4Sol := by
  have h10 : sol (1, 0) = .white :=
    hitoriPropSandwich_sound hsol (u := (0, 0)) (v := (1, 0)) (w := (2, 0))
      (by decide) (Or.inr rfl) rfl
      (gridGraph_adj_concrete (Or.inl ⟨Or.inr rfl, rfl⟩))
      (gridGraph_adj_concrete (Or.inl ⟨Or.inl rfl, rfl⟩))
  have h00 : sol (0, 0) = .black :=
    hitoriPropDup_sound hsol (u := (1, 0)) (v := (0, 0)) (by decide) (Or.inr rfl) rfl h10
  have h20 : sol (2, 0) = .black :=
    hitoriPropDup_sound hsol (u := (1, 0)) (v := (2, 0)) (by decide) (Or.inr rfl) rfl h10
  have h01 : sol (0, 1) = .white :=
    hitoriPropAdj_sound hsol (gridGraph_adj_concrete (Or.inr ⟨Or.inl rfl, rfl⟩)) h00
  have h21 : sol (2, 1) = .white :=
    hitoriPropAdj_sound hsol (gridGraph_adj_concrete (Or.inr ⟨Or.inl rfl, rfl⟩)) h20
  have h30 : sol (3, 0) = .white :=
    hitoriPropAdj_sound hsol (gridGraph_adj_concrete (Or.inl ⟨Or.inl rfl, rfl⟩)) h20
  have h32 : sol (3, 2) = .black :=
    hitoriPropDup_sound hsol (u := (3, 0)) (v := (3, 2)) (by decide) (Or.inl rfl) rfl h30
  have h31 : sol (3, 1) = .white :=
    hitoriPropAdj_sound hsol (gridGraph_adj_concrete (Or.inr ⟨Or.inr rfl, rfl⟩)) h32
  have h22 : sol (2, 2) = .white :=
    hitoriPropAdj_sound hsol (gridGraph_adj_concrete (Or.inl ⟨Or.inr rfl, rfl⟩)) h32
  have h33 : sol (3, 3) = .white :=
    hitoriPropAdj_sound hsol (gridGraph_adj_concrete (Or.inr ⟨Or.inl rfl, rfl⟩)) h32
  have h13 : sol (1, 3) = .black :=
    hitoriPropDup_sound hsol (u := (1, 0)) (v := (1, 3)) (by decide) (Or.inl rfl) rfl h10
  have h03 : sol (0, 3) = .white :=
    hitoriPropAdj_sound hsol (gridGraph_adj_concrete (Or.inl ⟨Or.inr rfl, rfl⟩)) h13
  have h12 : sol (1, 2) = .white :=
    hitoriPropAdj_sound hsol (gridGraph_adj_concrete (Or.inr ⟨Or.inr rfl, rfl⟩)) h13
  have h23 : sol (2, 3) = .white :=
    hitoriPropAdj_sound hsol (gridGraph_adj_concrete (Or.inl ⟨Or.inl rfl, rfl⟩)) h13
  have hconn := hitoriWhiteConnected_iff.mp (isHitoriSolution_iff.mp hsol).2
  have h11 : sol (1, 1) = .white := by
    cases h : sol (1, 1) with
    | white => rfl
    | black =>
      exfalso
      obtain ⟨w⟩ := hconn.preconnected ⟨(1, 0), h10⟩ ⟨(3, 0), h30⟩
      cases w with
      | @cons _ b _ hadj _ =>
        rcases b with ⟨⟨rb, cb⟩, hwb⟩
        have hwb' : sol (rb, cb) = .white := hwb
        have hadj' : (gridGraph 4).Adj (1, 0) (rb, cb) := hadj
        rw [gridGraph_adj_iff] at hadj'
        fin_cases rb <;> fin_cases cb <;> simp_all
  have h02 : sol (0, 2) = .white := by
    cases h : sol (0, 2) with
    | white => rfl
    | black =>
      exfalso
      obtain ⟨w⟩ := hconn.preconnected ⟨(0, 3), h03⟩ ⟨(1, 0), h10⟩
      cases w with
      | @cons _ b _ hadj _ =>
        rcases b with ⟨⟨rb, cb⟩, hwb⟩
        have hwb' : sol (rb, cb) = .white := hwb
        have hadj' : (gridGraph 4).Adj (0, 3) (rb, cb) := hadj
        rw [gridGraph_adj_iff] at hadj'
        fin_cases rb <;> fin_cases cb <;> simp_all
  funext ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> simp_all [hitoriExample4Sol]

/-- **Concrete `4 × 4` Hitori validity and cross-layer witness**: `hitoriExample4` is a valid
Hitori puzzle with unique solution `hitoriExample4Sol`, CSP model count `1`, satisfiable base
SAT CNF, and certified uniqueness under `hitoriEnumTwo`. -/
theorem hitoriExample4_valid :
    IsValidHitoriPuzzle hitoriExample4 ∧
    (hitoriCSP hitoriExample4).modelCountOn (hitoriCSPSem 4) Finset.univ = 1 ∧
    (hitoriBaseCNF hitoriExample4).Satisfiable ∧
    (hitoriEnumTwo hitoriExample4 (hitoriFirstUnassigned 4) (whiteFirstOrder 4)
      (hitoriPropPruner hitoriExample4)).isUnique = true := by
  have hval : IsValidHitoriPuzzle hitoriExample4 :=
    isValidHitoriPuzzle_iff.mpr
      ⟨hitoriExample4Sol, hitoriExample4Sol_isSolution, fun _ h ↦ hitoriExample4_sol_unique h⟩
  refine ⟨hval, (hitoriCSP_modelCountOn_eq_one_iff hitoriExample4).mpr hval, ?_, ?_⟩
  · refine ⟨fun u ↦ (hitoriExample4Sol u).toBool, ?_⟩
    rw [hitoriBaseCNF_eval_iff]
    exact (isHitoriSolution_iff.mp hitoriExample4Sol_isSolution).1
  · exact (hitoriEnumTwo_isUnique_iff hitoriExample4 _ _ _).mpr hval

/-- Disconnected pre-solution of `hitoriExample4` obtained by additionally blackening `(0, 2)`,
which isolates white cell `(0, 3)` (`main.tex:202-203, 474-489`). -/
@[expose] def hitoriDisconnected4 : Fin 4 × Fin 4 → HitoriColor :=
  Function.update hitoriExample4Sol (0, 2) .black

/-- **Necessity of iterative blocking clauses (`main.tex:202-203, 474-489`)**:
`hitoriDisconnected4` satisfies all local Hitori rules (`IsHitoriPreSolution`) and the base SAT
CNF `hitoriBaseCNF`, yet fails white connectivity (`¬ IsHitoriSolution`); adding
`blockingClause` for `hitoriDisconnected4` rules it out while preserving `hitoriExample4Sol`. -/
theorem hitoriDisconnected4_pre_not_sol :
    IsHitoriPreSolution hitoriExample4 hitoriDisconnected4 ∧
    ¬ IsHitoriSolution hitoriExample4 hitoriDisconnected4 ∧
    (hitoriBaseCNF hitoriExample4).eval (fun u ↦ (hitoriDisconnected4 u).toBool) = true ∧
    (blockingClause (fun u ↦ (hitoriDisconnected4 u).toBool)).eval
      (fun u ↦ (hitoriDisconnected4 u).toBool) = false ∧
    (blockingClause (fun u ↦ (hitoriDisconnected4 u).toBool)).eval
      (fun u ↦ (hitoriExample4Sol u).toBool) = true := by
  have hpre : IsHitoriPreSolution hitoriExample4 hitoriDisconnected4 := by
    rw [isHitoriPreSolution_iff, hitoriNoDup_iff, hitoriNoRowDup_iff, hitoriNoColDup_iff]
    refine ⟨⟨by decide, by decide⟩, hitoriNoAdjBlack_decide hitoriDisconnected4 (by decide)⟩
  have hnotsol : ¬ IsHitoriSolution hitoriExample4 hitoriDisconnected4 := by
    intro hsol
    have hconn := hitoriWhiteConnected_iff.mp (isHitoriSolution_iff.mp hsol).2
    obtain ⟨w⟩ := hconn.preconnected ⟨(0, 3), by decide⟩ ⟨(1, 0), by decide⟩
    cases w with
    | @cons _ b _ hadj _ =>
      rcases b with ⟨⟨rb, cb⟩, hwb⟩
      have hwb' : hitoriDisconnected4 (rb, cb) = .white := hwb
      have hadj' : (gridGraph 4).Adj (0, 3) (rb, cb) := hadj
      rw [gridGraph_adj_iff] at hadj'
      fin_cases rb <;> fin_cases cb <;> simp_all [hitoriDisconnected4, hitoriExample4Sol]
  have hbase : (hitoriBaseCNF hitoriExample4).eval
      (fun u ↦ (hitoriDisconnected4 u).toBool) = true :=
    (hitoriBaseCNF_eval_iff hitoriExample4 hitoriDisconnected4).mpr hpre
  have hblk_self : (blockingClause (fun u ↦ (hitoriDisconnected4 u).toBool)).eval
      (fun u ↦ (hitoriDisconnected4 u).toBool) = false := by
    cases h : (blockingClause (fun u ↦ (hitoriDisconnected4 u).toBool)).eval
        (fun u ↦ (hitoriDisconnected4 u).toBool) with
    | false => rfl
    | true =>
      exfalso
      exact (eval_blockingClause_iff (fun u ↦ (hitoriDisconnected4 u).toBool) _).mp h rfl
  have hblk_sol : (blockingClause (fun u ↦ (hitoriDisconnected4 u).toBool)).eval
      (fun u ↦ (hitoriExample4Sol u).toBool) = true := by
    rw [eval_blockingClause_iff]
    intro heq
    have h02 := congrFun heq (0, 2)
    simp [hitoriDisconnected4, hitoriExample4Sol] at h02
  exact ⟨hpre, hnotsol, hbase, hblk_self, hblk_sol⟩

/-- Ambiguous `4 × 4` Hitori grid identical to `hitoriExample4` except `(1, 3) = 0`, admitting a
flip-pair ambiguity on `{(1, 3), (1, 2)}` (`main.tex:288-290`). -/
@[expose] def hitoriAmbiguous4 : HitoriPuzzle 4 :=
  ⟨Function.update hitoriExample4.grid (1, 3) 0⟩

/-- Second valid solution of `hitoriAmbiguous4`, differing from `hitoriExample4Sol` on the flip
pair `(1, 3)` vs. `(1, 2)`. -/
@[expose] def hitoriAmbiguous4Alt : Fin 4 × Fin 4 → HitoriColor :=
  Function.update (Function.update hitoriExample4Sol (1, 3) .white) (1, 2) .black

/-- **Concrete flip-pair ambiguity resolution witness (`main.tex:288-290`)**: `hitoriAmbiguous4`
admits two valid solutions forming a flip pair on `{(1, 3), (1, 2)}`, and applying
`hitoriForceDuplicate` at `(1, 3)` from `(1, 0)` eliminates the alternate solution and yields the
uniquely solvable puzzle `hitoriExample4`. -/
theorem hitoriAmbiguous4_flipPair_resolved :
    IsHitoriSolution hitoriAmbiguous4 hitoriAmbiguous4Alt ∧
    IsHitoriSolution hitoriAmbiguous4 hitoriExample4Sol ∧
    IsFlipPair hitoriAmbiguous4Alt hitoriExample4Sol (1, 3) (1, 2) ∧
    hitoriForceDuplicate hitoriAmbiguous4 (1, 3) (1, 0) = hitoriExample4 ∧
    ¬ IsHitoriSolution (hitoriForceDuplicate hitoriAmbiguous4 (1, 3) (1, 0))
        hitoriAmbiguous4Alt ∧
    IsValidHitoriPuzzle (hitoriForceDuplicate hitoriAmbiguous4 (1, 3) (1, 0)) := by
  have hs_alt : IsHitoriSolution hitoriAmbiguous4 hitoriAmbiguous4Alt := by
    rw [isHitoriSolution_iff, isHitoriPreSolution_iff, hitoriNoDup_iff,
      hitoriNoRowDup_iff, hitoriNoColDup_iff]
    refine ⟨⟨⟨by decide, by decide⟩, hitoriNoAdjBlack_decide hitoriAmbiguous4Alt (by decide)⟩, ?_⟩
    rw [← isHitoriWhiteConnectedBool_eq_true_iff]
    decide
  have hs_main : IsHitoriSolution hitoriAmbiguous4 hitoriExample4Sol := by
    rw [isHitoriSolution_iff, isHitoriPreSolution_iff, hitoriNoDup_iff,
      hitoriNoRowDup_iff, hitoriNoColDup_iff]
    have hbase := isHitoriSolution_iff.mp hitoriExample4Sol_isSolution
    have hpre := isHitoriPreSolution_iff.mp hbase.1
    exact ⟨⟨⟨by decide, by decide⟩, hpre.2⟩, hbase.2⟩
  have hfp : IsFlipPair hitoriAmbiguous4Alt hitoriExample4Sol (1, 3) (1, 2) := by
    rw [isFlipPair_iff]
    refine ⟨by decide, fun c hc1 hc2 ↦ ?_, by decide, by decide, by decide, by decide⟩
    simp [hitoriAmbiguous4Alt, hc1, hc2]
  have heq : hitoriForceDuplicate hitoriAmbiguous4 (1, 3) (1, 0) = hitoriExample4 := by
    apply HitoriPuzzle.ext
    funext x
    rw [hitoriForceDuplicate_grid_apply]
    by_cases hx : x = (1, 3)
    · subst hx; rfl
    · simp [hitoriAmbiguous4, hx]
  have helim : ¬ IsHitoriSolution (hitoriForceDuplicate hitoriAmbiguous4 (1, 3) (1, 0))
      hitoriAmbiguous4Alt :=
    (hitoriForceDuplicate_eliminates_and_preserves (sol₁ := hitoriAmbiguous4Alt)
      (u := (1, 3)) (w := (1, 0)) hs_main (by decide) (by decide) (by decide)
      (by decide) (Or.inl rfl)).1
  exact ⟨hs_alt, hs_main, hfp, heq, helim, heq ▸ hitoriExample4_valid.1⟩

/-- **Non-vacuity witness for `skipConnected_ring_sound` (`main.tex:252-253`)**: on the `4 × 4`
grid with all cells non-black, the interior cell `(1, 1)` satisfies the `3 × 3` ring hypothesis
and `gridGraph 4` remains connected after removing `(1, 1)`. -/
theorem skipConnected_ring_nonvacuous :
    ((gridGraph 4).induce (Set.univ \ {((1, 1) : Fin 4 × Fin 4)})).Connected := by
  refine skipConnected_ring_sound (n := 4) (by decide) (S := Set.univ) (u := (1, 1))
    (by
      have hconn := gridGraph_connected (n := 4) (by decide)
      have : Nonempty {x : Fin 4 × Fin 4 // x ∈ (Set.univ : Set (Fin 4 × Fin 4))} :=
        ⟨⟨(0, 0), trivial⟩⟩
      refine ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ ?_⟩
      obtain ⟨w⟩ := hconn.preconnected a b
      let emb : gridGraph 4 →g (gridGraph 4).induce (Set.univ : Set (Fin 4 × Fin 4)) :=
        ⟨fun x ↦ ⟨x, trivial⟩, fun h ↦ h⟩
      exact ⟨w.map emb⟩)
    trivial
    (fun _ _ ↦ trivial)
    (fun _ _ ↦ trivial)

/-- **Proper-subset witness for `skipConnected_ring_sound` (`main.tex:252-253`)**: on the proper
`3 × 3` subgrid `S = {x | x.1 ≤ 2 ∧ x.2 ≤ 2} ⊂ Set.univ` of the `4 × 4` grid, the interior cell
`(1, 1)` satisfies the local ring hypothesis and `S \ {(1, 1)}` remains connected. -/
theorem skipConnected_ring_proper_subset_nonvacuous :
    let S : Set (Fin 4 × Fin 4) := {x | x.1.val ≤ 2 ∧ x.2.val ≤ 2}
    S ⊂ Set.univ ∧ ((gridGraph 4).induce (S \ {((1, 1) : Fin 4 × Fin 4)})).Connected := by
  intro S
  refine ⟨⟨Set.subset_univ S, fun hsub ↦ ?_⟩, ?_⟩
  · have h33 : ((3, 3) : Fin 4 × Fin 4) ∈ S := hsub (Set.mem_univ (3, 3))
    simp [S] at h33
  · refine skipConnected_ring_sound (n := 4) (by decide) (S := S) (u := (1, 1))
      (by
        have hconn := (isSubgraphConnectedBool_eq_true_iff
          (n := 4) (fun x ↦ decide (x.1.val ≤ 2 ∧ x.2.val ≤ 2))).mp (by decide)
        have hset : {x : Fin 4 × Fin 4 | decide (x.1.val ≤ 2 ∧ x.2.val ≤ 2) = true} = S := by
          ext x; simp [S]
        rwa [← hset])
      (by simp [S])
      (fun v hadj ↦ by
        rw [gridGraph_adj_iff] at hadj
        rcases v with ⟨rv, cv⟩
        fin_cases rv <;> fin_cases cv <;> simp_all [S])
      (fun v hdiag ↦ by
        rw [isDiagNeighbor_iff] at hdiag
        rcases v with ⟨rv, cv⟩
        fin_cases rv <;> fin_cases cv <;> simp_all [S])

/-! ### `4 × 4` Binairo Witnesses -/

/-- Sparse 5-clue `4 × 4` Binairo puzzle (`(0,0)=0, (0,1)=0, (1,1)=0, (3,0)=1, (1,2)=1`):
```
0 0 . .
. 0 1 .
. . . .
1 . . .
```
-/
@[expose] def binairoExample4 : BinairoPuzzle 4 where
  clues
    | (0, 0) => some false
    | (0, 1) => some false
    | (1, 1) => some false
    | (3, 0) => some true
    | (1, 2) => some true
    | _ => none

/-- Unique `4 × 4` Binairo solution of `binairoExample4`:
```
0 0 1 1
1 0 1 0
0 1 0 1
1 1 0 0
```
-/
@[expose] def binairoExample4Sol : Fin 4 × Fin 4 → Bool
  | (0, 0) => false | (0, 1) => false | (0, 2) => true  | (0, 3) => true
  | (1, 0) => true  | (1, 1) => false | (1, 2) => true  | (1, 3) => false
  | (2, 0) => false | (2, 1) => true  | (2, 2) => false | (2, 3) => true
  | (3, 0) => true  | (3, 1) => true  | (3, 2) => false | (3, 3) => false

private theorem binairoExample4Sol_isSolution :
    IsBinairoSolution binairoExample4 binairoExample4Sol := by
  rw [isBinairoSolution_iff, binairoRespectsClues_iff, binairoBalanced_iff,
    binairoRowBalanced_iff, binairoColBalanced_iff, binairoNoTriple_iff,
    binairoNoTripleRow_iff, binairoNoTripleCol_iff, binairoDistinct_iff,
    binairoRowsDistinct_iff, binairoColsDistinct_iff]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ⟨r, c⟩ b hb
    fin_cases r <;> fin_cases c <;> simp_all [binairoExample4, binairoExample4Sol]
  · intro r; fin_cases r <;> decide
  · intro c; fin_cases c <;> decide
  · decide
  · decide
  · decide
  · decide

private theorem fin4_two_true_eq_false {f : Fin 4 → Bool}
    (hcard : (Finset.univ.filter fun i : Fin 4 ↦ f i = true).card = 2)
    {i j k : Fin 4} (hij : i ≠ j) (hik : k ≠ i) (hjk : k ≠ j)
    (hi : f i = true) (hj : f j = true) : f k = false := by
  by_contra hk
  have hkt : f k = true := Bool.eq_true_of_not_eq_false hk
  have hsub : ({i, j, k} : Finset (Fin 4)) ⊆ Finset.univ.filter fun x : Fin 4 ↦ f x = true := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({i, j, k} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hjk.symm
    · simp [hij, hik.symm]
  have hle := Finset.card_le_card hsub
  omega

private theorem fin4_two_false_eq_true {f : Fin 4 → Bool}
    (hcard : (Finset.univ.filter fun i : Fin 4 ↦ f i = false).card = 2)
    {i j k : Fin 4} (hij : i ≠ j) (hik : k ≠ i) (hjk : k ≠ j)
    (hi : f i = false) (hj : f j = false) : f k = true := by
  by_contra hk
  have hkf : f k = false := Bool.eq_false_of_not_eq_true hk
  have hsub : ({i, j, k} : Finset (Fin 4)) ⊆ Finset.univ.filter fun x : Fin 4 ↦ f x = false := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({i, j, k} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hjk.symm
    · simp [hij, hik.symm]
  have hle := Finset.card_le_card hsub
  omega

private theorem binairoExample4_sol_unique {sol : Fin 4 × Fin 4 → Bool}
    (hsol : IsBinairoSolution binairoExample4 sol) : sol = binairoExample4Sol := by
  have h := isBinairoSolution_iff.mp hsol
  have hcl := binairoRespectsClues_iff.mp h.1
  have hbal := binairoBalanced_iff.mp h.2.1
  have hrowT : ∀ r : Fin 4, (Finset.univ.filter fun c : Fin 4 ↦ sol (r, c) = true).card = 2 :=
    (binairoRowBalanced_iff_card_true (n := 4) (by decide)).mp hbal.1
  have hcolT : ∀ c : Fin 4, (Finset.univ.filter fun r : Fin 4 ↦ sol (r, c) = true).card = 2 :=
    (binairoColBalanced_iff_card_true (n := 4) (by decide)).mp hbal.2
  have hrowF : ∀ r : Fin 4, (Finset.univ.filter fun c : Fin 4 ↦ sol (r, c) = false).card = 2 :=
    fun r ↦ (binairoRowBalanced_iff.mp hbal.1 r).trans (hrowT r)
  have hcolF : ∀ c : Fin 4, (Finset.univ.filter fun r : Fin 4 ↦ sol (r, c) = false).card = 2 :=
    fun c ↦ (binairoColBalanced_iff.mp hbal.2 c).trans (hcolT c)
  have h00 : sol (0, 0) = false := hcl (0, 0) false rfl
  have h01 : sol (0, 1) = false := hcl (0, 1) false rfl
  have h11 : sol (1, 1) = false := hcl (1, 1) false rfl
  have h30 : sol (3, 0) = true := hcl (3, 0) true rfl
  have h12 : sol (1, 2) = true := hcl (1, 2) true rfl
  have h02 : sol (0, 2) = true :=
    fin4_two_false_eq_true (hrowF 0) (by decide) (by decide) (by decide) h00 h01
  have h03 : sol (0, 3) = true :=
    fin4_two_false_eq_true (hrowF 0) (by decide) (by decide) (by decide) h00 h01
  have h21 : sol (2, 1) = true :=
    fin4_two_false_eq_true (hcolF 1) (by decide) (by decide) (by decide) h01 h11
  have h31 : sol (3, 1) = true :=
    fin4_two_false_eq_true (hcolF 1) (by decide) (by decide) (by decide) h01 h11
  have h32 : sol (3, 2) = false :=
    fin4_two_true_eq_false (hrowT 3) (by decide) (by decide) (by decide) h30 h31
  have h33 : sol (3, 3) = false :=
    fin4_two_true_eq_false (hrowT 3) (by decide) (by decide) (by decide) h30 h31
  have h10 : sol (1, 0) = true := by
    cases h10' : sol (1, 0) with
    | true => rfl
    | false =>
      exfalso
      have h20 : sol (2, 0) = true :=
        fin4_two_false_eq_true (hcolF 0) (by decide) (by decide) (by decide) h00 h10'
      have hdist := binairoColsDistinct_iff.mp (binairoDistinct_iff.mp h.2.2.2).2 0 1 (by decide)
      obtain ⟨r, hr⟩ := hdist
      fin_cases r <;> simp_all
  have h20 : sol (2, 0) = false :=
    fin4_two_true_eq_false (hcolT 0) (by decide) (by decide) (by decide) h10 h30
  have h13 : sol (1, 3) = false :=
    fin4_two_true_eq_false (hrowT 1) (by decide) (by decide) (by decide) h10 h12
  have h22 : sol (2, 2) = false :=
    fin4_two_true_eq_false (hcolT 2) (by decide) (by decide) (by decide) h02 h12
  have h23 : sol (2, 3) = true :=
    fin4_two_false_eq_true (hrowF 2) (by decide) (by decide) (by decide) h20 h22
  funext ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> simp_all [binairoExample4Sol]

/-- **Concrete `4 × 4` Binairo validity and cross-layer witness**: `binairoExample4` is a valid
5-clue Binairo puzzle with unique solution `binairoExample4Sol`, CSP model count `1`, satisfiable
polynomial-size SAT CNF, SAT/backtracking completeness, and certified uniqueness under
`binairoEnumTwo`. -/
theorem binairoExample4_valid :
    IsValidBinairoPuzzle binairoExample4 ∧
    binairoClueCount binairoExample4 = 5 ∧
    (binairoCSP binairoExample4).modelCountOn binairoCSPSem Finset.univ = 1 ∧
    (binairoCNF binairoExample4).Satisfiable ∧
    (∃ sol, binairoSatSolve binairoExample4 = some sol) ∧
    (binairoEnumTwo binairoExample4 (binairoFirstUnassigned 4) (balancedValueOrder 4)
      (binairoPropPruner binairoExample4)).isUnique = true := by
  have hval : IsValidBinairoPuzzle binairoExample4 :=
    isValidBinairoPuzzle_iff.mpr
      ⟨binairoExample4Sol, binairoExample4Sol_isSolution, fun _ h ↦ binairoExample4_sol_unique h⟩
  have hclues : binairoClueCount binairoExample4 = 5 := by
    rw [binairoClueCount_eq_card_of_eq (S := {(0, 0), (0, 1), (1, 1), (3, 0), (1, 2)})]
    · decide
    · ext ⟨r, c⟩
      fin_cases r <;> fin_cases c <;> decide
  refine ⟨hval, hclues, (binairoCSP_modelCountOn_eq_one_iff binairoExample4).mpr hval, ?_, ?_, ?_⟩
  · exact (binairoCNF_satisfiable_iff binairoExample4).mpr
      ⟨binairoExample4Sol, binairoExample4Sol_isSolution⟩
  · exact (binairoSatSolve_complete binairoExample4).mpr
      ⟨binairoExample4Sol, binairoExample4Sol_isSolution⟩
  · exact (binairoEnumTwo_isUnique_iff binairoExample4 _ _ _).mpr hval

/-- **Concrete Binairo digging witness (`main.tex:310-314`)**: applying `binairoDig` to
`binairoPuzzleOfSolution binairoExample4Sol` preserves `IsValidBinairoPuzzle` and the exact
unique solution `binairoExample4Sol`. -/
theorem binairoExample4_dig_witness (order : List (Fin 4 × Fin 4)) (targetClues : ℕ) :
    let Q := binairoDig (binairoFirstUnassigned 4) (balancedValueOrder 4)
      binairoPropPruner (binairoPuzzleOfSolution binairoExample4Sol) order targetClues
    IsValidBinairoPuzzle Q ∧ IsBinairoSolution Q binairoExample4Sol ∧
    (∀ s, IsBinairoSolution Q s → s = binairoExample4Sol) := by
  have hempty : IsBinairoSolution (BinairoPuzzle.empty 4) binairoExample4Sol := by
    rw [isBinairoSolution_iff]
    refine ⟨?_, (isBinairoSolution_iff.mp binairoExample4Sol_isSolution).2⟩
    rw [binairoRespectsClues_iff]
    intro _ _ h; cases h
  have ⟨hsol, hval⟩ := isValidBinairoPuzzle_ofSolution hempty
  have ⟨hvQ, hsQ, huQ, _, _⟩ :=
    binairoDig_preserves_unique_solution (binairoFirstUnassigned 4) (balancedValueOrder 4)
      binairoPropPruner hsol hval order targetClues
  exact ⟨hvQ, hsQ, huQ⟩

end

end Papers.arxiv_2608_00768
