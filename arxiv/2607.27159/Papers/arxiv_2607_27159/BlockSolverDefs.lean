module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Papers.arxiv_2607_27159.BlockYates

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-product upward-closed inclusion-exclusion solver for list coloring

This module defines canonical list-coloring instances (`ListColorInstance`), proves the
inclusion-exclusion cover identity (`incExcl_eq_card_covers`), and implements and proves exact
correctness of the block-product upward-closed inclusion-exclusion algorithm
`blockListColorDecide` used for Type 2 leaves in the proof of `Theorem thm:zamir`.

## Main definitions

* `Papers.arxiv_2607_27159.ListColorInstance`: adjacency-matrix graph paired with per-vertex
  color availability bitvectors.
* `Papers.arxiv_2607_27159.encListColorInstance`: canonical framing encoding.
* `Papers.arxiv_2607_27159.HasListColoringAdj`: list-colorability predicate.
* `Papers.arxiv_2607_27159.ValidBlockLayout`: block-decomposed distance-2 independent-set
  layout invariant.
* `Papers.arxiv_2607_27159.blockListColorDecide`: `O*((2^d - 1)^m * 2^(n - m*d))` list-coloring
  decision algorithm.

## Main results

* `Papers.arxiv_2607_27159.incExcl_eq_card_covers`: exact inclusion-exclusion formula counting
  `k`-tuples of subsets covering `Fin n`.
* `Papers.arxiv_2607_27159.blockListColorDecide_eq_true_iff`: exact soundness and completeness
  of `blockListColorDecide` under `ValidBlockLayout`.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM

/-! ### List-coloring instances and block layouts -/

/-- A `k`-list-coloring instance on an `n`-vertex adjacency-matrix graph: each vertex `u < n`
has a Boolean availability list `lists.getD u []`, where color `c < k` is allowed at `u` iff
`(lists.getD u []).getD c false = true`. -/
@[ext]
structure ListColorInstance where
  /-- Underlying adjacency-matrix graph. -/
  G : AdjGraph
  /-- Per-vertex color availability bitvectors. -/
  lists : List (List Bool)

/-- Canonical framing encoding of `ListColorInstance`. -/
def encListColorInstance : ListColorInstance ↪ List Bool where
  toFun inst := encPair AdjGraph.encAdjGraph (encList encBits) (inst.G, inst.lists)
  inj' x y h := by
    have h1 := (encPair AdjGraph.encAdjGraph (encList encBits)).injective h
    rcases Prod.mk.inj h1 with ⟨hG, hL⟩
    cases x; cases y; cases hG; cases hL; rfl

/-- Explicit value of `encListColorInstance`. -/
theorem encListColorInstance_apply (inst : ListColorInstance) :
    encListColorInstance inst =
      encPair AdjGraph.encAdjGraph (encList encBits) (inst.G, inst.lists) := by rfl

/-- Color availability finset `L(u) ⊆ Fin k` decoded from `inst.lists`. -/
def colorListOf (k : ℕ) (inst : ListColorInstance) (u : Fin inst.G.n) : Finset (Fin k) :=
  Finset.univ.filter fun c => (inst.lists.getD u.val []).getD c.val false = true

/-- A `ListColorInstance` admits a proper `k`-list-coloring. -/
def HasListColoringAdj (k : ℕ) (inst : ListColorInstance) : Prop :=
  HasListColoring inst.G.toSimpleGraph (colorListOf k inst)

/-- Layout invariant for `m` disjoint closed-neighborhood blocks of size `d` placed at the front
of `inst.G`: block `j < m` occupies vertices `[j * d, (j + 1) * d)` with head `v_j = j * d`,
each head has a nonempty color list, the heads form an independent set, and every neighbor of
`v_j` lies inside block `j`. -/
def ValidBlockLayout (k d : ℕ) (inst : ListColorInstance) (m : ℕ) : Prop :=
  m * d ≤ inst.G.n ∧
  (∀ j < m, ∃ c < k, (inst.lists.getD (j * d) []).getD c false = true) ∧
  (∀ j₁ < m, ∀ j₂ < m, ∀ (h1 : j₁ * d < inst.G.n) (h2 : j₂ * d < inst.G.n),
    ¬ inst.G.toSimpleGraph.Adj ⟨j₁ * d, h1⟩ ⟨j₂ * d, h2⟩) ∧
  (∀ j < m, ∀ (hj : j * d < inst.G.n) (u : Fin inst.G.n),
    inst.G.toSimpleGraph.Adj ⟨j * d, hj⟩ u → j * d ≤ u.val ∧ u.val < (j + 1) * d)

/-! ### Pure inclusion-exclusion cover identity -/

private theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (U : Finset α) :
    ∑ Y ∈ U.powerset, (-1 : ℤ) ^ Y.card = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun x hx y hy hxy => by
        have hx' : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hy' : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this)]
      have hterm : ∀ Y ∈ s.powerset, (-1 : ℤ) ^ (insert a Y).card = -((-1 : ℤ) ^ Y.card) := by
        intro Y hY
        have haY : a ∉ Y := fun h => ha (Finset.mem_powerset.mp hY h)
        rw [Finset.card_insert_of_notMem haY, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel]
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨Y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a Y))

/-- Exact inclusion-exclusion identity: for families `F c ⊆ 2^{[n]}` (`c : Fin k`), the
alternating sum `∑_X (-1)^{n - |X|} ∏_c |{I ∈ F c : I ⊆ X}|` counts the `k`-tuples
`(I_0, ..., I_{k-1}) ∈ ∏_c F c` whose union equals `Finset.univ`. -/
theorem incExcl_eq_card_covers {k n : ℕ} (F : Fin k → Finset (Finset (Fin n))) :
    ∑ X : Finset (Fin n), (-1 : ℤ) ^ (n - X.card) *
        ∏ c : Fin k, (((F c).filter (· ⊆ X)).card : ℤ) =
      (((Fintype.piFinset F).filter fun I =>
        Finset.univ.biUnion I = Finset.univ).card : ℤ) := by
  have hprod : ∀ X : Finset (Fin n),
      ∏ c : Fin k, (((F c).filter (· ⊆ X)).card : ℤ) =
        ∑ I ∈ Fintype.piFinset F,
          if Finset.univ.biUnion I ⊆ X then (1 : ℤ) else 0 := by
    intro X
    have hnat : ∏ c : Fin k, ((F c).filter (· ⊆ X)).card =
        ((Fintype.piFinset F).filter fun I => Finset.univ.biUnion I ⊆ X).card := by
      rw [← Fintype.card_piFinset]
      congr 1
      ext I
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.biUnion_subset_iff_forall_subset,
        Finset.mem_univ, forall_true_left]
      exact ⟨fun h => ⟨fun c => (h c).1, fun c => (h c).2⟩, fun ⟨h1, h2⟩ c => ⟨h1 c, h2 c⟩⟩
    rw [← Nat.cast_prod, hnat, Finset.sum_boole]
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ I ∈ Fintype.piFinset F,
      ∑ X : Finset (Fin n),
        (-1 : ℤ) ^ (n - X.card) * (if Finset.univ.biUnion I ⊆ X then (1 : ℤ) else 0) =
      if Finset.univ.biUnion I = Finset.univ then (1 : ℤ) else 0 := by
    intro I _
    let U := Finset.univ.biUnion I
    have h1 : ∑ X : Finset (Fin n),
          (-1 : ℤ) ^ (n - X.card) * (if U ⊆ X then (1 : ℤ) else 0) =
        ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin n) => U ⊆ X), (-1 : ℤ) ^ (n - X.card) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun X _ => ?_
      split_ifs <;> ring
    rw [h1]
    have hbij : ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin n) => U ⊆ X),
          (-1 : ℤ) ^ (n - X.card) =
        ∑ Y ∈ (Finset.univ \ U).powerset, (-1 : ℤ) ^ Y.card := by
      refine Finset.sum_bij (fun X _ => Finset.univ \ X) ?_ ?_ ?_ ?_
      · intro X hX
        have hUX : U ⊆ X := (Finset.mem_filter.mp hX).2
        rw [Finset.mem_powerset]
        intro a ha
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha ⊢
        exact fun hU => ha (hUX hU)
      · intro X₁ _ X₂ _ heq
        ext a
        have ha := Finset.ext_iff.mp heq a
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha
        tauto
      · intro Y hY
        have hYU : Y ⊆ Finset.univ \ U := Finset.mem_powerset.mp hY
        refine ⟨Finset.univ \ Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => ?_⟩, ?_⟩
        · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro haY
          exact (Finset.mem_sdiff.mp (hYU haY)).2 ha
        · ext a; simp
      · intro X _
        have hcard : (Finset.univ \ X).card = n - X.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        rw [hcard]
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : Finset.univ \ U = ∅ ↔ U = Finset.univ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm (Finset.subset_univ _) h, fun h => h ▸ le_rfl⟩
    change (if Finset.univ \ U = ∅ then (1 : ℤ) else 0) = if U = Finset.univ then 1 else 0
    by_cases hU : U = Finset.univ
    · rw [hiff.mpr hU]; simp [hU]
    · have hne : Finset.univ \ U ≠ ∅ := fun h => hU (hiff.mp h)
      simp [hU, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_boole]

/-! ### Upward-closed block families and equivalence to list coloring -/

/-- The family `F_c` of independent sets `I ⊆ A_c` that intersect every block `S_j` for which
color `c` is available at the block head `v_j = j * d`. -/
def blockFamily (k d : ℕ) (inst : ListColorInstance) (m : ℕ) (c : Fin k) :
    Finset (Finset (Fin inst.G.n)) :=
  Finset.univ.filter fun I =>
    (∀ u ∈ I, c ∈ colorListOf k inst u) ∧
    (∀ u ∈ I, ∀ v ∈ I, ¬ inst.G.toSimpleGraph.Adj u v) ∧
    (∀ j < m, (inst.lists.getD (j * d) []).getD c.val false = true →
      ∃ u ∈ I, j * d ≤ u.val ∧ u.val < (j + 1) * d)

/-- Exact equivalence between `HasListColoringAdj k inst` and existence of a cover by
`blockFamily k d inst m`. -/
theorem hasListColoringAdj_iff_exists_blockCover {k d : ℕ} (hd : 1 ≤ d)
    {inst : ListColorInstance} {m : ℕ} (hlay : ValidBlockLayout k d inst m) :
    HasListColoringAdj k inst ↔
      ∃ I ∈ Fintype.piFinset (blockFamily k d inst m),
        Finset.univ.biUnion I = Finset.univ := by
  obtain ⟨hmd, _, hindep, hnbr⟩ := hlay
  constructor
  · intro h
    rw [HasListColoringAdj, hasListColoring_iff] at h
    rcases h with ⟨col, hcol⟩
    let I : Fin k → Finset (Fin inst.G.n) := fun c =>
      let C := Finset.univ.filter fun u => col u = c
      C ∪ Finset.univ.filter fun u =>
        ∃ j < m, u.val = j * d ∧
          (inst.lists.getD (j * d) []).getD c.val false = true ∧
          ∀ w ∈ C, ¬ (j * d ≤ w.val ∧ w.val < (j + 1) * d)
    refine ⟨I, Fintype.mem_piFinset.mpr fun c => ?_, ?_⟩
    · simp only [blockFamily, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_union.mp hu with hC | hadd
        · have hcu : col u = c := (Finset.mem_filter.mp hC).2
          rw [← hcu]; exact hcol u
        · rcases (Finset.mem_filter.mp hadd).2 with ⟨j, _, huv, hav, _⟩
          simp only [colorListOf, Finset.mem_filter, Finset.mem_univ, true_and, huv, hav]
      · intro u hu v hv hadj
        rcases Finset.mem_union.mp hu with huC | huA <;>
          rcases Finset.mem_union.mp hv with hvC | hvA
        · exact col.valid hadj
            ((Finset.mem_filter.mp huC).2.trans (Finset.mem_filter.mp hvC).2.symm)
        · rcases (Finset.mem_filter.mp hvA).2 with ⟨j, hj, hvj, _, hmiss⟩
          have hjlt : j * d < inst.G.n := by omega
          have hveq : v = ⟨j * d, hjlt⟩ := Fin.ext hvj
          rw [hveq] at hadj
          exact hmiss u huC (hnbr j hj hjlt u hadj.symm)
        · rcases (Finset.mem_filter.mp huA).2 with ⟨j, hj, huj, _, hmiss⟩
          have hjlt : j * d < inst.G.n := by omega
          have hueq : u = ⟨j * d, hjlt⟩ := Fin.ext huj
          rw [hueq] at hadj
          exact hmiss v hvC (hnbr j hj hjlt v hadj)
        · rcases (Finset.mem_filter.mp huA).2 with ⟨j₁, hj₁, huj₁, _, _⟩
          rcases (Finset.mem_filter.mp hvA).2 with ⟨j₂, hj₂, hvj₂, _, _⟩
          have h1 : j₁ * d < inst.G.n := by omega
          have h2 : j₂ * d < inst.G.n := by omega
          have hu_eq : u = ⟨j₁ * d, h1⟩ := Fin.ext huj₁
          have hv_eq : v = ⟨j₂ * d, h2⟩ := Fin.ext hvj₂
          rw [hu_eq, hv_eq] at hadj
          exact hindep j₁ hj₁ j₂ hj₂ h1 h2 hadj
      · intro j hj hav
        by_cases hhit : ∃ w ∈ Finset.univ.filter (fun u => col u = c),
            j * d ≤ w.val ∧ w.val < (j + 1) * d
        · rcases hhit with ⟨w, hwC, hlo, hhi⟩
          exact ⟨w, Finset.mem_union.mpr (Or.inl hwC), hlo, hhi⟩
        · have hjlt : j * d < inst.G.n := by
            have : j * d + d ≤ m * d := by
              calc j * d + d = (j + 1) * d := by ring
                _ ≤ m * d := Nat.mul_le_mul_right d hj
            omega
          refine ⟨⟨j * d, hjlt⟩, Finset.mem_union.mpr (Or.inr ?_), le_rfl, ?_⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨j, hj, rfl, hav, fun w hwC hband => hhit ⟨w, hwC, hband⟩⟩⟩
          · change j * d < (j + 1) * d
            have : (j + 1) * d = j * d + d := by ring
            omega
    · ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨col u, Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))⟩
  · rintro ⟨I, hI, hcov⟩
    have hI' : ∀ c, I c ∈ blockFamily k d inst m c := Fintype.mem_piFinset.mp hI
    have hex : ∀ u : Fin inst.G.n, ∃ c : Fin k, u ∈ I c := fun u => by
      have hu : u ∈ Finset.univ.biUnion I := hcov.symm ▸ Finset.mem_univ u
      rcases Finset.mem_biUnion.mp hu with ⟨c, _, huc⟩
      exact ⟨c, huc⟩
    classical
    let colFun : Fin inst.G.n → Fin k := fun u => Classical.choose (hex u)
    have hmem : ∀ u, u ∈ I (colFun u) := fun u => Classical.choose_spec (hex u)
    rw [HasListColoringAdj, hasListColoring_iff]
    refine ⟨SimpleGraph.Coloring.mk colFun ?_, ?_⟩
    · intro u v hadj heq
      have hspec := (Finset.mem_filter.mp (hI' (colFun u))).2.2.1
      exact hspec u (hmem u) v (heq ▸ hmem v) hadj
    · intro u
      exact (Finset.mem_filter.mp (hI' (colFun u))).2.1 u (hmem u)

/-! ### Executable block-product inclusion-exclusion algorithm -/

/-- Row `(bs, vals)` of the block-product zeta table: `bs` is a rotated length-`n` bitvector and
`vals` is a length-`k` vector of nonnegative counts (one per color). -/
abbrev BlockRow := List Bool × List ℕ

/-- Canonical encoding of `BlockRow`. -/
def encBlockRow : BlockRow ↪ List Bool :=
  encPair encBits (encList encNat)

/-- Bitwise subset check `P ⊆ Y` on length-`d` bitvectors. -/
def subBits (d : ℕ) (P Y : List Bool) : Bool :=
  (List.range d).all fun i => !P.getD i false || Y.getD i false

/-- Local block partial order on `nonemptyPatterns d`: if `allowHead = true`, standard bitwise
inclusion `P ⊆ Y`; if `allowHead = false`, the singleton `{0}` encodes `∅` (below every `Y`)
while patterns with head bit `false` use `P ⊆ Y`. -/
def blockLe (d : ℕ) (allowHead : Bool) (P Y : List Bool) : Bool :=
  if allowHead then subBits d P Y
  else decide (P = true :: List.replicate (d - 1) false) || (!P.getD 0 false && subBits d P Y)

/-- Decode a single length-`d` block pattern `blk` into the represented subset of block `j` for
a color whose availability at the block head `v_j` is `allowHead`. -/
def decodeBlock (d : ℕ) (allowHead : Bool) (blk : List Bool) : Option (List Bool) :=
  if allowHead then some blk
  else if decide (blk = true :: List.replicate (d - 1) false) then some (List.replicate d false)
  else if !blk.getD 0 false then some blk
  else none

/-- Check whether `bs` decodes to a valid member of `blockFamily k d inst m c`. -/
def validDecodedSet (d : ℕ) (inst : ListColorInstance) (m c : ℕ) (bs : List Bool) : Bool :=
  let okBlocks := (List.range m).all fun j =>
    let allowHead := (inst.lists.getD (j * d) []).getD c false
    (decodeBlock d allowHead ((bs.drop (j * d)).take d)).isSome
  if !okBlocks then false
  else
    let realBs := ((List.range m).flatMap fun j =>
      let allowHead := (inst.lists.getD (j * d) []).getD c false
      (decodeBlock d allowHead ((bs.drop (j * d)).take d)).getD []) ++ bs.drop (m * d)
    let okLists := (List.range inst.G.n).all fun u =>
      !realBs.getD u false || (inst.lists.getD u []).getD c false
    let okIndep := (List.range inst.G.n).all fun u =>
      !realBs.getD u false ||
        (List.range inst.G.n).all fun v =>
          !realBs.getD v false || !inst.G.adj.getD (u * inst.G.n + v) false
    okLists && okIndep

/-- Extend a list of bitvector prefixes by all `2 ^ d - 1` patterns in `nonemptyPatterns d`. -/
def extBlock (d : ℕ) (L : List (List Bool)) : List (List Bool) :=
  L.flatMap fun bs => (nonemptyPatterns d).map (bs ++ ·)

/-- Extend a list of bitvector prefixes by `[false]` and `[true]`. -/
def extBit (L : List (List Bool)) : List (List Bool) :=
  L.flatMap fun bs => [bs ++ [false], bs ++ [true]]

/-- Initial table row `(bs, [1 or 0 for c < k])`. -/
def initBlockRow (k d : ℕ) (inst : ListColorInstance) (m : ℕ) (bs : List Bool) : BlockRow :=
  (bs, (List.range k).map fun c => if validDecodedSet d inst m c bs then 1 else 0)

/-- Chunk butterfly for one remainder-vertex zeta pass (block size 2). -/
def singleZetaChunk (k : ℕ) (q : Unit × List BlockRow) : List BlockRow :=
  let r0 := q.2.getD 0 ([], [])
  let r1 := q.2.getD 1 ([], [])
  [(rotR r0.1, r0.2),
   (rotR r1.1, (List.range k).map fun c => r0.2.getD c 0 + r1.2.getD c 0)]

/-- One streaming zeta pass over a single remainder coordinate. -/
def singleZetaPass (k : ℕ) (L : List BlockRow) : List BlockRow :=
  deinterleave 2 (chunkEmit 2 (singleZetaChunk k) () L)

/-- Chunk transform for one block zeta pass (block size `2 ^ d - 1`). -/
def blockZetaChunk (k d : ℕ) (q : (ListColorInstance × ℕ × ℕ) × List BlockRow) : List BlockRow :=
  let inst := q.1.1
  let m := q.1.2.1
  let p := q.1.2.2
  let j := m - 1 - p
  let pats := nonemptyPatterns d
  let B := 2 ^ d - 1
  (List.range B).map fun yIdx =>
    let Y := pats.getD yIdx []
    let rowY := q.2.getD yIdx ([], [])
    let newKey := rotR^[d] rowY.1
    let newVals := (List.range k).map fun c =>
      let allowHead := (inst.lists.getD (j * d) []).getD c false
      ((List.range B).map fun tIdx =>
        let P := pats.getD tIdx []
        if blockLe d allowHead P Y then (q.2.getD tIdx ([], [])).2.getD c 0 else 0).sum
    (newKey, newVals)

/-- One streaming block-zeta pass advancing pass index `p` to `p + 1`. -/
def blockZetaStep (k d : ℕ) (st : (ListColorInstance × ℕ × ℕ) × List BlockRow) :
    (ListColorInstance × ℕ × ℕ) × List BlockRow :=
  ((st.1.1, st.1.2.1, st.1.2.2 + 1),
    deinterleave (2 ^ d - 1) (chunkEmit (2 ^ d - 1) (blockZetaChunk k d) st.1 st.2))

/-- Product of the first `k` entries of `vals`. -/
def prodTake (vals : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prodTake vals k * vals.getD k 0

/-- Accumulate `(evenSum, oddSum)` for inclusion-exclusion parity summation. -/
def incExclAcc (k n : ℕ) (acc : IntPair) (r : BlockRow) : IntPair :=
  let p := prodTake r.2 k
  if decide ((n - bitWeight r.1) % 2 = 0) then (acc.1 + p, acc.2) else (acc.1, acc.2 + p)

/-- Streaming fold computing `(evenSum, oddSum)` over the final block-zeta table. -/
def incExclSum (k n : ℕ) (L : List BlockRow) : IntPair :=
  L.foldl (incExclAcc k n) (0, 0)

/-- Guarded effective block count `m'`: equals `m` when `m * d ≤ inst.G.n`, and `0` otherwise. -/
def effBlocks (d : ℕ) (inst : ListColorInstance) (m : ℕ) : ℕ :=
  if m * d ≤ inst.G.n then m else 0

/-- Complete block-product upward-closed inclusion-exclusion list-coloring decision algorithm. -/
def blockListColorDecide (k d : ℕ) (inst : ListColorInstance) (m : ℕ) : Bool :=
  let m' := effBlocks d inst m
  let r := inst.G.n - m' * d
  let keys := extBit^[r] ((extBlock d)^[m'] [[]])
  let L0 := keys.map (initBlockRow k d inst m')
  let L1 := (singleZetaPass k)^[r] L0
  let L2 := ((blockZetaStep k d)^[m'] ((inst, m', 0), L1)).2
  let tot := incExclSum k inst.G.n L2
  !decide (tot.1 = tot.2)

/-! ### Correctness of `blockListColorDecide` -/

/-- Right-rotating `a ++ y` by `y.length` moves `y` to the front. -/
theorem iterate_rotR_append (a y : List Bool) :
    rotR^[y.length] (a ++ y) = y ++ a := by
  induction y using List.reverseRecOn generalizing a with
  | nil => simp
  | append_singleton y' b ih =>
    rw [List.length_append, List.length_singleton, Function.iterate_succ_apply,
      ← List.append_assoc, rotR_append_singleton]
    have h1 : b :: (a ++ y') = (b :: a) ++ y' := rfl
    rw [h1, ih (b :: a)]
    simp [List.append_assoc]

/-- Exact description of `(extBlock d)^[m] [[]]`. -/
theorem iterate_extBlock (d m : ℕ) :
    (extBlock d)^[m] [[]] =
      (cartProdR (List.replicate m (nonemptyPatterns d))).map List.flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, extBlock, List.replicate_succ',
      cartProdR_append_singleton, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun u _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun y _ => by simp

/-- Exact description of `extBit^[r]` on a flattened `cartProdR`. -/
theorem iterate_extBit (Ps : List (List (List Bool))) (r : ℕ) :
    extBit^[r] ((cartProdR Ps).map List.flatten) =
      (cartProdR (Ps ++ List.replicate r [[false], [true]])).map List.flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, extBit, List.replicate_succ', ← List.append_assoc,
      cartProdR_append_singleton, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun u _ => by simp

/-- `prodTake vals k` equals the `Fin k` product of entries. -/
theorem prodTake_eq_finset_prod (vals : List ℕ) (k : ℕ) :
    prodTake vals k = ∏ c : Fin k, vals.getD c.val 0 := by
  induction k with
  | zero => simp [prodTake]
  | succ k ih =>
    rw [prodTake, ih, Fin.prod_univ_castSucc]
    rfl

/-- Signed integer value of `incExclSum`. -/
theorem incExclSum_toInt (k n : ℕ) (L : List BlockRow) :
    intPairToInt (incExclSum k n L) =
      (L.map fun r => (-1 : ℤ) ^ (n - bitWeight r.1) * (prodTake r.2 k : ℤ)).sum := by
  have haux : ∀ (xs : List BlockRow) (acc : IntPair),
      intPairToInt (xs.foldl (incExclAcc k n) acc) =
        intPairToInt acc +
          (xs.map fun r => (-1 : ℤ) ^ (n - bitWeight r.1) * (prodTake r.2 k : ℤ)).sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons r xs ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      dsimp only [incExclAcc]
      by_cases hev : (n - bitWeight r.1) % 2 = 0
      · have hneg : (-1 : ℤ) ^ (n - bitWeight r.1) = 1 := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hev
          rw [hq, pow_mul]; norm_num
        simp only [hev, decide_true, ↓reduceIte, intPairToInt_eq, Nat.cast_add, hneg, one_mul]
        ring
      · have hodd : (n - bitWeight r.1) % 2 = 1 := by omega
        have hneg : (-1 : ℤ) ^ (n - bitWeight r.1) = -1 := by
          have hdiv : n - bitWeight r.1 = 2 * ((n - bitWeight r.1) / 2) + 1 := by omega
          rw [hdiv, pow_succ, pow_mul]; norm_num
        simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte, intPairToInt_eq, Nat.cast_add,
          hneg]
        ring
  simpa [incExclSum, intPairToInt_eq] using haux L (0, 0)

/-- Single-bit ordering on 1-element bitvectors `[false] ≤ [true]`. -/
def bitLe (a b : List Bool) : Bool :=
  !a.getD 0 false || b.getD 0 false

/-- Exact decoding specification of `decodeBlock`. -/
theorem decodeBlock_spec {d : ℕ} (hd : 1 ≤ d) (allowHead : Bool) {blk : List Bool}
    (hblk : blk ∈ nonemptyPatterns d) :
    match decodeBlock d allowHead blk with
    | none => allowHead = false ∧ blk.getD 0 false = true ∧
        blk ≠ true :: List.replicate (d - 1) false
    | some real => real.length = d ∧
        (allowHead = true → real = blk ∧ real ≠ List.replicate d false) ∧
        (allowHead = false → real.getD 0 false = false ∧
          (real = List.replicate d false ↔ blk = true :: List.replicate (d - 1) false) ∧
          (real ≠ List.replicate d false → real = blk)) := by
  obtain ⟨hlen, hne0⟩ := mem_nonemptyPatterns_iff.mp hblk
  dsimp only [decodeBlock]
  cases allowHead with
  | true => simp [hlen, hne0]
  | false =>
    by_cases hsing : blk = true :: List.replicate (d - 1) false
    · simp only [Bool.false_eq_true, ↓reduceIte, hsing, decide_true, List.length_replicate,
        false_implies, true_implies, true_and, ne_eq, not_true_eq_false, and_true]
      cases d with | zero => omega | succ d' => simp
    · cases h0 : blk.getD 0 false
      · simpa [hsing, hne0, hlen] using h0
      · simp [hsing]

/-- Bitwise inclusion characterization of `subBits`. -/
theorem subBits_iff {d : ℕ} {P Y : List Bool} :
    subBits d P Y = true ↔ ∀ i < d, P.getD i false = true → Y.getD i false = true := by
  simp only [subBits, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h i hi hP
    rcases h i hi with h1 | h2
    · rw [hP] at h1; exact absurd h1 (by decide)
    · exact h2
  · intro h i hi
    cases hP : P.getD i false with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h i hi hP)

/-- `blockLe` characterizes subset inclusion on decoded blocks. -/
theorem blockLe_iff_decoded_sub {d : ℕ} (hd : 1 ≤ d) (allowHead : Bool)
    {P Y real : List Bool} (hP : P ∈ nonemptyPatterns d) (_hY : Y ∈ nonemptyPatterns d)
    (hdec : decodeBlock d allowHead P = some real) :
    blockLe d allowHead P Y = true ↔
      ∀ i < d, real.getD i false = true → Y.getD i false = true := by
  have hspec := decodeBlock_spec hd allowHead hP
  rw [hdec] at hspec
  obtain ⟨_, hT, hF⟩ := hspec
  dsimp only [blockLe]
  cases allowHead with
  | true =>
    obtain ⟨hEq, _⟩ := hT rfl
    rw [hEq]
    simpa using subBits_iff (d := d) (P := P) (Y := Y)
  | false =>
    obtain ⟨h0, hzero, hnz⟩ := hF rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, Bool.not_eq_true']
    by_cases hsing : P = true :: List.replicate (d - 1) false
    · have hreal : real = List.replicate d false := hzero.mpr hsing
      subst hreal
      simp only [hsing, true_or, true_iff]
      intro i hi hget
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at hget
      exact absurd hget (by decide)
    · have hreal_ne : real ≠ List.replicate d false := fun h => hsing (hzero.mp h)
      have hreal_eq : real = P := hnz hreal_ne
      subst hreal_eq
      simp only [hsing, false_or, h0, true_and]
      exact subBits_iff

/-- Flattened length of an element of the block-product table. -/
theorem flatten_mem_cartProdR_length {d m r : ℕ} {w : List (List Bool)}
    (hw : w ∈ cartProdR
      (List.replicate m (nonemptyPatterns d) ++ List.replicate r [[false], [true]])) :
    w.flatten.length = m * d + r := by
  obtain ⟨hlen, hmem⟩ := mem_cartProdR_iff.mp hw
  have hlen' : w.length = m + r := by simpa using hlen
  have hsum : (w.map List.length).sum = m * d + r := by
    have heq : w.map List.length = List.replicate m d ++ List.replicate r 1 := by
      refine List.ext_getElem (by simp [hlen']) fun i hi1 hi2 => ?_
      rw [List.getElem_map]
      have himr : i < m + r := by simpa [hlen'] using hi1
      have hi' : i < (List.replicate m (nonemptyPatterns d) ++
          List.replicate r [[false], [true]]).length := by simp; omega
      have hmi := hmem i hi'
      by_cases him : i < m
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi ⊢
        exact length_of_mem_nonemptyPatterns hmi
      · rw [List.getElem_append_right (by simp; omega)] at hmi
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_replicate] at hmi ⊢
        rcases List.mem_cons.mp hmi with h | h
        · rw [h]; rfl
        · rw [List.mem_singleton.mp h]; rfl
    rw [heq, List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul,
      mul_one]
  rwa [List.length_flatten]

/-- Block-position bit lookup in a flattened `cartProdR` element. -/
theorem flatten_getD_block {d m r : ℕ} {w : List (List Bool)}
    (hw : w ∈ cartProdR
      (List.replicate m (nonemptyPatterns d) ++ List.replicate r [[false], [true]]))
    {j i : ℕ} (hj : j < m) (hi : i < d) :
    w.flatten.getD (j * d + i) false = (w.getD j []).getD i false := by
  obtain ⟨hlen, hmem⟩ := mem_cartProdR_iff.mp hw
  have hlen' : w.length = m + r := by simpa using hlen
  have hblk_len : ∀ (t : ℕ) (ht : t < m), (w[t]'(by omega)).length = d := fun t ht => by
    have hmi := hmem t (by simp; omega)
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
    exact length_of_mem_nonemptyPatterns hmi
  have hpref : (w.take j).flatten.length = j * d := by
    rw [List.length_flatten]
    have : (w.take j).map List.length = List.replicate j d := by
      refine List.ext_getElem (by simp; omega) fun t ht1 _ => ?_
      rw [List.getElem_map, List.getElem_take, List.getElem_replicate]
      exact hblk_len t (by simp at ht1; omega)
    rw [this, List.sum_replicate, smul_eq_mul]
  have hsplit : w = w.take j ++ w[j]'(by omega) :: w.drop (j + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hflat : w.flatten = (w.take j).flatten ++ w[j]'(by omega) ++ (w.drop (j + 1)).flatten := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons, ← List.append_assoc]
  rw [hflat, List.getD_eq_getElem _ _ (by
    rw [List.length_append, List.length_append, hpref, hblk_len j hj]; omega)]
  rw [List.getElem_append_left (by rw [List.length_append, hpref, hblk_len j hj]; omega),
    List.getElem_append_right (by rw [hpref]; omega)]
  have hsub : j * d + i - (w.take j).flatten.length = i := by rw [hpref]; omega
  simp only [hsub]
  have hgj : w.getD j [] = w[j]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  rw [hgj, List.getD_eq_getElem _ _ (by rw [hblk_len j hj]; exact hi)]

/-- Slice extraction of block `j` from a flattened `cartProdR` element. -/
theorem flatten_drop_take_block {d m r : ℕ} {w : List (List Bool)}
    (hw : w ∈ cartProdR
      (List.replicate m (nonemptyPatterns d) ++ List.replicate r [[false], [true]]))
    {j : ℕ} (hj : j < m) :
    (w.flatten.drop (j * d)).take d = w.getD j [] := by
  obtain ⟨hlen, hmem⟩ := mem_cartProdR_iff.mp hw
  have hlen' : w.length = m + r := by simpa using hlen
  have hmi := hmem j (by simp; omega)
  rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
  have hjl : (w.getD j []).length = d := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact length_of_mem_nonemptyPatterns hmi
  have hfl := flatten_mem_cartProdR_length hw
  have hjd : j * d + d ≤ m * d + r := by
    have : (j + 1) * d ≤ m * d := Nat.mul_le_mul_right d hj
    linarith
  refine List.ext_getElem (by rw [List.length_take, List.length_drop, hfl, hjl]; omega)
    fun i hi1 hi2 => ?_
  have hid : i < d := by rw [hjl] at hi2; exact hi2
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ false (by omega),
    flatten_getD_block hw hj hid, List.getD_eq_getElem _ _ hi2]

/-- Remainder-position bit lookup in a flattened `cartProdR` element. -/
theorem flatten_getD_rem {d m r : ℕ} {w : List (List Bool)}
    (hw : w ∈ cartProdR
      (List.replicate m (nonemptyPatterns d) ++ List.replicate r [[false], [true]]))
    {s : ℕ} (hs : s < r) :
    w.flatten.getD (m * d + s) false = (w.getD (m + s) []).getD 0 false := by
  obtain ⟨hlen, hmem⟩ := mem_cartProdR_iff.mp hw
  have hlen' : w.length = m + r := by simpa using hlen
  have hlen_i : ∀ (t : ℕ) (ht : t < m + r), (w[t]'(by omega)).length = if t < m then d else 1 :=
    fun t ht => by
      have hmi := hmem t (by simp; omega)
      by_cases htm : t < m
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
        simp [htm, length_of_mem_nonemptyPatterns hmi]
      · rw [List.getElem_append_right (by simp; omega)] at hmi
        simp only [List.length_replicate, List.getElem_replicate] at hmi
        simp only [htm, ↓reduceIte]
        rcases List.mem_cons.mp hmi with h | h
        · rw [h]; rfl
        · rw [List.mem_singleton.mp h]; rfl
  have hpref : (w.take (m + s)).flatten.length = m * d + s := by
    rw [List.length_flatten]
    have : (w.take (m + s)).map List.length = List.replicate m d ++ List.replicate s 1 := by
      refine List.ext_getElem (by simp; omega) fun t ht1 _ => ?_
      rw [List.getElem_map, List.getElem_take, hlen_i t (by simp at ht1; omega)]
      by_cases htm : t < m
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]; simp [htm]
      · rw [List.getElem_append_right (by simp; omega)]; simp [htm]
    rw [this, List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul,
      mul_one]
  have hsplit : w = w.take (m + s) ++ w[m + s]'(by omega) :: w.drop (m + s + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hflat : w.flatten = (w.take (m + s)).flatten ++ w[m + s]'(by omega) ++
      (w.drop (m + s + 1)).flatten := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons, ← List.append_assoc]
  have h1 : (w[m + s]'(by omega)).length = 1 := by
    simpa using hlen_i (m + s) (by omega)
  rw [hflat, List.getD_eq_getElem _ _ (by
    rw [List.length_append, List.length_append, hpref, h1]; omega)]
  rw [List.getElem_append_left (by rw [List.length_append, hpref, h1]; omega),
    List.getElem_append_right hpref.le]
  have hsub : m * d + s - (w.take (m + s)).flatten.length = 0 := by rw [hpref]; omega
  simp only [hsub]
  have hgms : w.getD (m + s) [] = w[m + s]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  rw [hgms, List.getD_eq_getElem _ _ (by omega)]

/-- Factor list after `t` singleton passes and `p` block passes. -/
def stageFactors (d m r t p : ℕ) : List (List (List Bool)) :=
  List.replicate p (nonemptyPatterns d) ++
    List.replicate t [[false], [true]] ++
    List.replicate (m - p) (nonemptyPatterns d) ++
    List.replicate (r - t) [[false], [true]]

/-- Semantic count after `t ≤ r` singleton passes and `p ≤ m` block passes (with `p = 0` while
`t < r`). -/
def stageCount (d : ℕ) (inst : ListColorInstance) (m r t p c : ℕ)
    (w : List (List Bool)) : ℕ :=
  let unrot := w.drop (p + t) ++ w.take (p + t)
  ((cartProdR (List.replicate m (nonemptyPatterns d) ++ List.replicate r [[false], [true]])).filter
    fun w0 =>
      validDecodedSet d inst m c w0.flatten &&
      (List.range (m - p)).all (fun j => decide (w0.getD j [] = unrot.getD j [])) &&
      (List.range p).all (fun q =>
        let j := m - p + q
        blockLe d ((inst.lists.getD (j * d) []).getD c false) (w0.getD j []) (unrot.getD j [])) &&
      (List.range (r - t)).all (fun s => decide (w0.getD (m + s) [] = unrot.getD (m + s) [])) &&
      (List.range t).all (fun q =>
        let s := r - t + q
        bitLe (w0.getD (m + s) []) (unrot.getD (m + s) []))).length


/-! ### Semantic API lemmas for cross-module proofs -/

/-- Exact unfolding of `stageFactors`. -/
theorem stageFactors_eq (d m r t p : ℕ) :
    stageFactors d m r t p =
      List.replicate p (nonemptyPatterns d) ++
        List.replicate t [[false], [true]] ++
        List.replicate (m - p) (nonemptyPatterns d) ++
        List.replicate (r - t) [[false], [true]] := by rfl

/-- Exact unfolding of `stageCount`. -/
theorem stageCount_eq (d : ℕ) (inst : ListColorInstance) (m r t p c : ℕ)
    (w : List (List Bool)) :
    stageCount d inst m r t p c w =
      let unrot := w.drop (p + t) ++ w.take (p + t)
      ((cartProdR (List.replicate m (nonemptyPatterns d) ++
          List.replicate r [[false], [true]])).filter fun w0 =>
        validDecodedSet d inst m c w0.flatten &&
        (List.range (m - p)).all (fun j => decide (w0.getD j [] = unrot.getD j [])) &&
        (List.range p).all (fun q =>
          let j := m - p + q
          blockLe d ((inst.lists.getD (j * d) []).getD c false) (w0.getD j [])
            (unrot.getD j [])) &&
        (List.range (r - t)).all (fun s =>
          decide (w0.getD (m + s) [] = unrot.getD (m + s) [])) &&
        (List.range t).all (fun q =>
          let s := r - t + q
          bitLe (w0.getD (m + s) []) (unrot.getD (m + s) []))).length := by rfl

/-- Exact unfolding of `singleZetaPass`. -/
theorem singleZetaPass_eq (k : ℕ) (L : List BlockRow) :
    singleZetaPass k L = deinterleave 2 (chunkEmit 2 (singleZetaChunk k) () L) := by rfl

/-- Exact unfolding of `singleZetaChunk`. -/
theorem singleZetaChunk_eq (k : ℕ) (q : Unit × List BlockRow) :
    singleZetaChunk k q =
      let r0 := q.2.getD 0 ([], [])
      let r1 := q.2.getD 1 ([], [])
      [(rotR r0.1, r0.2),
       (rotR r1.1, (List.range k).map fun c => r0.2.getD c 0 + r1.2.getD c 0)] := by rfl

/-- Exact unfolding of `blockZetaStep`. -/
theorem blockZetaStep_eq (k d : ℕ) (st : (ListColorInstance × ℕ × ℕ) × List BlockRow) :
    blockZetaStep k d st =
      ((st.1.1, st.1.2.1, st.1.2.2 + 1),
        deinterleave (2 ^ d - 1) (chunkEmit (2 ^ d - 1) (blockZetaChunk k d) st.1 st.2)) := by rfl

/-- Exact unfolding of `blockZetaChunk`. -/
theorem blockZetaChunk_eq (k d : ℕ) (q : (ListColorInstance × ℕ × ℕ) × List BlockRow) :
    blockZetaChunk k d q =
      let inst := q.1.1
      let m := q.1.2.1
      let p := q.1.2.2
      let j := m - 1 - p
      let pats := nonemptyPatterns d
      let B := 2 ^ d - 1
      (List.range B).map fun yIdx =>
        let Y := pats.getD yIdx []
        let rowY := q.2.getD yIdx ([], [])
        let newKey := rotR^[d] rowY.1
        let newVals := (List.range k).map fun c =>
          let allowHead := (inst.lists.getD (j * d) []).getD c false
          ((List.range B).map fun tIdx =>
            let P := pats.getD tIdx []
            if blockLe d allowHead P Y then (q.2.getD tIdx ([], [])).2.getD c 0 else 0).sum
        (newKey, newVals) := by rfl

/-- Exact unfolding of `initBlockRow`. -/
theorem initBlockRow_eq (k d : ℕ) (inst : ListColorInstance) (m : ℕ) (bs : List Bool) :
    initBlockRow k d inst m bs =
      (bs, (List.range k).map fun c => if validDecodedSet d inst m c bs then 1 else 0) := by rfl

/-- Exact unfolding of `bitLe`. -/
theorem bitLe_eq (a b : List Bool) : bitLe a b = (!a.getD 0 false || b.getD 0 false) := by rfl

/-- Exact unfolding of `decodeBlock`. -/
theorem decodeBlock_eq (d : ℕ) (allowHead : Bool) (blk : List Bool) :
    decodeBlock d allowHead blk =
      if allowHead then some blk
      else if decide (blk = true :: List.replicate (d - 1) false) then
        some (List.replicate d false)
      else if !blk.getD 0 false then some blk
      else none := by rfl

/-- Exact unfolding of `validDecodedSet`. -/
theorem validDecodedSet_eq (d : ℕ) (inst : ListColorInstance) (m c : ℕ) (bs : List Bool) :
    validDecodedSet d inst m c bs =
      let okBlocks := (List.range m).all fun j =>
        let allowHead := (inst.lists.getD (j * d) []).getD c false
        (decodeBlock d allowHead ((bs.drop (j * d)).take d)).isSome
      if !okBlocks then false
      else
        let realBs := ((List.range m).flatMap fun j =>
          let allowHead := (inst.lists.getD (j * d) []).getD c false
          (decodeBlock d allowHead ((bs.drop (j * d)).take d)).getD []) ++ bs.drop (m * d)
        let okLists := (List.range inst.G.n).all fun u =>
          !realBs.getD u false || (inst.lists.getD u []).getD c false
        let okIndep := (List.range inst.G.n).all fun u =>
          !realBs.getD u false ||
            (List.range inst.G.n).all fun v =>
              !realBs.getD v false || !inst.G.adj.getD (u * inst.G.n + v) false
        okLists && okIndep := by rfl

/-- Exact unfolding of `effBlocks`. -/
theorem effBlocks_eq (d : ℕ) (inst : ListColorInstance) (m : ℕ) :
    effBlocks d inst m = if m * d ≤ inst.G.n then m else 0 := by rfl

/-- Exact unfolding of `blockListColorDecide`. -/
theorem blockListColorDecide_eq (k d : ℕ) (inst : ListColorInstance) (m : ℕ) :
    blockListColorDecide k d inst m =
      let m' := effBlocks d inst m
      let r := inst.G.n - m' * d
      let keys := extBit^[r] ((extBlock d)^[m'] [[]])
      let L0 := keys.map (initBlockRow k d inst m')
      let L1 := (singleZetaPass k)^[r] L0
      let L2 := ((blockZetaStep k d)^[m'] ((inst, m', 0), L1)).2
      let tot := incExclSum k inst.G.n L2
      !decide (tot.1 = tot.2) := by rfl

/-- Explicit unfolding of `encBlockRow`. -/
theorem encBlockRow_apply (r : BlockRow) :
    encBlockRow r = encPair encBits (encList encNat) r := by rfl

/-- Exact unfolding of `extBlock`. -/
theorem extBlock_eq (d : ℕ) (L : List (List Bool)) :
    extBlock d L = L.flatMap fun bs => (nonemptyPatterns d).map (bs ++ ·) := by rfl

/-- Exact unfolding of `extBit`. -/
theorem extBit_eq (L : List (List Bool)) :
    extBit L = L.flatMap fun bs => [bs ++ [false], bs ++ [true]] := by rfl

/-- Exact unfolding of `incExclSum`. -/
theorem incExclSum_eq (k n : ℕ) (L : List BlockRow) :
    incExclSum k n L = L.foldl (incExclAcc k n) (0, 0) := by rfl

/-- Exact unfolding of `incExclAcc`. -/
theorem incExclAcc_eq (k n : ℕ) (acc : IntPair) (r : BlockRow) :
    incExclAcc k n acc r =
      let p := prodTake r.2 k
      if decide ((n - bitWeight r.1) % 2 = 0) then (acc.1 + p, acc.2)
      else (acc.1, acc.2 + p) := by rfl

/-- Exact unfolding of `prodTake` at `0`. -/
theorem prodTake_zero (vals : List ℕ) : prodTake vals 0 = 1 := by rfl

/-- Exact unfolding of `prodTake` at `k + 1`. -/
theorem prodTake_succ (vals : List ℕ) (k : ℕ) :
    prodTake vals (k + 1) = prodTake vals k * vals.getD k 0 := by rfl

/-- Exact unfolding of `subBits`. -/
theorem subBits_eq (d : ℕ) (P Y : List Bool) :
    subBits d P Y = (List.range d).all fun i => !P.getD i false || Y.getD i false := by rfl

/-- Exact unfolding of `blockLe`. -/
theorem blockLe_eq (d : ℕ) (allowHead : Bool) (P Y : List Bool) :
    blockLe d allowHead P Y =
      if allowHead then subBits d P Y
      else decide (P = true :: List.replicate (d - 1) false) ||
        (!P.getD 0 false && subBits d P Y) := by rfl

/-- Cross-module characterization of `ValidBlockLayout`. -/
theorem validBlockLayout_iff {k d : ℕ} {inst : ListColorInstance} {m : ℕ} :
    ValidBlockLayout k d inst m ↔
      m * d ≤ inst.G.n ∧
      (∀ j < m, ∃ c < k, (inst.lists.getD (j * d) []).getD c false = true) ∧
      (∀ j₁ < m, ∀ j₂ < m, ∀ (h1 : j₁ * d < inst.G.n) (h2 : j₂ * d < inst.G.n),
        ¬ inst.G.toSimpleGraph.Adj ⟨j₁ * d, h1⟩ ⟨j₂ * d, h2⟩) ∧
      (∀ j < m, ∀ (hj : j * d < inst.G.n) (u : Fin inst.G.n),
        inst.G.toSimpleGraph.Adj ⟨j * d, hj⟩ u → j * d ≤ u.val ∧ u.val < (j + 1) * d) := by rfl

/-- Membership characterization for `colorListOf`. -/
theorem mem_colorListOf_iff {k : ℕ} {inst : ListColorInstance} {u : Fin inst.G.n} {c : Fin k} :
    c ∈ colorListOf k inst u ↔ (inst.lists.getD u.val []).getD c.val false = true := by
  simp [colorListOf]

/-- Membership characterization for `blockFamily`. -/
theorem mem_blockFamily_iff {k d : ℕ} {inst : ListColorInstance} {m : ℕ} {c : Fin k}
    {I : Finset (Fin inst.G.n)} :
    I ∈ blockFamily k d inst m c ↔
      (∀ u ∈ I, c ∈ colorListOf k inst u) ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬ inst.G.toSimpleGraph.Adj u v) ∧
      (∀ j < m, (inst.lists.getD (j * d) []).getD c.val false = true →
        ∃ u ∈ I, j * d ≤ u.val ∧ u.val < (j + 1) * d) := by
  simp [blockFamily]

/-- Every `stageCount` entry is bounded by `(2 ^ d - 1) ^ m * 2 ^ r`. -/
theorem stageCount_le (d : ℕ) (inst : ListColorInstance) (m r t p c : ℕ) (w : List (List Bool)) :
    stageCount d inst m r t p c w ≤ (2 ^ d - 1) ^ m * 2 ^ r := by
  rcases inst with ⟨G, lists⟩
  dsimp only [stageCount]
  calc _ ≤ (cartProdR (List.replicate m (nonemptyPatterns d) ++
        List.replicate r [[false], [true]])).length := List.length_filter_le _ _
    _ = ((List.replicate m (nonemptyPatterns d) ++
        List.replicate r [[false], [true]]).map List.length).prod := length_cartProdR _
    _ = (2 ^ d - 1) ^ m * 2 ^ r := by
        simp [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
          length_nonemptyPatterns]

end Papers.arxiv_2607_27159
