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

public import Papers.arxiv_2607_27159.Forcing
public import Papers.arxiv_2607_27159.Zamir

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walk Engine for `Lemma lem:degen` (`main.tex:255-338`)

This module defines the promise problem `degenPromise` of `Lemma lem:degen`
(*Speedup for many mostly-light neighborhoods*, `main.tex:255-265`) and the stackless
polynomial-time branch walk `degenWalk`, together with exact shape invariants, degree-counting
lemmas, and polynomial-time multi-tape TM certificates. Base Case 2 lives in `DegenBase2.lean`.

## Main definitions

* `Papers.arxiv_2607_27159.IsMostlyLightVertex`, `Papers.arxiv_2607_27159.degenPromise`:
  promise condition and promise problem of `Lemma lem:degen`.
* `Papers.arxiv_2607_27159.degenChoices`, `Papers.arxiv_2607_27159.degenBranchFactor`:
  constant branch choice table of exact size `2 ^ k * ∑_{i ≤ c} C(d, i)`.
* `Papers.arxiv_2607_27159.degenStepState`, `Papers.arxiv_2607_27159.degenWalk`:
  single step and `L_max`-step stackless branch walk maintaining palette-assignment masks `W_R`.

## Main results

* `Papers.arxiv_2607_27159.computableInPolyTime_bitsToNat`: polynomial-time decoding of coin
  blocks via `Turing.MultiTapeTM.ofBits`.
* `Papers.arxiv_2607_27159.two_mul_degenHighVerts_gt_of_not_base2`: high-degree vertex count
  bound when Base Case 2 fails.
* `Papers.arxiv_2607_27159.computableInPolyTime_degenWalk`: polynomial-time certificate for
  `degenWalk` with degree independent of the threshold parameter `D_λ`.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-! ### Promise problem of `Lemma lem:degen` (`main.tex:255-265`) -/

/-- A vertex `v` is `(d, c, η)`-mostly-light under coloring `col` and profile `p` when
`deg(v) ≥ d` and there exists an `η`-good palette `R` such that at most `c` neighbors of `v`
have color outside `R` (`main.tex:260-262`). -/
@[expose] def IsMostlyLightVertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (p : Profile k (Fintype.card V))
    (col : G.Coloring (Fin k)) (d c : ℕ) (η : ℝ) (v : V) : Prop :=
  d ≤ G.degree v ∧
  ∃ R : Finset (Fin k), p.IsEtaGood η R ∧
    ((G.neighborFinset v).filter fun u => col u ∉ R).card ≤ c

/-- Monotonicity of `IsMostlyLightVertex` in the degree lower bound `d`. -/
theorem isMostlyLightVertex_mono_deg {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {p : Profile k (Fintype.card V)}
    {col : G.Coloring (Fin k)} {d₁ d₂ c : ℕ} {η : ℝ} {v : V} (hd : d₁ ≤ d₂)
    (h : IsMostlyLightVertex G p col d₂ c η v) :
    IsMostlyLightVertex G p col d₁ c η v :=
  ⟨hd.trans h.1, h.2⟩

/-- Antitonicity of `IsMostlyLightVertex` in the threshold `η`: any `η₂`-good palette is also
`η₁`-good when `η₁ ≤ η₂`. -/
theorem isMostlyLightVertex_mono_eta {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {p : Profile k (Fintype.card V)}
    {col : G.Coloring (Fin k)} {d c : ℕ} {η₁ η₂ : ℝ} {v : V} (hη : η₁ ≤ η₂)
    (h : IsMostlyLightVertex G p col d c η₂ v) :
    IsMostlyLightVertex G p col d c η₁ v := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨R, hgood, hcard⟩
  refine ⟨R, ?_, hcard⟩
  rw [Profile.isEtaGood_iff] at hgood ⊢
  linarith

/-- The finset of `(d, c, η)`-mostly-light vertices (via `Classical.decPred`). -/
noncomputable def mostlyLightFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (p : Profile k (Fintype.card V))
    (col : G.Coloring (Fin k)) (d c : ℕ) (η : ℝ) : Finset V :=
  @Finset.filter V (IsMostlyLightVertex G p col d c η) (Classical.decPred _) Finset.univ

/-- Membership characterization of `mostlyLightFinset`. -/
theorem mem_mostlyLightFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {p : Profile k (Fintype.card V)}
    {col : G.Coloring (Fin k)} {d c : ℕ} {η : ℝ} {v : V} :
    v ∈ mostlyLightFinset G p col d c η ↔ IsMostlyLightVertex G p col d c η v := by
  simp [mostlyLightFinset]

/-- The promise problem of `Lemma lem:degen` (`main.tex:255-265`):
* `yes`: `G` admits a `k`-coloring with profile `p` where at least a `15 / 16` fraction of
  vertices satisfy `IsMostlyLightVertex G p col d c η`;
* `no`: `G` is not `k`-colorable (under any profile). -/
noncomputable def degenPromise (k d c : ℕ) (η : ℝ) : PromiseProblem (ProfileInput k) where
  yes := {x | ∃ col : x.G.toSimpleGraph.Coloring (Fin k),
    ColoringHasProfile col x.p ∧
    (15 : ℝ) / 16 * (x.G.n : ℝ) ≤
      ((mostlyLightFinset x.G.toSimpleGraph
        (by simpa [Fintype.card_fin] using x.p) col d c η).card : ℝ)}
  no := {x | IsEmpty (x.G.toSimpleGraph.Coloring (Fin k))}
  disjoint := Set.disjoint_left.mpr fun _ ⟨col, _, _⟩ hno => hno.false col

/-- Membership in `(degenPromise k d c η).yes`. -/
theorem mem_degenPromise_yes {k d c : ℕ} {η : ℝ} {x : ProfileInput k} :
    x ∈ (degenPromise k d c η).yes ↔
      ∃ col : x.G.toSimpleGraph.Coloring (Fin k),
        ColoringHasProfile col x.p ∧
        (15 : ℝ) / 16 * (x.G.n : ℝ) ≤
          ((mostlyLightFinset x.G.toSimpleGraph
            (by simpa [Fintype.card_fin] using x.p) col d c η).card : ℝ) := by
  unfold degenPromise; rfl

/-- Membership in `(degenPromise k d c η).no`. -/
theorem mem_degenPromise_no {k d c : ℕ} {η : ℝ} {x : ProfileInput k} :
    x ∈ (degenPromise k d c η).no ↔ IsEmpty (x.G.toSimpleGraph.Coloring (Fin k)) := by
  unfold degenPromise; rfl

/-! ### `bitsToNat` polynomial-time bridge and `induceAdjGraph` certificate -/

/-- `Defs.bitsToNat` agrees identically with `Turing.MultiTapeTM.ofBits`. -/
theorem bitsToNat_eq_ofBits (w : List Bool) : bitsToNat w = ofBits w := by
  induction w with
  | nil =>
    rw [bitsToNat_nil]
    simpa using (ofBits_replicate_false 0).symm
  | cons b bs ih =>
    have happ : b :: bs = [b] ++ bs := rfl
    rw [bitsToNat_cons, happ, ofBits_append, List.length_singleton, pow_one, ih]
    cases b
    · have h0 : ofBits [false] = 0 := ofBits_replicate_false 1
      simp [h0]
    · have h1 : ofBits [true] = 1 := by
        rw [ofBits_eq_lsbValue, Cslib.BitString.lsbValue_eq_foldr_bit]
        rfl
      simp [h1]

/-- `Defs.bitsToNat` is polynomial-time computable (`encBits → encNat`). -/
theorem computableInPolyTime_bitsToNat :
    ComputableInPolyTime bitsToNat encBits encNat :=
  ComputableInPolyTime.bitsToNat.of_enc_eq fun w => congrArg encNat (bitsToNat_eq_ofBits w)

/-- `induceAdjGraph` is polynomial-time computable. -/
theorem computableInPolyTime_induceAdjGraph_pub :
    ComputableInPolyTime (fun p : AdjGraph × List ℕ => induceAdjGraph p.1 p.2)
      (encPair AdjGraph.encAdjGraph (encList encUnary)) AdjGraph.encAdjGraph := by
  let encP := encPair AdjGraph.encAdjGraph (encList encUnary)
  have hG : ComputableInPolyTime (fun p : AdjGraph × List ℕ => p.1) encP AdjGraph.encAdjGraph :=
    fst _ _
  have hvs : ComputableInPolyTime (fun p : AdjGraph × List ℕ => p.2) encP (encList encUnary) :=
    snd _ _
  have hinst : ComputableInPolyTime (fun p : AdjGraph × List ℕ => (⟨p.1, []⟩ : ListColorInstance))
      encP encListColorInstance :=
    (hG.prod (const ([] : List (List Bool)))).of_enc_eq fun _ => by rw [encListColorInstance_apply]
  have hind := computableInPolyTime_induceListColor.comp (hinst.prod hvs)
  exact ((fst AdjGraph.encAdjGraph (encList encBits)).comp
    (hind.of_enc_eq fun _ => by
      dsimp only [Function.comp_apply]; rw [encListColorInstance_apply])).of_enc_eq fun _ => by
        dsimp only [Function.comp_apply]; rw [induceListColor_G]

/-! ### Branch choice table and state helpers for `lem:degen` -/

/-- Constant table of all `(r_idx, drop_mask)` branch choices for a main step of `lem:degen`,
where `r_idx < 2 ^ k` indexes a palette in `lexBounded k k` and `drop_mask ∈ lexBounded d c`
marks at most `c` of the first `d` neighbors to drop (`main.tex:286, 305`). -/
def degenChoices (k d c : ℕ) : List (ℕ × List Bool) :=
  (List.range (2 ^ k)).flatMap fun r_idx =>
    (lexBounded d c).map fun drop_mask => (r_idx, drop_mask)

/-- Exact cardinality of `degenChoices k d c`: `2 ^ k * ∑_{i ≤ c} C(d, i)` (`main.tex:305`). -/
theorem length_degenChoices (k d c : ℕ) :
    (degenChoices k d c).length = 2 ^ k * ∑ i ∈ Finset.range (c + 1), d.choose i := by
  dsimp only [degenChoices]
  rw [List.length_flatMap]
  have hmap : ((List.range (2 ^ k)).map fun r_idx =>
      ((lexBounded d c).map fun drop_mask => (r_idx, drop_mask)).length) =
      List.replicate (2 ^ k) (∑ i ∈ Finset.range (c + 1), d.choose i) :=
    List.eq_replicate_iff.mpr ⟨by simp, fun l hl => by
      rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
      rw [List.length_map, length_lexBounded]⟩
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Branching factor `B := 2 ^ k * ∑_{i ≤ c} C(d, i)` of `Lemma lem:degen`. -/
def degenBranchFactor (k d c : ℕ) : ℕ := (degenChoices k d c).length

/-- `degenBranchFactor k d c` equals `2 ^ k * ∑_{i ≤ c} C(d, i)`. -/
theorem degenBranchFactor_eq (k d c : ℕ) :
    degenBranchFactor k d c = 2 ^ k * ∑ i ∈ Finset.range (c + 1), d.choose i :=
  length_degenChoices k d c

/-- `degenBranchFactor k d c` is always strictly positive. -/
theorem degenBranchFactor_pos (k d c : ℕ) : 0 < degenBranchFactor k d c := by
  rw [degenBranchFactor_eq]
  have hsum : 1 ≤ ∑ i ∈ Finset.range (c + 1), d.choose i := by
    calc 1 = d.choose 0 := by simp
      _ ≤ ∑ i ∈ Finset.range (c + 1), d.choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos c))
  exact Nat.mul_pos (Nat.two_pow_pos k) (by omega)

/-- Membership lookup into `degenChoices`: every `(r_idx, drop_mask)` with `r_idx < 2 ^ k` and
`drop_mask ∈ lexBounded d c` occurs at some index `< degenBranchFactor k d c`. -/
theorem exists_index_degenChoices {k d c r_idx : ℕ} {drop_mask : List Bool}
    (hr : r_idx < 2 ^ k) (hdrop : drop_mask ∈ lexBounded d c) :
    ∃ idx < degenBranchFactor k d c,
      (degenChoices k d c).getD idx (0, []) = (r_idx, drop_mask) := by
  have hmem : (r_idx, drop_mask) ∈ degenChoices k d c := by
    rw [degenChoices, List.mem_flatMap]
    exact ⟨r_idx, List.mem_range.mpr hr, List.mem_map.mpr ⟨drop_mask, hdrop, rfl⟩⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, heq⟩
  exact ⟨idx, hidx, by rw [List.getD_eq_getElem _ _ hidx, heq]⟩

/-- Initial palette-assignment state: `2 ^ k` empty length-`n` masks. -/
def degenInitSets (k n : ℕ) : List (List Bool) :=
  List.replicate (2 ^ k) (List.replicate n false)

/-- Equation lemma for `degenInitSets`. -/
theorem degenInitSets_eq (k n : ℕ) :
    degenInitSets k n = List.replicate (2 ^ k) (List.replicate n false) := by
  unfold degenInitSets; rfl

/-- Bitmask of unassigned vertices `U = V \ W`. -/
def unassignedMask (n : ℕ) (W_sets : List (List Bool)) : List Bool :=
  (List.range n).map fun v => !(W_sets.any fun m => m.getD v false)

/-- Ordered list of unassigned vertices `U = V \ W`. -/
def unassignedVerts (n : ℕ) (W_sets : List (List Bool)) : List ℕ :=
  (List.range n).filter fun v => (unassignedMask n W_sets).getD v false

/-- Ordered list of assigned vertices `W`. -/
def assignedVerts (n : ℕ) (W_sets : List (List Bool)) : List ℕ :=
  (List.range n).filter fun v => !(unassignedMask n W_sets).getD v false

/-- Palette indices `r_idx < 2 ^ k` whose assigned set has size `≥ thresh` and whose palette mass
meets the `η`-good integer floor bound `(num * n) / den`. -/
def largePalettes (k num den : ℕ) (x : ProfileInput k) (thresh : ℕ)
    (W_sets : List (List Bool)) : List ℕ :=
  (List.range (2 ^ k)).filter fun r_idx =>
    decide (thresh ≤ bitWeight ((W_sets.getD r_idx []).take x.G.n)) &&
    decide (paletteCountBits k (profileCountsList x.p) ((lexBounded k k).getD r_idx []) ≤
      (num * x.G.n) / den)

/-- Base Case 1 predicate: at least one `η`-good palette has `|W_R| ≥ thresh`. -/
def isDegenBase1 (k num den : ℕ) (x : ProfileInput k) (thresh : ℕ)
    (W_sets : List (List Bool)) : Bool :=
  decide (0 < (largePalettes k num den x thresh W_sets).length)

/-- Equation lemma for `isDegenBase1`. -/
theorem isDegenBase1_eq (k num den : ℕ) (x : ProfileInput k) (thresh : ℕ)
    (W_sets : List (List Bool)) :
    isDegenBase1 k num den x thresh W_sets =
      decide (0 < (largePalettes k num den x thresh W_sets).length) := by rfl

/-- Membership characterization of `largePalettes`. -/
theorem mem_largePalettes_iff {k num den : ℕ} {x : ProfileInput k} {thresh : ℕ}
    {W_sets : List (List Bool)} {r_idx : ℕ} :
    r_idx ∈ largePalettes k num den x thresh W_sets ↔
      r_idx < 2 ^ k ∧
      thresh ≤ bitWeight ((W_sets.getD r_idx []).take x.G.n) ∧
      paletteCountBits k (profileCountsList x.p) ((lexBounded k k).getD r_idx []) ≤
        (num * x.G.n) / den := by
  simp [largePalettes]

/-- Base Case 2 predicate: at least half of `U` has degree `≤ d` in `G[U]`. -/
def isDegenBase2 (d : ℕ) (G : AdjGraph) (W_sets : List (List Bool)) : Bool :=
  isFracBounded 2 d (induceAdjGraph G (unassignedVerts G.n W_sets))

/-- Equation lemma for `isDegenBase2`. -/
theorem isDegenBase2_eq (d : ℕ) (G : AdjGraph) (W_sets : List (List Bool)) :
    isDegenBase2 d G W_sets =
      isFracBounded 2 d (induceAdjGraph G (unassignedVerts G.n W_sets)) := by
  unfold isDegenBase2; rfl

/-- Vertices in `U` whose degree in `G[U]` is strictly greater than `d` (hence `≥ d + 1 ≥ d`). -/
def degenHighVerts (d : ℕ) (G : AdjGraph) (W_sets : List (List Bool)) : List ℕ :=
  let U := unassignedMask G.n W_sets
  (List.range G.n).filter fun v => U.getD v false && decide (d < degInMask G U v)

/-- Equation lemma for `degenHighVerts`. -/
theorem degenHighVerts_eq (d : ℕ) (G : AdjGraph) (W_sets : List (List Bool)) :
    degenHighVerts d G W_sets =
      (List.range G.n).filter fun v =>
        (unassignedMask G.n W_sets).getD v false &&
          decide (d < degInMask G (unassignedMask G.n W_sets) v) := by
  unfold degenHighVerts; rfl

/-- One step of the `lem:degen` branch walk (`main.tex:285-287`). -/
def degenStepState (k num den d c : ℕ) (x : ProfileInput k) (thresh : ℕ)
    (W_sets : List (List Bool)) (coin_block : List Bool) (choice_idx : ℕ) : List (List Bool) :=
  if isDegenBase1 k num den x thresh W_sets || isDegenBase2 d x.G W_sets then W_sets
  else
    let U := unassignedMask x.G.n W_sets
    let high := degenHighVerts d x.G W_sets
    if decide (high.length = 0) then W_sets
    else
      let idx := min high.length (bitsToNat coin_block % high.length)
      let u := high.getD idx 0
      let nbrs := (List.range x.G.n).filter fun v => U.getD v false && adjBit x.G u v
      let ch := (degenChoices k d c).getD choice_idx (0, [])
      let r_idx := ch.1
      let drop_mask := ch.2
      let R_bits := (lexBounded k k).getD r_idx []
      if decide (paletteCountBits k (profileCountsList x.p) R_bits ≤ (num * x.G.n) / den) then
        let kept := ((List.range d).filter fun j => !drop_mask.getD j false).map fun j =>
          nbrs.getD j x.G.n
        (List.range (2 ^ k)).map fun r =>
          if decide (r = r_idx) then
            (List.range x.G.n).map fun v =>
              (W_sets.getD r []).getD v false || kept.any (fun z => z == v)
          else (W_sets.getD r []).take x.G.n
      else W_sets

/-- Equation lemma for `degenStepState`. -/
theorem degenStepState_eq (k num den d c : ℕ) (x : ProfileInput k) (thresh : ℕ)
    (W_sets : List (List Bool)) (coin_block : List Bool) (choice_idx : ℕ) :
    degenStepState k num den d c x thresh W_sets coin_block choice_idx =
      if isDegenBase1 k num den x thresh W_sets || isDegenBase2 d x.G W_sets then W_sets
      else
        let U := unassignedMask x.G.n W_sets
        let high := degenHighVerts d x.G W_sets
        if decide (high.length = 0) then W_sets
        else
          let idx := min high.length (bitsToNat coin_block % high.length)
          let u := high.getD idx 0
          let nbrs := (List.range x.G.n).filter fun v => U.getD v false && adjBit x.G u v
          let ch := (degenChoices k d c).getD choice_idx (0, [])
          let r_idx := ch.1
          let drop_mask := ch.2
          let R_bits := (lexBounded k k).getD r_idx []
          if decide (paletteCountBits k (profileCountsList x.p) R_bits ≤ (num * x.G.n) / den) then
            let kept := ((List.range d).filter fun j => !drop_mask.getD j false).map fun j =>
              nbrs.getD j x.G.n
            (List.range (2 ^ k)).map fun r =>
              if decide (r = r_idx) then
                (List.range x.G.n).map fun v =>
                  (W_sets.getD r []).getD v false || kept.any (fun z => z == v)
              else (W_sets.getD r []).take x.G.n
          else W_sets := by
  unfold degenStepState; rfl

/-- Full `L_max`-step stackless walk of `Lemma lem:degen` for trial `trialIdx` and branch
`branchIdx` (`0 ≤ branchIdx < B ^ L_max`). -/
def degenWalk (k num den d c : ℕ) (x : ProfileInput k) (thresh L_max : ℕ)
    (w : List Bool) (trialIdx branchIdx : ℕ) : List (List Bool) :=
  let b_coin := x.G.n + 10
  let B := degenBranchFactor k d c
  let t_cap := min w.length trialIdx
  let trial_coins := (w.drop (t_cap * (L_max * b_coin))).take (L_max * b_coin)
  ((List.range L_max).foldl
    (fun (st : List (List Bool) × ℕ) (step_i : ℕ) =>
      let coin_blk := (trial_coins.drop (step_i * b_coin)).take b_coin
      let ch_idx := min B (st.2 % B)
      (degenStepState k num den d c x thresh st.1 coin_blk ch_idx, st.2 / B))
    (degenInitSets k x.G.n, branchIdx)).1

/-- Equation lemma for `degenWalk`. -/
theorem degenWalk_eq (k num den d c : ℕ) (x : ProfileInput k) (thresh L_max : ℕ)
    (w : List Bool) (trialIdx branchIdx : ℕ) :
    degenWalk k num den d c x thresh L_max w trialIdx branchIdx =
      let b_coin := x.G.n + 10
      let B := degenBranchFactor k d c
      let t_cap := min w.length trialIdx
      let trial_coins := (w.drop (t_cap * (L_max * b_coin))).take (L_max * b_coin)
      ((List.range L_max).foldl
        (fun (st : List (List Bool) × ℕ) (step_i : ℕ) =>
          let coin_blk := (trial_coins.drop (step_i * b_coin)).take b_coin
          let ch_idx := min B (st.2 % B)
          (degenStepState k num den d c x thresh st.1 coin_blk ch_idx, st.2 / B))
        (degenInitSets k x.G.n, branchIdx)).1 := by
  unfold degenWalk; rfl

/-! ### Shape and partition invariants for `unassignedMask`, `assignedVerts`, and `degenWalk` -/

theorem length_unassignedMask (n : ℕ) (W_sets : List (List Bool)) :
    (unassignedMask n W_sets).length = n := by simp [unassignedMask]

theorem getD_unassignedMask {n : ℕ} (W_sets : List (List Bool)) {v : ℕ} (hv : v < n) :
    (unassignedMask n W_sets).getD v false = !(W_sets.any fun m => m.getD v false) := by
  rw [unassignedMask, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map,
    List.getElem_range]

theorem unassignedVerts_nodup (n : ℕ) (W_sets : List (List Bool)) :
    (unassignedVerts n W_sets).Nodup := List.nodup_range.filter _

theorem assignedVerts_nodup (n : ℕ) (W_sets : List (List Bool)) :
    (assignedVerts n W_sets).Nodup := List.nodup_range.filter _

theorem mem_unassignedVerts_iff {n : ℕ} {W_sets : List (List Bool)} {v : ℕ} :
    v ∈ unassignedVerts n W_sets ↔ v < n ∧ (unassignedMask n W_sets).getD v false = true := by
  simp [unassignedVerts]

theorem mem_assignedVerts_iff {n : ℕ} {W_sets : List (List Bool)} {v : ℕ} :
    v ∈ assignedVerts n W_sets ↔ v < n ∧ (unassignedMask n W_sets).getD v false = false := by
  simp [assignedVerts]

/-- `assignedVerts` and `unassignedVerts` partition `List.range n`. -/
theorem length_assignedVerts_add_unassignedVerts (n : ℕ) (W_sets : List (List Bool)) :
    (assignedVerts n W_sets).length + (unassignedVerts n W_sets).length = n := by
  dsimp only [assignedVerts, unassignedVerts]
  have h := List.length_eq_length_filter_add (l := List.range n)
    (fun v => (unassignedMask n W_sets).getD v false)
  rw [List.length_range] at h
  omega

/-- Exact cardinality of `assignedVerts` as a `Finset (Fin n)`. -/
theorem length_assignedVerts_eq_card (n : ℕ) (W_sets : List (List Bool)) :
    (assignedVerts n W_sets).length =
      (Finset.univ.filter fun v : Fin n =>
        (unassignedMask n W_sets).getD v.val false = false).card := by
  have h1 : (assignedVerts n W_sets).length =
      bitWeight ((List.range n).map fun v => !(unassignedMask n W_sets).getD v false) := by
    have haux : ∀ (l : List ℕ) (f : ℕ → Bool), (l.filter f).length = bitWeight (l.map f) := by
      intro l f; induction l with
      | nil => simp [bitWeight_nil]
      | cons a l ih =>
        rw [List.filter_cons, List.map_cons, bitWeight_cons]
        cases f a <;> simp [ih, Nat.add_comm]
    exact haux (List.range n) _
  rw [h1, bitWeight_eq_card_setOfBits (n := n) (by simp)]
  congr 1; ext v
  rw [mem_setOfBits_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getD_eq_getElem _ false (by simp [v.isLt]), List.getElem_map, List.getElem_range]
  simp

/-- Exact cardinality of `unassignedVerts` as a `Finset (Fin n)`. -/
theorem length_unassignedVerts_eq_card (n : ℕ) (W_sets : List (List Bool)) :
    (unassignedVerts n W_sets).length =
      (Finset.univ.filter fun v : Fin n =>
        (unassignedMask n W_sets).getD v.val false = true).card := by
  have h1 : (unassignedVerts n W_sets).length =
      bitWeight ((List.range n).map fun v => (unassignedMask n W_sets).getD v false) := by
    have haux : ∀ (l : List ℕ) (f : ℕ → Bool), (l.filter f).length = bitWeight (l.map f) := by
      intro l f; induction l with
      | nil => simp [bitWeight_nil]
      | cons a l ih =>
        rw [List.filter_cons, List.map_cons, bitWeight_cons]
        cases f a <;> simp [ih, Nat.add_comm]
    exact haux (List.range n) _
  rw [h1, bitWeight_eq_card_setOfBits (n := n) (by simp)]
  congr 1; ext v
  rw [mem_setOfBits_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getD_eq_getElem _ false (by simp [v.isLt]), List.getElem_map, List.getElem_range]

/-- Shape invariant of `degenInitSets`. -/
theorem degenInitSets_wf (k n : ℕ) :
    (degenInitSets k n).length = 2 ^ k ∧ ∀ m ∈ degenInitSets k n, m.length = n := by
  refine ⟨by simp [degenInitSets], fun m hm => ?_⟩
  rw [degenInitSets, List.mem_replicate] at hm
  rw [hm.2, List.length_replicate]

/-- `degenStepState` preserves the `2 ^ k × n` mask shape invariant. -/
theorem degenStepState_wf {k num den d c : ℕ} {x : ProfileInput k} {thresh : ℕ}
    {W_sets : List (List Bool)} (hwf : W_sets.length = 2 ^ k ∧ ∀ m ∈ W_sets, m.length = x.G.n)
    (coin_block : List Bool) (choice_idx : ℕ) :
    let W' := degenStepState k num den d c x thresh W_sets coin_block choice_idx
    W'.length = 2 ^ k ∧ ∀ m ∈ W', m.length = x.G.n := by
  dsimp only [degenStepState]
  split_ifs
  · exact hwf
  · exact hwf
  · refine ⟨by simp, fun m hm => ?_⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨r, hr, rfl⟩
    split_ifs
    · simp
    · have hr' : r < W_sets.length := by rw [hwf.1]; exact List.mem_range.mp hr
      rw [List.length_take, List.getD_eq_getElem _ _ hr', hwf.2 _ (List.getElem_mem hr'), min_self]
  · exact hwf

/-- `degenWalk` always produces a `2 ^ k × n` list of bitmasks. -/
theorem degenWalk_wf (k num den d c : ℕ) (x : ProfileInput k) (thresh L_max : ℕ)
    (w : List Bool) (trialIdx branchIdx : ℕ) :
    let W := degenWalk k num den d c x thresh L_max w trialIdx branchIdx
    W.length = 2 ^ k ∧ ∀ m ∈ W, m.length = x.G.n := by
  dsimp only [degenWalk]
  have hgen : ∀ (l : List ℕ) (st : List (List Bool) × ℕ),
      (st.1.length = 2 ^ k ∧ ∀ m ∈ st.1, m.length = x.G.n) →
      let res := l.foldl
        (fun (st : List (List Bool) × ℕ) (step_i : ℕ) =>
          let coin_blk := (((w.drop (min w.length trialIdx * (L_max * (x.G.n + 10)))).take
            (L_max * (x.G.n + 10))).drop (step_i * (x.G.n + 10))).take (x.G.n + 10)
          let ch_idx := min (degenBranchFactor k d c) (st.2 % degenBranchFactor k d c)
          (degenStepState k num den d c x thresh st.1 coin_blk ch_idx,
            st.2 / degenBranchFactor k d c)) st
      res.1.length = 2 ^ k ∧ ∀ m ∈ res.1, m.length = x.G.n := by
    intro l; induction l with
    | nil => intro st hst; exact hst
    | cons a l ih =>
      intro st hst; rw [List.foldl_cons]
      exact ih _ (degenStepState_wf hst _ _)
  exact hgen (List.range L_max) (degenInitSets k x.G.n, branchIdx) (degenInitSets_wf k x.G.n)

/-- Degree in `G[U]` (via `induceAdjGraph G (unassignedVerts G.n W_sets)`) matches `degInMask`. -/
theorem degree_induce_unassigned_eq (G : AdjGraph) (W_sets : List (List Bool))
    (i : Fin (induceAdjGraph G (unassignedVerts G.n W_sets)).n) :
    (induceAdjGraph G (unassignedVerts G.n W_sets)).toSimpleGraph.degree i =
      degInMask G (unassignedMask G.n W_sets) ((unassignedVerts G.n W_sets).getD i.val 0) := by
  have hi : i.val < (unassignedVerts G.n W_sets).length := by simpa using i.isLt
  have hu_mem := List.getElem_mem hi
  have hu_spec := mem_unassignedVerts_iff.mp hu_mem
  rw [List.getD_eq_getElem _ 0 hi, degInMask_eq_card G (unassignedMask G.n W_sets) hu_spec.1,
    SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  set Uv := unassignedVerts G.n W_sets
  refine Finset.card_bij
    (fun (j : Fin (induceAdjGraph G Uv).n) _ =>
      (⟨Uv[j.val]'(by simpa using j.isLt),
        (mem_unassignedVerts_iff.mp (List.getElem_mem (by simpa using j.isLt))).1⟩ : Fin G.n))
    ?_ ?_ ?_
  · intro j hj
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, induceAdjGraph_adj_iff,
      adjBit_eq_true_iff] at hj
    have hj_lt : j.val < Uv.length := by simpa using j.isLt
    rw [List.getD_eq_getElem Uv 0 hi, List.getD_eq_getElem Uv 0 hj_lt] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_unassignedVerts_iff.mp (List.getElem_mem hj_lt)).2, hj.2.2⟩
  · intro j₁ _ j₂ _ h
    have h1 : j₁.val < Uv.length := by simpa using j₁.isLt
    have h2 : j₂.val < Uv.length := by simpa using j₂.isLt
    have hv : Uv[j₁.val]'h1 = Uv[j₂.val]'h2 := congrArg Fin.val h
    have hfin := List.nodup_iff_injective_getElem.mp (unassignedVerts_nodup G.n W_sets)
      (a₁ := ⟨j₁.val, h1⟩) (a₂ := ⟨j₂.val, h2⟩) hv
    exact Fin.ext (congrArg (Fin.val (n := Uv.length)) hfin)
  · intro v hv
    obtain ⟨_, hvU, hadj⟩ := Finset.mem_filter.mp hv
    have hv_mem : v.val ∈ Uv := mem_unassignedVerts_iff.mpr ⟨v.isLt, hvU⟩
    rcases List.mem_iff_getElem.mp hv_mem with ⟨j, hj, hjeq⟩
    refine ⟨⟨j, by simpa using hj⟩, ?_, Fin.ext hjeq⟩
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, induceAdjGraph_adj_iff,
      adjBit_eq_true_iff]
    rw [List.getD_eq_getElem Uv 0 hi, List.getD_eq_getElem Uv 0 hj]
    exact ⟨hu_spec.1, hjeq.symm ▸ v.isLt, by simpa [hjeq] using hadj⟩

/-- Exact cardinality relation between `degenHighVerts` and `isDegenBase2`: when
`isDegenBase2 = false`, strictly more than half of `unassignedVerts` lie in `degenHighVerts`. -/
theorem two_mul_degenHighVerts_gt_of_not_base2 {d : ℕ} {G : AdjGraph} {W_sets : List (List Bool)}
    (hb2 : isDegenBase2 d G W_sets = false) :
    (unassignedVerts G.n W_sets).length < 2 * (degenHighVerts d G W_sets).length := by
  set Uv := unassignedVerts G.n W_sets
  set HU := induceAdjGraph G Uv
  have hnot : ¬ HU.n ≤ 2 * (Finset.univ.filter fun i : Fin HU.n =>
      HU.toSimpleGraph.degree i ≤ d).card := by
    intro hle
    have ht : isDegenBase2 d G W_sets = true :=
      (isFracBounded_eq_true_iff 2 d HU).mpr hle
    rw [ht] at hb2; exact absurd hb2 (by decide)
  have hpart : (Finset.univ.filter fun i : Fin HU.n => HU.toSimpleGraph.degree i ≤ d).card +
      (Finset.univ.filter fun i : Fin HU.n => d < HU.toSimpleGraph.degree i).card = HU.n := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin HU.n))) (p := fun i => HU.toSimpleGraph.degree i ≤ d)
    simp only [Finset.card_univ, Fintype.card_fin, not_le] at h1
    exact h1
  have hhigh_eq : (degenHighVerts d G W_sets).length =
      (Finset.univ.filter fun i : Fin HU.n => d < HU.toSimpleGraph.degree i).card := by
    have hnd : (degenHighVerts d G W_sets).Nodup := List.nodup_range.filter _
    have hcard : (degenHighVerts d G W_sets).length =
        (Finset.univ.filter fun v : Fin G.n =>
          (unassignedMask G.n W_sets).getD v.val false = true ∧
          d < degInMask G (unassignedMask G.n W_sets) v.val).card := by
      have h1 : (degenHighVerts d G W_sets).length =
          bitWeight ((List.range G.n).map fun v =>
            (unassignedMask G.n W_sets).getD v false &&
            decide (d < degInMask G (unassignedMask G.n W_sets) v)) := by
        have haux : ∀ (l : List ℕ) (f : ℕ → Bool), (l.filter f).length = bitWeight (l.map f) := by
          intro l f; induction l with
          | nil => simp [bitWeight_nil]
          | cons a l ih =>
            rw [List.filter_cons, List.map_cons, bitWeight_cons]
            cases f a <;> simp [ih, Nat.add_comm]
        exact haux (List.range G.n) _
      rw [h1, bitWeight_eq_card_setOfBits (n := G.n) (by simp)]
      congr 1; ext v
      rw [mem_setOfBits_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [List.getD_eq_getElem _ false (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      simp
    rw [hcard]
    symm
    refine Finset.card_bij
      (fun (i : Fin HU.n) _ =>
        (⟨Uv[i.val]'(by simpa [HU] using i.isLt),
          (mem_unassignedVerts_iff.mp
            (List.getElem_mem (by simpa [HU] using i.isLt))).1⟩ : Fin G.n))
      ?_ ?_ ?_
    · intro i hi
      have hdeg := (Finset.mem_filter.mp hi).2
      rw [degree_induce_unassigned_eq G W_sets i,
        List.getD_eq_getElem Uv 0 (by simpa [HU] using i.isLt)] at hdeg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_unassignedVerts_iff.mp (List.getElem_mem (by simpa [HU] using i.isLt))).2, hdeg⟩
    · intro i₁ _ i₂ _ h
      have h1 : i₁.val < Uv.length := by simpa [HU] using i₁.isLt
      have h2 : i₂.val < Uv.length := by simpa [HU] using i₂.isLt
      have hv : Uv[i₁.val]'h1 = Uv[i₂.val]'h2 := congrArg Fin.val h
      have hfin := List.nodup_iff_injective_getElem.mp (unassignedVerts_nodup G.n W_sets)
        (a₁ := ⟨i₁.val, h1⟩) (a₂ := ⟨i₂.val, h2⟩) hv
      exact Fin.ext (congrArg (Fin.val (n := Uv.length)) hfin)
    · intro v hv
      obtain ⟨_, hvU, hdeg⟩ := Finset.mem_filter.mp hv
      rcases List.mem_iff_getElem.mp (mem_unassignedVerts_iff.mpr ⟨v.isLt, hvU⟩) with ⟨i, hi, heq⟩
      refine ⟨⟨i, by simpa [HU] using hi⟩, ?_, Fin.ext heq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [degree_induce_unassigned_eq G W_sets ⟨i, by simpa [HU] using hi⟩,
        List.getD_eq_getElem Uv 0 hi, heq]
      exact hdeg
  have hHUn : HU.n = Uv.length := induceAdjGraph_n G Uv
  omega

/-! ### Polynomial-time certificates for `degenStepState` and `degenWalk` -/

theorem computableInPolyTime_unassignedMask :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => unassignedMask p.1 p.2)
      (encPair encUnary (encList encBits)) encBits := by
  let enc := encPair encUnary (encList encBits)
  have hcell : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × ℕ => !(q.1.2.any fun m => m.getD q.2 false))
      (encPair enc encUnary) encBool :=
    bool_not.comp (anyWithInput ((snd _ _).comp (fst _ _))
      ((bitsGetDWithInput (snd _ _) ((snd _ _).comp (fst _ _)) false).of_enc_eq fun _ => rfl))
  exact (mapToBitsWithInput (unary_range' (fst _ _)) hcell).of_enc_eq fun _ => rfl

theorem computableInPolyTime_unassignedVerts :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => unassignedVerts p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encUnary) := by
  let enc := encPair encUnary (encList encBits)
  exact (filterWithInput (unary_range' (fst encUnary (encList encBits)))
    ((bitsGetDWithInput (computableInPolyTime_unassignedMask.comp (fst _ _))
      (snd _ _) false).of_enc_eq fun _ => rfl)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_assignedVerts :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => assignedVerts p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encUnary) := by
  let enc := encPair encUnary (encList encBits)
  exact (filterWithInput (unary_range' (fst encUnary (encList encBits)))
    ((bool_not.comp (bitsGetDWithInput (computableInPolyTime_unassignedMask.comp (fst _ _))
      (snd _ _) false)).of_enc_eq fun _ => rfl)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_profile_G (k : ℕ) :
    ComputableInPolyTime (fun x : ProfileInput k => x.G)
      (encProfileInput k) AdjGraph.encAdjGraph :=
  (fst AdjGraph.encAdjGraph (encList encUnary)).comp
    (ComputableInPolyTime.of_eq fun x => (encProfileInput_apply x).symm)

private theorem computableInPolyTime_profile_counts (k : ℕ) :
    ComputableInPolyTime (fun x : ProfileInput k => profileCountsList x.p)
      (encProfileInput k) (encList encUnary) :=
  (snd AdjGraph.encAdjGraph (encList encUnary)).comp
    (ComputableInPolyTime.of_eq fun x => (encProfileInput_apply x).symm)

theorem computableInPolyTime_largePalettes (k num den : ℕ) :
    ComputableInPolyTime
      (fun p : (ProfileInput k × ℕ) × List (List Bool) => largePalettes k num den p.1.1 p.1.2 p.2)
      (encPair (encPair (encProfileInput k) encUnary) (encList encBits)) (encList encUnary) := by
  let enc := encPair (encPair (encProfileInput k) encUnary) (encList encBits)
  have hx : ComputableInPolyTime (fun p : (ProfileInput k × ℕ) × List (List Bool) => p.1.1)
      enc (encProfileInput k) := (fst _ _).comp (fst _ _)
  have hth : ComputableInPolyTime (fun p : (ProfileInput k × ℕ) × List (List Bool) => p.1.2)
      enc encUnary := (snd _ _).comp (fst _ _)
  have hW : ComputableInPolyTime (fun p : (ProfileInput k × ℕ) × List (List Bool) => p.2)
      enc (encList encBits) := snd _ _
  have hG := (computableInPolyTime_profile_G k).comp hx
  have hC := (computableInPolyTime_profile_counts k).comp hx
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hs : ComputableInPolyTime (fun p : (ProfileInput k × ℕ) × List (List Bool) =>
      (num * p.1.1.G.n) / den) enc encUnary :=
    (unary_div_const den).comp (unary_mul' (const num) hn)
  have htest : ComputableInPolyTime
      (fun q : ((ProfileInput k × ℕ) × List (List Bool)) × ℕ =>
        decide (q.1.1.2 ≤ bitWeight ((q.1.2.getD q.2 []).take q.1.1.1.G.n)) &&
        decide (paletteCountBits k (profileCountsList q.1.1.1.p)
          ((lexBounded k k).getD q.2 []) ≤ (num * q.1.1.1.G.n) / den))
      (encPair enc encUnary) encBool := by
    let encQ := encPair enc encUnary
    have hq1 : ComputableInPolyTime
        (fun q : ((ProfileInput k × ℕ) × List (List Bool)) × ℕ => q.1) encQ enc := fst _ _
    have hr : ComputableInPolyTime
        (fun q : ((ProfileInput k × ℕ) × List (List Bool)) × ℕ => q.2) encQ encUnary := snd _ _
    have hmask : ComputableInPolyTime
        (fun q : ((ProfileInput k × ℕ) × List (List Bool)) × ℕ =>
          (q.1.2.getD q.2 []).take q.1.1.1.G.n) encQ encBits :=
      bitsTakeWithInput (listGetDWithInput (hW.comp hq1) hr []) (hn.comp hq1)
    have hcond1 := unary_le' (hth.comp hq1) (computableInPolyTime_bitWeight.comp hmask)
    have hRbits : ComputableInPolyTime
        (fun q : ((ProfileInput k × ℕ) × List (List Bool)) × ℕ => (lexBounded k k).getD q.2 [])
        encQ encBits :=
      listGetDWithInput (const (lexBounded k k)) hr []
    have hcond2 := unary_le'
      ((computableInPolyTime_paletteCountBits k).comp ((hC.comp hq1).prod hRbits))
      (hs.comp hq1)
    exact (bool_and' hcond1 hcond2).of_enc_eq fun _ => rfl
  exact (filterWithInput (const (List.range (2 ^ k))) htest).of_enc_eq fun _ => rfl

theorem computableInPolyTime_isDegenBase1 (k num den : ℕ) :
    ComputableInPolyTime
      (fun p : (ProfileInput k × ℕ) × List (List Bool) => isDegenBase1 k num den p.1.1 p.1.2 p.2)
      (encPair (encPair (encProfileInput k) encUnary) (encList encBits)) encBool :=
  (unary_lt' (const 0)
    ((ComputableInPolyTime.length (enc := encUnary)).comp
      (computableInPolyTime_largePalettes k num den))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_isDegenBase2 (d : ℕ) :
    ComputableInPolyTime (fun p : AdjGraph × List (List Bool) => isDegenBase2 d p.1 p.2)
      (encPair AdjGraph.encAdjGraph (encList encBits)) encBool := by
  let enc := encPair AdjGraph.encAdjGraph (encList encBits)
  have hG : ComputableInPolyTime (fun p : AdjGraph × List (List Bool) => p.1)
      enc AdjGraph.encAdjGraph := fst _ _
  have hW : ComputableInPolyTime (fun p : AdjGraph × List (List Bool) => p.2)
      enc (encList encBits) := snd _ _
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hUv := computableInPolyTime_unassignedVerts.comp (hn.prod hW)
  have hH := computableInPolyTime_induceAdjGraph_pub.comp (hG.prod hUv)
  exact ((computableInPolyTime_isFracBounded 2 d).comp hH).of_enc_eq fun _ => rfl

theorem computableInPolyTime_degenHighVerts (d : ℕ) :
    ComputableInPolyTime (fun p : AdjGraph × List (List Bool) => degenHighVerts d p.1 p.2)
      (encPair AdjGraph.encAdjGraph (encList encBits)) (encList encUnary) := by
  let enc := encPair AdjGraph.encAdjGraph (encList encBits)
  have hG : ComputableInPolyTime (fun p : AdjGraph × List (List Bool) => p.1)
      enc AdjGraph.encAdjGraph := fst _ _
  have hW : ComputableInPolyTime (fun p : AdjGraph × List (List Bool) => p.2)
      enc (encList encBits) := snd _ _
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hU := computableInPolyTime_unassignedMask.comp (hn.prod hW)
  have htest : ComputableInPolyTime
      (fun q : (AdjGraph × List (List Bool)) × ℕ =>
        (unassignedMask q.1.1.n q.1.2).getD q.2 false &&
        decide (d < degInMask q.1.1 (unassignedMask q.1.1.n q.1.2) q.2))
      (encPair enc encUnary) encBool :=
    bool_and'
      (bitsGetDWithInput (hU.comp (fst _ _)) (snd _ _) false)
      (unary_lt' (const d)
        (computableInPolyTime_degInMask.comp
          (((hG.comp (fst _ _)).prod (hU.comp (fst _ _))).prod (snd _ _))))
  exact (filterWithInput (unary_range' hn) htest).of_enc_eq fun _ => rfl

theorem computableInPolyTime_degenStepState (k num den d c : ℕ) :
    ComputableInPolyTime
      (fun p : ((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ =>
        degenStepState k num den d c p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encProfileInput k) encUnary) (encPair (encList encBits) encBits))
        encUnary)
      (encList encBits) := by
  let enc := encPair (encPair (encPair (encProfileInput k) encUnary)
    (encPair (encList encBits) encBits)) encUnary
  have hx : ComputableInPolyTime (fun p : ((ProfileInput k × ℕ) ×
      (List (List Bool) × List Bool)) × ℕ => p.1.1.1) enc (encProfileInput k) :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hth : ComputableInPolyTime (fun p : ((ProfileInput k × ℕ) ×
      (List (List Bool) × List Bool)) × ℕ => p.1.1.2) enc encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hW : ComputableInPolyTime (fun p : ((ProfileInput k × ℕ) ×
      (List (List Bool) × List Bool)) × ℕ => p.1.2.1) enc (encList encBits) :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hblk : ComputableInPolyTime (fun p : ((ProfileInput k × ℕ) ×
      (List (List Bool) × List Bool)) × ℕ => p.1.2.2) enc encBits :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hch_idx : ComputableInPolyTime (fun p : ((ProfileInput k × ℕ) ×
      (List (List Bool) × List Bool)) × ℕ => p.2) enc encUnary := snd _ _
  have hG := (computableInPolyTime_profile_G k).comp hx
  have hC := (computableInPolyTime_profile_counts k).comp hx
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hs : ComputableInPolyTime _ enc encUnary :=
    (unary_div_const den).comp (unary_mul' (const num) hn)
  have hb1 := (computableInPolyTime_isDegenBase1 k num den).comp ((hx.prod hth).prod hW)
  have hb2 := (computableInPolyTime_isDegenBase2 d).comp (hG.prod hW)
  have hU := computableInPolyTime_unassignedMask.comp (hn.prod hW)
  have hhigh := (computableInPolyTime_degenHighVerts d).comp (hG.prod hW)
  have hhlen := (ComputableInPolyTime.length (enc := encUnary)).comp hhigh
  have hhemp : ComputableInPolyTime
      (fun p : ((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ =>
        decide ((degenHighVerts d p.1.1.1.G p.1.2.1).length = 0)) enc encBool :=
    (unary_beq hhlen (const 0)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have hidx : ComputableInPolyTime
      (fun p : ((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ =>
        min (degenHighVerts d p.1.1.1.G p.1.2.1).length
          (bitsToNat p.1.2.2 % (degenHighVerts d p.1.1.1.G p.1.2.1).length)) enc encUnary :=
    binary_min_unary' hhlen
      (binary_mod' (computableInPolyTime_bitsToNat.comp hblk) (unary_to_binary.comp hhlen))
  have hu : ComputableInPolyTime _ enc encUnary := listGetDWithInput hhigh hidx 0
  have hnbrs : ComputableInPolyTime
      (fun p : ((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ =>
        (List.range p.1.1.1.G.n).filter fun v =>
          (unassignedMask p.1.1.1.G.n p.1.2.1).getD v false &&
          adjBit p.1.1.1.G ((degenHighVerts d p.1.1.1.G p.1.2.1).getD
            (min (degenHighVerts d p.1.1.1.G p.1.2.1).length
              (bitsToNat p.1.2.2 % (degenHighVerts d p.1.1.1.G p.1.2.1).length)) 0) v)
      enc (encList encUnary) :=
    filterWithInput (unary_range' hn)
      (bool_and'
        (bitsGetDWithInput (hU.comp (fst _ _)) (snd _ _) false)
        (computableInPolyTime_adjBit.comp
          ((hG.comp (fst _ _)).prod ((hu.comp (fst _ _)).prod (snd _ _)))))
  have hch : ComputableInPolyTime
      (fun p : ((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ =>
        (degenChoices k d c).getD p.2 (0, [])) enc (encPair encUnary encBits) :=
    listGetDWithInput (encA := encPair encUnary encBits)
      (const (degenChoices k d c)) hch_idx (0, [])
  have hr_idx := (fst encUnary encBits).comp hch
  have hdrop := (snd encUnary encBits).comp hch
  have hRbits := listGetDWithInput (encA := encBits) (const (lexBounded k k)) hr_idx []
  have hgood := unary_le' ((computableInPolyTime_paletteCountBits k).comp (hC.prod hRbits)) hs
  have hkept_j : ComputableInPolyTime
      (fun p : ((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ =>
        (List.range d).filter fun j => !((degenChoices k d c).getD p.2 (0, [])).2.getD j false)
      enc (encList encUnary) :=
    filterWithInput (const (List.range d))
      ((bool_not.comp (bitsGetDWithInput (hdrop.comp (fst _ _)) (snd _ _) false)).of_enc_eq
        fun _ => rfl)
  have hkept : ComputableInPolyTime
      (fun p : ((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ =>
        ((List.range d).filter fun j => !((degenChoices k d c).getD p.2 (0, [])).2.getD j false).map
          fun j => ((List.range p.1.1.1.G.n).filter fun v =>
            (unassignedMask p.1.1.1.G.n p.1.2.1).getD v false &&
            adjBit p.1.1.1.G ((degenHighVerts d p.1.1.1.G p.1.2.1).getD
              (min (degenHighVerts d p.1.1.1.G p.1.2.1).length
                (bitsToNat p.1.2.2 % (degenHighVerts d p.1.1.1.G p.1.2.1).length)) 0) v).getD j
              p.1.1.1.G.n)
      enc (encList encUnary) :=
    mapWithInput hkept_j
      ((listGetD (encA := encUnary) 0).comp
        ((hnbrs.comp (fst _ _)).prod (snd _ _)) |> fun h0 =>
        ((unary_lt' (snd _ _) ((ComputableInPolyTime.length (enc := encUnary)).comp
          (hnbrs.comp (fst _ _)))).ite' h0 (hn.comp (fst _ _))).of_enc_eq fun q => by
            dsimp only [Function.comp_apply]
            congr 1
            split_ifs with hlt
            · simp only [decide_eq_true_eq] at hlt
              rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
            · simp only [decide_eq_true_eq] at hlt
              rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)])
  let updRow (p : ((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ) (r : ℕ) :
      List Bool :=
    if decide (r = ((degenChoices k d c).getD p.2 (0, [])).1) then
      (List.range p.1.1.1.G.n).map fun v =>
        (p.1.2.1.getD r []).getD v false ||
        (((List.range d).filter fun j =>
            !((degenChoices k d c).getD p.2 (0, [])).2.getD j false).map fun j =>
          ((List.range p.1.1.1.G.n).filter fun v' =>
            (unassignedMask p.1.1.1.G.n p.1.2.1).getD v' false &&
            adjBit p.1.1.1.G ((degenHighVerts d p.1.1.1.G p.1.2.1).getD
              (min (degenHighVerts d p.1.1.1.G p.1.2.1).length
                (bitsToNat p.1.2.2 % (degenHighVerts d p.1.1.1.G p.1.2.1).length))
              0) v').getD j p.1.1.1.G.n).any (fun z => z == v)
    else (p.1.2.1.getD r []).take p.1.1.1.G.n
  have hupd_row : ComputableInPolyTime
      (fun q : (((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ) × ℕ =>
        updRow q.1 q.2)
      (encPair enc encUnary) encBits := by
    let encQ := encPair enc encUnary
    have hq1 : ComputableInPolyTime _ encQ enc := fst _ _
    have hr : ComputableInPolyTime _ encQ encUnary := snd _ _
    have heq_r : ComputableInPolyTime
        (fun q : (((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ) × ℕ =>
          decide (q.2 = ((degenChoices k d c).getD q.1.2 (0, [])).1)) encQ encBool :=
      (unary_beq hr (hr_idx.comp hq1)).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
    have hcur := listGetDWithInput (hW.comp hq1) hr []
    let updBit (q : (((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ) × ℕ)
        (v : ℕ) : Bool :=
      (q.1.1.2.1.getD q.2 []).getD v false ||
      (((List.range d).filter fun j =>
          !((degenChoices k d c).getD q.1.2 (0, [])).2.getD j false).map fun j =>
        ((List.range q.1.1.1.1.G.n).filter fun v' =>
          (unassignedMask q.1.1.1.1.G.n q.1.1.2.1).getD v' false &&
          adjBit q.1.1.1.1.G ((degenHighVerts d q.1.1.1.1.G q.1.1.2.1).getD
            (min (degenHighVerts d q.1.1.1.1.G q.1.1.2.1).length
              (bitsToNat q.1.1.2.2 % (degenHighVerts d q.1.1.1.1.G q.1.1.2.1).length))
            0) v').getD j q.1.1.1.1.G.n).any (fun z => z == v)
    have hupd_bit : ComputableInPolyTime
        (fun p : ((((ProfileInput k × ℕ) × (List (List Bool) × List Bool)) × ℕ) × ℕ) × ℕ =>
          updBit p.1 p.2) (encPair encQ encUnary) encBool :=
      (bool_or'
        (bitsGetDWithInput (hcur.comp (fst encQ encUnary)) (snd encQ encUnary) false)
        (anyWithInput ((hkept.comp hq1).comp (fst encQ encUnary))
          (unary_beq (snd (encPair encQ encUnary) encUnary)
            ((snd encQ encUnary).comp (fst (encPair encQ encUnary) encUnary))))).of_enc_eq
        fun _ => rfl
    have hthen : ComputableInPolyTime _ encQ encBits :=
      mapToBitsWithInput (unary_range' (hn.comp hq1)) hupd_bit
    have helse := bitsTakeWithInput hcur (hn.comp hq1)
    exact (heq_r.ite' hthen helse).of_enc_eq fun _ => rfl
  have hupd := mapWithInput (encA := encUnary) (const (List.range (2 ^ k))) hupd_row
  exact ((bool_or' hb1 hb2).ite' hW (hhemp.ite' hW (hgood.ite' hupd hW))).of_enc_eq fun _ => rfl

/-- `degenWalk` is polynomial-time computable with a fixed polynomial degree depending ONLY on
`(k, num, den, d, c)` (completely independent of `D_λ`). -/
theorem computableInPolyTime_degenWalk (k num den d c : ℕ) :
    ComputableInPolyTime
      (fun p : ((ProfileInput k × (ℕ × ℕ)) × (List Bool × (ℕ × ℕ))) =>
        degenWalk k num den d c p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair (encProfileInput k) (encPair encUnary encUnary))
        (encPair encBits (encPair encNat encNat)))
      (encList encBits) := by
  let encIn := encPair (encPair (encProfileInput k) (encPair encUnary encUnary))
    (encPair encBits (encPair encNat encNat))
  let encSt := encPair (encList encBits) encNat
  let B := degenBranchFactor k d c
  have hx : ComputableInPolyTime (fun p : (ProfileInput k × (ℕ × ℕ)) × (List Bool × (ℕ × ℕ)) =>
      p.1.1) encIn (encProfileInput k) := (fst _ _).comp (fst _ _)
  have hth : ComputableInPolyTime (fun p : (ProfileInput k × (ℕ × ℕ)) × (List Bool × (ℕ × ℕ)) =>
      p.1.2.1) encIn encUnary := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hL : ComputableInPolyTime (fun p : (ProfileInput k × (ℕ × ℕ)) × (List Bool × (ℕ × ℕ)) =>
      p.1.2.2) encIn encUnary := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hw : ComputableInPolyTime (fun p : (ProfileInput k × (ℕ × ℕ)) × (List Bool × (ℕ × ℕ)) =>
      p.2.1) encIn encBits := (fst _ _).comp (snd _ _)
  have ht_idx : ComputableInPolyTime (fun p : (ProfileInput k × (ℕ × ℕ)) × (List Bool × (ℕ × ℕ)) =>
      p.2.2.1) encIn encNat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hb_idx : ComputableInPolyTime (fun p : (ProfileInput k × (ℕ × ℕ)) × (List Bool × (ℕ × ℕ)) =>
      p.2.2.2) encIn encNat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hn := computableInPolyTime_adjGraph_n_unary.comp ((computableInPolyTime_profile_G k).comp hx)
  have hb_coin := unary_add' hn (const 10)
  have hLb := unary_mul' hL hb_coin
  have hw_len := (ComputableInPolyTime.length (enc := encBool)).comp (bitsToList.comp hw)
  have ht_cap := binary_min_unary' hw_len ht_idx
  have htrial : ComputableInPolyTime
      (fun p : (ProfileInput k × (ℕ × ℕ)) × (List Bool × (ℕ × ℕ)) =>
        (p.2.1.drop (min p.2.1.length p.2.2.1 * (p.1.2.2 * (p.1.1.G.n + 10)))).take
          (p.1.2.2 * (p.1.1.G.n + 10))) encIn encBits :=
    bitsTakeWithInput (bitsDropWithInput hw (unary_mul' ht_cap hLb)) hLb
  have hinit_sets : ComputableInPolyTime
      (fun p : (ProfileInput k × (ℕ × ℕ)) × (List Bool × (ℕ × ℕ)) => degenInitSets k p.1.1.G.n)
      encIn (encList encBits) :=
    (mapWithInput (encA := encUnary) (const (List.range (2 ^ k)))
      (((bitsReplicate false).comp hn).comp (fst encIn encUnary))).of_enc_eq fun p => by
        congr 1; dsimp only [Function.comp_apply, degenInitSets]
        symm
        exact List.eq_replicate_iff.mpr
          ⟨by simp [List.length_map, List.length_range], fun m hm => by
            rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; rfl⟩
  let encPar := encPair (encPair (encProfileInput k) encUnary) encBits
  have hpar : ComputableInPolyTime
      (fun p : (ProfileInput k × (ℕ × ℕ)) × (List Bool × (ℕ × ℕ)) =>
        ((p.1.1, p.1.2.1),
          (p.2.1.drop (min p.2.1.length p.2.2.1 * (p.1.2.2 * (p.1.1.G.n + 10)))).take
            (p.1.2.2 * (p.1.1.G.n + 10)))) encIn encPar :=
    (hx.prod hth).prod htrial
  let stepFn (par : (ProfileInput k × ℕ) × List Bool)
      (st : List (List Bool) × ℕ) (step_i : ℕ) : List (List Bool) × ℕ :=
    let b_coin := par.1.1.G.n + 10
    let coin_blk := (par.2.drop (step_i * b_coin)).take b_coin
    let ch_idx := min B (st.2 % B)
    (degenStepState k num den d c par.1.1 par.1.2 st.1 coin_blk ch_idx, st.2 / B)
  have hstep : ComputableInPolyTime
      (fun q : ((((ProfileInput k × ℕ) × List Bool) × (List (List Bool) × ℕ)) × ℕ) =>
        stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encSt) encUnary) encSt := by
    let encQ := encPair (encPair encPar encSt) encUnary
    have hqp : ComputableInPolyTime _ encQ encPar := (fst _ _).comp (fst _ _)
    have hqs : ComputableInPolyTime _ encQ encSt := (snd _ _).comp (fst _ _)
    have hqi : ComputableInPolyTime _ encQ encUnary := snd _ _
    have hqx := (fst _ _).comp ((fst _ _).comp hqp)
    have hqth := (snd _ _).comp ((fst _ _).comp hqp)
    have hqtc := (snd _ _).comp hqp
    have hqW := (fst _ _).comp hqs
    have hqb := (snd _ _).comp hqs
    have hqbc := unary_add'
      (computableInPolyTime_adjGraph_n_unary.comp ((computableInPolyTime_profile_G k).comp hqx))
      (const 10)
    have hqblk := bitsTakeWithInput (bitsDropWithInput hqtc (unary_mul' hqi hqbc)) hqbc
    have hqch := binary_min_unary' (const B) (binary_mod' hqb (const B))
    have hqW' := (computableInPolyTime_degenStepState k num den d c).comp
      (((hqx.prod hqth).prod (hqW.prod hqblk)).prod hqch)
    have hqb' := binary_div' hqb (const B)
    exact (hqW'.prod hqb').of_enc_eq fun _ => rfl
  have hwf_fold : ∀ (par : (ProfileInput k × ℕ) × List Bool) (l : List ℕ)
      (st : List (List Bool) × ℕ),
      (st.1.length = 2 ^ k ∧ ∀ m ∈ st.1, m.length = par.1.1.G.n) →
      let res := l.foldl (stepFn par) st
      res.1.length = 2 ^ k ∧ (∀ m ∈ res.1, m.length = par.1.1.G.n) ∧ res.2 ≤ st.2 := by
    intro par l; induction l with
    | nil => intro st hst; exact ⟨hst.1, hst.2, le_rfl⟩
    | cons a l ih =>
      intro st hst; rw [List.foldl_cons]
      have hs := degenStepState_wf (num := num) (den := den) (d := d) (c := c) (thresh := par.1.2)
        hst ((par.2.drop (a * (par.1.1.G.n + 10))).take (par.1.1.G.n + 10)) (min B (st.2 % B))
      obtain ⟨h1, h2, h3⟩ := ih (stepFn par st a) hs
      exact ⟨h1, h2, h3.trans (Nat.div_le_self st.2 B)⟩
  have hfold := foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encPar)
    (encB := encSt) (step := stepFn) hpar (unary_range' hL) (hinit_sets.prod hb_idx) hstep
    (B := fun p => 2 * (2 ^ k * (2 * p.1.1.G.n + 1)) + (encNat p.2.2.2).length + 4)
    (PolyBounded.of_forall_le (2 ^ (k + 2) + 8) 1 fun p => by
      have hn_le : p.1.1.G.n ≤ (encIn p).length := by
        have h1 : (encProfileInput k p.1.1).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        have h2 : (AdjGraph.encAdjGraph p.1.1.G).length ≤ (encProfileInput k p.1.1).length := by
          rw [encProfileInput_apply, length_encPair]; dsimp only; omega
        have h3 : p.1.1.G.n ≤ (AdjGraph.encAdjGraph p.1.1.G).length := by
          rw [AdjGraph.encAdjGraph_apply, length_encPair, encBits_apply, p.1.1.G.adj_length]
          dsimp only
          have : p.1.1.G.n ≤ p.1.1.G.n * p.1.1.G.n := Nat.le_mul_self _
          omega
        omega
      have hb_le : (encNat p.2.2.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
      have hmul : 2 ^ k * (2 * p.1.1.G.n + 1) ≤ 2 ^ k * (2 * (encIn p).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h1 : 2 * (2 ^ k * (2 * (encIn p).length + 1)) =
          4 * 2 ^ k * (encIn p).length + 2 * 2 ^ k := by ring
      have h2 : 2 ^ k ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [pow_one]
      nlinarith)
    (fun p i _ => by
      set par0 : (ProfileInput k × ℕ) × List Bool :=
        ((p.1.1, p.1.2.1),
          (p.2.1.drop (min p.2.1.length p.2.2.1 * (p.1.2.2 * (p.1.1.G.n + 10)))).take
            (p.1.2.2 * (p.1.1.G.n + 10)))
      obtain ⟨h1, h2, h3⟩ := hwf_fold par0 ((List.range p.1.2.2).take i)
        (degenInitSets k p.1.1.G.n, p.2.2.2) (degenInitSets_wf k p.1.1.G.n)
      rw [length_encPair]
      have hl1 : (encList encBits (((List.range p.1.2.2).take i).foldl (stepFn par0)
          (degenInitSets k p.1.1.G.n, p.2.2.2)).1).length ≤ 2 ^ k * (2 * p.1.1.G.n + 1) := by
        have h := length_encList_le encBits _ (b := p.1.1.G.n) fun m hm => by
          rw [encBits_apply]; exact (h2 m hm).le
        rwa [h1] at h
      have hl2 : (encNat (((List.range p.1.2.2).take i).foldl (stepFn par0)
          (degenInitSets k p.1.1.G.n, p.2.2.2)).2).length ≤ (encNat p.2.2.2).length := by
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size h3
      omega)
  exact ((fst (encList encBits) encNat).comp hfold).of_enc_eq fun _ => rfl


end Papers.arxiv_2607_27159
