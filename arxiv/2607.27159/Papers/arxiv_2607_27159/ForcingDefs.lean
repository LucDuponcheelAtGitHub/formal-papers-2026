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

public import Papers.arxiv_2607_27159.RadixAlign
public import Papers.arxiv_2607_27159.ZamirDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Input encodings, exact-size 2-colorability, and mask projections for `lem:forcing`

This module provides the polynomial-time building blocks for `Lemma lem:forcing`
(`main.tex:230-254`):

* Structured inputs `ProfileInput k` and `ForcingQueryInput k` with canonical binary encodings.
* Polynomial-time independence testing (`isIndepMask`) and exact-size 2-colorability
  (`twoColorableExactSizes`), implementing the bipartite-component + subset-sum DP from the
  footnote at `main.tex:250`, plus exact realizability characterizations for 1- and 2-color
  palettes.

## Main definitions

* `Papers.arxiv_2607_27159.ProfileInput`, `Papers.arxiv_2607_27159.ForcingQueryInput`:
  fixed-`k` profile and forcing-query input structures with canonical encodings.
* `Papers.arxiv_2607_27159.isIndepMask`: polynomial-time independent-set test.
* `Papers.arxiv_2607_27159.twoColorableExactSizes`: polynomial-time exact-size 2-colorability
  decision via fixed-point bipartitioning and subset-sum DP.

## Main results

* `Papers.arxiv_2607_27159.twoColorableExactSizes_iff` and
  `Papers.arxiv_2607_27159.twoColorableExactSizes_isRealizable_iff`: exact equivalence with
  `IsRealizable` for a 2-color palette `{i, j}`.
* `Papers.arxiv_2607_27159.computableInPolyTime_twoColorableExactSizes`: polynomial-time
  multi-tape TM certificate.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Profile and forcing-query input structures and encodings -/

/-- Canonical length-`k` unary count list of a `Profile k n`. -/
def profileCountsList {k n : ℕ} (p : Profile k n) : List ℕ :=
  (List.range k).map fun i => if h : i < k then p.counts ⟨i, h⟩ else 0

/-- Canonical length-`k` bitvector of a color palette `R : Finset (Fin k)`. -/
def paletteBits (k : ℕ) (R : Finset (Fin k)) : List Bool :=
  (List.range k).map fun i => decide (∃ h : i < k, ⟨i, h⟩ ∈ R)

/-- Recover a `Finset (Fin k)` from a length-`k` bitvector. -/
def finsetOfPalette (k : ℕ) (bs : List Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k => bs.getD i.val false = true

/-- Length of `profileCountsList p` is `k`. -/
@[simp] theorem length_profileCountsList {k n : ℕ} (p : Profile k n) :
    (profileCountsList p).length = k := by
  rcases p with ⟨counts, _⟩
  simp [profileCountsList]

/-- Entry access for `profileCountsList p`. -/
theorem getD_profileCountsList {k n : ℕ} (p : Profile k n) (i : Fin k) :
    (profileCountsList p).getD i.val 0 = p.counts i := by
  rcases p with ⟨counts, _⟩
  rw [profileCountsList, List.getD_eq_getElem _ 0 (by simp [i.isLt]),
    List.getElem_map, List.getElem_range]
  simp [i.isLt]

/-- Length of `paletteBits k R` is `k`. -/
@[simp] theorem length_paletteBits (k : ℕ) (R : Finset (Fin k)) :
    (paletteBits k R).length = k := by
  simp [paletteBits]

/-- Membership characterization for `paletteBits`. -/
theorem getD_paletteBits {k : ℕ} (R : Finset (Fin k)) (i : Fin k) :
    (paletteBits k R).getD i.val false = decide (i ∈ R) := by
  rw [paletteBits, List.getD_eq_getElem _ false (by simp [i.isLt]), List.getElem_map,
    List.getElem_range]
  simp [i.isLt]

/-- Round-trip recovery of `R` from `paletteBits k R`. -/
@[simp] theorem finsetOfPalette_paletteBits {k : ℕ} (R : Finset (Fin k)) :
    finsetOfPalette k (paletteBits k R) = R := by
  ext i
  rw [finsetOfPalette, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, getD_paletteBits, decide_eq_true_eq]

/-- Round-trip recovery of `bs` from `finsetOfPalette k bs` when `bs.length = k`. -/
theorem paletteBits_finsetOfPalette {k : ℕ} {bs : List Bool} (hbs : bs.length = k) :
    paletteBits k (finsetOfPalette k bs) = bs := by
  refine List.ext_getElem (by simp [hbs]) fun i hi1 hi2 => ?_
  have hik : i < k := hbs ▸ hi2
  rw [← List.getD_eq_getElem _ false hi1, ← List.getD_eq_getElem _ false hi2]
  have h1 := getD_paletteBits (finsetOfPalette k bs) ⟨i, hik⟩
  simpa [finsetOfPalette] using h1

/-- Fixed-`k` profile-coloring input: an `n`-vertex adjacency graph and a `k`-color profile `p`. -/
@[ext]
structure ProfileInput (k : ℕ) where
  /-- Underlying `n`-vertex simple graph. -/
  G : AdjGraph
  /-- Target color-class size profile on `G.n` vertices. -/
  p : Profile k G.n

/-- Canonical binary encoding of `ProfileInput k`. -/
def encProfileInput (k : ℕ) : ProfileInput k ↪ List Bool where
  toFun x := encPair AdjGraph.encAdjGraph (encList encUnary) (x.G, profileCountsList x.p)
  inj' x y h := by
    have h1 := (encPair AdjGraph.encAdjGraph (encList encUnary)).injective h
    rcases x with ⟨Gx, px⟩; rcases y with ⟨Gy, py⟩
    dsimp only at h1
    obtain ⟨hG, hP⟩ := Prod.mk.inj h1
    subst hG
    congr 1
    ext i
    have hi := congrArg (fun l => l.getD i.val 0) hP
    rw [getD_profileCountsList, getD_profileCountsList] at hi
    exact hi

/-- Explicit encoding equality for `encProfileInput`. -/
theorem encProfileInput_apply {k : ℕ} (x : ProfileInput k) :
    encProfileInput k x =
      encPair AdjGraph.encAdjGraph (encList encUnary) (x.G, profileCountsList x.p) := by rfl

/-- Polynomial bit-length upper bound for `encProfileInput k x`. -/
theorem length_encProfileInput_le {k : ℕ} (x : ProfileInput k) :
    (encProfileInput k x).length ≤
      2 * x.G.n ^ 2 + (2 * k + 5) * x.G.n + 2 * k + 12 := by
  rw [encProfileInput_apply, length_encPair]
  have hG := AdjGraph.length_encAdjGraph_le x.G
  have hP := length_encList_le encUnary (profileCountsList x.p) (b := x.G.n) fun c hc => by
    rw [encUnary_apply, List.length_replicate]
    rw [profileCountsList, List.mem_map] at hc
    rcases hc with ⟨i, _, rfl⟩
    split_ifs with hi
    · have hle : x.p.counts ⟨i, hi⟩ ≤ ∑ j : Fin k, x.p.counts j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : Fin k))
      rw [x.p.sum_counts] at hle; exact hle
    · exact Nat.zero_le _
  rw [length_profileCountsList] at hP
  nlinarith

/-- Fixed-`k` forcing-query input `(G, p, A, R)` (`main.tex:231-233`). -/
@[ext]
structure ForcingQueryInput (k : ℕ) where
  /-- Underlying `n`-vertex graph. -/
  G : AdjGraph
  /-- Target color-class size profile. -/
  p : Profile k G.n
  /-- Constrained vertex subset `A ⊆ V(G)`. -/
  A : Finset (Fin G.n)
  /-- Allowed palette `R ⊆ [k]` for vertices in `A`. -/
  R : Finset (Fin k)

/-- Canonical binary encoding of `ForcingQueryInput k`. -/
def encForcingQueryInput (k : ℕ) : ForcingQueryInput k ↪ List Bool where
  toFun x := encPair (encProfileInput k) (encPair encBits encBits)
    (⟨x.G, x.p⟩, (bitsOfFinset x.A, paletteBits k x.R))
  inj' x y h := by
    have h1 := (encPair (encProfileInput k) (encPair encBits encBits)).injective h
    rcases x with ⟨Gx, px, Ax, Rx⟩; rcases y with ⟨Gy, py, Ay, Ry⟩
    dsimp only at h1
    obtain ⟨hGP, hAR⟩ := Prod.mk.inj h1
    have hGP' := ProfileInput.mk.inj hGP
    obtain ⟨hG, hP⟩ := hGP'
    subst hG
    have hpeq : px = py := eq_of_heq hP
    subst hpeq
    obtain ⟨hA, hR⟩ := Prod.mk.inj hAR
    have hA' : Ax = Ay := by
      have := congrArg (setOfBits Gx.n) hA
      simpa [setOfBits_bitsOfFinset] using this
    have hR' : Rx = Ry := by
      have := congrArg (finsetOfPalette k) hR
      simpa [finsetOfPalette_paletteBits] using this
    subst hA'; subst hR'; rfl

/-- Explicit encoding equality for `encForcingQueryInput`. -/
theorem encForcingQueryInput_apply {k : ℕ} (x : ForcingQueryInput k) :
    encForcingQueryInput k x =
      encPair (encProfileInput k) (encPair encBits encBits)
        (⟨x.G, x.p⟩, (bitsOfFinset x.A, paletteBits k x.R)) := by rfl

/-- Polynomial bit-length upper bound for `encForcingQueryInput k x`. -/
theorem length_encForcingQueryInput_le {k : ℕ} (x : ForcingQueryInput k) :
    (encForcingQueryInput k x).length ≤
      4 * x.G.n ^ 2 + (4 * k + 12) * x.G.n + 5 * k + 26 := by
  rw [encForcingQueryInput_apply, length_encPair, length_encPair, encBits_apply, encBits_apply,
    length_bitsOfFinset, length_paletteBits]
  dsimp only
  have h1 := length_encProfileInput_le (⟨x.G, x.p⟩ : ProfileInput k)
  dsimp only at h1
  nlinarith

/-! ### Polynomial-time independence test (`isIndepMask`) -/

/-- Test whether the vertex subset represented by bitvector `S` is an independent set of `G`. -/
def isIndepMask (G : AdjGraph) (S : List Bool) : Bool :=
  (List.range G.n).all fun u =>
    !S.getD u false ||
      (List.range G.n).all fun v => !(S.getD v false && adjBit G u v)

/-- Characterization of `isIndepMask G S = true`. -/
theorem isIndepMask_eq_true_iff (G : AdjGraph) (S : List Bool) :
    isIndepMask G S = true ↔
      ∀ u v : Fin G.n, u ∈ setOfBits G.n S → v ∈ setOfBits G.n S → ¬ G.toSimpleGraph.Adj u v := by
  rw [isIndepMask]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h u v hu hv hadj
    rw [mem_setOfBits_iff] at hu hv
    rcases h u.val u.isLt with hu0 | hinner
    · rw [hu] at hu0; exact absurd hu0 (by decide)
    · have ha := (adjBit_eq_true_iff G u.val v.val).mpr ⟨u.isLt, v.isLt, hadj⟩
      have hbad := hinner v.val v.isLt
      rw [hv, ha] at hbad; exact absurd hbad (by decide)
  · intro h u hu
    cases hSu : S.getD u false
    · exact Or.inl rfl
    · refine Or.inr fun v hv => ?_
      cases hSv : S.getD v false
      · simp
      · cases ha : adjBit G u v
        · simp
        · obtain ⟨_, _, hadj⟩ := (adjBit_eq_true_iff G u v).mp ha
          exact absurd hadj (h ⟨u, hu⟩ ⟨v, hv⟩ (mem_setOfBits_iff.mpr hSu)
            (mem_setOfBits_iff.mpr hSv))

/-- `isIndepMask` is polynomial-time computable. -/
theorem computableInPolyTime_isIndepMask :
    ComputableInPolyTime (fun p : AdjGraph × List Bool => isIndepMask p.1 p.2)
      (encPair AdjGraph.encAdjGraph encBits) encBool := by
  let enc := encPair AdjGraph.encAdjGraph encBits
  have hG : ComputableInPolyTime (fun p : AdjGraph × List Bool => p.1) enc AdjGraph.encAdjGraph :=
    fst _ _
  have hS : ComputableInPolyTime (fun p : AdjGraph × List Bool => p.2) enc encBits := snd _ _
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hinner : ComputableInPolyTime
      (fun q : (AdjGraph × List Bool) × ℕ =>
        !q.1.2.getD q.2 false ||
          (List.range q.1.1.n).all fun v => !(q.1.2.getD v false && adjBit q.1.1 q.2 v))
      (encPair enc encUnary) encBool := by
    let encQ := encPair enc encUnary
    have hGq : ComputableInPolyTime (fun q : (AdjGraph × List Bool) × ℕ => q.1.1)
        encQ AdjGraph.encAdjGraph := hG.comp (fst _ _)
    have hSq : ComputableInPolyTime (fun q : (AdjGraph × List Bool) × ℕ => q.1.2)
        encQ encBits := hS.comp (fst _ _)
    have huq : ComputableInPolyTime (fun q : (AdjGraph × List Bool) × ℕ => q.2)
        encQ encUnary := snd _ _
    have hnq := computableInPolyTime_adjGraph_n_unary.comp hGq
    have hallV := allWithInput
      (test := fun (q : (AdjGraph × List Bool) × ℕ) (v : ℕ) =>
        !(q.1.2.getD v false && adjBit q.1.1 q.2 v))
      (unary_range' hnq)
      ((bool_not.comp (bool_and'
        (bitsGetDWithInput (hSq.comp (fst encQ encUnary)) (snd encQ encUnary) false)
        (computableInPolyTime_adjBit.comp
          ((hGq.comp (fst encQ encUnary)).prod
            ((huq.comp (fst encQ encUnary)).prod (snd encQ encUnary)))))).of_enc_eq fun _ => rfl)
    exact (bool_or' (bool_not.comp (bitsGetDWithInput hSq huq false)) hallV).of_enc_eq fun _ => rfl
  exact (allWithInput
    (test := fun (p : AdjGraph × List Bool) (u : ℕ) =>
      !p.2.getD u false ||
        (List.range p.1.n).all fun v => !(p.2.getD v false && adjBit p.1 u v))
    (unary_range' hn) hinner).of_enc_eq fun _ => rfl

/-! ### Polynomial-time exact-size 2-colorability (`main.tex:250` footnote) -/

/-- One parity-relaxation step inside `G[S]` from a pair of even/odd reachability bitmasks. -/
def bipRelaxStep (G : AdjGraph) (S : List Bool) (st : List Bool × List Bool) :
    List Bool × List Bool :=
  let c0 := st.1
  let c1 := st.2
  let c0' := (List.range G.n).map fun u =>
    c0.getD u false ||
      (S.getD u false && (List.range G.n).any fun w => c1.getD w false && adjBit G w u)
  let c1' := (List.range G.n).map fun u =>
    c1.getD u false ||
      (S.getD u false && (List.range G.n).any fun w => c0.getD w false && adjBit G w u)
  (c0', c1')

/-- Compute the even/odd reachability masks `(c0, c1)` of vertex `v` in `G[S]` via `2 * G.n`
relaxation steps (guaranteed to reach the exact fixed point). -/
def bipComponent (G : AdjGraph) (S : List Bool) (v : ℕ) : List Bool × List Bool :=
  (bipRelaxStep G S)^[2 * G.n]
    (setBit (List.replicate G.n false) v true, List.replicate G.n false)

/-- One outer-loop step of exact-size 2-colorability: process vertex `v`, merge its bipartite
component sizes `(a0, a1)` into the subset-sum DP bitvector `dp`, and update `visited` and `ok`. -/
def twoColorStep (G : AdjGraph) (S : List Bool) (st : (List Bool × List Bool) × Bool) (v : ℕ) :
    (List Bool × List Bool) × Bool :=
  let visited := st.1.1
  let dp := st.1.2
  let ok := st.2
  if !ok || !S.getD v false || visited.getD v false then st
  else
    let comp := bipComponent G S v
    let c0 := comp.1
    let c1 := comp.2
    let a0 := bitWeight c0
    let a1 := bitWeight c1
    let visited' := (List.range G.n).map fun u =>
      visited.getD u false || c0.getD u false || c1.getD u false
    let dp' := (List.range (G.n + 1)).map fun s =>
      (decide (a0 ≤ s) && dp.getD (s - a0) false) ||
      (decide (a1 ≤ s) && dp.getD (s - a1) false)
    let clash := (List.range G.n).any fun u => c0.getD u false && c1.getD u false
    ((visited', dp'), ok && !clash)

/-- Polynomial-time exact-size 2-colorability decision (`main.tex:250` footnote): decides whether
`G[S]` admits a proper 2-coloring with color-class sizes `(t1, t2)`. -/
def twoColorableExactSizes (G : AdjGraph) (S : List Bool) (t1 t2 : ℕ) : Bool :=
  let sCard := bitWeight ((List.range G.n).map fun u => S.getD u false)
  if decide (sCard = t1 + t2) then
    let initVis := List.replicate G.n false
    let initDp := [true] ++ List.replicate G.n false
    let res := (List.range G.n).foldl (twoColorStep G S) ((initVis, initDp), true)
    res.2 && res.1.2.getD t1 false
  else false

/-- Hamming weight of the `n`-entry `getD` projection equals `(setOfBits n S).card`. -/
theorem bitWeight_range_map_getD (n : ℕ) (S : List Bool) :
    bitWeight ((List.range n).map fun u => S.getD u false) = (setOfBits n S).card := by
  have htake : (List.range n).map (fun u => S.getD u false) =
      S.take n ++ List.replicate (n - S.length) false := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    have hin : i < n := by rwa [List.length_map, List.length_range] at hi1
    rw [List.getElem_map, List.getElem_range]
    by_cases hlt : i < S.length
    · rw [List.getD_eq_getElem _ false hlt,
        List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getD_eq_default _ false (by omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]
  rw [htake, bitWeight_append, bitWeight_take_eq_card]
  have hrep : ∀ m, bitWeight (List.replicate m false) = 0 := by
    intro m; induction m with
    | zero => exact bitWeight_nil
    | succ m ih => rw [List.replicate_succ, bitWeight_cons]; simp [ih]
  rw [hrep, Nat.add_zero]
  congr 1; ext u; simp [mem_setOfBits_iff]

private theorem bipRelaxStep_lengths (G : AdjGraph) (S : List Bool) (st : List Bool × List Bool) :
    (bipRelaxStep G S st).1.length = G.n ∧ (bipRelaxStep G S st).2.length = G.n := by
  simp [bipRelaxStep]

private theorem bipRelaxStep_getD {G : AdjGraph} {S : List Bool} {st : List Bool × List Bool}
    {u : ℕ} (hu : u < G.n) :
    (bipRelaxStep G S st).1.getD u false =
      (st.1.getD u false ||
        (S.getD u false && (List.range G.n).any fun w => st.2.getD w false && adjBit G w u)) ∧
    (bipRelaxStep G S st).2.getD u false =
      (st.2.getD u false ||
        (S.getD u false && (List.range G.n).any fun w => st.1.getD w false && adjBit G w u)) := by
  refine ⟨?_, ?_⟩
  · rw [bipRelaxStep, List.getD_eq_getElem _ false (by simp [hu]), List.getElem_map,
      List.getElem_range]
  · rw [bipRelaxStep, List.getD_eq_getElem _ false (by simp [hu]), List.getElem_map,
      List.getElem_range]

private theorem bipComponent_spec {G : AdjGraph} {S : List Bool} {v : ℕ} (hv : v < G.n)
    (hvS : S.getD v false = true) :
    let c0 := (bipComponent G S v).1
    let c1 := (bipComponent G S v).2
    c0.length = G.n ∧ c1.length = G.n ∧
    c0.getD v false = true ∧
    (∀ u < G.n, c0.getD u false = true ∨ c1.getD u false = true → S.getD u false = true) ∧
    (∀ u < G.n, ∀ w < G.n, S.getD u false = true → adjBit G w u = true →
      (c1.getD w false = true → c0.getD u false = true) ∧
      (c0.getD w false = true → c1.getD u false = true)) ∧
    (∀ (col : Fin G.n → Bool),
      (∀ u v' : Fin G.n,
        (c0.getD u.val false = true ∨ c1.getD u.val false = true) →
        (c0.getD v'.val false = true ∨ c1.getD v'.val false = true) →
        G.toSimpleGraph.Adj u v' → col u ≠ col v') →
      ∀ u : Fin G.n,
        (c0.getD u.val false = true → col u = col ⟨v, hv⟩) ∧
        (c1.getD u.val false = true → col u = !col ⟨v, hv⟩)) := by
  intro c0 c1
  set init : List Bool × List Bool :=
    (setBit (List.replicate G.n false) v true, List.replicate G.n false)
  set f := bipRelaxStep G S
  have hlen : ∀ t, (f^[t] init).1.length = G.n ∧ (f^[t] init).2.length = G.n := by
    intro t; cases t with
    | zero => simp [init, length_setBit]
    | succ t => rw [Function.iterate_succ_apply']; exact bipRelaxStep_lengths G S _
  have hmono : ∀ t u, u < G.n →
      ((f^[t] init).1.getD u false = true → (f^[t + 1] init).1.getD u false = true) ∧
      ((f^[t] init).2.getD u false = true → (f^[t + 1] init).2.getD u false = true) := by
    intro t u hu
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := bipRelaxStep_getD (G := G) (S := S) (st := f^[t] init) hu
    rw [h1, h2]
    exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩
  have hmono_add : ∀ t d u, u < G.n →
      ((f^[t] init).1.getD u false = true → (f^[t + d] init).1.getD u false = true) ∧
      ((f^[t] init).2.getD u false = true → (f^[t + d] init).2.getD u false = true) := by
    intro t d u hu
    induction d with
    | zero => exact ⟨id, id⟩
    | succ d ih =>
      rw [show t + (d + 1) = (t + d) + 1 by omega]
      exact ⟨fun h => (hmono (t + d) u hu).1 (ih.1 h),
        fun h => (hmono (t + d) u hu).2 (ih.2 h)⟩
  have hsubS : ∀ t u, u < G.n →
      (f^[t] init).1.getD u false = true ∨ (f^[t] init).2.getD u false = true →
      S.getD u false = true := by
    intro t
    induction t with
    | zero =>
      intro u hu hor
      simp only [Function.iterate_zero_apply, init] at hor
      rcases hor with h1 | h2
      · rw [getD_setBit (by simp [hu])] at h1
        split_ifs at h1 with huv
        · exact huv ▸ hvS
        · rw [List.getD_eq_getElem _ false (by simp [hu]), List.getElem_replicate] at h1
          exact absurd h1 (by decide)
      · rw [List.getD_eq_getElem _ false (by simp [hu]), List.getElem_replicate] at h2
        exact absurd h2 (by decide)
    | succ t ih =>
      intro u hu hor
      rw [Function.iterate_succ_apply'] at hor
      obtain ⟨h1, h2⟩ := bipRelaxStep_getD (G := G) (S := S) (st := f^[t] init) hu
      rw [h1, h2] at hor
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hor
      rcases hor with (h | ⟨hSu, _⟩) | (h | ⟨hSu, _⟩)
      · exact ih u hu (Or.inl h)
      · exact hSu
      · exact ih u hu (Or.inr h)
      · exact hSu
  have hv_in : ∀ t, (f^[t] init).1.getD v false = true := by
    intro t; induction t with
    | zero =>
      simp only [Function.iterate_zero_apply, init]
      rw [getD_setBit (by simp [hv])]; simp
    | succ t ih => exact (hmono t v hv).1 ih
  let P : ℕ → Finset (Fin G.n × Bool) := fun t =>
    Finset.univ.filter fun p =>
      if p.2 then (f^[t] init).2.getD p.1.val false = true
      else (f^[t] init).1.getD p.1.val false = true
  have hP_mono : ∀ t, P t ⊆ P (t + 1) := by
    intro t ⟨u, b⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    cases b
    · exact (hmono t u.val u.isLt).1 hp
    · exact (hmono t u.val u.isLt).2 hp
  have hP_eq_imp : ∀ t, P t = P (t + 1) → f^[t + 1] init = f^[t] init := by
    intro t heq
    have h1 : (f^[t + 1] init).1 = (f^[t] init).1 := by
      refine List.ext_getElem (by rw [(hlen _).1, (hlen _).1]) fun u hu1 hu2 => ?_
      have hult : u < G.n := (hlen (t + 1)).1 ▸ hu1
      rw [← List.getD_eq_getElem _ false hu1, ← List.getD_eq_getElem _ false hu2]
      have hiff : (⟨⟨u, hult⟩, false⟩ : Fin G.n × Bool) ∈ P (t + 1) ↔
          (⟨⟨u, hult⟩, false⟩ : Fin G.n × Bool) ∈ P t := by rw [heq]
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
        ↓reduceIte] at hiff
      exact Bool.eq_iff_iff.mpr hiff
    have h2 : (f^[t + 1] init).2 = (f^[t] init).2 := by
      refine List.ext_getElem (by rw [(hlen _).2, (hlen _).2]) fun u hu1 hu2 => ?_
      have hult : u < G.n := (hlen (t + 1)).2 ▸ hu1
      rw [← List.getD_eq_getElem _ false hu1, ← List.getD_eq_getElem _ false hu2]
      have hiff : (⟨⟨u, hult⟩, true⟩ : Fin G.n × Bool) ∈ P (t + 1) ↔
          (⟨⟨u, hult⟩, true⟩ : Fin G.n × Bool) ∈ P t := by rw [heq]
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte] at hiff
      exact Bool.eq_iff_iff.mpr hiff
    exact Prod.ext h1 h2
  have hfix : f^[2 * G.n + 1] init = f^[2 * G.n] init := by
    by_cases hex : ∃ t ≤ 2 * G.n, P t = P (t + 1)
    · rcases hex with ⟨t, ht, heq⟩
      have hf1 : f (f^[t] init) = f^[t] init := by
        rw [← Function.iterate_succ_apply' f]; exact hP_eq_imp t heq
      have hconst : ∀ d, f^[t + d] init = f^[t] init := by
        intro d; induction d with
        | zero => simp
        | succ d ih =>
          rw [show t + (d + 1) = (t + d) + 1 by omega, Function.iterate_succ_apply', ih, hf1]
      rw [show 2 * G.n + 1 = t + (2 * G.n - t + 1) by omega, hconst,
        show 2 * G.n = t + (2 * G.n - t) by omega, hconst]
    · push Not at hex
      have hcard : ∀ t ≤ 2 * G.n, t + 1 ≤ (P t).card := by
        intro t; induction t with
        | zero =>
          intro _
          have hmem : (⟨⟨v, hv⟩, false⟩ : Fin G.n × Bool) ∈ P 0 := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
              ↓reduceIte]
            exact hv_in 0
          exact Finset.card_pos.mpr ⟨_, hmem⟩
        | succ t ih =>
          intro ht
          have hss : P t ⊂ P (t + 1) := ssubset_iff_subset_ne.mpr ⟨hP_mono t, hex t (by omega)⟩
          have hlt := Finset.card_lt_card hss
          have := ih (by omega)
          omega
      have hbig := hcard (2 * G.n) le_rfl
      have hle_univ : (P (2 * G.n)).card ≤ Fintype.card (Fin G.n × Bool) := Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle_univ
      omega
  have hcol_inv : ∀ (col : Fin G.n → Bool),
      (∀ u v' : Fin G.n,
        (c0.getD u.val false = true ∨ c1.getD u.val false = true) →
        (c0.getD v'.val false = true ∨ c1.getD v'.val false = true) →
        G.toSimpleGraph.Adj u v' → col u ≠ col v') →
      ∀ t ≤ 2 * G.n, ∀ u : Fin G.n,
        ((f^[t] init).1.getD u.val false = true → col u = col ⟨v, hv⟩) ∧
        ((f^[t] init).2.getD u.val false = true → col u = !col ⟨v, hv⟩) := by
    intro col hcol t
    induction t with
    | zero =>
      intro _ u
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · simp only [Function.iterate_zero_apply, init] at h1
        rw [getD_setBit (by simp [u.isLt])] at h1
        split_ifs at h1 with huv
        · exact congrArg col (Fin.ext huv)
        · rw [List.getD_eq_getElem _ false (by simp [u.isLt]), List.getElem_replicate] at h1
          exact absurd h1 (by decide)
      · simp only [Function.iterate_zero_apply, init] at h2
        rw [List.getD_eq_getElem _ false (by simp [u.isLt]), List.getElem_replicate] at h2
        exact absurd h2 (by decide)
    | succ t ih =>
      intro ht u
      have ht_le : t ≤ 2 * G.n := by omega
      have hto_final : ∀ s ≤ 2 * G.n, ∀ w : Fin G.n,
          ((f^[s] init).1.getD w.val false = true → c0.getD w.val false = true) ∧
          ((f^[s] init).2.getD w.val false = true → c1.getD w.val false = true) := by
        intro s hs w
        have hm := hmono_add s (2 * G.n - s) w.val w.isLt
        rw [show s + (2 * G.n - s) = 2 * G.n by omega] at hm
        exact hm
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hu_in : c0.getD u.val false = true := (hto_final (t + 1) ht u).1 h
        rw [Function.iterate_succ_apply'] at h
        obtain ⟨h1, _⟩ := bipRelaxStep_getD (G := G) (S := S) (st := f^[t] init) u.isLt
        rw [h1] at h
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range] at h
        rcases h with h0 | ⟨_, w, hw, hw1, hadj⟩
        · exact (ih ht_le u).1 h0
        · have hw_in : c1.getD w false = true := (hto_final t ht_le ⟨w, hw⟩).2 hw1
          have hcw := (ih ht_le ⟨w, hw⟩).2 hw1
          obtain ⟨_, _, hadj'⟩ := (adjBit_eq_true_iff G w u.val).mp hadj
          have hne := hcol ⟨w, hw⟩ u (Or.inr hw_in) (Or.inl hu_in) hadj'
          rw [hcw] at hne
          cases hcv : col ⟨v, hv⟩ <;> cases hcu : col u <;> simp_all
      · have hu_in : c1.getD u.val false = true := (hto_final (t + 1) ht u).2 h
        rw [Function.iterate_succ_apply'] at h
        obtain ⟨_, h2⟩ := bipRelaxStep_getD (G := G) (S := S) (st := f^[t] init) u.isLt
        rw [h2] at h
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range] at h
        rcases h with h0 | ⟨_, w, hw, hw0, hadj⟩
        · exact (ih ht_le u).2 h0
        · have hw_in : c0.getD w false = true := (hto_final t ht_le ⟨w, hw⟩).1 hw0
          have hcw := (ih ht_le ⟨w, hw⟩).1 hw0
          obtain ⟨_, _, hadj'⟩ := (adjBit_eq_true_iff G w u.val).mp hadj
          have hne := hcol ⟨w, hw⟩ u (Or.inl hw_in) (Or.inr hu_in) hadj'
          rw [hcw] at hne
          cases hcv : col ⟨v, hv⟩ <;> cases hcu : col u <;> simp_all
  refine ⟨(hlen _).1, (hlen _).2, hv_in _, hsubS _, fun u hu w hw huS hadj => ?_,
    fun col hcol u => hcol_inv col hcol (2 * G.n) le_rfl u⟩
  have hstep_eq : bipRelaxStep G S (bipComponent G S v) = bipComponent G S v := by
    change f (f^[2 * G.n] init) = f^[2 * G.n] init
    rw [← Function.iterate_succ_apply' f]; exact hfix
  obtain ⟨h1, h2⟩ := bipRelaxStep_getD (G := G) (S := S) (st := bipComponent G S v) hu
  rw [hstep_eq] at h1 h2
  refine ⟨fun hw1 => ?_, fun hw0 => ?_⟩
  · change (bipComponent G S v).1.getD u false = true
    rw [h1]; simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range]
    exact Or.inr ⟨huS, w, hw, hw1, hadj⟩
  · change (bipComponent G S v).2.getD u false = true
    rw [h2]; simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range]
    exact Or.inr ⟨huS, w, hw, hw0, hadj⟩

private theorem bipComponent_disjoint_closed {G : AdjGraph} {S visited : List Bool} {v : ℕ}
    (_hv : v < G.n) (hvS : S.getD v false = true) (hv0 : visited.getD v false = false)
    (hcl : ∀ u < G.n, ∀ w < G.n, visited.getD u false = true → S.getD w false = true →
      adjBit G u w = true → visited.getD w false = true) :
    ∀ u < G.n, (bipComponent G S v).1.getD u false = true ∨
      (bipComponent G S v).2.getD u false = true → visited.getD u false = false := by
  set init : List Bool × List Bool :=
    (setBit (List.replicate G.n false) v true, List.replicate G.n false)
  set f := bipRelaxStep G S
  have hsubS : ∀ t u, u < G.n →
      (f^[t] init).1.getD u false = true ∨ (f^[t] init).2.getD u false = true →
      S.getD u false = true := by
    intro t; induction t with
    | zero =>
      intro u hu hor
      simp only [Function.iterate_zero_apply, init] at hor
      rcases hor with h1 | h2
      · rw [getD_setBit (by simp [hu])] at h1
        split_ifs at h1 with huv
        · exact huv ▸ hvS
        · rw [List.getD_eq_getElem _ false (by simp [hu]), List.getElem_replicate] at h1
          exact absurd h1 (by decide)
      · rw [List.getD_eq_getElem _ false (by simp [hu]), List.getElem_replicate] at h2
        exact absurd h2 (by decide)
    | succ t ih =>
      intro u hu hor
      rw [Function.iterate_succ_apply'] at hor
      obtain ⟨h1, h2⟩ := bipRelaxStep_getD (G := G) (S := S) (st := f^[t] init) hu
      rw [h1, h2] at hor
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hor
      rcases hor with (h | ⟨hSu, _⟩) | (h | ⟨hSu, _⟩)
      · exact ih u hu (Or.inl h)
      · exact hSu
      · exact ih u hu (Or.inr h)
      · exact hSu
  have hdisj : ∀ t u, u < G.n →
      (f^[t] init).1.getD u false = true ∨ (f^[t] init).2.getD u false = true →
      visited.getD u false = false := by
    intro t; induction t with
    | zero =>
      intro u hu hor
      simp only [Function.iterate_zero_apply, init] at hor
      rcases hor with h1 | h2
      · rw [getD_setBit (by simp [hu])] at h1
        split_ifs at h1 with huv
        · exact huv ▸ hv0
        · rw [List.getD_eq_getElem _ false (by simp [hu]), List.getElem_replicate] at h1
          exact absurd h1 (by decide)
      · rw [List.getD_eq_getElem _ false (by simp [hu]), List.getElem_replicate] at h2
        exact absurd h2 (by decide)
    | succ t ih =>
      intro u hu hor
      rw [Function.iterate_succ_apply'] at hor
      obtain ⟨h1, h2⟩ := bipRelaxStep_getD (G := G) (S := S) (st := f^[t] init) hu
      rw [h1, h2] at hor
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hor
      rcases hor with (h0 | ⟨_, w, hw, hw1, hadj⟩) | (h0 | ⟨_, w, hw, hw0, hadj⟩)
      · exact ih u hu (Or.inl h0)
      · cases hvu : visited.getD u false
        · rfl
        · obtain ⟨_, _, hadj'⟩ := (adjBit_eq_true_iff G w u).mp hadj
          have hadj_sym := (adjBit_eq_true_iff G u w).mpr ⟨hu, hw, hadj'.symm⟩
          have hwS := hsubS t w hw (Or.inr hw1)
          have hvw := hcl u hu w hw hvu hwS hadj_sym
          have hvw0 := ih w hw (Or.inr hw1)
          rw [hvw0] at hvw; exact absurd hvw (by decide)
      · exact ih u hu (Or.inr h0)
      · cases hvu : visited.getD u false
        · rfl
        · obtain ⟨_, _, hadj'⟩ := (adjBit_eq_true_iff G w u).mp hadj
          have hadj_sym := (adjBit_eq_true_iff G u w).mpr ⟨hu, hw, hadj'.symm⟩
          have hwS := hsubS t w hw (Or.inl hw0)
          have hvw := hcl u hu w hw hvu hwS hadj_sym
          have hvw0 := ih w hw (Or.inl hw0)
          rw [hvw0] at hvw; exact absurd hvw (by decide)
  exact hdisj (2 * G.n)

/-- Exact characterization of `twoColorableExactSizes G S t1 t2 = true`: `S` has size `t1 + t2`
and `G[S]` admits a proper 2-coloring with class sizes `(t1, t2)`. -/
theorem twoColorableExactSizes_iff (G : AdjGraph) (S : List Bool) (t1 t2 : ℕ) :
    twoColorableExactSizes G S t1 t2 = true ↔
      (setOfBits G.n S).card = t1 + t2 ∧
      ∃ col : Fin G.n → Bool,
        (∀ u ∈ setOfBits G.n S, ∀ v ∈ setOfBits G.n S,
          G.toSimpleGraph.Adj u v → col u ≠ col v) ∧
        ((setOfBits G.n S).filter fun u => col u = false).card = t1 := by
  rw [twoColorableExactSizes, bitWeight_range_map_getD]
  by_cases hsz : (setOfBits G.n S).card = t1 + t2
  · simp only [hsz, decide_true, ↓reduceIte, true_and]
    let initVis := List.replicate G.n false
    let initDp := [true] ++ List.replicate G.n false
    have hinv : ∀ m ≤ G.n,
        let res := (List.range m).foldl (twoColorStep G S) ((initVis, initDp), true)
        res.1.1.length = G.n ∧
        res.1.2.length = G.n + 1 ∧
        (res.2 = false → ¬ ∃ col : Fin G.n → Bool,
          ∀ u ∈ setOfBits G.n S, ∀ v ∈ setOfBits G.n S,
            G.toSimpleGraph.Adj u v → col u ≠ col v) ∧
        (res.2 = true →
          (∀ u < G.n, res.1.1.getD u false = true → S.getD u false = true) ∧
          (∀ u < m, S.getD u false = true → res.1.1.getD u false = true) ∧
          (∀ u < G.n, ∀ w < G.n, res.1.1.getD u false = true → S.getD w false = true →
            adjBit G u w = true → res.1.1.getD w false = true) ∧
          (∀ s ≤ G.n, res.1.2.getD s false = true ↔
            ∃ col : Fin G.n → Bool,
              (∀ u ∈ setOfBits G.n res.1.1, ∀ v ∈ setOfBits G.n res.1.1,
                G.toSimpleGraph.Adj u v → col u ≠ col v) ∧
              ((setOfBits G.n res.1.1).filter fun u => col u = false).card = s)) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [List.range_zero, List.foldl_nil, initVis, initDp]
        refine ⟨by simp, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
        have hemp : setOfBits G.n (List.replicate G.n false) = ∅ := by
          ext u; simp only [mem_setOfBits_iff, Finset.notMem_empty, iff_false]
          rw [List.getD_eq_getElem _ false (by simp [u.isLt]), List.getElem_replicate]; decide
        refine ⟨fun u hu h => by
            rw [List.getD_eq_getElem _ false (by simp [hu]), List.getElem_replicate] at h
            exact absurd h (by decide),
          fun u hu => absurd hu (Nat.not_lt_zero _),
          fun u hu _ _ h => by
            rw [List.getD_eq_getElem _ false (by simp [hu]), List.getElem_replicate] at h
            exact absurd h (by decide),
          fun s _ => ?_⟩
        rw [hemp]
        cases s with
        | zero =>
          simp only [List.singleton_append, List.getD_cons_zero, Finset.notMem_empty,
            IsEmpty.forall_iff, implies_true, Finset.filter_empty, Finset.card_empty, true_and,
            exists_const]
        | succ s =>
          simp only [List.singleton_append, List.getD_cons_succ, Finset.notMem_empty,
            IsEmpty.forall_iff, implies_true, Finset.filter_empty, Finset.card_empty, true_and,
            Nat.zero_ne_add_one, exists_const, iff_false]
          by_cases hlt : s < G.n
          · rw [List.getD_eq_getElem _ false (by simp [hlt]), List.getElem_replicate]; decide
          · rw [List.getD_eq_default _ false (by simp; omega)]; decide
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hvLen, hdpLen, hfail, hok_inv⟩ := ih (by omega)
        set res := (List.range m).foldl (twoColorStep G S) ((initVis, initDp), true)
        dsimp only [twoColorStep]
        by_cases hskip : (!res.2 || !S.getD m false || res.1.1.getD m false) = true
        · simp only [hskip, ↓reduceIte]
          refine ⟨hvLen, hdpLen, hfail, fun hok => ?_⟩
          obtain ⟨hsubV, hcovV, hclV, hdpIff⟩ := hok_inv hok
          refine ⟨hsubV, fun u hu hSu => ?_, hclV, hdpIff⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
          · exact hcovV u hlt hSu
          · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
            rcases hskip with (h1 | h2) | h3
            · rw [hok] at h1; exact absurd h1 (by decide)
            · rw [hSu] at h2; exact absurd h2 (by decide)
            · exact h3
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          have hok : res.2 = true := by
            cases h : res.2
            · exfalso; rw [h] at hskip; exact hskip rfl
            · rfl
          have hmS : S.getD m false = true := by
            cases h : S.getD m false
            · exfalso; rw [h] at hskip; exact hskip (by simp)
            · rfl
          have hmVis : res.1.1.getD m false = false := by
            cases h : res.1.1.getD m false
            · rfl
            · exfalso; rw [h] at hskip; exact hskip (by simp)
          obtain ⟨hsubV, hcovV, hclV, hdpIff⟩ := hok_inv hok
          obtain ⟨hc0Len, hc1Len, hcm0, hcSubS, hcCl, hcCol⟩ :=
            bipComponent_spec (G := G) (S := S) (v := m) (by omega) hmS
          have hcDisj := bipComponent_disjoint_closed (G := G) (S := S) (visited := res.1.1)
            (v := m) (by omega) hmS hmVis hclV
          set c0 := (bipComponent G S m).1
          set c1 := (bipComponent G S m).2
          set a0 := bitWeight c0
          set a1 := bitWeight c1
          set visited' := (List.range G.n).map fun u =>
            res.1.1.getD u false || c0.getD u false || c1.getD u false
          set dp' := (List.range (G.n + 1)).map fun s =>
            (decide (a0 ≤ s) && res.1.2.getD (s - a0) false) ||
            (decide (a1 ≤ s) && res.1.2.getD (s - a1) false)
          set clash := (List.range G.n).any fun u => c0.getD u false && c1.getD u false
          refine ⟨by simp [visited'], by simp [dp'], fun hfalse => ?_, fun htrue => ?_⟩
          · rw [hok, Bool.true_and, Bool.not_eq_false'] at hfalse
            rw [List.any_eq_true] at hfalse
            rcases hfalse with ⟨u, hu, hcu⟩
            have hult : u < G.n := List.mem_range.mp hu
            simp only [Bool.and_eq_true] at hcu
            rintro ⟨col, hcol⟩
            have hcol_c : ∀ x y : Fin G.n,
                (c0.getD x.val false = true ∨ c1.getD x.val false = true) →
                (c0.getD y.val false = true ∨ c1.getD y.val false = true) →
                G.toSimpleGraph.Adj x y → col x ≠ col y := fun x y hx hy hadj =>
              hcol x (mem_setOfBits_iff.mpr (hcSubS x.val x.isLt hx))
                y (mem_setOfBits_iff.mpr (hcSubS y.val y.isLt hy)) hadj
            have h0 := (hcCol col hcol_c ⟨u, hult⟩).1 hcu.1
            have h1 := (hcCol col hcol_c ⟨u, hult⟩).2 hcu.2
            rw [h0] at h1
            exact (Bool.eq_not_self _).mp h1
          · rw [hok, Bool.true_and, Bool.not_eq_true'] at htrue
            have hdisj01 : ∀ u < G.n, ¬(c0.getD u false = true ∧ c1.getD u false = true) := by
              intro u hu ⟨h0, h1⟩
              have hany : clash = true := List.any_eq_true.mpr
                ⟨u, List.mem_range.mpr hu, by rw [h0, h1]; rfl⟩
              rw [htrue] at hany; exact absurd hany (by decide)
            have hvis'_get : ∀ u < G.n, visited'.getD u false =
                (res.1.1.getD u false || c0.getD u false || c1.getD u false) := by
              intro u hu
              rw [List.getD_eq_getElem _ false (by simp [visited', hu])]
              simp [visited']
            have hsubV' : ∀ u < G.n, visited'.getD u false = true → S.getD u false = true := by
              intro u hu hvu
              rw [hvis'_get u hu] at hvu
              simp only [Bool.or_eq_true] at hvu
              rcases hvu with (h | h) | h
              · exact hsubV u hu h
              · exact hcSubS u hu (Or.inl h)
              · exact hcSubS u hu (Or.inr h)
            have hcovV' : ∀ u < m + 1, S.getD u false = true → visited'.getD u false = true := by
              intro u hu hSu
              rw [hvis'_get u (by omega)]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hcovV u hlt hSu]; rfl
              · rw [hcm0]; simp
            have hclV' : ∀ u < G.n, ∀ w < G.n, visited'.getD u false = true →
                S.getD w false = true → adjBit G u w = true → visited'.getD w false = true := by
              intro u hu w hw hvu hSw hadj
              rw [hvis'_get u hu] at hvu; rw [hvis'_get w hw]
              simp only [Bool.or_eq_true] at hvu ⊢
              rcases hvu with (h | h) | h
              · exact Or.inl (Or.inl (hclV u hu w hw h hSw hadj))
              · exact Or.inr ((hcCl w hw u hu hSw hadj).2 h)
              · exact Or.inl (Or.inr ((hcCl w hw u hu hSw hadj).1 h))
            refine ⟨hsubV', hcovV', hclV', fun s hs => ?_⟩
            have hdp'_get : dp'.getD s false =
                ((decide (a0 ≤ s) && res.1.2.getD (s - a0) false) ||
                 (decide (a1 ≤ s) && res.1.2.getD (s - a1) false)) := by
              rw [List.getD_eq_getElem _ false (by simp [dp']; omega)]
              simp [dp']
            set V := setOfBits G.n res.1.1
            set C0 := setOfBits G.n c0
            set C1 := setOfBits G.n c1
            set V' := setOfBits G.n visited'
            have hV'_eq : V' = V ∪ (C0 ∪ C1) := by
              ext u; simp only [V', V, C0, C1, mem_setOfBits_iff, Finset.mem_union]
              rw [hvis'_get u.val u.isLt]; simp [or_assoc]
            have hdisj_V_C : Disjoint V (C0 ∪ C1) := by
              rw [Finset.disjoint_left]
              intro u huV huC
              simp only [V, C0, C1, mem_setOfBits_iff, Finset.mem_union] at huV huC
              have h0 := hcDisj u.val u.isLt huC
              rw [h0] at huV; exact absurd huV (by decide)
            have hdisj_C : Disjoint C0 C1 := by
              rw [Finset.disjoint_left]
              intro u h0 h1
              exact hdisj01 u.val u.isLt ⟨mem_setOfBits_iff.mp h0, mem_setOfBits_iff.mp h1⟩
            have ha0_eq : a0 = C0.card := by
              have h1 := bitWeight_range_map_getD G.n c0
              have hmap : (List.range G.n).map (fun u => c0.getD u false) = c0 := by
                refine List.ext_getElem (by simp [hc0Len]) fun i hi1 hi2 => ?_
                rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ false hi2]
              rw [hmap] at h1; exact h1
            have ha1_eq : a1 = C1.card := by
              have h1 := bitWeight_range_map_getD G.n c1
              have hmap : (List.range G.n).map (fun u => c1.getD u false) = c1 := by
                refine List.ext_getElem (by simp [hc1Len]) fun i hi1 hi2 => ?_
                rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ false hi2]
              rw [hmap] at h1; exact h1
            have hno_edge_VC : ∀ u ∈ V, ∀ w ∈ C0 ∪ C1, ¬ G.toSimpleGraph.Adj u w := by
              intro u huV w hwC hadj
              have huVis : res.1.1.getD u.val false = true := mem_setOfBits_iff.mp huV
              have hwC' : c0.getD w.val false = true ∨ c1.getD w.val false = true := by
                simpa [C0, C1, mem_setOfBits_iff] using hwC
              have hwS : S.getD w.val false = true := hcSubS w.val w.isLt hwC'
              have hadj' := (adjBit_eq_true_iff G u.val w.val).mpr ⟨u.isLt, w.isLt, hadj⟩
              have hwVis := hclV u.val u.isLt w.val w.isLt huVis hwS hadj'
              have hw0 := hcDisj w.val w.isLt hwC'
              rw [hw0] at hwVis; exact absurd hwVis (by decide)
            have hno_edge_C0 : ∀ u ∈ C0, ∀ w ∈ C0, ¬ G.toSimpleGraph.Adj u w := by
              intro u hu w hw hadj
              have hwS := hcSubS w.val w.isLt (Or.inl (mem_setOfBits_iff.mp hw))
              have hadj' := (adjBit_eq_true_iff G u.val w.val).mpr ⟨u.isLt, w.isLt, hadj⟩
              have hw1 := (hcCl w.val w.isLt u.val u.isLt hwS hadj').2 (mem_setOfBits_iff.mp hu)
              exact hdisj01 w.val w.isLt ⟨mem_setOfBits_iff.mp hw, hw1⟩
            have hno_edge_C1 : ∀ u ∈ C1, ∀ w ∈ C1, ¬ G.toSimpleGraph.Adj u w := by
              intro u hu w hw hadj
              have hwS := hcSubS w.val w.isLt (Or.inr (mem_setOfBits_iff.mp hw))
              have hadj' := (adjBit_eq_true_iff G u.val w.val).mpr ⟨u.isLt, w.isLt, hadj⟩
              have hw0 := (hcCl w.val w.isLt u.val u.isLt hwS hadj').1 (mem_setOfBits_iff.mp hu)
              exact hdisj01 w.val w.isLt ⟨hw0, mem_setOfBits_iff.mp hw⟩
            rw [hdp'_get]
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨hle, hdp⟩ | ⟨hle, hdp⟩)
              · obtain ⟨colV, hcolV, hcardV⟩ := (hdpIff (s - a0) (by omega)).mp hdp
                refine ⟨fun u => if u ∈ V then colV u else if u ∈ C0 then false else true,
                  ?_, ?_⟩
                · intro u hu w hw hadj
                  rw [hV'_eq, Finset.mem_union] at hu hw
                  rcases hu with huV | huC <;> rcases hw with hwV | hwC
                  · simp only [huV, hwV, ↓reduceIte]; exact hcolV u huV w hwV hadj
                  · exact absurd hadj (hno_edge_VC u huV w hwC)
                  · exact absurd hadj.symm (hno_edge_VC w hwV u huC)
                  · have huNV : u ∉ V := Finset.disjoint_right.mp hdisj_V_C huC
                    have hwNV : w ∉ V := Finset.disjoint_right.mp hdisj_V_C hwC
                    simp only [huNV, hwNV, ↓reduceIte]
                    rcases Finset.mem_union.mp huC with hu0 | hu1 <;>
                      rcases Finset.mem_union.mp hwC with hw0 | hw1
                    · exact absurd hadj (hno_edge_C0 u hu0 w hw0)
                    · have hwN0 : w ∉ C0 := Finset.disjoint_right.mp hdisj_C hw1
                      simp [hu0, hwN0]
                    · have huN0 : u ∉ C0 := Finset.disjoint_right.mp hdisj_C hu1
                      simp [huN0, hw0]
                    · exact absurd hadj (hno_edge_C1 u hu1 w hw1)
                · have hflt : (V'.filter fun u =>
                      (if u ∈ V then colV u else if u ∈ C0 then false else true) = false) =
                      (V.filter fun u => colV u = false) ∪ C0 := by
                    ext u
                    simp only [Finset.mem_filter, Finset.mem_union, hV'_eq]
                    constructor
                    · rintro ⟨huV | huC, hc⟩
                      · simp only [huV, ↓reduceIte] at hc; exact Or.inl ⟨huV, hc⟩
                      · have huNV : u ∉ V :=
                          Finset.disjoint_right.mp hdisj_V_C (Finset.mem_union.mpr huC)
                        simp only [huNV, ↓reduceIte] at hc
                        by_cases hu0 : u ∈ C0
                        · exact Or.inr hu0
                        · simp only [hu0, ↓reduceIte] at hc; exact absurd hc (by decide)
                    · rintro (⟨huV, hc⟩ | hu0)
                      · exact ⟨Or.inl huV, by simp [huV, hc]⟩
                      · have huC : u ∈ C0 ∪ C1 := Finset.mem_union_left _ hu0
                        have huNV : u ∉ V := Finset.disjoint_right.mp hdisj_V_C huC
                        exact ⟨Or.inr (Or.inl hu0), by simp [huNV, hu0]⟩
                  have hdj : Disjoint (V.filter fun u => colV u = false) C0 :=
                    Finset.disjoint_left.mpr fun u hu hu0 =>
                      Finset.disjoint_left.mp hdisj_V_C (Finset.mem_filter.mp hu).1
                        (Finset.mem_union_left _ hu0)
                  rw [hflt, Finset.card_union_of_disjoint hdj, hcardV, ← ha0_eq]; omega
              · obtain ⟨colV, hcolV, hcardV⟩ := (hdpIff (s - a1) (by omega)).mp hdp
                refine ⟨fun u => if u ∈ V then colV u else if u ∈ C1 then false else true,
                  ?_, ?_⟩
                · intro u hu w hw hadj
                  rw [hV'_eq, Finset.mem_union] at hu hw
                  rcases hu with huV | huC <;> rcases hw with hwV | hwC
                  · simp only [huV, hwV, ↓reduceIte]; exact hcolV u huV w hwV hadj
                  · exact absurd hadj (hno_edge_VC u huV w hwC)
                  · exact absurd hadj.symm (hno_edge_VC w hwV u huC)
                  · have huNV : u ∉ V := Finset.disjoint_right.mp hdisj_V_C huC
                    have hwNV : w ∉ V := Finset.disjoint_right.mp hdisj_V_C hwC
                    simp only [huNV, hwNV, ↓reduceIte]
                    rcases Finset.mem_union.mp huC with hu0 | hu1 <;>
                      rcases Finset.mem_union.mp hwC with hw0 | hw1
                    · exact absurd hadj (hno_edge_C0 u hu0 w hw0)
                    · have huN1 : u ∉ C1 := Finset.disjoint_left.mp hdisj_C hu0
                      simp [huN1, hw1]
                    · have hwN1 : w ∉ C1 := Finset.disjoint_left.mp hdisj_C hw0
                      simp [hu1, hwN1]
                    · exact absurd hadj (hno_edge_C1 u hu1 w hw1)
                · have hflt : (V'.filter fun u =>
                      (if u ∈ V then colV u else if u ∈ C1 then false else true) = false) =
                      (V.filter fun u => colV u = false) ∪ C1 := by
                    ext u
                    simp only [Finset.mem_filter, Finset.mem_union, hV'_eq]
                    constructor
                    · rintro ⟨huV | huC, hc⟩
                      · simp only [huV, ↓reduceIte] at hc; exact Or.inl ⟨huV, hc⟩
                      · have huNV : u ∉ V :=
                          Finset.disjoint_right.mp hdisj_V_C (Finset.mem_union.mpr huC)
                        simp only [huNV, ↓reduceIte] at hc
                        by_cases hu1 : u ∈ C1
                        · exact Or.inr hu1
                        · simp only [hu1, ↓reduceIte] at hc; exact absurd hc (by decide)
                    · rintro (⟨huV, hc⟩ | hu1)
                      · exact ⟨Or.inl huV, by simp [huV, hc]⟩
                      · have huC : u ∈ C0 ∪ C1 := Finset.mem_union_right _ hu1
                        have huNV : u ∉ V := Finset.disjoint_right.mp hdisj_V_C huC
                        exact ⟨Or.inr (Or.inr hu1), by simp [huNV, hu1]⟩
                  have hdj : Disjoint (V.filter fun u => colV u = false) C1 :=
                    Finset.disjoint_left.mpr fun u hu hu1 =>
                      Finset.disjoint_left.mp hdisj_V_C (Finset.mem_filter.mp hu).1
                        (Finset.mem_union_right _ hu1)
                  rw [hflt, Finset.card_union_of_disjoint hdj, hcardV, ← ha1_eq]; omega
            · rintro ⟨col, hcol, hcard⟩
              have hcol_c : ∀ x y : Fin G.n,
                  (c0.getD x.val false = true ∨ c1.getD x.val false = true) →
                  (c0.getD y.val false = true ∨ c1.getD y.val false = true) →
                  G.toSimpleGraph.Adj x y → col x ≠ col y := by
                intro x y hx hy hadj
                have hxV' : x ∈ V' := by
                  rw [hV'_eq, Finset.mem_union]
                  exact Or.inr (by simpa [C0, C1, mem_setOfBits_iff] using hx)
                have hyV' : y ∈ V' := by
                  rw [hV'_eq, Finset.mem_union]
                  exact Or.inr (by simpa [C0, C1, mem_setOfBits_iff] using hy)
                exact hcol x hxV' y hyV' hadj
              have hcolV : ∀ u ∈ V, ∀ w ∈ V, G.toSimpleGraph.Adj u w → col u ≠ col w :=
                fun u hu w hw hadj =>
                  hcol u (by rw [hV'_eq]; exact Finset.mem_union_left _ hu)
                    w (by rw [hV'_eq]; exact Finset.mem_union_left _ hw) hadj
              cases hcm : col ⟨m, by omega⟩
              · have hflt : (V'.filter fun u => col u = false) =
                    (V.filter fun u => col u = false) ∪ C0 := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_union, hV'_eq]
                  constructor
                  · rintro ⟨huV | (hu0 | hu1), hcu⟩
                    · exact Or.inl ⟨huV, hcu⟩
                    · exact Or.inr hu0
                    · have h1 := (hcCol col hcol_c u).2 (mem_setOfBits_iff.mp hu1)
                      rw [hcm, hcu] at h1; exact absurd h1 (by decide)
                  · rintro (⟨huV, hcu⟩ | hu0)
                    · exact ⟨Or.inl huV, hcu⟩
                    · exact ⟨Or.inr (Or.inl hu0),
                        (hcCol col hcol_c u).1 (mem_setOfBits_iff.mp hu0) |>.trans hcm⟩
                have hdj : Disjoint (V.filter fun u => col u = false) C0 :=
                  Finset.disjoint_left.mpr fun u hu hu0 =>
                    Finset.disjoint_left.mp hdisj_V_C (Finset.mem_filter.mp hu).1
                      (Finset.mem_union_left _ hu0)
                rw [hflt, Finset.card_union_of_disjoint hdj, ← ha0_eq] at hcard
                exact Or.inl ⟨by omega, (hdpIff (s - a0) (by omega)).mpr ⟨col, hcolV, by omega⟩⟩
              · have hflt : (V'.filter fun u => col u = false) =
                    (V.filter fun u => col u = false) ∪ C1 := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_union, hV'_eq]
                  constructor
                  · rintro ⟨huV | (hu0 | hu1), hcu⟩
                    · exact Or.inl ⟨huV, hcu⟩
                    · have h0 := (hcCol col hcol_c u).1 (mem_setOfBits_iff.mp hu0)
                      rw [hcm, hcu] at h0; exact absurd h0 (by decide)
                    · exact Or.inr hu1
                  · rintro (⟨huV, hcu⟩ | hu1)
                    · exact ⟨Or.inl huV, hcu⟩
                    · exact ⟨Or.inr (Or.inr hu1),
                        ((hcCol col hcol_c u).2 (mem_setOfBits_iff.mp hu1)).trans
                          (by rw [hcm]; rfl)⟩
                have hdj : Disjoint (V.filter fun u => col u = false) C1 :=
                  Finset.disjoint_left.mpr fun u hu hu1 =>
                    Finset.disjoint_left.mp hdisj_V_C (Finset.mem_filter.mp hu).1
                      (Finset.mem_union_right _ hu1)
                rw [hflt, Finset.card_union_of_disjoint hdj, ← ha1_eq] at hcard
                exact Or.inr ⟨by omega, (hdpIff (s - a1) (by omega)).mpr ⟨col, hcolV, by omega⟩⟩
    obtain ⟨_, _, hfail, hok_inv⟩ := hinv G.n le_rfl
    set res := (List.range G.n).foldl (twoColorStep G S) ((initVis, initDp), true)
    have ht1_le : t1 ≤ G.n := by
      have : (setOfBits G.n S).card ≤ G.n := by
        simpa using (Finset.card_le_univ (setOfBits G.n S))
      omega
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨hok, hdp⟩
      obtain ⟨hsubV, hcovV, _, hdpIff⟩ := hok_inv hok
      have hVeq : setOfBits G.n res.1.1 = setOfBits G.n S := by
        ext u; simp only [mem_setOfBits_iff]
        exact ⟨hsubV u.val u.isLt, hcovV u.val u.isLt⟩
      rw [hVeq] at hdpIff
      exact (hdpIff t1 ht1_le).mp hdp
    · rintro ⟨col, hcol, hcard⟩
      cases hok : res.2
      · exact absurd ⟨col, hcol⟩ (hfail hok)
      · obtain ⟨hsubV, hcovV, _, hdpIff⟩ := hok_inv hok
        have hVeq : setOfBits G.n res.1.1 = setOfBits G.n S := by
          ext u; simp only [mem_setOfBits_iff]
          exact ⟨hsubV u.val u.isLt, hcovV u.val u.isLt⟩
        rw [hVeq] at hdpIff
        exact ⟨rfl, (hdpIff t1 ht1_le).mpr ⟨col, hcol, hcard⟩⟩
  · simp [hsz]

/-! ### Polynomial-time certificate for `twoColorableExactSizes` -/

private theorem computableInPolyTime_bipRelaxStep :
    ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × (List Bool × List Bool) => bipRelaxStep p.1.1 p.1.2 p.2)
      (encPair (encPair AdjGraph.encAdjGraph encBits) (encPair encBits encBits))
      (encPair encBits encBits) := by
  let encP := encPair (encPair AdjGraph.encAdjGraph encBits) (encPair encBits encBits)
  have hG : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × (List Bool × List Bool) => p.1.1)
      encP AdjGraph.encAdjGraph := (fst _ _).comp (fst _ _)
  have hS : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × (List Bool × List Bool) => p.1.2)
      encP encBits := (snd _ _).comp (fst _ _)
  have hc0 : ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × (List Bool × List Bool) => p.2.1)
      encP encBits := (fst _ _).comp (snd _ _)
  have hc1 : ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × (List Bool × List Bool) => p.2.2)
      encP encBits := (snd _ _).comp (snd _ _)
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hmk : ∀ (self other : ((AdjGraph × List Bool) × (List Bool × List Bool)) → List Bool),
      ComputableInPolyTime self encP encBits →
      ComputableInPolyTime other encP encBits →
      ComputableInPolyTime (fun p => (List.range p.1.1.n).map fun u =>
        (self p).getD u false ||
          (p.1.2.getD u false && (List.range p.1.1.n).any fun w =>
            (other p).getD w false && adjBit p.1.1 w u)) encP encBits := by
    intro self other hself hother
    let encQ := encPair encP encUnary
    have hGq : ComputableInPolyTime
        (fun q : ((AdjGraph × List Bool) × (List Bool × List Bool)) × ℕ => q.1.1.1)
        encQ AdjGraph.encAdjGraph := hG.comp (fst _ _)
    have hSq : ComputableInPolyTime
        (fun q : ((AdjGraph × List Bool) × (List Bool × List Bool)) × ℕ => q.1.1.2)
        encQ encBits := hS.comp (fst _ _)
    have hselfq := hself.comp (fst encP encUnary)
    have hotherq := hother.comp (fst encP encUnary)
    have huq : ComputableInPolyTime
        (fun q : ((AdjGraph × List Bool) × (List Bool × List Bool)) × ℕ => q.2)
        encQ encUnary := snd _ _
    have hnq := computableInPolyTime_adjGraph_n_unary.comp hGq
    have hany : ComputableInPolyTime
        (fun q : ((AdjGraph × List Bool) × (List Bool × List Bool)) × ℕ =>
          (List.range q.1.1.1.n).any fun w => (other q.1).getD w false && adjBit q.1.1.1 w q.2)
        encQ encBool :=
      anyWithInput
        (test := fun (q : ((AdjGraph × List Bool) × (List Bool × List Bool)) × ℕ) (w : ℕ) =>
          (other q.1).getD w false && adjBit q.1.1.1 w q.2)
        (unary_range' hnq)
        ((bool_and'
          (bitsGetDWithInput (hotherq.comp (fst encQ encUnary)) (snd encQ encUnary) false)
          (computableInPolyTime_adjBit.comp
            ((hGq.comp (fst encQ encUnary)).prod
              ((snd encQ encUnary).prod (huq.comp (fst encQ encUnary)))))).of_enc_eq fun _ => rfl)
    have hbit : ComputableInPolyTime
        (fun q : ((AdjGraph × List Bool) × (List Bool × List Bool)) × ℕ =>
          (self q.1).getD q.2 false || (q.1.1.2.getD q.2 false &&
            (List.range q.1.1.1.n).any fun w => (other q.1).getD w false && adjBit q.1.1.1 w q.2))
        encQ encBool :=
      (bool_or' (bitsGetDWithInput hselfq huq false)
        (bool_and' (bitsGetDWithInput hSq huq false) hany)).of_enc_eq fun _ => rfl
    exact mapToBitsWithInput (unary_range' hn) hbit
  exact ((hmk _ _ hc0 hc1).prod (hmk _ _ hc1 hc0)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bipComponent :
    ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × ℕ => bipComponent p.1.1 p.1.2 p.2)
      (encPair (encPair AdjGraph.encAdjGraph encBits) encUnary)
      (encPair encBits encBits) := by
  let encGS := encPair AdjGraph.encAdjGraph encBits
  let encP := encPair encGS encUnary
  have hGS : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ => p.1) encP encGS := fst _ _
  have hG : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ => p.1.1)
      encP AdjGraph.encAdjGraph := (fst _ _).comp hGS
  have hv : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ => p.2)
      encP encUnary := snd _ _
  have hn : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ => p.1.1.n)
      encP encUnary := (computableInPolyTime_adjGraph_n_unary.comp hG).of_enc_eq fun _ => rfl
  have hsteps : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ => 2 * p.1.1.n)
      encP encUnary := (unary_mul' (const 2) hn).of_enc_eq fun _ => rfl
  have hrep : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ =>
      List.replicate p.1.1.n false) encP encBits :=
    ((bitsReplicate false).comp hn).of_enc_eq fun _ => rfl
  have hinit1 : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ =>
      setBit (List.replicate p.1.1.n false) p.2 true) encP encBits :=
    (computableInPolyTime_setBit.comp (hrep.prod (hv.prod (const true)))).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × ℕ =>
      (setBit (List.replicate p.1.1.n false) p.2 true, List.replicate p.1.1.n false))
      encP (encPair encBits encBits) := hinit1.prod hrep
  have hB : PolyBounded (fun p => (encP p).length) (fun p => 4 * p.1.1.n + 4) := by
    have h2 : PolyBounded (fun p => (encP p).length) (fun p => p.1.1.n) := by
      simpa [encUnary_apply] using hn.polyBounded_length
    obtain ⟨c, d, hcd⟩ := h2.exists_le
    refine PolyBounded.of_forall_le (4 * c + 4) d fun p => ?_
    have h1 := hcd p
    have hpow : 1 ≤ ((encP p).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h4 : 4 * p.1.1.n ≤ 4 * c * ((encP p).length + 1) ^ d := by
      calc 4 * p.1.1.n ≤ 4 * (c * ((encP p).length + 1) ^ d) := Nat.mul_le_mul_left 4 h1
        _ = 4 * c * ((encP p).length + 1) ^ d := by ring
    have h4b : 4 ≤ 4 * ((encP p).length + 1) ^ d := by omega
    have hsum : (4 * c + 4) * ((encP p).length + 1) ^ d =
        4 * c * ((encP p).length + 1) ^ d + 4 * ((encP p).length + 1) ^ d := by ring
    omega
  have hstep' : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × (List Bool × List Bool)) × ℕ =>
        bipRelaxStep q.1.1.1 q.1.1.2 q.1.2)
      (encPair (encPair encGS (encPair encBits encBits)) encUnary)
      (encPair encBits encBits) :=
    computableInPolyTime_bipRelaxStep.comp (fst _ _)
  have hstates : ∀ (p : (AdjGraph × List Bool) × ℕ) (i : ℕ),
      i ≤ (List.range (2 * p.1.1.n)).length →
      (encPair encBits encBits (((List.range (2 * p.1.1.n)).take i).foldl
        (fun st (_ : ℕ) => bipRelaxStep p.1.1 p.1.2 st)
        (setBit (List.replicate p.1.1.n false) p.2 true, List.replicate p.1.1.n false))).length ≤
        4 * p.1.1.n + 4 := by
    intro p i _
    have hfold_len : ∀ l : List ℕ,
        (l.foldl (fun st (_ : ℕ) => bipRelaxStep p.1.1 p.1.2 st)
          (setBit (List.replicate p.1.1.n false) p.2 true,
            List.replicate p.1.1.n false)).1.length = p.1.1.n ∧
        (l.foldl (fun st (_ : ℕ) => bipRelaxStep p.1.1 p.1.2 st)
          (setBit (List.replicate p.1.1.n false) p.2 true,
            List.replicate p.1.1.n false)).2.length = p.1.1.n := by
      intro l; induction l using List.reverseRecOn with
      | nil => exact ⟨by rw [List.foldl_nil, length_setBit, List.length_replicate],
          by rw [List.foldl_nil, List.length_replicate]⟩
      | append_singleton l _ _ =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact bipRelaxStep_lengths _ _ _
    obtain ⟨h1, h2⟩ := hfold_len ((List.range (2 * p.1.1.n)).take i)
    rw [length_encPair, encBits_apply, encBits_apply, h1, h2]; omega
  have hfold := foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encGS)
    (encB := encPair encBits encBits)
    (step := fun gs st (_ : ℕ) => bipRelaxStep gs.1 gs.2 st)
    hGS (unary_range' hsteps) hinit hstep' hB hstates
  refine hfold.of_enc_eq fun p => congrArg (encPair encBits encBits) ?_
  rw [List.foldl_const, List.length_range]; rfl

private theorem computableInPolyTime_twoColorStep :
    ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ =>
        twoColorStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair AdjGraph.encAdjGraph encBits)
        (encPair (encPair encBits encBits) encBool)) encUnary)
      (encPair (encPair encBits encBits) encBool) := by
  let encGS := encPair AdjGraph.encAdjGraph encBits
  let encSt := encPair (encPair encBits encBits) encBool
  let encQ := encPair (encPair encGS encSt) encUnary
  have hGS : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ => q.1.1)
      encQ encGS := (fst _ _).comp (fst _ _)
  have hG : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ => q.1.1.1)
      encQ AdjGraph.encAdjGraph := (fst _ _).comp hGS
  have hS : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ => q.1.1.2)
      encQ encBits := (snd _ _).comp hGS
  have hSt : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ => q.1.2)
      encQ encSt := (snd _ _).comp (fst _ _)
  have hVis : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ => q.1.2.1.1)
      encQ encBits := (fst _ _).comp ((fst _ _).comp hSt)
  have hDp : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ => q.1.2.1.2)
      encQ encBits := (snd _ _).comp ((fst _ _).comp hSt)
  have hOk : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ => q.1.2.2)
      encQ encBool := (snd _ _).comp hSt
  have hv : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ => q.2)
      encQ encUnary := snd _ _
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hcond : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ =>
        !q.1.2.2 || !q.1.1.2.getD q.2 false || q.1.2.1.1.getD q.2 false) encQ encBool :=
    (bool_or' (bool_or' (bool_not.comp hOk) (bool_not.comp (bitsGetDWithInput hS hv false)))
      (bitsGetDWithInput hVis hv false)).of_enc_eq fun _ => rfl
  have hcomp := computableInPolyTime_bipComponent.comp (hGS.prod hv)
  have hc0 : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ =>
        (bipComponent q.1.1.1 q.1.1.2 q.2).1) encQ encBits := (fst _ _).comp hcomp
  have hc1 : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ =>
        (bipComponent q.1.1.1 q.1.1.2 q.2).2) encQ encBits := (snd _ _).comp hcomp
  have ha0 := computableInPolyTime_bitWeight.comp hc0
  have ha1 := computableInPolyTime_bitWeight.comp hc1
  have hvis' : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ =>
        (List.range q.1.1.1.n).map fun u =>
          q.1.2.1.1.getD u false || (bipComponent q.1.1.1 q.1.1.2 q.2).1.getD u false ||
            (bipComponent q.1.1.1 q.1.1.2 q.2).2.getD u false) encQ encBits :=
    mapToBitsWithInput (unary_range' hn)
      ((bool_or' (bool_or'
        (bitsGetDWithInput (hVis.comp (fst encQ encUnary)) (snd encQ encUnary) false)
        (bitsGetDWithInput (hc0.comp (fst encQ encUnary)) (snd encQ encUnary) false))
        (bitsGetDWithInput (hc1.comp (fst encQ encUnary)) (snd encQ encUnary) false)).of_enc_eq
          fun _ => rfl)
  have hdp' : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ =>
        (List.range (q.1.1.1.n + 1)).map fun s =>
          (decide (bitWeight (bipComponent q.1.1.1 q.1.1.2 q.2).1 ≤ s) &&
            q.1.2.1.2.getD (s - bitWeight (bipComponent q.1.1.1 q.1.1.2 q.2).1) false) ||
          (decide (bitWeight (bipComponent q.1.1.1 q.1.1.2 q.2).2 ≤ s) &&
            q.1.2.1.2.getD (s - bitWeight (bipComponent q.1.1.1 q.1.1.2 q.2).2) false))
      encQ encBits := by
    let encS := encPair encQ encUnary
    have ha0s := ha0.comp (fst encQ encUnary)
    have ha1s := ha1.comp (fst encQ encUnary)
    have hDps := hDp.comp (fst encQ encUnary)
    have hss : ComputableInPolyTime
        (fun p : (((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ) × ℕ => p.2)
        encS encUnary := snd _ _
    have hbit : ComputableInPolyTime
        (fun p : (((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ) × ℕ =>
          (decide (bitWeight (bipComponent p.1.1.1.1 p.1.1.1.2 p.1.2).1 ≤ p.2) &&
            p.1.1.2.1.2.getD (p.2 - bitWeight (bipComponent p.1.1.1.1 p.1.1.1.2 p.1.2).1) false) ||
          (decide (bitWeight (bipComponent p.1.1.1.1 p.1.1.1.2 p.1.2).2 ≤ p.2) &&
            p.1.1.2.1.2.getD (p.2 - bitWeight (bipComponent p.1.1.1.1 p.1.1.1.2 p.1.2).2) false))
        encS encBool :=
      (bool_or'
        (bool_and' (unary_le' ha0s hss) (bitsGetDWithInput hDps (unary_sub' hss ha0s) false))
        (bool_and' (unary_le' ha1s hss) (bitsGetDWithInput hDps (unary_sub' hss ha1s) false))
      ).of_enc_eq fun _ => rfl
    exact mapToBitsWithInput (unary_range' (unary_add' hn (const 1))) hbit
  have hclash : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ =>
        (List.range q.1.1.1.n).any fun u =>
          (bipComponent q.1.1.1 q.1.1.2 q.2).1.getD u false &&
            (bipComponent q.1.1.1 q.1.1.2 q.2).2.getD u false) encQ encBool :=
    anyWithInput (unary_range' hn)
      ((bool_and'
        (bitsGetDWithInput (hc0.comp (fst encQ encUnary)) (snd encQ encUnary) false)
        (bitsGetDWithInput (hc1.comp (fst encQ encUnary)) (snd encQ encUnary) false)).of_enc_eq
          fun _ => rfl)
  have hok' : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × ((List Bool × List Bool) × Bool)) × ℕ =>
        q.1.2.2 && !((List.range q.1.1.1.n).any fun u =>
          (bipComponent q.1.1.1 q.1.1.2 q.2).1.getD u false &&
            (bipComponent q.1.1.1 q.1.1.2 q.2).2.getD u false)) encQ encBool :=
    (bool_and' hOk (bool_not.comp hclash)).of_enc_eq fun _ => rfl
  exact (hcond.ite' hSt ((hvis'.prod hdp').prod hok')).of_enc_eq fun _ => rfl

/-- `twoColorableExactSizes` is polynomial-time computable on a multi-tape Turing machine. -/
theorem computableInPolyTime_twoColorableExactSizes :
    ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) =>
        twoColorableExactSizes p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair AdjGraph.encAdjGraph encBits) (encPair encUnary encUnary)) encBool := by
  let encGS := encPair AdjGraph.encAdjGraph encBits
  let encSt := encPair (encPair encBits encBits) encBool
  let encP := encPair encGS (encPair encUnary encUnary)
  have hGS : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) => p.1) encP encGS :=
    fst _ _
  have hG : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) => p.1.1)
      encP AdjGraph.encAdjGraph := (fst _ _).comp hGS
  have hS : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) => p.1.2)
      encP encBits := (snd _ _).comp hGS
  have ht1 : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) => p.2.1)
      encP encUnary := (fst _ _).comp (snd _ _)
  have ht2 : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) => p.2.2)
      encP encUnary := (snd _ _).comp (snd _ _)
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hSproj : ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) =>
        (List.range p.1.1.n).map fun u => p.1.2.getD u false) encP encBits :=
    mapToBitsWithInput (unary_range' hn)
      (bitsGetDWithInput (hS.comp (fst encP encUnary)) (snd encP encUnary) false)
  have hcardEq : ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) =>
        decide (bitWeight ((List.range p.1.1.n).map fun u => p.1.2.getD u false) =
          p.2.1 + p.2.2)) encP encBool :=
    (unary_beq (computableInPolyTime_bitWeight.comp hSproj) (unary_add' ht1 ht2)).of_enc_eq
      fun p => by
        dsimp only [Function.comp_apply]
        exact congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have hinitVis : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) =>
      List.replicate p.1.1.n false) encP encBits := (bitsReplicate false).comp hn
  have hinitDp : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) =>
      [true] ++ List.replicate p.1.1.n false) encP encBits :=
    bitsAppend (const [true]) hinitVis
  have hinit : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) =>
      ((List.replicate p.1.1.n false, [true] ++ List.replicate p.1.1.n false), true))
      encP encSt := (hinitVis.prod hinitDp).prod (const true)
  have hB : PolyBounded (fun p => (encP p).length) (fun p => 8 * p.1.1.n + 16) := by
    have h2 : PolyBounded (fun p => (encP p).length) (fun p => p.1.1.n) := by
      simpa [encUnary_apply] using hn.polyBounded_length
    obtain ⟨c, d, hcd⟩ := h2.exists_le
    refine ⟨fun m => (8 * c + 16) * (m + 1) ^ d, by fun_prop, fun p => ?_⟩
    have h1 := hcd p
    have hpow : 1 ≤ ((encP p).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have hstates : ∀ (p : (AdjGraph × List Bool) × (ℕ × ℕ)) (i : ℕ),
      i ≤ (List.range p.1.1.n).length →
      (encSt (((List.range p.1.1.n).take i).foldl (twoColorStep p.1.1 p.1.2)
        ((List.replicate p.1.1.n false, [true] ++ List.replicate p.1.1.n false), true))).length ≤
        8 * p.1.1.n + 16 := by
    intro p i _
    have hstep_len : ∀ st v, st.1.1.length = p.1.1.n → st.1.2.length = p.1.1.n + 1 →
        (twoColorStep p.1.1 p.1.2 st v).1.1.length = p.1.1.n ∧
        (twoColorStep p.1.1 p.1.2 st v).1.2.length = p.1.1.n + 1 := by
      intro st v h1 h2; dsimp only [twoColorStep]; split_ifs
      · exact ⟨h1, h2⟩
      · simp
    have hfold_len : ∀ l : List ℕ,
        (l.foldl (twoColorStep p.1.1 p.1.2)
          ((List.replicate p.1.1.n false, [true] ++ List.replicate p.1.1.n false), true)).1.1.length
          = p.1.1.n ∧
        (l.foldl (twoColorStep p.1.1 p.1.2)
          ((List.replicate p.1.1.n false, [true] ++ List.replicate p.1.1.n false), true)).1.2.length
          = p.1.1.n + 1 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l a ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact hstep_len _ a ih.1 ih.2
    obtain ⟨h1, h2⟩ := hfold_len ((List.range p.1.1.n).take i)
    dsimp only [encSt]
    rw [length_encPair, length_encPair, encBits_apply, encBits_apply, encBool_apply,
      List.length_singleton, h1, h2]
    omega
  have hfold : ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) =>
        (List.range p.1.1.n).foldl (twoColorStep p.1.1 p.1.2)
          ((List.replicate p.1.1.n false, [true] ++ List.replicate p.1.1.n false), true))
      encP encSt :=
    foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encGS) (encB := encSt)
      (step := fun gs st v => twoColorStep gs.1 gs.2 st v)
      hGS (unary_range' hn) hinit computableInPolyTime_twoColorStep hB hstates
  have hres : ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × (ℕ × ℕ) =>
        ((List.range p.1.1.n).foldl (twoColorStep p.1.1 p.1.2)
          ((List.replicate p.1.1.n false, [true] ++ List.replicate p.1.1.n false), true)).2 &&
        ((List.range p.1.1.n).foldl (twoColorStep p.1.1 p.1.2)
          ((List.replicate p.1.1.n false, [true] ++ List.replicate p.1.1.n false), true)).1.2.getD
          p.2.1 false) encP encBool :=
    (bool_and' ((snd _ _).comp hfold)
      (bitsGetDWithInput ((snd _ _).comp ((fst _ _).comp hfold)) ht1 false)).of_enc_eq fun _ => rfl
  exact (hcardEq.ite' hres (const false)).of_enc_eq fun _ =>
    congrArg encBool (by dsimp only [twoColorableExactSizes])

end Papers.arxiv_2607_27159
