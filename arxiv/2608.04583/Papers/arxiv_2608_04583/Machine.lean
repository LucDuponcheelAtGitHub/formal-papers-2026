module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import Papers.arxiv_2608_04583.Algorithm
public import Papers.arxiv_2608_04583.Complexity
public import Papers.arxiv_2608_04583.Reductions

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Turing Machine Subroutines and Explicit-Stack Operational Machine for `SR-GED`

This module provides two formal computational layers linking `SR-GED` (`Algorithm.lean`) and its
recurrence cost bounds (`Complexity.lean`, `main.tex:525-577, 647-650`) to concrete machine
models:

1. **Polynomial-Time Multi-Tape Turing Machine Subroutines (`ComputableInPolyTime`)**:
   Every polynomial-time step inside a recursive call of Algorithm 1 (`main.tex:542-550`) is
   certified in deterministic polynomial time on a multi-tape Turing machine:
   - `rawEvalEdgeCost` and `rawAdaptedNodeCost` (computing `c_V^ψ` in `O(|S| · n^2) ≤ O(n^3)`
     arithmetic operations, `main.tex:330, 548`),
   - `rawCutInsertCost` (computing `c_δ^+(W₁)`, `main.tex:453, 550`),
   - `rawIsSeparatorPartition` (verifying `IsSeparatorPartition`, `main.tex:249-255, 544-546`).
2. **Explicit-Stack Operational Machine (`SrGedMachine`)**:
   An iterative small-step call-stack state machine (`srGedStep`, `srGedRun`) executing `SR-GED`
   without Lean recursion, tracking exact step counts and active stack-frame memory (`O(n_i^2)`
   per frame), proved to:
   - halt with output equal to `srGedFin` (hence `ged`),
   - execute in exact step count `srGedTime` (hence `O*((4 + ε)^n)`),
   - use peak stack memory `srGedSpace` (hence `O(n^3)` generally and `O(n^2 log n)` when
     balanced).
-/

public section

namespace Papers.arxiv_2608_04583

open scoped NNReal BigOperators
open Turing.MultiTapeTM

/-! ### 1. Polynomial-Time Turing Machine Certificates for `SR-GED` Subroutines -/

section PolyTimeSubroutines

attribute [local fun_prop] encRawGedInput_adjG_polyTime encRawGedInput_adjH_polyTime
  encRawGedInput_cV_polyTime encRawGedInput_subCost_polyTime
  encRawGedInput_delCost_polyTime encRawGedInput_insCost_polyTime encRawGedInput_mk_polyTime

/-- Raw input for evaluating partial node-map costs `c(ψ)` and adapted node edit costs `c_V^ψ`:
a GED instance `ged`, the separator vertex indices `sepVerts`, and their images `mapImg`. -/
@[ext]
structure RawPartialMapInput where
  /-- Underlying GED instance. -/
  ged : RawGedInput
  /-- Ordered list of separator vertices `v' ∈ S`. -/
  sepVerts : List ℕ
  /-- Corresponding target images `ψ(v')` in `H`. -/
  mapImg : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Multi-tape binary encoding of `RawPartialMapInput`. -/
enc_structure encRawPartialMapInput : RawPartialMapInput where
  ged : encRawGedInput,
  sepVerts : (encList encUnary),
  mapImg : (encList encUnary)

attribute [local fun_prop] encRawPartialMapInput_ged_polyTime
  encRawPartialMapInput_sepVerts_polyTime encRawPartialMapInput_mapImg_polyTime
  encRawPartialMapInput_mk_polyTime

/-- Raw input for computing the cut insertion cost `c_δ^+(W₁)`. -/
@[ext]
structure RawCutInput where
  /-- Underlying GED instance. -/
  ged : RawGedInput
  /-- Indicator mask of `W₁ ⊆ V(H)`. -/
  w1Mask : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Multi-tape binary encoding of `RawCutInput`. -/
enc_structure encRawCutInput : RawCutInput where
  ged : encRawGedInput,
  w1Mask : (encList encBool)

attribute [local fun_prop] encRawCutInput_ged_polyTime encRawCutInput_w1Mask_polyTime
  encRawCutInput_mk_polyTime

/-- Raw input for verifying a candidate separator partition `(S, V₁, V₂)` (`0 = S`, `1 = V₁`,
`2 = V₂`). -/
@[ext]
structure RawSeparatorCheckInput where
  /-- Adjacency matrix of `G`. -/
  adjG : List (List Bool)
  /-- Vertex partition labels (`0` for `S`, `1` for `V₁`, `2` for `V₂`). -/
  part : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Multi-tape binary encoding of `RawSeparatorCheckInput`. -/
enc_structure encRawSeparatorCheckInput : RawSeparatorCheckInput where
  adjG : (encList (encList encBool)),
  part : (encList encNat)

attribute [local fun_prop] encRawSeparatorCheckInput_adjG_polyTime
  encRawSeparatorCheckInput_part_polyTime encRawSeparatorCheckInput_mk_polyTime

/-- Evaluate `c_E({u₁, u₂}, {w₁, w₂})` directly from raw adjacency and cost tables
(`main.tex:200-206`). -/
@[expose] def rawEvalEdgeCost (g : RawGedInput) (u₁ u₂ w₁ w₂ : ℕ) : ℕ :=
  if adjGet g.adjG u₁ u₂ then
    if adjGet g.adjH w₁ w₂ then mat4Get g.subCost u₁ u₂ w₁ w₂
    else matGet g.delCost u₁ u₂
  else
    if adjGet g.adjH w₁ w₂ then matGet g.insCost w₁ w₂
    else 0

/-- Compute the `n × n` adapted node edit cost matrix `c_V^ψ(v, w)` (`def:anec`, `main.tex:330`),
summing over `|S|` separator vertices for each `(v, w)` (`O(|S| · n^2) ≤ O(n^3)`). -/
@[expose] def rawAdaptedNodeCost (p : RawPartialMapInput) : List (List ℕ) :=
  let n := p.ged.adjG.length
  let k := p.sepVerts.length
  (List.range n).map fun v ↦ (List.range n).map fun w ↦
    matGet p.ged.cV v w +
      ((List.range k).map fun idx ↦
        rawEvalEdgeCost p.ged (p.sepVerts.getD idx 0) v (p.mapImg.getD idx 0) w).sum

/-- Compute the cut insertion cost `c_δ^+(W₁)` (`main.tex:453`). -/
@[expose] def rawCutInsertCost (c : RawCutInput) : ℕ :=
  let n := c.ged.adjH.length
  ((List.range n).map fun w₁ ↦
    ((List.range n).map fun w₂ ↦
      if c.w1Mask.getD w₁ false && !(c.w1Mask.getD w₂ false) && adjGet c.ged.adjH w₁ w₂ then
        matGet c.ged.insCost w₁ w₂
      else 0).sum).sum

/-- Verify that a vertex labeling `part` (`1` vs `2`) has no crossing edges in `G`
(`IsSeparatorPartition`, `main.tex:249-255, 545-546`). -/
@[expose] def rawIsSeparatorPartition (s : RawSeparatorCheckInput) : Bool :=
  let n := s.adjG.length
  (List.range n).all fun u ↦ (List.range n).all fun v ↦
    !(decide (s.part.getD u 0 = 1) && decide (s.part.getD v 0 = 2) &&
      (adjGet s.adjG u v || adjGet s.adjG v u))

open ComputableInPolyTime

@[local fun_prop]
private lemma matGet_polyTime' {α : Type} {enc : α ↪ List Bool}
    {hm_tp : α → List (List ℕ)} {hi hj : α → ℕ}
    (hm : ComputableInPolyTime hm_tp enc (encList (encList encNat)))
    (hhi : ComputableInPolyTime hi enc encUnary)
    (hhj : ComputableInPolyTime hj enc encUnary) :
    ComputableInPolyTime (fun x ↦ matGet (hm_tp x) (hi x) (hj x)) enc encNat := by
  have heq : (fun x ↦ matGet (hm_tp x) (hi x) (hj x)) =
      fun x ↦ ((hm_tp x).getD (hi x) []).getD (hj x) 0 :=
    funext fun x ↦ matGet_eq _ _ _
  rw [heq]
  fun_prop

@[local fun_prop]
private lemma adjGet_polyTime' {α : Type} {enc : α ↪ List Bool}
    {hm_tp : α → List (List Bool)} {hi hj : α → ℕ}
    (hm : ComputableInPolyTime hm_tp enc (encList (encList encBool)))
    (hhi : ComputableInPolyTime hi enc encUnary)
    (hhj : ComputableInPolyTime hj enc encUnary) :
    ComputableInPolyTime (fun x ↦ adjGet (hm_tp x) (hi x) (hj x)) enc encBool := by
  have heq : (fun x ↦ adjGet (hm_tp x) (hi x) (hj x)) =
      fun x ↦ ((hm_tp x).getD (hi x) []).getD (hj x) false :=
    funext fun x ↦ adjGet_eq _ _ _
  rw [heq]
  fun_prop

@[local fun_prop]
private lemma mat4Get_polyTime' {α : Type} {enc : α ↪ List Bool}
    {hm_tp : α → List (List (List (List ℕ)))} {ha hb hc hd : α → ℕ}
    (hm : ComputableInPolyTime hm_tp enc (encList (encList (encList (encList encNat)))))
    (hha : ComputableInPolyTime ha enc encUnary)
    (hhb : ComputableInPolyTime hb enc encUnary)
    (hhc : ComputableInPolyTime hc enc encUnary)
    (hhd : ComputableInPolyTime hd enc encUnary) :
    ComputableInPolyTime (fun x ↦ mat4Get (hm_tp x) (ha x) (hb x) (hc x) (hd x)) enc encNat := by
  have heq : (fun x ↦ mat4Get (hm_tp x) (ha x) (hb x) (hc x) (hd x)) =
      fun x ↦ ((((hm_tp x).getD (ha x) []).getD (hb x) []).getD (hc x) []).getD (hd x) 0 :=
    funext fun x ↦ mat4Get_eq _ _ _ _ _
  rw [heq]
  fun_prop

@[local fun_prop]
private lemma rawEvalEdgeCost_polyTime {α : Type} {enc : α ↪ List Bool}
    {fg : α → RawGedInput} {fa fb fc fd : α → ℕ}
    (hg : ComputableInPolyTime fg enc encRawGedInput)
    (ha : ComputableInPolyTime fa enc encUnary)
    (hb : ComputableInPolyTime fb enc encUnary)
    (hc : ComputableInPolyTime fc enc encUnary)
    (hd : ComputableInPolyTime fd enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ rawEvalEdgeCost (fg x) (fa x) (fb x) (fc x) (fd x)) enc encNat := by
  unfold rawEvalEdgeCost
  polytime

@[local fun_prop]
private lemma listGetDUnary_polyTime {α : Type} {enc : α ↪ List Bool}
    {fl : α → List ℕ} {fi : α → ℕ}
    (hl : ComputableInPolyTime fl enc (encList encUnary))
    (hi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun x ↦ (fl x).getD (fi x) 0) enc encUnary :=
  ComputableInPolyTime.listGetDWithInput hl hi 0

@[local fun_prop]
private lemma partGetEq_polyTime {α : Type} {enc : α ↪ List Bool}
    {fl : α → List ℕ} {fi : α → ℕ} (k : ℕ)
    (hl : ComputableInPolyTime fl enc (encList encNat))
    (hi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun x ↦ decide ((fl x).getD (fi x) 0 = k)) enc encBool :=
  ComputableInPolyTime.decide_eq' (ComputableInPolyTime.listGetDWithInput hl hi 0)
    (ComputableInPolyTime.const k)

/-- **Polynomial-Time Adapted Node Edit Cost Matrix (`main.tex:330, 548`)**:
`rawAdaptedNodeCost` is computable in deterministic polynomial time on a multi-tape TM. -/
theorem rawAdaptedNodeCost_computableInPolyTime :
    ComputableInPolyTime rawAdaptedNodeCost encRawPartialMapInput (encList (encList encNat)) := by
  unfold rawAdaptedNodeCost
  have hinner : ComputableInPolyTime
      (fun q : ((RawPartialMapInput × ℕ) × ℕ) × ℕ ↦
        rawEvalEdgeCost q.1.1.1.ged (q.1.1.1.sepVerts.getD q.2 0) q.1.1.2
          (q.1.1.1.mapImg.getD q.2 0) q.1.2)
      (encPair (encPair (encPair encRawPartialMapInput encUnary) encUnary) encUnary) encNat := by
    fun_prop
  have hsum : ComputableInPolyTime
      (fun q : (RawPartialMapInput × ℕ) × ℕ ↦
        ((List.range q.1.1.sepVerts.length).map fun idx ↦
          rawEvalEdgeCost q.1.1.ged (q.1.1.sepVerts.getD idx 0) q.1.2
            (q.1.1.mapImg.getD idx 0) q.2).sum)
      (encPair (encPair encRawPartialMapInput encUnary) encUnary) encNat := by
    exact ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (by fun_prop)) hinner)
  polytime

/-- `FinTM2` polynomial-time certificate for `rawAdaptedNodeCost`. -/
theorem rawAdaptedNodeCost_finTM2_computableInPolyTime :
    _root_.Computability.ComputableInPolyTime
      encRawPartialMapInput (encList (encList encNat)) rawAdaptedNodeCost :=
  PaperLib.Computability.computableInPolyTime_of_multiTape
    rawAdaptedNodeCost_computableInPolyTime

/-- **Polynomial-Time Cut Insertion Cost (`main.tex:453, 550`)**:
`rawCutInsertCost` is computable in deterministic polynomial time on a multi-tape TM. -/
theorem rawCutInsertCost_computableInPolyTime :
    ComputableInPolyTime rawCutInsertCost encRawCutInput encNat := by
  unfold rawCutInsertCost
  polytime

/-- **Polynomial-Time Separator Partition Checker (`main.tex:249-255, 544-546`)**:
`rawIsSeparatorPartition` is computable in deterministic polynomial time on a multi-tape TM. -/
theorem rawIsSeparatorPartition_computableInPolyTime :
    ComputableInPolyTime rawIsSeparatorPartition encRawSeparatorCheckInput encBool := by
  unfold rawIsSeparatorPartition
  have hcell : ComputableInPolyTime
      (fun q : (RawSeparatorCheckInput × ℕ) × ℕ ↦
        !(decide (q.1.1.part.getD q.1.2 0 = 1) && decide (q.1.1.part.getD q.2 0 = 2) &&
          (adjGet q.1.1.adjG q.1.2 q.2 || adjGet q.1.1.adjG q.2 q.1.2)))
      (encPair (encPair encRawSeparatorCheckInput encUnary) encUnary) encBool := by
    fun_prop
  polytime

end PolyTimeSubroutines

/-! ### 2. Explicit-Stack Iterative Operational Machine for `SR-GED` -/

section StackMachine

/-- Deterministic enumeration of all elements of a finite type `α` as a list of length
`Fintype.card α`. -/
private noncomputable def enumFintype (α : Type*) [Fintype α] : List α :=
  List.ofFn (Fintype.equivFin α).symm

private lemma list_foldl_max_eq_max_zero (l : List ℕ) (a : ℕ) :
    l.foldl max a = max a (l.foldl max 0) := by
  induction l generalizing a with
  | nil => simp
  | cons z zs ihz =>
    simp only [List.foldl_cons]
    rw [ihz (max a z), ihz (max 0 z), max_assoc]
    simp

private lemma list_foldl_map_max_eq {α : Type*} [DecidableEq α]
    (f : α → ℕ) (l : List α) (a : ℕ) :
    (l.map f).foldl max a = max a (l.toFinset.sup f) := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ihy =>
    simp only [List.map_cons, List.foldl_cons, List.toFinset_cons, Finset.sup_insert]
    rw [ihy (max a (f y))]
    change max (max a (f y)) (ys.toFinset.sup f) = max a (f y ⊔ ys.toFinset.sup f)
    omega

private lemma list_foldl_max_eq_sup {α : Type*} [Fintype α]
    (f : α → ℕ) (l : List α) (hmem : ∀ x, x ∈ l) :
    (l.map f).foldl max 0 = Finset.univ.sup f := by
  classical
  rw [list_foldl_map_max_eq f l 0]
  have huniv : l.toFinset = Finset.univ := by ext x; simp [hmem x]
  rw [huniv]
  exact Nat.zero_max _

private lemma foldl_min_le_mem {α : Type*} (f : α → ℝ≥0) (l : List α) (a : ℝ≥0) :
    l.foldl (fun acc x ↦ min acc (f x)) a ≤ a ∧
      ∀ x ∈ l, l.foldl (fun acc x ↦ min acc (f x)) a ≤ f x := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (min a (f y))
    refine ⟨h1.trans (min_le_left _ _), ?_⟩
    rintro x (rfl | hx)
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hx

private lemma foldl_min_eq_mem {α : Type*} (f : α → ℝ≥0) (l : List α) (a : ℝ≥0) :
    l.foldl (fun acc x ↦ min acc (f x)) a = a ∨
      ∃ x ∈ l, l.foldl (fun acc x ↦ min acc (f x)) a = f x := by
  induction l generalizing a with
  | nil => left; rfl
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (min a (f y)) with h | ⟨x, hx, hEq⟩
    · rw [h]
      rcases min_choice a (f y) with hmin | hmin
      · left; exact hmin
      · right; exact ⟨y, Or.inl rfl, hmin⟩
    · right; exact ⟨x, Or.inr hx, hEq⟩

private def optUpdateMin (acc : Option ℝ≥0) (x : ℝ≥0) : Option ℝ≥0 :=
  match acc with
  | none => some x
  | some a => some (min a x)

private def foldlMinOpt {α : Type*} (f : α → ℝ≥0) : Option ℝ≥0 → List α → ℝ≥0
  | none, [] => 0
  | none, x :: xs => xs.foldl (fun acc y ↦ min acc (f y)) (f x)
  | some a, l => l.foldl (fun acc y ↦ min acc (f y)) a

private lemma foldlMinOpt_cons {α : Type*} (f : α → ℝ≥0) (acc : Option ℝ≥0) (x : α)
    (xs : List α) :
    foldlMinOpt f acc (x :: xs) = foldlMinOpt f (optUpdateMin acc (f x)) xs := by
  cases acc <;> rfl

private lemma foldl_min_enumFintype {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ≥0) :
    foldlMinOpt f none (enumFintype α) = ⨅ x : α, f x := by
  have hmem : ∀ x : α, x ∈ enumFintype α := fun x ↦ by
    rw [enumFintype, List.mem_ofFn]
    exact ⟨Fintype.equivFin α x, (Fintype.equivFin α).symm_apply_apply x⟩
  rcases hlist : enumFintype α with _ | ⟨x₀, xs⟩
  · exfalso
    obtain ⟨x⟩ := ‹Nonempty α›
    have := hmem x
    rw [hlist] at this
    simp at this
  · dsimp only [foldlMinOpt]
    apply le_antisymm
    · refine le_ciInf fun y ↦ ?_
      have hy : y = x₀ ∨ y ∈ xs := by simpa [hlist] using hmem y
      rcases hy with rfl | hy
      · exact (foldl_min_le_mem f xs (f y)).1
      · exact (foldl_min_le_mem f xs (f x₀)).2 y hy
    · rcases foldl_min_eq_mem f xs (f x₀) with h | ⟨y, _, h⟩
      · rw [h]; exact ciInf_le (OrderBot.bddBelow _) x₀
      · rw [h]; exact ciInf_le (OrderBot.bddBelow _) y

/-- Saved parent-frame continuation on the explicit call stack of the iterative `SR-GED` machine. -/
inductive SrGedCont (strat : SeparatorStrategy) where
  | afterFirst (n : ℕ) (G H : SimpleGraph (Fin n)) (cV : Fin n → Fin n → ℝ≥0)
      (cE : EdgeEditCost G H) (hn : strat.threshold < n)
      (ψ : ↑(strat.choose G hn).S ↪ Fin n)
      (W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ (Set.range ψ)ᶜ ∧
        W₁.card = (strat.choose G hn).V₁.ncard})
      (w1s : List {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ (Set.range ψ)ᶜ ∧
        W₁.card = (strat.choose G hn).V₁.ncard})
      (accInner : Option ℝ≥0)
      (ψs : List (↑(strat.choose G hn).S ↪ Fin n))
      (accOuter : Option ℝ≥0)
      (cPsi cCut : ℝ≥0)
  | afterSecond (n : ℕ) (G H : SimpleGraph (Fin n)) (cV : Fin n → Fin n → ℝ≥0)
      (cE : EdgeEditCost G H) (hn : strat.threshold < n)
      (ψ : ↑(strat.choose G hn).S ↪ Fin n)
      (w1s : List {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ (Set.range ψ)ᶜ ∧
        W₁.card = (strat.choose G hn).V₁.ncard})
      (accInner : Option ℝ≥0)
      (ψs : List (↑(strat.choose G hn).S ↪ Fin n))
      (accOuter : Option ℝ≥0)
      (cPsi cCut c₁ : ℝ≥0)

/-- Active execution mode of the explicit-stack `SR-GED` machine. -/
inductive SrGedMode (strat : SeparatorStrategy) where
  | call (n : ℕ) (G H : SimpleGraph (Fin n)) (cV : Fin n → Fin n → ℝ≥0) (cE : EdgeEditCost G H)
  | outerLoop (n : ℕ) (G H : SimpleGraph (Fin n)) (cV : Fin n → Fin n → ℝ≥0)
      (cE : EdgeEditCost G H) (hn : strat.threshold < n)
      (ψs : List (↑(strat.choose G hn).S ↪ Fin n)) (accOuter : Option ℝ≥0)
  | innerLoop (n : ℕ) (G H : SimpleGraph (Fin n)) (cV : Fin n → Fin n → ℝ≥0)
      (cE : EdgeEditCost G H) (hn : strat.threshold < n)
      (ψ : ↑(strat.choose G hn).S ↪ Fin n)
      (w1s : List {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ (Set.range ψ)ᶜ ∧
        W₁.card = (strat.choose G hn).V₁.ncard})
      (accInner : Option ℝ≥0)
      (ψs : List (↑(strat.choose G hn).S ↪ Fin n)) (accOuter : Option ℝ≥0)
  | ret (val : ℝ≥0)

/-- Instantaneous machine configuration of the iterative call-stack `SR-GED` evaluator, tracking
active stack frames, current auxiliary memory, peak auxiliary memory, and total step count. -/
structure SrGedMachineState (strat : SeparatorStrategy) where
  /-- Current control mode (active frame or return value). -/
  mode : SrGedMode strat
  /-- Explicit call stack of suspended parent frames. -/
  stack : List (SrGedCont strat)
  /-- Accumulated elementary operation steps. -/
  steps : ℕ
  /-- Currently allocated stack memory (sum of active `O(n_i^2)` frames). -/
  curMem : ℕ
  /-- High-water mark of `curMem` across the execution so far. -/
  peakMem : ℕ

private def contSize {strat : SeparatorStrategy} : SrGedCont strat → ℕ
  | .afterFirst n _ _ _ _ _ _ _ _ _ _ _ _ _ => n
  | .afterSecond n _ _ _ _ _ _ _ _ _ _ _ _ _ => n


/-- Single small-step transition of the explicit-stack `SR-GED` machine (`main.tex:394-421, 542-556,
647-650`). -/
noncomputable def srGedStep (strat : SeparatorStrategy) (params : SrGedCostParams)
    (sepBound : ℕ → ℕ) (st : SrGedMachineState strat) : SrGedMachineState strat :=
  match st.mode with
  | .call n G H cV cE =>
    if hn : strat.threshold < n then
      let split := strat.choose G hn
      let _ : Fintype (split.S ↪ Fin n) := Fintype.ofFinite _
      let frameMem := params.cMem * n ^ 2
      let curMem' := st.curMem + frameMem
      ⟨.outerLoop n G H cV cE hn (enumFintype (split.S ↪ Fin n)) none,
        st.stack,
        st.steps + params.c₁ * n ^ 2 * n ^ (sepBound n),
        curMem',
        max st.peakMem curMem'⟩
    else
      ⟨.ret (ged G H cV cE),
        st.stack,
        st.steps + params.c₀,
        st.curMem,
        max st.peakMem (st.curMem + params.cMem)⟩
  | .outerLoop n G H cV cE hn [] accOuter =>
    ⟨.ret (accOuter.getD 0),
      st.stack,
      st.steps,
      st.curMem - params.cMem * n ^ 2,
      st.peakMem⟩
  | .outerLoop n G H cV cE hn (ψ :: ψs) accOuter =>
    let split := strat.choose G hn
    let Wr : Set (Fin n) := (Set.range ψ)ᶜ
    let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
        W₁.card = split.V₁.ncard} := Fintype.ofFinite _
    let w1s := enumFintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
      W₁.card = split.V₁.ncard}
    ⟨.innerLoop n G H cV cE hn ψ w1s none ψs accOuter,
      st.stack,
      st.steps + params.c₂ * n ^ 3,
      st.curMem,
      st.peakMem⟩
  | .innerLoop n G H cV cE hn _ [] accInner ψs accOuter =>
    ⟨.outerLoop n G H cV cE hn ψs (optUpdateMin accOuter (accInner.getD 0)),
      st.stack,
      st.steps,
      st.curMem,
      st.peakMem⟩
  | .innerLoop n G H cV cE hn ψ (W₁ :: w1s) accInner ψs accOuter =>
    let split := strat.choose G hn
    let n₁ := split.V₁.ncard
    let eV₁ : Fin n₁ ≃ split.V₁ := finNcardEquiv split.V₁
    let Wr : Set (Fin n) := (Set.range ψ)ᶜ
    have hW₁_card : (W₁.1 : Set (Fin n)).ncard = n₁ := by
      rw [Set.ncard_coe_finset]; exact W₁.2.2
    let eW₁ : Fin n₁ ≃ (W₁.1 : Set (Fin n)) := finOfNcardEq (W₁.1 : Set (Fin n)) hW₁_card
    let cPsi := partialInducedEditCost cV cE ψ
    let cV' := adaptedNodeEditCost cV cE ψ
    let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
    let _ : Fintype (W₁.1 : Set (Fin n)) := Fintype.ofFinite _
    let _ : Fintype W₂ := Fintype.ofFinite _
    let cCut := ∑ w₁ : (W₁.1 : Set (Fin n)), ∑ w₂ : W₂, cE.insCost s(w₁.1, w₂.1)
    let frame := SrGedCont.afterFirst n G H cV cE hn ψ W₁ w1s accInner ψs accOuter cPsi cCut
    ⟨.call n₁ (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1))
        (fun i j ↦ cV' (eV₁ i).1 (eW₁ j).1)
        (cE.comap (fun i ↦ (eV₁ i).1) (fun i ↦ (eW₁ i).1)),
      frame :: st.stack,
      st.steps + params.c₃ * n ^ 2,
      st.curMem,
      st.peakMem⟩
  | .ret val =>
    match st.stack with
    | [] => st
    | .afterFirst n G H cV cE hn ψ W₁ w1s accInner ψs accOuter cPsi cCut :: rest =>
      let split := strat.choose G hn
      let n₂ := split.V₂.ncard
      let eV₂ : Fin n₂ ≃ split.V₂ := finNcardEquiv split.V₂
      let Wr : Set (Fin n) := (Set.range ψ)ᶜ
      let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
      have hW₂_card : W₂.ncard = n₂ := ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2
      let eW₂ : Fin n₂ ≃ W₂ := finOfNcardEq W₂ hW₂_card
      let cV' := adaptedNodeEditCost cV cE ψ
      let frame := SrGedCont.afterSecond n G H cV cE hn ψ w1s accInner ψs accOuter cPsi cCut val
      ⟨.call n₂ (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1))
          (fun i j ↦ cV' (eV₂ i).1 (eW₂ j).1)
          (cE.comap (fun i ↦ (eV₂ i).1) (fun i ↦ (eW₂ i).1)),
        frame :: rest,
        st.steps,
        st.curMem,
        st.peakMem⟩
    | .afterSecond n G H cV cE hn ψ w1s accInner ψs accOuter cPsi cCut c₁ :: rest =>
      let c := cPsi + c₁ + val + cCut
      ⟨.innerLoop n G H cV cE hn ψ w1s (optUpdateMin accInner c) ψs accOuter,
        rest,
        st.steps,
        st.curMem,
        st.peakMem⟩

/-- Initial machine configuration for executing `SR-GED` on `(n, G, H, cV, cE)`. -/
noncomputable def srGedInitState (strat : SeparatorStrategy) (n : ℕ) (G H : SimpleGraph (Fin n))
    (cV : Fin n → Fin n → ℝ≥0) (cE : EdgeEditCost G H) : SrGedMachineState strat :=
  ⟨.call n G H cV cE, [], 0, 0, 0⟩

/-- Execute `t` transitions of the explicit-stack `SR-GED` machine. -/
noncomputable def srGedRun (strat : SeparatorStrategy) (params : SrGedCostParams)
    (sepBound : ℕ → ℕ) (t : ℕ) (st : SrGedMachineState strat) : SrGedMachineState strat :=
  (srGedStep strat params sepBound)^[t] st

private lemma srGedRun_add (strat : SeparatorStrategy) (params : SrGedCostParams)
    (sepBound : ℕ → ℕ) (t₁ t₂ : ℕ) (st : SrGedMachineState strat) :
    srGedRun strat params sepBound (t₁ + t₂) st =
      srGedRun strat params sepBound t₂ (srGedRun strat params sepBound t₁ st) := by
  simp only [srGedRun, Nat.add_comm t₁ t₂, Function.iterate_add_apply]

private lemma nonempty_sep_emb {n : ℕ} (S : Set (Fin n)) : Nonempty (S ↪ Fin n) :=
  ⟨⟨Subtype.val, Subtype.val_injective⟩⟩

private lemma nonempty_bipartition {n : ℕ} {G : SimpleGraph (Fin n)}
    (split : NonemptySeparatorSplit G) (ψ : split.S ↪ Fin n) :
    Nonempty {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ (Set.range ψ)ᶜ ∧
      W₁.card = split.V₁.ncard} := by
  classical
  let Wr : Set (Fin n) := (Set.range ψ)ᶜ
  have hpart := split.isPartition
  have hr_card : (Set.range ψ).ncard = split.S.ncard := by
    rw [Set.ncard_range_of_injective ψ.injective, ← Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  have hcompl_card : Wr.ncard = split.V₁.ncard + split.V₂.ncard := by
    have hdisjW : Disjoint (Set.range ψ) Wr := disjoint_compl_right
    have hun_Wr := Set.ncard_union_eq hdisjW (Set.toFinite _) (Set.toFinite _)
    rw [Set.union_compl_self, Set.ncard_univ, Nat.card_fin] at hun_Wr
    have hdisjS : Disjoint split.S (split.V₁ ∪ split.V₂) := by
      rw [hpart.union_eq]; exact disjoint_compl_right
    have hu1 := Set.ncard_union_eq hdisjS (Set.toFinite _) (Set.toFinite _)
    have hu2 := Set.ncard_union_eq hpart.disjoint (Set.toFinite _) (Set.toFinite _)
    have hun : split.S ∪ (split.V₁ ∪ split.V₂) = Set.univ := by
      rw [hpart.union_eq]; exact Set.union_compl_self _
    rw [hun, Set.ncard_univ, Nat.card_fin] at hu1
    omega
  have hle : split.V₁.ncard ≤ (Finset.univ.filter fun x : Fin n ↦ x ∈ Wr).card := by
    rw [← Set.ncard_coe_finset]
    have hcoe :
        ((Finset.univ.filter fun x : Fin n ↦ x ∈ Wr : Finset (Fin n)) : Set (Fin n)) = Wr := by
      ext x; simp
    rw [hcoe]
    omega
  obtain ⟨W₁, hW₁sub, hW₁card⟩ := Finset.exists_subset_card_eq hle
  refine ⟨⟨W₁, ?_, hW₁card⟩⟩
  intro x hx
  exact (Finset.mem_filter.mp (hW₁sub hx)).2

/-- Helper induction over `srGedStep` showing that a single `call` on `(n, G, H, cV, cE)` from
any ambient `(stack, steps, curMem, peakMem)` halts at `ret (srGedFin ...)` with exact stack
restoration, exact `srGedTime` step increment, and exact `srGedSpace` peak memory! -/
private theorem srGedRun_call_spec (strat : SeparatorStrategy) (params : SrGedCostParams)
    (sepBound : ℕ → ℕ) :
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (cV : Fin n → Fin n → ℝ≥0) (cE : EdgeEditCost G H)
      (stk : List (SrGedCont strat)) (steps curMem peakMem : ℕ),
      ∃ t : ℕ,
        srGedRun strat params sepBound t ⟨.call n G H cV cE, stk, steps, curMem, peakMem⟩ =
          ⟨.ret (srGedFin strat n G H cV cE),
            stk,
            steps + srGedTime strat params sepBound n G H,
            curMem,
            max peakMem (curMem + srGedSpace strat params n G H)⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G H cV cE stk steps curMem peakMem
    by_cases hn : strat.threshold < n
    · let split := strat.choose G hn
      let n₁ := split.V₁.ncard
      let n₂ := split.V₂.ncard
      have hlt : n₁ < n ∧ n₂ < n := ncard_lt_of_nonemptySeparatorSplit split
      let eV₁ : Fin n₁ ≃ split.V₁ := finNcardEquiv split.V₁
      let eV₂ : Fin n₂ ≃ split.V₂ := finNcardEquiv split.V₂
      let _ : Fintype (split.S ↪ Fin n) := Fintype.ofFinite _
      let _ : Nonempty (split.S ↪ Fin n) := nonempty_sep_emb split.S
      let frameMem := params.cMem * n ^ 2
      let curMem' := curMem + frameMem
      let peak₁ := max peakMem curMem'
      let innerVal := fun (ψ : split.S ↪ Fin n)
          (W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ (Set.range ψ)ᶜ ∧
            W₁.card = n₁}) ↦
        let Wr : Set (Fin n) := (Set.range ψ)ᶜ
        let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
        let eW₁ : Fin n₁ ≃ (W₁.1 : Set (Fin n)) :=
          finOfNcardEq (W₁.1 : Set (Fin n)) (by rw [Set.ncard_coe_finset]; exact W₁.2.2)
        let eW₂ : Fin n₂ ≃ W₂ := finOfNcardEq W₂ (ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2)
        let cPsi := partialInducedEditCost cV cE ψ
        let cV' := adaptedNodeEditCost cV cE ψ
        let c₁ := srGedFin strat n₁ (G.comap (fun i ↦ (eV₁ i).1))
          (H.comap (fun i ↦ (eW₁ i).1)) (fun i j ↦ cV' (eV₁ i).1 (eW₁ j).1)
          (cE.comap (fun i ↦ (eV₁ i).1) (fun i ↦ (eW₁ i).1))
        let c₂ := srGedFin strat n₂ (G.comap (fun i ↦ (eV₂ i).1))
          (H.comap (fun i ↦ (eW₂ i).1)) (fun i j ↦ cV' (eV₂ i).1 (eW₂ j).1)
          (cE.comap (fun i ↦ (eV₂ i).1) (fun i ↦ (eW₂ i).1))
        let _ : Fintype (W₁.1 : Set (Fin n)) := Fintype.ofFinite _
        let _ : Fintype W₂ := Fintype.ofFinite _
        let cCut := ∑ w₁ : (W₁.1 : Set (Fin n)), ∑ w₂ : W₂, cE.insCost s(w₁.1, w₂.1)
        cPsi + c₁ + c₂ + cCut
      let innerTime := fun (ψ : split.S ↪ Fin n)
          (W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ (Set.range ψ)ᶜ ∧
            W₁.card = n₁}) ↦
        let Wr : Set (Fin n) := (Set.range ψ)ᶜ
        let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
        let eW₁ : Fin n₁ ≃ (W₁.1 : Set (Fin n)) :=
          finOfNcardEq (W₁.1 : Set (Fin n)) (by rw [Set.ncard_coe_finset]; exact W₁.2.2)
        let eW₂ : Fin n₂ ≃ W₂ := finOfNcardEq W₂ (ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2)
        params.c₃ * n ^ 2 +
          srGedTime strat params sepBound n₁
            (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)) +
          srGedTime strat params sepBound n₂
            (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1))
      let innerSpace := fun (ψ : split.S ↪ Fin n)
          (W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ (Set.range ψ)ᶜ ∧
            W₁.card = n₁}) ↦
        let Wr : Set (Fin n) := (Set.range ψ)ᶜ
        let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
        let eW₁ : Fin n₁ ≃ (W₁.1 : Set (Fin n)) :=
          finOfNcardEq (W₁.1 : Set (Fin n)) (by rw [Set.ncard_coe_finset]; exact W₁.2.2)
        let eW₂ : Fin n₂ ≃ W₂ := finOfNcardEq W₂ (ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2)
        max
          (srGedSpace strat params n₁
            (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)))
          (srGedSpace strat params n₂
            (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1)))
      -- Prove the innerLoop transition lemma for `ψ`, `w1s`, `accInner`, `ψs`, `accOuter`.
      have hInner : ∀ (ψ : split.S ↪ Fin n)
          (w1s : List {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ (Set.range ψ)ᶜ ∧
            W₁.card = n₁})
          (accInner : Option ℝ≥0)
          (ψs : List (split.S ↪ Fin n)) (accOuter : Option ℝ≥0)
          (s0 p0 : ℕ), curMem' ≤ p0 →
          ∃ t : ℕ,
            srGedRun strat params sepBound t
              ⟨.innerLoop n G H cV cE hn ψ w1s accInner ψs accOuter, stk, s0, curMem', p0⟩ =
              ⟨.outerLoop n G H cV cE hn ψs
                  (optUpdateMin accOuter (foldlMinOpt (innerVal ψ) accInner w1s)),
                stk,
                s0 + (w1s.map (innerTime ψ)).sum,
                curMem',
                max p0 (curMem' + (w1s.map (innerSpace ψ)).foldl max 0)⟩ := by
        intro ψ w1s
        induction w1s with
        | nil =>
          intro accInner ψs accOuter s0 p0 hp0
          refine ⟨1, ?_⟩
          have hmax : p0 = max p0 curMem' := (max_eq_left hp0).symm
          simp only [srGedRun, Function.iterate_one, srGedStep, List.map_nil, List.sum_nil,
            add_zero, List.foldl_nil, SrGedMachineState.mk.injEq, true_and]
          cases accInner <;> exact ⟨rfl, hmax⟩
        | cons W₁ w1s ihW =>
          intro accInner ψs accOuter s0 p0 hp0
          let Wr : Set (Fin n) := (Set.range ψ)ᶜ
          let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
          have hW₁_card : (W₁.1 : Set (Fin n)).ncard = n₁ := by
            rw [Set.ncard_coe_finset]; exact W₁.2.2
          have hW₂_card : W₂.ncard = n₂ := ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2
          let eW₁ : Fin n₁ ≃ (W₁.1 : Set (Fin n)) := finOfNcardEq (W₁.1 : Set (Fin n)) hW₁_card
          let eW₂ : Fin n₂ ≃ W₂ := finOfNcardEq W₂ hW₂_card
          let cPsi := partialInducedEditCost cV cE ψ
          let cV' := adaptedNodeEditCost cV cE ψ
          let _ : Fintype (W₁.1 : Set (Fin n)) := Fintype.ofFinite _
          let _ : Fintype W₂ := Fintype.ofFinite _
          let cCut := ∑ w₁ : (W₁.1 : Set (Fin n)), ∑ w₂ : W₂, cE.insCost s(w₁.1, w₂.1)
          let frame₁ := SrGedCont.afterFirst n G H cV cE hn ψ W₁ w1s accInner ψs accOuter cPsi cCut
          -- Step 1: pop `W₁` and call child 1
          have hstep1 : srGedStep strat params sepBound
              ⟨.innerLoop n G H cV cE hn ψ (W₁ :: w1s) accInner ψs accOuter,
                stk, s0, curMem', p0⟩ =
              ⟨.call n₁ (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1))
                  (fun i j ↦ cV' (eV₁ i).1 (eW₁ j).1)
                  (cE.comap (fun i ↦ (eV₁ i).1) (fun i ↦ (eW₁ i).1)),
                frame₁ :: stk, s0 + params.c₃ * n ^ 2, curMem', p0⟩ := rfl
          obtain ⟨t₁, ht₁⟩ := ih n₁ hlt.1
            (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1))
            (fun i j ↦ cV' (eV₁ i).1 (eW₁ j).1)
            (cE.comap (fun i ↦ (eV₁ i).1) (fun i ↦ (eW₁ i).1))
            (frame₁ :: stk) (s0 + params.c₃ * n ^ 2) curMem' p0
          -- Step 2: `afterFirst` pops and calls child 2
          let c₁ := srGedFin strat n₁ (G.comap (fun i ↦ (eV₁ i).1))
            (H.comap (fun i ↦ (eW₁ i).1)) (fun i j ↦ cV' (eV₁ i).1 (eW₁ j).1)
            (cE.comap (fun i ↦ (eV₁ i).1) (fun i ↦ (eW₁ i).1))
          let frame₂ := SrGedCont.afterSecond n G H cV cE hn ψ w1s accInner ψs accOuter cPsi cCut c₁
          have hstep2 : srGedStep strat params sepBound
              ⟨.ret c₁, frame₁ :: stk,
                s0 + params.c₃ * n ^ 2 + srGedTime strat params sepBound n₁
                  (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)),
                curMem',
                max p0 (curMem' + srGedSpace strat params n₁
                  (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)))⟩ =
              ⟨.call n₂ (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1))
                  (fun i j ↦ cV' (eV₂ i).1 (eW₂ j).1)
                  (cE.comap (fun i ↦ (eV₂ i).1) (fun i ↦ (eW₂ i).1)),
                frame₂ :: stk,
                s0 + params.c₃ * n ^ 2 + srGedTime strat params sepBound n₁
                  (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)),
                curMem',
                max p0 (curMem' + srGedSpace strat params n₁
                  (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)))⟩ := rfl
          obtain ⟨t₂, ht₂⟩ := ih n₂ hlt.2
            (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1))
            (fun i j ↦ cV' (eV₂ i).1 (eW₂ j).1)
            (cE.comap (fun i ↦ (eV₂ i).1) (fun i ↦ (eW₂ i).1))
            (frame₂ :: stk)
            (s0 + params.c₃ * n ^ 2 + srGedTime strat params sepBound n₁
              (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)))
            curMem'
            (max p0 (curMem' + srGedSpace strat params n₁
              (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1))))
          let c₂ := srGedFin strat n₂ (G.comap (fun i ↦ (eV₂ i).1))
            (H.comap (fun i ↦ (eW₂ i).1)) (fun i j ↦ cV' (eV₂ i).1 (eW₂ j).1)
            (cE.comap (fun i ↦ (eV₂ i).1) (fun i ↦ (eW₂ i).1))
          have hstep3 : srGedStep strat params sepBound
              ⟨.ret c₂, frame₂ :: stk,
                s0 + params.c₃ * n ^ 2 +
                  srGedTime strat params sepBound n₁
                    (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)) +
                  srGedTime strat params sepBound n₂
                    (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1)),
                curMem',
                max (max p0 (curMem' + srGedSpace strat params n₁
                    (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1))))
                  (curMem' + srGedSpace strat params n₂
                    (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1)))⟩ =
              ⟨.innerLoop n G H cV cE hn ψ w1s (optUpdateMin accInner (innerVal ψ W₁)) ψs accOuter,
                stk,
                s0 + innerTime ψ W₁,
                curMem',
                max p0 (curMem' + innerSpace ψ W₁)⟩ := by
            dsimp only [srGedStep, innerVal, innerTime, innerSpace, frame₂, Wr, W₂, eW₁, eW₂,
              cPsi, cV', cCut, c₁, c₂]
            congr 1
            · ring
            · omega
          obtain ⟨trest, htrest⟩ := ihW (optUpdateMin accInner (innerVal ψ W₁)) ψs accOuter
            (s0 + innerTime ψ W₁) (max p0 (curMem' + innerSpace ψ W₁))
            (le_max_of_le_right (Nat.le_add_right _ _))
          refine ⟨1 + t₁ + 1 + t₂ + 1 + trest, ?_⟩
          rw [srGedRun_add, srGedRun_add, srGedRun_add, srGedRun_add, srGedRun_add]
          change srGedRun strat params sepBound trest
            (srGedStep strat params sepBound
              (srGedRun strat params sepBound t₂
                (srGedStep strat params sepBound
                  (srGedRun strat params sepBound t₁
                    (srGedStep strat params sepBound
                      ⟨.innerLoop n G H cV cE hn ψ (W₁ :: w1s) accInner ψs accOuter,
                        stk, s0, curMem', p0⟩))))) = _
          rw [hstep1, ht₁, hstep2, ht₂, hstep3, htrest]
          simp only [List.map_cons, List.sum_cons, List.foldl_cons, SrGedMachineState.mk.injEq,
            true_and]
          refine ⟨?_, by ring, ?_⟩
          · rw [foldlMinOpt_cons]
          · rw [list_foldl_max_eq_max_zero (w1s.map (innerSpace ψ)) (max 0 (innerSpace ψ W₁))]
            simp only [Nat.zero_max]
            omega
      -- Next prove the outerLoop lemma over `ψs`.
      let outerVal := fun (ψ : split.S ↪ Fin n) ↦
        let Wr : Set (Fin n) := (Set.range ψ)ᶜ
        let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
            W₁.card = n₁} := Fintype.ofFinite _
        ⨅ W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = n₁},
          innerVal ψ W₁
      let outerTime := fun (ψ : split.S ↪ Fin n) ↦
        let Wr : Set (Fin n) := (Set.range ψ)ᶜ
        let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
            W₁.card = n₁} := Fintype.ofFinite _
        params.c₂ * n ^ 3 +
          ∑ W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = n₁},
            innerTime ψ W₁
      let outerSpace := fun (ψ : split.S ↪ Fin n) ↦
        let Wr : Set (Fin n) := (Set.range ψ)ᶜ
        let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
            W₁.card = n₁} := Fintype.ofFinite _
        (Finset.univ : Finset {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
            W₁.card = n₁}).sup (innerSpace ψ)
      have hOuter : ∀ (ψs : List (split.S ↪ Fin n)) (accOuter : Option ℝ≥0) (s0 p0 : ℕ),
          curMem' ≤ p0 →
          ∃ t : ℕ,
            srGedRun strat params sepBound t
              ⟨.outerLoop n G H cV cE hn ψs accOuter, stk, s0, curMem', p0⟩ =
              ⟨.ret (foldlMinOpt outerVal accOuter ψs),
                stk,
                s0 + (ψs.map outerTime).sum,
                curMem,
                max p0 (curMem' + (ψs.map outerSpace).foldl max 0)⟩ := by
        intro ψs
        induction ψs with
        | nil =>
          intro accOuter s0 p0 hp0
          refine ⟨1, ?_⟩
          simp only [srGedRun, Function.iterate_one, srGedStep, List.map_nil, List.sum_nil,
            add_zero, List.foldl_nil, SrGedMachineState.mk.injEq, true_and]
          have hmem_sub : curMem' - params.cMem * n ^ 2 = curMem := by
            dsimp only [curMem', frameMem]; omega
          refine ⟨?_, hmem_sub, by omega⟩
          cases accOuter <;> rfl
        | cons ψ ψs ihP =>
          intro accOuter s0 p0 hp0
          let Wr : Set (Fin n) := (Set.range ψ)ᶜ
          let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
              W₁.card = n₁} := Fintype.ofFinite _
          let _ : Nonempty {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
              W₁.card = n₁} := nonempty_bipartition split ψ
          let w1s := enumFintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
            W₁.card = n₁}
          have hstep1 : srGedStep strat params sepBound
              ⟨.outerLoop n G H cV cE hn (ψ :: ψs) accOuter, stk, s0, curMem', p0⟩ =
              ⟨.innerLoop n G H cV cE hn ψ w1s none ψs accOuter,
                stk, s0 + params.c₂ * n ^ 3, curMem', p0⟩ := rfl
          obtain ⟨ti, hti⟩ := hInner ψ w1s none ψs accOuter (s0 + params.c₂ * n ^ 3) p0 hp0
          have hw1_val : foldlMinOpt (innerVal ψ) none w1s = outerVal ψ := by
            dsimp only [w1s, Wr]
            exact foldl_min_enumFintype (innerVal ψ)
          have hw1_sum : (w1s.map (innerTime ψ)).sum =
              ∑ W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
                W₁.card = n₁}, innerTime ψ W₁ := by
            dsimp only [w1s, enumFintype]
            rw [List.map_ofFn, List.sum_ofFn]
            exact Fintype.sum_equiv (Fintype.equivFin _).symm _ _ (fun _ ↦ rfl)
          have hw1_max : (w1s.map (innerSpace ψ)).foldl max 0 = outerSpace ψ := by
            exact list_foldl_max_eq_sup (innerSpace ψ) w1s (fun x ↦ by
              dsimp only [w1s, enumFintype]
              rw [List.mem_ofFn]
              exact ⟨Fintype.equivFin _ x, (Fintype.equivFin _).symm_apply_apply x⟩)
          rw [hw1_val, hw1_sum, hw1_max] at hti
          obtain ⟨tp, htp⟩ := ihP (optUpdateMin accOuter (outerVal ψ))
            (s0 + outerTime ψ) (max p0 (curMem' + outerSpace ψ))
            (le_max_of_le_right (Nat.le_add_right _ _))
          refine ⟨1 + ti + tp, ?_⟩
          rw [srGedRun_add, srGedRun_add]
          change srGedRun strat params sepBound tp
            (srGedRun strat params sepBound ti
              (srGedStep strat params sepBound
                ⟨.outerLoop n G H cV cE hn (ψ :: ψs) accOuter, stk, s0, curMem', p0⟩)) = _
          rw [hstep1, hti]
          have hadd_time : s0 + params.c₂ * n ^ 3 +
              ∑ W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = n₁},
                innerTime ψ W₁ = s0 + outerTime ψ := by
            dsimp only [outerTime]; ring
          rw [hadd_time, htp]
          simp only [List.map_cons, List.sum_cons, List.foldl_cons, SrGedMachineState.mk.injEq,
            true_and]
          refine ⟨?_, by ring, ?_⟩
          · rw [foldlMinOpt_cons]
          · rw [list_foldl_max_eq_max_zero (ψs.map outerSpace) (max 0 (outerSpace ψ))]
            simp only [Nat.zero_max]
            omega
      -- Combine initial `call` step with `hOuter`.
      let ψs := enumFintype (split.S ↪ Fin n)
      have hstep0 : srGedStep strat params sepBound
          ⟨.call n G H cV cE, stk, steps, curMem, peakMem⟩ =
          ⟨.outerLoop n G H cV cE hn ψs none, stk,
            steps + params.c₁ * n ^ 2 * n ^ (sepBound n), curMem', peak₁⟩ := by
        simp only [srGedStep, hn, ↓reduceDIte]
        dsimp only [ψs, split, curMem', frameMem, peak₁]
      obtain ⟨tOuter, htOuter⟩ := hOuter ψs none (steps + params.c₁ * n ^ 2 * n ^ (sepBound n))
        peak₁ (le_max_right _ _)
      refine ⟨1 + tOuter, ?_⟩
      rw [srGedRun_add]
      change srGedRun strat params sepBound tOuter
        (srGedStep strat params sepBound ⟨.call n G H cV cE, stk, steps, curMem, peakMem⟩) = _
      rw [hstep0, htOuter]
      have hψ_val : foldlMinOpt outerVal none ψs = srGedFin strat n G H cV cE := by
        rw [srGedFin_of_lt strat G H cV cE hn]
        dsimp only [ψs]
        exact foldl_min_enumFintype outerVal
      have hψ_sum :
          steps + params.c₁ * n ^ 2 * n ^ (sepBound n) + (ψs.map outerTime).sum =
            steps + srGedTime strat params sepBound n G H := by
        dsimp only [ψs, enumFintype]
        rw [List.map_ofFn, List.sum_ofFn]
        simp only [Function.comp_apply]
        rw [Fintype.sum_equiv (Fintype.equivFin _).symm _ outerTime (fun _ ↦ rfl),
          srGedTime_of_lt strat params sepBound G H hn]
        dsimp only [outerTime, innerTime, n₁, n₂, eV₁, eV₂, split]
        ring
      have hψ_max :
          max peak₁ (curMem' + (ψs.map outerSpace).foldl max 0) =
            max peakMem (curMem + srGedSpace strat params n G H) := by
        have hfold_eq_sup :
            (ψs.map outerSpace).foldl max 0 = Finset.univ.sup outerSpace :=
          list_foldl_max_eq_sup outerSpace ψs (fun x ↦ by
            dsimp only [ψs, enumFintype]
            rw [List.mem_ofFn]
            exact ⟨Fintype.equivFin _ x, (Fintype.equivFin _).symm_apply_apply x⟩)
        rw [hfold_eq_sup, srGedSpace_of_lt strat params G H hn]
        dsimp only [peak₁, curMem', frameMem, outerSpace, innerSpace, n₁, n₂, eV₁, eV₂, split]
        omega
      rw [hψ_val, hψ_sum, hψ_max]
    · refine ⟨1, ?_⟩
      simp only [srGedRun, Function.iterate_one, srGedStep, hn, ↓reduceDIte]
      rw [srGedFin_of_le strat G H cV cE hn, srGedTime_of_le strat params sepBound G H hn,
        srGedSpace_of_le strat params G H hn]

/-- **Explicit-Stack Machine Equivalence (`main.tex:394-421, 525-577, 647-650`)**:
starting from `srGedInitState`, the non-recursive iterative call-stack machine `srGedRun` halts in
finite steps with:
1. exact return value `ged G H cV cE`,
2. exact step count `srGedTime strat params sepBound n G H`,
3. exact peak stack-frame memory `srGedSpace strat params n G H`. -/
theorem srGedRun_spec (strat : SeparatorStrategy) (params : SrGedCostParams)
    (sepBound : ℕ → ℕ) {n : ℕ} (G H : SimpleGraph (Fin n))
    (cV : Fin n → Fin n → ℝ≥0) (cE : EdgeEditCost G H) :
    ∃ t : ℕ,
      srGedRun strat params sepBound t (srGedInitState strat n G H cV cE) =
        ⟨.ret (ged G H cV cE), [], srGedTime strat params sepBound n G H, 0,
          srGedSpace strat params n G H⟩ := by
  obtain ⟨t, ht⟩ := srGedRun_call_spec strat params sepBound n G H cV cE [] 0 0 0
  refine ⟨t, ?_⟩
  rw [srGedInitState, ht, srGedFin_eq_ged]
  simp

end StackMachine

end Papers.arxiv_2608_04583
