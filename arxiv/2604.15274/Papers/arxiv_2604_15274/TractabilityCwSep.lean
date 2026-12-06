module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityCwRank

import CslibFrontier.Algorithms.Lean.Matroid.Intersection
import CslibFrontier.Algorithms.Reachability.ShortestWalk
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import PaperLib.Combinatorics.Matroid.Representable

/-!
# 2-Approximation for `GF(4)` Separating Cut-Rank via Matroid Intersection (`arXiv:2604.15274`)

Given an acyclic mixed graph `G`, vertex list `V`, and disjoint vertex subsets `A, B ⊆ V`, this
module constructs `gf4SepCut G V A B` returning a separating vertex cut `X` (`A ⊆ X ⊆ V \ B`)
whose `GF(4)` cut-rank is at most twice the minimum `(A, B)`-separating `GF(4)` cut-rank, proved
strictly under standard Lean axioms via a single matroid intersection over `[I_V | M_G]`.
Polynomial-time computability is proved in `TractabilityCwSepTime`.

## Main definitions

* `Papers.«arxiv-2604.15274».gf4Entry`: concrete `GF4` adjacency entry of a `MixedGraphInstance`.
* `Papers.«arxiv-2604.15274».gf4SepCut`: 2-approximation for minimum `(A, B)`-separating `GF4`
  cut-rank.

## Main results

* `Papers.«arxiv-2604.15274».mixedGF4Matrix_cutRank_submodular`: submodularity of `GF(4)` cut-rank.
* `Papers.«arxiv-2604.15274».gf4SepCut_sublist`: `gf4SepCut G V A B` is a sublist of `V`.
* `Papers.«arxiv-2604.15274».gf4SepCut_spec`: separation (`A ⊆ X ⊆ V \ B`) and 2-approximation
  (`cutRank X ≤ 2 * w`) for every acyclic `G`.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Concrete `GF4` Entries and `[I_V | M_G]` Column Rank -/

/-- Concrete `GF4` adjacency entry matching `mixedGF4Matrix G.toMixedGraph`. -/
@[expose] def gf4Entry (G : MixedGraphInstance) (u v : ℕ) : GF4 :=
  if mndEdgeBool G u v then GF4.one
  else if mndArcBool G u v then GF4.omega
  else if mndArcBool G v u then GF4.omega2
  else GF4.zero

theorem gf4Entry_eq_mixedGF4Matrix (G : MixedGraphInstance) (u v : {w // w ∈ G.vertices}) :
    gf4Entry G u.1 v.1 = mixedGF4Matrix G.toMixedGraph u v := by
  have hedge : mndEdgeBool G u.1 v.1 = true ↔ G.toMixedGraph.Edge u v := by
    rw [MixedGraphInstance.toMixedGraph_edge_iff, mndEdgeBool_eq_true_iff_mem]
    simp [Subtype.ext_iff]
  have harc : ∀ a b : {w // w ∈ G.vertices}, mndArcBool G a.1 b.1 = true ↔ G.toMixedGraph.Arc a b :=
    fun a b ↦ by
      rw [MixedGraphInstance.toMixedGraph_arc_iff, mndArcBool_eq_true_iff_mem]
      simp [Subtype.ext_iff]
  unfold gf4Entry
  by_cases he : G.toMixedGraph.Edge u v
  · rw [mixedGF4Matrix_apply_edge he, hedge.mpr he]; rfl
  · have hef : mndEdgeBool G u.1 v.1 = false := Bool.eq_false_iff.mpr fun h ↦ he (hedge.mp h)
    by_cases ha : G.toMixedGraph.Arc u v
    · rw [mixedGF4Matrix_apply_arc he ha, hef, (harc u v).mpr ha]; rfl
    · have haf : mndArcBool G u.1 v.1 = false := Bool.eq_false_iff.mpr fun h ↦ ha ((harc u v).mp h)
      by_cases hb : G.toMixedGraph.Arc v u
      · rw [mixedGF4Matrix_apply_arc_rev he ha hb, hef, haf, (harc v u).mpr hb]; rfl
      · have hbf : mndArcBool G v.1 u.1 = false :=
          Bool.eq_false_iff.mpr fun h ↦ hb ((harc v u).mp h)
        rw [mixedGF4Matrix_apply_none he ha hb, hef, haf, hbf]; rfl

/-- Ground-set element `(false, v)` for standard basis vector `e_v`, or `(true, v)` for column
`v` of `mixedGF4Matrix G`. -/
abbrev MatElem := Bool × ℕ

/-- Column vector of `[I_V | M_G]` indexed by `e : Bool × ℕ`. -/
@[expose] def gf4MatCol (G : MixedGraphInstance) (V : List ℕ) (e : Bool × ℕ) : List GF4 :=
  if e.1 then V.map fun u ↦ gf4Entry G u e.2
  else V.map fun u ↦ if u == e.2 then GF4.one else GF4.zero

private theorem gf4MatCol_length (G : MixedGraphInstance) (V : List ℕ) (e : Bool × ℕ) :
    (gf4MatCol G V e).length = V.length := by
  unfold gf4MatCol; split_ifs <;> simp

/-- `GF4` rank of the columns indexed by `S : List (Bool × ℕ)`. -/
@[expose] def gf4ColRank (G : MixedGraphInstance) (V : List ℕ) (S : List (Bool × ℕ)) : ℕ :=
  gf4Rank V.length (S.map (gf4MatCol G V))

/-! ### 2. Polynomial-Time Multi-Source BFS Matching `Cslib.Reachability.findWalk` -/

/-- One frontier-expansion step for polynomial-time multi-source BFS matching
`Cslib.Reachability.bfsNew`. -/
@[expose] def bfsNewPoly (V : List MatElem) (arcs : List (MatElem × MatElem))
    (found : List (MatElem × List MatElem)) : List (MatElem × List MatElem) :=
  (V.filter fun v ↦
      !(found.any fun e ↦ e.1 == v) && found.any fun e ↦ decide ((e.1, v) ∈ arcs)).map fun v ↦
    let e := (found.find? fun e ↦ decide ((e.1, v) ∈ arcs)).getD (v, [])
    (v, e.2 ++ [v])

private theorem bfsNewPoly_eq_bfsNew (V : List MatElem) (arcs : List (MatElem × MatElem))
    (found : List (MatElem × List MatElem)) :
    bfsNewPoly V arcs found =
      Cslib.Reachability.bfsNew V (fun u v ↦ decide ((u, v) ∈ arcs)) found := by
  unfold bfsNewPoly Cslib.Reachability.bfsNew
  induction V with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.filter_cons, List.filterMap_cons]
    by_cases h1 : found.any (fun e ↦ e.1 == v) = true
    · simp [h1, ih]
    · have h1f : found.any (fun e ↦ e.1 == v) = false := Bool.eq_false_iff.mpr h1
      cases hfind : found.find? (fun e ↦ decide ((e.1, v) ∈ arcs)) with
      | none =>
        have hany : found.any (fun e ↦ decide ((e.1, v) ∈ arcs)) = false := by
          rw [Bool.eq_false_iff]; intro h
          obtain ⟨e, he, hdec⟩ := List.any_eq_true.mp h
          have hne : (found.find? (fun e ↦ decide ((e.1, v) ∈ arcs))).isSome :=
            List.find?_isSome.mpr ⟨e, he, hdec⟩
          simp [hfind] at hne
        simp [h1f, hany, ih]
      | some e =>
        have he_mem := List.mem_of_find?_eq_some hfind
        have he_dec := List.find?_some hfind
        have hany : found.any (fun e ↦ decide ((e.1, v) ∈ arcs)) = true :=
          List.any_eq_true.mpr ⟨e, he_mem, he_dec⟩
        simp [h1f, hany, hfind, ih]

/-- State `(foundWalk?, visitedTable)` for bounded-iteration multi-source BFS. -/
abbrev BFSState := Option (List MatElem) × List (MatElem × List MatElem)

/-- One bounded iteration of polynomial-time multi-source BFS. -/
@[expose] def bfsIterStep (V : List MatElem) (arcs : List (MatElem × MatElem))
    (tgts : List MatElem) (st : BFSState) : BFSState :=
  st.1.elim
    ((st.2.find? fun e ↦ decide (e.1 ∈ tgts)).elim
      (let nw := bfsNewPoly V arcs st.2
       if nw.isEmpty then (none, st.2) else (none, st.2 ++ nw))
      (fun e ↦ (some e.2, st.2)))
    (fun p ↦ (some p, st.2))

/-- Finalizes a `BFSState` into either `(true, walk)` or `(false, reachableSet)`. -/
@[expose] def bfsFinalize (tgts : List MatElem) (st : BFSState) : Bool × List MatElem :=
  st.1.elim
    ((st.2.find? fun e ↦ decide (e.1 ∈ tgts)).elim
      (false, st.2.map Prod.fst)
      (fun e ↦ (true, e.2)))
    (fun p ↦ (true, p))

/-- Polynomial-time wrapper for `Cslib.Reachability.findWalk` returning `(true, p)` on walk `p`
and `(false, R)` on separator `R`. -/
@[expose] def gf4FindWalk (V srcs tgts : List MatElem) (arcs : List (MatElem × MatElem)) :
    Bool × List MatElem :=
  bfsFinalize tgts ((bfsIterStep V arcs tgts)^[V.length]
    (none, (V.filter fun u ↦ decide (u ∈ srcs)).map fun v ↦ (v, [v])))

private theorem bfsIterStep_some (V : List MatElem) (arcs : List (MatElem × MatElem))
    (tgts : List MatElem) (p : List MatElem) (found : List (MatElem × List MatElem)) (k : ℕ) :
    (bfsIterStep V arcs tgts)^[k] (some p, found) = (some p, found) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, bfsIterStep]; exact ih

private theorem bfsIterStep_fixed_of_empty (V : List MatElem) (arcs : List (MatElem × MatElem))
    (tgts : List MatElem) (found : List (MatElem × List MatElem))
    (hf : found.find? (fun e ↦ decide (e.1 ∈ tgts)) = none)
    (he : (bfsNewPoly V arcs found).isEmpty = true) (k : ℕ) :
    (bfsIterStep V arcs tgts)^[k] (none, found) = (none, found) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep : bfsIterStep V arcs tgts (none, found) = (none, found) := by
      simp [bfsIterStep, hf, he]
    rw [hstep]; exact ih

private theorem bfsFinalize_iter_eq_bfsLoop (V : List MatElem) (arcs : List (MatElem × MatElem))
    (tgts : List MatElem) (fuel : ℕ) (found : List (MatElem × List MatElem)) :
    let r := bfsFinalize tgts ((bfsIterStep V arcs tgts)^[fuel] (none, found))
    (if r.1 then Sum.inl r.2 else Sum.inr r.2) =
      Cslib.Reachability.bfsLoop V (fun u v ↦ decide ((u, v) ∈ arcs))
        (fun u ↦ decide (u ∈ tgts)) fuel found := by
  induction fuel generalizing found with
  | zero =>
    dsimp only
    rw [Function.iterate_zero_apply]
    unfold Cslib.Reachability.bfsLoop
    cases hfind : found.find? (fun e ↦ decide (e.1 ∈ tgts)) with
    | some e => simp [bfsFinalize, hfind]
    | none => simp [bfsFinalize, hfind]
  | succ fuel ih =>
    dsimp only
    rw [Function.iterate_succ_apply]
    unfold Cslib.Reachability.bfsLoop
    cases hfind : found.find? (fun e ↦ decide (e.1 ∈ tgts)) with
    | some e =>
      have hstep : bfsIterStep V arcs tgts (none, found) = (some e.2, found) := by
        simp [bfsIterStep, hfind]
      rw [hstep, bfsIterStep_some]
      simp [bfsFinalize]
    | none =>
      rw [← bfsNewPoly_eq_bfsNew]
      by_cases he : (bfsNewPoly V arcs found).isEmpty = true
      · have hstep : bfsIterStep V arcs tgts (none, found) = (none, found) := by
          simp [bfsIterStep, hfind, he]
        rw [hstep, bfsIterStep_fixed_of_empty V arcs tgts found hfind he]
        simp [bfsFinalize, hfind, he]
      · have hef : (bfsNewPoly V arcs found).isEmpty = false := Bool.eq_false_iff.mpr he
        have hstep : bfsIterStep V arcs tgts (none, found) =
            (none, found ++ bfsNewPoly V arcs found) := by
          simp [bfsIterStep, hfind, hef]
        rw [hstep]
        simpa [hef] using ih (found ++ bfsNewPoly V arcs found)

private theorem gf4FindWalk_eq_findWalk (V srcs tgts : List MatElem)
    (arcs : List (MatElem × MatElem)) :
    let r := gf4FindWalk V srcs tgts arcs
    (if r.1 then Sum.inl r.2 else Sum.inr r.2) =
      Cslib.Reachability.findWalk V (fun u v ↦ decide ((u, v) ∈ arcs))
        (fun u ↦ decide (u ∈ srcs)) (fun u ↦ decide (u ∈ tgts)) :=
  bfsFinalize_iter_eq_bfsLoop V arcs tgts V.length _

/-! ### 3. Executable Edmonds Matroid Intersection & 2-Approximation Cut -/

/-- Parameters `(((G, V), (CA, CB)), (E', (rA, rB)))` for Edmonds matroid intersection. -/
abbrev SepPar :=
  ((MixedGraphInstance × List ℕ) × (List MatElem × List MatElem)) × (List MatElem × (ℕ × ℕ))

/-- State `(separator?, commonIndependentSet)` for Edmonds matroid intersection. -/
abbrev SepState := Option (List MatElem) × List MatElem

/-- One augmentation / separator-discovery step of Edmonds matroid intersection. -/
@[expose] def gf4MatInterStep (par : SepPar) (st : SepState) : SepState :=
  let G := par.1.1.1
  let V := par.1.1.2
  let CA := par.1.2.1
  let CB := par.1.2.2
  let E' := par.2.1
  let rA := par.2.2.1
  let rB := par.2.2.2
  st.1.elim
    (let I := st.2
     let ind1 (J : List MatElem) : Bool := decide (gf4ColRank G V (CA ++ J) = rA + J.length)
     let ind2 (J : List MatElem) : Bool := decide (gf4ColRank G V (CB ++ J) = rB + J.length)
     let srcs := E'.filter fun y ↦ !(decide (y ∈ I)) && ind1 (y :: I)
     let tgts := E'.filter fun y ↦ !(decide (y ∈ I)) && ind2 (y :: I)
     let arcs := E'.flatMap fun u ↦
       (E'.filter fun v ↦
         (decide (u ∈ I) && !(decide (v ∈ I)) && ind1 (v :: I.filter fun z ↦ decide (z ≠ u))) ||
         (!(decide (u ∈ I)) && decide (v ∈ I) && ind2 (u :: I.filter fun z ↦ decide (z ≠ v)))).map
           fun v ↦ (u, v)
     let res := gf4FindWalk E' srcs tgts arcs
     if res.1 then
       (none, E'.filter fun e ↦ decide (e ∈ I) != decide (e ∈ res.2))
     else
       (some (E'.filter fun e ↦ !(decide (e ∈ res.2))), I))
    (fun Z ↦ (some Z, st.2))

/-- Polynomial-time 2-approximation for minimum `(A, B)`-separating `GF4` cut-rank. -/
@[expose] def gf4SepCut (G : MixedGraphInstance) (V A B : List ℕ) : List ℕ :=
  let V_A := V.filter fun v ↦ decide (v ∈ A)
  let V_B := V.filter fun v ↦ decide (v ∈ B)
  let V' := V.filter fun v ↦ !(decide (v ∈ A)) && !(decide (v ∈ B))
  let CA := V_A.map (false, ·) ++ V_A.map (true, ·)
  let CB := V_B.map (false, ·) ++ V_B.map (true, ·)
  let E' := V'.map (false, ·) ++ V'.map (true, ·)
  let rA := gf4ColRank G V CA
  let rB := gf4ColRank G V CB
  let fin := (gf4MatInterStep (((G, V), (CA, CB)), (E', (rA, rB))))^[E'.length + 1] (none, [])
  let Z := fin.1.getD []
  let U := CA ++ Z
  V.filter fun v ↦ decide ((false, v) ∈ U) && decide ((true, v) ∈ U)

theorem gf4SepCut_sublist (G : MixedGraphInstance) (V A B : List ℕ) :
    List.Sublist (gf4SepCut G V A B) V :=
  List.filter_sublist

/-! ### 4. Linear-Algebraic Rank Identity and Matroid-Intersection Correctness -/

/-- Exact rank identity for the column matroid `[I_V | M_G]`:
`finrank (span {e_v | v ∈ X₁} ∪ {col_v(M) | v ∈ X₂}) = |X₁| + M.blockRank X₁ᶜ X₂`. -/
private theorem finrank_stdBasis_union_cols {V : Type*} [Finite V] [DecidableEq V]
    (M : Matrix V V GF4) (U : Set (Bool × V)) :
    let colV : Bool × V → (V → GF4) := fun e ↦
      if e.1 then fun u ↦ M u e.2 else Pi.single e.2 (1 : GF4)
    let X₁ : Set V := {v | (false, v) ∈ U}
    let X₂ : Set V := {v | (true, v) ∈ U}
    Module.finrank GF4 (Submodule.span GF4 (colV '' U)) =
      X₁.ncard + M.blockRank X₁ᶜ X₂ := by
  classical
  intro colV X₁ X₂
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype X₁ := Fintype.ofFinite X₁
  let _ : Fintype ↥X₁ᶜ := Fintype.ofFinite _
  let S := Submodule.span GF4 (colV '' U)
  let W₁ := Submodule.span GF4 (Set.range fun x : X₁ ↦ (Pi.single x.1 (1 : GF4) : V → GF4))
  have hW₁_le_S : W₁ ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    exact Submodule.subset_span ⟨(false, v), hv, rfl⟩
  let π : (V → GF4) →ₗ[GF4] (↥X₁ᶜ → GF4) :=
    { toFun := fun f y ↦ f y.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_π : LinearMap.ker π = W₁ := by
    ext f
    simp only [LinearMap.mem_ker, π, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hf
      have hf_eq : f = ∑ x : X₁, f x.1 • (Pi.single x.1 (1 : GF4) : V → GF4) := by
        ext v
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hv : v ∈ X₁
        · rw [Finset.sum_eq_single ⟨v, hv⟩]
          · simp
          · intro b _ hne
            have hvb : v ≠ b.1 := fun h ↦ hne (Subtype.ext h.symm)
            simp [hvb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hv0 : f v = 0 := congrFun hf ⟨v, hv⟩
          rw [hv0, Finset.sum_eq_zero]
          intro b _
          have hvb : v ≠ b.1 := fun h ↦ hv (h ▸ b.2)
          simp [hvb]
      rw [hf_eq]
      exact Submodule.sum_mem _ fun x _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    · intro hf
      induction hf using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨⟨v, hv⟩, rfl⟩ := hx
        ext ⟨y, hy⟩
        have hne : y ≠ v := fun h ↦ hy (h ▸ hv)
        simp [hne]
      | zero => rfl
      | add _ _ _ _ ha hb => ext y; simp [congrFun ha y, congrFun hb y]
      | smul _ _ _ ha => ext y; simp [congrFun ha y]
  have hW₁_fr : Module.finrank GF4 W₁ = X₁.ncard := by
    have hli : LinearIndependent GF4 (fun x : X₁ ↦ (Pi.single x.1 (1 : GF4) : V → GF4)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg x
      have h0 := congrFun hg x.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Pi.zero_apply] at h0
      rw [Finset.sum_eq_single x] at h0
      · simpa using h0
      · intro b _ hne
        have hxb : x.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [hxb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [finrank_span_eq_card hli, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let πS : S →ₗ[GF4] (↥X₁ᶜ → GF4) := π.domRestrict S
  have hker_fr : Module.finrank GF4 (LinearMap.ker πS) = X₁.ncard := by
    have hker_eq : LinearMap.ker πS = W₁.comap S.subtype := by
      ext ⟨f, hf⟩
      change π f = 0 ↔ f ∈ W₁
      rw [← LinearMap.mem_ker, hker_π]
    rw [hker_eq]
    have hmap : (W₁.comap S.subtype).map S.subtype = W₁ :=
      Submodule.map_comap_eq_self (by simpa using hW₁_le_S)
    calc Module.finrank GF4 (W₁.comap S.subtype)
        = Module.finrank GF4 ((W₁.comap S.subtype).map S.subtype) :=
          (Submodule.finrank_map_subtype_eq S (W₁.comap S.subtype)).symm
      _ = Module.finrank GF4 W₁ := by rw [hmap]
      _ = X₁.ncard := hW₁_fr
  have hrng_eq : LinearMap.range πS =
      Submodule.span GF4
        (Set.range (M.transpose.submatrix ((↑) : X₂ → V) ((↑) : ↥X₁ᶜ → V)).row) := by
    have h1 : LinearMap.range πS = S.map π := LinearMap.range_domRestrict S π
    rw [h1, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
      rcases e with ⟨b, v⟩
      cases b with
      | false =>
        have h0 : π (colV (false, v)) = 0 := by
          ext ⟨y, hy⟩
          have hne : y ≠ v := fun h ↦ hy (h ▸ he)
          simp [π, colV, hne]
        rw [h0]; exact Submodule.zero_mem _
      | true =>
        exact Submodule.subset_span ⟨⟨v, he⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      exact Submodule.subset_span ⟨colV (true, v), ⟨(true, v), hv, rfl⟩, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker πS
  have hbr : Module.finrank GF4
      (Submodule.span GF4 (Set.range (M.transpose.submatrix ((↑) : X₂ → V) ((↑) : ↥X₁ᶜ → V)).row)) =
      M.blockRank X₁ᶜ X₂ := by
    rw [← Matrix.blockRank_transpose M X₁ᶜ X₂]; rfl
  rw [hker_fr, hrng_eq, hbr] at hrn
  change Module.finrank GF4 S = X₁.ncard + M.blockRank X₁ᶜ X₂
  omega

/-- **Submodularity of `GF(4)` cut-rank** for any acyclic mixed graph `G`:
`cutRank (W ∪ X) + cutRank (W ∩ X) ≤ cutRank W + cutRank X`. -/
theorem mixedGF4Matrix_cutRank_submodular {V : Type*} [Finite V] {G : MixedGraph V}
    (hacyc : G.IsAcyclic) (W X : Set V) :
    (mixedGF4Matrix G).cutRank (W ∪ X) + (mixedGF4Matrix G).cutRank (W ∩ X) ≤
      (mixedGF4Matrix G).cutRank W + (mixedGF4Matrix G).cutRank X := by
  classical
  let M := mixedGF4Matrix G
  let colV : Bool × V → (V → GF4) := fun e ↦
    if e.1 then fun u ↦ M u e.2 else Pi.single e.2 (1 : GF4)
  let C (Y : Set V) : Set (Bool × V) := {e | e.2 ∈ Y}
  have hfr : ∀ Y : Set V,
      Module.finrank GF4 (Submodule.span GF4 (colV '' C Y)) = Y.ncard + M.cutRank Y := by
    intro Y
    have h := finrank_stdBasis_union_cols M (C Y)
    dsimp only at h
    have h1 : {v : V | (false, v) ∈ C Y} = Y := rfl
    have h2 : {v : V | (true, v) ∈ C Y} = Y := rfl
    rw [h1, h2, mixedGF4Matrix_blockRank_symm hacyc Yᶜ Y] at h
    exact h
  let UW := Submodule.span GF4 (colV '' C W)
  let UX := Submodule.span GF4 (colV '' C X)
  have hsup : UW ⊔ UX = Submodule.span GF4 (colV '' C (W ∪ X)) := by
    have hC : C W ∪ C X = C (W ∪ X) := by ext e; rfl
    rw [← Submodule.span_union, ← Set.image_union, hC]
  have hinf : Submodule.span GF4 (colV '' C (W ∩ X)) ≤ UW ⊓ UX :=
    le_inf (Submodule.span_mono (Set.image_mono fun _ h ↦ h.1))
      (Submodule.span_mono (Set.image_mono fun _ h ↦ h.2))
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq UW UX
  have hle_inf := Submodule.finrank_mono hinf
  rw [hsup, hfr (W ∪ X), hfr W, hfr X] at hmod
  rw [hfr (W ∩ X)] at hle_inf
  have hcard := Set.ncard_union_add_ncard_inter W X (Set.toFinite W) (Set.toFinite X)
  change M.cutRank (W ∪ X) + M.cutRank (W ∩ X) ≤ M.cutRank W + M.cutRank X
  omega

/-- Complete correctness of `gf4SepCut`: for acyclic `G`, nodup `V` matching `G.vertices`,
disjoint `A, B`, and any `(A, B)`-separating cut `X*` of `GF4` cut-rank `≤ w`, `gf4SepCut`
returns an `(A, B)`-separating cut of `GF4` cut-rank `≤ 2 * w`. -/
theorem gf4SepCut_spec (G : MixedGraphInstance) (hacyc : G.toMixedGraph.IsAcyclic)
    (V : List ℕ) (hV_nd : V.Nodup) (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices)
    (A B : List ℕ) (hAB : ∀ v, v ∈ A → v ∉ B)
    (Xstar : Set {v // v ∈ G.vertices}) (w : ℕ)
    (hXstar_A : ∀ v : {u // u ∈ G.vertices}, v.1 ∈ A → v ∈ Xstar)
    (hXstar_B : ∀ v : {u // u ∈ G.vertices}, v.1 ∈ B → v ∉ Xstar)
    (hXstar_rk : (mixedGF4Matrix G.toMixedGraph).cutRank Xstar ≤ w) :
    let X : Set {v // v ∈ G.vertices} := {v | v.1 ∈ gf4SepCut G V A B}
    (∀ v : {u // u ∈ G.vertices}, v.1 ∈ A → v ∈ X) ∧
    (∀ v : {u // u ∈ G.vertices}, v.1 ∈ B → v ∉ X) ∧
    (mixedGF4Matrix G.toMixedGraph).cutRank X ≤ 2 * w := by
  classical
  let VG := {v // v ∈ G.vertices}
  let _ : Fintype VG := Fintype.ofFinite VG
  -- Indexing equivalence between `VG` and `Fin V.length`:
  let idxEquiv : Fin V.length ≃ VG :=
    { toFun := fun i ↦ ⟨V[i], (hV_mem V[i]).mp (List.getElem_mem i.2)⟩
      invFun := fun v ↦ ⟨V.idxOf v.1, List.idxOf_lt_length_iff.mpr ((hV_mem v.1).mpr v.2)⟩
      left_inv := fun i ↦ Fin.ext (List.Nodup.idxOf_getElem hV_nd i.1 i.2)
      right_inv := fun v ↦ Subtype.ext (List.getElem_idxOf _) }
  -- Local definitions matching `gf4SepCut`:
  set V_A := V.filter fun v ↦ decide (v ∈ A)
  set V_B := V.filter fun v ↦ decide (v ∈ B)
  set V' := V.filter fun v ↦ !(decide (v ∈ A)) && !(decide (v ∈ B))
  set CA := V_A.map (false, ·) ++ V_A.map (true, ·)
  set CB := V_B.map (false, ·) ++ V_B.map (true, ·)
  set E' := V'.map (false, ·) ++ V'.map (true, ·)
  set E_all := V.map (false, ·) ++ V.map (true, ·)
  set rA := gf4ColRank G V CA
  set rB := gf4ColRank G V CB
  set par : SepPar := (((G, V), (CA, CB)), (E', (rA, rB)))
  have hE'_nd : E'.Nodup := by
    have hV'_nd : V'.Nodup := hV_nd.filter _
    refine List.nodup_append.mpr ⟨hV'_nd.map (fun _ _ h ↦ by cases h; rfl),
      hV'_nd.map (fun _ _ h ↦ by cases h; rfl), ?_⟩
    intro a ha b hb heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases heq
  have hCA_sub_E : ∀ e ∈ CA, e ∈ E_all := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨v, (List.mem_filter.mp hv).1, rfl⟩)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact List.mem_append_right _ (List.mem_map.mpr ⟨v, (List.mem_filter.mp hv).1, rfl⟩)
  have hCB_sub_E : ∀ e ∈ CB, e ∈ E_all := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨v, (List.mem_filter.mp hv).1, rfl⟩)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact List.mem_append_right _ (List.mem_map.mpr ⟨v, (List.mem_filter.mp hv).1, rfl⟩)
  have hE'_sub_E : ∀ e ∈ E', e ∈ E_all := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨v, (List.mem_filter.mp hv).1, rfl⟩)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact List.mem_append_right _ (List.mem_map.mpr ⟨v, (List.mem_filter.mp hv).1, rfl⟩)
  have hmem_E_all : ∀ e : MatElem, e ∈ E_all ↔ e.2 ∈ V := by
    rintro ⟨b, v⟩; cases b <;> simp [E_all]
  have hmem_CA : ∀ e : MatElem, e ∈ CA ↔ e.2 ∈ V ∧ e.2 ∈ A := by
    rintro ⟨b, v⟩; cases b <;> simp [CA, V_A]
  have hmem_CB : ∀ e : MatElem, e ∈ CB ↔ e.2 ∈ V ∧ e.2 ∈ B := by
    rintro ⟨b, v⟩; cases b <;> simp [CB, V_B]
  have hmem_E' : ∀ e : MatElem, e ∈ E' ↔ e.2 ∈ V ∧ e.2 ∉ A ∧ e.2 ∉ B := by
    rintro ⟨b, v⟩; cases b <;> simp [E', V']
  -- Define the linear matroid `N` on `E_all` and contracted-deleted matroids `M₁, M₂` on `E'`:
  let colVec (e : MatElem) : Fin V.length → GF4 := gf4ToVec V.length (gf4MatCol G V e)
  let N : Matroid MatElem := Matroid.vectorMatroid GF4 colVec (E_all.toFinset : Set MatElem)
  let M₁ : Matroid MatElem :=
    (N.contract (CA.toFinset : Set MatElem)).delete (CB.toFinset : Set MatElem)
  let M₂ : Matroid MatElem :=
    (N.contract (CB.toFinset : Set MatElem)).delete (CA.toFinset : Set MatElem)
  have hN_fin : N.RankFinite := by
    have : Module.Finite GF4 (Submodule.span GF4 (colVec '' (E_all.toFinset : Set MatElem))) :=
      inferInstance
    exact Matroid.instRankFiniteVectorMatroid GF4 colVec (E_all.toFinset : Set MatElem)
  have hN_rk_eq : ∀ S : List MatElem, (∀ e ∈ S, e ∈ E_all) →
      gf4ColRank G V S = N.rk (S.toFinset : Set MatElem) := by
    intro S hS
    have hrows_len : ∀ r ∈ S.map (gf4MatCol G V), r.length = V.length := by
      intro r hr; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact gf4MatCol_length G V e
    unfold gf4ColRank
    rw [gf4Rank_eq_finrank _ hrows_len]
    have hsub : (S.toFinset : Set MatElem) ⊆ (E_all.toFinset : Set MatElem) := by
      intro e he; exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hS e (List.mem_toFinset.mp he)))
    have hfinS : Module.Finite GF4
        (Submodule.span GF4 (colVec '' ((S.toFinset : Set MatElem) ∩
          (E_all.toFinset : Set MatElem)))) := inferInstance
    rw [Matroid.vectorMatroid_rk_eq_finrank GF4 colVec, Set.inter_eq_left.mpr hsub]
    have hset : (Set.range fun i : Fin (S.map (gf4MatCol G V)).length ↦
        gf4ToVec V.length ((S.map (gf4MatCol G V)).getD i.1 [])) =
        colVec '' (S.toFinset : Set MatElem) := by
      ext f; constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        have hiS : i < S.length := by simpa using hi
        have hget : (S.map (gf4MatCol G V)).getD i [] = gf4MatCol G V S[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hiS),
            Option.getD_some, List.getElem_map]
        exact ⟨S[i], List.mem_toFinset.mpr (List.getElem_mem hiS),
          by dsimp only [colVec]; rw [hget]⟩
      · rintro ⟨e, he, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
        refine ⟨⟨i, by simpa using hi⟩, ?_⟩
        have hget : (S.map (gf4MatCol G V)).getD i [] = gf4MatCol G V S[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi),
            Option.getD_some, List.getElem_map]
        dsimp only [colVec]; rw [hget]
    rw [hset]
  have hN_eRk : ∀ X : Set MatElem, N.eRk X = (N.rk X : ℕ∞) := fun X ↦
    (Matroid.cast_rk_eq (hN_fin.isRkFinite X)).symm
  have hM₁_eRk : ∀ X : Set MatElem, X ⊆ (E'.toFinset : Set MatElem) →
      M₁.eRk X + (N.rk (CA.toFinset : Set MatElem) : ℕ∞) =
        (N.rk (X ∪ (CA.toFinset : Set MatElem)) : ℕ∞) := by
    intro X hX
    have hdisj : Disjoint X (CB.toFinset : Set MatElem) := by
      rw [Set.disjoint_left]
      intro e heX heB
      have h1 := (hmem_E' e).mp (List.mem_toFinset.mp (hX heX))
      have h2 := (hmem_CB e).mp (List.mem_toFinset.mp heB)
      exact h1.2.2 h2.2
    rw [show M₁ = (N.contract (CA.toFinset : Set MatElem)).delete (CB.toFinset : Set MatElem)
          from rfl,
      Matroid.delete_eRk_eq, hdisj.sdiff_eq_left, ← hN_eRk, ← hN_eRk]
    exact Matroid.contract_eRk_add_eRk N (CA.toFinset : Set MatElem) X
  have hM₂_eRk : ∀ X : Set MatElem, X ⊆ (E'.toFinset : Set MatElem) →
      M₂.eRk X + (N.rk (CB.toFinset : Set MatElem) : ℕ∞) =
        (N.rk (X ∪ (CB.toFinset : Set MatElem)) : ℕ∞) := by
    intro X hX
    have hdisj : Disjoint X (CA.toFinset : Set MatElem) := by
      rw [Set.disjoint_left]
      intro e heX heA
      have h1 := (hmem_E' e).mp (List.mem_toFinset.mp (hX heX))
      have h2 := (hmem_CA e).mp (List.mem_toFinset.mp heA)
      exact h1.2.1 h2.2
    rw [show M₂ = (N.contract (CB.toFinset : Set MatElem)).delete (CA.toFinset : Set MatElem)
          from rfl,
      Matroid.delete_eRk_eq, hdisj.sdiff_eq_left, ← hN_eRk, ← hN_eRk]
    exact Matroid.contract_eRk_add_eRk N (CB.toFinset : Set MatElem) X
  have hrA_eq : rA = N.rk (CA.toFinset : Set MatElem) := hN_rk_eq CA hCA_sub_E
  have hrB_eq : rB = N.rk (CB.toFinset : Set MatElem) := hN_rk_eq CB hCB_sub_E
  have hind1_iff : ∀ J : List MatElem, J.Nodup → (∀ e ∈ J, e ∈ E') →
      (gf4ColRank G V (CA ++ J) = rA + J.length ↔ M₁.Indep (J.toFinset : Set MatElem)) := by
    intro J hJnd hJE
    have hCAJ : ∀ e ∈ CA ++ J, e ∈ E_all := fun e he ↦
      (List.mem_append.mp he).elim (hCA_sub_E e) (fun h ↦ hE'_sub_E e (hJE e h))
    have hJsub : (J.toFinset : Set MatElem) ⊆ (E'.toFinset : Set MatElem) := fun e he ↦
      List.mem_toFinset.mpr (hJE e (List.mem_toFinset.mp he))
    have hunion : ((CA ++ J).toFinset : Set MatElem) =
        (J.toFinset : Set MatElem) ∪ (CA.toFinset : Set MatElem) := by
      ext e; simp [or_comm]
    rw [hN_rk_eq (CA ++ J) hCAJ, hrA_eq, hunion,
      Matroid.indep_iff_eRk_eq_encard_of_finite (Finset.finite_toSet J.toFinset)]
    have heq := hM₁_eRk (J.toFinset : Set MatElem) hJsub
    have hcard : (J.toFinset : Set MatElem).encard = (J.length : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hJnd]
    rw [hcard]
    constructor
    · intro h
      have hcast : (N.rk ((J.toFinset : Set MatElem) ∪ (CA.toFinset : Set MatElem)) : ℕ∞) =
          (J.length : ℕ∞) + (N.rk (CA.toFinset : Set MatElem) : ℕ∞) := by
        rw [h, Nat.cast_add, add_comm]
      rw [hcast] at heq
      cases hM : M₁.eRk (J.toFinset : Set MatElem) with
      | top =>
        rw [hM, top_add, ← Nat.cast_add] at heq
        exact absurd heq (ENat.top_ne_natCast _)
      | coe m =>
        rw [hM, ← Nat.cast_add, ← Nat.cast_add] at heq
        have hm := Nat.cast_injective heq
        congr 1; omega
    · intro h
      rw [h, ← Nat.cast_add, add_comm] at heq
      exact Nat.cast_injective heq.symm
  have hind2_iff : ∀ J : List MatElem, J.Nodup → (∀ e ∈ J, e ∈ E') →
      (gf4ColRank G V (CB ++ J) = rB + J.length ↔ M₂.Indep (J.toFinset : Set MatElem)) := by
    intro J hJnd hJE
    have hCBJ : ∀ e ∈ CB ++ J, e ∈ E_all := fun e he ↦
      (List.mem_append.mp he).elim (hCB_sub_E e) (fun h ↦ hE'_sub_E e (hJE e h))
    have hJsub : (J.toFinset : Set MatElem) ⊆ (E'.toFinset : Set MatElem) := fun e he ↦
      List.mem_toFinset.mpr (hJE e (List.mem_toFinset.mp he))
    have hunion : ((CB ++ J).toFinset : Set MatElem) =
        (J.toFinset : Set MatElem) ∪ (CB.toFinset : Set MatElem) := by
      ext e; simp [or_comm]
    rw [hN_rk_eq (CB ++ J) hCBJ, hrB_eq, hunion,
      Matroid.indep_iff_eRk_eq_encard_of_finite (Finset.finite_toSet J.toFinset)]
    have heq := hM₂_eRk (J.toFinset : Set MatElem) hJsub
    have hcard : (J.toFinset : Set MatElem).encard = (J.length : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hJnd]
    rw [hcard]
    constructor
    · intro h
      have hcast : (N.rk ((J.toFinset : Set MatElem) ∪ (CB.toFinset : Set MatElem)) : ℕ∞) =
          (J.length : ℕ∞) + (N.rk (CB.toFinset : Set MatElem) : ℕ∞) := by
        rw [h, Nat.cast_add, add_comm]
      rw [hcast] at heq
      cases hM : M₂.eRk (J.toFinset : Set MatElem) with
      | top =>
        rw [hM, top_add, ← Nat.cast_add] at heq
        exact absurd heq (ENat.top_ne_natCast _)
      | coe m =>
        rw [hM, ← Nat.cast_add, ← Nat.cast_add] at heq
        have hm := Nat.cast_injective heq
        congr 1; omega
    · intro h
      rw [h, ← Nat.cast_add, add_comm] at heq
      exact Nat.cast_injective heq.symm
  -- Loop invariant for `gf4MatInterStep`:
  let Inv (k : ℕ) (st : SepState) : Prop :=
    List.Sublist st.2 E' ∧
    Cslib.Algorithms.Lean.Matroid.IsCommonIndep M₁ M₂ st.2.toFinset ∧
    match st.1 with
    | none => st.2.length = k
    | some Z =>
        List.Sublist Z E' ∧
        (st.2.toFinset.card : ℕ∞) =
          M₁.eRk (Z.toFinset : Set MatElem) +
            M₂.eRk ((E'.toFinset \ Z.toFinset : Finset MatElem) : Set MatElem)
  have hInv : ∀ k, Inv k ((gf4MatInterStep par)^[k] (none, [])) := by
    intro k; induction k with
    | zero =>
      refine ⟨List.nil_sublist E', ?_, rfl⟩
      simp [Cslib.Algorithms.Lean.Matroid.isCommonIndep_empty]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (gf4MatInterStep par)^[k] (none, [])
      obtain ⟨hsubI, hciI, hopt⟩ := ih
      have hInd : st.2.Nodup := hE'_nd.sublist hsubI
      have hIE : ∀ e ∈ st.2, e ∈ E' := fun e he ↦ hsubI.subset he
      have hIE_fin : st.2.toFinset ⊆ E'.toFinset := fun e he ↦
        List.mem_toFinset.mpr (hIE e (List.mem_toFinset.mp he))
      cases hst1 : st.1 with
      | some Z =>
        rw [hst1] at hopt
        have hstep : gf4MatInterStep par st = (some Z, st.2) := by
          unfold gf4MatInterStep; simp [hst1]
        rw [hstep]
        exact ⟨hsubI, hciI, hopt⟩
      | none =>
        rw [hst1] at hopt
        let I := st.2
        let ind1 (J : List MatElem) : Bool := decide (gf4ColRank G V (CA ++ J) = rA + J.length)
        let ind2 (J : List MatElem) : Bool := decide (gf4ColRank G V (CB ++ J) = rB + J.length)
        let srcs := E'.filter fun y ↦ !(decide (y ∈ I)) && ind1 (y :: I)
        let tgts := E'.filter fun y ↦ !(decide (y ∈ I)) && ind2 (y :: I)
        let arcs := E'.flatMap fun u ↦
          (E'.filter fun v ↦
            (decide (u ∈ I) && !(decide (v ∈ I)) &&
              ind1 (v :: I.filter fun z ↦ decide (z ≠ u))) ||
            (!(decide (u ∈ I)) && decide (v ∈ I) &&
              ind2 (u :: I.filter fun z ↦ decide (z ≠ v)))).map fun v ↦ (u, v)
        have hsrc_iff : ∀ y, decide (y ∈ srcs) = true ↔
            Cslib.Algorithms.Lean.Matroid.IsExchSource M₁ E'.toFinset I.toFinset y := by
          intro y
          simp only [decide_eq_true_eq, srcs, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, ind1,
            Cslib.Algorithms.Lean.Matroid.IsExchSource, Finset.mem_sdiff, List.mem_toFinset]
          constructor
          · rintro ⟨hyE, hyI, h1⟩
            have hnd' : (y :: I).Nodup := List.nodup_cons.mpr ⟨hyI, hInd⟩
            have hsub' : ∀ e ∈ y :: I, e ∈ E' := fun e he ↦
              (List.mem_cons.mp he).elim (fun h ↦ h ▸ hyE) (hIE e)
            have hind := (hind1_iff (y :: I) hnd' hsub').mp h1
            exact ⟨⟨hyE, hyI⟩, by simpa using hind⟩
          · rintro ⟨⟨hyE, hyI⟩, hind⟩
            have hnd' : (y :: I).Nodup := List.nodup_cons.mpr ⟨hyI, hInd⟩
            have hsub' : ∀ e ∈ y :: I, e ∈ E' := fun e he ↦
              (List.mem_cons.mp he).elim (fun h ↦ h ▸ hyE) (hIE e)
            exact ⟨hyE, hyI, (hind1_iff (y :: I) hnd' hsub').mpr (by simpa using hind)⟩
        have htgt_iff : ∀ y, decide (y ∈ tgts) = true ↔
            Cslib.Algorithms.Lean.Matroid.IsExchSink M₂ E'.toFinset I.toFinset y := by
          intro y
          simp only [decide_eq_true_eq, tgts, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, ind2,
            Cslib.Algorithms.Lean.Matroid.IsExchSink, Finset.mem_sdiff, List.mem_toFinset]
          constructor
          · rintro ⟨hyE, hyI, h2⟩
            have hnd' : (y :: I).Nodup := List.nodup_cons.mpr ⟨hyI, hInd⟩
            have hsub' : ∀ e ∈ y :: I, e ∈ E' := fun e he ↦
              (List.mem_cons.mp he).elim (fun h ↦ h ▸ hyE) (hIE e)
            have hind := (hind2_iff (y :: I) hnd' hsub').mp h2
            exact ⟨⟨hyE, hyI⟩, by simpa using hind⟩
          · rintro ⟨⟨hyE, hyI⟩, hind⟩
            have hnd' : (y :: I).Nodup := List.nodup_cons.mpr ⟨hyI, hInd⟩
            have hsub' : ∀ e ∈ y :: I, e ∈ E' := fun e he ↦
              (List.mem_cons.mp he).elim (fun h ↦ h ▸ hyE) (hIE e)
            exact ⟨hyE, hyI, (hind2_iff (y :: I) hnd' hsub').mpr (by simpa using hind)⟩
        have harc_iff : ∀ u v, decide ((u, v) ∈ arcs) = true ↔
            Cslib.Algorithms.Lean.Matroid.IsExchArc M₁ M₂ E'.toFinset I.toFinset u v := by
          intro u v
          have hfilt_eq : ∀ a : MatElem,
              (I.filter fun z ↦ decide (z ≠ a)).toFinset = I.toFinset.erase a := fun a ↦ by
            ext z; simp [and_comm]
          have hcons_filt : ∀ a b : MatElem,
              ((b :: I.filter fun z ↦ decide (z ≠ a)).toFinset : Set MatElem) =
                ((insert b (I.toFinset.erase a) : Finset MatElem) : Set MatElem) := fun a b ↦ by
            rw [List.toFinset_cons, hfilt_eq]
          simp only [decide_eq_true_eq, arcs, List.mem_flatMap, List.mem_map, List.mem_filter,
            Prod.mk.injEq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, ind1, ind2, Cslib.Algorithms.Lean.Matroid.IsExchArc,
            Finset.mem_sdiff, List.mem_toFinset]
          constructor
          · rintro ⟨u', hu'E, v', ⟨hv'E, hcond⟩, rfl, rfl⟩
            rcases hcond with ⟨⟨huI, hvI⟩, h1⟩ | ⟨⟨huI, hvI⟩, h2⟩
            · left
              have hnd' : (v' :: I.filter fun z ↦ decide (z ≠ u')).Nodup :=
                List.nodup_cons.mpr ⟨fun hm ↦ hvI (List.mem_filter.mp hm).1, hInd.filter _⟩
              have hsub' : ∀ e ∈ v' :: I.filter fun z ↦ decide (z ≠ u'), e ∈ E' := fun e he ↦
                (List.mem_cons.mp he).elim (fun h ↦ h ▸ hv'E)
                  (fun h ↦ hIE e (List.mem_filter.mp h).1)
              have hind := (hind1_iff _ hnd' hsub').mp h1
              rw [hcons_filt] at hind
              exact ⟨huI, ⟨hv'E, hvI⟩, hind⟩
            · right
              have hnd' : (u' :: I.filter fun z ↦ decide (z ≠ v')).Nodup :=
                List.nodup_cons.mpr ⟨fun hm ↦ huI (List.mem_filter.mp hm).1, hInd.filter _⟩
              have hsub' : ∀ e ∈ u' :: I.filter fun z ↦ decide (z ≠ v'), e ∈ E' := fun e he ↦
                (List.mem_cons.mp he).elim (fun h ↦ h ▸ hu'E)
                  (fun h ↦ hIE e (List.mem_filter.mp h).1)
              have hind := (hind2_iff _ hnd' hsub').mp h2
              rw [hcons_filt] at hind
              exact ⟨⟨hu'E, huI⟩, hvI, hind⟩
          · rintro (⟨huI, ⟨hvE, hvI⟩, hind⟩ | ⟨⟨huE, huI⟩, hvI, hind⟩)
            · refine ⟨u, hIE u huI, v, ⟨hvE, Or.inl ⟨⟨huI, hvI⟩, ?_⟩⟩, rfl, rfl⟩
              have hnd' : (v :: I.filter fun z ↦ decide (z ≠ u)).Nodup :=
                List.nodup_cons.mpr ⟨fun hm ↦ hvI (List.mem_filter.mp hm).1, hInd.filter _⟩
              have hsub' : ∀ e ∈ v :: I.filter fun z ↦ decide (z ≠ u), e ∈ E' := fun e he ↦
                (List.mem_cons.mp he).elim (fun h ↦ h ▸ hvE)
                  (fun h ↦ hIE e (List.mem_filter.mp h).1)
              exact (hind1_iff _ hnd' hsub').mpr (by rw [hcons_filt]; exact hind)
            · refine ⟨u, huE, v, ⟨hIE v hvI, Or.inr ⟨⟨huI, hvI⟩, ?_⟩⟩, rfl, rfl⟩
              have hnd' : (u :: I.filter fun z ↦ decide (z ≠ v)).Nodup :=
                List.nodup_cons.mpr ⟨fun hm ↦ huI (List.mem_filter.mp hm).1, hInd.filter _⟩
              have hsub' : ∀ e ∈ u :: I.filter fun z ↦ decide (z ≠ v), e ∈ E' := fun e he ↦
                (List.mem_cons.mp he).elim (fun h ↦ h ▸ huE)
                  (fun h ↦ hIE e (List.mem_filter.mp h).1)
              exact (hind2_iff _ hnd' hsub').mpr (by rw [hcons_filt]; exact hind)
        have hwalk_iff : ∀ q : List MatElem,
            Cslib.Reachability.IsSrcTgtWalk E' (fun u v ↦ decide ((u, v) ∈ arcs))
              (fun u ↦ decide (u ∈ srcs)) (fun u ↦ decide (u ∈ tgts)) q ↔
            Cslib.Algorithms.Lean.Matroid.IsExchAugWalk M₁ M₂ E'.toFinset I.toFinset q := by
          intro q
          simp only [Cslib.Reachability.IsSrcTgtWalk, Cslib.Reachability.IsWalk,
            Cslib.Algorithms.Lean.Matroid.IsExchAugWalk, Cslib.Algorithms.Lean.Matroid.IsExchWalk,
            hsrc_iff, htgt_iff, harc_iff, List.mem_toFinset]
        set res := gf4FindWalk E' srcs tgts arcs
        have hfw := gf4FindWalk_eq_findWalk E' srcs tgts arcs
        cases hres1 : res.1 with
        | true =>
          have hstep : gf4MatInterStep par st =
              (none, E'.filter fun e ↦ decide (e ∈ I) != decide (e ∈ res.2)) := by
            change st.1.elim
              (if res.1 then (none, E'.filter fun e ↦ decide (e ∈ I) != decide (e ∈ res.2))
               else (some (E'.filter fun e ↦ !(decide (e ∈ res.2))), I))
              (fun Z ↦ (some Z, st.2)) = _
            rw [hst1, Option.elim_none, hres1]; rfl
          rw [hstep]
          have hfw_inl : Cslib.Reachability.findWalk E' (fun u v ↦ decide ((u, v) ∈ arcs))
              (fun u ↦ decide (u ∈ srcs)) (fun u ↦ decide (u ∈ tgts)) = Sum.inl res.2 := by
            simpa [res, hres1] using hfw.symm
          have hshort_r := Cslib.Reachability.isShortestSrcTgtWalk_of_findWalk_eq_inl hfw_inl
          have hshort : Cslib.Algorithms.Lean.Matroid.IsShortestExchAugWalk M₁ M₂
              E'.toFinset I.toFinset res.2 :=
            ⟨(hwalk_iff res.2).mp hshort_r.1,
              fun q hq ↦ hshort_r.2 q ((hwalk_iff q).mpr hq)⟩
          obtain ⟨_, hci', hcard'⟩ := hshort.augment hIE_fin
          let I' := E'.filter fun e ↦ decide (e ∈ I) != decide (e ∈ res.2)
          have hI'_toFinset : I'.toFinset = symmDiff I.toFinset res.2.toFinset := by
            ext e
            simp only [I', List.mem_toFinset, List.mem_filter, Finset.mem_symmDiff, bne_iff_ne,
              ne_eq, decide_eq_decide]
            by_cases heE : e ∈ E'
            · simp only [heE, true_and]; tauto
            · have heI : e ∉ I := fun h ↦ heE (hIE e h)
              have hep : e ∉ res.2 := fun h ↦ heE (hshort_r.1.choose_spec.2.2.1 e h)
              simp [heE, heI, hep]
          have hI'_nd : I'.Nodup := hE'_nd.filter _
          refine ⟨List.filter_sublist, hI'_toFinset ▸ hci', ?_⟩
          have h1 : I'.length = I'.toFinset.card := (List.toFinset_card_of_nodup hI'_nd).symm
          have h2 : I.toFinset.card = I.length := List.toFinset_card_of_nodup hInd
          rw [h1, hI'_toFinset, hcard', h2, hopt]
        | false =>
          have hstep : gf4MatInterStep par st =
              (some (E'.filter fun e ↦ !(decide (e ∈ res.2))), I) := by
            change st.1.elim
              (if res.1 then (none, E'.filter fun e ↦ decide (e ∈ I) != decide (e ∈ res.2))
               else (some (E'.filter fun e ↦ !(decide (e ∈ res.2))), I))
              (fun Z ↦ (some Z, st.2)) = _
            rw [hst1, Option.elim_none, hres1]; rfl
          rw [hstep]
          have hfw_inr : Cslib.Reachability.findWalk E' (fun u v ↦ decide ((u, v) ∈ arcs))
              (fun u ↦ decide (u ∈ srcs)) (fun u ↦ decide (u ∈ tgts)) = Sum.inr res.2 := by
            simpa [res, hres1] using hfw.symm
          obtain ⟨hR_sub, hR_src, hR_arc, hR_tgt⟩ :=
            Cslib.Reachability.isSrcTgtSeparator_of_findWalk_eq_inr hfw_inr
          have hcard_eq := Cslib.Algorithms.Lean.Matroid.card_eq_eRk_add_eRk_of_closed
            hIE_fin hciI
            (fun y hy hind ↦ List.mem_toFinset.mpr
              (hR_src y (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)
                ((hsrc_iff y).mpr ⟨hy, hind⟩)))
            (fun y hy hind ↦ by
              have h1 := hR_tgt y (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)
              have h2 := (htgt_iff y).mpr ⟨Finset.mem_sdiff.mpr
                ⟨List.mem_toFinset.mpr (hR_sub y (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)),
                  (Finset.mem_sdiff.mp hy).2⟩, hind⟩
              exact Bool.false_ne_true (h1.symm.trans h2))
            (fun x hx y hy hind ↦ List.mem_toFinset.mpr
              (hR_arc x (List.mem_toFinset.mp (Finset.mem_inter.mp hx).1)
                y (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)
                ((harc_iff x y).mpr (Or.inl ⟨(Finset.mem_inter.mp hx).2, hy, hind⟩))))
            (fun y hy x hx hind ↦ List.mem_toFinset.mpr
              (hR_arc y (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)
                x (hIE x (List.mem_toFinset.mp hx))
                ((harc_iff y x).mpr (Or.inr ⟨Finset.mem_sdiff.mpr
                  ⟨List.mem_toFinset.mpr
                    (hR_sub y (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)),
                    (Finset.mem_sdiff.mp hy).2⟩, hx, hind⟩))))
          let Z := E'.filter fun e ↦ !(decide (e ∈ res.2))
          have hZ_eq : Z.toFinset = E'.toFinset \ res.2.toFinset := by
            ext e; simp [Z]
          have hEZ_eq : E'.toFinset \ Z.toFinset = res.2.toFinset := by
            ext e; simp only [hZ_eq, Finset.mem_sdiff, List.mem_toFinset]
            constructor
            · rintro ⟨heE, hnot⟩; by_contra h; exact hnot ⟨heE, h⟩
            · intro h; exact ⟨hR_sub e h, fun hc ↦ hc.2 h⟩
          refine ⟨hsubI, hciI, List.filter_sublist, ?_⟩
          change (I.toFinset.card : ℕ∞) =
            M₁.eRk (Z.toFinset : Set MatElem) +
              M₂.eRk ((E'.toFinset \ Z.toFinset : Finset MatElem) : Set MatElem)
          rw [hEZ_eq, hZ_eq]
          exact hcard_eq
  -- After `E'.length + 1` steps, `fin.1` MUST be `some Z`:
  set fin := (gf4MatInterStep par)^[E'.length + 1] (none, [])
  obtain ⟨hfin_subI, hfin_ci, hfin_opt⟩ := hInv (E'.length + 1)
  have hfin_some : ∃ Z, fin.1 = some Z := by
    cases h : fin.1 with
    | some Z => exact ⟨Z, rfl⟩
    | none =>
      rw [h] at hfin_opt
      have hopt' : fin.2.length = E'.length + 1 := hfin_opt
      have hle : fin.2.length ≤ E'.length := hfin_subI.length_le
      omega
  obtain ⟨Z, hZ_eq⟩ := hfin_some
  rw [hZ_eq] at hfin_opt
  obtain ⟨hZ_sub, hI_eq_eRk⟩ := hfin_opt
  -- Weak duality against `Z*` built from `Xstar`:
  let Zstar : Finset MatElem := E'.toFinset.filter fun e ↦
    ∃ h : e.2 ∈ G.vertices, (⟨e.2, h⟩ : VG) ∈ Xstar
  have hZstar_sub : Zstar ⊆ E'.toFinset := Finset.filter_subset _ _
  have hI_sub_E' : fin.2.toFinset ⊆ E'.toFinset := fun e he ↦
    List.mem_toFinset.mpr (hfin_subI.subset (List.mem_toFinset.mp he))
  have hweak := hfin_ci.card_le_eRk_add_eRk hI_sub_E' Zstar
  rw [hI_eq_eRk] at hweak
  -- Lift `eRk` inequality on `(M₁, M₂)` back to `N.rk`:
  have hZ_sub_set : (Z.toFinset : Set MatElem) ⊆ (E'.toFinset : Set MatElem) := fun e he ↦
    List.mem_toFinset.mpr (hZ_sub.subset (List.mem_toFinset.mp he))
  have hEZ_sub_set : ((E'.toFinset \ Z.toFinset : Finset MatElem) : Set MatElem) ⊆
      (E'.toFinset : Set MatElem) := fun e he ↦
    Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).1
  have hZstar_sub_set : (Zstar : Set MatElem) ⊆ (E'.toFinset : Set MatElem) := hZstar_sub
  have hEZstar_sub_set : ((E'.toFinset \ Zstar : Finset MatElem) : Set MatElem) ⊆
      (E'.toFinset : Set MatElem) := fun e he ↦
    Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).1
  have hU_le : N.rk ((Z.toFinset : Set MatElem) ∪ (CA.toFinset : Set MatElem)) +
        N.rk (((E'.toFinset \ Z.toFinset : Finset MatElem) : Set MatElem) ∪
          (CB.toFinset : Set MatElem)) ≤
      N.rk ((Zstar : Set MatElem) ∪ (CA.toFinset : Set MatElem)) +
        N.rk (((E'.toFinset \ Zstar : Finset MatElem) : Set MatElem) ∪
          (CB.toFinset : Set MatElem)) := by
    have hadd : (N.rk ((Z.toFinset : Set MatElem) ∪ (CA.toFinset : Set MatElem)) : ℕ∞) +
        (N.rk (((E'.toFinset \ Z.toFinset : Finset MatElem) : Set MatElem) ∪
          (CB.toFinset : Set MatElem)) : ℕ∞) ≤
        (N.rk ((Zstar : Set MatElem) ∪ (CA.toFinset : Set MatElem)) : ℕ∞) +
        (N.rk (((E'.toFinset \ Zstar : Finset MatElem) : Set MatElem) ∪
          (CB.toFinset : Set MatElem)) : ℕ∞) := by
      rw [← hM₁_eRk _ hZ_sub_set, ← hM₂_eRk _ hEZ_sub_set,
        ← hM₁_eRk _ hZstar_sub_set, ← hM₂_eRk _ hEZstar_sub_set]
      calc (M₁.eRk _ + (N.rk (CA.toFinset : Set MatElem) : ℕ∞)) +
              (M₂.eRk _ + (N.rk (CB.toFinset : Set MatElem) : ℕ∞))
          = (M₁.eRk (Z.toFinset : Set MatElem) +
              M₂.eRk ((E'.toFinset \ Z.toFinset : Finset MatElem) : Set MatElem)) +
              ((N.rk (CA.toFinset : Set MatElem) : ℕ∞) +
                (N.rk (CB.toFinset : Set MatElem) : ℕ∞)) := by ac_rfl
        _ ≤ (M₁.eRk (Zstar : Set MatElem) +
              M₂.eRk ((E'.toFinset \ Zstar : Finset MatElem) : Set MatElem)) +
              ((N.rk (CA.toFinset : Set MatElem) : ℕ∞) +
                (N.rk (CB.toFinset : Set MatElem) : ℕ∞)) := add_le_add hweak le_rfl
        _ = (M₁.eRk _ + (N.rk (CA.toFinset : Set MatElem) : ℕ∞)) +
              (M₂.eRk _ + (N.rk (CB.toFinset : Set MatElem) : ℕ∞)) := by ac_rfl
    exact_mod_cast hadd
  -- Bridge `N.rk S` to `finrank_stdBasis_union_cols (mixedGF4Matrix G.toMixedGraph)`:
  let liftSet (S : Set MatElem) : Set (Bool × VG) := {p | (p.1, p.2.1) ∈ S}
  have hN_rk_bridge : ∀ S : Set MatElem, S ⊆ (E_all.toFinset : Set MatElem) →
      N.rk S = ({v : VG | (false, v) ∈ liftSet S}).ncard +
        (mixedGF4Matrix G.toMixedGraph).blockRank
          ({v : VG | (false, v) ∈ liftSet S})ᶜ
          {v : VG | (true, v) ∈ liftSet S} := by
    intro S hS
    have hfinS : Module.Finite GF4
        (Submodule.span GF4 (colVec '' (S ∩ (E_all.toFinset : Set MatElem)))) :=
      inferInstance
    rw [Matroid.vectorMatroid_rk_eq_finrank GF4 colVec, Set.inter_eq_left.mpr hS]
    rw [← finrank_stdBasis_union_cols (mixedGF4Matrix G.toMixedGraph) (liftSet S)]
    let φ : (Fin V.length → GF4) ≃ₗ[GF4] (VG → GF4) :=
      LinearEquiv.funCongrLeft GF4 GF4 idxEquiv.symm
    have hφ : ∀ (f : Fin V.length → GF4) (u : VG), φ f u = f (idxEquiv.symm u) := fun _ _ ↦ rfl
    have hcol : ∀ (b : Bool) (v : VG),
        φ (colVec (b, v.1)) =
          if b then fun u ↦ mixedGF4Matrix G.toMixedGraph u v else Pi.single v (1 : GF4) := by
      intro b v
      funext u
      rw [hφ]
      change (gf4MatCol G V (b, v.1)).getD (idxEquiv.symm u).1 0 = _
      have hu_eq : V[(idxEquiv.symm u).1] = u.1 :=
        congrArg Subtype.val (idxEquiv.apply_symm_apply u)
      cases b with
      | true =>
        simp only [gf4MatCol, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
          Option.getD_some, List.getElem_map, hu_eq]
        exact gf4Entry_eq_mixedGF4Matrix G u v
      | false =>
        simp only [gf4MatCol, Bool.false_eq_true, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
          Option.getD_some, List.getElem_map, hu_eq, Pi.single_apply]
        by_cases huv : u = v
        · subst huv; simp; rfl
        · have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
          simp [huv, hne]; rfl
    have hmap_eq : (Submodule.span GF4 (colVec '' S)).map φ.toLinearMap =
        Submodule.span GF4 ((fun e : Bool × VG ↦
          if e.1 then fun u ↦ mixedGF4Matrix G.toMixedGraph u e.2
          else Pi.single e.2 (1 : GF4)) '' liftSet S) := by
      rw [Submodule.map_span]
      congr 1; ext f; constructor
      · rintro ⟨_, ⟨⟨b, v⟩, hvS, rfl⟩, rfl⟩
        have hvV : v ∈ V := (hmem_E_all (b, v)).mp (List.mem_toFinset.mp (hS hvS))
        have hvG : v ∈ G.vertices := (hV_mem v).mp hvV
        exact ⟨(b, ⟨v, hvG⟩), hvS, (hcol b ⟨v, hvG⟩).symm⟩
      · rintro ⟨⟨b, v⟩, hvS, rfl⟩
        exact ⟨colVec (b, v.1), ⟨(b, v.1), hvS, rfl⟩, hcol b v⟩
    rw [← hmap_eq, φ.finrank_map_eq]
  -- Evaluate all four sets:
  let U_set : Set MatElem := (Z.toFinset : Set MatElem) ∪ (CA.toFinset : Set MatElem)
  let W_set : Set MatElem :=
    ((E'.toFinset \ Z.toFinset : Finset MatElem) : Set MatElem) ∪ (CB.toFinset : Set MatElem)
  let Ustar : Set MatElem := (Zstar : Set MatElem) ∪ (CA.toFinset : Set MatElem)
  let Wstar : Set MatElem :=
    ((E'.toFinset \ Zstar : Finset MatElem) : Set MatElem) ∪ (CB.toFinset : Set MatElem)
  have hsubE_all : ∀ S : Set MatElem, S ⊆ (E'.toFinset : Set MatElem) →
      S ⊆ (E_all.toFinset : Set MatElem) := fun S hS e he ↦
    List.mem_toFinset.mpr (hE'_sub_E e (List.mem_toFinset.mp (hS he)))
  have hCA_sub_set : (CA.toFinset : Set MatElem) ⊆ (E_all.toFinset : Set MatElem) := fun e he ↦
    List.mem_toFinset.mpr (hCA_sub_E e (List.mem_toFinset.mp he))
  have hCB_sub_set : (CB.toFinset : Set MatElem) ⊆ (E_all.toFinset : Set MatElem) := fun e he ↦
    List.mem_toFinset.mpr (hCB_sub_E e (List.mem_toFinset.mp he))
  have hU_sub_E : U_set ⊆ (E_all.toFinset : Set MatElem) :=
    Set.union_subset (hsubE_all _ hZ_sub_set) hCA_sub_set
  have hW_sub_E : W_set ⊆ (E_all.toFinset : Set MatElem) :=
    Set.union_subset (hsubE_all _ hEZ_sub_set) hCB_sub_set
  have hUs_sub_E : Ustar ⊆ (E_all.toFinset : Set MatElem) :=
    Set.union_subset (hsubE_all _ hZstar_sub_set) hCA_sub_set
  have hWs_sub_E : Wstar ⊆ (E_all.toFinset : Set MatElem) :=
    Set.union_subset (hsubE_all _ hEZstar_sub_set) hCB_sub_set
  have hU_compl_W : ∀ (b : Bool) (v : VG), (b, v.1) ∈ W_set ↔ (b, v.1) ∉ U_set := by
    intro b v
    have hvV : v.1 ∈ V := (hV_mem v.1).mpr v.2
    simp only [W_set, U_set, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff, List.mem_toFinset,
      hmem_E', hmem_CA, hmem_CB, hvV, true_and]
    by_cases hvA : v.1 ∈ A
    · have hvB : v.1 ∉ B := hAB v.1 hvA
      simp [hvA, hvB]
    · by_cases hvB : v.1 ∈ B
      · have hnotZ : (b, v.1) ∉ Z := fun h ↦ ((hmem_E' _).mp (hZ_sub.subset h)).2.2 hvB
        simp [hvA, hvB, hnotZ]
      · simp [hvA, hvB]
  have hUstar_mem : ∀ (b : Bool) (v : VG), (b, v.1) ∈ Ustar ↔ v ∈ Xstar := by
    intro b v
    have hvV : v.1 ∈ V := (hV_mem v.1).mpr v.2
    simp only [Ustar, Zstar, Set.mem_union, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset,
      hmem_E', hmem_CA, hvV, true_and]
    constructor
    · rintro (⟨⟨_, _⟩, _, hvX⟩ | hvA)
      · exact hvX
      · exact hXstar_A v hvA
    · intro hvX
      by_cases hvA : v.1 ∈ A
      · exact Or.inr hvA
      · exact Or.inl ⟨⟨hvA, fun hvB ↦ hXstar_B v hvB hvX⟩, v.2, hvX⟩
  have hWstar_mem : ∀ (b : Bool) (v : VG), (b, v.1) ∈ Wstar ↔ v ∉ Xstar := by
    intro b v
    have hvV : v.1 ∈ V := (hV_mem v.1).mpr v.2
    simp only [Wstar, Zstar, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter,
      List.mem_toFinset, hmem_E', hmem_CB, hvV, true_and]
    constructor
    · rintro (⟨⟨hvA, hvB⟩, hnot⟩ | hvB)
      · intro hvX; exact hnot ⟨⟨hvA, hvB⟩, v.2, hvX⟩
      · exact hXstar_B v hvB
    · intro hvX
      by_cases hvB : v.1 ∈ B
      · exact Or.inr hvB
      · have hvA : v.1 ∉ A := fun h ↦ hvX (hXstar_A v h)
        exact Or.inl ⟨⟨hvA, hvB⟩, fun h ↦ hvX h.2.2⟩
  let X₁ : Set VG := {v | (false, v) ∈ liftSet U_set}
  let X₂ : Set VG := {v | (true, v) ∈ liftSet U_set}
  have hW₁_eq : {v : VG | (false, v) ∈ liftSet W_set} = X₁ᶜ := by
    ext v; exact hU_compl_W false v
  have hW₂_eq : {v : VG | (true, v) ∈ liftSet W_set} = X₂ᶜ := by
    ext v; exact hU_compl_W true v
  have hUs_eq : ∀ b, {v : VG | (b, v) ∈ liftSet Ustar} = Xstar := fun b ↦ by
    ext v; exact hUstar_mem b v
  have hWs_eq : ∀ b, {v : VG | (b, v) ∈ liftSet Wstar} = Xstarᶜ := fun b ↦ by
    ext v; exact hWstar_mem b v
  have hrkU := hN_rk_bridge U_set hU_sub_E
  have hrkW := hN_rk_bridge W_set hW_sub_E
  have hrkUs := hN_rk_bridge Ustar hUs_sub_E
  have hrkWs := hN_rk_bridge Wstar hWs_sub_E
  rw [hW₁_eq, hW₂_eq, compl_compl] at hrkW
  rw [hUs_eq false, hUs_eq true] at hrkUs
  rw [hWs_eq false, hWs_eq true, compl_compl] at hrkWs
  have hsum_card_X₁ : X₁.ncard + X₁ᶜ.ncard = Nat.card VG := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  have hsum_card_Xs : Xstar.ncard + Xstarᶜ.ncard = Nat.card VG := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  have hUs_cut : (mixedGF4Matrix G.toMixedGraph).blockRank Xstarᶜ Xstar =
      (mixedGF4Matrix G.toMixedGraph).cutRank Xstar := by
    rw [mixedGF4Matrix_blockRank_symm hacyc]; rfl
  have hWs_cut : (mixedGF4Matrix G.toMixedGraph).blockRank Xstar Xstarᶜ =
      (mixedGF4Matrix G.toMixedGraph).cutRank Xstar := rfl
  have h2w : (mixedGF4Matrix G.toMixedGraph).blockRank X₁ᶜ X₂ +
      (mixedGF4Matrix G.toMixedGraph).blockRank X₁ X₂ᶜ ≤ 2 * w := by
    change N.rk U_set = X₁.ncard + (mixedGF4Matrix G.toMixedGraph).blockRank X₁ᶜ X₂ at hrkU
    change N.rk U_set + N.rk W_set ≤ N.rk Ustar + N.rk Wstar at hU_le
    rw [hrkU, hrkW, hrkUs, hrkWs, hUs_cut, hWs_cut] at hU_le
    omega
  -- Identify `X := {v | v.1 ∈ gf4SepCut G V A B}` with `X₁ ∩ X₂`:
  have hX_eq : {v : VG | v.1 ∈ gf4SepCut G V A B} = X₁ ∩ X₂ := by
    ext v
    have hvV : v.1 ∈ V := (hV_mem v.1).mpr v.2
    simp only [gf4SepCut, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, hvV, true_and,
      Set.mem_inter_iff, X₁, X₂, liftSet, Set.mem_ofPred_eq, U_set, Set.mem_union, Finset.mem_coe,
      List.mem_toFinset]
    change ((false, v.1) ∈ CA ++ fin.1.getD [] ∧ (true, v.1) ∈ CA ++ fin.1.getD []) ↔ _
    rw [hZ_eq, Option.getD_some]
    simp [List.mem_append, or_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro v hvA
    rw [hX_eq]
    have hvV : v.1 ∈ V := (hV_mem v.1).mpr v.2
    exact ⟨Or.inr (List.mem_toFinset.mpr ((hmem_CA _).mpr ⟨hvV, hvA⟩)),
      Or.inr (List.mem_toFinset.mpr ((hmem_CA _).mpr ⟨hvV, hvA⟩))⟩
  · intro v hvB hvX
    rw [hX_eq] at hvX
    have hvV : v.1 ∈ V := (hV_mem v.1).mpr v.2
    have hnot : (false, v.1) ∉ U_set := (hU_compl_W false v).mp
      (Or.inr (List.mem_toFinset.mpr ((hmem_CB _).mpr ⟨hvV, hvB⟩)))
    exact hnot hvX.1
  · rw [hX_eq, Matrix.cutRank, Set.compl_inter]
    calc (mixedGF4Matrix G.toMixedGraph).blockRank (X₁ ∩ X₂) (X₁ᶜ ∪ X₂ᶜ)
        ≤ (mixedGF4Matrix G.toMixedGraph).blockRank (X₁ ∩ X₂) X₁ᶜ +
            (mixedGF4Matrix G.toMixedGraph).blockRank (X₁ ∩ X₂) X₂ᶜ :=
          blockRank_union_right_le _ _ _ _
      _ = (mixedGF4Matrix G.toMixedGraph).blockRank X₁ᶜ (X₁ ∩ X₂) +
            (mixedGF4Matrix G.toMixedGraph).blockRank (X₁ ∩ X₂) X₂ᶜ := by
          rw [mixedGF4Matrix_blockRank_symm hacyc (X₁ ∩ X₂) X₁ᶜ]
      _ ≤ (mixedGF4Matrix G.toMixedGraph).blockRank X₁ᶜ X₂ +
            (mixedGF4Matrix G.toMixedGraph).blockRank X₁ X₂ᶜ :=
          Nat.add_le_add
            (Matrix.blockRank_mono_right _ _ Set.inter_subset_right)
            (Matrix.blockRank_mono_left _ _ Set.inter_subset_left)
      _ ≤ 2 * w := h2w

/-- Bounded-growth invariant for `bfsIterStep` used in polynomial-time complexity bounds. -/
theorem bfsIterStep_iter_bounds (V srcs tgts : List MatElem) (arcs : List (MatElem × MatElem))
    (t : ℕ) :
    let st := (bfsIterStep V arcs tgts)^[t]
      (none, (V.filter fun u ↦ decide (u ∈ srcs)).map fun v ↦ (v, [v]))
    st.2.length ≤ (t + 1) * V.length ∧
    (∀ e ∈ st.2, e.1 ∈ V ∧ (∀ z ∈ e.2, z ∈ V) ∧ e.2.length ≤ t + 1) ∧
    (∀ w, st.1 = some w → (∀ z ∈ w, z ∈ V) ∧ w.length ≤ t + 1) := by
  induction t with
  | zero =>
    refine ⟨by simp only [Function.iterate_zero_apply, zero_add, one_mul, List.length_map]
               exact List.length_filter_le _ _,
      fun e he ↦ ?_, fun _ h ↦ nomatch h⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    have hvV := (List.mem_filter.mp hv).1
    exact ⟨hvV, fun z hz ↦ (List.mem_singleton.mp hz) ▸ hvV, le_rfl⟩
  | succ t iht =>
    obtain ⟨h1, h2, h3⟩ := iht
    rw [Function.iterate_succ_apply']
    set st := (bfsIterStep V arcs tgts)^[t]
      (none, (V.filter fun u ↦ decide (u ∈ srcs)).map fun v ↦ (v, [v]))
    unfold bfsIterStep
    cases hs1 : st.1 with
    | some w =>
      simp only [Option.elim_some]
      obtain ⟨hwV, hwl⟩ := h3 w hs1
      exact ⟨h1.trans (Nat.mul_le_mul_right _ (by omega)),
        fun e he ↦ ⟨(h2 e he).1, (h2 e he).2.1, (h2 e he).2.2.trans (by omega)⟩,
        fun w' hw' ↦ by cases hw'; exact ⟨hwV, hwl.trans (by omega)⟩⟩
    | none =>
      simp only [Option.elim_none]
      cases hfind : st.2.find? (fun e ↦ decide (e.1 ∈ tgts)) with
      | some e =>
        simp only [Option.elim_some]
        have he_mem := List.mem_of_find?_eq_some hfind
        exact ⟨h1.trans (Nat.mul_le_mul_right _ (by omega)),
          fun x hx ↦ ⟨(h2 x hx).1, (h2 x hx).2.1, (h2 x hx).2.2.trans (by omega)⟩,
          fun w' hw' ↦ by
            cases hw'; exact ⟨(h2 e he_mem).2.1, (h2 e he_mem).2.2.trans (by omega)⟩⟩
      | none =>
        simp only [Option.elim_none]
        split_ifs with hemp
        · exact ⟨h1.trans (Nat.mul_le_mul_right _ (by omega)),
            fun x hx ↦ ⟨(h2 x hx).1, (h2 x hx).2.1, (h2 x hx).2.2.trans (by omega)⟩,
            fun _ h ↦ nomatch h⟩
        · have hnw_len : (bfsNewPoly V arcs st.2).length ≤ V.length := by
            unfold bfsNewPoly; simp only [List.length_map]; exact List.length_filter_le _ _
          refine ⟨by rw [List.length_append]; nlinarith, fun x hx ↦ ?_, fun _ h ↦ nomatch h⟩
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact ⟨(h2 x hx1).1, (h2 x hx1).2.1, (h2 x hx1).2.2.trans (by omega)⟩
          · unfold bfsNewPoly at hx2
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx2
            obtain ⟨hvV, hcond⟩ := List.mem_filter.mp hv
            have hany : st.2.any (fun e ↦ decide ((e.1, v) ∈ arcs)) = true :=
              (Bool.and_eq_true _ _ ▸ hcond).2
            obtain ⟨e₀, he₀, hd₀⟩ := List.any_eq_true.mp hany
            have hsome : (st.2.find? fun e ↦ decide ((e.1, v) ∈ arcs)).isSome :=
              List.find?_isSome.mpr ⟨e₀, he₀, hd₀⟩
            obtain ⟨e, he_eq⟩ := Option.isSome_iff_exists.mp hsome
            have he_mem := List.mem_of_find?_eq_some he_eq
            simp only [he_eq, Option.getD_some]
            refine ⟨hvV, fun z hz ↦ ?_, ?_⟩
            · rcases List.mem_append.mp hz with hz1 | hz2
              · exact (h2 e he_mem).2.1 z hz1
              · rw [List.mem_singleton.mp hz2]; exact hvV
            · rw [List.length_append, List.length_singleton]
              have := (h2 e he_mem).2.2; omega

/-- Sublist invariant for `gf4MatInterStep` used in polynomial-time complexity bounds. -/
theorem gf4MatInterStep_iter_sublist (par : SepPar) (t : ℕ) :
    let st := (gf4MatInterStep par)^[t] (none, [])
    List.Sublist st.2 par.2.1 ∧ ∀ Z, st.1 = some Z → List.Sublist Z par.2.1 := by
  induction t with
  | zero => exact ⟨List.nil_sublist _, fun _ h ↦ nomatch h⟩
  | succ t iht =>
    rw [Function.iterate_succ_apply']
    set st := (gf4MatInterStep par)^[t] (none, [])
    unfold gf4MatInterStep
    cases hs1 : st.1 with
    | some Z =>
      simp only [Option.elim_some]
      exact ⟨iht.1, fun Z' hZ' ↦ by cases hZ'; exact iht.2 Z hs1⟩
    | none =>
      simp only [Option.elim_none]
      split_ifs
      · exact ⟨List.filter_sublist, fun _ h ↦ nomatch h⟩
      · exact ⟨iht.1, fun Z' hZ' ↦ by cases hZ'; exact List.filter_sublist⟩

end Papers.arxiv_2604_15274
