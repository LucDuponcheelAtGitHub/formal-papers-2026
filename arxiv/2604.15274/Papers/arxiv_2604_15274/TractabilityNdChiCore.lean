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

public import Papers.arxiv_2604_15274.ComplexityDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Inrank-Zero Maximal Independent Sets and Neighborhood-Diversity Branching (`arXiv:2604.15274`)

This module proves Claim 29 and the combinatorial correctness of the padded branching algorithm
underlying Theorem 24 (`paper.tex:1040–1070, 1513–1525`) of Antonio Lauerbach, Konstanty
Junosza-Szaniawski, Marie Diana Sieper, and Alexander Wolff, *"The Parameterized Complexity of
Coloring Mixed Graphs"* (`arXiv:2604.15274`), under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».IsMaximalIndepSetIn`: inclusion-maximal independent set of
  `G.underlyingGraph` contained in a vertex subset `S`.
* `Papers.«arxiv-2604.15274».solveNdPadded`, `ndPadExp`: padded branching decision procedure and
  padding exponent for `MixedColoring` parameterized by `nd(G) + k`.

## Main results

* `Papers.«arxiv-2604.15274».claim_mis0_coloring_property`: Claim 29 (`paper.tex:1056–1060`).
* `Papers.«arxiv-2604.15274».solveNdPadded_eq_true_iff`: soundness and completeness of
  `solveNdPadded` at padding `2 ^ ndPadExp x`.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Claim 29 (`\label{claim:mis0-coloring-property}`) -/

/-- `I` is an inclusion-maximal independent set of `G.underlyingGraph` contained in `S`. -/
@[expose] def IsMaximalIndepSetIn {V : Type*} (G : MixedGraph V) (S I : Set V) : Prop :=
  I ⊆ S ∧ G.underlyingGraph.IsIndepSet I ∧
    ∀ J : Set V, J ⊆ S → G.underlyingGraph.IsIndepSet J → I ⊆ J → J = I

/-- On a finite mixed graph, `v ∈ G.layer 0` iff `v` has no incoming arcs. -/
theorem mem_layer_zero_iff_no_inArc {V : Type*} [Finite V] {G : MixedGraph V} (v : V) :
    v ∈ G.layer 0 ↔ ∀ u : V, ¬ G.Arc u v := by
  simp only [MixedGraph.mem_layer_iff]
  constructor
  · intro h0 u harc
    have hpath : (MixedGraph.DirWalk.cons harc MixedGraph.DirWalk.nil).IsDirPath := by
      simp [MixedGraph.DirWalk.isDirPath_iff_nodup, harc.ne]
    have hle := hpath.length_le_inrank
    simp only [MixedGraph.DirWalk.length_cons, MixedGraph.DirWalk.length_nil] at hle
    omega
  · intro hno
    obtain ⟨u, p, _, hlen⟩ := G.exists_isDirPath_inrank v
    cases p with
    | nil => exact hlen.symm
    | cons harc q =>
      cases q with
      | nil => exact (hno u harc).elim
      | cons h2 r =>
        have hlast : ∀ {a b : V} (w : G.DirWalk a b), 0 < w.length → ∃ x, G.Arc x b := by
          intro a b w
          induction w with
          | nil => intro h; simp at h
          | cons h1 r' ih =>
            cases r' with
            | nil => intro _; exact ⟨_, h1⟩
            | cons _ _ => intro _; exact ih (by simp)
        obtain ⟨x, hx⟩ := hlast (.cons harc (.cons h2 r)) (by simp)
        exact (hno x hx).elim

private theorem exists_maximal_indepSet_superset {V : Type*} [Finite V] (G : MixedGraph V)
    (S I₀ : Set V) (hsub : I₀ ⊆ S) (hind : G.underlyingGraph.IsIndepSet I₀) :
    ∃ I : Set V, I₀ ⊆ I ∧ IsMaximalIndepSetIn G S I := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let cand : Finset (Finset V) :=
    Finset.univ.filter fun F : Finset V ↦
      I₀ ⊆ (F : Set V) ∧ (F : Set V) ⊆ S ∧ G.underlyingGraph.IsIndepSet (F : Set V)
  have hne : cand.Nonempty :=
    ⟨I₀.toFinset, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp, by simpa using hsub, by simpa using hind⟩⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image cand Finset.card hne
  obtain ⟨_, hI0F, hFS, hFind⟩ := Finset.mem_filter.mp hF_mem
  refine ⟨(F : Set V), hI0F, hFS, hFind, fun J hJS hJind hFJ ↦ ?_⟩
  have hJ_cand : J.toFinset ∈ cand := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hI0F.trans (by simpa using hFJ), by simpa using hJS, by simpa using hJind⟩
  have hle := hF_max J.toFinset hJ_cand
  have hsub_fs : F ⊆ J.toFinset := fun x hx ↦ Set.mem_toFinset.mpr (hFJ hx)
  have heq_fs : F = J.toFinset := Finset.eq_of_subset_of_card_le hsub_fs hle
  ext x
  simp [heq_fs]

private theorem properColoring_underlying_ne {V : Type*} {G : MixedGraph V} {k : ℕ}
    (c : G.ProperColoring k) {u v : V} (hadj : G.underlyingGraph.Adj u v) :
    c.color u ≠ c.color v := by
  rcases hadj with he | ha | har
  · exact c.valid_edge he
  · exact Fin.ne_of_lt (c.valid_arc ha)
  · exact (Fin.ne_of_lt (c.valid_arc har)).symm

/-- **Claim 29 (`\label{claim:mis0-coloring-property}`, `paper.tex:1056–1060, 1513–1519`)**:
(1) For every nonempty finite acyclic mixed graph `G`, there exists an optimal mixed coloring whose
first color class (`color 0`) is a maximal independent set in `G[V_0]` (`V_0 = G.layer 0`).
(2) `G.chromaticNumber = 0` when `V` is empty, and otherwise
`G.chromaticNumber = sInf {m | ∃ I, IsMaximalIndepSetIn G (G.layer 0) I ∧
  m = (G.induce Iᶜ).chromaticNumber + 1}` (with the minimum attained). -/
theorem claim_mis0_coloring_property {V : Type*} [Finite V] (G : MixedGraph V)
    (hacyc : G.IsAcyclic) :
    (∀ [Nonempty V], ∃ (hpos : 0 < G.chromaticNumber) (c : G.ProperColoring G.chromaticNumber),
      IsMaximalIndepSetIn G (G.layer 0) {v : V | c.color v = ⟨0, hpos⟩}) ∧
    (IsEmpty V → G.chromaticNumber = 0) ∧
    (Nonempty V →
      (∀ I : Set V, IsMaximalIndepSetIn G (G.layer 0) I →
        G.chromaticNumber ≤ (G.induce Iᶜ).chromaticNumber + 1) ∧
      (∃ I : Set V, IsMaximalIndepSetIn G (G.layer 0) I ∧
        G.chromaticNumber = (G.induce Iᶜ).chromaticNumber + 1) ∧
      G.chromaticNumber = sInf {m : ℕ | ∃ I : Set V,
        IsMaximalIndepSetIn G (G.layer 0) I ∧ m = (G.induce Iᶜ).chromaticNumber + 1}) := by
  classical
  have hpart1 : ∀ [Nonempty V],
      ∃ (hpos : 0 < G.chromaticNumber) (c : G.ProperColoring G.chromaticNumber),
        IsMaximalIndepSetIn G (G.layer 0) {v : V | c.color v = ⟨0, hpos⟩} := by
    intro hne
    obtain ⟨c₀⟩ := hacyc.colorable_chromaticNumber
    have hpos : 0 < G.chromaticNumber := by
      by_contra h0
      have h0' : G.chromaticNumber = 0 := by omega
      exact Fin.elim0 (h0' ▸ c₀.color (Classical.arbitrary V))
    let V₁ : Set V := {v : V | c₀.color v = ⟨0, hpos⟩}
    have hV₁_sub : V₁ ⊆ G.layer 0 := by
      intro v hv
      rw [mem_layer_zero_iff_no_inArc]
      intro u harc
      have hlt := c₀.valid_arc harc
      have hv0 : (c₀.color v).1 = 0 := congrArg Fin.val hv
      exact Nat.not_lt_zero (c₀.color u).1 (hv0 ▸ hlt)
    have hV₁_ind : G.underlyingGraph.IsIndepSet V₁ := fun _ hu _ hv _ hadj ↦
      properColoring_underlying_ne c₀ hadj (hu.trans hv.symm)
    obtain ⟨I, hV₁I, hI_mis⟩ := exists_maximal_indepSet_superset G (G.layer 0) V₁ hV₁_sub hV₁_ind
    let c : G.ProperColoring G.chromaticNumber :=
      { color := fun v ↦ if v ∈ I then ⟨0, hpos⟩ else c₀.color v
        valid_edge := fun {u v} he ↦ by
          by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
          · exact (hI_mis.2.1 hu hv he.ne (Or.inl he)).elim
          · simp only [hu, hv, ↓reduceIte]
            intro heq; exact hv (hV₁I heq.symm)
          · simp only [hu, hv, ↓reduceIte]
            intro heq; exact hu (hV₁I heq)
          · simp only [hu, hv, ↓reduceIte]
            exact c₀.valid_edge he
        valid_arc := fun {u v} ha ↦ by
          have hv_not : v ∉ I := fun hvI ↦
            ((mem_layer_zero_iff_no_inArc v).mp (hI_mis.1 hvI)) u ha
          simp only [hv_not, ↓reduceIte]
          by_cases hu : u ∈ I
          · simp only [hu, ↓reduceIte]
            exact Nat.lt_of_le_of_lt (Nat.zero_le _) (c₀.valid_arc ha)
          · simp only [hu, ↓reduceIte]
            exact c₀.valid_arc ha }
    refine ⟨hpos, c, ?_⟩
    have hcls : {v : V | c.color v = ⟨0, hpos⟩} = I := by
      ext v
      simp only [Set.mem_ofPred_eq, c]
      by_cases hv : v ∈ I
      · simp [hv]
      · simp only [hv, ↓reduceIte, iff_false]
        intro h0; exact hv (hV₁I h0)
    rwa [hcls]
  have hempty : IsEmpty V → G.chromaticNumber = 0 := fun _ ↦ by
    have h0 : G.Colorable 0 := ⟨{
      color := isEmptyElim
      valid_edge := fun {u} _ ↦ isEmptyElim u
      valid_arc := fun {u} _ ↦ isEmptyElim u }⟩
    exact Nat.eq_zero_of_le_zero (hacyc.chromaticNumber_le_iff.mpr h0)
  have hle_of_mis : ∀ I : Set V, IsMaximalIndepSetIn G (G.layer 0) I →
      G.chromaticNumber ≤ (G.induce Iᶜ).chromaticNumber + 1 := by
    intro I hI
    obtain ⟨c'⟩ := (hacyc.induce Iᶜ).colorable_chromaticNumber
    refine hacyc.chromaticNumber_le_iff.mpr ⟨{
      color := fun v ↦
        if hv : v ∈ I then ⟨0, Nat.succ_pos _⟩
        else (c'.color ⟨v, hv⟩).succ
      valid_edge := fun {u v} he ↦ by
        by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
        · exact (hI.2.1 hu hv he.ne (Or.inl he)).elim
        · simp only [hu, hv, ↓reduceDIte]; exact (Fin.succ_ne_zero _).symm
        · simp only [hu, hv, ↓reduceDIte]; exact Fin.succ_ne_zero _
        · simp only [hu, hv, ↓reduceDIte]
          intro heq
          exact c'.valid_edge (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) he (Fin.succ_injective _ heq)
      valid_arc := fun {u v} ha ↦ by
        have hv : v ∉ I := fun hvI ↦ ((mem_layer_zero_iff_no_inArc v).mp (hI.1 hvI)) u ha
        simp only [hv, ↓reduceDIte]
        by_cases hu : u ∈ I
        · simp only [hu, ↓reduceDIte]; exact Fin.succ_pos _
        · simp only [hu, ↓reduceDIte]
          exact Fin.succ_lt_succ_iff.mpr (c'.valid_arc (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) ha) }⟩
  refine ⟨fun {_} ↦ hpart1, hempty, fun hne ↦ ?_⟩
  have hex : ∃ I : Set V, IsMaximalIndepSetIn G (G.layer 0) I ∧
      G.chromaticNumber = (G.induce Iᶜ).chromaticNumber + 1 := by
    obtain ⟨hpos, c, hmis⟩ := @hpart1 hne
    let I : Set V := {v : V | c.color v = ⟨0, hpos⟩}
    have hge : (G.induce Iᶜ).chromaticNumber + 1 ≤ G.chromaticNumber := by
      have hcol : (G.induce Iᶜ).Colorable (G.chromaticNumber - 1) := ⟨{
        color := fun v ↦
          ⟨(c.color v.1).1 - 1, by
            have hne0 : (c.color v.1).1 ≠ 0 := fun h0 ↦ v.2 (Fin.ext h0)
            have hlt := (c.color v.1).2
            omega⟩
        valid_edge := fun {u v} he heq ↦ by
          have hu0 : (c.color u.1).1 ≠ 0 := fun h0 ↦ u.2 (Fin.ext h0)
          have hv0 : (c.color v.1).1 ≠ 0 := fun h0 ↦ v.2 (Fin.ext h0)
          have hval : (c.color u.1).1 - 1 = (c.color v.1).1 - 1 := congrArg Fin.val heq
          exact c.valid_edge (u := u.1) (v := v.1) he (Fin.ext (by omega))
        valid_arc := fun {u v} ha ↦ by
          have hu0 : (c.color u.1).1 ≠ 0 := fun h0 ↦ u.2 (Fin.ext h0)
          have hv0 : (c.color v.1).1 ≠ 0 := fun h0 ↦ v.2 (Fin.ext h0)
          have hlt := c.valid_arc ha
          change (c.color u.1).1 < (c.color v.1).1 at hlt
          exact Fin.lt_def.mpr (by dsimp only; omega) }⟩
      have hle' := (hacyc.induce Iᶜ).chromaticNumber_le_iff.mpr hcol
      omega
    exact ⟨I, hmis, le_antisymm (hle_of_mis I hmis) hge⟩
  refine ⟨hle_of_mis, hex, ?_⟩
  obtain ⟨I₀, hI₀_mis, hI₀_eq⟩ := hex
  refine le_antisymm ?_ (Nat.sInf_le ⟨I₀, hI₀_mis, hI₀_eq⟩)
  exact le_csInf ⟨G.chromaticNumber, I₀, hI₀_mis, hI₀_eq⟩
    fun m ⟨I, hI, hm⟩ ↦ hm ▸ hle_of_mis I hI

/-! ### 2. Twin Partition and Padded Layered Branching Solver -/

private theorem areTwins_trans {V : Type*} {H : SimpleGraph V} {a b c : V}
    (h1 : H.AreTwins a b) (h2 : H.AreTwins b c) (hac : a ≠ c) : H.AreTwins a c := by
  rw [SimpleGraph.areTwins_iff] at h1 h2 ⊢
  refine ⟨hac, fun w hwa hwc ↦ ?_⟩
  by_cases hwb : w = b
  · subst hwb
    have h1' := h1.2 c hac.symm h2.1.symm
    have h2' := h2.2 a h1.1 hac
    exact (H.adj_comm a w).trans (h2'.trans ((H.adj_comm c a).trans (h1'.trans (H.adj_comm w c))))
  · exact (h1.2 w hwa hwb).trans (h2.2 w hwb hwc)

/-- Order-preserving deduplication of a list of natural-number vertex identifiers. -/
@[expose] def ndDedup (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x ↦ if decide (x ∈ acc) then acc else acc ++ [x]) []

theorem mem_ndDedup_iff (l : List ℕ) (x : ℕ) : x ∈ ndDedup l ↔ x ∈ l := by
  have hgen : ∀ (xs acc : List ℕ),
      x ∈ xs.foldl (fun a y ↦ if decide (y ∈ a) then a else a ++ [y]) acc ↔ x ∈ acc ∨ x ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hy : y ∈ acc
      · simp only [hy, decide_true, ↓reduceIte]
        exact ⟨fun h ↦ h.elim Or.inl (fun hr ↦ Or.inr (Or.inr hr)),
          fun h ↦ h.elim Or.inl (fun hr ↦ hr.elim (fun hxy ↦ Or.inl (hxy ▸ hy)) Or.inr)⟩
      · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_singleton]
        tauto
  simpa [ndDedup] using hgen l []

theorem ndDedup_nodup (l : List ℕ) : (ndDedup l).Nodup := by
  have hgen : ∀ (xs acc : List ℕ), acc.Nodup →
      (xs.foldl (fun a y ↦ if decide (y ∈ a) then a else a ++ [y]) acc).Nodup := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons y rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      by_cases hy : y ∈ acc
      · simp only [hy, decide_true, ↓reduceIte]; exact ih acc hacc
      · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (acc ++ [y]) (by rw [List.nodup_append]; exact ⟨hacc, List.nodup_singleton y,
          fun a ha b hb hab ↦ hy (by rw [List.mem_singleton.mp hb] at hab; rwa [← hab])⟩)
  exact hgen l [] List.nodup_nil

theorem ndDedup_length_le (l : List ℕ) : (ndDedup l).length ≤ l.length := by
  have hgen : ∀ (xs acc : List ℕ),
      (xs.foldl (fun a y ↦ if decide (y ∈ a) then a else a ++ [y]) acc).length ≤
        acc.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      by_cases hy : y ∈ acc
      · simp only [hy, decide_true, ↓reduceIte]; have := ih acc; omega
      · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte]
        have := ih (acc ++ [y]); simp only [List.length_append, List.length_singleton] at this
        omega
  simpa [ndDedup] using hgen l []

/-- Underlying adjacency test on `MixedGraphInstance` matching `G.toMixedGraph.underlyingGraph`. -/
@[expose] def uAdjBool (G : MixedGraphInstance) (u v : ℕ) : Bool :=
  decide (u ≠ v) &&
    (decide ((u, v) ∈ G.edges) || decide ((v, u) ∈ G.edges) ||
      decide ((u, v) ∈ G.arcs) || decide ((v, u) ∈ G.arcs))

theorem uAdjBool_eq_true_iff (G : MixedGraphInstance) (u v : {w // w ∈ G.vertices}) :
    uAdjBool G u.1 v.1 = true ↔ G.toMixedGraph.underlyingGraph.Adj u v := by
  rw [MixedGraph.underlyingGraph_adj, MixedGraphInstance.toMixedGraph_edge_iff,
    MixedGraphInstance.toMixedGraph_arc_iff, MixedGraphInstance.toMixedGraph_arc_iff]
  simp only [uAdjBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq, Subtype.ext_iff]
  tauto

/-- Incoming-arc check within remaining vertex list `rem`. -/
@[expose] def ndHasIncoming (arcs : List (ℕ × ℕ)) (rem : List ℕ) (v : ℕ) : Bool :=
  rem.any fun u ↦ decide (u ≠ v) && decide ((u, v) ∈ arcs)

/-- Twin-equivalence test in `U(G)` relative to vertex list `V`. -/
@[expose] def sameTwinBool (G : MixedGraphInstance) (V : List ℕ) (u v : ℕ) : Bool :=
  V.all fun w ↦ decide (w = u) || decide (w = v) || (uAdjBool G u w == uAdjBool G v w)

theorem sameTwinBool_eq_true_iff (G : MixedGraphInstance) (V : List ℕ)
    (hV : ∀ w, w ∈ V ↔ w ∈ G.vertices) (u v : {w // w ∈ G.vertices}) :
    sameTwinBool G V u.1 v.1 = true ↔
      u = v ∨ G.toMixedGraph.underlyingGraph.AreTwins u v := by
  simp only [sameTwinBool, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [SimpleGraph.areTwins_iff]
  constructor
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · refine Or.inr ⟨huv, fun w hwu hwv ↦ ?_⟩
      have hwV : w.1 ∈ V := (hV w.1).mpr w.2
      have h1 := h w.1 hwV
      have hw1 : w.1 ≠ u.1 := fun heq ↦ hwu (Subtype.ext heq)
      have hw2 : w.1 ≠ v.1 := fun heq ↦ hwv (Subtype.ext heq)
      simp only [hw1, hw2, false_or] at h1
      rw [← uAdjBool_eq_true_iff G u w, ← uAdjBool_eq_true_iff G v w, h1]
  · intro h w hwV
    have hwG : w ∈ G.vertices := (hV w).mp hwV
    rcases h with rfl | ⟨_, htw⟩
    · exact Or.inr rfl
    · by_cases hwu : w = u.1
      · exact Or.inl (Or.inl hwu)
      · by_cases hwv : w = v.1
        · exact Or.inl (Or.inr hwv)
        · refine Or.inr ?_
          have hiff := htw ⟨w, hwG⟩ (fun heq ↦ hwu (congrArg Subtype.val heq))
            (fun heq ↦ hwv (congrArg Subtype.val heq))
          rw [← uAdjBool_eq_true_iff G u ⟨w, hwG⟩, ← uAdjBool_eq_true_iff G v ⟨w, hwG⟩] at hiff
          exact Bool.eq_iff_iff.mpr hiff

/-- Exact twin classes of `U(G)` computed on `V = ndDedup G.vertices`. -/
@[expose] def twinClasses (G : MixedGraphInstance) (V : List ℕ) : List (List ℕ) :=
  ((List.range V.length).filter fun i ↦
    !((List.range i).any fun j ↦
      sameTwinBool G V (V.getD j 0) (V.getD i 0))).map fun i ↦
    V.filter fun v ↦ sameTwinBool G V (V.getD i 0) v

theorem twinClasses_length_eq_nd (G : MixedGraphInstance) :
    (twinClasses G (ndDedup G.vertices)).length = G.toMixedGraph.neighborhoodDiversity := by
  let V := ndDedup G.vertices
  have hV : ∀ w, w ∈ V ↔ w ∈ G.vertices := mem_ndDedup_iff G.vertices
  let reps : List ℕ := (List.range V.length).filter fun i ↦
    !((List.range i).any fun j ↦ sameTwinBool G V (V.getD j 0) (V.getD i 0))
  have hlen : (twinClasses G V).length = reps.length := by simp [twinClasses, reps]
  rw [hlen]
  have hrep_lt : ∀ i ∈ reps, i < V.length := fun i hi ↦
    List.mem_range.mp (List.mem_filter.mp hi).1
  have hrep_vert : ∀ i (hi : i ∈ reps), V.getD i 0 ∈ G.vertices := fun i hi ↦ by
    have hlt := hrep_lt i hi
    rw [List.getD_eq_getElem _ _ hlt]
    exact (hV _).mp (List.getElem_mem hlt)
  have hrep_not_twin : ∀ {i j : ℕ}, i ∈ reps → j ∈ reps → i ≠ j →
      sameTwinBool G V (V.getD i 0) (V.getD j 0) = false := by
    intro i j hi hj hij
    wlog hlt : i < j generalizing i j
    · have hji : j < i := by omega
      have hfalse := this hj hi hij.symm hji
      by_contra hne
      have htrue : sameTwinBool G V (V.getD i 0) (V.getD j 0) = true :=
        Bool.eq_true_of_not_eq_false hne
      have hsymm := (sameTwinBool_eq_true_iff G V hV ⟨_, hrep_vert i hi⟩ ⟨_, hrep_vert j hj⟩).mp
        htrue
      have hrev : sameTwinBool G V (V.getD j 0) (V.getD i 0) = true :=
        (sameTwinBool_eq_true_iff G V hV ⟨_, hrep_vert j hj⟩ ⟨_, hrep_vert i hi⟩).mpr
          (hsymm.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm))
      rw [hrev] at hfalse; cases hfalse
    · have hj_f := (List.mem_filter.mp hj).2
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range] at hj_f
      exact Bool.eq_false_iff.mpr (hj_f i hlt)
  have hnd_le : G.toMixedGraph.neighborhoodDiversity ≤ reps.length := by
    let P : Fin reps.length → Set {w // w ∈ G.vertices} := fun idx ↦
      {v | sameTwinBool G V (V.getD (reps[idx.1]'idx.2) 0) v.1 = true}
    have hP : G.toMixedGraph.underlyingGraph.IsTwinPartition P := by
      rw [SimpleGraph.isTwinPartition_iff]
      refine ⟨fun a b hab ↦ Set.disjoint_left.mpr fun v hva hvb ↦ ?_, ?_, fun idx ↦ ?_⟩
      · have hnodup : reps.Nodup := (List.nodup_range).filter _
        have hne_val : reps[a.1]'a.2 ≠ reps[b.1]'b.2 := fun heq ↦
          hab (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq))
        have h1 := (sameTwinBool_eq_true_iff G V hV
          ⟨_, hrep_vert _ (List.getElem_mem a.2)⟩ v).mp hva
        have h2 := (sameTwinBool_eq_true_iff G V hV
          ⟨_, hrep_vert _ (List.getElem_mem b.2)⟩ v).mp hvb
        have h12 : (⟨_, hrep_vert _ (List.getElem_mem a.2)⟩ : {w // w ∈ G.vertices}) =
            ⟨_, hrep_vert _ (List.getElem_mem b.2)⟩ ∨
            G.toMixedGraph.underlyingGraph.AreTwins
              ⟨_, hrep_vert _ (List.getElem_mem a.2)⟩
              ⟨_, hrep_vert _ (List.getElem_mem b.2)⟩ := by
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact Or.inl (h1.trans h2.symm)
          · exact Or.inr (h1 ▸ h2.symm)
          · exact Or.inr (h2 ▸ h1)
          · by_cases heq : (⟨_, hrep_vert _ (List.getElem_mem a.2)⟩ : {w // w ∈ G.vertices}) =
                ⟨_, hrep_vert _ (List.getElem_mem b.2)⟩
            · exact Or.inl heq
            · exact Or.inr (areTwins_trans h1 h2.symm heq)
        have htrue := (sameTwinBool_eq_true_iff G V hV
          ⟨_, hrep_vert _ (List.getElem_mem a.2)⟩
          ⟨_, hrep_vert _ (List.getElem_mem b.2)⟩).mpr h12
        have hfalse := hrep_not_twin (List.getElem_mem a.2) (List.getElem_mem b.2) hne_val
        rw [htrue] at hfalse; cases hfalse
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P, Set.mem_ofPred_eq]
        have hvV : v.1 ∈ V := (hV v.1).mpr v.2
        obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hvV
        have hex : ∃ j < V.length, sameTwinBool G V (V.getD j 0) v.1 = true :=
          ⟨k, hk_lt, by
            rw [List.getD_eq_getElem _ _ hk_lt, hk_eq]
            exact (sameTwinBool_eq_true_iff G V hV v v).mpr (Or.inl rfl)⟩
        let j₀ := Nat.find hex
        have hj₀_lt : j₀ < V.length := (Nat.find_spec hex).1
        have hj₀_tw : sameTwinBool G V (V.getD j₀ 0) v.1 = true := (Nat.find_spec hex).2
        have hj₀_rep : j₀ ∈ reps := by
          simp only [reps, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false]
          refine ⟨hj₀_lt, fun m hm hmt ↦ ?_⟩
          have hmG : V.getD m 0 ∈ G.vertices := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact (hV _).mp (List.getElem_mem _)
          have hjG : V.getD j₀ 0 ∈ G.vertices := by
            rw [List.getD_eq_getElem _ _ hj₀_lt]; exact (hV _).mp (List.getElem_mem _)
          have h1 := (sameTwinBool_eq_true_iff G V hV ⟨_, hmG⟩ ⟨_, hjG⟩).mp hmt
          have h2 := (sameTwinBool_eq_true_iff G V hV ⟨_, hjG⟩ v).mp hj₀_tw
          have hm_tw : sameTwinBool G V (V.getD m 0) v.1 = true := by
            refine (sameTwinBool_eq_true_iff G V hV ⟨_, hmG⟩ v).mpr ?_
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact Or.inl (h1.trans h2)
            · exact Or.inr (h1 ▸ h2)
            · exact Or.inr (h2 ▸ h1)
            · by_cases heq : (⟨V.getD m 0, hmG⟩ : {w // w ∈ G.vertices}) = v
              · exact Or.inl heq
              · exact Or.inr (areTwins_trans h1 h2 heq)
          exact Nat.find_min hex hm ⟨by omega, hm_tw⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hj₀_rep
        exact ⟨⟨idx, hidx_lt⟩, by rwa [hidx_eq]⟩
      · rw [SimpleGraph.isTwinClass_iff]
        intro u v hu hv huv
        have h1 := (sameTwinBool_eq_true_iff G V hV
          ⟨_, hrep_vert _ (List.getElem_mem idx.2)⟩ u).mp hu
        have h2 := (sameTwinBool_eq_true_iff G V hV
          ⟨_, hrep_vert _ (List.getElem_mem idx.2)⟩ v).mp hv
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (huv (h1.symm.trans h2)).elim
        · exact h1 ▸ h2
        · exact h2 ▸ h1.symm
        · exact areTwins_trans h1.symm h2 huv
    exact (SimpleGraph.hasNeighborhoodDiversity_iff.mpr ⟨P, hP⟩).neighborhoodDiversity_le
  have hle_nd : reps.length ≤ G.toMixedGraph.neighborhoodDiversity := by
    obtain ⟨P, hP, _⟩ := G.toMixedGraph.underlyingGraph.exists_isTwinPartition_neighborhoodDiversity
    have hex_part : ∀ idx : Fin reps.length,
        ∃ j : Fin G.toMixedGraph.neighborhoodDiversity,
          (⟨V.getD (reps[idx.1]'idx.2) 0, hrep_vert _ (List.getElem_mem idx.2)⟩ :
            {w // w ∈ G.vertices}) ∈ P j := fun idx ↦
      Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ _)
    choose f hf using hex_part
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hnodup : reps.Nodup := (List.nodup_range).filter _
      have hne_idx : reps[a.1]'a.2 ≠ reps[b.1]'b.2 := fun heq ↦
        hne (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq))
      have ha_in := hf a
      have hb_in : (⟨V.getD (reps[b.1]'b.2) 0, hrep_vert _ (List.getElem_mem b.2)⟩ :
          {w // w ∈ G.vertices}) ∈ P (f a) := hab ▸ hf b
      have htw := SimpleGraph.isTwinClass_iff_eq_or_areTwins.mp (hP.isTwinClass (f a)) ha_in hb_in
      have htrue := (sameTwinBool_eq_true_iff G V hV
        ⟨_, hrep_vert _ (List.getElem_mem a.2)⟩ ⟨_, hrep_vert _ (List.getElem_mem b.2)⟩).mpr htw
      have hfalse := hrep_not_twin (List.getElem_mem a.2) (List.getElem_mem b.2) hne_idx
      rw [htrue] at hfalse; cases hfalse
    simpa using Fintype.card_le_of_injective f hf_inj
  exact le_antisymm hle_nd hnd_le

/-- Checks whether a twin class `C` (with `|C| ≥ 2`) induces a clique in `U(G)`. -/
@[expose] def isCliqueClassBool (G : MixedGraphInstance) (C : List ℕ) : Bool :=
  match C with
  | u :: v :: _ => uAdjBool G u v
  | _ => false

@[simp]
theorem isCliqueClassBool_nil (G : MixedGraphInstance) : isCliqueClassBool G [] = false := rfl

@[simp]
theorem isCliqueClassBool_singleton (G : MixedGraphInstance) (a : ℕ) :
    isCliqueClassBool G [a] = false := rfl

@[simp]
theorem isCliqueClassBool_cons_cons (G : MixedGraphInstance) (a b : ℕ) (rest : List ℕ) :
    isCliqueClassBool G (a :: b :: rest) = uAdjBool G a b := rfl

/-- Checks whether a list of vertices `I` is an independent set of `U(G)`. -/
@[expose] def isIndepListBool (G : MixedGraphInstance) (I : List ℕ) : Bool :=
  I.all fun u ↦ I.all fun v ↦ !uAdjBool G u v

/-- Generates per-class candidate choices inside `V0` for the branching step. -/
@[expose] def classOptions (G : MixedGraphInstance) (V0 C : List ℕ) : List (List ℕ) :=
  let C0 := C.filter fun v ↦ decide (v ∈ V0)
  if isCliqueClassBool G C then
    [] :: C0.map fun v ↦ [v]
  else if C0.isEmpty then
    [[]]
  else
    [[], C0]

theorem classOptions_eq (G : MixedGraphInstance) (V0 C : List ℕ) :
    classOptions G V0 C =
      let C0 := C.filter fun v ↦ decide (v ∈ V0)
      if isCliqueClassBool G C then [] :: C0.map fun v ↦ [v]
      else if C0.isEmpty then [[]] else [[], C0] := rfl

/-- One Cartesian-product expansion step for candidate inrank-`0` subsets, capped at `P`. -/
@[expose] def candStep (G : MixedGraphInstance) (V0 : List ℕ) (P : ℕ)
    (acc : List (List ℕ)) (C : List ℕ) : List (List ℕ) :=
  ((acc.flatMap fun I ↦
    (classOptions G V0 C).map fun opt ↦ I ++ opt).filter (isIndepListBool G)).take P

/-- Candidate independent subsets of `V_0(R)` generated from twin classes `classes`,
capped at `P`. -/
@[expose] def candIndepZero (G : MixedGraphInstance) (classes : List (List ℕ))
    (P : ℕ) (R : List ℕ) : List (List ℕ) :=
  let V0 := R.filter fun v ↦ !ndHasIncoming G.arcs R v
  classes.foldl (candStep G V0 P) [[]]

/-- One branching round: expand every remaining vertex set `R` in `frontier` by subtracting every
candidate independent subset `I` of `V_0(R)`, capped at `P`. -/
@[expose] def ndBranchRound (G : MixedGraphInstance) (classes : List (List ℕ))
    (P : ℕ) (frontier : List (List ℕ)) : List (List ℕ) :=
  (frontier.flatMap fun R ↦
    (candIndepZero G classes P R).map fun I ↦ R.filter fun v ↦ decide (v ∉ I)).take P

/-- Capped color budget `min (|ndDedup V| + 1) x.k`. -/
@[expose] def ndCappedK (x : MixedColoringInstance) : ℕ :=
  Cslib.BitString.boundedBinaryValue ((ndDedup x.graph.vertices).length + 1) (encNat x.k).reverse

theorem ndCappedK_eq (x : MixedColoringInstance) :
    ndCappedK x = min ((ndDedup x.graph.vertices).length + 1) x.k := by
  simp [ndCappedK, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits, encNat_apply]

/-- Padded polynomial-time decision procedure for `MixedColoring` parameterized by `nd(G) + k`. -/
@[expose] def solveNdPadded (p : MixedColoringInstance × ℕ) : Bool :=
  let x := p.1
  let P := p.2
  let G := x.graph
  let V := ndDedup G.vertices
  let k := ndCappedK x
  if !G.isAcyclicBool then false
  else if decide (V.length ≤ k) then true
  else
    let classes := twinClasses G V
    if classes.any fun C ↦ isCliqueClassBool G C && decide (k < C.length) then false
    else
      let finalFrontier := (ndBranchRound G classes P)^[k] [V]
      finalFrontier.any List.isEmpty

/-- Polynomial-time unary padding exponent `ν(x)` depending only on `nd(G)` and `k`. -/
@[expose] def ndPadExp (x : MixedColoringInstance) : ℕ :=
  let G := x.graph
  let V := ndDedup G.vertices
  let k := ndCappedK x
  if !G.isAcyclicBool then 0
  else if decide (V.length ≤ k) then 0
  else
    let d := (twinClasses G V).length
    (k + 1) * (d * k + d + 1)

theorem ndPadExp_eq (x : MixedColoringInstance) :
    ndPadExp x =
      let G := x.graph
      let V := ndDedup G.vertices
      let k := ndCappedK x
      if !G.isAcyclicBool then 0
      else if decide (V.length ≤ k) then 0
      else
        let d := (twinClasses G V).length
        (k + 1) * (d * k + d + 1) := rfl

/-! ### 4. Soundness and Completeness of `solveNdPadded` -/

private theorem subset_colorable_of_indep_step (G : MixedGraphInstance)
    {R I : List ℕ} {t : ℕ}
    (hI_sub : ∀ v ∈ I, v ∈ R ∧ ndHasIncoming G.arcs R v = false)
    (hI_ind : isIndepListBool G I = true)
    (hrem : (G.toMixedGraph.induce {v : {w // w ∈ G.vertices} | v.1 ∈ R ∧ v.1 ∉ I}).Colorable t) :
    (G.toMixedGraph.induce {v : {w // w ∈ G.vertices} | v.1 ∈ R}).Colorable (t + 1) := by
  classical
  obtain ⟨c'⟩ := hrem
  refine ⟨{
    color := fun v ↦
      if hv : v.1.1 ∈ I then ⟨0, Nat.succ_pos t⟩
      else (c'.color ⟨v.1, v.2, hv⟩).succ
    valid_edge := fun {u v} he ↦ by
      by_cases hu : u.1.1 ∈ I <;> by_cases hv : v.1.1 ∈ I
      · have h1 := List.all_eq_true.mp (List.all_eq_true.mp hI_ind u.1.1 hu) v.1.1 hv
        have hadj : uAdjBool G u.1.1 v.1.1 = true :=
          (uAdjBool_eq_true_iff G u.1 v.1).mpr (Or.inl he)
        simp [hadj] at h1
      · simp only [hu, hv, ↓reduceDIte]; exact (Fin.succ_ne_zero _).symm
      · simp only [hu, hv, ↓reduceDIte]; exact Fin.succ_ne_zero _
      · simp only [hu, hv, ↓reduceDIte]
        intro heq
        exact c'.valid_edge (u := ⟨u.1, u.2, hu⟩) (v := ⟨v.1, v.2, hv⟩) he
          (Fin.succ_injective _ heq)
    valid_arc := fun {u v} ha ↦ by
      obtain ⟨hne_a, hmem_a⟩ := (MixedGraphInstance.toMixedGraph_arc_iff G u.1 v.1).mp ha
      have hv_not : v.1.1 ∉ I := by
        intro hvI
        have hno := (hI_sub v.1.1 hvI).2
        simp only [ndHasIncoming, List.any_eq_false, Bool.and_eq_true,
          decide_eq_true_eq, not_and] at hno
        exact hno u.1.1 u.2 (Subtype.coe_ne_coe.mpr hne_a) hmem_a
      simp only [hv_not, ↓reduceDIte]
      by_cases hu : u.1.1 ∈ I
      · simp only [hu, ↓reduceDIte]; exact Fin.succ_pos _
      · simp only [hu, ↓reduceDIte]
        exact Fin.succ_lt_succ_iff.mpr
          (c'.valid_arc (u := ⟨u.1, u.2, hu⟩) (v := ⟨v.1, v.2, hv_not⟩) ha) }⟩

private theorem mem_classOptions_subset (G : MixedGraphInstance) (V0 C opt : List ℕ)
    (hopt : opt ∈ classOptions G V0 C) : ∀ v ∈ opt, v ∈ V0 ∧ v ∈ C := by
  dsimp only [classOptions] at hopt
  split_ifs at hopt
  · rcases List.mem_cons.mp hopt with rfl | hmap
    · intro _ h; cases h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmap
      intro v hv
      rw [List.mem_singleton.mp hv]
      have h := List.mem_filter.mp hu
      exact ⟨of_decide_eq_true h.2, h.1⟩
  · rw [List.mem_singleton.mp hopt]; intro _ h; cases h
  · rcases List.mem_cons.mp hopt with rfl | h2
    · intro _ h; cases h
    · rw [List.mem_singleton.mp h2]
      intro v hv
      have h := List.mem_filter.mp hv
      exact ⟨of_decide_eq_true h.2, h.1⟩

private theorem candIndepZero_sound (G : MixedGraphInstance) (classes : List (List ℕ))
    (P : ℕ) (R : List ℕ) (I : List ℕ) (hI : I ∈ candIndepZero G classes P R) :
    (∀ v ∈ I, v ∈ R ∧ ndHasIncoming G.arcs R v = false) ∧
      isIndepListBool G I = true := by
  let V0 := R.filter fun v ↦ !ndHasIncoming G.arcs R v
  have hV0 : ∀ v ∈ V0, v ∈ R ∧ ndHasIncoming G.arcs R v = false := by
    intro v hv
    have := List.mem_filter.mp hv
    exact ⟨this.1, Bool.eq_false_iff.mpr (by simpa using this.2)⟩
  have hfold : ∀ (cs : List (List ℕ)) (acc : List (List ℕ)),
      (∀ A ∈ acc, (∀ v ∈ A, v ∈ V0) ∧ isIndepListBool G A = true) →
      ∀ J ∈ cs.foldl (candStep G V0 P) acc,
        (∀ v ∈ J, v ∈ V0) ∧ isIndepListBool G J = true := by
    intro cs
    induction cs with
    | nil => intro acc hacc J hJ; exact hacc J hJ
    | cons C rest ih =>
      intro acc hacc J hJ
      refine ih (candStep G V0 P acc C) (fun K hK ↦ ?_) J hJ
      have hK' := List.mem_of_mem_take hK
      obtain ⟨hKm, hKind⟩ := List.mem_filter.mp hK'
      obtain ⟨A, hA, hopt⟩ := List.mem_flatMap.mp hKm
      obtain ⟨opt, hopt_mem, rfl⟩ := List.mem_map.mp hopt
      refine ⟨fun v hv ↦ ?_, hKind⟩
      rcases List.mem_append.mp hv with hvA | hvopt
      · exact (hacc A hA).1 v hvA
      · exact (mem_classOptions_subset G V0 C opt hopt_mem v hvopt).1
  have hres := hfold classes [[]]
    (fun A hA ↦ by
      rw [List.mem_singleton.mp hA]
      exact ⟨fun _ h ↦ (List.not_mem_nil h).elim, by simp [isIndepListBool]⟩) I hI
  exact ⟨fun v hv ↦ hV0 v (hres.1 v hv), hres.2⟩

private theorem ndBranchRound_sound (G : MixedGraphInstance) (classes : List (List ℕ)) (P : ℕ)
    (t : ℕ) (frontier : List (List ℕ))
    (hreach : ∃ R' ∈ (ndBranchRound G classes P)^[t] frontier, R'.isEmpty = true) :
    ∃ R ∈ frontier, (G.toMixedGraph.induce {v : {w // w ∈ G.vertices} | v.1 ∈ R}).Colorable t := by
  induction t generalizing frontier with
  | zero =>
    obtain ⟨R, hR, hemp⟩ := hreach
    have hnil : R = [] := List.isEmpty_iff.mp hemp
    refine ⟨R, hR, ⟨{
      color := fun v ↦ False.elim (by rw [hnil] at v; exact List.not_mem_nil v.2)
      valid_edge := fun {u} _ ↦ False.elim (by rw [hnil] at u; exact List.not_mem_nil u.2)
      valid_arc := fun {u} _ ↦ False.elim (by rw [hnil] at u; exact List.not_mem_nil u.2) }⟩⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply] at hreach
    obtain ⟨R₁, hR₁, hcol₁⟩ := ih (ndBranchRound G classes P frontier) hreach
    have h1 := List.mem_of_mem_take hR₁
    obtain ⟨R, hR, hmap⟩ := List.mem_flatMap.mp h1
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hmap
    obtain ⟨hI_sub, hI_ind⟩ := candIndepZero_sound G classes P R I hI
    refine ⟨R, hR, subset_colorable_of_indep_step G hI_sub hI_ind ?_⟩
    obtain ⟨c'⟩ := hcol₁
    refine ⟨{
      color := fun v ↦ c'.color ⟨v.1, List.mem_filter.mpr ⟨v.2.1, decide_eq_true v.2.2⟩⟩
      valid_edge := fun he ↦ c'.valid_edge he
      valid_arc := fun ha ↦ c'.valid_arc ha }⟩

private theorem candStep_length_le (G : MixedGraphInstance) (V0 : List ℕ) (k : ℕ)
    (acc : List (List ℕ)) (C : List ℕ)
    (hk_clq : isCliqueClassBool G C = true → C.length ≤ k) (hk1 : 1 ≤ k) :
    ((acc.flatMap fun I ↦
      (classOptions G V0 C).map fun opt ↦ I ++ opt).filter (isIndepListBool G)).length ≤
        acc.length * (k + 1) := by
  have hopt_len : (classOptions G V0 C).length ≤ k + 1 := by
    dsimp only [classOptions]
    split_ifs with hcl
    · simp only [List.length_cons, List.length_map]
      have h1 := List.length_filter_le (fun v ↦ decide (v ∈ V0)) C
      have h2 := hk_clq hcl
      omega
    · simp
    · simp; omega
  calc ((acc.flatMap fun I ↦
        (classOptions G V0 C).map fun opt ↦ I ++ opt).filter (isIndepListBool G)).length
      ≤ (acc.flatMap fun I ↦
          (classOptions G V0 C).map fun opt ↦ I ++ opt).length := List.length_filter_le _ _
    _ ≤ acc.length * (k + 1) := by
        induction acc with
        | nil => simp
        | cons a rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          nlinarith

private theorem candIndepZero_complete (G : MixedGraphInstance) (k P : ℕ)
    (hk1 : 1 ≤ k)
    (hk_clq : ∀ C ∈ twinClasses G (ndDedup G.vertices),
      isCliqueClassBool G C = true → C.length ≤ k)
    (hP : (k + 1) ^ (twinClasses G (ndDedup G.vertices)).length ≤ P)
    (R : List ℕ) (hR_sub : ∀ v ∈ R, v ∈ G.vertices)
    (I_set : Set {v : {w // w ∈ G.vertices} // v.1 ∈ R})
    (hI_mis : IsMaximalIndepSetIn (G.toMixedGraph.induce {v : {w // w ∈ G.vertices} | v.1 ∈ R})
      ((G.toMixedGraph.induce {v : {w // w ∈ G.vertices} | v.1 ∈ R}).layer 0) I_set) :
    (candIndepZero G (twinClasses G (ndDedup G.vertices)) P R).length ≤
        (k + 1) ^ (twinClasses G (ndDedup G.vertices)).length ∧
      ∃ I ∈ candIndepZero G (twinClasses G (ndDedup G.vertices)) P R,
        ∀ v : {w // w ∈ G.vertices}, ∀ hv : v.1 ∈ R,
          v.1 ∈ I ↔ (⟨v, hv⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) ∈ I_set := by
  let V := ndDedup G.vertices
  let classes := twinClasses G V
  let V0 := R.filter fun v ↦ !ndHasIncoming G.arcs R v
  let GR := G.toMixedGraph.induce {v : {w // w ∈ G.vertices} | v.1 ∈ R}
  have hV_mem : ∀ w, w ∈ V ↔ w ∈ G.vertices := mem_ndDedup_iff G.vertices
  have hV0_iff : ∀ (v : {w // w ∈ G.vertices}) (hv : v.1 ∈ R),
      v.1 ∈ V0 ↔ (⟨v, hv⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) ∈ GR.layer 0 := by
    intro v hv
    rw [mem_layer_zero_iff_no_inArc]
    simp only [V0, List.mem_filter, Bool.not_eq_true', ndHasIncoming,
      List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and, GR]
    constructor
    · rintro ⟨_, hno⟩ ⟨u, huR⟩ harc
      obtain ⟨hne_a, hmem_a⟩ := (MixedGraphInstance.toMixedGraph_arc_iff G u v).mp harc
      exact hno u.1 huR (Subtype.coe_ne_coe.mpr hne_a) hmem_a
    · intro hno
      refine ⟨hv, fun u huR hne harc ↦ ?_⟩
      exact hno ⟨⟨u, hR_sub u huR⟩, huR⟩
        ((MixedGraphInstance.toMixedGraph_arc_iff G ⟨u, hR_sub u huR⟩ v).mpr
          ⟨fun heq ↦ hne (congrArg Subtype.val heq), harc⟩)
  have hC_twin : ∀ C ∈ classes, ∀ u ∈ C, ∀ v ∈ C,
      u ∈ G.vertices ∧ v ∈ G.vertices ∧
        (u = v ∨ ∀ w ∈ G.vertices, w ≠ u → w ≠ v → uAdjBool G u w = uAdjBool G v w) := by
    intro C hC u hu v hv
    simp only [classes, twinClasses, List.mem_map, List.mem_filter, List.mem_range] at hC
    obtain ⟨idx, ⟨hidx_lt, _⟩, rfl⟩ := hC
    have huV := (List.mem_filter.mp hu).1
    have hvV := (List.mem_filter.mp hv).1
    have huG : u ∈ G.vertices := (hV_mem u).mp huV
    have hvG : v ∈ G.vertices := (hV_mem v).mp hvV
    have hrG : V.getD idx 0 ∈ G.vertices := by
      rw [List.getD_eq_getElem _ _ hidx_lt]; exact (hV_mem _).mp (List.getElem_mem hidx_lt)
    have h1 := (sameTwinBool_eq_true_iff G V hV_mem ⟨_, hrG⟩ ⟨u, huG⟩).mp (List.mem_filter.mp hu).2
    have h2 := (sameTwinBool_eq_true_iff G V hV_mem ⟨_, hrG⟩ ⟨v, hvG⟩).mp (List.mem_filter.mp hv).2
    refine ⟨huG, hvG, ?_⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · refine Or.inr fun w hwG hwu hwv ↦ ?_
      have htw : G.toMixedGraph.underlyingGraph.AreTwins ⟨u, huG⟩ ⟨v, hvG⟩ := by
        have hne : (⟨u, huG⟩ : {z // z ∈ G.vertices}) ≠ ⟨v, hvG⟩ :=
          fun h ↦ huv (congrArg Subtype.val h)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (hne (h1.symm.trans h2)).elim
        · exact h1 ▸ h2
        · exact h2 ▸ h1.symm
        · exact areTwins_trans h1.symm h2 hne
      have hiff := htw.adj_iff (w := ⟨w, hwG⟩) (fun h ↦ hwu (congrArg Subtype.val h))
        (fun h ↦ hwv (congrArg Subtype.val h))
      rw [← uAdjBool_eq_true_iff G ⟨u, huG⟩ ⟨w, hwG⟩,
        ← uAdjBool_eq_true_iff G ⟨v, hvG⟩ ⟨w, hwG⟩] at hiff
      exact Bool.eq_iff_iff.mpr hiff
  have hC_opt : ∀ C ∈ classes, ∃ opt ∈ classOptions G V0 C,
      (∀ v ∈ opt, v ∈ C) ∧
      ∀ (v : {w // w ∈ G.vertices}) (hv : v.1 ∈ R), v.1 ∈ C →
        (v.1 ∈ opt ↔ (⟨v, hv⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) ∈ I_set) := by
    intro C hC
    let C0 := C.filter fun v ↦ decide (v ∈ V0)
    have hC_sub_G : ∀ w ∈ C, w ∈ G.vertices := fun w hw ↦ (hC_twin C hC w hw w hw).1
    by_cases hcl : isCliqueClassBool G C = true
    · have hcl_adj : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → uAdjBool G u v = true := by
        cases C with
        | nil => simp [isCliqueClassBool] at hcl
        | cons a rest =>
          cases rest with
          | nil => simp [isCliqueClassBool] at hcl
          | cons b rest' =>
            simp only [isCliqueClassBool] at hcl
            intro u hu v hv huv
            have ha_mem : a ∈ a :: b :: rest' := List.mem_cons_self
            have hb_mem : b ∈ a :: b :: rest' := List.mem_cons_of_mem a List.mem_cons_self
            have hab_ne : a ≠ b := by
              have hcl' := hcl
              simp only [uAdjBool, Bool.and_eq_true, decide_eq_true_eq] at hcl'
              exact hcl'.1
            have hu_b : ∀ x ∈ a :: b :: rest', x ≠ b → uAdjBool G x b = true := by
              intro x hx hxb
              rcases eq_or_ne x a with rfl | hxa
              · exact hcl
              · rcases (hC_twin _ hC a ha_mem x hx).2.2 with rfl | htw
                · exact (hxa rfl).elim
                · rw [← htw b (hC_sub_G b hb_mem) hab_ne.symm hxb.symm]; exact hcl
            rcases eq_or_ne u b with rfl | hub
            · have h1 := hu_b v hv huv.symm
              rw [uAdjBool_eq_true_iff G ⟨v, hC_sub_G v hv⟩ ⟨u, hC_sub_G u hu⟩] at h1
              exact (uAdjBool_eq_true_iff G ⟨u, hC_sub_G u hu⟩ ⟨v, hC_sub_G v hv⟩).mpr h1.symm
            · have h1 := hu_b u hu hub
              rcases eq_or_ne v b with rfl | hvb
              · exact h1
              · rcases (hC_twin _ hC b hb_mem v hv).2.2 with rfl | htw
                · exact (hvb rfl).elim
                · have hbu : uAdjBool G b u = true := by
                    rw [uAdjBool_eq_true_iff G ⟨u, hC_sub_G u hu⟩ ⟨b, hC_sub_G b hb_mem⟩] at h1
                    exact (uAdjBool_eq_true_iff G ⟨b, hC_sub_G b hb_mem⟩ ⟨u, hC_sub_G u hu⟩).mpr
                      h1.symm
                  have hvu : uAdjBool G v u = true := by
                    rw [← htw u (hC_sub_G u hu) hub huv]; exact hbu
                  rw [uAdjBool_eq_true_iff G ⟨v, hC_sub_G v hv⟩ ⟨u, hC_sub_G u hu⟩] at hvu
                  exact (uAdjBool_eq_true_iff G ⟨u, hC_sub_G u hu⟩ ⟨v, hC_sub_G v hv⟩).mpr hvu.symm
      by_cases hex : ∃ (u : {w // w ∈ G.vertices}) (hu : u.1 ∈ R),
          u.1 ∈ C ∧ (⟨u, hu⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) ∈ I_set
      · obtain ⟨u, huR, huC, huI⟩ := hex
        have huV0 : u.1 ∈ V0 := (hV0_iff u huR).mpr (hI_mis.1 huI)
        have huC0 : u.1 ∈ C0 := List.mem_filter.mpr ⟨huC, decide_eq_true huV0⟩
        refine ⟨[u.1], ?_, fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact huC,
          fun v hvR hvC ↦ ?_⟩
        · simp only [classOptions, hcl, ↓reduceIte, List.mem_cons, List.mem_map]
          exact Or.inr ⟨u.1, huC0, rfl⟩
        · simp only [List.mem_singleton]
          constructor
          · intro hvu
            have hsub : (⟨v, hvR⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) = ⟨u, huR⟩ :=
              Subtype.ext (Subtype.ext hvu)
            rwa [hsub]
          · intro hvI
            by_contra hne
            have hadj := (uAdjBool_eq_true_iff G v u).mp (hcl_adj v.1 hvC u.1 huC hne)
            exact hI_mis.2.1 hvI huI (fun h ↦ hne (congrArg (fun z ↦ z.1.1) h)) hadj
      · push Not at hex
        refine ⟨[], ?_, fun _ h ↦ (List.not_mem_nil h).elim, fun v hvR hvC ↦ ?_⟩
        · simp [classOptions, hcl]
        · exact ⟨fun h ↦ (List.not_mem_nil h).elim, fun hvI ↦ (hex v hvR hvC hvI).elim⟩
    · have hcl_f : isCliqueClassBool G C = false := Bool.eq_false_iff.mpr hcl
      have his_adj : ∀ u ∈ C, ∀ v ∈ C, uAdjBool G u v = false := by
        cases C with
        | nil => intro u hu; cases hu
        | cons a rest =>
          cases rest with
          | nil =>
            intro u hu v hv
            rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
            simp [uAdjBool]
          | cons b rest' =>
            simp only [isCliqueClassBool] at hcl_f
            have hnodup : (a :: b :: rest').Nodup := by
              simp only [classes, twinClasses, List.mem_map] at hC
              obtain ⟨idx, _, heq⟩ := hC
              rw [← heq]; exact (ndDedup_nodup G.vertices).filter _
            have hab_ne : a ≠ b :=
              (List.nodup_cons.mp hnodup).1 ∘ fun h ↦ h ▸ List.mem_cons_self
            have ha_mem : a ∈ a :: b :: rest' := List.mem_cons_self
            have hb_mem : b ∈ a :: b :: rest' := List.mem_cons_of_mem a List.mem_cons_self
            intro u hu v hv
            by_cases huv : u = v
            · subst huv; simp [uAdjBool]
            · have hu_b : ∀ x ∈ a :: b :: rest', x ≠ b → uAdjBool G x b = false := by
                intro x hx hxb
                rcases eq_or_ne x a with rfl | hxa
                · exact hcl_f
                · rcases (hC_twin _ hC a ha_mem x hx).2.2 with rfl | htw
                  · exact (hxa rfl).elim
                  · rw [← htw b (hC_sub_G b hb_mem) hab_ne.symm hxb.symm]; exact hcl_f
              rcases eq_or_ne u b with rfl | hub
              · have h1 := hu_b v hv (Ne.symm huv)
                by_contra hne
                have ht : uAdjBool G u v = true := Bool.eq_true_of_not_eq_false hne
                have hsym := (uAdjBool_eq_true_iff G ⟨v, hC_sub_G v hv⟩ ⟨u, hC_sub_G u hu⟩).mpr
                  ((uAdjBool_eq_true_iff G ⟨u, hC_sub_G u hu⟩ ⟨v, hC_sub_G v hv⟩).mp ht).symm
                rw [hsym] at h1; cases h1
              · have h1 := hu_b u hu hub
                rcases eq_or_ne v b with rfl | hvb
                · exact h1
                · rcases (hC_twin _ hC b hb_mem v hv).2.2 with rfl | htw
                  · exact (hvb rfl).elim
                  · have hbu : uAdjBool G b u = false := by
                      by_contra hne
                      have ht : uAdjBool G b u = true := Bool.eq_true_of_not_eq_false hne
                      have hsym :=
                        (uAdjBool_eq_true_iff G ⟨u, hC_sub_G u hu⟩ ⟨b, hC_sub_G b hb_mem⟩).mpr
                          ((uAdjBool_eq_true_iff G ⟨b, hC_sub_G b hb_mem⟩
                            ⟨u, hC_sub_G u hu⟩).mp ht).symm
                      rw [hsym] at h1; cases h1
                    have hvu : uAdjBool G v u = false := by
                      rw [← htw u (hC_sub_G u hu) hub huv]; exact hbu
                    by_contra hne
                    have ht : uAdjBool G u v = true := Bool.eq_true_of_not_eq_false hne
                    have hsym :=
                      (uAdjBool_eq_true_iff G ⟨v, hC_sub_G v hv⟩ ⟨u, hC_sub_G u hu⟩).mpr
                        ((uAdjBool_eq_true_iff G ⟨u, hC_sub_G u hu⟩
                          ⟨v, hC_sub_G v hv⟩).mp ht).symm
                    rw [hsym] at hvu; cases hvu
      by_cases hex : ∃ (u : {w // w ∈ G.vertices}) (hu : u.1 ∈ R),
          u.1 ∈ C ∧ (⟨u, hu⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) ∈ I_set
      · obtain ⟨u, huR, huC, huI⟩ := hex
        have huV0 : u.1 ∈ V0 := (hV0_iff u huR).mpr (hI_mis.1 huI)
        have hC0_ne : C0.isEmpty = false := by
          rw [List.isEmpty_eq_false_iff_exists_mem]
          exact ⟨u.1, List.mem_filter.mpr ⟨huC, decide_eq_true huV0⟩⟩
        refine ⟨C0, ?_, fun w hw ↦ (List.mem_filter.mp hw).1, fun v hvR hvC ↦ ?_⟩
        · simp [classOptions, hcl_f, hC0_ne, C0]
        · constructor
          · intro hvC0
            have hvV0 : v.1 ∈ V0 := of_decide_eq_true (List.mem_filter.mp hvC0).2
            have hvL0 : (⟨v, hvR⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) ∈ GR.layer 0 :=
              (hV0_iff v hvR).mp hvV0
            have hJ_sub : insert (⟨v, hvR⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) I_set ⊆
                GR.layer 0 := Set.insert_subset hvL0 hI_mis.1
            have hJ_ind : GR.underlyingGraph.IsIndepSet
                (insert (⟨v, hvR⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) I_set) := by
              intro a ha b hb hab hadj
              have hadj_sym : ∀ (x : {v : {w // w ∈ G.vertices} // v.1 ∈ R}),
                  x ∈ I_set → (⟨v, hvR⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) ≠ x →
                  ¬ GR.underlyingGraph.Adj ⟨v, hvR⟩ x := by
                intro x hxI hvx hadj'
                have hxne : x.1.1 ≠ v.1 := fun h ↦ hvx (Subtype.ext (Subtype.ext h.symm))
                by_cases hxC : x.1.1 ∈ C
                · have hf := his_adj v.1 hvC x.1.1 hxC
                  have ht := (uAdjBool_eq_true_iff G v x.1).mpr hadj'
                  rw [ht] at hf; cases hf
                · have hxu : x.1.1 ≠ u.1 := fun h ↦ hxC (h ▸ huC)
                  rcases (hC_twin C hC v.1 hvC u.1 huC).2.2 with hvu | htw
                  · have heq : (⟨v, hvR⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) = ⟨u, huR⟩ :=
                      Subtype.ext (Subtype.ext hvu)
                    rw [heq] at hadj' hvx
                    exact hI_mis.2.1 huI hxI hvx hadj'
                  · have ht1 : uAdjBool G v.1 x.1.1 = true :=
                      (uAdjBool_eq_true_iff G v x.1).mpr hadj'
                    rw [htw x.1.1 x.1.2 hxne hxu] at ht1
                    have hadj_u := (uAdjBool_eq_true_iff G u x.1).mp ht1
                    exact hI_mis.2.1 huI hxI
                      (fun h ↦ hxu (congrArg (fun z ↦ z.1.1) h.symm)) hadj_u
              rcases Set.mem_insert_iff.mp ha with rfl | haI <;>
                rcases Set.mem_insert_iff.mp hb with rfl | hbI
              · exact hab rfl
              · exact hadj_sym b hbI hab hadj
              · exact hadj_sym a haI hab.symm hadj.symm
              · exact hI_mis.2.1 haI hbI hab hadj
            have heq := hI_mis.2.2 _ hJ_sub hJ_ind (Set.subset_insert _ _)
            rw [← heq]; exact Set.mem_insert _ _
          · intro hvI
            exact List.mem_filter.mpr ⟨hvC, decide_eq_true ((hV0_iff v hvR).mpr (hI_mis.1 hvI))⟩
      · push Not at hex
        refine ⟨[], ?_, fun _ h ↦ (List.not_mem_nil h).elim, fun v hvR hvC ↦ ?_⟩
        · dsimp only [classOptions]; simp only [hcl_f, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp
        · exact ⟨fun h ↦ (List.not_mem_nil h).elim, fun hvI ↦ (hex v hvR hvC hvI).elim⟩
  have hfold : ∀ (cs : List (List ℕ)), (∀ C ∈ cs, C ∈ classes) →
      (∀ C ∈ cs, isCliqueClassBool G C = true → C.length ≤ k) →
      (k + 1) ^ cs.length ≤ P →
      (cs.foldl (candStep G V0 P) [[]]).length ≤ (k + 1) ^ cs.length ∧
        ∃ I ∈ cs.foldl (candStep G V0 P) [[]],
          (∀ w ∈ I, ∃ C ∈ cs, w ∈ C) ∧
          ∀ C ∈ cs, ∀ (v : {w // w ∈ G.vertices}) (hv : v.1 ∈ R), v.1 ∈ C →
            (v.1 ∈ I ↔ (⟨v, hv⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) ∈ I_set) := by
    intro cs
    induction cs using List.reverseRecOn with
    | nil =>
      intro _ _ _
      exact ⟨by simp, [], List.mem_singleton_self _, fun _ h ↦ (List.not_mem_nil h).elim,
        fun _ h ↦ (List.not_mem_nil h).elim⟩
    | append_singleton pref C ih =>
      intro hcs_mem hcs_clq hcs_P
      have hpref_mem : ∀ C' ∈ pref, C' ∈ classes := fun C' h ↦ hcs_mem C' (List.mem_append_left _ h)
      have hC_mem : C ∈ classes := hcs_mem C (List.mem_append_right _ List.mem_cons_self)
      have hpref_clq : ∀ C' ∈ pref, isCliqueClassBool G C' = true → C'.length ≤ k :=
        fun C' h ↦ hcs_clq C' (List.mem_append_left _ h)
      have hC_clq : isCliqueClassBool G C = true → C.length ≤ k :=
        hcs_clq C (List.mem_append_right _ List.mem_cons_self)
      have hlen_app : (pref ++ [C]).length = pref.length + 1 := by simp
      rw [hlen_app, pow_succ] at hcs_P
      have hpref_P : (k + 1) ^ pref.length ≤ P :=
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans hcs_P
      obtain ⟨hlen_pref, I₀, hI₀_mem, hI₀_in, hI₀_iff⟩ := ih hpref_mem hpref_clq hpref_P
      obtain ⟨opt, hopt_mem, hopt_sub, hopt_iff⟩ := hC_opt C hC_mem
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := pref.foldl (candStep G V0 P) [[]]
      have hraw_len : ((acc.flatMap fun I ↦
          (classOptions G V0 C).map fun o ↦ I ++ o).filter (isIndepListBool G)).length ≤
            (k + 1) ^ (pref.length + 1) := by
        rw [pow_succ]
        exact (candStep_length_le G V0 k acc C hC_clq hk1).trans
          (Nat.mul_le_mul_right (k + 1) hlen_pref)
      have htake_eq : candStep G V0 P acc C =
          (acc.flatMap fun I ↦
            (classOptions G V0 C).map fun o ↦ I ++ o).filter (isIndepListBool G) := by
        unfold candStep
        exact List.take_of_length_le (hraw_len.trans (by rw [pow_succ]; exact hcs_P))
      rw [htake_eq]
      refine ⟨by simpa [hlen_app] using hraw_len, I₀ ++ opt, ?_, ?_, ?_⟩
      · refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
          ⟨I₀, hI₀_mem, List.mem_map.mpr ⟨opt, hopt_mem, rfl⟩⟩, ?_⟩
        have hmem_Iset : ∀ w ∈ I₀ ++ opt, ∃ (hwG : w ∈ G.vertices) (hwR : w ∈ R),
            (⟨⟨w, hwG⟩, hwR⟩ : {v : {w // w ∈ G.vertices} // v.1 ∈ R}) ∈ I_set := by
          intro w hw
          rcases List.mem_append.mp hw with hw0 | hwo
          · obtain ⟨C', hC'pref, hwC'⟩ := hI₀_in w hw0
            have hwG : w ∈ G.vertices := (hC_twin C' (hpref_mem C' hC'pref) w hwC' w hwC').1
            have hwR : w ∈ R := (candIndepZero_sound G pref P R I₀ hI₀_mem).1 w hw0 |>.1
            exact ⟨hwG, hwR, (hI₀_iff C' hC'pref ⟨w, hwG⟩ hwR hwC').mp hw0⟩
          · have hwC : w ∈ C := hopt_sub w hwo
            have hwG : w ∈ G.vertices := (hC_twin C hC_mem w hwC w hwC).1
            have hwR : w ∈ R :=
              (List.mem_filter.mp (mem_classOptions_subset G V0 C opt hopt_mem w hwo).1).1
            exact ⟨hwG, hwR, (hopt_iff ⟨w, hwG⟩ hwR hwC).mp hwo⟩
        simp only [isIndepListBool, List.all_eq_true, Bool.not_eq_true']
        intro a ha b hb
        obtain ⟨haG, haR, haI⟩ := hmem_Iset a ha
        obtain ⟨hbG, hbR, hbI⟩ := hmem_Iset b hb
        by_contra hne
        have hadj :=
          (uAdjBool_eq_true_iff G ⟨a, haG⟩ ⟨b, hbG⟩).mp (Bool.eq_true_of_not_eq_false hne)
        exact hI_mis.2.1 haI hbI (fun h ↦ hadj.ne (congrArg Subtype.val h)) hadj
      · intro w hw
        rcases List.mem_append.mp hw with hw0 | hwo
        · obtain ⟨C', hC', hwC'⟩ := hI₀_in w hw0
          exact ⟨C', List.mem_append_left _ hC', hwC'⟩
        · exact ⟨C, List.mem_append_right _ List.mem_cons_self, hopt_sub w hwo⟩
      · intro C' hC' v hvR hvC'
        simp only [List.mem_append]
        rcases List.mem_append.mp hC' with hC'pref | hC'eq
        · rw [← hI₀_iff C' hC'pref v hvR hvC']
          refine ⟨fun h ↦ h.elim id fun hvo ↦ ?_, Or.inl⟩
          have hvC := hopt_sub v.1 hvo
          exact (hI₀_iff C' hC'pref v hvR hvC').mpr ((hopt_iff v hvR hvC).mp hvo)
        · obtain rfl := List.mem_singleton.mp hC'eq
          rw [← hopt_iff v hvR hvC']
          refine ⟨fun h ↦ h.elim (fun hv0 ↦ ?_) id, Or.inr⟩
          obtain ⟨C'', hC''pref, hvC''⟩ := hI₀_in v.1 hv0
          exact (hopt_iff v hvR hvC').mpr ((hI₀_iff C'' hC''pref v hvR hvC'').mp hv0)
  obtain ⟨hlen, I, hI_mem, _, hI_iff⟩ := hfold classes (fun _ h ↦ h) hk_clq hP
  refine ⟨hlen, I, hI_mem, fun v hvR ↦ ?_⟩
  have hv_in_class : ∃ C ∈ classes, v.1 ∈ C := by
    have hvV : v.1 ∈ V := (hV_mem v.1).mpr v.2
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hvV
    have hex : ∃ j < V.length, sameTwinBool G V (V.getD j 0) v.1 = true :=
      ⟨idx, hidx_lt, by
        rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
        exact (sameTwinBool_eq_true_iff G V hV_mem v v).mpr (Or.inl rfl)⟩
    let j₀ := Nat.find hex
    have hj₀_lt : j₀ < V.length := (Nat.find_spec hex).1
    have hj₀_tw : sameTwinBool G V (V.getD j₀ 0) v.1 = true := (Nat.find_spec hex).2
    refine ⟨V.filter fun w ↦ sameTwinBool G V (V.getD j₀ 0) w, ?_,
      List.mem_filter.mpr ⟨hvV, hj₀_tw⟩⟩
    simp only [classes, twinClasses, List.mem_map, List.mem_filter, List.mem_range,
      Bool.not_eq_true', List.any_eq_false]
    refine ⟨j₀, ⟨hj₀_lt, fun m hm hmt ↦ ?_⟩, rfl⟩
    have hmG : V.getD m 0 ∈ G.vertices := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact (hV_mem _).mp (List.getElem_mem _)
    have hjG : V.getD j₀ 0 ∈ G.vertices := by
      rw [List.getD_eq_getElem _ _ hj₀_lt]; exact (hV_mem _).mp (List.getElem_mem _)
    have h1 := (sameTwinBool_eq_true_iff G V hV_mem ⟨_, hmG⟩ ⟨_, hjG⟩).mp hmt
    have h2 := (sameTwinBool_eq_true_iff G V hV_mem ⟨_, hjG⟩ v).mp hj₀_tw
    have hmv : sameTwinBool G V (V.getD m 0) v.1 = true := by
      refine (sameTwinBool_eq_true_iff G V hV_mem ⟨_, hmG⟩ v).mpr ?_
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1 ▸ h2)
      · exact Or.inr (h2 ▸ h1)
      · by_cases heq : (⟨V.getD m 0, hmG⟩ : {w // w ∈ G.vertices}) = v
        · exact Or.inl heq
        · exact Or.inr (areTwins_trans h1 h2 heq)
    exact Nat.find_min hex hm ⟨by omega, hmv⟩
  obtain ⟨C, hC_mem, hvC⟩ := hv_in_class
  exact hI_iff C hC_mem v hvR hvC

/-- Soundness and completeness of `solveNdPadded` at padding `2 ^ ndPadExp x`. -/
theorem solveNdPadded_eq_true_iff (x : MixedColoringInstance) :
    x ∈ MixedColoring ↔ solveNdPadded (x, 2 ^ ndPadExp x) = true := by
  let G := x.graph
  let V := ndDedup G.vertices
  let k := ndCappedK x
  have hV_mem : ∀ w, w ∈ V ↔ w ∈ G.vertices := mem_ndDedup_iff G.vertices
  by_cases hacyc : G.toMixedGraph.IsAcyclic
  · have ha_true : G.isAcyclicBool = true :=
      (MixedGraphInstance.isAcyclicBool_eq_true_iff G).mpr hacyc
    by_cases hbig : V.length ≤ k
    · have hout : solveNdPadded (x, 2 ^ ndPadExp x) = true := by
        dsimp only [solveNdPadded]; simp [G, V, k, ha_true, hbig]
      simp only [hout, iff_true, mem_MixedColoring_iff]
      have hcard : Fintype.card {v // v ∈ G.vertices} ≤ V.length := by
        have heq : {v // v ∈ G.vertices} ≃ {v // v ∈ V} :=
          Equiv.subtypeEquivRight fun v ↦ (hV_mem v).symm
        rw [Fintype.card_congr heq]
        have heq2 : {v // v ∈ V} ≃ {v // v ∈ V.toFinset} :=
          Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm
        rw [Fintype.card_congr heq2, Fintype.card_coe]
        exact V.toFinset_card_le
      have hk_le : k ≤ x.k := by dsimp only [k]; rw [ndCappedK_eq]; exact Nat.min_le_right _ _
      exact G.toMixedGraph.colorable_of_isAcyclic_card_le hacyc (hcard.trans (hbig.trans hk_le))
    · have hkx : k = x.k := by
        have h1 : k = min (V.length + 1) x.k := ndCappedK_eq x
        omega
      let classes := twinClasses G V
      let P := 2 ^ ndPadExp x
      have hP_exp : ndPadExp x = (k + 1) * (classes.length * k + classes.length + 1) := by
        dsimp only [ndPadExp]
        simp [G, V, k, classes, ha_true, hbig]
      have hP_ge : (k + 1) ^ (classes.length * k + classes.length + 1) ≤ P := by
        dsimp only [P]
        rw [hP_exp, pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) _
      by_cases hbig_clq : classes.any fun C ↦ isCliqueClassBool G C && decide (k < C.length)
      · have hout : solveNdPadded (x, 2 ^ ndPadExp x) = false := by
          dsimp only [solveNdPadded]
          simp [G, V, k, classes, ha_true, hbig, hbig_clq]
        rw [hout]; simp only [Bool.false_eq_true, iff_false, mem_MixedColoring_iff]
        intro hcol
        obtain ⟨C, hC_mem, hC_cond⟩ := List.any_eq_true.mp hbig_clq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hC_cond
        obtain ⟨hcl, hC_gt⟩ := hC_cond
        obtain ⟨c⟩ := hcol
        have hC_nodup : C.Nodup := by
          simp only [classes, twinClasses, List.mem_map] at hC_mem
          obtain ⟨_, _, rfl⟩ := hC_mem
          exact (ndDedup_nodup G.vertices).filter _
        have hC_sub_G : ∀ w ∈ C, w ∈ G.vertices := by
          simp only [classes, twinClasses, List.mem_map] at hC_mem
          obtain ⟨_, _, rfl⟩ := hC_mem
          exact fun w hw ↦ (hV_mem w).mp (List.mem_filter.mp hw).1
        have hC_twin : ∀ u (hu : u ∈ C), ∀ v (hv : v ∈ C), u ≠ v →
            G.toMixedGraph.underlyingGraph.Adj ⟨u, hC_sub_G u hu⟩ ⟨v, hC_sub_G v hv⟩ := by
          simp only [classes, twinClasses, List.mem_map] at hC_mem
          obtain ⟨idx, hidx, rfl⟩ := hC_mem
          have hidx_lt : idx < V.length := List.mem_range.mp (List.mem_filter.mp hidx).1
          have hrG : V.getD idx 0 ∈ G.vertices := by
            rw [List.getD_eq_getElem _ _ hidx_lt]; exact (hV_mem _).mp (List.getElem_mem hidx_lt)
          have htw_set : G.toMixedGraph.underlyingGraph.IsTwinClass
              {v : {w // w ∈ G.vertices} | sameTwinBool G V (V.getD idx 0) v.1 = true} := by
            rw [SimpleGraph.isTwinClass_iff]
            intro a b ha hb hab
            have h1 := (sameTwinBool_eq_true_iff G V hV_mem ⟨_, hrG⟩ a).mp ha
            have h2 := (sameTwinBool_eq_true_iff G V hV_mem ⟨_, hrG⟩ b).mp hb
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact (hab (h1.symm.trans h2)).elim
            · exact h1 ▸ h2
            · exact h2 ▸ h1.symm
            · exact areTwins_trans h1.symm h2 hab
          rcases htw_set.adj_all_or_none with hall | hnone
          · intro u hu v hv huv
            exact hall (List.mem_filter.mp hu).2 (List.mem_filter.mp hv).2
              (fun h ↦ huv (congrArg Subtype.val h))
          · exfalso
            clear hC_gt hC_nodup hC_sub_G
            cases hCe : V.filter (fun v ↦ sameTwinBool G V (V.getD idx 0) v) with
            | nil => rw [hCe] at hcl; simp [isCliqueClassBool] at hcl
            | cons a rest =>
              cases rest with
              | nil => rw [hCe] at hcl; simp [isCliqueClassBool] at hcl
              | cons b rest' =>
                rw [hCe] at hcl
                simp only [isCliqueClassBool] at hcl
                have haC : a ∈ V.filter (fun v ↦ sameTwinBool G V (V.getD idx 0) v) := by
                  rw [hCe]; exact List.mem_cons_self
                have hbC : b ∈ V.filter (fun v ↦ sameTwinBool G V (V.getD idx 0) v) := by
                  rw [hCe]; exact List.mem_cons_of_mem a List.mem_cons_self
                have hadj := (uAdjBool_eq_true_iff G ⟨a, (hV_mem a).mp (List.mem_filter.mp haC).1⟩
                  ⟨b, (hV_mem b).mp (List.mem_filter.mp hbC).1⟩).mp hcl
                exact hnone (List.mem_filter.mp haC).2 (List.mem_filter.mp hbC).2 hadj
        let f : Fin C.length → Fin x.k := fun i ↦
          c.color ⟨C[i.1]'i.2, hC_sub_G _ (List.getElem_mem i.2)⟩
        have hf_inj : Function.Injective f := by
          intro i j hij
          by_contra hne
          have hne_v : C[i.1]'i.2 ≠ C[j.1]'j.2 := fun heq ↦
            hne (Fin.ext ((List.Nodup.getElem_inj_iff hC_nodup).mp heq))
          have hadj := hC_twin _ (List.getElem_mem i.2) _ (List.getElem_mem j.2) hne_v
          exact properColoring_underlying_ne c hadj hij
        have hcard := Fintype.card_le_of_injective f hf_inj
        simp only [Fintype.card_fin] at hcard
        omega
      · have hclq_ok : ∀ C ∈ classes, isCliqueClassBool G C = true → C.length ≤ k := by
          intro C hC hcl
          by_contra hgt
          have hgt' : k < C.length := by omega
          exact hbig_clq (List.any_eq_true.mpr ⟨C, hC, by simp [hcl, hgt']⟩)
        have hbig_f : (classes.any fun C ↦ isCliqueClassBool G C && decide (k < C.length)) =
            false := Bool.eq_false_iff.mpr hbig_clq
        have hout : solveNdPadded (x, 2 ^ ndPadExp x) =
            ((ndBranchRound G classes P)^[k] [V]).any List.isEmpty := by
          dsimp only [solveNdPadded]
          change (if !G.isAcyclicBool = true then false
            else if decide (V.length ≤ k) = true then true
            else if (classes.any fun C ↦ isCliqueClassBool G C && decide (k < C.length)) = true
            then false else ((ndBranchRound G classes P)^[k] [V]).any List.isEmpty) = _
          simp [ha_true, hbig, hbig_f]
        rw [hout, mem_MixedColoring_iff]
        constructor
        · intro hcol
          by_cases hk0 : k = 0
          · have hV_pos : 0 < V.length := by omega
            obtain ⟨v0, hv0⟩ := List.exists_mem_of_length_pos hV_pos
            obtain ⟨c⟩ := hcol
            exact Fin.elim0 ((hkx ▸ hk0) ▸ c.color ⟨v0, (hV_mem v0).mp hv0⟩)
          · have hk1 : 1 ≤ k := by omega
            have hP_cand : (k + 1) ^ classes.length ≤ P :=
              (Nat.pow_le_pow_right (by omega) (by omega)).trans hP_ge
            have hinv : ∀ r ≤ k,
                ((ndBranchRound G classes P)^[r] [V]).length ≤ (k + 1) ^ (classes.length * r) ∧
                ∃ R ∈ (ndBranchRound G classes P)^[r] [V],
                  (∀ v ∈ R, v ∈ G.vertices) ∧
                  (G.toMixedGraph.induce {v : {w // w ∈ G.vertices} | v.1 ∈ R}).Colorable
                    (k - r) := by
              intro r hr
              induction r with
              | zero =>
                refine ⟨by simp, V, List.mem_singleton_self V, fun v hv ↦ (hV_mem v).mp hv, ?_⟩
                obtain ⟨c⟩ := hcol
                refine ⟨{
                  color := fun v ↦ Fin.cast (by omega) (c.color v.1)
                  valid_edge := fun he heq ↦ c.valid_edge he (Fin.cast_injective _ heq)
                  valid_arc := fun ha ↦ by
                    have hlt : (c.color _).1 < (c.color _).1 := c.valid_arc ha
                    exact Fin.lt_def.mpr hlt }⟩
              | succ r ih =>
                obtain ⟨hlen_r, R, hR_mem, hR_sub, hR_col⟩ := ih (by omega)
                rw [Function.iterate_succ_apply']
                set fr := (ndBranchRound G classes P)^[r] [V]
                have hraw_len : (fr.flatMap fun R' ↦
                    (candIndepZero G classes P R').map fun I ↦
                      R'.filter fun v ↦ decide (v ∉ I)).length ≤
                      (k + 1) ^ (classes.length * (r + 1)) := by
                  have hcand_len : ∀ R' ∈ fr,
                      (candIndepZero G classes P R').length ≤ (k + 1) ^ classes.length := by
                    intro R' _
                    let V0' := R'.filter fun v ↦ !ndHasIncoming G.arcs R' v
                    have hfl : ∀ (cs : List (List ℕ)), (∀ C ∈ cs, C ∈ classes) →
                        (cs.foldl (candStep G V0' P) [[]]).length ≤ (k + 1) ^ cs.length := by
                      intro cs
                      induction cs using List.reverseRecOn with
                      | nil => intro _; simp
                      | append_singleton pref C ihc =>
                        intro hcs
                        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
                          List.length_append, List.length_singleton, pow_succ]
                        have h1 := ihc (fun C' h ↦ hcs C' (List.mem_append_left _ h))
                        have h3 := candStep_length_le G V0' k
                          (pref.foldl (candStep G V0' P) [[]]) C
                          (hclq_ok C (hcs C (List.mem_append_right _ List.mem_cons_self))) hk1
                        exact (List.take_sublist _ _).length_le.trans
                          (h3.trans (Nat.mul_le_mul_right _ h1))
                    exact hfl classes (fun _ h ↦ h)
                  have hsum : ∀ (l : List (List ℕ)),
                      (∀ R' ∈ l, (candIndepZero G classes P R').length ≤ (k + 1) ^ classes.length) →
                      (l.flatMap fun R' ↦ (candIndepZero G classes P R').map fun I ↦
                        R'.filter fun v ↦ decide (v ∉ I)).length ≤
                        l.length * (k + 1) ^ classes.length := by
                    intro l
                    induction l with
                    | nil => intro _; simp
                    | cons a rest ihl =>
                      intro hl
                      simp only [List.flatMap_cons, List.length_append, List.length_map,
                        List.length_cons]
                      have h1 := hl a List.mem_cons_self
                      have h2 := ihl (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
                      nlinarith
                  calc (fr.flatMap fun R' ↦ (candIndepZero G classes P R').map fun I ↦
                          R'.filter fun v ↦ decide (v ∉ I)).length
                      ≤ fr.length * (k + 1) ^ classes.length := hsum fr hcand_len
                    _ ≤ (k + 1) ^ (classes.length * r) * (k + 1) ^ classes.length :=
                        Nat.mul_le_mul_right _ hlen_r
                    _ = (k + 1) ^ (classes.length * (r + 1)) := by
                        rw [← pow_add, Nat.mul_succ]
                have hP_step : (k + 1) ^ (classes.length * (r + 1)) ≤ P :=
                  (Nat.pow_le_pow_right (by omega) (by
                    have : classes.length * (r + 1) ≤ classes.length * k :=
                      Nat.mul_le_mul_left _ hr
                    omega)).trans hP_ge
                have htake_eq : ndBranchRound G classes P fr =
                    fr.flatMap fun R' ↦ (candIndepZero G classes P R').map fun I ↦
                      R'.filter fun v ↦ decide (v ∉ I) := by
                  unfold ndBranchRound
                  exact List.take_of_length_le (hraw_len.trans hP_step)
                rw [htake_eq]
                refine ⟨hraw_len, ?_⟩
                let GR := G.toMixedGraph.induce {v : {w // w ∈ G.vertices} | v.1 ∈ R}
                have hGR_acyc : GR.IsAcyclic := hacyc.induce _
                by_cases hR_nil : R = []
                · have hnil_cand : [] ∈ candIndepZero G classes P R := by
                    have hV0_nil : R.filter (fun v ↦ !ndHasIncoming G.arcs R v) = [] := by
                      simp [hR_nil]
                    have hnil_in : ∀ (cs : List (List ℕ)), (∀ C ∈ cs, C ∈ classes) →
                        (k + 1) ^ cs.length ≤ P →
                        (cs.foldl (candStep G [] P) [[]]).length ≤ (k + 1) ^ cs.length ∧
                          [] ∈ cs.foldl (candStep G [] P) [[]] := by
                      intro cs
                      induction cs using List.reverseRecOn with
                      | nil => intro _ _; exact ⟨by simp, List.mem_singleton_self []⟩
                      | append_singleton pref C ihc =>
                        intro hcs hcs_P
                        have hlen_app : (pref ++ [C]).length = pref.length + 1 := by simp
                        rw [hlen_app, pow_succ] at hcs_P
                        have hpref_P : (k + 1) ^ pref.length ≤ P :=
                          (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans hcs_P
                        obtain ⟨hlen_p, hnil_p⟩ :=
                          ihc (fun x hx ↦ hcs x (List.mem_append_left _ hx)) hpref_P
                        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
                        have hcl_C := hclq_ok C (hcs C (List.mem_append_right _ List.mem_cons_self))
                        have hraw : (((pref.foldl (candStep G [] P) [[]]).flatMap fun I ↦
                            (classOptions G [] C).map fun o ↦ I ++ o).filter
                              (isIndepListBool G)).length ≤ (k + 1) ^ (pref.length + 1) := by
                          rw [pow_succ]
                          exact (candStep_length_le G [] k _ C hcl_C hk1).trans
                            (Nat.mul_le_mul_right _ hlen_p)
                        have htake : candStep G [] P (pref.foldl (candStep G [] P) [[]]) C =
                            ((pref.foldl (candStep G [] P) [[]]).flatMap fun I ↦
                              (classOptions G [] C).map fun o ↦ I ++ o).filter
                                (isIndepListBool G) := by
                          unfold candStep
                          exact List.take_of_length_le
                            (hraw.trans (by rw [pow_succ]; exact hcs_P))
                        rw [htake]
                        refine ⟨by simpa [hlen_app] using hraw, List.mem_filter.mpr
                          ⟨List.mem_flatMap.mpr ⟨[], hnil_p, List.mem_map.mpr ⟨[], ?_, rfl⟩⟩,
                            by simp [isIndepListBool]⟩⟩
                        dsimp only [classOptions]; split_ifs <;> simp
                    unfold candIndepZero; rw [hV0_nil]
                    exact (hnil_in classes (fun _ h ↦ h) hP_cand).2
                  refine ⟨[], List.mem_flatMap.mpr ⟨R, hR_mem,
                    List.mem_map.mpr ⟨[], hnil_cand, by simp [hR_nil]⟩⟩,
                    fun _ h ↦ (List.not_mem_nil h).elim, ⟨{
                      color := fun v ↦ False.elim (List.not_mem_nil v.2)
                      valid_edge := fun {u} _ ↦ False.elim (List.not_mem_nil u.2)
                      valid_arc := fun {u} _ ↦ False.elim (List.not_mem_nil u.2) }⟩⟩
                · obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil R hR_nil
                  have hGR_ne : Nonempty {v : {w // w ∈ G.vertices} // v.1 ∈ R} :=
                    ⟨⟨⟨v0, hR_sub v0 hv0⟩, hv0⟩⟩
                  obtain ⟨I_set, hI_mis, hchi_eq⟩ :=
                    ((claim_mis0_coloring_property GR hGR_acyc).2.2 hGR_ne).2.1
                  obtain ⟨_, I, hI_mem, hI_iff⟩ :=
                    candIndepZero_complete G k P hk1 hclq_ok hP_cand R hR_sub I_set hI_mis
                  refine ⟨R.filter fun v ↦ decide (v ∉ I),
                    List.mem_flatMap.mpr ⟨R, hR_mem, List.mem_map.mpr ⟨I, hI_mem, rfl⟩⟩,
                    fun v hv ↦ hR_sub v (List.mem_filter.mp hv).1, ?_⟩
                  have hchi_le : GR.chromaticNumber ≤ k - r :=
                    (GR.colorable_iff_chromaticNumber_le hGR_acyc (k - r)).mp hR_col
                  have hsub_col : (GR.induce I_setᶜ).Colorable (k - (r + 1)) :=
                    (GR.induce I_setᶜ).colorable_iff_chromaticNumber_le (hGR_acyc.induce I_setᶜ)
                      (k - (r + 1)) |>.mpr (by omega)
                  obtain ⟨c'⟩ := hsub_col
                  refine ⟨{
                    color := fun v ↦
                      have hvR : v.1.1 ∈ R := (List.mem_filter.mp v.2).1
                      have hvnotI : v.1.1 ∉ I := of_decide_eq_true (List.mem_filter.mp v.2).2
                      c'.color ⟨⟨v.1, hvR⟩, fun hmem ↦ hvnotI ((hI_iff v.1 hvR).mpr hmem)⟩
                    valid_edge := fun he ↦ c'.valid_edge he
                    valid_arc := fun ha ↦ c'.valid_arc ha }⟩
            obtain ⟨_, R_end, hR_mem, hR_sub, hR_col⟩ := hinv k le_rfl
            rw [Nat.sub_self] at hR_col
            obtain ⟨c0⟩ := hR_col
            have hR_nil : R_end = [] := by
              by_contra hne
              obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil R_end hne
              exact Fin.elim0 (c0.color ⟨⟨v0, hR_sub v0 hv0⟩, hv0⟩)
            exact List.any_eq_true.mpr ⟨R_end, hR_mem, by simp [hR_nil]⟩
        · intro hany
          obtain ⟨R', hR'_mem, hR'_emp⟩ := List.any_eq_true.mp hany
          obtain ⟨R0, hR0_mem, hcol⟩ := ndBranchRound_sound G classes P k [V] ⟨R', hR'_mem, hR'_emp⟩
          rw [List.mem_singleton.mp hR0_mem] at hcol
          obtain ⟨c⟩ := hcol
          rw [← hkx]
          exact ⟨{
            color := fun v ↦ c.color ⟨v, (hV_mem v.1).mpr v.2⟩
            valid_edge := fun he ↦ c.valid_edge he
            valid_arc := fun ha ↦ c.valid_arc ha }⟩
  · have ha_false : G.isAcyclicBool = false :=
      Bool.eq_false_iff.mpr fun h ↦ hacyc ((MixedGraphInstance.isAcyclicBool_eq_true_iff G).mp h)
    have hout : solveNdPadded (x, 2 ^ ndPadExp x) = false := by
      dsimp only [solveNdPadded]; simp [G, ha_false]
    rw [hout]; simp only [Bool.false_eq_true, iff_false, mem_MixedColoring_iff]
    exact fun hcol ↦ hacyc hcol.isAcyclic

end Papers.arxiv_2604_15274
