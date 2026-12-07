module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf van Lieshout, Bart van Rossum, "Line
   Planning at Scale: Models, Methods, and Insights", arXiv:2606.24386,
   https://arxiv.org/abs/2606.24386v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24386.Formulations
public import Mathlib.Logic.Relation

import PaperLib.Combinatorics.Network.MinCostFlow
import Mathlib.Tactic.Linarith

/-!
# Demand Sparsification: OD Splitting (Section 5.3)

Mathematical analysis of OD-pair demand splitting from *Line Planning at Scale: Models, Methods,
and Insights* (`arXiv:2606.24386`, Section 5.3; through-station aggregation lives in
`ThroughAggregation.lean` and line-supported OD splitting lives in `SupportedSparsification.lean`):

## Main declarations

- **DPTN shortest routes & splitting (`Section 5.3`)**: `DPTNStationRoute`, `dptnWalkTransfers`,
  `dptnStationRouteTransfers`, `IsDirectDPTNRoute`, `IsShortestDPTNRoute`,
  `IsMinLenShortestDPTNRoute`, `dptnRoute_split_at_transfer`,
  `IsMinLenShortestDPTNRoute.transfer_ne_endpoints`, `isShortestDPTNRoute_split`,
  `minShortestDPTNLength`, `IsDemandMatrix`, `odSplitMatrix`, `IsODSplitStep`,
  `IsODSplitStep.isDemandMatrix`, `IsODSplitStep.netFlow_eq`, `IsODSplitStep.totalDemand_eq`,
  `odSplitPotential`, `IsODSplitStep.potential_lt`, `exists_odSplitting_terminal`.

## Source correspondence

- `Sections/5Solution.tex`, Section 5.3 (`sec:preprocessing`, *OD splitting*):
  `IsODSplitStep`, `exists_odSplitting_terminal` (line-supported OD splitting lives in
  `SupportedSparsification.lean` alongside `ThroughAggregation.lean`).

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### Part 1: OD Splitting (Section 5.3) -/

section ODSplitting

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- A simple directed path in the DPTN between arbitrary station OD-nodes `od o` and `od d`. -/
abbrev DPTNStationRoute (o d : S) : Type u :=
  TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)

/-- Boolean indicator selecting DPTN transfer arcs (`DPTNHom.isTransfer`). -/
def dptnIsTransferBool {a b : DPTNVertex inst} (e : DPTNHom inst a b) : Bool :=
  match a, b, e with
  | .trv _ _ _ .arr, .trv _ _ _ .dep, e' => decide (e'.2 = DPTNMoveKind.transfer)
  | _, _, _ => false

lemma dptnIsTransferBool_eq_true_iff {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    dptnIsTransferBool inst e = true ↔ DPTNHom.isTransfer e := by
  rw [DPTNHom.isTransfer_def]
  cases a with
  | od _ => simp [dptnIsTransferBool]
  | trv _ _ _ k => cases k with
    | dep => simp [dptnIsTransferBool]
    | arr => cases b with
      | od _ => simp [dptnIsTransferBool]
      | trv _ _ _ k' => cases k' <;> simp [dptnIsTransferBool]

/-- Number of transfer arcs (`DPTNHom.isTransfer`) traversed by a DPTN walk. -/
def dptnWalkTransfers {a b : DPTNVertex inst} (w : TauCeti.ArrowWalk (DPTNHom inst) a b) : ℕ :=
  (w.arrows.filter fun e ↦ dptnIsTransferBool inst e.2.2).length

lemma dptnWalkTransfers_def {a b : DPTNVertex inst} (w : TauCeti.ArrowWalk (DPTNHom inst) a b) :
    dptnWalkTransfers inst w = (w.arrows.filter fun e ↦ dptnIsTransferBool inst e.2.2).length := rfl

@[simp] lemma dptnWalkTransfers_nil (a : DPTNVertex inst) :
    dptnWalkTransfers inst (TauCeti.ArrowWalk.nil a) = 0 := by
  rw [dptnWalkTransfers_def, TauCeti.ArrowWalk.arrows_nil]; rfl

lemma dptnWalkTransfers_cons {a b c : DPTNVertex inst}
    (w : TauCeti.ArrowWalk (DPTNHom inst) a b) (e : DPTNHom inst b c) :
    dptnWalkTransfers inst (w.cons e) =
      dptnWalkTransfers inst w + if dptnIsTransferBool inst e then 1 else 0 := by
  rw [dptnWalkTransfers_def, dptnWalkTransfers_def, TauCeti.ArrowWalk.arrows_cons,
    List.filter_append, List.length_append]
  cases h : dptnIsTransferBool inst e <;> simp [h]

lemma dptnWalkTransfers_comp {a b c : DPTNVertex inst}
    (w₁ : TauCeti.ArrowWalk (DPTNHom inst) a b) (w₂ : TauCeti.ArrowWalk (DPTNHom inst) b c) :
    dptnWalkTransfers inst (w₁.comp w₂) =
      dptnWalkTransfers inst w₁ + dptnWalkTransfers inst w₂ := by
  rw [dptnWalkTransfers_def, dptnWalkTransfers_def, dptnWalkTransfers_def,
    TauCeti.ArrowWalk.arrows_comp, List.filter_append, List.length_append]

lemma dptnWalkTransfers_pos_iff {a b : DPTNVertex inst} (w : TauCeti.ArrowWalk (DPTNHom inst) a b) :
    0 < dptnWalkTransfers inst w ↔ ∃ e ∈ w.arrows, DPTNHom.isTransfer e.2.2 := by
  rw [dptnWalkTransfers_def, List.length_pos_iff_exists_mem]
  simp only [List.mem_filter, dptnIsTransferBool_eq_true_iff]

/-- Number of transfer arcs along a DPTN station route. -/
def dptnStationRouteTransfers {o d : S} (q : DPTNStationRoute inst o d) : ℕ :=
  dptnWalkTransfers inst q.1

lemma dptnStationRouteTransfers_def {o d : S} (q : DPTNStationRoute inst o d) :
    dptnStationRouteTransfers inst q = dptnWalkTransfers inst q.1 := rfl

/-- Predicate expressing that a DPTN station route is direct (zero transfer arcs). -/
def IsDirectDPTNRoute {o d : S} (q : DPTNStationRoute inst o d) : Prop :=
  dptnStationRouteTransfers inst q = 0

@[simp] lemma isDirectDPTNRoute_iff {o d : S} (q : DPTNStationRoute inst o d) :
    IsDirectDPTNRoute inst q ↔ dptnStationRouteTransfers inst q = 0 := Iff.rfl

/-- Predicate expressing that `q` is a shortest feasible DPTN route from `o` to `d`. -/
def IsShortestDPTNRoute {o d : S} (q : DPTNStationRoute inst o d) : Prop :=
  IsDPTNRoute inst q ∧
    ∀ q' : DPTNStationRoute inst o d, IsDPTNRoute inst q' →
      dptnRouteTime inst q ≤ dptnRouteTime inst q'

@[simp] lemma isShortestDPTNRoute_iff {o d : S} (q : DPTNStationRoute inst o d) :
    IsShortestDPTNRoute inst q ↔
      IsDPTNRoute inst q ∧ ∀ q' : DPTNStationRoute inst o d, IsDPTNRoute inst q' →
        dptnRouteTime inst q ≤ dptnRouteTime inst q' := Iff.rfl

/-- Predicate expressing that `q` is a shortest feasible DPTN route of minimum arc length. -/
def IsMinLenShortestDPTNRoute {o d : S} (q : DPTNStationRoute inst o d) : Prop :=
  IsShortestDPTNRoute inst q ∧
    ∀ q' : DPTNStationRoute inst o d, IsShortestDPTNRoute inst q' → q.1.length ≤ q'.1.length

lemma isMinLenShortestDPTNRoute_iff {o d : S} (q : DPTNStationRoute inst o d) :
    IsMinLenShortestDPTNRoute inst q ↔
      IsShortestDPTNRoute inst q ∧
        ∀ q' : DPTNStationRoute inst o d, IsShortestDPTNRoute inst q' →
          q.1.length ≤ q'.1.length := Iff.rfl

/-! #### Internal DPTN arrow, walk, and route-splitting helpers -/

private lemma arrowWalk_vertices_head {V : Type u} {Q : V → V → Type v} {a b : V}
    (p : TauCeti.ArrowWalk Q a b) : p.vertices = a :: p.vertices.tail :=
  List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨Q⟩ _ _ p)

private lemma arrowWalk_vertices_last {V : Type u} {Q : V → V → Type v} {a b : V}
    (p : TauCeti.ArrowWalk Q a b) : p.vertices.dropLast ++ [b] = p.vertices :=
  @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ _ _ p

private lemma arrowWalk_length_pos_of_ne {V : Type u} {Q : V → V → Type v} {a b : V}
    (w : TauCeti.ArrowWalk Q a b) (hab : a ≠ b) : 0 < w.length := by
  cases w with | nil => exact absurd rfl hab | cons _ _ => exact Nat.succ_pos _

private lemma arrowWalk_eq_nil_cons_comp_of_length_pos {V : Type u} {Q : V → V → Type v} {a b : V}
    (w : TauCeti.ArrowWalk Q a b) (hpos : 0 < w.length) :
    ∃ (y : V) (e : Q a y) (w' : TauCeti.ArrowWalk Q y b),
      w = ((TauCeti.ArrowWalk.nil a).cons e).comp w' := by
  induction w with
  | nil => exact absurd hpos (Nat.lt_irrefl 0)
  | @cons _ z p e ih => cases p with
    | nil => exact ⟨z, e, TauCeti.ArrowWalk.nil z, rfl⟩
    | cons _ _ => obtain ⟨y, e₀, w', hp⟩ := ih (Nat.succ_pos _); exact ⟨y, e₀, w'.cons e, hp ▸ rfl⟩

lemma arrowWalk_eq_cons_of_ne {V : Type u} {Q : V → V → Type v} {a b : V}
    (w : TauCeti.ArrowWalk Q a b) (hab : a ≠ b) :
    ∃ (x : V) (p : TauCeti.ArrowWalk Q a x) (e : Q x b), w = p.cons e := by
  cases w with | nil => exact absurd rfl hab | @cons x _ p e => exact ⟨x, p, e, rfl⟩

lemma dptnHom_to_od {v : DPTNVertex inst} {t : S} (e : DPTNHom inst v (.od t)) :
    ∃ (c : inst.ptn.edgeSet) (hc : t ∈ c.1), v = .trv t c hc .arr := by
  cases v with
  | od _ => exact PEmpty.elim e
  | trv _ c hc k => cases k with
    | dep => exact PEmpty.elim e | arr => rcases e with ⟨rfl⟩; exact ⟨c, hc, rfl⟩

private lemma dptnHom_from_od {o : S} {v : DPTNVertex inst} (e : DPTNHom inst (.od o) v) :
    ∃ (c : inst.ptn.edgeSet) (hc : o ∈ c.1), v = .trv o c hc .dep := by
  cases v with
  | od _ => exact PEmpty.elim e
  | trv _ c hc k => cases k with
    | arr => exact PEmpty.elim e | dep => rcases e with ⟨rfl⟩; exact ⟨c, hc, rfl⟩

private lemma dptnHom_to_arr {v : DPTNVertex inst} {t : S} {c : inst.ptn.edgeSet} {hc : t ∈ c.1}
    (e : DPTNHom inst v (.trv t c hc .arr)) :
    ∃ (x : S) (hx : x ∈ c.1), v = .trv x c hx .dep ∧ inst.ptn.Adj x t ∧ s(x, t) = c.1 := by
  cases v with
  | od _ => exact PEmpty.elim e
  | trv x _ hx k => cases k with
    | arr => exact PEmpty.elim e
    | dep => rcases e with ⟨⟨rfl, h1, h2⟩⟩; exact ⟨x, hx, rfl, h1, h2⟩

private lemma dptnHom_from_dep {t : S} {c : inst.ptn.edgeSet} {hc : t ∈ c.1} {v : DPTNVertex inst}
    (e : DPTNHom inst (.trv t c hc .dep) v) :
    ∃ (y : S) (hy : y ∈ c.1), v = .trv y c hy .arr ∧ inst.ptn.Adj t y ∧ s(t, y) = c.1 := by
  cases v with
  | od _ => exact PEmpty.elim e
  | trv y _ hy k => cases k with
    | dep => exact PEmpty.elim e
    | arr => rcases e with ⟨⟨rfl, h1, h2⟩⟩; exact ⟨y, hy, rfl, h1, h2⟩

private lemma dptnHom_to_dep {v : DPTNVertex inst} {x : S} {c : inst.ptn.edgeSet} {hx : x ∈ c.1}
    (e : DPTNHom inst v (.trv x c hx .dep)) :
    v = .od x ∨ ∃ (c₀ : inst.ptn.edgeSet) (hx₀ : x ∈ c₀.1), v = .trv x c₀ hx₀ .arr := by
  cases v with
  | od _ => rcases e with ⟨rfl⟩; exact Or.inl rfl
  | trv _ c₀ hs k => cases k with
    | dep => exact PEmpty.elim e
    | arr => rcases e with ⟨⟨rfl, _⟩, _⟩; exact Or.inr ⟨c₀, hs, rfl⟩

private lemma dptnHom_from_arr {x : S} {c : inst.ptn.edgeSet} {hx : x ∈ c.1} {v : DPTNVertex inst}
    (e : DPTNHom inst (.trv x c hx .arr) v) :
    v = .od x ∨ ∃ (c₃ : inst.ptn.edgeSet) (hx₃ : x ∈ c₃.1), v = .trv x c₃ hx₃ .dep := by
  cases v with
  | od _ => rcases e with ⟨rfl⟩; exact Or.inl rfl
  | trv _ c₃ hs k => cases k with
    | arr => exact PEmpty.elim e
    | dep => rcases e with ⟨⟨rfl, _⟩, _⟩; exact Or.inr ⟨c₃, hs, rfl⟩

lemma dptnHom_of_isTransfer {a b : DPTNVertex inst} {e : DPTNHom inst a b}
    (he : DPTNHom.isTransfer e) :
    ∃ (t : S) (c₁ c₂ : inst.ptn.edgeSet) (hc₁ : t ∈ c₁.1) (hc₂ : t ∈ c₂.1) (hne : c₁ ≠ c₂),
      a = .trv t c₁ hc₁ .arr ∧ b = .trv t c₂ hc₂ .dep ∧
        HEq e (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne) := by
  rw [DPTNHom.isTransfer_def] at he
  cases a with
  | od _ => exact False.elim he
  | trv t c₁ hc₁ k₁ => cases k₁ with
    | dep => exact False.elim he
    | arr => cases b with
      | od _ => exact False.elim he
      | trv _ c₂ hc₂ k₂ => cases k₂ with
        | arr => exact False.elim he
        | dep =>
          rcases e with ⟨⟨rfl, hne⟩, mk⟩
          dsimp only at he; subst he; exact ⟨t, c₁, c₂, hc₁, hc₂, hne, rfl, rfl, HEq.rfl⟩

private lemma dptnWalk_od_to_arr_length_ge_two {o t : S} {c : inst.ptn.edgeSet} {hc : t ∈ c.1}
    (p : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.trv t c hc .arr)) : 2 ≤ p.length := by
  obtain ⟨_, p', e, rfl⟩ := arrowWalk_eq_cons_of_ne p (by simp)
  obtain ⟨_, _, rfl, _, _⟩ := dptnHom_to_arr inst e
  have := arrowWalk_length_pos_of_ne p' (by simp); change 2 ≤ p'.length + 1; omega

private lemma dptnWalk_dep_to_od_length_ge_two {t d : S} {c : inst.ptn.edgeSet} {hc : t ∈ c.1}
    (p : TauCeti.ArrowWalk (DPTNHom inst) (.trv t c hc .dep) (.od d)) : 2 ≤ p.length := by
  obtain ⟨_, e, p', rfl⟩ :=
    arrowWalk_eq_nil_cons_comp_of_length_pos p (arrowWalk_length_pos_of_ne p (by simp))
  obtain ⟨_, _, rfl, _, _⟩ := dptnHom_from_dep inst e
  have := arrowWalk_length_pos_of_ne p' (by simp)
  have : (((TauCeti.ArrowWalk.nil _).cons e).comp p').length = 1 + p'.length :=
    @Quiver.Path.length_comp (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ _ _ p'
  omega

private lemma vertices_comp_transfer {o d t : S} {c₁ c₂ : inst.ptn.edgeSet}
    {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} (hne : c₁ ≠ c₂)
    (p₁ : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.trv t c₁ hc₁ .arr))
    (p₂ : TauCeti.ArrowWalk (DPTNHom inst) (.trv t c₂ hc₂ .dep) (.od d)) :
    (p₁.comp (((TauCeti.ArrowWalk.nil _).cons (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)).comp
      p₂)).vertices = p₁.vertices ++ p₂.vertices := by
  rw [TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_nil_cons_comp,
    ← List.singleton_append, ← List.append_assoc, arrowWalk_vertices_last]

private lemma length_comp_transfer {o d t : S} {c₁ c₂ : inst.ptn.edgeSet}
    {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} (hne : c₁ ≠ c₂)
    (p₁ : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.trv t c₁ hc₁ .arr))
    (p₂ : TauCeti.ArrowWalk (DPTNHom inst) (.trv t c₂ hc₂ .dep) (.od d)) :
    (p₁.comp (((TauCeti.ArrowWalk.nil _).cons (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)).comp
      p₂)).length = p₁.length + 1 + p₂.length := by
  have h1 : (p₁.comp (((TauCeti.ArrowWalk.nil _).cons
      (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)).comp p₂)).length =
      p₁.length + (((TauCeti.ArrowWalk.nil _).cons
        (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)).comp p₂).length :=
    @Quiver.Path.length_comp (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ p₁ _ _
  have h2 : (((TauCeti.ArrowWalk.nil _).cons
      (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)).comp p₂).length = 1 + p₂.length :=
    @Quiver.Path.length_comp (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _
      ((TauCeti.ArrowWalk.nil _).cons (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)) _ p₂
  omega

private lemma vertices_subset_tail_dropLast_of_comp_transfer {o d t : S}
    {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} (hne : c₁ ≠ c₂)
    (p₁ : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.trv t c₁ hc₁ .arr))
    (p₂ : TauCeti.ArrowWalk (DPTNHom inst) (.trv t c₂ hc₂ .dep) (.od d)) :
    let w := p₁.comp (((TauCeti.ArrowWalk.nil _).cons
      (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)).comp p₂)
    p₁.vertices.tail ⊆ w.vertices.tail.dropLast ∧
      p₂.vertices.dropLast ⊆ w.vertices.tail.dropLast := by
  intro w
  rw [vertices_comp_transfer inst hne p₁ p₂,
    List.tail_append_of_ne_nil
      (@Quiver.Path.vertices_ne_nil (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ p₁),
    List.dropLast_append_of_ne_nil
      (@Quiver.Path.vertices_ne_nil (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ p₂)]
  exact ⟨List.subset_append_left _ _, List.subset_append_right _ _⟩

lemma tail_dropLast_cons_eq {V : Type u} {Q : V → V → Type v} {a b c : V}
    (p : TauCeti.ArrowWalk Q a b) (e : Q b c) :
    (p.cons e).vertices.tail.dropLast = p.vertices.tail := by
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
    List.tail_append_of_ne_nil (@Quiver.Path.vertices_ne_nil V ⟨Q⟩ _ _ p), List.dropLast_concat]

private lemma od_mem_vertices_of_split {o d t : S} {c₁ c₂ : inst.ptn.edgeSet}
    {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsDPTNRoute inst q)
    {p₁ : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.trv t c₁ hc₁ .arr)}
    {p₂ : TauCeti.ArrowWalk (DPTNHom inst) (.trv t c₂ hc₂ .dep) (.od d)}
    (hsplit : q.1 = p₁.comp (((TauCeti.ArrowWalk.nil _).cons
      (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)).comp p₂)) :
    (∀ v ∈ p₁.vertices, ∀ s : S, v = .od s → s = o) ∧
      (∀ v ∈ p₂.vertices, ∀ s : S, v = .od s → s = d) := by
  have hsub := vertices_subset_tail_dropLast_of_comp_transfer inst hne p₁ p₂
  rw [isDPTNRoute_def, hsplit] at hq
  refine ⟨fun v hv s hvs ↦ ?_, fun v hv s hvs ↦ ?_⟩
  · subst hvs; rw [arrowWalk_vertices_head p₁, List.mem_cons] at hv
    exact hv.elim (fun h ↦ by cases h; rfl) (fun h ↦ False.elim (hq (.od s) (hsub.1 h) s rfl))
  · subst hvs; rw [← arrowWalk_vertices_last p₂, List.mem_append, List.mem_singleton] at hv
    exact hv.elim (fun h ↦ False.elim (hq (.od s) (hsub.2 h) s rfl)) (fun h ↦ by cases h; rfl)

private lemma exists_simplePath_le_walkCost {V : Type u} {Q : V → V → Type v}
    (c : TauCeti.Assignment Q ℝ) (hc : ∀ u v (e : Q u v), 0 ≤ c e)
    {s t : V} (w : TauCeti.ArrowWalk Q s t) :
    ∃ p : TauCeti.SimplePath Q s t,
      (∀ a ∈ p.1.arrows, a ∈ w.arrows) ∧
      p.1.vertices ⊆ w.vertices ∧ TauCeti.walkCost c p.1 ≤ TauCeti.walkCost c w := by
  induction hn : w.length using Nat.strong_induction_on generalizing s t with
  | _ n ih =>
    by_cases hp : w.IsPath
    · exact ⟨⟨w, hp⟩, fun _ h ↦ h, List.Subset.refl _, le_rfl⟩
    · obtain ⟨x, w₁, loop, w₂, rfl, hloop⟩ :=
        TauCeti.ArrowWalk.exists_closed_split_of_not_isPath hp
      have h1 : ((w₁.comp loop).comp w₂).length = (w₁.comp loop).length + w₂.length :=
        @Quiver.Path.length_comp V ⟨Q⟩ s x (w₁.comp loop) t w₂
      have h2 : (w₁.comp loop).length = w₁.length + loop.length :=
        @Quiver.Path.length_comp V ⟨Q⟩ s x w₁ x loop
      have h3 : (w₁.comp w₂).length = w₁.length + w₂.length :=
        @Quiver.Path.length_comp V ⟨Q⟩ s x w₁ t w₂
      obtain ⟨p, har, hsub, hcost⟩ := ih (w₁.comp w₂).length (by omega) (w₁.comp w₂) rfl
      have hasub : ∀ a ∈ p.1.arrows, a ∈ ((w₁.comp loop).comp w₂).arrows := fun a ha ↦ by
        have h := har a ha
        simp only [TauCeti.ArrowWalk.arrows_comp] at h ⊢
        exact (List.mem_append.mp h).elim
          (fun hm ↦ List.mem_append_left _ (List.mem_append_left _ hm))
          (List.mem_append_right _)
      have hvsub : (w₁.comp w₂).vertices ⊆ ((w₁.comp loop).comp w₂).vertices := by
        rw [TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_comp,
          TauCeti.ArrowWalk.vertices_comp,
          List.dropLast_append_of_ne_nil (@Quiver.Path.vertices_ne_nil V ⟨Q⟩ _ _ loop)]
        exact fun v hv ↦ (List.mem_append.mp hv).elim
          (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
      refine ⟨p, hasub, List.Subset.trans hsub hvsub, ?_⟩
      have hloop_nn : 0 ≤ TauCeti.walkCost c loop :=
        TauCeti.walkCost_nonneg fun a _ ↦ hc a.1 a.2.1 a.2.2
      rw [TauCeti.walkCost_comp, TauCeti.walkCost_comp]; rw [TauCeti.walkCost_comp] at hcost
      linarith

private lemma exists_dptnRoute_le_of_walk
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop) {o d : S}
    (w : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.od d))
    (hw : ∀ v ∈ w.vertices, ∀ s : S, v = .od s → s = o ∨ s = d)
    (haw : ∀ a ∈ w.arrows, allow a) :
    ∃ q : DPTNStationRoute inst o d,
      IsDPTNRoute inst q ∧ (∀ a ∈ q.1.arrows, allow a) ∧
      dptnRouteTime inst q ≤ TauCeti.walkCost (dptnArcTime inst) w := by
  obtain ⟨q, har, hsub, hcost⟩ :=
    exists_simplePath_le_walkCost (dptnArcTime inst) (fun _ _ e ↦ dptnArcTime_nonneg inst e) w
  refine ⟨q, ?_, fun a h ↦ haw a (har a h), by rw [dptnRouteTime_def]; exact hcost⟩
  rw [isDPTNRoute_def]; intro v hv s hvs; subst hvs
  have hnd : q.1.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def q.1).mp q.2
  have hcons := arrowWalk_vertices_head q.1
  rcases hw (.od s) (hsub (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv))) s rfl with
    rfl | rfl
  · rw [hcons, List.nodup_cons] at hnd; exact hnd.1 (List.mem_of_mem_dropLast hv)
  · rw [← arrowWalk_vertices_last q.1, List.nodup_append] at hnd
    have hsub_dl : q.1.vertices.tail.dropLast ⊆ q.1.vertices.dropLast := by
      cases ht : q.1.vertices.tail with
      | nil => simp
      | cons x xs =>
        rw [hcons, ht, List.dropLast_cons_of_ne_nil (List.cons_ne_nil x xs)]
        exact List.subset_cons_of_subset _ (List.Subset.refl _)
    exact hnd.2.2 (.od s) (hsub_dl hv) (.od s) (List.mem_singleton_self _) rfl

private lemma mk_left_route_of_split
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop) {o d t : S}
    {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsDPTNRoute inst q)
    (hq_ar : ∀ a ∈ q.1.arrows, allow a)
    (halight : allow ⟨.trv t c₁ hc₁ .arr, .od t, DPTNHom.alight t c₁ hc₁⟩)
    {p₁ : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.trv t c₁ hc₁ .arr)}
    {p₂ : TauCeti.ArrowWalk (DPTNHom inst) (.trv t c₂ hc₂ .dep) (.od d)}
    (hsplit : q.1 = p₁.comp (((TauCeti.ArrowWalk.nil _).cons
      (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)).comp p₂))
    (hnot : DPTNVertex.od (inst := inst) t ∉ p₁.vertices) :
    ∃ q₁ : DPTNStationRoute inst o t,
      IsDPTNRoute inst q₁ ∧ (∀ a ∈ q₁.1.arrows, allow a) ∧ q₁.1.length = p₁.length + 1 ∧
      dptnStationRouteTransfers inst q₁ = dptnWalkTransfers inst p₁ ∧
      dptnRouteTime inst q₁ = TauCeti.walkCost (dptnArcTime inst) p₁ := by
  let q₁ : DPTNStationRoute inst o t :=
    ⟨p₁.cons (DPTNHom.alight t c₁ hc₁), by
      rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons]
      exact ((TauCeti.ArrowWalk.isPath_def p₁).mp (hsplit ▸ q.2).of_comp_left).concat hnot⟩
  have hsub := vertices_subset_tail_dropLast_of_comp_transfer inst hne p₁ p₂
  refine ⟨q₁, ?_, fun a ha ↦ ?_, rfl,
    by simp [dptnStationRouteTransfers_def, q₁, dptnWalkTransfers_cons, dptnIsTransferBool],
    by simp [dptnRouteTime_def, q₁]⟩
  · rw [isDPTNRoute_def]; intro v hv s
    exact (isDPTNRoute_def inst q ▸ hq) v
      (hsplit ▸ hsub.1 ((tail_dropLast_cons_eq p₁ (DPTNHom.alight t c₁ hc₁)) ▸ hv)) s
  · simp only [q₁, TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · apply hq_ar; simp only [hsplit, TauCeti.ArrowWalk.arrows_comp, List.mem_append]
      exact Or.inl ha
    · exact halight

private lemma mk_right_route_of_split
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop) {o d t : S}
    {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsDPTNRoute inst q)
    (hq_ar : ∀ a ∈ q.1.arrows, allow a)
    (hboard : allow ⟨.od t, .trv t c₂ hc₂ .dep, DPTNHom.board t c₂ hc₂⟩)
    {p₁ : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.trv t c₁ hc₁ .arr)}
    {p₂ : TauCeti.ArrowWalk (DPTNHom inst) (.trv t c₂ hc₂ .dep) (.od d)}
    (hsplit : q.1 = p₁.comp (((TauCeti.ArrowWalk.nil _).cons
      (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)).comp p₂))
    (hnot : DPTNVertex.od (inst := inst) t ∉ p₂.vertices) :
    ∃ q₂ : DPTNStationRoute inst t d,
      IsDPTNRoute inst q₂ ∧ (∀ a ∈ q₂.1.arrows, allow a) ∧ q₂.1.length = 1 + p₂.length ∧
      dptnStationRouteTransfers inst q₂ = dptnWalkTransfers inst p₂ ∧
      dptnRouteTime inst q₂ = TauCeti.walkCost (dptnArcTime inst) p₂ := by
  let q₂ : DPTNStationRoute inst t d :=
    ⟨((TauCeti.ArrowWalk.nil (.od t)).cons (DPTNHom.board t c₂ hc₂)).comp p₂, by
      rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_nil_cons_comp, List.nodup_cons]
      exact ⟨hnot, (TauCeti.ArrowWalk.isPath_def p₂).mp (hsplit ▸ q.2).of_comp_right.of_comp_right⟩⟩
  have hsub := vertices_subset_tail_dropLast_of_comp_transfer inst hne p₁ p₂
  refine ⟨q₂, ?_, fun a ha ↦ ?_,
    @Quiver.Path.length_comp (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ _ _ p₂,
    by simp [dptnStationRouteTransfers_def, q₂, dptnWalkTransfers_comp, dptnWalkTransfers_cons,
      dptnIsTransferBool],
    by simp [dptnRouteTime_def, q₂]⟩
  · rw [isDPTNRoute_def]; intro v hv s
    have hq₂v : q₂.1.vertices.tail.dropLast = p₂.vertices.dropLast := by
      change (((TauCeti.ArrowWalk.nil (.od t)).cons
        (DPTNHom.board t c₂ hc₂)).comp p₂).vertices.tail.dropLast = _
      rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, List.tail_cons]
    exact (isDPTNRoute_def inst q ▸ hq) v (hsplit ▸ hsub.2 (hq₂v ▸ hv)) s
  · simp only [q₂, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha
    · exact hboard
    · apply hq_ar; simp only [hsplit, TauCeti.ArrowWalk.arrows_comp, List.mem_append]
      exact Or.inr (Or.inr ha)

/-- Feasible DPTN station route whose arcs all satisfy the admissibility predicate `allow`. -/
def AllowRoute (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop) {o d : S}
    (q : DPTNStationRoute inst o d) : Prop :=
  IsDPTNRoute inst q ∧ ∀ a ∈ q.1.arrows, allow a

@[simp] lemma allowRoute_iff (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop)
    {o d : S} (q : DPTNStationRoute inst o d) :
    AllowRoute inst allow q ↔ IsDPTNRoute inst q ∧ ∀ a ∈ q.1.arrows, allow a := Iff.rfl

/-- Shortest feasible DPTN station route among all `allow`-admissible routes from `o` to `d`. -/
def IsShortestAllowRoute (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop)
    {o d : S} (q : DPTNStationRoute inst o d) : Prop :=
  AllowRoute inst allow q ∧
    ∀ q' : DPTNStationRoute inst o d, AllowRoute inst allow q' →
      dptnRouteTime inst q ≤ dptnRouteTime inst q'

@[simp] lemma isShortestAllowRoute_iff
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop) {o d : S}
    (q : DPTNStationRoute inst o d) :
    IsShortestAllowRoute inst allow q ↔
      AllowRoute inst allow q ∧
        ∀ q' : DPTNStationRoute inst o d, AllowRoute inst allow q' →
          dptnRouteTime inst q ≤ dptnRouteTime inst q' := Iff.rfl

/-- Minimum-length shortest `allow`-admissible DPTN station route from `o` to `d`. -/
def IsMinLenShortestAllowRoute
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop) {o d : S}
    (q : DPTNStationRoute inst o d) : Prop :=
  IsShortestAllowRoute inst allow q ∧
    ∀ q' : DPTNStationRoute inst o d, IsShortestAllowRoute inst allow q' →
      q.1.length ≤ q'.1.length

lemma isMinLenShortestAllowRoute_iff
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop) {o d : S}
    (q : DPTNStationRoute inst o d) :
    IsMinLenShortestAllowRoute inst allow q ↔
      IsShortestAllowRoute inst allow q ∧
        ∀ q' : DPTNStationRoute inst o d, IsShortestAllowRoute inst allow q' →
          q.1.length ≤ q'.1.length := Iff.rfl

/-- Splitting an `allow`-admissible DPTN route at an intermediate transfer station `t ∉ {o, d}`. -/
theorem allowRoute_split_at_transfer
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop)
    (hallow : ∀ {u v} (e : DPTNHom inst u v), ¬ DPTNHom.isRD e → allow ⟨u, v, e⟩)
    {o d t : S} {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : AllowRoute inst allow q)
    (hmem : (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows)
    (hto : t ≠ o) (htd : t ≠ d) :
    ∃ (q₁ : DPTNStationRoute inst o t) (q₂ : DPTNStationRoute inst t d),
      AllowRoute inst allow q₁ ∧ AllowRoute inst allow q₂ ∧
      q₁.1.length < q.1.length ∧ q₂.1.length < q.1.length ∧
      dptnStationRouteTransfers inst q₁ + dptnStationRouteTransfers inst q₂ + 1 =
        dptnStationRouteTransfers inst q ∧
      dptnRouteTime inst q₁ + dptnRouteTime inst q₂ + inst.transferPenalty =
        dptnRouteTime inst q := by
  obtain ⟨p₁, p₂, hsplit⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
  have hod := od_mem_vertices_of_split inst hq.1 hsplit
  obtain ⟨q₁, hq₁, har₁, hlen₁, htr₁, htime₁⟩ := mk_left_route_of_split inst allow hq.1 hq.2
    (hallow _ (DPTNHom.not_isRD_alight t c₁ hc₁)) hsplit (fun hm ↦ hto (hod.1 _ hm t rfl))
  obtain ⟨q₂, hq₂, har₂, hlen₂, htr₂, htime₂⟩ := mk_right_route_of_split inst allow hq.1 hq.2
    (hallow _ (DPTNHom.not_isRD_board t c₂ hc₂)) hsplit (fun hm ↦ htd (hod.2 _ hm t rfl))
  have := dptnWalk_od_to_arr_length_ge_two inst p₁
  have := dptnWalk_dep_to_od_length_ge_two inst p₂
  have hlen_q : q.1.length = p₁.length + 1 + p₂.length :=
    hsplit ▸ length_comp_transfer inst hne p₁ p₂
  have htr_q : dptnStationRouteTransfers inst q =
      dptnWalkTransfers inst p₁ + 1 + dptnWalkTransfers inst p₂ := by
    have ht : dptnIsTransferBool inst (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne) = true :=
      (dptnIsTransferBool_eq_true_iff inst _).mpr (DPTNHom.isTransfer_transfer t c₁ c₂ hc₁ hc₂ hne)
    rw [dptnStationRouteTransfers_def, hsplit, dptnWalkTransfers_comp, dptnWalkTransfers_comp,
      dptnWalkTransfers_cons, dptnWalkTransfers_nil, ht]
    simp only [↓reduceIte]; omega
  have htime_q : dptnRouteTime inst q = TauCeti.walkCost (dptnArcTime inst) p₁ +
      inst.transferPenalty + TauCeti.walkCost (dptnArcTime inst) p₂ := by
    simp only [dptnRouteTime_def, hsplit, TauCeti.walkCost_comp, TauCeti.walkCost_cons,
      TauCeti.walkCost_nil, dptnArcTime_transfer]; ring
  exact ⟨q₁, q₂, ⟨hq₁, har₁⟩, ⟨hq₂, har₂⟩, by omega, by omega, by omega, by linarith⟩

/-- Splitting a feasible DPTN route at an intermediate transfer station `t ∉ {o, d}` yields two
strictly shorter feasible DPTN subroutes with additive transfer count and travel time. (For any
minimum-length shortest DPTN route, `t ≠ o` and `t ≠ d` hold automatically by
`IsMinLenShortestDPTNRoute.transfer_ne_endpoints`.) -/
theorem dptnRoute_split_at_transfer {o d t : S}
    {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsDPTNRoute inst q)
    (hmem : (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows)
    (hto : t ≠ o) (htd : t ≠ d) :
    ∃ (q₁ : DPTNStationRoute inst o t) (q₂ : DPTNStationRoute inst t d),
      IsDPTNRoute inst q₁ ∧ IsDPTNRoute inst q₂ ∧
      q₁.1.length < q.1.length ∧ q₂.1.length < q.1.length ∧
      dptnStationRouteTransfers inst q₁ + dptnStationRouteTransfers inst q₂ + 1 =
        dptnStationRouteTransfers inst q ∧
      dptnRouteTime inst q₁ + dptnRouteTime inst q₂ + inst.transferPenalty =
        dptnRouteTime inst q := by
  obtain ⟨q₁, q₂, hq₁, hq₂, rest⟩ := allowRoute_split_at_transfer inst (fun _ ↦ True)
    (fun _ _ ↦ trivial) ⟨hq, fun _ _ ↦ trivial⟩ hmem hto htd
  exact ⟨q₁, q₂, hq₁.1, hq₂.1, rest⟩

/-- Any transfer station on a minimum-length shortest `allow`-admissible route avoids endpoints. -/
theorem isMinLenShortestAllowRoute_transfer_ne_endpoints
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop)
    (hallow : ∀ {u v} (e : DPTNHom inst u v), ¬ DPTNHom.isRD e → allow ⟨u, v, e⟩)
    {o d t : S} {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsMinLenShortestAllowRoute inst allow q)
    (hmem : (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows) :
    t ≠ o ∧ t ≠ d := by
  obtain ⟨p₁, p₂, hsplit⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
  have := dptnWalk_od_to_arr_length_ge_two inst p₁
  have := dptnWalk_dep_to_od_length_ge_two inst p₂
  have hlen_q : q.1.length = p₁.length + 1 + p₂.length :=
    hsplit ▸ length_comp_transfer inst hne p₁ p₂
  have hcost_q : dptnRouteTime inst q = TauCeti.walkCost (dptnArcTime inst) p₁ +
      inst.transferPenalty + TauCeti.walkCost (dptnArcTime inst) p₂ := by
    simp only [dptnRouteTime_def, hsplit, TauCeti.walkCost_comp, TauCeti.walkCost_cons,
      TauCeti.walkCost_nil, dptnArcTime_transfer]; ring
  have hp₁_nn : 0 ≤ TauCeti.walkCost (dptnArcTime inst) p₁ :=
    TauCeti.walkCost_nonneg fun a _ ↦ dptnArcTime_nonneg inst a.2.2
  have hp₂_nn : 0 ≤ TauCeti.walkCost (dptnArcTime inst) p₂ :=
    TauCeti.walkCost_nonneg fun a _ ↦ dptnArcTime_nonneg inst a.2.2
  have hpen_nn : 0 ≤ inst.transferPenalty := inst.transferPenalty_nonneg
  have hnd : (p₁.vertices ++ p₂.vertices).Nodup := by
    rw [← vertices_comp_transfer inst hne p₁ p₂, ← hsplit]
    exact (TauCeti.ArrowWalk.isPath_def q.1).mp q.2
  rw [List.nodup_append] at hnd
  constructor
  · rintro rfl
    obtain ⟨q₂, hq₂, har₂, hlen₂, _, htime₂⟩ := mk_right_route_of_split inst allow hq.1.1.1
      hq.1.1.2 (hallow _ (DPTNHom.not_isRD_board t c₂ hc₂)) hsplit (fun hm ↦
        hnd.2.2 (.od t) (@Quiver.Path.start_mem_vertices (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ p₁)
          (.od t) hm rfl)
    have := hq.2 q₂ ⟨⟨hq₂, har₂⟩, fun q' hq' ↦
      (by linarith : dptnRouteTime inst q₂ ≤ dptnRouteTime inst q).trans (hq.1.2 q' hq')⟩
    omega
  · rintro rfl
    obtain ⟨q₁, hq₁, har₁, hlen₁, _, htime₁⟩ := mk_left_route_of_split inst allow hq.1.1.1
      hq.1.1.2 (hallow _ (DPTNHom.not_isRD_alight t c₁ hc₁)) hsplit (fun hm ↦
        hnd.2.2 (.od t) hm (.od t)
          (@Quiver.Path.end_mem_vertices (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ p₂) rfl)
    have := hq.2 q₁ ⟨⟨hq₁, har₁⟩, fun q' hq' ↦
      (by linarith : dptnRouteTime inst q₁ ≤ dptnRouteTime inst q).trans (hq.1.2 q' hq')⟩
    omega

/-- Any transfer station along a minimum-length shortest DPTN route is strictly intermediate
(`t ≠ o` and `t ≠ d`). -/
theorem IsMinLenShortestDPTNRoute.transfer_ne_endpoints {o d t : S}
    {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsMinLenShortestDPTNRoute inst q)
    (hmem : (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows) :
    t ≠ o ∧ t ≠ d :=
  isMinLenShortestAllowRoute_transfer_ne_endpoints inst (fun _ ↦ True) (fun _ _ ↦ trivial)
    ⟨⟨⟨hq.1.1, fun _ _ ↦ trivial⟩, fun q' hq' ↦ hq.1.2 q' hq'.1⟩, fun q' hq' ↦
      hq.2 q' ⟨hq'.1.1, fun q'' hq'' ↦ hq'.2 q'' ⟨hq'', fun _ _ ↦ trivial⟩⟩⟩ hmem

/-- Splicing an arrival walk `od o ⟶ (t, c₁, arr)` with a departure walk `(t, c₂, dep) ⟶ od d`
(`o ≠ d`) yields a walk `od o ⟶ od d` visiting no intermediate OD-nodes, preserving `allow` on all
arrows and costing at most `walkCost p₁ + walkCost p₂ + transferPenalty`. -/
private theorem exists_dptnWalk_splice
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop)
    (hallow : ∀ {u v} (e : DPTNHom inst u v), ¬ DPTNHom.isRD e → allow ⟨u, v, e⟩)
    {o d : S} (hod : o ≠ d) :
    ∀ (n : ℕ) {t : S} {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1}
      (p₁ : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.trv t c₁ hc₁ .arr))
      (p₂ : TauCeti.ArrowWalk (DPTNHom inst) (.trv t c₂ hc₂ .dep) (.od d)),
      p₁.length = n →
      (∀ v ∈ p₁.vertices, ∀ s : S, v = .od s → s = o) →
      (∀ v ∈ p₂.vertices, ∀ s : S, v = .od s → s = d) →
      (∀ a ∈ p₁.arrows, allow a) →
      (∀ a ∈ p₂.arrows, allow a) →
      ∃ w : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.od d),
        (∀ v ∈ w.vertices, ∀ s : S, v = .od s → s = o ∨ s = d) ∧
        (∀ a ∈ w.arrows, allow a) ∧
        TauCeti.walkCost (dptnArcTime inst) w ≤
          TauCeti.walkCost (dptnArcTime inst) p₁ + TauCeti.walkCost (dptnArcTime inst) p₂ +
            inst.transferPenalty := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t c₁ c₂ hc₁ hc₂ p₁ p₂ hn hp₁ hp₂ har₁ har₂
    by_cases hne : c₁ ≠ c₂
    · refine ⟨p₁.comp (((TauCeti.ArrowWalk.nil _).cons
        (DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne)).comp p₂), fun v hv s hvs ↦ ?_, fun a ha ↦ ?_, ?_⟩
      · rw [vertices_comp_transfer inst hne p₁ p₂, List.mem_append] at hv
        exact hv.elim (fun h ↦ Or.inl (hp₁ v h s hvs)) (fun h ↦ Or.inr (hp₂ v h s hvs))
      · simp only [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
          TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl | ha
        · exact har₁ a ha
        · exact hallow _ (DPTNHom.not_isRD_transfer t c₁ c₂ hc₁ hc₂ hne)
        · exact har₂ a ha
      · simp only [TauCeti.walkCost_comp, TauCeti.walkCost_cons, TauCeti.walkCost_nil,
          dptnArcTime_transfer]; linarith
    · push Not at hne; subst hne
      obtain ⟨_, r₁, e_run₁, rfl⟩ := arrowWalk_eq_cons_of_ne p₁ (by simp)
      obtain ⟨x, hx, rfl, hadj₁, hedge₁⟩ := dptnHom_to_arr inst e_run₁
      obtain ⟨_, e_run₂, r₂, rfl⟩ :=
        arrowWalk_eq_nil_cons_comp_of_length_pos p₂ (arrowWalk_length_pos_of_ne p₂ (by simp))
      obtain ⟨y, hy, rfl, _, hedge₂⟩ := dptnHom_from_dep inst e_run₂
      have hxy : y = x := (Sym2.eq_iff.mp (hedge₁.trans hedge₂.symm)).elim
        (fun ⟨hxt, _⟩ ↦ absurd hxt hadj₁.ne) (fun ⟨h, _⟩ ↦ h.symm)
      subst y
      obtain ⟨_, r₁', e₁, rfl⟩ := arrowWalk_eq_cons_of_ne r₁ (by simp)
      obtain ⟨_, e₂, r₂', rfl⟩ :=
        arrowWalk_eq_nil_cons_comp_of_length_pos r₂ (arrowWalk_length_pos_of_ne r₂ (by simp))
      have hr₁'_od : ∀ v ∈ r₁'.vertices, ∀ s : S, v = .od s → s = o := fun v hv ↦ by
        apply hp₁ v; rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
          List.concat_eq_append, List.concat_eq_append]
        exact List.mem_append_left _ (List.mem_append_left _ hv)
      have hr₂'_od : ∀ v ∈ r₂'.vertices, ∀ s : S, v = .od s → s = d := fun v hv ↦ by
        apply hp₂ v; rw [TauCeti.ArrowWalk.vertices_nil_cons_comp,
          TauCeti.ArrowWalk.vertices_nil_cons_comp]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)
      have hr₁'_ar : ∀ a ∈ r₁'.arrows, allow a := fun a ha ↦ by
        apply har₁ a; simp only [TauCeti.ArrowWalk.arrows_cons, List.mem_append]
        exact Or.inl (Or.inl ha)
      have hr₂'_ar : ∀ a ∈ r₂'.arrows, allow a := fun a ha ↦ by
        apply har₂ a; simp only [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
          TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.mem_append]
        exact Or.inr (Or.inr ha)
      have hcost_p₁ : TauCeti.walkCost (dptnArcTime inst) r₁' ≤
          TauCeti.walkCost (dptnArcTime inst) ((r₁'.cons e₁).cons e_run₁) := by
        rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons]
        linarith [dptnArcTime_nonneg inst e₁, dptnArcTime_nonneg inst e_run₁]
      have hcost_p₂ : TauCeti.walkCost (dptnArcTime inst) r₂' ≤
          TauCeti.walkCost (dptnArcTime inst)
            (((TauCeti.ArrowWalk.nil _).cons e_run₂).comp
              (((TauCeti.ArrowWalk.nil _).cons e₂).comp r₂')) := by
        simp only [TauCeti.walkCost_comp, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
        linarith [dptnArcTime_nonneg inst e_run₂, dptnArcTime_nonneg inst e₂]
      have hr₁'_nn : 0 ≤ TauCeti.walkCost (dptnArcTime inst) r₁' :=
        TauCeti.walkCost_nonneg fun a _ ↦ dptnArcTime_nonneg inst a.2.2
      have hr₂'_nn : 0 ≤ TauCeti.walkCost (dptnArcTime inst) r₂' :=
        TauCeti.walkCost_nonneg fun a _ ↦ dptnArcTime_nonneg inst a.2.2
      have hpen_nn : 0 ≤ inst.transferPenalty := inst.transferPenalty_nonneg
      rcases dptnHom_to_dep inst e₁ with rfl | ⟨c₀, hx₀, rfl⟩
      · have hxo : x = o := hr₁'_od (.od x)
          (@Quiver.Path.end_mem_vertices (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ r₁') x rfl
        subst hxo
        rcases dptnHom_from_arr inst e₂ with rfl | ⟨c₃, hx₃, rfl⟩
        · exact absurd (hr₂'_od (.od x)
            (@Quiver.Path.start_mem_vertices (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ r₂') x rfl) hod
        · refine ⟨((TauCeti.ArrowWalk.nil (.od x)).cons (DPTNHom.board x c₃ hx₃)).comp r₂',
            fun v hv s hvs ↦ ?_, fun a ha ↦ ?_, ?_⟩
          · rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, List.mem_cons] at hv
            exact hv.elim (fun h ↦ by subst h; cases hvs; exact Or.inl rfl)
              (fun h ↦ Or.inr (hr₂'_od v h s hvs))
          · simp only [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
              TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.mem_append,
              List.mem_singleton] at ha
            rcases ha with rfl | ha
            · exact hallow _ (DPTNHom.not_isRD_board x c₃ hx₃)
            · exact hr₂'_ar a ha
          · conv_lhs => simp only [TauCeti.walkCost_comp, TauCeti.walkCost_cons,
              TauCeti.walkCost_nil, dptnArcTime_board, zero_add]
            linarith
      · rcases dptnHom_from_arr inst e₂ with rfl | ⟨c₃, hx₃, rfl⟩
        · have hxd : x = d := hr₂'_od (.od x)
            (@Quiver.Path.start_mem_vertices (DPTNVertex inst) ⟨DPTNHom inst⟩ _ _ r₂') x rfl
          subst hxd
          refine ⟨r₁'.cons (DPTNHom.alight x c₀ hx₀), fun v hv s hvs ↦ ?_, fun a ha ↦ ?_, ?_⟩
          · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
              List.mem_singleton] at hv
            exact hv.elim (fun h ↦ Or.inl (hr₁'_od v h s hvs))
              (fun h ↦ by subst h; cases hvs; exact Or.inr rfl)
          · simp only [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
            rcases ha with ha | rfl
            · exact hr₁'_ar a ha
            · exact hallow _ (DPTNHom.not_isRD_alight x c₀ hx₀)
          · conv_lhs => simp only [TauCeti.walkCost_cons, dptnArcTime_alight, add_zero]
            linarith
        · have hlt : r₁'.length < n := by change r₁'.length + 1 + 1 = n at hn; omega
          obtain ⟨w, hw_od, hw_ar, hw_cost⟩ :=
            ih r₁'.length hlt r₁' r₂' rfl hr₁'_od hr₂'_od hr₁'_ar hr₂'_ar
          exact ⟨w, hw_od, hw_ar, by linarith⟩

/-- Bellman optimal substructure for shortest `allow`-admissible DPTN routes split at a transfer. -/
theorem isShortestAllowRoute_split
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop)
    (hallow : ∀ {u v} (e : DPTNHom inst u v), ¬ DPTNHom.isRD e → allow ⟨u, v, e⟩)
    {o d t : S} {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsShortestAllowRoute inst allow q)
    (hmem : (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows)
    (hto : t ≠ o) (htd : t ≠ d)
    {q₁ : DPTNStationRoute inst o t} {q₂ : DPTNStationRoute inst t d}
    (hq₁ : AllowRoute inst allow q₁) (hq₂ : AllowRoute inst allow q₂)
    (htime : dptnRouteTime inst q₁ + dptnRouteTime inst q₂ + inst.transferPenalty =
      dptnRouteTime inst q) :
    IsShortestAllowRoute inst allow q₁ ∧ IsShortestAllowRoute inst allow q₂ := by
  have hod : o ≠ d := by
    rintro rfl
    rw [TauCeti.SimplePath.eq_nil q, TauCeti.SimplePath.nil_val,
      TauCeti.ArrowWalk.arrows_nil] at hmem
    exact List.not_mem_nil hmem
  have extract_prefix : ∀ {a b : S} (r : DPTNStationRoute inst a b), a ≠ b →
      AllowRoute inst allow r →
      ∃ (c : inst.ptn.edgeSet) (hc : b ∈ c.1)
        (p : TauCeti.ArrowWalk (DPTNHom inst) (.od a) (.trv b c hc .arr)),
        TauCeti.walkCost (dptnArcTime inst) p = dptnRouteTime inst r ∧
        (∀ v ∈ p.vertices, ∀ s : S, v = .od s → s = a) ∧
        (∀ ar ∈ p.arrows, allow ar) := fun {a b} r hab hr ↦ by
    obtain ⟨_, p, e, heq⟩ := arrowWalk_eq_cons_of_ne r.1 (fun h ↦ hab (by cases h; rfl))
    obtain ⟨c, hc, rfl⟩ := dptnHom_to_od inst e
    have h0 : dptnArcTime inst e = 0 := by cases e; rfl
    refine ⟨c, hc, p, by rw [dptnRouteTime_def, heq, TauCeti.walkCost_cons, h0, add_zero],
      fun v hv s hvs ↦ ?_, fun ar har ↦ hr.2 ar ?_⟩
    · subst hvs; rw [arrowWalk_vertices_head p, List.mem_cons] at hv
      exact hv.elim (fun h ↦ by cases h; rfl) (fun h ↦ False.elim <|
        (isDPTNRoute_def inst r ▸ hr.1) (.od s)
          ((by rw [heq, tail_dropLast_cons_eq] : p.vertices.tail = r.1.vertices.tail.dropLast) ▸ h)
          s rfl)
    · rw [heq, TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ har
  have extract_suffix : ∀ {a b : S} (r : DPTNStationRoute inst a b), a ≠ b →
      AllowRoute inst allow r →
      ∃ (c : inst.ptn.edgeSet) (hc : a ∈ c.1)
        (p : TauCeti.ArrowWalk (DPTNHom inst) (.trv a c hc .dep) (.od b)),
        TauCeti.walkCost (dptnArcTime inst) p = dptnRouteTime inst r ∧
        (∀ v ∈ p.vertices, ∀ s : S, v = .od s → s = b) ∧
        (∀ ar ∈ p.arrows, allow ar) := fun {a b} r hab hr ↦ by
    obtain ⟨_, e, p, heq⟩ := arrowWalk_eq_nil_cons_comp_of_length_pos r.1
      (arrowWalk_length_pos_of_ne r.1 (fun h ↦ hab (by cases h; rfl)))
    obtain ⟨c, hc, rfl⟩ := dptnHom_from_od inst e
    have h0 : dptnArcTime inst e = 0 := by cases e; rfl
    refine ⟨c, hc, p, by rw [dptnRouteTime_def, heq, TauCeti.walkCost_comp, TauCeti.walkCost_cons,
      TauCeti.walkCost_nil, h0, zero_add, zero_add], fun v hv s hvs ↦ ?_, fun ar har ↦ hr.2 ar ?_⟩
    · subst hvs; rw [← arrowWalk_vertices_last p, List.mem_append, List.mem_singleton] at hv
      exact hv.elim (fun h ↦ False.elim <| (isDPTNRoute_def inst r ▸ hr.1) (.od s)
        ((by rw [heq, TauCeti.ArrowWalk.vertices_nil_cons_comp, List.tail_cons] :
          p.vertices.dropLast = r.1.vertices.tail.dropLast) ▸ h) s rfl) (fun h ↦ by cases h; rfl)
    · rw [heq, TauCeti.ArrowWalk.arrows_comp]; exact List.mem_append_right _ har
  obtain ⟨_, _, p₁, hp₁_cost, hp₁_od, hp₁_ar⟩ := extract_prefix q₁ hto.symm hq₁
  obtain ⟨_, _, p₂, hp₂_cost, hp₂_od, hp₂_ar⟩ := extract_suffix q₂ htd hq₂
  refine ⟨⟨hq₁, fun q₁' hq₁' ↦ ?_⟩, ⟨hq₂, fun q₂' hq₂' ↦ ?_⟩⟩
  · obtain ⟨_, _, p₁', hp₁'_cost, hp₁'_od, hp₁'_ar⟩ := extract_prefix q₁' hto.symm hq₁'
    obtain ⟨w, hw_od, hw_ar, hw_cost⟩ :=
      exists_dptnWalk_splice inst allow hallow hod p₁'.length p₁' p₂ rfl
        hp₁'_od hp₂_od hp₁'_ar hp₂_ar
    obtain ⟨q_new, hq_new_feas, hq_new_ar, hq_new_cost⟩ :=
      exists_dptnRoute_le_of_walk inst allow w hw_od hw_ar
    linarith [hq.2 q_new ⟨hq_new_feas, hq_new_ar⟩]
  · obtain ⟨_, _, p₂', hp₂'_cost, hp₂'_od, hp₂'_ar⟩ := extract_suffix q₂' htd hq₂'
    obtain ⟨w, hw_od, hw_ar, hw_cost⟩ :=
      exists_dptnWalk_splice inst allow hallow hod p₁.length p₁ p₂' rfl
        hp₁_od hp₂'_od hp₁_ar hp₂'_ar
    obtain ⟨q_new, hq_new_feas, hq_new_ar, hq_new_cost⟩ :=
      exists_dptnRoute_le_of_walk inst allow w hw_od hw_ar
    linarith [hq.2 q_new ⟨hq_new_feas, hq_new_ar⟩]

/-- **Bellman optimal substructure for DPTN shortest routes.** If `q` is a shortest feasible DPTN
route from `o` to `d` and splits at a transfer station `t ∉ {o, d}` into feasible subroutes
`(q₁, q₂)` with `dptnRouteTime q₁ + dptnRouteTime q₂ + σ = dptnRouteTime q`, then `q₁` is a
shortest feasible DPTN route from `o` to `t` and `q₂` is a shortest feasible DPTN route from
`t` to `d`. -/
theorem isShortestDPTNRoute_split {o d t : S}
    {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsShortestDPTNRoute inst q)
    (hmem : (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows)
    (hto : t ≠ o) (htd : t ≠ d)
    {q₁ : DPTNStationRoute inst o t} {q₂ : DPTNStationRoute inst t d}
    (hq₁ : IsDPTNRoute inst q₁) (hq₂ : IsDPTNRoute inst q₂)
    (htime : dptnRouteTime inst q₁ + dptnRouteTime inst q₂ + inst.transferPenalty =
      dptnRouteTime inst q) :
    IsShortestDPTNRoute inst q₁ ∧ IsShortestDPTNRoute inst q₂ := by
  have ⟨hs₁, hs₂⟩ := isShortestAllowRoute_split inst (fun _ ↦ True) (fun _ _ ↦ trivial)
    ⟨⟨hq.1, fun _ _ ↦ trivial⟩, fun q' hq' ↦ hq.2 q' hq'.1⟩ hmem hto htd
    ⟨hq₁, fun _ _ ↦ trivial⟩ ⟨hq₂, fun _ _ ↦ trivial⟩ htime
  exact ⟨⟨hs₁.1.1, fun q' hq' ↦ hs₁.2 q' ⟨hq', fun _ _ ↦ trivial⟩⟩,
    ⟨hs₂.1.1, fun q' hq' ↦ hs₂.2 q' ⟨hq', fun _ _ ↦ trivial⟩⟩⟩

/-! #### Minimum-length shortest DPTN routes, OD-splitting step, and finite termination -/

/-- Existence of a minimum-length shortest `allow`-admissible DPTN route when one exists. -/
theorem exists_isMinLenShortestAllowRoute_of_exists [Finite S]
    (allow : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop) {o d : S}
    (hex : ∃ q : DPTNStationRoute inst o d, AllowRoute inst allow q) :
    ∃ q : DPTNStationRoute inst o d, IsMinLenShortestAllowRoute inst allow q := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let Q : Finset (DPTNStationRoute inst o d) :=
    (TauCeti.simplePathFinset (DPTNHom inst) (.od o) (.od d)).filter (AllowRoute inst allow)
  obtain ⟨q₀, hq₀⟩ := hex
  obtain ⟨q_s, hq_s_mem, hq_s_min⟩ := Q.exists_min_image (dptnRouteTime inst)
    ⟨q₀, Finset.mem_filter.mpr ⟨TauCeti.mem_simplePathFinset q₀, hq₀⟩⟩
  have hq_s_short : IsShortestAllowRoute inst allow q_s :=
    ⟨(Finset.mem_filter.mp hq_s_mem).2, fun q' hq' ↦
      hq_s_min q' (Finset.mem_filter.mpr ⟨TauCeti.mem_simplePathFinset q', hq'⟩)⟩
  obtain ⟨q_m, hq_m_mem, hq_m_min⟩ :=
    (Q.filter (IsShortestAllowRoute inst allow)).exists_min_image (fun q ↦ q.1.length)
      ⟨q_s, Finset.mem_filter.mpr ⟨hq_s_mem, hq_s_short⟩⟩
  exact ⟨q_m, (Finset.mem_filter.mp hq_m_mem).2, fun q' hq' ↦ hq_m_min q'
    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨TauCeti.mem_simplePathFinset q', hq'.1⟩, hq'⟩)⟩

/-- Existence of a minimum-length shortest feasible DPTN route whenever any feasible DPTN route
exists between `o` and `d` on a finite station set. -/
theorem exists_isMinLenShortestDPTNRoute_of_exists [Finite S] {o d : S}
    (hex : ∃ q : DPTNStationRoute inst o d, IsDPTNRoute inst q) :
    ∃ q : DPTNStationRoute inst o d, IsMinLenShortestDPTNRoute inst q := by
  obtain ⟨q₀, hq₀⟩ := hex
  obtain ⟨q, hq⟩ := exists_isMinLenShortestAllowRoute_of_exists inst (fun _ ↦ True)
    ⟨q₀, hq₀, fun _ _ ↦ trivial⟩
  exact ⟨q, ⟨hq.1.1.1, fun q' hq' ↦ hq.1.2 q' ⟨hq', fun _ _ ↦ trivial⟩⟩, fun q' hq' ↦
    hq.2 q' ⟨⟨hq'.1, fun _ _ ↦ trivial⟩, fun q'' hq'' ↦ hq'.2 q'' hq''.1⟩⟩

/-- Minimum arc length among all shortest feasible DPTN routes from `o` to `d` (or `0` if none
exists). -/
noncomputable def minShortestDPTNLength (o d : S) : ℕ := by
  classical
  exact if h : ∃ q : DPTNStationRoute inst o d, IsMinLenShortestDPTNRoute inst q then
    (Classical.choose h).1.length
  else 0

lemma minShortestDPTNLength_eq_of_isMinLen {o d : S} {q : DPTNStationRoute inst o d}
    (hq : IsMinLenShortestDPTNRoute inst q) : minShortestDPTNLength inst o d = q.1.length := by
  classical
  have hex : ∃ q' : DPTNStationRoute inst o d, IsMinLenShortestDPTNRoute inst q' := ⟨q, hq⟩
  simp only [minShortestDPTNLength, hex, ↓reduceDIte]
  exact le_antisymm ((Classical.choose_spec hex).2 q hq.1) (hq.2 _ (Classical.choose_spec hex).1)

lemma minShortestDPTNLength_le_of_isShortest [Finite S] {o d : S} {q : DPTNStationRoute inst o d}
    (hq : IsShortestDPTNRoute inst q) : minShortestDPTNLength inst o d ≤ q.1.length := by
  obtain ⟨q_m, hqm⟩ := exists_isMinLenShortestDPTNRoute_of_exists inst ⟨q, hq.1⟩
  rw [minShortestDPTNLength_eq_of_isMinLen inst hqm]; exact hqm.2 q hq

/-- A valid OD demand matrix `D : S → S → ℝ` is entrywise nonnegative with zero diagonal. -/
def IsDemandMatrix (D : S → S → ℝ) : Prop := (∀ o d, 0 ≤ D o d) ∧ (∀ s, D s s = 0)

@[simp] lemma isDemandMatrix_iff (D : S → S → ℝ) :
    IsDemandMatrix D ↔ (∀ o d, 0 ≤ D o d) ∧ (∀ s, D s s = 0) := Iff.rfl

/-- Demand matrix obtained by splitting demand `D o d` at intermediate station `t`: removes
`D o d` from `(o, d)` and adds `D o d` to `(o, t)` and `(t, d)`. -/
def odSplitMatrix [DecidableEq S] (D : S → S → ℝ) (o d t : S) (x y : S) : ℝ :=
  D x y - (if x = o ∧ y = d then D o d else 0) +
    (if x = o ∧ y = t then D o d else 0) + (if x = t ∧ y = d then D o d else 0)

lemma odSplitMatrix_def [DecidableEq S] (D : S → S → ℝ) (o d t x y : S) :
    odSplitMatrix D o d t x y = D x y - (if x = o ∧ y = d then D o d else 0) +
      (if x = o ∧ y = t then D o d else 0) + (if x = t ∧ y = d then D o d else 0) := rfl

lemma isDemandMatrix_odSplitMatrix [DecidableEq S] {D : S → S → ℝ}
    (hD : IsDemandMatrix D) {o d t : S} (hod : o ≠ d) (hto : t ≠ o) (htd : t ≠ d) :
    IsDemandMatrix (odSplitMatrix D o d t) := by
  refine ⟨fun x y ↦ ?_, fun s ↦ ?_⟩
  · rw [odSplitMatrix_def]; have := hD.1 o d; have := hD.1 x y
    by_cases h1 : x = o ∧ y = d
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, sub_self, zero_add]; split_ifs <;> linarith
    · simp only [h1, ↓reduceIte, sub_zero]; split_ifs <;> linarith
  · rw [odSplitMatrix_def, hD.2 s]
    have h1 : ¬ (s = o ∧ s = d) := fun ⟨a, b⟩ ↦ hod (a.symm.trans b)
    have h2 : ¬ (s = o ∧ s = t) := fun ⟨a, b⟩ ↦ hto (b.symm.trans a)
    have h3 : ¬ (s = t ∧ s = d) := fun ⟨a, b⟩ ↦ htd (a.symm.trans b)
    simp [h1, h2, h3]

lemma netFlow_odSplitMatrix [Fintype S] [DecidableEq S] (D : S → S → ℝ) (o d t s : S) :
    ∑ x, odSplitMatrix D o d t s x - ∑ x, odSplitMatrix D o d t x s =
      ∑ x, D s x - ∑ x, D x s := by
  simp only [odSplitMatrix_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hr : ∀ a b : S, (∑ x : S, if s = a ∧ x = b then D o d else 0) =
      if s = a then D o d else 0 := fun a b ↦ by by_cases h : s = a <;> simp [h]
  have hc : ∀ a b : S, (∑ x : S, if x = a ∧ s = b then D o d else 0) =
      if s = b then D o d else 0 := fun a b ↦ by by_cases h : s = b <;> simp [h]
  rw [hr o d, hr o t, hr t d, hc o d, hc o t, hc t d]; ring

lemma sum_odSplitMatrix [Fintype S] [DecidableEq S] (D : S → S → ℝ) (o d t : S) :
    ∑ x, ∑ y, odSplitMatrix D o d t x y = ∑ x, ∑ y, D x y + D o d := by
  simp only [odSplitMatrix_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum : ∀ a b : S, (∑ x : S, ∑ y : S, if x = a ∧ y = b then D o d else 0) = D o d :=
    fun a b ↦ by
      have hi : ∀ x : S, (∑ y : S, if x = a ∧ y = b then D o d else 0) =
          if x = a then D o d else 0 := fun x ↦ by by_cases hx : x = a <;> simp [hx]
      simp [hi]
  rw [hsum o d, hsum o t, hsum t d]; ring

/-- One OD-splitting step (Section 5.3): selects an active OD pair `(o, d)` (`o ≠ d`, `0 < D o d`)
whose minimum-length shortest DPTN route `q` traverses a transfer arc at station `t`, and updates
the demand matrix via `odSplitMatrix D o d t`. -/
def IsODSplitStep [DecidableEq S] (D D' : S → S → ℝ) : Prop :=
  ∃ (o d t : S) (c₁ c₂ : inst.ptn.edgeSet) (hc₁ : t ∈ c₁.1) (hc₂ : t ∈ c₂.1)
    (hne : c₁ ≠ c₂) (q : DPTNStationRoute inst o d),
    o ≠ d ∧ 0 < D o d ∧ IsMinLenShortestDPTNRoute inst q ∧
    (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows ∧
    D' = odSplitMatrix D o d t

lemma isODSplitStep_iff [DecidableEq S] (D D' : S → S → ℝ) :
    IsODSplitStep inst D D' ↔
      ∃ (o d t : S) (c₁ c₂ : inst.ptn.edgeSet) (hc₁ : t ∈ c₁.1) (hc₂ : t ∈ c₂.1)
        (hne : c₁ ≠ c₂) (q : DPTNStationRoute inst o d),
        o ≠ d ∧ 0 < D o d ∧ IsMinLenShortestDPTNRoute inst q ∧
        (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
          DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows ∧
        D' = odSplitMatrix D o d t := Iff.rfl

/-- Finite set of OD pairs `(o, d)` carrying strictly positive demand. -/
noncomputable def activeODPairs [Fintype S] (D : S → S → ℝ) : Finset (S × S) := by
  classical
  exact Finset.univ.filter fun p ↦ 0 < D p.1 p.2

lemma mem_activeODPairs_iff [Fintype S] {D : S → S → ℝ} {p : S × S} :
    p ∈ activeODPairs D ↔ 0 < D p.1 p.2 := by
  classical
  simp [activeODPairs]

/-- Strictly decreasing base-3 potential function for OD splitting:
`∑_{(o, d) : D o d > 0} 3 ^ minShortestDPTNLength inst o d`. -/
noncomputable def odSplitPotential [Fintype S] (D : S → S → ℝ) : ℕ :=
  ∑ p ∈ activeODPairs D, 3 ^ minShortestDPTNLength inst p.1 p.2

lemma odSplitPotential_def [Fintype S] (D : S → S → ℝ) :
    odSplitPotential inst D = ∑ p ∈ activeODPairs D, 3 ^ minShortestDPTNLength inst p.1 p.2 := rfl

section ODSplitStepAPI

variable {inst}

/-- OD splitting preserves demand-matrix validity (nonnegativity and zero diagonal). -/
theorem IsODSplitStep.isDemandMatrix [DecidableEq S] {D D' : S → S → ℝ}
    (h : IsODSplitStep inst D D') (hD : IsDemandMatrix D) : IsDemandMatrix D' := by
  rcases h with ⟨o, d, t, _, _, _, _, _, q, hod, _, hmin, hmem, rfl⟩
  obtain ⟨hto, htd⟩ := hmin.transfer_ne_endpoints inst hmem
  exact isDemandMatrix_odSplitMatrix hD hod hto htd

/-- OD splitting conserves the exact net passenger flow at every station. -/
theorem IsODSplitStep.netFlow_eq [Fintype S] [DecidableEq S] {D D' : S → S → ℝ}
    (h : IsODSplitStep inst D D') (s : S) :
    ∑ x, D' s x - ∑ x, D' x s = ∑ x, D s x - ∑ x, D x s := by
  rcases h with ⟨o, d, t, _, _, _, _, _, _, _, _, _, _, rfl⟩
  exact netFlow_odSplitMatrix D o d t s

/-- Each OD-splitting step increases total demand volume by the split pair's demand `D o d`. -/
theorem IsODSplitStep.totalDemand_eq [Fintype S] [DecidableEq S] {D D' : S → S → ℝ}
    (h : IsODSplitStep inst D D') :
    ∃ o d : S, 0 < D o d ∧ ∑ x, ∑ y, D' x y = ∑ x, ∑ y, D x y + D o d := by
  rcases h with ⟨o, d, t, _, _, _, _, _, _, _, hpos, _, _, rfl⟩
  exact ⟨o, d, hpos, sum_odSplitMatrix D o d t⟩

lemma odSplitPotential_lt_of_lengths [Fintype S] [DecidableEq S]
    (len : S → S → ℕ) (D : S → S → ℝ) {o d t : S}
    (hpos : 0 < D o d) (hto : t ≠ o) (htd : t ≠ d)
    (hk₁ : len o t < len o d) (hk₂ : len t d < len o d) (hqpos : 1 ≤ len o d) :
    (∑ p ∈ activeODPairs (odSplitMatrix D o d t), 3 ^ len p.1 p.2) <
      ∑ p ∈ activeODPairs D, 3 ^ len p.1 p.2 := by
  classical
  let f : S × S → ℕ := fun p ↦ 3 ^ len p.1 p.2
  have hpow_lt : f (o, t) + f (t, d) < f (o, d) := by
    dsimp only [f]
    have := Nat.pow_le_pow_right (show 0 < 3 by omega) (show len o t ≤ len o d - 1 by omega)
    have := Nat.pow_le_pow_right (show 0 < 3 by omega) (show len t d ≤ len o d - 1 by omega)
    have h3 : 3 ^ len o d = 3 * 3 ^ (len o d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hqpos, Nat.pow_succ, Nat.mul_comm]
    have : 0 < 3 ^ (len o d - 1) := Nat.pow_pos (by omega)
    omega
  have hsub : activeODPairs (odSplitMatrix D o d t) ⊆
      (activeODPairs D).erase (o, d) ∪ {(o, t), (t, d)} := by
    intro p hp; rw [mem_activeODPairs_iff] at hp
    by_cases hpt : p = (o, t); · subst hpt; simp
    by_cases htdp : p = (t, d); · subst htdp; simp
    have hpod : p ≠ (o, d) := fun heq ↦ by
      subst heq; simp [odSplitMatrix_def, hto.symm, htd.symm] at hp
    refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hpod, mem_activeODPairs_iff.mpr ?_⟩)
    rw [odSplitMatrix_def] at hp
    have h1 : ¬ (p.1 = o ∧ p.2 = d) := fun ⟨a, b⟩ ↦ hpod (Prod.ext a b)
    have h2 : ¬ (p.1 = o ∧ p.2 = t) := fun ⟨a, b⟩ ↦ hpt (Prod.ext a b)
    have h3 : ¬ (p.1 = t ∧ p.2 = d) := fun ⟨a, b⟩ ↦ htdp (Prod.ext a b)
    simpa [h1, h2, h3] using hp
  have := Finset.sum_union_inter (s₁ := (activeODPairs D).erase (o, d))
    (s₂ := {(o, t), (t, d)}) (f := f)
  have hpair_le : ∑ p ∈ ({(o, t), (t, d)} : Finset (S × S)), f p ≤ f (o, t) + f (t, d) := by
    by_cases heq : (o, t) = (t, d)
    · rw [heq, Finset.pair_eq_singleton, Finset.sum_singleton]; omega
    · rw [Finset.sum_pair heq]
  calc
    ∑ p ∈ activeODPairs (odSplitMatrix D o d t), f p
        ≤ ∑ p ∈ (activeODPairs D).erase (o, d) ∪ {(o, t), (t, d)}, f p :=
          Finset.sum_le_sum_of_subset hsub
    _ < (∑ p ∈ (activeODPairs D).erase (o, d), f p) + f (o, d) := by omega
    _ = ∑ p ∈ activeODPairs D, f p := by
          rw [add_comm, Finset.add_sum_erase _ _ (mem_activeODPairs_iff.mpr hpos)]

/-- Every OD-splitting step strictly decreases `odSplitPotential`. -/
theorem IsODSplitStep.potential_lt [Fintype S] [DecidableEq S] {D D' : S → S → ℝ}
    (h : IsODSplitStep inst D D') : odSplitPotential inst D' < odSplitPotential inst D := by
  rcases h with ⟨o, d, t, c₁, c₂, hc₁, hc₂, hne, q, _, hpos, hmin, hmem, rfl⟩
  obtain ⟨hto, htd⟩ := hmin.transfer_ne_endpoints inst hmem
  obtain ⟨q₁, q₂, hq₁, hq₂, hlen₁, hlen₂, _, htime⟩ :=
    dptnRoute_split_at_transfer inst hmin.1.1 hmem hto htd
  obtain ⟨hq₁_s, hq₂_s⟩ := isShortestDPTNRoute_split inst hmin.1 hmem hto htd hq₁ hq₂ htime
  have hk := minShortestDPTNLength_eq_of_isMinLen inst hmin
  have hqpos : 1 ≤ minShortestDPTNLength inst o d := by
    rw [hk]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlen₁
  exact odSplitPotential_lt_of_lengths (minShortestDPTNLength inst) D hpos hto htd
    (hk ▸ lt_of_le_of_lt (minShortestDPTNLength_le_of_isShortest inst hq₁_s) hlen₁)
    (hk ▸ lt_of_le_of_lt (minShortestDPTNLength_le_of_isShortest inst hq₂_s) hlen₂) hqpos

end ODSplitStepAPI

/-- **Finite termination of OD splitting (Section 5.3).** Starting from any valid OD demand matrix
`D`, iterated OD splitting terminates in finitely many steps at a valid demand matrix `D*` with
identical station net flows, such that every active OD pair `(o, d)` (`0 < D* o d`) has either no
feasible DPTN route or a direct (zero-transfer) minimum-length shortest DPTN route. -/
theorem exists_odSplitting_terminal [Fintype S] [DecidableEq S] {D : S → S → ℝ}
    (hD : IsDemandMatrix D) :
    ∃ D_term : S → S → ℝ,
      Relation.ReflTransGen (IsODSplitStep inst) D D_term ∧
      IsDemandMatrix D_term ∧
      (∀ s, ∑ x, D_term s x - ∑ x, D_term x s = ∑ x, D s x - ∑ x, D x s) ∧
      (∀ o d, 0 < D_term o d →
        ∀ q : DPTNStationRoute inst o d,
          IsMinLenShortestDPTNRoute inst q → IsDirectDPTNRoute inst q) ∧
      (∀ o d, 0 < D_term o d →
        (¬ ∃ q : DPTNStationRoute inst o d, IsDPTNRoute inst q) ∨
        ∃ q : DPTNStationRoute inst o d,
          IsMinLenShortestDPTNRoute inst q ∧ IsDirectDPTNRoute inst q) := by
  induction hn : odSplitPotential inst D using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases hstep : ∃ D', IsODSplitStep inst D D'
    · obtain ⟨D', hDD'⟩ := hstep
      obtain ⟨D_term, hrtg, hDt, hnet, hall, hor⟩ :=
        ih (odSplitPotential inst D') (hn ▸ hDD'.potential_lt) (hDD'.isDemandMatrix hD) rfl
      exact ⟨D_term, Relation.ReflTransGen.head hDD' hrtg, hDt,
        fun s ↦ by rw [hnet s, hDD'.netFlow_eq s], hall, hor⟩
    · have hall : ∀ o d, 0 < D o d → ∀ q : DPTNStationRoute inst o d,
          IsMinLenShortestDPTNRoute inst q → IsDirectDPTNRoute inst q := by
        intro o d hpos q hmin
        rw [isDirectDPTNRoute_iff, dptnStationRouteTransfers_def]
        by_contra hne0
        obtain ⟨⟨_, _, e⟩, hmem, htr⟩ :=
          (dptnWalkTransfers_pos_iff inst q.1).mp (Nat.pos_of_ne_zero hne0)
        obtain ⟨t, c₁, c₂, hc₁, hc₂, hne, rfl, rfl, he⟩ := dptnHom_of_isTransfer inst htr
        have heq : e = DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne := eq_of_heq he; subst heq
        have hod : o ≠ d := by rintro rfl; linarith [hD.2 o]
        exact hstep ⟨odSplitMatrix D o d t, o, d, t, c₁, c₂, hc₁, hc₂, hne, q, hod, hpos, hmin,
          hmem, rfl⟩
      refine ⟨D, Relation.ReflTransGen.refl, hD, fun _ ↦ rfl, hall, fun o d hpos ↦ ?_⟩
      by_cases hex : ∃ q : DPTNStationRoute inst o d, IsDPTNRoute inst q
      · obtain ⟨q, hmin⟩ := exists_isMinLenShortestDPTNRoute_of_exists inst hex
        exact Or.inr ⟨q, hmin, hall o d hpos q hmin⟩
      · exact Or.inl hex

end ODSplitting

end Papers.arxiv_2606_24386
