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

public import Papers.arxiv_2606_24386.Hierarchy

/-!
# `PTN-DC` vs `DPTN` Separation Examples and Restricted Overestimation (Section 4.3)

Formalizes the concrete comparison and separation instances on the 6-station tree PTN from
Section 4.3 of *Line Planning at Scale: Models, Methods, and Insights* (`arXiv:2606.24386`):

- **Shared 6-station tree PTN (`figs/comparison1.tex`, `figs/comparison2.tex`)**: `HexStation`,
  `hexPTN`, `HexOD`, `hexRoute`, `hexRoute_eq`, and `hexInstance`.
- **Example 1 (`DPTN` weaker than `PTN-DC`, `fig:dptn-ex1`)**: `ex1Instance`,
  `ex1_dwell_card_eq_one`, `ex1_dptnOptVal_eq_zero`, `ex1_ptnBDCOptVal_eq`,
  `ex1_ptnFDCOptVal_eq`, `ex1_cgnOptVal_eq`, and `ex1_dptn_lt_ptnDC` (`0 < 2σ`).
- **Example 2 (`PTN-DC` weaker than `DPTN`, `fig:dptn-ex2`)**: `ex2Instance`, `ex2_dwell_cards`,
  `ex2_ptnBDCOptVal_eq`, `ex2_ptnFDCOptVal_eq`, `ex2_dptnOptVal_eq`, `ex2_cgnOptVal_eq`, and
  `ex2_ptnDC_lt_dptn` (`3σ < 4σ`).
- **Incomparability and restricted-route overestimation**:
  `ptnDC_dptn_incomparable` and `restricted_models_can_overestimate_cgnOptVal`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2606_24386

open Finset

/-! ### Private helpers -/

private lemma potential_le_walkCost {V : Type*} {Q : V → V → Type*}
    (c : TauCeti.Assignment Q ℝ) (φ : V → ℝ) {u v : V} (p : TauCeti.ArrowWalk Q u v)
    (h : ∀ a ∈ p.arrows, φ a.2.1 - φ a.1 ≤ c a.2.2) : φ v - φ u ≤ TauCeti.walkCost c p := by
  have hred : 0 ≤ TauCeti.walkCost (c.reducedCost φ) p := by
    rw [TauCeti.walkCost_def]; refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rw [TauCeti.Assignment.reducedCost_apply]; linarith [h a ha]
  rw [TauCeti.walkCost_reducedCost] at hred; linarith

private lemma mem_vertices_of_mem_arrows {V : Type*} {Q : V → V → Type*} {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk Q s t) {a : Σ u v : V, Q u v},
      a ∈ p.arrows → a.1 ∈ p.vertices ∧ a.2.1 ∈ p.vertices
  | _, .nil _, _, ha => by simp at ha
  | _, .cons q e, a, ha => by
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    rcases ha with ha | rfl
    · obtain ⟨h1, h2⟩ := mem_vertices_of_mem_arrows q ha
      exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩
    · exact ⟨List.mem_append_left _
        (List.mem_of_getLast? (TauCeti.ArrowWalk.vertices_getLast? q)),
        List.mem_append_right _ (List.mem_singleton_self _)⟩

private lemma arrowWalk_od_mem_vertices_eq {S L OD : Type*} {inst : LinePlanningInstance S L OD}
    {o d : S} (hod : o ≠ d) (p : TauCeti.ArrowWalk (DPTNHom inst) (.od o) (.od d))
    (hint : ∀ w ∈ p.vertices.tail.dropLast, ∀ s : S, w ≠ .od s) {s : S}
    (hs : DPTNVertex.od (inst := inst) s ∈ p.vertices) : s = o ∨ s = d := by
  cases p with
  | nil => exact absurd rfl hod
  | cons p' e =>
    have hv' : TauCeti.ArrowWalk.vertices p' = .od o :: (TauCeti.ArrowWalk.vertices p').tail :=
      List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? _ ⟨DPTNHom inst⟩ _ _ p')
    have hverts : TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons p' e) =
        .od o :: ((TauCeti.ArrowWalk.vertices p').tail ++ [.od d]) := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, hv']; rfl
    rw [hverts, List.tail_cons, List.dropLast_concat] at hint
    rw [hverts, List.mem_cons, List.mem_append, List.mem_singleton] at hs
    rcases hs with h0 | hmid | hend
    · exact Or.inl (DPTNVertex.od.inj h0)
    · exact absurd rfl (hint _ hmid s)
    · exact Or.inr (DPTNVertex.od.inj hend)

private lemma dptn_od_mem_vertices_eq {S L OD : Type*} {inst : LinePlanningInstance S L OD}
    {k : OD} {q : DPTNRoute inst k} (hq : IsDPTNRoute inst q) {s : S}
    (hs : DPTNVertex.od (inst := inst) s ∈ q.1.vertices) :
    s = inst.origin k ∨ s = inst.dest k :=
  arrowWalk_od_mem_vertices_eq (inst.origin_ne_dest k) q.1 (isDPTNRoute_def inst q ▸ hq) hs

private lemma ptnPathTime_zero {S L OD : Type*} (inst : LinePlanningInstance S L OD)
    (h0 : ∀ c, inst.connTime c = 0) {u v : S} (r : inst.ptn.Path u v) :
    inst.ptnPathTime r = 0 := by
  rw [LinePlanningInstance.ptnPathTime_eq_sum_darts]; simp [h0]

private lemma ptnRouteFinset_singleton {S L OD : Type*} [Finite S]
    (inst : LinePlanningInstance S L OD) {k : OD} (r₀ : PTNRoute inst k)
    (huniq : ∀ r : PTNRoute inst k, r = r₀) : ptnRouteFinset inst k = {r₀} := by
  ext r; simp [mem_ptnRouteFinset, huniq r]

private lemma ptnDirectRouteFinset_singleton {S L OD : Type*} [Finite S]
    (inst : LinePlanningInstance S L OD) {k : OD} (r₀ : PTNRoute inst k)
    (huniq : ∀ r : PTNRoute inst k, r = r₀) (hdir : IsDirectRoute inst r₀) :
    ptnDirectRouteFinset inst k = {r₀} := by
  ext r; rw [mem_ptnDirectRouteFinset_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ huniq r, fun hr ↦ hr ▸ hdir⟩

private lemma ptnDirectRouteFinset_empty {S L OD : Type*} [Finite S]
    (inst : LinePlanningInstance S L OD) {k : OD}
    (hnot : ∀ r : PTNRoute inst k, ¬ IsDirectRoute inst r) : ptnDirectRouteFinset inst k = ∅ := by
  ext r; simp [mem_ptnDirectRouteFinset_iff, hnot r]

private lemma walk_isPath_eq_nil {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hw : w.IsPath) : w = .nil := by
  cases w with
  | nil => rfl
  | cons _ w' =>
    have hnd := hw.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact absurd w'.end_mem_support hnd.1

private lemma sum_lower_of_route_lb {OD : Type*} [Fintype OD] {R : OD → Type*}
    (F : ∀ k, Finset (R k)) (cost : ∀ k, R k → ℝ) (lb pen dem : OD → ℝ)
    (x : ∀ k, R k → ℝ) (u : OD → ℝ) (hu : ∀ k, 0 ≤ u k)
    (hdem : ∀ k, dem k ≤ ∑ r ∈ F k, x k r + u k) (hlb0 : ∀ k, 0 ≤ lb k)
    (hlb_pen : ∀ k, lb k ≤ pen k) (hroute : ∀ k, ∀ r ∈ F k, lb k * x k r ≤ cost k r * x k r) :
    ∑ k : OD, lb k * dem k ≤
      ∑ k : OD, ∑ r ∈ F k, cost k r * x k r + ∑ k : OD, pen k * u k := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 : lb k * ∑ r ∈ F k, x k r ≤ ∑ r ∈ F k, cost k r * x k r := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r hr ↦ hroute k r hr
  linarith [mul_le_mul_of_nonneg_right (hlb_pen k) (hu k),
    mul_le_mul_of_nonneg_left (hdem k) (hlb0 k)]

/-! ### Shared 6-Station Tree PTN (`figs/comparison1.tex`, `figs/comparison2.tex`) -/

/-- Six stations `A, B, C, D, E, F` of the shared tree PTN in Examples 1 and 2. -/
inductive HexStation : Type where | A | B | C | D | E | F deriving DecidableEq
instance instFintypeHexStation : Fintype HexStation :=
  ⟨{.A, .B, .C, .D, .E, .F}, fun x ↦ by cases x <;> simp⟩

/-- Tree PTN with connections `A-C, B-C, C-D, D-E, D-F`. -/
@[expose] def hexPTN : SimpleGraph HexStation where
  Adj | .A, .C | .C, .A | .B, .C | .C, .B | .C, .D | .D, .C
      | .D, .E | .E, .D | .D, .F | .F, .D => True | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

instance instDecidableRelHexPTNAdj : DecidableRel hexPTN.Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp only [hexPTN] <;> infer_instance

/-- Connection `A - C` in `hexPTN`. -/
abbrev hexEdgeAC : hexPTN.edgeSet := ⟨s(.A, .C), trivial⟩
/-- Connection `B - C` in `hexPTN`. -/
abbrev hexEdgeBC : hexPTN.edgeSet := ⟨s(.B, .C), trivial⟩
/-- Connection `C - D` in `hexPTN`. -/
abbrev hexEdgeCD : hexPTN.edgeSet := ⟨s(.C, .D), trivial⟩
/-- Connection `D - E` in `hexPTN`. -/
abbrev hexEdgeDE : hexPTN.edgeSet := ⟨s(.D, .E), trivial⟩
/-- Connection `D - F` in `hexPTN`. -/
abbrev hexEdgeDF : hexPTN.edgeSet := ⟨s(.D, .F), trivial⟩

/-- Distinctness of incident connections `(AC, CD)` at `C`. -/
lemma hexEdge_ne_AC_CD : hexEdgeAC ≠ hexEdgeCD := by decide
/-- Distinctness of incident connections `(BC, CD)` at `C`. -/
lemma hexEdge_ne_BC_CD : hexEdgeBC ≠ hexEdgeCD := by decide
/-- Distinctness of incident connections `(CD, DE)` at `D`. -/
lemma hexEdge_ne_CD_DE : hexEdgeCD ≠ hexEdgeDE := by decide
/-- Distinctness of incident connections `(CD, DF)` at `D`. -/
lemma hexEdge_ne_CD_DF : hexEdgeCD ≠ hexEdgeDF := by decide

private lemma hexEdge_eq (c : hexPTN.edgeSet) :
    c = hexEdgeAC ∨ c = hexEdgeBC ∨ c = hexEdgeCD ∨ c = hexEdgeDE ∨ c = hexEdgeDF := by
  rcases c with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
    cases u <;> cases v <;> simp [hexPTN] at he; all_goals simp [Sym2.eq_swap]

/-- Four OD pairs `A→E`, `A→F`, `B→E`, `B→F` shared by Examples 1 and 2. -/
inductive HexOD : Type where | AE | AF | BE | BF deriving DecidableEq
instance instFintypeHexOD : Fintype HexOD := ⟨{.AE, .AF, .BE, .BF}, fun k ↦ by cases k <;> simp⟩

/-- Origin station of each OD pair in `HexOD`. -/
abbrev hexOrigin : HexOD → HexStation | .AE | .AF => .A | .BE | .BF => .B
/-- Destination station of each OD pair in `HexOD`. -/
abbrev hexDest : HexOD → HexStation | .AE | .BE => .E | .AF | .BF => .F

/-- Parameterized `LinePlanningInstance` builder on `hexPTN` and `HexOD`. -/
abbrev hexInstance {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) :
    LinePlanningInstance HexStation L HexOD where
  ptn := hexPTN; connTime _ := 0; connTime_nonneg _ := le_rfl
  maxFreq _ := 4; maxFreq_nonneg _ := by norm_num
  line := line; lineCap _ := 4; lineCap_nonneg _ := by norm_num
  varCost _ := 0; varCost_nonneg _ := le_rfl; fixCost _ := 0; fixCost_nonneg _ := le_rfl
  budget := 0; budget_nonneg := le_rfl
  origin := hexOrigin; dest := hexDest; origin_ne_dest k := by cases k <;> decide
  demand _ := 1; demand_nonneg _ := by norm_num
  penalty _ := 5 * σ; penalty_nonneg _ := by linarith
  transferPenalty := σ; transferPenalty_nonneg := hσ.le

/-- Path walk `C → D → E` in `hexPTN`. -/
def hexWalkCE : hexPTN.Walk .C .E :=
  .cons (show hexPTN.Adj .C .D from trivial) (.cons (show hexPTN.Adj .D .E from trivial) .nil)
/-- Path walk `C → D → F` in `hexPTN`. -/
def hexWalkCF : hexPTN.Walk .C .F :=
  .cons (show hexPTN.Adj .C .D from trivial) (.cons (show hexPTN.Adj .D .F from trivial) .nil)
/-- Path walk `A → C → D → E` in `hexPTN`. -/
def hexWalkAE : hexPTN.Walk .A .E := .cons (show hexPTN.Adj .A .C from trivial) hexWalkCE
/-- Path walk `A → C → D → F` in `hexPTN`. -/
def hexWalkAF : hexPTN.Walk .A .F := .cons (show hexPTN.Adj .A .C from trivial) hexWalkCF
/-- Path walk `B → C → D → E` in `hexPTN`. -/
def hexWalkBE : hexPTN.Walk .B .E := .cons (show hexPTN.Adj .B .C from trivial) hexWalkCE
/-- Path walk `B → C → D → F` in `hexPTN`. -/
def hexWalkBF : hexPTN.Walk .B .F := .cons (show hexPTN.Adj .B .C from trivial) hexWalkCF
/-- Path walk `B → C` in `hexPTN`. -/
def hexWalkBC : hexPTN.Walk .B .C := .cons (show hexPTN.Adj .B .C from trivial) .nil
/-- Path walk `D → F` in `hexPTN`. -/
def hexWalkDF : hexPTN.Walk .D .F := .cons (show hexPTN.Adj .D .F from trivial) .nil

/-- Canonical simple PTN route in `hexPTN` for each `k : HexOD`. -/
def hexRoute {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) :
    ∀ k : HexOD, PTNRoute (hexInstance line σ hσ) k
  | .AE => ⟨hexWalkAE, by rw [SimpleGraph.Walk.isPath_def]; simp [hexWalkAE, hexWalkCE]⟩
  | .AF => ⟨hexWalkAF, by rw [SimpleGraph.Walk.isPath_def]; simp [hexWalkAF, hexWalkCF]⟩
  | .BE => ⟨hexWalkBE, by rw [SimpleGraph.Walk.isPath_def]; simp [hexWalkBE, hexWalkCE]⟩
  | .BF => ⟨hexWalkBF, by rw [SimpleGraph.Walk.isPath_def]; simp [hexWalkBF, hexWalkCF]⟩

private lemma hexWalk_from_C {v : HexStation} (hv : v = .E ∨ v = .F)
    (hadj : hexPTN.Adj .D v) {w : hexPTN.Walk .C v} (hw : w.IsPath) :
    w = .cons (show hexPTN.Adj .C .D from trivial) (.cons hadj .nil) := by
  cases w with
  | nil => rcases hv with h | h <;> cases h
  | @cons _ v₁ _ h₁ w₁ =>
    cases v₁ with
    | C | E | F => exact False.elim h₁
    | A | B =>
      cases w₁ with
      | nil => rcases hv with h | h <;> cases h
      | @cons _ v₂ _ h₂ w₂ =>
        cases v₂ <;> try exact False.elim h₂
        have hnd := hw.support_nodup; simp at hnd
    | D =>
      obtain ⟨hw₁, hC⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hw
      cases w₁ with
      | nil => rcases hv with h | h <;> cases h
      | @cons _ v₂ _ h₂ w₂ =>
        cases v₂ with
        | A | B | D => exact False.elim h₂
        | C => exact False.elim (hC (by simp))
        | E =>
          rcases hv with rfl | rfl
          · exact congrArg (SimpleGraph.Walk.cons h₁)
              (congrArg (SimpleGraph.Walk.cons h₂) (walk_isPath_eq_nil hw₁.of_cons))
          · cases w₂ with | @cons _ v₃ _ h₃ w₃ =>
              cases v₃ <;> try exact False.elim h₃
              have hnd := hw₁.support_nodup; simp at hnd
        | F =>
          rcases hv with rfl | rfl
          · cases w₂ with | @cons _ v₃ _ h₃ w₃ =>
              cases v₃ <;> try exact False.elim h₃
              have hnd := hw₁.support_nodup; simp at hnd
          · exact congrArg (SimpleGraph.Walk.cons h₁)
              (congrArg (SimpleGraph.Walk.cons h₂) (walk_isPath_eq_nil hw₁.of_cons))

/-- Because `hexPTN` is a tree, every `HexOD` pair has a unique simple PTN route. -/
theorem hexRoute_eq {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    {k : HexOD} (r : PTNRoute (hexInstance line σ hσ) k) : r = hexRoute line σ hσ k := by
  rcases r with ⟨w, hw⟩; apply Subtype.ext; dsimp only
  cases k <;> cases w with | @cons _ v₁ _ h₁ w₁ =>
    cases v₁ <;> try exact False.elim h₁
    first | (rw [hexWalk_from_C (Or.inl rfl) trivial hw.of_cons]; rfl)
          | (rw [hexWalk_from_C (Or.inr rfl) trivial hw.of_cons]; rfl)

/-! #### Shared `hexInstance` helpers -/

private lemma hex_linePlanFeasible_one {L : Type*} [Fintype L]
    (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) (hcard : Fintype.card L ≤ 4) :
    IsLinePlanFeasible (hexInstance line σ hσ) (fun _ ↦ 1) (fun _ ↦ true) := by
  rw [isLinePlanFeasible_iff]
  refine ⟨fun c ↦ ?_, fun ℓ ↦ ?_, by simp⟩
  · simpa using (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_univ _).trans hcard)
  · rw [boolIndicator_true, mul_one, Nat.cast_one, LinePlanningInstance.le_maxLineFreq_iff]
    intro _ _; norm_num

private lemma hex_ptnBDC_lower_of_not_direct {L : Type*} [Fintype L]
    (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) (Snd : Finset HexOD)
    (hnd : ∀ k ∈ Snd, ¬ IsDirectRoute (hexInstance line σ hσ) (hexRoute line σ hσ k)) :
    (Snd.card : ℝ) * σ ≤ ptnBDCOptVal (hexInstance line σ hσ) := by
  refine le_csInf ⟨_, _, _, _, _, _, isPTNBDCFeasible_zero _, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, hbdc, rfl⟩; rw [ptnDCObj_def]
  have hterm : ∀ k ∈ Snd, σ ≤ ∑ r ∈ ptnRouteFinset (hexInstance line σ hσ) k,
      ((hexInstance line σ hσ).transferPenalty + (hexInstance line σ hσ).ptnPathTime r) * x1 k r +
      (hexInstance line σ hσ).penalty k * u k := fun k hk ↦ by
    have hemp : ptnDirectRouteFinset (hexInstance line σ hσ) k = ∅ :=
      ptnDirectRouteFinset_empty _ fun r ↦ by rw [hexRoute_eq line σ hσ r]; exact hnd k hk
    have hdem := hbdc.2.2.2.1 k
    rw [hemp, Finset.sum_empty, zero_add, ptnRouteFinset_singleton _ _ (hexRoute_eq line σ hσ),
      Finset.sum_singleton] at hdem
    rw [ptnRouteFinset_singleton _ _ (hexRoute_eq line σ hσ), Finset.sum_singleton,
      ptnPathTime_zero _ (fun _ ↦ rfl), add_zero]
    have hu := hbdc.2.2.1 k; nlinarith
  have h0 : 0 ≤ ∑ k : HexOD, ∑ r ∈ ptnDirectRouteFinset (hexInstance line σ hσ) k,
      (hexInstance line σ hσ).ptnPathTime r * x0 k r :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg ((hexInstance line σ hσ).ptnPathTime_nonneg r) (hbdc.1 k r)
  have hge := (by simp : (Snd.card : ℝ) * σ = ∑ _k ∈ Snd, σ).trans_le
    ((Finset.sum_le_sum hterm).trans (Finset.sum_le_univ_sum_of_nonneg fun k ↦
      add_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (add_nonneg hσ.le
        ((hexInstance line σ hσ).ptnPathTime_nonneg r)) (hbdc.2.1 k r))
        (mul_nonneg ((hexInstance line σ hσ).penalty_nonneg k) (hbdc.2.2.1 k))))
  rw [Finset.sum_add_distrib] at hge; linarith

private lemma hexAdjAC : hexPTN.Adj .A .C := trivial
private lemma hexAdjBC : hexPTN.Adj .B .C := trivial
private lemma hexAdjCD : hexPTN.Adj .C .D := trivial
private lemma hexAdjDE : hexPTN.Adj .D .E := trivial
private lemma hexAdjDF : hexPTN.Adj .D .F := trivial

private abbrev hexDartAC : hexPTN.Dart := ⟨(.A, .C), hexAdjAC⟩
private abbrev hexDartBC : hexPTN.Dart := ⟨(.B, .C), hexAdjBC⟩
private abbrev hexDartCD : hexPTN.Dart := ⟨(.C, .D), hexAdjCD⟩
private abbrev hexDartDE : hexPTN.Dart := ⟨(.D, .E), hexAdjDE⟩
private abbrev hexDartDF : hexPTN.Dart := ⟨(.D, .F), hexAdjDF⟩
private abbrev hexDartEdge (d : hexPTN.Dart) : hexPTN.edgeSet := ⟨d.edge, d.edge_mem⟩

private def hexRide1 {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) (ℓ : L)
    (d₁ : hexPTN.Dart) (h1 : d₁ ∈ (line ℓ).darts) :
    TauCeti.ArrowWalk (CGNHom (hexInstance line σ hσ)) (.station d₁.fst) (.station d₁.snd) :=
  (((TauCeti.ArrowWalk.nil _).cons (CGNHom.board (inst := hexInstance line σ hσ) ℓ d₁.fst
      (DirectedLine.fst_mem_support_of_mem_darts h1))).cons
    (CGNHom.run (inst := hexInstance line σ hσ) ℓ d₁ h1)).cons
    (CGNHom.alight (inst := hexInstance line σ hσ) ℓ d₁.snd
      (DirectedLine.snd_mem_support_of_mem_darts h1))

private def hexRide2 {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) (ℓ : L)
    {s₁ s₂ s₃ : HexStation} (a₁ : hexPTN.Adj s₁ s₂) (a₂ : hexPTN.Adj s₂ s₃)
    (h1 : ⟨(s₁, s₂), a₁⟩ ∈ (line ℓ).darts) (h2 : ⟨(s₂, s₃), a₂⟩ ∈ (line ℓ).darts) :
    TauCeti.ArrowWalk (CGNHom (hexInstance line σ hσ)) (.station s₁) (.station s₃) :=
  ((((TauCeti.ArrowWalk.nil _).cons (CGNHom.board (inst := hexInstance line σ hσ) ℓ s₁
      (DirectedLine.fst_mem_support_of_mem_darts h1))).cons
    (CGNHom.run (inst := hexInstance line σ hσ) ℓ ⟨(s₁, s₂), a₁⟩ h1)).cons
    (CGNHom.run (inst := hexInstance line σ hσ) ℓ ⟨(s₂, s₃), a₂⟩ h2)).cons
    (CGNHom.alight (inst := hexInstance line σ hσ) ℓ s₃
      (DirectedLine.snd_mem_support_of_mem_darts h2))

private def hexRide3 {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) (ℓ : L)
    {s₁ s₂ s₃ s₄ : HexStation} (a₁ : hexPTN.Adj s₁ s₂) (a₂ : hexPTN.Adj s₂ s₃)
    (a₃ : hexPTN.Adj s₃ s₄) (h1 : ⟨(s₁, s₂), a₁⟩ ∈ (line ℓ).darts)
    (h2 : ⟨(s₂, s₃), a₂⟩ ∈ (line ℓ).darts) (h3 : ⟨(s₃, s₄), a₃⟩ ∈ (line ℓ).darts) :
    TauCeti.ArrowWalk (CGNHom (hexInstance line σ hσ)) (.station s₁) (.station s₄) :=
  (((((TauCeti.ArrowWalk.nil _).cons (CGNHom.board (inst := hexInstance line σ hσ) ℓ s₁
      (DirectedLine.fst_mem_support_of_mem_darts h1))).cons
    (CGNHom.run (inst := hexInstance line σ hσ) ℓ ⟨(s₁, s₂), a₁⟩ h1)).cons
    (CGNHom.run (inst := hexInstance line σ hσ) ℓ ⟨(s₂, s₃), a₂⟩ h2)).cons
    (CGNHom.run (inst := hexInstance line σ hσ) ℓ ⟨(s₃, s₄), a₃⟩ h3)).cons
    (CGNHom.alight (inst := hexInstance line σ hσ) ℓ s₄
      (DirectedLine.snd_mem_support_of_mem_darts h3))

private lemma walkCost_hexRide1 {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    (ℓ : L) (d₁ : hexPTN.Dart) (h1 : d₁ ∈ (line ℓ).darts) :
    TauCeti.walkCost (cgnArcTime (hexInstance line σ hσ)) (hexRide1 line σ hσ ℓ d₁ h1) = σ := by
  simp only [hexRide1, TauCeti.walkCost_cons, TauCeti.walkCost_nil, cgnArcTime_board,
    cgnArcTime_alight, cgnArcTime_run]; ring

private lemma walkCost_hexRide2 {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    (ℓ : L) {s₁ s₂ s₃ : HexStation} (a₁ : hexPTN.Adj s₁ s₂) (a₂ : hexPTN.Adj s₂ s₃)
    (h1 : ⟨(s₁, s₂), a₁⟩ ∈ (line ℓ).darts) (h2 : ⟨(s₂, s₃), a₂⟩ ∈ (line ℓ).darts) :
    TauCeti.walkCost (cgnArcTime (hexInstance line σ hσ)) (hexRide2 line σ hσ ℓ a₁ a₂ h1 h2) =
      σ := by
  simp only [hexRide2, TauCeti.walkCost_cons, TauCeti.walkCost_nil, cgnArcTime_board,
    cgnArcTime_alight, cgnArcTime_run]; ring

private lemma walkCost_hexRide3 {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    (ℓ : L) {s₁ s₂ s₃ s₄ : HexStation} (a₁ : hexPTN.Adj s₁ s₂) (a₂ : hexPTN.Adj s₂ s₃)
    (a₃ : hexPTN.Adj s₃ s₄) (h1 : ⟨(s₁, s₂), a₁⟩ ∈ (line ℓ).darts)
    (h2 : ⟨(s₂, s₃), a₂⟩ ∈ (line ℓ).darts) (h3 : ⟨(s₃, s₄), a₃⟩ ∈ (line ℓ).darts) :
    TauCeti.walkCost (cgnArcTime (hexInstance line σ hσ))
      (hexRide3 line σ hσ ℓ a₁ a₂ a₃ h1 h2 h3) = σ := by
  simp only [hexRide3, TauCeti.walkCost_cons, TauCeti.walkCost_nil, cgnArcTime_board,
    cgnArcTime_alight, cgnArcTime_run]; ring

private lemma hex_cgn_le_of_routes {L : Type*} [Fintype L]
    (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) (hcard : Fintype.card L ≤ 4)
    (p₀ : ∀ k : HexOD, CGNRoute (hexInstance line σ hσ) k) :
    cgnOptVal (hexInstance line σ hσ) ≤
      ∑ k : HexOD, cgnRouteTime (hexInstance line σ hσ) (p₀ k) := by
  classical
  let inst := hexInstance line σ hσ
  let x : ∀ k : HexOD, CGNRoute inst k → ℝ := fun k p ↦ if p = p₀ k then 1 else 0
  have hfeas : IsCGNFeasible inst x (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ true) := by
    refine ⟨⟨fun k p ↦ by dsimp [x]; split_ifs <;> norm_num, fun _ ↦ le_rfl,
      fun k ↦ by simp [x, inst, mem_cgnRouteFinset], ?_⟩, hex_linePlanFeasible_one line σ hσ hcard⟩
    rw [isCGNCapacity_iff_forall_run]; intro ℓ d _
    calc _ ≤ ∑ _k : HexOD, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            simp only [x, Finset.sum_ite_eq']; split_ifs <;> norm_num
      _ = 4 := by
            have h : (Finset.univ : Finset HexOD) = {.AE, .AF, .BE, .BF} := rfl
            rw [h]; norm_num
      _ = inst.lineCap ℓ * ((1 : ℕ) : ℝ) := by simp [inst]
  refine (cgnOptVal_le_of_feasible inst hfeas).trans_eq ?_
  rw [cgnObj_def]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (p₀ k)]
  · simp [x, inst]
  · intro p _ hne; simp [x, hne]
  · intro hnot; exact absurd (mem_cgnRouteFinset inst _) hnot

private abbrev hexDwellAC {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) :=
  DPTNHom.dwell (inst := hexInstance line σ hσ) .C hexEdgeAC hexEdgeCD
    (Sym2.mem_mk_right HexStation.A HexStation.C)
    (Sym2.mem_mk_left HexStation.C HexStation.D) hexEdge_ne_AC_CD
private abbrev hexDwellBC {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) :=
  DPTNHom.dwell (inst := hexInstance line σ hσ) .C hexEdgeBC hexEdgeCD
    (Sym2.mem_mk_right HexStation.B HexStation.C)
    (Sym2.mem_mk_left HexStation.C HexStation.D) hexEdge_ne_BC_CD
private abbrev hexDwellDE {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) :=
  DPTNHom.dwell (inst := hexInstance line σ hσ) .D hexEdgeCD hexEdgeDE
    (Sym2.mem_mk_right HexStation.C HexStation.D)
    (Sym2.mem_mk_left HexStation.D HexStation.E) hexEdge_ne_CD_DE
private abbrev hexDwellDF {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) :=
  DPTNHom.dwell (inst := hexInstance line σ hσ) .D hexEdgeCD hexEdgeDF
    (Sym2.mem_mk_right HexStation.C HexStation.D)
    (Sym2.mem_mk_left HexStation.D HexStation.F) hexEdge_ne_CD_DF

private def hexDPTNMove {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    (s : HexStation) (c c' : hexPTN.edgeSet) (hc : s ∈ c.1) (hc' : s ∈ c'.1) (hne : c ≠ c') :
    DPTNMoveKind → DPTNHom (hexInstance line σ hσ) (.trv s c hc .arr) (.trv s c' hc' .dep)
  | .dwell => DPTNHom.dwell (inst := hexInstance line σ hσ) s c c' hc hc' hne
  | .transfer => DPTNHom.transfer (inst := hexInstance line σ hσ) s c c' hc hc' hne

private lemma hexDPTNMove_time {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    (s : HexStation) (c c' : hexPTN.edgeSet) (hc : s ∈ c.1) (hc' : s ∈ c'.1)
    (hne : c ≠ c') (mk : DPTNMoveKind) :
    dptnArcTime (hexInstance line σ hσ) (hexDPTNMove line σ hσ s c c' hc hc' hne mk) =
      match mk with | .dwell => 0 | .transfer => σ := by
  cases mk with
  | dwell => exact dptnArcTime_dwell (hexInstance line σ hσ) s c c' hc hc' hne
  | transfer => exact dptnArcTime_transfer (hexInstance line σ hσ) s c c' hc hc' hne

private lemma hexDart_fst_mem (d : hexPTN.Dart) : d.fst ∈ (hexDartEdge d).1 :=
  Sym2.mem_mk_left d.fst d.snd

private lemma hexDart_snd_mem (d : hexPTN.Dart) : d.snd ∈ (hexDartEdge d).1 :=
  Sym2.mem_mk_right d.fst d.snd

private def hexDPTNRun {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    (d : hexPTN.Dart) :
    DPTNHom (hexInstance line σ hσ)
      (.trv d.fst (hexDartEdge d) (hexDart_fst_mem d) .dep)
      (.trv d.snd (hexDartEdge d) (hexDart_snd_mem d) .arr) :=
  ⟨⟨rfl, d.adj, rfl⟩⟩

private lemma hexDPTNRun_time {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    (d : hexPTN.Dart) :
    dptnArcTime (hexInstance line σ hσ) (hexDPTNRun line σ hσ d) = 0 := rfl

private lemma hexDPTNRun_lines {L : Type*} [Fintype L] (line : L → DirectedLine hexPTN) (σ : ℝ)
    (hσ : 0 < σ) (d : hexPTN.Dart) :
    dptnLines (hexInstance line σ hσ) (hexDPTNRun line σ hσ d) =
      dptnLines (hexInstance line σ hσ) (DPTNHom.run (inst := hexInstance line σ hσ) d) := rfl

private def hexDPTNWalkCore {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    (u v : HexStation) (au : hexPTN.Adj u .C) (av : hexPTN.Adj .D v)
    (hne₁ : hexDartEdge ⟨(u, .C), au⟩ ≠ hexDartEdge hexDartCD)
    (hne₃ : hexDartEdge hexDartCD ≠ hexDartEdge ⟨(.D, v), av⟩) (m₁ m₂ : DPTNMoveKind) :
    TauCeti.ArrowWalk (DPTNHom (hexInstance line σ hσ)) (.od u) (.od v) :=
  (((((((TauCeti.ArrowWalk.nil (.od u : DPTNVertex (hexInstance line σ hσ))).cons
      (DPTNHom.board (inst := hexInstance line σ hσ) u (hexDartEdge ⟨(u, .C), au⟩)
        (hexDart_fst_mem ⟨(u, .C), au⟩))).cons
    (hexDPTNRun line σ hσ ⟨(u, .C), au⟩)).cons
    (hexDPTNMove line σ hσ .C (hexDartEdge ⟨(u, .C), au⟩) (hexDartEdge hexDartCD)
      (hexDart_snd_mem ⟨(u, .C), au⟩) (hexDart_fst_mem hexDartCD)
      hne₁ m₁)).cons
    (hexDPTNRun line σ hσ hexDartCD)).cons
    (hexDPTNMove line σ hσ .D (hexDartEdge hexDartCD) (hexDartEdge ⟨(.D, v), av⟩)
      (hexDart_snd_mem hexDartCD) (hexDart_fst_mem ⟨(.D, v), av⟩)
      hne₃ m₂)).cons
    (hexDPTNRun line σ hσ ⟨(.D, v), av⟩)).cons
    (DPTNHom.alight (inst := hexInstance line σ hσ) v (hexDartEdge ⟨(.D, v), av⟩)
      (hexDart_snd_mem ⟨(.D, v), av⟩))

private lemma hexDart_ne_AC_CD : hexDartEdge hexDartAC ≠ hexDartEdge hexDartCD := hexEdge_ne_AC_CD
private lemma hexDart_ne_BC_CD : hexDartEdge hexDartBC ≠ hexDartEdge hexDartCD := hexEdge_ne_BC_CD
private lemma hexDart_ne_CD_DE : hexDartEdge hexDartCD ≠ hexDartEdge hexDartDE := hexEdge_ne_CD_DE
private lemma hexDart_ne_CD_DF : hexDartEdge hexDartCD ≠ hexDartEdge hexDartDF := hexEdge_ne_CD_DF

private def hexDPTNWalk {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    (k : HexOD) (m₁ m₂ : DPTNMoveKind) :
    TauCeti.ArrowWalk (DPTNHom (hexInstance line σ hσ))
      (.od (hexOrigin k)) (.od (hexDest k)) :=
  match k with
  | .AE =>
      hexDPTNWalkCore line σ hσ .A .E hexAdjAC hexAdjDE hexDart_ne_AC_CD hexDart_ne_CD_DE m₁ m₂
  | .AF =>
      hexDPTNWalkCore line σ hσ .A .F hexAdjAC hexAdjDF hexDart_ne_AC_CD hexDart_ne_CD_DF m₁ m₂
  | .BE =>
      hexDPTNWalkCore line σ hσ .B .E hexAdjBC hexAdjDE hexDart_ne_BC_CD hexDart_ne_CD_DE m₁ m₂
  | .BF =>
      hexDPTNWalkCore line σ hσ .B .F hexAdjBC hexAdjDF hexDart_ne_BC_CD hexDart_ne_CD_DF m₁ m₂

private def hexDPTNRoute {L : Type*} (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ)
    (k : HexOD) (m₁ m₂ : DPTNMoveKind) : DPTNRoute (hexInstance line σ hσ) k :=
  ⟨hexDPTNWalk line σ hσ k m₁ m₂, by
    rw [TauCeti.ArrowWalk.isPath_def]
    cases k <;> simp [hexDPTNWalk, hexDPTNWalkCore, SimpleGraph.Dart.edge]⟩

private lemma hex_dptn_le_of_routes {L : Type*} [Fintype L]
    (line : L → DirectedLine hexPTN) (σ : ℝ) (hσ : 0 < σ) (hcard : Fintype.card L ≤ 4)
    (m₁ m₂ : HexOD → DPTNMoveKind)
    (hAC : ∃ ℓ, hexDartAC ∈ (line ℓ).darts) (hBC : ∃ ℓ, hexDartBC ∈ (line ℓ).darts)
    (hCD : ∃ ℓ, hexDartCD ∈ (line ℓ).darts) (hDE : ∃ ℓ, hexDartDE ∈ (line ℓ).darts)
    (hDF : ∃ ℓ, hexDartDF ∈ (line ℓ).darts)
    (hdw₁ : ∀ k, m₁ k = .dwell → match k with
      | .AE | .AF => (dptnLines (hexInstance line σ hσ) (hexDwellAC line σ hσ)).Nonempty
      | .BE | .BF => (dptnLines (hexInstance line σ hσ) (hexDwellBC line σ hσ)).Nonempty)
    (hdw₂ : ∀ k, m₂ k = .dwell → match k with
      | .AE | .BE => (dptnLines (hexInstance line σ hσ) (hexDwellDE line σ hσ)).Nonempty
      | .AF | .BF => (dptnLines (hexInstance line σ hσ) (hexDwellDF line σ hσ)).Nonempty) :
    dptnOptVal (hexInstance line σ hσ) ≤ ∑ k : HexOD,
      ((match m₁ k with | .dwell => 0 | .transfer => σ) +
       (match m₂ k with | .dwell => 0 | .transfer => σ)) := by
  classical
  let inst := hexInstance line σ hσ
  let q₀ : ∀ k : HexOD, DPTNRoute inst k := fun k ↦ hexDPTNRoute line σ hσ k (m₁ k) (m₂ k)
  let x : ∀ k : HexOD, DPTNRoute inst k → ℝ := fun k q ↦ if q = q₀ k then 1 else 0
  have hmem : ∀ k : HexOD, q₀ k ∈ dptnRouteFinset inst k := fun k ↦
    (mem_dptnRouteFinset_iff inst).mpr (by
      rw [isDPTNRoute_def]
      cases k <;> simp [q₀, hexDPTNRoute, hexDPTNWalk, hexDPTNWalkCore])
  have hrun : ∀ (d : hexPTN.Dart), (∃ ℓ, d ∈ (line ℓ).darts) →
      (dptnLines inst (hexDPTNRun line σ hσ d)).Nonempty :=
    fun d ⟨ℓ, hℓ⟩ ↦ ⟨ℓ, by rw [hexDPTNRun_lines]; exact (mem_dptnLines_run_iff inst d ℓ).mpr hℓ⟩
  have hne_arr : ∀ (k : HexOD) (a : Σ u v : DPTNVertex inst, DPTNHom inst u v),
      DPTNHom.isRD a.2.2 → a ∈ (q₀ k).1.arrows → (dptnLines inst a.2.2).Nonempty := by
    intro k a hrd ha
    cases k <;>
      · simp only [q₀, hexDPTNRoute, hexDPTNWalk, hexDPTNWalkCore, TauCeti.ArrowWalk.arrows_cons,
          TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.append_assoc, List.mem_append,
          List.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hrd (DPTNHom.not_isRD_board _ _ _)
        · first | exact hrun hexDartAC hAC | exact hrun hexDartBC hBC
        · cases hm : m₁ _ with
          | dwell => simp only [hexDPTNMove]; exact hdw₁ _ hm
          | transfer =>
            simp only [hexDPTNMove, hm] at hrd
            exact absurd hrd (DPTNHom.not_isRD_transfer _ _ _ _ _ _)
        · exact hrun hexDartCD hCD
        · cases hm : m₂ _ with
          | dwell => simp only [hexDPTNMove]; exact hdw₂ _ hm
          | transfer =>
            simp only [hexDPTNMove, hm] at hrd
            exact absurd hrd (DPTNHom.not_isRD_transfer _ _ _ _ _ _)
        · first | exact hrun hexDartDE hDE | exact hrun hexDartDF hDF
        · exact absurd hrd (DPTNHom.not_isRD_alight _ _ _)
  have hfeas : IsDPTNFeasible inst x (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ true) := by
    rw [isDPTNFeasible_def]
    refine ⟨fun k q ↦ by dsimp [x]; split_ifs <;> norm_num, fun _ ↦ le_rfl,
      fun k ↦ by simp [x, inst, hmem k], ?_, hex_linePlanFeasible_one line σ hσ hcard⟩
    rw [isDPTNCapacity_def]; intro a hrd
    by_cases hex : ∃ k : HexOD, a ∈ (q₀ k).1.arrows
    · obtain ⟨k₀, hk₀⟩ := hex; obtain ⟨ℓ₀, hℓ₀⟩ := hne_arr k₀ a hrd hk₀
      calc _ ≤ ∑ _k : HexOD, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              simp only [x, Finset.sum_ite_eq']; split_ifs <;> norm_num
        _ = 4 := by
            have h : (Finset.univ : Finset HexOD) = {.AE, .AF, .BE, .BF} := rfl; rw [h]; norm_num
        _ ≤ ∑ ℓ ∈ dptnLines inst a.2.2, inst.lineCap ℓ * ((1 : ℕ) : ℝ) := by
            simpa [inst] using Finset.single_le_sum (f := fun ℓ ↦ inst.lineCap ℓ * ((1 : ℕ) : ℝ))
              (fun ℓ _ ↦ mul_nonneg (inst.lineCap_nonneg ℓ) (Nat.cast_nonneg _)) hℓ₀
    · simp only [not_exists] at hex
      calc _ = (0 : ℝ) := Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun q hq ↦ by
              simp only [Finset.mem_filter] at hq; dsimp [x]; split_ifs with heq
              · exact absurd (heq ▸ hq.2) (hex k)
              · rfl
        _ ≤ _ := Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (inst.lineCap_nonneg ℓ) (Nat.cast_nonneg _)
  refine (dptnOptVal_le_of_feasible inst hfeas).trans_eq ?_
  rw [dptnObj_def]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (q₀ k)]
  · simp only [x, ↓reduceIte, mul_one, dptnRouteTime_def]
    cases k <;> (simp only [inst, q₀, hexDPTNRoute, hexDPTNWalk, hexDPTNWalkCore,
      TauCeti.walkCost_cons, TauCeti.walkCost_nil, dptnArcTime_board, dptnArcTime_alight,
      hexDPTNRun_time, hexDPTNMove_time]; ring)
  · intro q _ hne; simp [x, hne]
  · intro hnot; exact absurd (hmem k) hnot

/-! ### Example 1 (`DPTN` weaker than `PTN-DC`, `fig:dptn-ex1`) -/

/-- Two candidate lines in Example 1: `l1 = A→C→D→E`, `l2 = B→C→D→F`. -/
inductive Ex1Line : Type where | l1 | l2 deriving DecidableEq
instance instFintypeEx1Line : Fintype Ex1Line := ⟨{.l1, .l2}, fun ℓ ↦ by cases ℓ <;> simp⟩

/-- Candidate line pool for Example 1 (`l1 = A→C→D→E`, `l2 = B→C→D→F`). -/
def ex1Line : Ex1Line → DirectedLine hexPTN
  | .l1 => ⟨.A, .E, ⟨hexWalkAE, by rw [SimpleGraph.Walk.isPath_def]; simp [hexWalkAE, hexWalkCE]⟩,
      by decide⟩
  | .l2 => ⟨.B, .F, ⟨hexWalkBF, by rw [SimpleGraph.Walk.isPath_def]; simp [hexWalkBF, hexWalkCF]⟩,
      by decide⟩

/-- Complete `LinePlanningInstance` for Example 1 on `hexPTN` and `{AE, AF, BE, BF}`. -/
abbrev ex1Instance (σ : ℝ) (hσ : 0 < σ) : LinePlanningInstance HexStation Ex1Line HexOD :=
  hexInstance ex1Line σ hσ

private lemma ex1_darts_mem :
    hexDartAC ∈ (ex1Line .l1).darts ∧ hexDartCD ∈ (ex1Line .l1).darts ∧
    hexDartDE ∈ (ex1Line .l1).darts ∧ hexDartBC ∈ (ex1Line .l2).darts ∧
    hexDartCD ∈ (ex1Line .l2).darts ∧ hexDartDF ∈ (ex1Line .l2).darts := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ex1Line, hexWalkAE, hexWalkCE, hexWalkBF, hexWalkCF,
      DirectedLine.darts_def, DirectedLine.walk_def]

private lemma ex1_dart_ne :
    (∀ d ∈ (ex1Line .l1).darts, d.edge ≠ hexEdgeBC.1 ∧ d.edge ≠ hexEdgeDF.1) ∧
    (∀ d ∈ (ex1Line .l2).darts, d.edge ≠ hexEdgeAC.1 ∧ d.edge ≠ hexEdgeDE.1) := by
  constructor <;>
    · intro d hd
      simp only [ex1Line, hexWalkAE, hexWalkCE, hexWalkBF, hexWalkCF, DirectedLine.darts_def,
        DirectedLine.walk_def, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp

private lemma ex1_dwell_sets (σ : ℝ) (hσ : 0 < σ) :
    dptnLines (ex1Instance σ hσ) (hexDwellAC ex1Line σ hσ) = {.l1} ∧
    dptnLines (ex1Instance σ hσ) (hexDwellBC ex1Line σ hσ) = {.l2} ∧
    dptnLines (ex1Instance σ hσ) (hexDwellDE ex1Line σ hσ) = {.l1} ∧
    dptnLines (ex1Instance σ hσ) (hexDwellDF ex1Line σ hσ) = {.l2} := by
  have hd := ex1_darts_mem; have hne := ex1_dart_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ℓ; rw [mem_dptnLines_dwell_iff]; cases ℓ with
    | l1 => exact iff_of_true ⟨hexDartAC, hexDartCD, ⟨hd.1, hd.2.1, rfl, rfl⟩, rfl, rfl⟩ (by simp)
    | l2 => exact iff_of_false (fun ⟨_, _, hc, he1, _⟩ ↦ (hne.2 _ hc.1).1 he1) (by simp)
  · ext ℓ; rw [mem_dptnLines_dwell_iff]; cases ℓ with
    | l1 => exact iff_of_false (fun ⟨_, _, hc, he1, _⟩ ↦ (hne.1 _ hc.1).1 he1) (by simp)
    | l2 => exact iff_of_true ⟨hexDartBC, hexDartCD,
        ⟨hd.2.2.2.1, hd.2.2.2.2.1, rfl, rfl⟩, rfl, rfl⟩ (by simp)
  · ext ℓ; rw [mem_dptnLines_dwell_iff]; cases ℓ with
    | l1 => exact iff_of_true ⟨hexDartCD, hexDartDE,
        ⟨hd.2.1, hd.2.2.1, rfl, rfl⟩, rfl, rfl⟩ (by simp)
    | l2 => exact iff_of_false (fun ⟨_, _, hc, _, he2⟩ ↦ (hne.2 _ hc.2.1).2 he2) (by simp)
  · ext ℓ; rw [mem_dptnLines_dwell_iff]; cases ℓ with
    | l1 => exact iff_of_false (fun ⟨_, _, hc, _, he2⟩ ↦ (hne.1 _ hc.2.1).2 he2) (by simp)
    | l2 => exact iff_of_true ⟨hexDartCD, hexDartDF,
        ⟨hd.2.2.2.2.1, hd.2.2.2.2.2, rfl, rfl⟩, rfl, rfl⟩ (by simp)

/-- Exact dwelling-arc line counts in Example 1: all four dwelling arcs at `C` and `D` are
supported by exactly one line. -/
theorem ex1_dwell_card_eq_one (σ : ℝ) (hσ : 0 < σ) :
    (dptnLines (ex1Instance σ hσ) (DPTNHom.dwell (inst := ex1Instance σ hσ) .C hexEdgeAC hexEdgeCD
      (Sym2.mem_mk_right HexStation.A HexStation.C)
      (Sym2.mem_mk_left HexStation.C HexStation.D) hexEdge_ne_AC_CD)).card = 1 ∧
    (dptnLines (ex1Instance σ hσ) (DPTNHom.dwell (inst := ex1Instance σ hσ) .C hexEdgeBC hexEdgeCD
      (Sym2.mem_mk_right HexStation.B HexStation.C)
      (Sym2.mem_mk_left HexStation.C HexStation.D) hexEdge_ne_BC_CD)).card = 1 ∧
    (dptnLines (ex1Instance σ hσ) (DPTNHom.dwell (inst := ex1Instance σ hσ) .D hexEdgeCD hexEdgeDE
      (Sym2.mem_mk_right HexStation.C HexStation.D)
      (Sym2.mem_mk_left HexStation.D HexStation.E) hexEdge_ne_CD_DE)).card = 1 ∧
    (dptnLines (ex1Instance σ hσ) (DPTNHom.dwell (inst := ex1Instance σ hσ) .D hexEdgeCD hexEdgeDF
      (Sym2.mem_mk_right HexStation.C HexStation.D)
      (Sym2.mem_mk_left HexStation.D HexStation.F) hexEdge_ne_CD_DF)).card = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := ex1_dwell_sets σ hσ; simp [h1, h2, h3, h4]

/-- Optimal `DPTN` objective value of Example 1 is `0` (all four OD pairs travel without
transfer arcs through the activated dwelling arcs at `C` and `D`). -/
theorem ex1_dptnOptVal_eq_zero (σ : ℝ) (hσ : 0 < σ) : dptnOptVal (ex1Instance σ hσ) = 0 := by
  refine le_antisymm ?_ (dptnOptVal_nonneg _)
  obtain ⟨hd1, hd2, hd3, hd4⟩ := ex1_dwell_sets σ hσ; have hm := ex1_darts_mem
  have hle := hex_dptn_le_of_routes ex1Line σ hσ (by decide) (fun _ ↦ .dwell) (fun _ ↦ .dwell)
    ⟨.l1, hm.1⟩ ⟨.l2, hm.2.2.2.1⟩ ⟨.l1, hm.2.1⟩ ⟨.l1, hm.2.2.1⟩ ⟨.l2, hm.2.2.2.2.2⟩
    (fun k _ ↦ by
      cases k <;> [exact hd1.symm ▸ (by simp); exact hd1.symm ▸ (by simp);
        exact hd2.symm ▸ (by simp); exact hd2.symm ▸ (by simp)])
    (fun k _ ↦ by
      cases k <;> [exact hd3.symm ▸ (by simp); exact hd4.symm ▸ (by simp);
        exact hd3.symm ▸ (by simp); exact hd4.symm ▸ (by simp)])
  simpa using hle

private lemma ex1_not_direct (σ : ℝ) (hσ : 0 < σ) :
    ¬ IsDirectRoute (ex1Instance σ hσ) (hexRoute ex1Line σ hσ .AF) ∧
    ¬ IsDirectRoute (ex1Instance σ hσ) (hexRoute ex1Line σ hσ .BE) := by
  constructor <;>
    · rw [isDirectRoute_def]; rintro ⟨ℓ, hℓ⟩
      rw [supportsDirectRoute_iff, SimpleGraph.Walk.isSubwalk_iff_support_isInfix] at hℓ
      cases ℓ <;> simp only [ex1Line, hexRoute, hexWalkAE, hexWalkAF, hexWalkBE, hexWalkBF,
        hexWalkCE, hexWalkCF, DirectedLine.walk_def, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil] at hℓ <;> exact absurd hℓ (by decide)

private def ex1CGNWalk (σ : ℝ) (hσ : 0 < σ) :
    ∀ k : HexOD, TauCeti.ArrowWalk (CGNHom (ex1Instance σ hσ))
      (.station (hexOrigin k)) (.station (hexDest k))
  | .AE => hexRide3 ex1Line σ hσ .l1 (show hexPTN.Adj .A .C from trivial)
      (show hexPTN.Adj .C .D from trivial) (show hexPTN.Adj .D .E from trivial)
      ex1_darts_mem.1 ex1_darts_mem.2.1 ex1_darts_mem.2.2.1
  | .AF => (hexRide1 ex1Line σ hσ .l1 hexDartAC ex1_darts_mem.1).comp
      (hexRide2 ex1Line σ hσ .l2 (show hexPTN.Adj .C .D from trivial)
        (show hexPTN.Adj .D .F from trivial) ex1_darts_mem.2.2.2.2.1 ex1_darts_mem.2.2.2.2.2)
  | .BE => (hexRide1 ex1Line σ hσ .l2 hexDartBC ex1_darts_mem.2.2.2.1).comp
      (hexRide2 ex1Line σ hσ .l1 (show hexPTN.Adj .C .D from trivial)
        (show hexPTN.Adj .D .E from trivial) ex1_darts_mem.2.1 ex1_darts_mem.2.2.1)
  | .BF => hexRide3 ex1Line σ hσ .l2 (show hexPTN.Adj .B .C from trivial)
      (show hexPTN.Adj .C .D from trivial) (show hexPTN.Adj .D .F from trivial)
      ex1_darts_mem.2.2.2.1 ex1_darts_mem.2.2.2.2.1 ex1_darts_mem.2.2.2.2.2

private def ex1CGNRoute (σ : ℝ) (hσ : 0 < σ) (k : HexOD) : CGNRoute (ex1Instance σ hσ) k :=
  ⟨ex1CGNWalk σ hσ k, by
    rw [TauCeti.ArrowWalk.isPath_def]; cases k <;> simp [ex1CGNWalk, hexRide1, hexRide2, hexRide3]⟩

private lemma ex1_cgnOptVal_le (σ : ℝ) (hσ : 0 < σ) : cgnOptVal (ex1Instance σ hσ) ≤ 2 * σ := by
  have hle := hex_cgn_le_of_routes ex1Line σ hσ (by decide) (ex1CGNRoute σ hσ)
  have htime : ∀ k : HexOD, cgnRouteTime (ex1Instance σ hσ) (ex1CGNRoute σ hσ k) =
      match k with | .AE => 0 | .AF => σ | .BE => σ | .BF => 0 := fun k ↦ by
    rw [cgnRouteTime_eq_walkCost_sub (ex1Instance σ hσ) ((ex1Instance σ hσ).origin_ne_dest k)]
    cases k <;> simp only [ex1CGNRoute, ex1CGNWalk, TauCeti.walkCost_comp, walkCost_hexRide1,
      walkCost_hexRide2, walkCost_hexRide3] <;> ring
  refine hle.trans_eq ?_; simp_rw [htime]
  have huniv : (Finset.univ : Finset HexOD) = {.AE, .AF, .BE, .BF} := rfl; rw [huniv]; simp; ring

private lemma ex1_ptnBDCOptVal_ge (σ : ℝ) (hσ : 0 < σ) :
    2 * σ ≤ ptnBDCOptVal (ex1Instance σ hσ) := by
  have hle := hex_ptnBDC_lower_of_not_direct ex1Line σ hσ {.AF, .BE} fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact (ex1_not_direct σ hσ).1
    · exact (ex1_not_direct σ hσ).2
  simpa using hle

/-- Optimal `PTN-BDC` objective value of Example 1 is `2σ`. -/
theorem ex1_ptnBDCOptVal_eq (σ : ℝ) (hσ : 0 < σ) : ptnBDCOptVal (ex1Instance σ hσ) = 2 * σ :=
  le_antisymm ((ptnBDCOptVal_le_ptnFDCOptVal _).trans
    ((ptnFDCOptVal_le_cgnOptVal _).trans (ex1_cgnOptVal_le σ hσ))) (ex1_ptnBDCOptVal_ge σ hσ)

/-- Optimal `PTN-FDC` objective value of Example 1 is `2σ`. -/
theorem ex1_ptnFDCOptVal_eq (σ : ℝ) (hσ : 0 < σ) : ptnFDCOptVal (ex1Instance σ hσ) = 2 * σ :=
  le_antisymm ((ptnFDCOptVal_le_cgnOptVal _).trans (ex1_cgnOptVal_le σ hσ))
    ((ex1_ptnBDCOptVal_ge σ hσ).trans (ptnBDCOptVal_le_ptnFDCOptVal _))

/-- Optimal `CGN` objective value of Example 1 is `2σ`. -/
theorem ex1_cgnOptVal_eq (σ : ℝ) (hσ : 0 < σ) : cgnOptVal (ex1Instance σ hσ) = 2 * σ :=
  le_antisymm (ex1_cgnOptVal_le σ hσ) ((ex1_ptnBDCOptVal_ge σ hσ).trans
    ((ptnBDCOptVal_le_ptnFDCOptVal _).trans (ptnFDCOptVal_le_cgnOptVal _)))

/-- Strict separation `z(DPTN) < z(PTN-BDC)` and `z(DPTN) < z(PTN-FDC)` in Example 1 (`0 < 2σ`). -/
theorem ex1_dptn_lt_ptnDC (σ : ℝ) (hσ : 0 < σ) :
    dptnOptVal (ex1Instance σ hσ) < ptnBDCOptVal (ex1Instance σ hσ) ∧
    dptnOptVal (ex1Instance σ hσ) < ptnFDCOptVal (ex1Instance σ hσ) := by
  rw [ex1_dptnOptVal_eq_zero σ hσ, ex1_ptnBDCOptVal_eq σ hσ, ex1_ptnFDCOptVal_eq σ hσ]
  exact ⟨by linarith, by linarith⟩

/-! ### Example 2 (`PTN-DC` weaker than `DPTN`, `fig:dptn-ex2`) -/

/-- Three candidate lines in Example 2: `l1 = A→C→D→E`, `l2 = B→C`, `l3 = D→F`. -/
inductive Ex2Line : Type where | l1 | l2 | l3 deriving DecidableEq
instance instFintypeEx2Line : Fintype Ex2Line := ⟨{.l1, .l2, .l3}, fun ℓ ↦ by cases ℓ <;> simp⟩

/-- Candidate line pool for Example 2 (`l1 = A→C→D→E`, `l2 = B→C`, `l3 = D→F`). -/
def ex2Line : Ex2Line → DirectedLine hexPTN
  | .l1 => ⟨.A, .E, ⟨hexWalkAE, by rw [SimpleGraph.Walk.isPath_def]; simp [hexWalkAE, hexWalkCE]⟩,
      by decide⟩
  | .l2 => ⟨.B, .C, ⟨hexWalkBC, by rw [SimpleGraph.Walk.isPath_def]; simp [hexWalkBC]⟩, by decide⟩
  | .l3 => ⟨.D, .F, ⟨hexWalkDF, by rw [SimpleGraph.Walk.isPath_def]; simp [hexWalkDF]⟩, by decide⟩

/-- Complete `LinePlanningInstance` for Example 2 on `hexPTN` and `{AE, AF, BE, BF}`. -/
abbrev ex2Instance (σ : ℝ) (hσ : 0 < σ) : LinePlanningInstance HexStation Ex2Line HexOD :=
  hexInstance ex2Line σ hσ

private lemma ex2_darts_mem :
    hexDartAC ∈ (ex2Line .l1).darts ∧ hexDartCD ∈ (ex2Line .l1).darts ∧
    hexDartDE ∈ (ex2Line .l1).darts ∧ hexDartBC ∈ (ex2Line .l2).darts ∧
    hexDartDF ∈ (ex2Line .l3).darts := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ex2Line, hexWalkAE, hexWalkCE, hexWalkBC, hexWalkDF,
      DirectedLine.darts_def, DirectedLine.walk_def]

private lemma ex2_consec_only_l1 {ℓ : Ex2Line} {s : HexStation} {d₁ d₂ : hexPTN.Dart}
    (h : (ex2Line ℓ).ConsecutiveDarts s d₁ d₂) : ℓ = .l1 := by
  have hne := DirectedLine.consecutiveDarts_edge_ne h
  cases ℓ with
  | l1 => rfl
  | l2 | l3 =>
    obtain ⟨h1, h2, _, _⟩ := h
    simp only [ex2Line, hexWalkBC, hexWalkDF, DirectedLine.darts_def, DirectedLine.walk_def,
      SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at h1 h2
    exact absurd (by rw [h1, h2]) hne

private lemma ex2_l1_dart_ne_BC_DF {d : hexPTN.Dart} (hd : d ∈ (ex2Line .l1).darts) :
    d.edge ≠ hexEdgeBC.1 ∧ d.edge ≠ hexEdgeDF.1 := by
  simp only [ex2Line, hexWalkAE, hexWalkCE, DirectedLine.darts_def, DirectedLine.walk_def,
    SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> simp

private lemma ex2_dwell_sets (σ : ℝ) (hσ : 0 < σ) :
    dptnLines (ex2Instance σ hσ) (hexDwellAC ex2Line σ hσ) = {.l1} ∧
    dptnLines (ex2Instance σ hσ) (hexDwellBC ex2Line σ hσ) = ∅ ∧
    dptnLines (ex2Instance σ hσ) (hexDwellDE ex2Line σ hσ) = {.l1} ∧
    dptnLines (ex2Instance σ hσ) (hexDwellDF ex2Line σ hσ) = ∅ := by
  have hd := ex2_darts_mem
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ℓ; rw [mem_dptnLines_dwell_iff]; cases ℓ with
    | l1 => exact iff_of_true ⟨hexDartAC, hexDartCD, ⟨hd.1, hd.2.1, rfl, rfl⟩, rfl, rfl⟩ (by simp)
    | l2 | l3 =>
      exact iff_of_false (fun ⟨_, _, hc, _, _⟩ ↦ by cases ex2_consec_only_l1 hc) (by simp)
  · ext ℓ; rw [mem_dptnLines_dwell_iff]; simp only [Finset.notMem_empty, iff_false]
    rintro ⟨_, _, hc, he1, _⟩
    have hℓ := ex2_consec_only_l1 hc; subst hℓ; exact (ex2_l1_dart_ne_BC_DF hc.1).1 he1
  · ext ℓ; rw [mem_dptnLines_dwell_iff]; cases ℓ with
    | l1 => exact iff_of_true ⟨hexDartCD, hexDartDE,
        ⟨hd.2.1, hd.2.2.1, rfl, rfl⟩, rfl, rfl⟩ (by simp)
    | l2 | l3 =>
      exact iff_of_false (fun ⟨_, _, hc, _, _⟩ ↦ by cases ex2_consec_only_l1 hc) (by simp)
  · ext ℓ; rw [mem_dptnLines_dwell_iff]; simp only [Finset.notMem_empty, iff_false]
    rintro ⟨_, _, hc, _, he2⟩
    have hℓ := ex2_consec_only_l1 hc; subst hℓ; exact (ex2_l1_dart_ne_BC_DF hc.2.1).2 he2

/-- Exact dwelling-arc line counts in Example 2: `(C, AC→CD)` and `(D, CD→DE)` carry `1` line
while `(C, BC→CD)` and `(D, CD→DF)` carry `0` lines. -/
theorem ex2_dwell_cards (σ : ℝ) (hσ : 0 < σ) :
    (dptnLines (ex2Instance σ hσ) (DPTNHom.dwell (inst := ex2Instance σ hσ) .C hexEdgeAC hexEdgeCD
      (Sym2.mem_mk_right HexStation.A HexStation.C)
      (Sym2.mem_mk_left HexStation.C HexStation.D) hexEdge_ne_AC_CD)).card = 1 ∧
    (dptnLines (ex2Instance σ hσ) (DPTNHom.dwell (inst := ex2Instance σ hσ) .C hexEdgeBC hexEdgeCD
      (Sym2.mem_mk_right HexStation.B HexStation.C)
      (Sym2.mem_mk_left HexStation.C HexStation.D) hexEdge_ne_BC_CD)).card = 0 ∧
    (dptnLines (ex2Instance σ hσ) (DPTNHom.dwell (inst := ex2Instance σ hσ) .D hexEdgeCD hexEdgeDE
      (Sym2.mem_mk_right HexStation.C HexStation.D)
      (Sym2.mem_mk_left HexStation.D HexStation.E) hexEdge_ne_CD_DE)).card = 1 ∧
    (dptnLines (ex2Instance σ hσ) (DPTNHom.dwell (inst := ex2Instance σ hσ) .D hexEdgeCD hexEdgeDF
      (Sym2.mem_mk_right HexStation.C HexStation.D)
      (Sym2.mem_mk_left HexStation.D HexStation.F) hexEdge_ne_CD_DF)).card = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := ex2_dwell_sets σ hσ; simp [h1, h2, h3, h4]

private lemma ex2_not_direct (σ : ℝ) (hσ : 0 < σ) :
    ¬ IsDirectRoute (ex2Instance σ hσ) (hexRoute ex2Line σ hσ .AF) ∧
    ¬ IsDirectRoute (ex2Instance σ hσ) (hexRoute ex2Line σ hσ .BE) ∧
    ¬ IsDirectRoute (ex2Instance σ hσ) (hexRoute ex2Line σ hσ .BF) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [isDirectRoute_def]; rintro ⟨ℓ, hℓ⟩
      rw [supportsDirectRoute_iff, SimpleGraph.Walk.isSubwalk_iff_support_isInfix] at hℓ
      cases ℓ <;> simp only [ex2Line, hexRoute, hexWalkAE, hexWalkAF, hexWalkBE, hexWalkBF,
        hexWalkCE, hexWalkCF, hexWalkBC, hexWalkDF, DirectedLine.walk_def,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hℓ <;>
        exact absurd hℓ (by decide)

private lemma ex2_ptnBDCOptVal_ge (σ : ℝ) (hσ : 0 < σ) :
    3 * σ ≤ ptnBDCOptVal (ex2Instance σ hσ) := by
  have hnd := ex2_not_direct σ hσ
  have hle := hex_ptnBDC_lower_of_not_direct ex2Line σ hσ {.AF, .BE, .BF} fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact hnd.1
    · exact hnd.2.1
    · exact hnd.2.2
  simpa using hle

private lemma ex2_ptnFDCOptVal_le (σ : ℝ) (hσ : 0 < σ) :
    ptnFDCOptVal (ex2Instance σ hσ) ≤ 3 * σ := by
  classical
  let inst := ex2Instance σ hσ
  let x0 : ∀ k : HexOD, PTNRoute inst k → ℝ := fun k _ ↦ match k with | .AE => 1 | _ => 0
  let x1 : ∀ k : HexOD, PTNRoute inst k → ℝ := fun k _ ↦ match k with | .AE => 0 | _ => 1
  let w : ∀ k : HexOD, PTNRoute inst k → Ex2Line → ℝ := fun k _ ℓ ↦
    match k, ℓ with | .AE, .l1 => 1 | _, _ => 0
  have hnd := ex2_not_direct σ hσ
  have hdirAE : directSupportingLines inst (hexRoute ex2Line σ hσ .AE) = {.l1} := by
    ext ℓ; rw [mem_directSupportingLines_iff, supportsDirectRoute_iff,
      SimpleGraph.Walk.isSubwalk_iff_support_isInfix]
    cases ℓ <;> simp only [inst, ex2Line, hexRoute, hexWalkAE, hexWalkCE, hexWalkBC, hexWalkDF,
      DirectedLine.walk_def, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      Finset.mem_singleton] <;> decide
  have hAE_dir : ptnDirectRouteFinset inst .AE = {hexRoute ex2Line σ hσ .AE} :=
    ptnDirectRouteFinset_singleton inst _ (hexRoute_eq ex2Line σ hσ)
      ((isDirectRoute_iff_nonempty inst _).mpr (hdirAE.symm ▸ by simp))
  have hemp : ∀ k, k ≠ .AE → ptnDirectRouteFinset inst k = ∅ := fun k hk ↦
    ptnDirectRouteFinset_empty inst fun r ↦ by
      rw [hexRoute_eq ex2Line σ hσ r]
      cases k with
      | AE => exact absurd rfl hk
      | AF => exact hnd.1
      | BE => exact hnd.2.1
      | BF => exact hnd.2.2
  have huniv : (Finset.univ : Finset HexOD) = {.AE, .AF, .BE, .BF} := rfl
  have hreal : IsDirectRealizable inst x0 (fun _ ↦ 1) := by
    rw [isDirectRealizable_def]
    refine ⟨w, fun k _ ℓ ↦ by cases k <;> cases ℓ <;> norm_num [w], fun k r hr ↦ ?_,
      fun ℓ c _ ↦ ?_⟩
    · by_cases hk : k = .AE
      · subst hk; rw [hexRoute_eq ex2Line σ hσ r, hdirAE]; simp [w, x0]
      · rw [hemp k hk] at hr; simp at hr
    · rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        or_self, reduceCtorEq, not_false_eq_true, hAE_dir, hemp .AF (by decide),
        hemp .BE (by decide), hemp .BF (by decide), Finset.filter_empty, Finset.sum_empty,
        add_zero, Finset.filter_singleton]
      cases ℓ <;> split_ifs <;> simp [w, inst]
  have hcap : ∀ c : inst.ptn.edgeSet,
      ∑ k : HexOD, ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
          x0 k r +
      ∑ k : HexOD, ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
          x1 k r ≤ ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * ((1 : ℕ) : ℝ) := fun c ↦ by
    have hne : (inst.linesOnEdge c).Nonempty := by
      rcases hexEdge_eq c with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.l1, (inst.mem_linesOnEdge_iff _ _).mpr
          (DirectedLine.usesEdge_of_mem_darts ex2_darts_mem.1)⟩
      · exact ⟨.l2, (inst.mem_linesOnEdge_iff _ _).mpr
          (DirectedLine.usesEdge_of_mem_darts ex2_darts_mem.2.2.2.1)⟩
      · exact ⟨.l1, (inst.mem_linesOnEdge_iff _ _).mpr
          (DirectedLine.usesEdge_of_mem_darts ex2_darts_mem.2.1)⟩
      · exact ⟨.l1, (inst.mem_linesOnEdge_iff _ _).mpr
          (DirectedLine.usesEdge_of_mem_darts ex2_darts_mem.2.2.1)⟩
      · exact ⟨.l3, (inst.mem_linesOnEdge_iff _ _).mpr
          (DirectedLine.usesEdge_of_mem_darts ex2_darts_mem.2.2.2.2)⟩
    obtain ⟨ℓ₀, hℓ₀⟩ := hne
    calc _ ≤ (4 : ℝ) := by
          rw [huniv]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
            Finset.sum_singleton, or_self, reduceCtorEq, not_false_eq_true, hAE_dir,
            hemp .AF (by decide), hemp .BE (by decide), hemp .BF (by decide),
            ptnRouteFinset_singleton inst _ (hexRoute_eq ex2Line σ hσ), Finset.filter_empty,
            Finset.sum_empty, Finset.filter_singleton, x0, x1]
          split_ifs <;> norm_num
      _ ≤ _ := by
          simpa [inst] using Finset.single_le_sum (f := fun ℓ ↦ inst.lineCap ℓ * ((1 : ℕ) : ℝ))
            (fun ℓ _ ↦ mul_nonneg (inst.lineCap_nonneg ℓ) (Nat.cast_nonneg _)) hℓ₀
  have hfdc : IsPTNFDCFeasible inst x0 x1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ true) :=
    ⟨⟨fun k _ ↦ by cases k <;> norm_num [x0], fun k _ ↦ by cases k <;> norm_num [x1],
      fun _ ↦ le_rfl, fun k ↦ by
        rw [ptnRouteFinset_singleton inst _ (hexRoute_eq ex2Line σ hσ)]
        cases k <;> simp [inst, hAE_dir, hemp .AF (by decide), hemp .BE (by decide),
          hemp .BF (by decide), x0, x1],
      hreal.basicDirectCapacity inst hcap,
      hex_linePlanFeasible_one ex2Line σ hσ (by decide)⟩, hreal⟩
  refine (ptnFDCOptVal_le_of_feasible inst hfdc).trans_eq ?_
  rw [ptnDCObj_def, huniv]
  simp only [fun k r ↦ ptnPathTime_zero inst (fun _ ↦ rfl) (r := r), zero_mul, add_zero,
    Finset.sum_const_zero, zero_add, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, or_self, reduceCtorEq, not_false_eq_true,
    ptnRouteFinset_singleton inst _ (hexRoute_eq ex2Line σ hσ), x1, mul_zero, mul_one]; ring

/-- Optimal `PTN-BDC` objective value of Example 2 is `3σ`. -/
theorem ex2_ptnBDCOptVal_eq (σ : ℝ) (hσ : 0 < σ) : ptnBDCOptVal (ex2Instance σ hσ) = 3 * σ :=
  le_antisymm ((ptnBDCOptVal_le_ptnFDCOptVal _).trans (ex2_ptnFDCOptVal_le σ hσ))
    (ex2_ptnBDCOptVal_ge σ hσ)

/-- Optimal `PTN-FDC` objective value of Example 2 is `3σ`. -/
theorem ex2_ptnFDCOptVal_eq (σ : ℝ) (hσ : 0 < σ) : ptnFDCOptVal (ex2Instance σ hσ) = 3 * σ :=
  le_antisymm (ex2_ptnFDCOptVal_le σ hσ)
    ((ex2_ptnBDCOptVal_ge σ hσ).trans (ptnBDCOptVal_le_ptnFDCOptVal _))

/-! #### Potential-telescoping exact values for `DPTN` and `CGN` in Example 2 (`4σ`) -/

private noncomputable def ex2DPTNPot (σ : ℝ) (hσ : 0 < σ) : DPTNVertex (ex2Instance σ hσ) → ℝ
  | .od .B => 0 | .od .F => 2 * σ | .od _ => σ
  | .trv _ c _ _ => if c = hexEdgeBC then 0 else if c = hexEdgeDF then 2 * σ else σ

private lemma ex2DPTNPot_edge_le (σ : ℝ) (hσ : 0 < σ)
    {u v : DPTNVertex (ex2Instance σ hσ)} (e : DPTNHom (ex2Instance σ hσ) u v)
    (hu : ∀ s, u = .od s → s ≠ .C ∧ s ≠ .D) (hv : ∀ s, v = .od s → s ≠ .C ∧ s ≠ .D)
    (hne : DPTNHom.isRD e → (dptnLines (ex2Instance σ hσ) e).Nonempty) :
    ex2DPTNPot σ hσ v - ex2DPTNPot σ hσ u ≤ dptnArcTime (ex2Instance σ hσ) e := by
  have hne_edges : hexEdgeAC ≠ hexEdgeBC ∧ hexEdgeAC ≠ hexEdgeDF ∧ hexEdgeDE ≠ hexEdgeBC ∧
      hexEdgeDE ≠ hexEdgeDF ∧ hexEdgeDF ≠ hexEdgeBC := by decide
  cases u with
  | od s => cases v with
    | od _ => exact PEmpty.elim e
    | trv s' c' hc' k' => cases k' with
      | arr => exact PEmpty.elim e
      | dep =>
        rcases e with ⟨rfl⟩
        change ex2DPTNPot σ hσ (.trv s c' hc' .dep) - ex2DPTNPot σ hσ (.od s) ≤
          dptnArcTime (ex2Instance σ hσ) (DPTNHom.board s c' hc')
        rw [dptnArcTime_board]; have hCD := hu s rfl
        rcases hexEdge_eq c' with rfl | rfl | rfl | rfl | rfl <;> cases s <;>
          simp [ex2DPTNPot, hne_edges.1, hne_edges.2.1, hne_edges.2.2.1, hne_edges.2.2.2.1,
            hne_edges.2.2.2.2] at hc' hCD ⊢
  | trv s c hc k => cases k with
    | dep => cases v with
      | od _ => exact PEmpty.elim e
      | trv s' c' hc' k' => cases k' with
        | dep => exact PEmpty.elim e
        | arr =>
          rcases e with ⟨⟨rfl, _, _⟩⟩
          simp only [ex2DPTNPot, sub_self]; exact dptnArcTime_nonneg _ _
    | arr => cases v with
      | od s' =>
        rcases e with ⟨rfl⟩
        change ex2DPTNPot σ hσ (.od s) - ex2DPTNPot σ hσ (.trv s c hc .arr) ≤
          dptnArcTime (ex2Instance σ hσ) (DPTNHom.alight s c hc)
        rw [dptnArcTime_alight]; have hCD := hv s rfl
        rcases hexEdge_eq c with rfl | rfl | rfl | rfl | rfl <;> cases s <;>
          simp [ex2DPTNPot, hne_edges.1, hne_edges.2.1, hne_edges.2.2.1, hne_edges.2.2.2.1,
            hne_edges.2.2.2.2] at hc hCD ⊢
      | trv s' c' hc' k' => cases k' with
        | arr => exact PEmpty.elim e
        | dep =>
          rcases e with ⟨⟨rfl, hne_c⟩, mk⟩
          cases mk with
          | transfer =>
            change ex2DPTNPot σ hσ (.trv s c' hc' .dep) - ex2DPTNPot σ hσ (.trv s c hc .arr) ≤
              dptnArcTime (ex2Instance σ hσ) (DPTNHom.transfer s c c' hc hc' hne_c)
            rw [dptnArcTime_transfer]; dsimp [ex2DPTNPot]
            by_cases h1 : c = hexEdgeBC <;> by_cases h2 : c' = hexEdgeDF
            · subst h1; subst h2; cases s <;> simp at hc hc'
            all_goals split_ifs <;> linarith
          | dwell =>
            obtain ⟨ℓ, hℓ⟩ := hne (DPTNHom.isRD_dwell s c c' hc hc' hne_c)
            change ℓ ∈ dptnLines (ex2Instance σ hσ)
              (DPTNHom.dwell (inst := ex2Instance σ hσ) s c c' hc hc' hne_c) at hℓ
            change ex2DPTNPot σ hσ (.trv s c' hc' .dep) - ex2DPTNPot σ hσ (.trv s c hc .arr) ≤
              dptnArcTime (ex2Instance σ hσ) (DPTNHom.dwell s c c' hc hc' hne_c)
            rw [dptnArcTime_dwell]; rw [mem_dptnLines_dwell_iff] at hℓ
            obtain ⟨d₁, d₂, hc_consec, he1, he2⟩ := hℓ
            have hℓ1 := ex2_consec_only_l1 hc_consec; subst hℓ1
            have h1 := ex2_l1_dart_ne_BC_DF hc_consec.1
            have h2 := ex2_l1_dart_ne_BC_DF hc_consec.2.1
            simp [ex2DPTNPot,
              show c ≠ hexEdgeBC from fun h ↦ h1.1 (he1.trans (congrArg Subtype.val h)),
              show c ≠ hexEdgeDF from fun h ↦ h1.2 (he1.trans (congrArg Subtype.val h)),
              show c' ≠ hexEdgeBC from fun h ↦ h2.1 (he2.trans (congrArg Subtype.val h)),
              show c' ≠ hexEdgeDF from fun h ↦ h2.2 (he2.trans (congrArg Subtype.val h))]

/-- Optimal `DPTN` objective value of Example 2 is `4σ`. -/
theorem ex2_dptnOptVal_eq (σ : ℝ) (hσ : 0 < σ) : dptnOptVal (ex2Instance σ hσ) = 4 * σ := by
  have huniv : (Finset.univ : Finset HexOD) = {.AE, .AF, .BE, .BF} := rfl
  have hod : ∀ k : HexOD,
      hexOrigin k ≠ .C ∧ hexOrigin k ≠ .D ∧ hexDest k ≠ .C ∧ hexDest k ≠ .D := by decide
  refine le_antisymm ?_ ?_
  · obtain ⟨hd1, _, hd3, _⟩ := ex2_dwell_sets σ hσ; have hm := ex2_darts_mem
    let m₁ : HexOD → DPTNMoveKind := fun k ↦ match k with | .AE | .AF => .dwell | _ => .transfer
    let m₂ : HexOD → DPTNMoveKind := fun k ↦ match k with | .AE | .BE => .dwell | _ => .transfer
    have hle := hex_dptn_le_of_routes ex2Line σ hσ (by decide) m₁ m₂
      ⟨.l1, hm.1⟩ ⟨.l2, hm.2.2.2.1⟩ ⟨.l1, hm.2.1⟩ ⟨.l1, hm.2.2.1⟩ ⟨.l3, hm.2.2.2.2⟩
      (fun k hk ↦ by cases k <;> simp [m₁] at hk; all_goals exact hd1.symm ▸ (by simp))
      (fun k hk ↦ by cases k <;> simp [m₂] at hk; all_goals exact hd3.symm ▸ (by simp))
    refine hle.trans_eq ?_; rw [huniv]; simp [m₁, m₂]; ring
  · refine le_csInf ⟨_, _, _, _, _, isDPTNFeasible_zero _, rfl⟩ ?_
    rintro obj ⟨x, u, y, z, hfeas, rfl⟩
    have hcap := hfeas.2.2.2.1; rw [isDPTNCapacity_def] at hcap
    let lb : HexOD → ℝ := fun k ↦
      ex2DPTNPot σ hσ (.od (hexDest k)) - ex2DPTNPot σ hσ (.od (hexOrigin k))
    have hsum := sum_lower_of_route_lb (dptnRouteFinset (ex2Instance σ hσ))
      (fun _ ↦ dptnRouteTime (ex2Instance σ hσ)) lb (ex2Instance σ hσ).penalty
      (ex2Instance σ hσ).demand x u hfeas.2.1 hfeas.2.2.1
      (fun k ↦ by cases k <;> dsimp [lb, ex2DPTNPot] <;> linarith)
      (fun k ↦ by cases k <;> dsimp [lb, ex2DPTNPot] <;> linarith)
      (fun k q hq ↦ by
        rcases eq_or_lt_of_le (hfeas.1 k q) with hx0 | hxpos
        · rw [← hx0, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right ?_ hxpos.le
          rw [dptnRouteTime_def]
          refine potential_le_walkCost _ (ex2DPTNPot σ hσ) q.1 fun a ha ↦ ?_
          have hqr := (mem_dptnRouteFinset_iff (ex2Instance σ hσ)).mp hq
          have hv := mem_vertices_of_mem_arrows q.1 ha
          refine ex2DPTNPot_edge_le σ hσ a.2.2
            (fun s hs ↦ by
              rcases dptn_od_mem_vertices_eq hqr (hs ▸ hv.1) with rfl | rfl
              · exact ⟨(hod k).1, (hod k).2.1⟩
              · exact ⟨(hod k).2.2.1, (hod k).2.2.2⟩)
            (fun s hs ↦ by
              rcases dptn_od_mem_vertices_eq hqr (hs ▸ hv.2) with rfl | rfl
              · exact ⟨(hod k).1, (hod k).2.1⟩
              · exact ⟨(hod k).2.2.1, (hod k).2.2.2⟩)
            (fun hrd ↦ by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hc := hcap a hrd; rw [hemp, Finset.sum_empty] at hc
              have h1 : x k q ≤ ∑ q' ∈ (dptnRouteFinset (ex2Instance σ hσ) k).filter
                  (fun q' ↦ a ∈ q'.1.arrows), x k q' :=
                Finset.single_le_sum (f := x k) (fun q' _ ↦ hfeas.1 k q')
                  (by simp only [Finset.mem_filter]; exact ⟨hq, ha⟩)
              have h2 : ∑ q' ∈ (dptnRouteFinset (ex2Instance σ hσ) k).filter
                  (fun q' ↦ a ∈ q'.1.arrows), x k q' ≤
                  ∑ k' : HexOD, ∑ q' ∈ (dptnRouteFinset (ex2Instance σ hσ) k').filter
                    (fun q' ↦ a ∈ q'.1.arrows), x k' q' :=
                Finset.single_le_sum
                  (f := fun k' ↦ ∑ q' ∈ (dptnRouteFinset (ex2Instance σ hσ) k').filter
                    (fun q' ↦ a ∈ q'.1.arrows), x k' q')
                  (fun k' _ ↦ Finset.sum_nonneg fun q' _ ↦ hfeas.1 k' q')
                  (Finset.mem_univ k)
              have hc' : ∑ k' : HexOD, ∑ q' ∈ (dptnRouteFinset (ex2Instance σ hσ) k').filter
                  (fun q' ↦ a ∈ q'.1.arrows), x k' q' ≤ 0 := by convert hc
              have h0 : x k q ≤ 0 := (h1.trans h2).trans hc'
              linarith))
    rw [← dptnObj_def] at hsum
    have hval : ∑ k : HexOD, lb k * (ex2Instance σ hσ).demand k = 4 * σ := by
      rw [huniv]; simp [lb, ex2DPTNPot]; ring
    linarith

private noncomputable def ex2CGNPot (σ : ℝ) (hσ : 0 < σ) : CGNVertex (ex2Instance σ hσ) → ℝ
  | .station .B => 0 | .station .A => σ | .station .C => σ
  | .station .D => 2 * σ | .station .E => 2 * σ | .station .F => 3 * σ
  | .travel .l2 _ _ => σ / 2 | .travel .l1 _ _ => 3 * σ / 2 | .travel .l3 _ _ => 5 * σ / 2

private lemma ex2CGNPot_edge_le (σ : ℝ) (hσ : 0 < σ)
    {u v : CGNVertex (ex2Instance σ hσ)} (e : CGNHom (ex2Instance σ hσ) u v) :
    ex2CGNPot σ hσ v - ex2CGNPot σ hσ u ≤ cgnArcTime (ex2Instance σ hσ) e := by
  cases u with
  | station s => cases v with
    | station _ => exact PEmpty.elim e
    | travel ℓ s' hs' =>
      rcases e with ⟨rfl⟩
      change ex2CGNPot σ hσ (.travel ℓ s hs') - ex2CGNPot σ hσ (.station s) ≤
        cgnArcTime (ex2Instance σ hσ) (CGNHom.board ℓ s hs')
      rw [cgnArcTime_board]
      cases ℓ <;> simp [ex2Line, hexWalkAE, hexWalkCE, hexWalkBC, hexWalkDF,
        DirectedLine.support_def, DirectedLine.walk_def] at hs' <;>
        cases s <;> simp at hs' <;> dsimp [ex2CGNPot] <;> linarith
  | travel ℓ s hs => cases v with
    | station s' =>
      rcases e with ⟨rfl⟩
      change ex2CGNPot σ hσ (.station s) - ex2CGNPot σ hσ (.travel ℓ s hs) ≤
        cgnArcTime (ex2Instance σ hσ) (CGNHom.alight ℓ s hs)
      rw [cgnArcTime_alight]
      cases ℓ <;> simp [ex2Line, hexWalkAE, hexWalkCE, hexWalkBC, hexWalkDF,
        DirectedLine.support_def, DirectedLine.walk_def] at hs <;>
        cases s <;> simp at hs <;> dsimp [ex2CGNPot] <;> linarith
    | travel ℓ' s' hs' =>
      rcases e with ⟨⟨rfl, d, hd, rfl, rfl⟩⟩
      cases ℓ <;> simp only [ex2CGNPot, sub_self] <;> exact cgnArcTime_nonneg _ _

private def ex2CGNWalk (σ : ℝ) (hσ : 0 < σ) :
    ∀ k : HexOD, TauCeti.ArrowWalk (CGNHom (ex2Instance σ hσ))
      (.station (hexOrigin k)) (.station (hexDest k))
  | .AE => hexRide3 ex2Line σ hσ .l1 (show hexPTN.Adj .A .C from trivial)
      (show hexPTN.Adj .C .D from trivial) (show hexPTN.Adj .D .E from trivial)
      ex2_darts_mem.1 ex2_darts_mem.2.1 ex2_darts_mem.2.2.1
  | .AF => (hexRide2 ex2Line σ hσ .l1 (show hexPTN.Adj .A .C from trivial)
      (show hexPTN.Adj .C .D from trivial) ex2_darts_mem.1 ex2_darts_mem.2.1).comp
      (hexRide1 ex2Line σ hσ .l3 hexDartDF ex2_darts_mem.2.2.2.2)
  | .BE => (hexRide1 ex2Line σ hσ .l2 hexDartBC ex2_darts_mem.2.2.2.1).comp
      (hexRide2 ex2Line σ hσ .l1 (show hexPTN.Adj .C .D from trivial)
        (show hexPTN.Adj .D .E from trivial) ex2_darts_mem.2.1 ex2_darts_mem.2.2.1)
  | .BF => ((hexRide1 ex2Line σ hσ .l2 hexDartBC ex2_darts_mem.2.2.2.1).comp
      (hexRide1 ex2Line σ hσ .l1 hexDartCD ex2_darts_mem.2.1)).comp
      (hexRide1 ex2Line σ hσ .l3 hexDartDF ex2_darts_mem.2.2.2.2)

private def ex2CGNRoute (σ : ℝ) (hσ : 0 < σ) (k : HexOD) : CGNRoute (ex2Instance σ hσ) k :=
  ⟨ex2CGNWalk σ hσ k, by
    rw [TauCeti.ArrowWalk.isPath_def]; cases k <;> simp [ex2CGNWalk, hexRide1, hexRide2, hexRide3]⟩

/-- Optimal `CGN` objective value of Example 2 is `4σ`. -/
theorem ex2_cgnOptVal_eq (σ : ℝ) (hσ : 0 < σ) : cgnOptVal (ex2Instance σ hσ) = 4 * σ := by
  have huniv : (Finset.univ : Finset HexOD) = {.AE, .AF, .BE, .BF} := rfl
  refine le_antisymm ?_ ?_
  · have hle := hex_cgn_le_of_routes ex2Line σ hσ (by decide) (ex2CGNRoute σ hσ)
    have htime : ∀ k : HexOD, cgnRouteTime (ex2Instance σ hσ) (ex2CGNRoute σ hσ k) =
        match k with | .AE => 0 | .AF => σ | .BE => σ | .BF => 2 * σ := fun k ↦ by
      rw [cgnRouteTime_eq_walkCost_sub (ex2Instance σ hσ) ((ex2Instance σ hσ).origin_ne_dest k)]
      cases k <;> simp only [ex2CGNRoute, ex2CGNWalk, TauCeti.walkCost_comp, walkCost_hexRide1,
        walkCost_hexRide2, walkCost_hexRide3] <;> ring
    refine hle.trans_eq ?_; simp_rw [htime]; rw [huniv]; simp; ring
  · refine le_csInf ⟨_, _, _, _, _, isCGNFeasible_zero _, rfl⟩ ?_
    rintro obj ⟨x, u, y, z, hfeas, rfl⟩
    let lb : HexOD → ℝ := fun k ↦
      ex2CGNPot σ hσ (.station (hexDest k)) - ex2CGNPot σ hσ (.station (hexOrigin k)) - σ
    have hsum := sum_lower_of_route_lb (cgnRouteFinset (ex2Instance σ hσ))
      (fun _ ↦ cgnRouteTime (ex2Instance σ hσ)) lb (ex2Instance σ hσ).penalty
      (ex2Instance σ hσ).demand x u hfeas.1.2.1 hfeas.1.2.2.1
      (fun k ↦ by cases k <;> dsimp [lb, ex2CGNPot] <;> linarith)
      (fun k ↦ by cases k <;> dsimp [lb, ex2CGNPot] <;> linarith)
      (fun k p _ ↦ mul_le_mul_of_nonneg_right (by
        rw [cgnRouteTime_eq_walkCost_sub (ex2Instance σ hσ) ((ex2Instance σ hσ).origin_ne_dest k)]
        have hpot := potential_le_walkCost (cgnArcTime (ex2Instance σ hσ)) (ex2CGNPot σ hσ) p.1
          fun a _ ↦ ex2CGNPot_edge_le σ hσ a.2.2
        dsimp [lb] at hpot ⊢; linarith) (hfeas.1.1 k p))
    rw [← cgnObj_def] at hsum
    have hval : ∑ k : HexOD, lb k * (ex2Instance σ hσ).demand k = 4 * σ := by
      rw [huniv]; simp [lb, ex2CGNPot]; ring
    linarith

/-- Strict separation `z(PTN-BDC) < z(DPTN)` and `z(PTN-FDC) < z(DPTN)` in Example 2 (`3σ < 4σ`). -/
theorem ex2_ptnDC_lt_dptn (σ : ℝ) (hσ : 0 < σ) :
    ptnBDCOptVal (ex2Instance σ hσ) < dptnOptVal (ex2Instance σ hσ) ∧
    ptnFDCOptVal (ex2Instance σ hσ) < dptnOptVal (ex2Instance σ hσ) := by
  rw [ex2_ptnBDCOptVal_eq σ hσ, ex2_ptnFDCOptVal_eq σ hσ, ex2_dptnOptVal_eq σ hσ]
  exact ⟨by linarith, by linarith⟩

/-! ### Incomparability and Restricted Route-Set Overestimation (Section 4.3) -/

/-- Neither `PTN-DC` (`PTN-BDC`/`PTN-FDC`) nor `DPTN` dominates the other in general:
Example 1 has `z(DPTN) < z(PTN-BDC) = z(PTN-FDC)`, while Example 2 has
`z(PTN-BDC) = z(PTN-FDC) < z(DPTN)`. -/
theorem ptnDC_dptn_incomparable (σ : ℝ) (hσ : 0 < σ) :
    (dptnOptVal (ex1Instance σ hσ) < ptnBDCOptVal (ex1Instance σ hσ) ∧
     dptnOptVal (ex1Instance σ hσ) < ptnFDCOptVal (ex1Instance σ hσ)) ∧
    (ptnBDCOptVal (ex2Instance σ hσ) < dptnOptVal (ex2Instance σ hσ) ∧
     ptnFDCOptVal (ex2Instance σ hσ) < dptnOptVal (ex2Instance σ hσ)) :=
  ⟨ex1_dptn_lt_ptnDC σ hσ, ex2_ptnDC_lt_dptn σ hσ⟩

/-- When an optimal OD route (here `AF` in Example 1) is omitted from the restricted route set,
all four approximate models (`PTN`, `PTN-BDC`, `PTN-FDC`, `DPTN`) strictly overestimate the
unrestricted `CGN` optimum (`2σ < 5σ`). -/
theorem restricted_models_can_overestimate_cgnOptVal (σ : ℝ) (hσ : 0 < σ)
    (Rbar : ∀ k : HexOD, Finset (PTNRoute (ex1Instance σ hσ) k))
    (Qbar : ∀ k : HexOD, Finset (DPTNRoute (ex1Instance σ hσ) k))
    (hR : Rbar .AF = ∅) (hQ : Qbar .AF = ∅) :
    cgnOptVal (ex1Instance σ hσ) < ptnRestrictedOptVal (ex1Instance σ hσ) Rbar ∧
    cgnOptVal (ex1Instance σ hσ) < ptnBDCRestrictedOptVal (ex1Instance σ hσ) Rbar ∧
    cgnOptVal (ex1Instance σ hσ) < ptnFDCRestrictedOptVal (ex1Instance σ hσ) Rbar ∧
    cgnOptVal (ex1Instance σ hσ) < dptnRestrictedOptVal (ex1Instance σ hσ) Qbar := by
  have hcgn := ex1_cgnOptVal_eq σ hσ
  have hpen : ∀ (u : HexOD → ℝ), (∀ k, 0 ≤ u k) → 1 ≤ u .AF →
      5 * σ ≤ ∑ k : HexOD, (ex1Instance σ hσ).penalty k * u k := fun u hu h1 ↦ by
    have h2 := Finset.single_le_sum
      (fun k _ ↦ mul_nonneg ((ex1Instance σ hσ).penalty_nonneg k) (hu k)) (Finset.mem_univ .AF)
    dsimp at h2; nlinarith
  have hptn : 5 * σ ≤ ptnRestrictedOptVal (ex1Instance σ hσ) Rbar := by
    refine le_csInf ⟨_, _, _, _, _, isRestrictedPTNFeasible_zero _ Rbar, rfl⟩ ?_
    rintro obj ⟨x, u, y, z, ⟨hfeas, hsupp⟩, rfl⟩
    have huAF : 1 ≤ u .AF := by
      simpa [fun r ↦ hsupp .AF r (by simp [hR])] using hfeas.2.2.1 .AF
    rw [ptnObj_def]
    have h1 : 0 ≤ ∑ k : HexOD, ∑ r ∈ ptnRouteFinset (ex1Instance σ hσ) k,
        (ex1Instance σ hσ).ptnPathTime r * x k r :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦
        mul_nonneg ((ex1Instance σ hσ).ptnPathTime_nonneg r) (hfeas.1 k r)
    linarith [hpen u hfeas.2.1 huAF]
  have hbdc : 5 * σ ≤ ptnBDCRestrictedOptVal (ex1Instance σ hσ) Rbar := by
    refine le_csInf ⟨_, _, _, _, _, _, ⟨isPTNBDCFeasible_zero _, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩ ?_
    rintro obj ⟨x0, x1, u, y, z, ⟨hfeas, hsupp⟩, rfl⟩
    have huAF : 1 ≤ u .AF := by
      simpa [fun r ↦ (hsupp .AF r (by simp [hR])).1,
        fun r ↦ (hsupp .AF r (by simp [hR])).2] using hfeas.2.2.2.1 .AF
    rw [ptnDCObj_def]
    have h1 : 0 ≤ ∑ k : HexOD, ∑ r ∈ ptnDirectRouteFinset (ex1Instance σ hσ) k,
        (ex1Instance σ hσ).ptnPathTime r * x0 k r :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦
        mul_nonneg ((ex1Instance σ hσ).ptnPathTime_nonneg r) (hfeas.1 k r)
    have h2 : 0 ≤ ∑ k : HexOD, ∑ r ∈ ptnRouteFinset (ex1Instance σ hσ) k,
        ((ex1Instance σ hσ).transferPenalty + (ex1Instance σ hσ).ptnPathTime r) * x1 k r :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦
        mul_nonneg (add_nonneg hσ.le ((ex1Instance σ hσ).ptnPathTime_nonneg r)) (hfeas.2.1 k r)
    linarith [hpen u hfeas.2.2.1 huAF]
  have hdptn : 5 * σ ≤ dptnRestrictedOptVal (ex1Instance σ hσ) Qbar := by
    refine le_csInf ⟨_, _, _, _, _, isRestrictedDPTNFeasible_zero _ Qbar, rfl⟩ ?_
    rintro obj ⟨x, u, y, z, ⟨hfeas, hsupp⟩, rfl⟩
    have huAF : 1 ≤ u .AF := by
      simpa [fun q ↦ hsupp .AF q (by simp [hQ])] using hfeas.2.2.1 .AF
    rw [dptnObj_def]
    have h1 : 0 ≤ ∑ k : HexOD, ∑ q ∈ dptnRouteFinset (ex1Instance σ hσ) k,
        dptnRouteTime (ex1Instance σ hσ) q * x k q :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun q _ ↦
        mul_nonneg (dptnRouteTime_nonneg _ q) (hfeas.1 k q)
    linarith [hpen u hfeas.2.1 huAF]
  have hfdc := hbdc.trans (ptnBDCRestrictedOptVal_le_ptnFDCRestrictedOptVal _ Rbar)
  rw [hcgn]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2606_24386
