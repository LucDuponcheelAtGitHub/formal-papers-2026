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

/-!
# PTN-Based Model Hierarchy (`z(PTN) <= z(PTN-BDC) <= z(PTN-FDC) <= z(CGN)`)

Formalizes the PTN-based chain of the Section 4.3 optimal objective value hierarchy for
*Line Planning at Scale: Models, Methods, and Insights* (`arXiv:2606.24386`):

## Main declarations

- `ptnOptVal_le_ptnBDCOptVal` and `ptnRestrictedOptVal_le_ptnBDCRestrictedOptVal`:
  `z(PTN) <= z(PTN-BDC)` (unrestricted and over any restricted route set `Rbar`).
- `ptnBDCOptVal_le_ptnFDCOptVal` and `ptnBDCRestrictedOptVal_le_ptnFDCRestrictedOptVal`:
  `z(PTN-BDC) <= z(PTN-FDC)` (unrestricted and over any restricted route set `Rbar`).
- `cgnWalkToPTN` and `ptnFDCOptVal_le_cgnOptVal`: projection of CGN routes onto the PTN via
  `SimpleGraph.Walk.toPath`, establishing `z(PTN-FDC) <= z(CGN)`.

## Source correspondence

- `Sections/4Models.tex` (Section 4.3 `ss:comp`): `ptnOptVal_le_ptnBDCOptVal`,
  `ptnRestrictedOptVal_le_ptnBDCRestrictedOptVal`, `ptnBDCOptVal_le_ptnFDCOptVal`,
  `ptnBDCRestrictedOptVal_le_ptnFDCRestrictedOptVal`, `ptnFDCOptVal_le_cgnOptVal`.

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### PTN vs. PTN-BDC and PTN-BDC vs. PTN-FDC -/

section PTNHierarchy

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

private lemma exists_ptnFeasible_of_isPTNBDCFeasible [DecidableEq S] [Fintype S] [Fintype L]
    [Fintype OD] [Fintype inst.ptn.edgeSet]
    {x0 x1 : ∀ k : OD, PTNRoute inst k → ℝ} {u : OD → ℝ} {y : L → ℕ} {z : L → Bool}
    (hbdc : IsPTNBDCFeasible inst x0 x1 u y z) :
    ∃ x : ∀ k : OD, PTNRoute inst k → ℝ,
      IsPTNFeasible inst x u y z ∧
      ptnObj inst x u ≤ ptnDCObj inst x0 x1 u ∧
      (∀ k r, x0 k r = 0 ∧ x1 k r = 0 → x k r = 0) := by
  classical
  let x : ∀ k : OD, PTNRoute inst k → ℝ := fun k r ↦
    (if IsDirectRoute inst r then x0 k r else 0) + x1 k r
  have hx0 : ∀ k r, 0 ≤ x0 k r := hbdc.1
  have hx1 : ∀ k r, 0 ≤ x1 k r := hbdc.2.1
  have hu : ∀ k, 0 ≤ u k := hbdc.2.2.1
  have hdem := hbdc.2.2.2.1
  have hcap := hbdc.2.2.2.2.1.1
  have hlp := hbdc.2.2.2.2.2
  have hptn : IsPTNFeasible inst x u y z := by
    rw [isPTNFeasible_iff]
    refine ⟨fun k r ↦ ?_, hu, fun k ↦ ?_, fun c ↦ ?_, hlp⟩
    · refine add_nonneg ?_ (hx1 k r)
      split_ifs
      · exact hx0 k r
      · exact le_rfl
    · have hsum :
          ∑ r ∈ ptnRouteFinset inst k, x k r =
            ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r +
              ∑ r ∈ ptnRouteFinset inst k, x1 k r := by
        simp only [x, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r
        simp only [Finset.mem_filter, mem_ptnDirectRouteFinset_iff, mem_ptnRouteFinset, true_and]
      rw [hsum]
      exact hdem k
    · have hcap_c :
          ∑ k : OD, ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
            x k r =
            ∑ k : OD,
              ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
                x0 k r +
              ∑ k : OD,
                ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
                  x1 k r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [x, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext r
          simp only [Finset.mem_filter, mem_ptnDirectRouteFinset_iff, mem_ptnRouteFinset, true_and]
          exact and_comm
      rw [hcap_c]
      exact hcap c
  have hobj : ptnObj inst x u ≤ ptnDCObj inst x0 x1 u := by
    rw [ptnObj_def, ptnDCObj_def]
    refine add_le_add ?_ le_rfl
    have hsplit :
        ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k, inst.ptnPathTime r * x k r =
          ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k,
            inst.ptnPathTime r * (if IsDirectRoute inst r then x0 k r else 0) +
          ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k, inst.ptnPathTime r * x1 k r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [x, mul_add]
    rw [hsplit]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun k _ ↦ le_of_eq ?_
      simp only [mul_ite, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp [mem_ptnDirectRouteFinset_iff, mem_ptnRouteFinset]
    · refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (hx1 k r)
      linarith [inst.transferPenalty_nonneg]
  have hzero : ∀ k r, x0 k r = 0 ∧ x1 k r = 0 → x k r = 0 := by
    intro k r ⟨h0, h1⟩
    simp only [x, h0, h1, ite_self, add_zero]
  exact ⟨x, hptn, hobj, hzero⟩

/-- Every feasible `PTN-BDC` solution induces a feasible `PTN` solution of no greater objective
value (`z(PTN) \le z(PTN-BDC)`). -/
theorem ptnOptVal_le_ptnBDCOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    ptnOptVal inst ≤ ptnBDCOptVal inst := by
  refine le_csInf ⟨_, _, _, _, _, _, isPTNBDCFeasible_zero inst, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, hbdc, rfl⟩
  obtain ⟨x, hptn, hobj, _⟩ := exists_ptnFeasible_of_isPTNBDCFeasible inst hbdc
  exact (ptnOptVal_le_of_feasible inst hptn).trans hobj

/-- Every feasible `PTN-FDC` solution is feasible for `PTN-BDC` (`z(PTN-BDC) \le z(PTN-FDC)`). -/
theorem ptnBDCOptVal_le_ptnFDCOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    ptnBDCOptVal inst ≤ ptnFDCOptVal inst := by
  refine le_csInf ⟨_, _, _, _, _, _, isPTNFDCFeasible_zero inst, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, hfdc, rfl⟩
  exact ptnBDCOptVal_le_of_feasible inst hfdc.1

/-- Over any restricted route set `Rbar`, `PTN` lower-bounds `PTN-BDC`. -/
theorem ptnRestrictedOptVal_le_ptnBDCRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L]
    [Fintype OD] [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k)) :
    ptnRestrictedOptVal inst Rbar ≤ ptnBDCRestrictedOptVal inst Rbar := by
  refine le_csInf
    ⟨_, _, _, _, _, _, ⟨isPTNBDCFeasible_zero inst, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, ⟨hbdc, hsupp⟩, rfl⟩
  obtain ⟨x, hptn, hobj, hzero⟩ := exists_ptnFeasible_of_isPTNBDCFeasible inst hbdc
  refine le_trans (csInf_le ⟨0, ?_⟩
    ⟨x, u, y, z, ⟨hptn, fun k r hr ↦ hzero k r (hsupp k r hr)⟩, rfl⟩) hobj
  rintro _ ⟨x', u', _, _, ⟨h', _⟩, rfl⟩
  exact ptnObj_nonneg inst h'.1 h'.2.1

/-- Over any restricted route set `Rbar`, `PTN-BDC` lower-bounds `PTN-FDC`. -/
theorem ptnBDCRestrictedOptVal_le_ptnFDCRestrictedOptVal [DecidableEq S] [Fintype S] [Fintype L]
    [Fintype OD] [Fintype inst.ptn.edgeSet] (Rbar : ∀ k : OD, Finset (PTNRoute inst k)) :
    ptnBDCRestrictedOptVal inst Rbar ≤ ptnFDCRestrictedOptVal inst Rbar := by
  refine le_csInf
    ⟨_, _, _, _, _, _, ⟨isPTNFDCFeasible_zero inst, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩ ?_
  rintro obj ⟨x0, x1, u, y, z, ⟨hfdc, hsupp⟩, rfl⟩
  refine csInf_le ⟨0, ?_⟩ ⟨x0, x1, u, y, z, ⟨hfdc.1, hsupp⟩, rfl⟩
  rintro _ ⟨x0', x1', u', _, _, ⟨h', _⟩, rfl⟩
  exact ptnDCObj_nonneg inst h'.1 h'.2.1 h'.2.2.1

end PTNHierarchy

/-! ### Helper lemmas for filtered sums, PTN walk times, and path subwalks -/

section Helpers

private lemma sum_filter_subset_biUnion_le {α ι : Type*}
    (s : Finset α) (I : Finset ι) (P : α → Prop) [DecidablePred P]
    (Q : ι → α → Prop) [∀ i, DecidablePred (Q i)] (g : α → ℝ) (hg : ∀ x ∈ s, 0 ≤ g x)
    (hcov : ∀ x ∈ s, P x → ∃ i ∈ I, Q i x) :
    ∑ x ∈ s.filter P, g x ≤ ∑ i ∈ I, ∑ x ∈ s.filter (Q i), g x := by
  calc
    ∑ x ∈ s.filter P, g x
      ≤ ∑ x ∈ s, ∑ i ∈ I, (if Q i x then g x else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        split_ifs with hp
        · obtain ⟨i, hi, hqi⟩ := hcov x hx hp
          have hle := Finset.single_le_sum (f := fun j ↦ if Q j x then g x else 0)
            (fun j _ ↦ by split_ifs <;> [exact hg x hx; exact le_rfl]) hi
          simpa [hqi] using hle
        · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hg x hx; exact le_rfl]
    _ = ∑ i ∈ I, ∑ x ∈ s.filter (Q i), g x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_filter]

private lemma list_sum_map_le_of_sublist {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂)
    (f : α → ℝ) (hf : ∀ a ∈ l₂, 0 ≤ f a) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : 0 ≤ f a := hf a List.mem_cons_self
    have ih' := ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    linarith
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have ih' := ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    linarith

private noncomputable def ptnWalkTime {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) {u v : S} (w : inst.ptn.Walk u v) : ℝ := by
  classical
  exact (w.edges.map fun e ↦ if h : e ∈ inst.ptn.edgeSet then inst.connTime ⟨e, h⟩ else 0).sum

private lemma ptnPathTime_eq_ptnWalkTime {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) {u v : S} (r : inst.ptn.Path u v) :
    inst.ptnPathTime r = ptnWalkTime inst (r : inst.ptn.Walk u v) := by
  classical
  rw [LinePlanningInstance.ptnPathTime_def]
  rfl

private lemma ptnWalkTime_nil {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) (u : S) :
    ptnWalkTime inst (SimpleGraph.Walk.nil : inst.ptn.Walk u u) = 0 := by
  classical
  simp [ptnWalkTime]

private lemma ptnWalkTime_copy {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) {u v u' v' : S} (w : inst.ptn.Walk u v)
    (hu : u = u') (hv : v = v') :
    ptnWalkTime inst (w.copy hu hv) = ptnWalkTime inst w := by
  subst hu; subst hv; rfl

private lemma ptnWalkTime_concat {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) {u v x : S} (w : inst.ptn.Walk u v)
    (h : inst.ptn.Adj v x) :
    ptnWalkTime inst (w.concat h) = ptnWalkTime inst w + inst.connTime ⟨s(v, x), h⟩ := by
  classical
  simp only [ptnWalkTime, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]
  have he : s(v, x) ∈ inst.ptn.edgeSet := h
  simp [he]

private lemma ptnPathTime_toPath_le {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) [DecidableEq S] {u v : S} (w : inst.ptn.Walk u v) :
    inst.ptnPathTime w.toPath ≤ ptnWalkTime inst w := by
  classical
  rw [ptnPathTime_eq_ptnWalkTime]
  change (w.bypass.edges.map _).sum ≤ (w.edges.map _).sum
  refine list_sum_map_le_of_sublist w.edges_bypass_sublist_edges _ fun e _ ↦ ?_
  split_ifs with he
  · exact inst.connTime_nonneg ⟨e, he⟩
  · exact le_rfl

private lemma directedLine_dart_eq_of_edge_eq {S : Type u} {G : SimpleGraph S}
    {ℓ : DirectedLine G} {d₁ d₂ : G.Dart}
    (h₁ : d₁ ∈ ℓ.darts) (h₂ : d₂ ∈ ℓ.darts) (he : d₁.edge = d₂.edge) : d₁ = d₂ := by
  rcases SimpleGraph.dart_edge_eq_iff d₁ d₂ |>.mp he with rfl | hsymm
  · rfl
  · exact absurd (hsymm ▸ h₁) (ℓ.symm_notMem_darts h₂)

private lemma darts_infix_of_darts_subset_isPath {V : Type u} {G : SimpleGraph V}
    {u v u' v' : V} {p₀ : G.Walk u' v'} (hp₀ : p₀.IsPath)
    {w : G.Walk u v} (hnil : ¬ w.Nil) (hsub : ∀ d ∈ w.darts, d ∈ p₀.darts) :
    w.darts <:+: p₀.darts := by
  have hne : w.darts ≠ [] := SimpleGraph.Walk.darts_eq_nil.not.mpr hnil
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := List.mem_iff_getElem.mp (hsub _ (List.getElem_mem (l := w.darts)
    (List.length_pos_of_ne_nil hne)))
  have hchain := w.isChain_dartAdj_darts
  have hidx : ∀ m (hm : m < w.darts.length),
      ∃ h : i₀ + m < p₀.darts.length, w.darts[m] = p₀.darts[i₀ + m] := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨by simpa using hi₀, hi₀_eq.symm⟩
    | succ m ih =>
      intro hm
      obtain ⟨hm_lt, hm_eq⟩ := ih (Nat.lt_of_succ_lt hm)
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (hsub _ (List.getElem_mem hm))
      have hadj : G.DartAdj w.darts[m] w.darts[m + 1] :=
        (List.isChain_iff_getElem.mp hchain) m hm
      have hfst_snd : p₀.darts[i₀ + m].snd = p₀.darts[j].fst := by
        rw [← hm_eq, hj_eq]
        exact hadj
      have hsup1_lt : i₀ + m + 1 < p₀.support.length := by
        rw [SimpleGraph.Walk.length_support]; simp at hm_lt; omega
      have hsup2_lt : j < p₀.support.length := by
        rw [SimpleGraph.Walk.length_support]; simp at hj; omega
      have hsup1 : p₀.support[i₀ + m + 1]'hsup1_lt = p₀.darts[i₀ + m].snd := by
        have hs := p₀.snd_darts_getElem hm_lt
        rw [List.getElem_tail] at hs
        exact hs.symm
      have hsup2 : p₀.support[j]'hsup2_lt = p₀.darts[j].fst := by
        have hf := p₀.fst_darts_getElem hj
        rw [List.getElem_dropLast] at hf
        exact hf.symm
      have hj_eq_idx : i₀ + m + 1 = j := by
        have hinj := List.nodup_iff_injective_getElem.mp hp₀.support_nodup
        exact congrArg Fin.val (@hinj ⟨i₀ + m + 1, hsup1_lt⟩ ⟨j, hsup2_lt⟩
          (hsup1.trans (hfst_snd.trans hsup2.symm)))
      subst hj_eq_idx
      exact ⟨hj, hj_eq.symm⟩
  have hlen_le : w.darts.length + i₀ ≤ p₀.darts.length := by
    obtain ⟨hlast, _⟩ := hidx (w.darts.length - 1)
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
    omega
  refine List.infix_iff_getElem?.mpr ⟨i₀, hlen_le, fun m hm ↦ ?_⟩
  obtain ⟨hm_lt, hm_eq⟩ := hidx m hm
  rw [add_comm m i₀, List.getElem?_eq_getElem hm_lt, hm_eq]

private lemma isSubwalk_of_darts_subset_isPath {V : Type u} {G : SimpleGraph V}
    {u v u' v' : V} {p₀ : G.Walk u' v'} (hp₀ : p₀.IsPath)
    {w : G.Walk u v} (hnil : ¬ w.Nil) (hsub : ∀ d ∈ w.darts, d ∈ p₀.darts) :
    w.IsSubwalk p₀ :=
  (SimpleGraph.Walk.isSubwalk_iff_darts_isInfix hnil).mpr
    (darts_infix_of_darts_subset_isPath hp₀ hnil hsub)

end Helpers

/-! ### `PTN-FDC <= CGN` via PTN projection -/

section PTNFDCToCGN

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Station in `S` underlying a vertex of the change-and-go network. -/
abbrev cgnVertexStation : CGNVertex inst → S
  | .station s => s
  | .travel _ s _ => s

theorem cgnVertexStation_station (s : S) : cgnVertexStation inst (.station s) = s := rfl

theorem cgnVertexStation_travel (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    cgnVertexStation inst (.travel ℓ s hs) = s := rfl

/-- Project a CGN directed walk to an undirected walk in the PTN by keeping running arcs and
contracting boarding/alighting arcs. -/
def cgnWalkToPTN {a : CGNVertex inst} :
    ∀ {b : CGNVertex inst}, TauCeti.ArrowWalk (CGNHom inst) a b →
      inst.ptn.Walk (cgnVertexStation inst a) (cgnVertexStation inst b)
  | _, .nil _ => .nil
  | b, .cons (t := x) q e =>
    match x, b, e with
    | .station _, .station _, e => PEmpty.elim e
    | .travel _ _ _, .station _, e => (cgnWalkToPTN q).copy rfl e.down
    | .station _, .travel _ _ _, e => (cgnWalkToPTN q).copy rfl e.down
    | .travel _ s _, .travel _ s' _, e =>
      let hadj : inst.ptn.Adj s s' := by
        rcases e with ⟨⟨_, d, _, rfl, rfl⟩⟩
        exact d.adj
      (cgnWalkToPTN q).concat hadj

@[simp]
theorem cgnWalkToPTN_nil (a : CGNVertex inst) :
    cgnWalkToPTN inst (TauCeti.ArrowWalk.nil a) = SimpleGraph.Walk.nil := rfl

private lemma ptnWalkTime_cgnWalkToPTN {a b : CGNVertex inst}
    (q : TauCeti.ArrowWalk (CGNHom inst) a b) :
    ptnWalkTime inst (cgnWalkToPTN inst q) = TauCeti.walkCost (cgnRunningArcTime inst) q := by
  induction q with
  | nil => exact ptnWalkTime_nil inst _
  | @cons x y q e ih =>
    change ptnWalkTime inst (cgnWalkToPTN inst (TauCeti.ArrowWalk.cons q e)) =
      TauCeti.walkCost (cgnRunningArcTime inst) (TauCeti.ArrowWalk.cons q e)
    rw [TauCeti.walkCost_cons]
    cases x <;> cases y
    · exact PEmpty.elim e
    · dsimp [cgnWalkToPTN]
      rw [ptnWalkTime_copy, cgnRunningArcTime_def, ih, add_zero]
    · dsimp [cgnWalkToPTN]
      rw [ptnWalkTime_copy, cgnRunningArcTime_def, ih, add_zero]
    · dsimp [cgnWalkToPTN]
      rw [ptnWalkTime_concat, ih, cgnRunningArcTime_def]
      congr 1
      rcases e with ⟨⟨rfl, d, hd, rfl, rfl⟩⟩
      exact ((congrArg (fun x ↦ cgnArcTime inst x)
        (Subsingleton.elim _ (CGNHom.run _ d hd))).trans (cgnArcTime_run inst _ d hd)).symm

/-- Any PTN route obtained by loop-erasing the projection of a CGN route has travel time at most
the CGN route's running time. -/
theorem ptnPathTime_cgnWalkToPTN_le [DecidableEq S] {k : OD} (p : CGNRoute inst k) :
    inst.ptnPathTime (cgnWalkToPTN inst p.1).toPath ≤ cgnRunningTime inst p := by
  calc
    inst.ptnPathTime (cgnWalkToPTN inst p.1).toPath
      ≤ ptnWalkTime inst (cgnWalkToPTN inst p.1) := ptnPathTime_toPath_le inst _
    _ = cgnRunningTime inst p := by
        rw [ptnWalkTime_cgnWalkToPTN, cgnRunningTime_def]

private lemma mem_darts_cgnWalkToPTN {a b : CGNVertex inst}
    (q : TauCeti.ArrowWalk (CGNHom inst) a b) {d : inst.ptn.Dart}
    (hd : d ∈ (cgnWalkToPTN inst q).darts) :
    ∃ (ℓ : L) (hdℓ : d ∈ (inst.line ℓ).darts), cgnRunArrow inst ℓ d hdℓ ∈ q.arrows := by
  induction q with
  | nil => simp at hd
  | @cons x y q e ih =>
    change d ∈ (cgnWalkToPTN inst (TauCeti.ArrowWalk.cons q e)).darts at hd
    rw [TauCeti.ArrowWalk.arrows_cons]
    cases x <;> cases y
    · exact PEmpty.elim e
    · dsimp [cgnWalkToPTN] at hd
      rw [SimpleGraph.Walk.darts_copy] at hd
      obtain ⟨ℓ, hdℓ, hmem⟩ := ih hd
      exact ⟨ℓ, hdℓ, List.mem_append_left _ hmem⟩
    · dsimp [cgnWalkToPTN] at hd
      rw [SimpleGraph.Walk.darts_copy] at hd
      obtain ⟨ℓ, hdℓ, hmem⟩ := ih hd
      exact ⟨ℓ, hdℓ, List.mem_append_left _ hmem⟩
    · dsimp [cgnWalkToPTN] at hd
      rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hd
      rcases hd with hd | rfl
      · obtain ⟨ℓ, hdℓ, hmem⟩ := ih hd
        exact ⟨ℓ, hdℓ, List.mem_append_left _ hmem⟩
      · rcases e with ⟨⟨rfl, d₀, hd₀, rfl, rfl⟩⟩
        refine ⟨_, hd₀, List.mem_append_right _ (List.mem_singleton.mpr ?_)⟩
        rw [cgnRunArrow_def]
        exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))

private def cgnLastLine? {a : CGNVertex inst} :
    ∀ {b : CGNVertex inst}, TauCeti.ArrowWalk (CGNHom inst) a b → Option L
  | _, .nil _ => none
  | .station _, .cons (t := .travel ℓ _ _) _ _ => some ℓ
  | _, .cons _ _ => none

private lemma cgnDirectWalk_aux {o : S} :
    ∀ {v : CGNVertex inst} (q : TauCeti.ArrowWalk (CGNHom inst) (.station o) v),
      (∀ w ∈ q.vertices.tail, cgnIsStation inst w = false) →
      ∀ (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support), v = .travel ℓ s hs →
        ∀ d ∈ (cgnWalkToPTN inst q).darts,
          ∃ hd : d ∈ (inst.line ℓ).darts, cgnRunArrow inst ℓ d hd ∈ q.arrows := by
  let _ : Quiver (CGNVertex inst) := ⟨CGNHom inst⟩
  intro v q htail ℓ s hs hv d hd
  induction q generalizing ℓ s hs with
  | nil => cases hv
  | @cons x y q e ih =>
    change y = CGNVertex.travel ℓ s hs at hv
    subst hv
    have hne_q : q.vertices ≠ [] :=
      @Quiver.Path.vertices_ne_nil (CGNVertex inst) ⟨CGNHom inst⟩ _ _ q
    have htail_cons : (TauCeti.ArrowWalk.cons q e).vertices.tail =
        q.vertices.tail ++ [.travel ℓ s hs] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.tail_append_of_ne_nil hne_q]
    have htail_q : ∀ w ∈ q.vertices.tail, cgnIsStation inst w = false := fun w hw ↦
      htail w (htail_cons ▸ List.mem_append_left _ hw)
    rw [TauCeti.ArrowWalk.arrows_cons]
    cases x with
    | station s₀ =>
      dsimp [cgnWalkToPTN] at hd
      rw [SimpleGraph.Walk.darts_copy] at hd
      cases q with
      | nil => simp [cgnWalkToPTN] at hd
      | cons q' e' =>
        have hstat : cgnIsStation inst (.station (inst := inst) s₀) = false := by
          apply htail_q (.station s₀)
          change CGNVertex.station s₀ ∈ (TauCeti.ArrowWalk.cons q' e').vertices.tail
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
            List.tail_append_of_ne_nil (Quiver.Path.vertices_ne_nil q')]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        rw [cgnIsStation_def] at hstat
        exact Bool.noConfusion hstat
    | travel ℓ' s' hs' =>
      dsimp [cgnWalkToPTN] at hd
      rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hd
      rcases e with ⟨⟨rfl, d₀, hd₀, rfl, rfl⟩⟩
      rcases hd with hd | rfl
      · obtain ⟨hdℓ, hmem⟩ := ih htail_q ℓ' d₀.fst hs' rfl hd
        exact ⟨hdℓ, List.mem_append_left _ hmem⟩
      · refine ⟨hd₀, List.mem_append_right _ (List.mem_singleton.mpr ?_)⟩
        rw [cgnRunArrow_def]
        exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))

private lemma cgnRoute_direct_of_transfers_eq_zero_aux [DecidableEq S] {k : OD}
    {v : CGNVertex inst} (w : TauCeti.ArrowWalk (CGNHom inst) (.station (inst.origin k)) v)
    (hv : v = .station (inst.dest k))
    (hno_stat : ∀ u ∈ w.vertices.tail.dropLast, cgnIsStation inst u = false) :
    ∃ (ℓ : L),
      cgnLastLine? inst w = some ℓ ∧
      SupportsDirectRoute inst ℓ ((cgnWalkToPTN inst w).copy rfl (by subst hv; rfl)).toPath ∧
      ∀ d ∈ (((cgnWalkToPTN inst w).copy rfl (by subst hv; rfl)).toPath.1).darts,
        ∃ hd : d ∈ (inst.line ℓ).darts, cgnRunArrow inst ℓ d hd ∈ w.arrows := by
  let _ : Quiver (CGNVertex inst) := ⟨CGNHom inst⟩
  cases w with
  | nil =>
    exact False.elim (inst.origin_ne_dest k (CGNVertex.station.inj hv))
  | @cons x y q e =>
    subst hv
    cases x with
    | station s => exact PEmpty.elim e
    | travel ℓ s hs =>
      have htail_q : ∀ u ∈ q.vertices.tail, cgnIsStation inst u = false := by
        intro u hu
        apply hno_stat u
        have hne_q : q.vertices ≠ [] :=
          @Quiver.Path.vertices_ne_nil (CGNVertex inst) ⟨CGNHom inst⟩ _ _ q
        have hv : (TauCeti.ArrowWalk.cons q e).vertices.tail =
            q.vertices.tail ++ [.station (inst.dest k)] := by
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
            List.tail_append_of_ne_nil hne_q]
        rw [hv, List.dropLast_concat]
        exact hu
      have hd_arrow : ∀ d ∈ (cgnWalkToPTN inst q).darts,
          ∃ hd : d ∈ (inst.line ℓ).darts,
            cgnRunArrow inst ℓ d hd ∈ TauCeti.ArrowWalk.arrows q :=
        cgnDirectWalk_aux inst q htail_q ℓ s hs rfl
      have he_eq : s = inst.dest k := e.down
      have hwalk_eq : ((cgnWalkToPTN inst (TauCeti.ArrowWalk.cons q e)).copy rfl rfl) =
          (cgnWalkToPTN inst q).copy rfl he_eq := rfl
      have hdarts_sub : ∀ d ∈
          ((cgnWalkToPTN inst (TauCeti.ArrowWalk.cons q e)).copy rfl rfl).darts,
          d ∈ (inst.line ℓ).darts := by
        intro d hd
        rw [hwalk_eq, SimpleGraph.Walk.darts_copy] at hd
        exact (hd_arrow d hd).1
      have hnil : ¬ ((cgnWalkToPTN inst (TauCeti.ArrowWalk.cons q e)).copy rfl rfl).Nil :=
        SimpleGraph.Walk.not_nil_of_ne (inst.origin_ne_dest k)
      have hsubwalk : ((cgnWalkToPTN inst (TauCeti.ArrowWalk.cons q e)).copy rfl rfl).IsSubwalk
          (inst.line ℓ).walk :=
        isSubwalk_of_darts_subset_isPath (inst.line ℓ).path.isPath hnil hdarts_sub
      have hispath : ((cgnWalkToPTN inst (TauCeti.ArrowWalk.cons q e)).copy rfl rfl).IsPath :=
        SimpleGraph.Walk.isPath_of_isSubwalk hsubwalk (inst.line ℓ).path.isPath
      have hbypass : (((cgnWalkToPTN inst (TauCeti.ArrowWalk.cons q e)).copy rfl rfl).toPath.1) =
          (cgnWalkToPTN inst (TauCeti.ArrowWalk.cons q e)).copy rfl rfl :=
        hispath.bypass_eq_self
      refine ⟨ℓ, rfl, ?_, ?_⟩
      · rw [supportsDirectRoute_iff]
        exact hbypass.symm ▸ hsubwalk
      · intro d hd
        rw [hbypass, hwalk_eq, SimpleGraph.Walk.darts_copy] at hd
        obtain ⟨hdℓ, hmem⟩ := hd_arrow d hd
        refine ⟨hdℓ, ?_⟩
        rw [TauCeti.ArrowWalk.arrows_cons]
        exact List.mem_append_left _ hmem

private lemma cgnRoute_direct_of_transfers_eq_zero [DecidableEq S] {k : OD}
    (p : CGNRoute inst k) (hz : cgnRouteTransfers inst p = 0) :
    ∃ (ℓ : L),
      cgnLastLine? inst p.1 = some ℓ ∧
      SupportsDirectRoute inst ℓ (cgnWalkToPTN inst p.1).toPath ∧
      ∀ d ∈ ((cgnWalkToPTN inst p.1).toPath.1).darts,
        ∃ hd : d ∈ (inst.line ℓ).darts, cgnRunArrow inst ℓ d hd ∈ p.1.arrows := by
  have hne_nil : p.1.vertices.tail.dropLast.filter (cgnIsStation inst) = [] :=
    List.length_eq_zero_iff.mp hz
  have hno_stat : ∀ w ∈ p.1.vertices.tail.dropLast, cgnIsStation inst w = false := by
    intro w hw
    by_contra htrue
    have htf : cgnIsStation inst w = true := by cases cgnIsStation inst w <;> simp_all
    have hmem : w ∈ p.1.vertices.tail.dropLast.filter (cgnIsStation inst) :=
      List.mem_filter.mpr ⟨hw, htf⟩
    rw [hne_nil] at hmem
    simp at hmem
  have haux := cgnRoute_direct_of_transfers_eq_zero_aux inst p.1 rfl hno_stat
  rwa [SimpleGraph.Walk.copy_rfl_rfl] at haux

/-- Every feasible `CGN` solution projects to a feasible `PTN-FDC` solution of no greater
objective value (`z(PTN-FDC) \le z(CGN)`). -/
theorem ptnFDCOptVal_le_cgnOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    ptnFDCOptVal inst ≤ cgnOptVal inst := by
  classical
  refine le_csInf ⟨_, _, _, _, _, isCGNFeasible_zero inst, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, hcgn, rfl⟩
  let proj : ∀ {k : OD}, CGNRoute inst k → PTNRoute inst k := fun p ↦
    (cgnWalkToPTN inst p.1).toPath
  let x0 : ∀ k : OD, PTNRoute inst k → ℝ := fun k r ↦
    ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ cgnRouteTransfers inst p = 0 ∧ proj p = r),
      x k p
  let x1 : ∀ k : OD, PTNRoute inst k → ℝ := fun k r ↦
    ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ 0 < cgnRouteTransfers inst p ∧ proj p = r),
      x k p
  let w : ∀ k : OD, PTNRoute inst k → L → ℝ := fun k r ℓ ↦
    ∑ p ∈ (cgnRouteFinset inst k).filter
      (fun p ↦ cgnRouteTransfers inst p = 0 ∧ proj p = r ∧ cgnLastLine? inst p.1 = some ℓ),
      x k p
  have hx_nonneg : ∀ k p, 0 ≤ x k p := hcgn.1.1
  have hu_nonneg : ∀ k, 0 ≤ u k := hcgn.1.2.1
  have hdem : ∀ k : OD, inst.demand k ≤ ∑ p ∈ cgnRouteFinset inst k, x k p + u k := hcgn.1.2.2.1
  have hcgncap := (isCGNCapacity_iff_forall_run inst x y).mp hcgn.1.2.2.2
  have hx0_nonneg : ∀ k r, 0 ≤ x0 k r := fun k r ↦
    Finset.sum_nonneg fun p _ ↦ hx_nonneg k p
  have hx1_nonneg : ∀ k r, 0 ≤ x1 k r := fun k r ↦
    Finset.sum_nonneg fun p _ ↦ hx_nonneg k p
  have hw_nonneg : ∀ k r ℓ, 0 ≤ w k r ℓ := fun k r ℓ ↦
    Finset.sum_nonneg fun p _ ↦ hx_nonneg k p
  have hx0_sum : ∀ k : OD,
      ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r =
        ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ cgnRouteTransfers inst p = 0), x k p := by
    intro k
    refine (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans
      (Finset.sum_fiberwise_of_maps_to (g := proj) (fun p hp ↦ ?_) _)
    · ext p
      simp only [Finset.mem_filter, and_assoc]
    · rw [Finset.mem_filter] at hp
      rw [mem_ptnDirectRouteFinset_iff]
      obtain ⟨ℓ, _, hsup, _⟩ := cgnRoute_direct_of_transfers_eq_zero inst p hp.2
      exact ⟨ℓ, hsup⟩
  have hx1_sum : ∀ k : OD,
      ∑ r ∈ ptnRouteFinset inst k, x1 k r =
        ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ 0 < cgnRouteTransfers inst p), x k p := by
    intro k
    refine (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans
      (Finset.sum_fiberwise_of_maps_to (g := proj) (fun p _ ↦ mem_ptnRouteFinset inst _) _)
    ext p
    simp only [Finset.mem_filter, and_assoc]
  have hdem_fdc : ∀ k : OD, inst.demand k ≤
      ∑ r ∈ ptnDirectRouteFinset inst k, x0 k r + ∑ r ∈ ptnRouteFinset inst k, x1 k r + u k := by
    intro k
    rw [hx0_sum k, hx1_sum k]
    have hpart :
        ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ cgnRouteTransfers inst p = 0), x k p +
          ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ 0 < cgnRouteTransfers inst p), x k p =
          ∑ p ∈ cgnRouteFinset inst k, x k p := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h0 : cgnRouteTransfers inst p = 0
      · simp [h0]
      · have hpos : 0 < cgnRouteTransfers inst p := Nat.pos_of_ne_zero h0
        simp [h0, hpos]
    rw [hpart]
    exact hdem k
  have haggcap :
      ∀ c : inst.ptn.edgeSet,
        ∑ k : OD,
          ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
            x0 k r +
        ∑ k : OD,
          ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
            x1 k r ≤
          ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ) := by
    intro c
    have hex_dart : ∀ ℓ ∈ inst.linesOnEdge c, ∃ d ∈ (inst.line ℓ).darts, d.edge = c.1 :=
      fun ℓ hℓ ↦ DirectedLine.mem_darts_or_symm_of_usesEdge
        ((inst.mem_linesOnEdge_iff c ℓ).mp hℓ)
    choose d_c hd_c hde_c using hex_dart
    have hcov_agg : ∀ k : OD,
        ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x0 k r +
          ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x1 k r ≤
          ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ ptnRouteUsesEdge inst (proj p) c),
            x k p := by
      intro k
      have h0_le :
          ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x0 k r =
            ∑ p ∈ (cgnRouteFinset inst k).filter
              (fun p ↦ cgnRouteTransfers inst p = 0 ∧ ptnRouteUsesEdge inst (proj p) c), x k p := by
        simp only [x0]
        refine (Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans
          (Finset.sum_fiberwise_of_maps_to (g := proj) (fun p hp ↦ ?_) _)
        · ext p
          simp only [Finset.mem_filter] at hr ⊢
          constructor
          · intro ⟨hp1, hp2, hp3⟩
            exact ⟨⟨hp1, hp2, hp3 ▸ hr.2⟩, hp3⟩
          · intro ⟨⟨hp1, hp2, _⟩, hp3⟩
            exact ⟨hp1, hp2, hp3⟩
        · rw [Finset.mem_filter] at hp ⊢
          rw [mem_ptnDirectRouteFinset_iff]
          obtain ⟨ℓ, _, hsup, _⟩ := cgnRoute_direct_of_transfers_eq_zero inst p hp.2.1
          exact ⟨⟨ℓ, hsup⟩, hp.2.2⟩
      have h1_le :
          ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x1 k r =
            ∑ p ∈ (cgnRouteFinset inst k).filter
              (fun p ↦ 0 < cgnRouteTransfers inst p ∧ ptnRouteUsesEdge inst (proj p) c), x k p := by
        simp only [x1]
        refine (Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans
          (Finset.sum_fiberwise_of_maps_to (g := proj) (fun p hp ↦ ?_) _)
        · ext p
          simp only [Finset.mem_filter] at hr ⊢
          constructor
          · intro ⟨hp1, hp2, hp3⟩
            exact ⟨⟨hp1, hp2, hp3 ▸ hr.2⟩, hp3⟩
          · intro ⟨⟨hp1, hp2, _⟩, hp3⟩
            exact ⟨hp1, hp2, hp3⟩
        · rw [Finset.mem_filter] at hp ⊢
          exact ⟨mem_ptnRouteFinset inst _, hp.2.2⟩
      rw [h0_le, h1_le]
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hp_use : ptnRouteUsesEdge inst (proj p) c
      · by_cases h0 : cgnRouteTransfers inst p = 0
        · simp [hp_use, h0]
        · have hpos : 0 < cgnRouteTransfers inst p := Nat.pos_of_ne_zero h0
          simp [hp_use, h0, hpos]
      · simp [hp_use]
    have hsplit_c : ∀ k : OD,
        ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ ptnRouteUsesEdge inst (proj p) c), x k p ≤
          ∑ ℓ ∈ inst.linesOnEdge c,
            ∑ p ∈ (cgnRouteFinset inst k).filter
              (fun p ↦ ∃ hℓ : ℓ ∈ inst.linesOnEdge c,
                cgnRunArrow inst ℓ (d_c ℓ hℓ) (hd_c ℓ hℓ) ∈ p.1.arrows),
              x k p := by
      intro k
      refine sum_filter_subset_biUnion_le (cgnRouteFinset inst k) (inst.linesOnEdge c)
        (fun p ↦ ptnRouteUsesEdge inst (proj p) c)
        (fun ℓ p ↦ ∃ hℓ : ℓ ∈ inst.linesOnEdge c,
          cgnRunArrow inst ℓ (d_c ℓ hℓ) (hd_c ℓ hℓ) ∈ p.1.arrows)
        (x k) (fun p _ ↦ hx_nonneg k p) fun p _ hp_use ↦ ?_
      rw [ptnRouteUsesEdge_def] at hp_use
      have hedge : c.1 ∈ (cgnWalkToPTN inst p.1).edges :=
        SimpleGraph.Walk.edges_bypass_subset_edges _ hp_use
      rw [SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at hedge
      obtain ⟨d', hd'_mem, hd'_edge⟩ := hedge
      obtain ⟨ℓ, hdℓ, har⟩ := mem_darts_cgnWalkToPTN inst p.1 hd'_mem
      have hℓ_mem : ℓ ∈ inst.linesOnEdge c := by
        rw [inst.mem_linesOnEdge_iff]
        have huse := DirectedLine.usesEdge_of_mem_darts hdℓ
        convert huse using 2
        exact hd'_edge.symm
      have hd_eq : d' = d_c ℓ hℓ_mem :=
        directedLine_dart_eq_of_edge_eq hdℓ (hd_c ℓ hℓ_mem) (hd'_edge.trans (hde_c ℓ hℓ_mem).symm)
      subst hd_eq
      exact ⟨ℓ, hℓ_mem, hℓ_mem, har⟩
    calc
      ∑ k : OD,
          ∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x0 k r +
        ∑ k : OD,
          ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x1 k r
        = ∑ k : OD,
            (∑ r ∈ (ptnDirectRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
              x0 k r +
            ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c),
              x1 k r) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ k : OD,
            ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ ptnRouteUsesEdge inst (proj p) c),
              x k p := Finset.sum_le_sum fun k _ ↦ hcov_agg k
      _ ≤ ∑ k : OD, ∑ ℓ ∈ inst.linesOnEdge c,
            ∑ p ∈ (cgnRouteFinset inst k).filter
              (fun p ↦ ∃ hℓ : ℓ ∈ inst.linesOnEdge c,
                cgnRunArrow inst ℓ (d_c ℓ hℓ) (hd_c ℓ hℓ) ∈ p.1.arrows),
              x k p := Finset.sum_le_sum fun k _ ↦ hsplit_c k
      _ = ∑ ℓ ∈ inst.linesOnEdge c, ∑ k : OD,
            ∑ p ∈ (cgnRouteFinset inst k).filter
              (fun p ↦ ∃ hℓ : ℓ ∈ inst.linesOnEdge c,
                cgnRunArrow inst ℓ (d_c ℓ hℓ) (hd_c ℓ hℓ) ∈ p.1.arrows),
              x k p := Finset.sum_comm
      _ ≤ ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ) := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          have hcapℓ := hcgncap ℓ (d_c ℓ hℓ) (hd_c ℓ hℓ)
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr ?_ fun _ _ ↦ rfl)) hcapℓ
          ext p
          simp [hℓ]
  have hreal : IsDirectRealizable inst x0 y := by
    refine ⟨w, hw_nonneg, fun k r _ ↦ ?_, fun ℓ c hc ↦ ?_⟩
    · simp only [w, x0]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, mem_directSupportingLines_iff]
        constructor
        · rintro ⟨ℓ, _, h1, h2, h3, _⟩
          exact ⟨h1, h2, h3⟩
        · intro ⟨h1, hz, hpr⟩
          obtain ⟨ℓ, hlast, hsup, _⟩ := cgnRoute_direct_of_transfers_eq_zero inst p hz
          exact ⟨ℓ, hpr ▸ hsup, h1, hz, hpr, hlast⟩
      · intro ℓ₁ _ ℓ₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
          rw [Finset.mem_filter] at hp₁ hp₂
          exact hne (Option.some.inj (hp₁.2.2.2.symm.trans hp₂.2.2.2))
    · rw [inst.mem_lineEdgeFinset_iff] at hc
      obtain ⟨d_c, hd_c, hde_c⟩ := DirectedLine.mem_darts_or_symm_of_usesEdge hc
      have hsub_k : ∀ k : OD,
          ∑ r ∈ (ptnDirectRouteFinset inst k).filter
            (fun r ↦ ptnRouteUsesEdge inst r c ∧ SupportsDirectRoute inst ℓ r), w k r ℓ ≤
            ∑ p ∈ (cgnRouteFinset inst k).filter
              (fun p ↦ cgnRunArrow inst ℓ d_c hd_c ∈ p.1.arrows), x k p := by
        intro k
        simp only [w]
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ hx_nonneg k p
          intro p hp
          rw [Finset.mem_biUnion] at hp
          obtain ⟨r, hr, hp⟩ := hp
          rw [Finset.mem_filter] at hr hp
          rw [Finset.mem_filter]
          refine ⟨hp.1, ?_⟩
          obtain ⟨ℓ', hlast', _, hdarts'⟩ := cgnRoute_direct_of_transfers_eq_zero inst p hp.2.1
          have hℓeq : ℓ' = ℓ := Option.some.inj (hlast'.symm.trans hp.2.2.2)
          subst hℓeq
          have huse_proj : ptnRouteUsesEdge inst (proj p) c := hp.2.2.1 ▸ hr.2.1
          rw [ptnRouteUsesEdge_def, SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at huse_proj
          obtain ⟨d', hd'_mem, hd'_edge⟩ := huse_proj
          obtain ⟨hd'ℓ, har'⟩ := hdarts' d' hd'_mem
          have hd_eq : d' = d_c :=
            directedLine_dart_eq_of_edge_eq hd'ℓ hd_c (hd'_edge.trans hde_c.symm)
          subst hd_eq
          exact har'
        · intro r₁ _ r₂ _ hne
          exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
            rw [Finset.mem_filter] at hp₁ hp₂
            exact hne (hp₁.2.2.1.symm.trans hp₂.2.2.1)
      calc
        ∑ k : OD, ∑ r ∈ (ptnDirectRouteFinset inst k).filter
            (fun r ↦ ptnRouteUsesEdge inst r c ∧ SupportsDirectRoute inst ℓ r), w k r ℓ
          ≤ ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter
              (fun p ↦ cgnRunArrow inst ℓ d_c hd_c ∈ p.1.arrows), x k p :=
            Finset.sum_le_sum fun k _ ↦ hsub_k k
        _ ≤ inst.lineCap ℓ * (y ℓ : ℝ) := by
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr (by ext p; simp) fun _ _ ↦ rfl)) (hcgncap ℓ d_c hd_c)
  have hbdc : IsPTNBDCFeasible inst x0 x1 u y z :=
    ⟨hx0_nonneg, hx1_nonneg, hu_nonneg, hdem_fdc, hreal.basicDirectCapacity inst haggcap, hcgn.2⟩
  have hfdc : IsPTNFDCFeasible inst x0 x1 u y z := ⟨hbdc, hreal⟩
  have hobj : ptnDCObj inst x0 x1 u ≤ cgnObj inst x u := by
    rw [ptnDCObj_def, cgnObj_def]
    refine add_le_add ?_ le_rfl
    have h0_obj :
        ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, inst.ptnPathTime r * x0 k r ≤
          ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ cgnRouteTransfers inst p = 0),
            cgnRouteTime inst p * x k p := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [x0, Finset.mul_sum]
      have hrewrite :
          ∑ r ∈ ptnDirectRouteFinset inst k,
            ∑ p ∈ (cgnRouteFinset inst k).filter
              (fun p ↦ cgnRouteTransfers inst p = 0 ∧ proj p = r),
              inst.ptnPathTime r * x k p =
          ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ cgnRouteTransfers inst p = 0),
            inst.ptnPathTime (proj p) * x k p := by
        calc
          ∑ r ∈ ptnDirectRouteFinset inst k,
              ∑ p ∈ (cgnRouteFinset inst k).filter
                (fun p ↦ cgnRouteTransfers inst p = 0 ∧ proj p = r),
                inst.ptnPathTime r * x k p
            = ∑ r ∈ ptnDirectRouteFinset inst k,
                ∑ p ∈ ((cgnRouteFinset inst k).filter (fun p ↦ cgnRouteTransfers inst p = 0)).filter
                  (fun p ↦ proj p = r),
                  inst.ptnPathTime (proj p) * x k p := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun p hp ↦ ?_
              · ext p
                simp only [Finset.mem_filter, and_assoc]
              · rw [Finset.mem_filter] at hp
                rw [hp.2]
          _ = ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ cgnRouteTransfers inst p = 0),
                inst.ptnPathTime (proj p) * x k p :=
              Finset.sum_fiberwise_of_maps_to (g := proj) (fun p hp ↦ by
                rw [Finset.mem_filter] at hp
                rw [mem_ptnDirectRouteFinset_iff]
                obtain ⟨ℓ, _, hsup, _⟩ := cgnRoute_direct_of_transfers_eq_zero inst p hp.2
                exact ⟨ℓ, hsup⟩) _
      rw [hrewrite]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      refine mul_le_mul_of_nonneg_right ?_ (hx_nonneg k p)
      rw [cgnRouteTime_def, hp.2, Nat.cast_zero, mul_zero, add_zero]
      exact ptnPathTime_cgnWalkToPTN_le inst p
    have h1_obj :
        ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k,
            (inst.transferPenalty + inst.ptnPathTime r) * x1 k r ≤
          ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ 0 < cgnRouteTransfers inst p),
            cgnRouteTime inst p * x k p := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [x1, Finset.mul_sum]
      have hrewrite :
          ∑ r ∈ ptnRouteFinset inst k,
            ∑ p ∈ (cgnRouteFinset inst k).filter
              (fun p ↦ 0 < cgnRouteTransfers inst p ∧ proj p = r),
              (inst.transferPenalty + inst.ptnPathTime r) * x k p =
          ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ 0 < cgnRouteTransfers inst p),
            (inst.transferPenalty + inst.ptnPathTime (proj p)) * x k p := by
        calc
          ∑ r ∈ ptnRouteFinset inst k,
              ∑ p ∈ (cgnRouteFinset inst k).filter
                (fun p ↦ 0 < cgnRouteTransfers inst p ∧ proj p = r),
                (inst.transferPenalty + inst.ptnPathTime r) * x k p
            = ∑ r ∈ ptnRouteFinset inst k,
                ∑ p ∈ ((cgnRouteFinset inst k).filter (fun p ↦ 0 < cgnRouteTransfers inst p)).filter
                  (fun p ↦ proj p = r),
                  (inst.transferPenalty + inst.ptnPathTime (proj p)) * x k p := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun p hp ↦ ?_
              · ext p
                simp only [Finset.mem_filter, and_assoc]
              · rw [Finset.mem_filter] at hp
                rw [hp.2]
          _ = ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ 0 < cgnRouteTransfers inst p),
                (inst.transferPenalty + inst.ptnPathTime (proj p)) * x k p :=
              Finset.sum_fiberwise_of_maps_to (g := proj)
                (fun p _ ↦ mem_ptnRouteFinset inst _) _
      rw [hrewrite]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      refine mul_le_mul_of_nonneg_right ?_ (hx_nonneg k p)
      rw [cgnRouteTime_def]
      have htr : (1 : ℝ) ≤ (cgnRouteTransfers inst p : ℝ) := by exact_mod_cast hp.2
      have hpen : inst.transferPenalty ≤ inst.transferPenalty * (cgnRouteTransfers inst p : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left htr inst.transferPenalty_nonneg
      have hpt : inst.ptnPathTime (proj p) ≤ cgnRunningTime inst p :=
        ptnPathTime_cgnWalkToPTN_le inst p
      linarith
    calc
      ∑ k : OD, ∑ r ∈ ptnDirectRouteFinset inst k, inst.ptnPathTime r * x0 k r +
          ∑ k : OD, ∑ r ∈ ptnRouteFinset inst k,
            (inst.transferPenalty + inst.ptnPathTime r) * x1 k r
        ≤ ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ cgnRouteTransfers inst p = 0),
            cgnRouteTime inst p * x k p +
          ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ 0 < cgnRouteTransfers inst p),
            cgnRouteTime inst p * x k p := add_le_add h0_obj h1_obj
      _ = ∑ k : OD, ∑ p ∈ cgnRouteFinset inst k, cgnRouteTime inst p * x k p := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases h0 : cgnRouteTransfers inst p = 0
          · simp [h0]
          · have hpos : 0 < cgnRouteTransfers inst p := Nat.pos_of_ne_zero h0
            simp [h0, hpos]
  exact (ptnFDCOptVal_le_of_feasible inst hfdc).trans hobj

end PTNFDCToCGN

end Papers.arxiv_2606_24386
