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
# DPTN Projection, Transfer Decomposition, and `z(PTN) <= z(DPTN)`

Formalizes the projection of direction-expanded PTN (DPTN) routes onto the undirected PTN, the
transfer decomposition and zero-transfer characterization of DPTN routes, and the first DPTN
hierarchy inequality `z(PTN) <= z(DPTN)` for *Line Planning at Scale: Models, Methods, and
Insights* (`arXiv:2606.24386`).

## Main declarations

- `dptnVertexStation`, `dptnRunArrow`, `dptnDwellArrow`, `dptnIsTransferArc`,
  `dptnRunningArcTime`, `dptnRunningTime`, `dptnRouteTransfers`, `dptnIsBoardOrAlight`.
- `dptnRouteTime_eq_running_add_transfers`, `dptnRouteTransfers_eq_zero_iff_no_transfer`,
  `dptnRouteTransfers_eq_zero_iff_rd_or_access`, `dptnRouteTime_eq_running_of_transfers_eq_zero`,
  `dptnRunningTime_add_penalty_le_of_transfers_pos`.
- `dptnWalkToPTN`, `ptnPathTime_dptnWalkToPTN_le`, `disjoint_dptnLines_run_symm`,
  `ptnOptVal_le_dptnOptVal`.

## Source correspondence

- `Sections/4Models.tex` (Section 4.3 `ss:comp`): `dptnVertexStation`, `dptnWalkToPTN`,
  `ptnPathTime_dptnWalkToPTN_le`, `disjoint_dptnLines_run_symm`, `ptnOptVal_le_dptnOptVal`.
- `Sections/6Results.tex` (Section 6.1, Implementation details): `dptnRouteTransfers`,
  `dptnRouteTime_eq_running_add_transfers`, `dptnRouteTransfers_eq_zero_iff_rd_or_access`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### Shared helper lemmas -/

section Helpers

/-- Pushforward of a filtered sum along a map `f : α → β`. -/
lemma sum_filter_pushforward {α β : Type*} [DecidableEq β] (sa : Finset α) (sb : Finset β)
    (f : α → β) (hf : ∀ a ∈ sa, f a ∈ sb) (P : β → Prop) [DecidablePred P]
    [DecidablePred (fun a ↦ P (f a))] (g : α → ℝ) :
    ∑ b ∈ sb.filter P, ∑ a ∈ sa.filter (fun a ↦ f a = b), g a =
      ∑ a ∈ sa.filter (fun a ↦ P (f a)), g a := by
  refine (Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans
    (Finset.sum_fiberwise_of_maps_to (g := f)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨hf a (Finset.mem_filter.mp ha).1,
        (Finset.mem_filter.mp ha).2⟩) _)
  ext a; simp only [Finset.mem_filter] at hb ⊢
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hb.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Pushforward cost inequality when `cb (f a) ≤ ca a` and weights `g a ≥ 0`. -/
lemma sum_cost_pushforward_le {α β : Type*} [DecidableEq β] (sa : Finset α) (sb : Finset β)
    (f : α → β) (hf : ∀ a ∈ sa, f a ∈ sb) (cb : β → ℝ) (ca : α → ℝ) (g : α → ℝ)
    (hg : ∀ a ∈ sa, 0 ≤ g a) (hc : ∀ a ∈ sa, cb (f a) ≤ ca a) :
    ∑ b ∈ sb, cb b * (∑ a ∈ sa.filter (fun a ↦ f a = b), g a) ≤ ∑ a ∈ sa, ca a * g a := by
  have hrw : ∑ b ∈ sb, cb b * (∑ a ∈ sa.filter (fun a ↦ f a = b), g a) =
      ∑ a ∈ sa, cb (f a) * g a := by
    simp only [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_).trans
      (Finset.sum_fiberwise_of_maps_to (g := f) hf _)
    rw [(Finset.mem_filter.mp ha).2]
  rw [hrw]; exact Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right (hc a ha) (hg a ha)

/-- Covering bound for a sum over a union of predicates indexed by `i ∈ I`. -/
lemma sum_cap_biUnion_le {OD ι : Type*} [Fintype OD] {R : OD → Type*}
    (s : ∀ k, Finset (R k)) (I : Finset ι) (P : ∀ k, R k → Prop) [∀ k, DecidablePred (P k)]
    (Q : ι → ∀ k, R k → Prop) [∀ i k, DecidablePred (Q i k)]
    (x : ∀ k, R k → ℝ) (hx : ∀ k r, 0 ≤ x k r) (cap : ι → ℝ)
    (hcov : ∀ k, ∀ r ∈ s k, P k r → ∃ i ∈ I, Q i k r)
    (hbound : ∀ i ∈ I, ∑ k : OD, ∑ r ∈ (s k).filter (Q i k), x k r ≤ cap i) :
    ∑ k : OD, ∑ r ∈ (s k).filter (P k), x k r ≤ ∑ i ∈ I, cap i :=
  calc
    _ ≤ ∑ k : OD, ∑ i ∈ I, ∑ r ∈ (s k).filter (Q i k), x k r :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [Finset.sum_filter]
        have hrw : ∑ i ∈ I, ∑ r ∈ (s k).filter (Q i k), x k r =
            ∑ r ∈ s k, ∑ i ∈ I, if Q i k r then x k r else 0 := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
        rw [hrw]; refine Finset.sum_le_sum fun r hr ↦ ?_
        have hnn : ∀ j, 0 ≤ if Q j k r then x k r else 0 := fun j ↦ by
          split_ifs <;> [exact hx k r; exact le_rfl]
        split_ifs with hp
        · obtain ⟨i, hi, hqi⟩ := hcov k r hr hp
          simpa [hqi] using Finset.single_le_sum (f := fun j ↦ if Q j k r then x k r else 0)
            (fun j _ ↦ hnn j) hi
        · exact Finset.sum_nonneg fun j _ ↦ hnn j
    _ = ∑ i ∈ I, ∑ k : OD, ∑ r ∈ (s k).filter (Q i k), x k r := Finset.sum_comm
    _ ≤ ∑ i ∈ I, cap i := Finset.sum_le_sum hbound

/-- Nonnegative weights summed over a sublist are at most the sum over the ambient list. -/
lemma list_sum_map_le_of_sublist {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂)
    (f : α → ℝ) (hf : ∀ a ∈ l₂, 0 ≤ f a) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hf a List.mem_cons_self, ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)]
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)]

private noncomputable def ptnWalkTime {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) {u v : S} (w : inst.ptn.Walk u v) : ℝ := by
  classical
  exact (w.edges.map fun e ↦ if h : e ∈ inst.ptn.edgeSet then inst.connTime ⟨e, h⟩ else 0).sum

private lemma ptnWalkTime_concat {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) {u v x : S} (w : inst.ptn.Walk u v)
    (h : inst.ptn.Adj v x) :
    ptnWalkTime inst (w.concat h) = ptnWalkTime inst w + inst.connTime ⟨s(v, x), h⟩ := by
  classical
  have he : s(v, x) ∈ inst.ptn.edgeSet := h
  simp [ptnWalkTime, SimpleGraph.Walk.edges_concat, he]

private lemma ptnPathTime_toPath_le {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) [DecidableEq S] {u v : S} (w : inst.ptn.Walk u v) :
    inst.ptnPathTime w.toPath ≤ ptnWalkTime inst w := by
  classical
  rw [LinePlanningInstance.ptnPathTime_def]
  change (w.bypass.edges.map _).sum ≤ (w.edges.map _).sum
  exact list_sum_map_le_of_sublist w.edges_bypass_sublist_edges _ fun e _ ↦ by
    split_ifs with he <;> [exact inst.connTime_nonneg ⟨e, he⟩; exact le_rfl]

/-- Two darts of the same directed line sharing an undirected edge are equal. -/
lemma directedLine_dart_eq_of_edge_eq {S : Type u} {G : SimpleGraph S}
    {ℓ : DirectedLine G} {d₁ d₂ : G.Dart}
    (h₁ : d₁ ∈ ℓ.darts) (h₂ : d₂ ∈ ℓ.darts) (he : d₁.edge = d₂.edge) : d₁ = d₂ :=
  ((SimpleGraph.dart_edge_eq_iff d₁ d₂).mp he).elim id fun hs ↦
    absurd (hs ▸ h₁) (ℓ.symm_notMem_darts h₂)

/-- Along a directed line `ℓ`, the support index of `d.snd` succeeds that of `d.fst`. -/
lemma directedLine_idxOf_snd {S : Type u} [DecidableEq S] {G : SimpleGraph S}
    (ℓ : DirectedLine G) {d : G.Dart} (hd : d ∈ ℓ.darts) :
    ℓ.support.idxOf d.snd = ℓ.support.idxOf d.fst + 1 := by
  rw [DirectedLine.darts_def] at hd; obtain ⟨m, hm, hdm⟩ := List.mem_iff_getElem.mp hd
  have hml : m < ℓ.walk.length := by simpa using hm
  have hlen : ℓ.walk.support.length = ℓ.walk.length + 1 := SimpleGraph.Walk.length_support _
  have hfst : ℓ.walk.support[m]'(by omega) = d.fst := by
    rw [← hdm, ℓ.walk.fst_darts_getElem hm]; simp [List.getElem_dropLast]
  have hsnd : ℓ.walk.support[m + 1]'(by omega) = d.snd := by
    rw [← hdm, ℓ.walk.snd_darts_getElem hm]; simp [List.getElem_tail]
  have hnd : ℓ.walk.support.Nodup := DirectedLine.support_def ℓ ▸ ℓ.support_nodup
  rw [DirectedLine.support_def, ← hfst, ← hsnd,
    hnd.idxOf_getElem m (by omega), hnd.idxOf_getElem (m + 1) (by omega)]

/-- A directed line has distinct source and destination stations. -/
lemma directedLine_src_ne_dst {S : Type u} {G : SimpleGraph S} (ℓ : DirectedLine G) :
    ℓ.src ≠ ℓ.dst := by
  intro heq
  have hlen : ℓ.walk.support.length = ℓ.walk.length + 1 := SimpleGraph.Walk.length_support _
  have hpos := ℓ.length_pos
  have h0 : ℓ.walk.support[0]'(by omega) = ℓ.src := by
    have h := SimpleGraph.Walk.head_support ℓ.walk
    rwa [List.head_eq_getElem_zero] at h
  have hlast : ℓ.walk.support[ℓ.walk.length]'(by omega) = ℓ.dst := by
    have h1 := SimpleGraph.Walk.getLast_support ℓ.walk; rw [List.getLast_eq_getElem] at h1
    have h2 : ℓ.walk.support.length - 1 = ℓ.walk.length := by omega
    simp only [← h2]; exact h1
  have hinj := List.nodup_iff_injective_getElem.mp (DirectedLine.support_def ℓ ▸ ℓ.support_nodup)
  have : 0 = ℓ.walk.length := congrArg Fin.val (@hinj ⟨0, by omega⟩ ⟨ℓ.walk.length, by omega⟩
    (h0.trans (heq.trans hlast.symm)))
  omega

end Helpers

/-! ### DPTN Projection, Transfer Decomposition, and `PTN <= DPTN` -/

section DPTNToPTN

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Station in `S` underlying a vertex of the direction-expanded PTN. -/
abbrev dptnVertexStation : DPTNVertex inst → S
  | .od s => s
  | .trv s _ _ _ => s

/-- The station of an OD vertex `.od s` is `s`. -/
theorem dptnVertexStation_od (s : S) : dptnVertexStation inst (.od s) = s := rfl

/-- The station of a travel vertex `.trv s c hc k` is `s`. -/
theorem dptnVertexStation_trv (s : S) (c : inst.ptn.edgeSet) (hc : s ∈ c.1)
    (k : DPTNStopKind) : dptnVertexStation inst (.trv s c hc k) = s := rfl

/-- Canonical running arrow in the DPTN associated with PTN dart `d`. -/
@[expose] def dptnRunArrow (d : inst.ptn.Dart) : Σ a b : DPTNVertex inst, DPTNHom inst a b :=
  ⟨.trv d.fst ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_left d.fst d.snd) .dep,
   .trv d.snd ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_right d.fst d.snd) .arr, DPTNHom.run d⟩

/-- Unfolding lemma for `dptnRunArrow`. -/
lemma dptnRunArrow_def (d : inst.ptn.Dart) :
    dptnRunArrow inst d =
      ⟨.trv d.fst ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_left d.fst d.snd) .dep,
       .trv d.snd ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_right d.fst d.snd) .arr, DPTNHom.run d⟩ := by
  rfl

/-- Canonical dwelling arrow in the DPTN at station `s` from connection `c₁` to `c₂`. -/
@[expose] def dptnDwellArrow (s : S) (c₁ c₂ : inst.ptn.edgeSet) (hc₁ : s ∈ c₁.1) (hc₂ : s ∈ c₂.1)
    (hne : c₁ ≠ c₂) : Σ a b : DPTNVertex inst, DPTNHom inst a b :=
  ⟨.trv s c₁ hc₁ .arr, .trv s c₂ hc₂ .dep, DPTNHom.dwell s c₁ c₂ hc₁ hc₂ hne⟩

/-- Unfolding lemma for `dptnDwellArrow`. -/
lemma dptnDwellArrow_def (s : S) (c₁ c₂ : inst.ptn.edgeSet) (hc₁ : s ∈ c₁.1) (hc₂ : s ∈ c₂.1)
    (hne : c₁ ≠ c₂) :
    dptnDwellArrow inst s c₁ c₂ hc₁ hc₂ hne =
      ⟨.trv s c₁ hc₁ .arr, .trv s c₂ hc₂ .dep, DPTNHom.dwell s c₁ c₂ hc₁ hc₂ hne⟩ := by rfl

/-- Boolean indicator selecting transfer arcs `\mathcal{E}^T` in `G^{\text{DPTN}}`. -/
def dptnIsTransferArc : (Σ a b : DPTNVertex inst, DPTNHom inst a b) → Bool
  | ⟨.trv _ _ _ .arr, .trv _ _ _ .dep, e⟩ => match e.2 with | .dwell => false | .transfer => true
  | _ => false

/-- Unfolding lemma for `dptnIsTransferArc`. -/
lemma dptnIsTransferArc_def (a : Σ u v : DPTNVertex inst, DPTNHom inst u v) :
    dptnIsTransferArc inst a = match a with
      | ⟨.trv _ _ _ .arr, .trv _ _ _ .dep, e⟩ =>
        match e.2 with | .dwell => false | .transfer => true
      | _ => false := by rfl

/-- Running-only DPTN arc travel time assignment (connection times on running arcs, zero
elsewhere). -/
noncomputable def dptnRunningArcTime : TauCeti.Assignment (DPTNHom inst) ℝ
  | .trv _ c _ .dep, .trv _ _ _ .arr, _ => inst.connTime c
  | _, _, _ => 0

/-- Unfolding lemma for `dptnRunningArcTime`. -/
lemma dptnRunningArcTime_def {u v : DPTNVertex inst} (e : DPTNHom inst u v) :
    dptnRunningArcTime inst e = match u, v, e with
      | .trv _ c _ .dep, .trv _ _ _ .arr, _ => inst.connTime c | _, _, _ => 0 := by rfl

/-- Total running time of a DPTN route along running arcs. -/
noncomputable def dptnRunningTime {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) : ℝ :=
  TauCeti.walkCost (dptnRunningArcTime inst) q.1

/-- Unfolding lemma for `dptnRunningTime`. -/
lemma dptnRunningTime_def {o d : S} (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) :
    dptnRunningTime inst q = TauCeti.walkCost (dptnRunningArcTime inst) q.1 := by rfl

/-- Number of transfer arcs (`DPTNHom.isTransfer`) traversed by a DPTN route `q`. -/
def dptnRouteTransfers {o d : S} (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) : ℕ :=
  (q.1.arrows.filter (dptnIsTransferArc inst)).length

/-- Unfolding lemma for `dptnRouteTransfers`. -/
lemma dptnRouteTransfers_def {o d : S} (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) :
    dptnRouteTransfers inst q = (q.1.arrows.filter (dptnIsTransferArc inst)).length := by rfl

/-- Exhaustive five-case eliminator for arcs `DPTNHom inst u v`. -/
lemma dptnHom_cases {P : ∀ {u v : DPTNVertex inst}, DPTNHom inst u v → Prop}
    (hboard : ∀ s c hc, P (DPTNHom.board s c hc))
    (halight : ∀ s c hc, P (DPTNHom.alight s c hc))
    (hrun : ∀ d, P (DPTNHom.run d))
    (hdwell : ∀ s c₁ c₂ hc₁ hc₂ hne, P (DPTNHom.dwell s c₁ c₂ hc₁ hc₂ hne))
    (htrans : ∀ s c₁ c₂ hc₁ hc₂ hne, P (DPTNHom.transfer s c₁ c₂ hc₁ hc₂ hne))
    {u v : DPTNVertex inst} (e : DPTNHom inst u v) : P e := by
  cases u with
  | od s => cases v with
    | od _ => exact PEmpty.elim e
    | trv _ c hc k => cases k with
      | arr => exact PEmpty.elim e | dep => rcases e with ⟨rfl⟩; exact hboard s c hc
  | trv s c hc k => cases k with
    | dep => cases v with
      | od _ => exact PEmpty.elim e
      | trv s' _ _ k' => cases k' with
        | dep => exact PEmpty.elim e
        | arr =>
          rcases e with ⟨⟨rfl, hadj, hsc⟩⟩; rcases c with ⟨_, _⟩; dsimp at hsc; subst hsc
          exact hrun ⟨(s, s'), hadj⟩
    | arr => cases v with
      | od _ => rcases e with ⟨rfl⟩; exact halight s c hc
      | trv _ c' hc' k' => cases k' with
        | arr => exact PEmpty.elim e
        | dep => rcases e with ⟨⟨⟨rfl, hne⟩⟩, mk⟩; cases mk with
          | dwell => exact hdwell s c c' hc hc' hne | transfer => exact htrans s c c' hc hc' hne

private lemma dptnArcTime_eq_add_transfer {u v : DPTNVertex inst} (e : DPTNHom inst u v) :
    dptnArcTime inst e = dptnRunningArcTime inst e +
      if dptnIsTransferArc inst ⟨u, v, e⟩ then inst.transferPenalty else 0 :=
  dptnHom_cases inst (P := fun {u v} e ↦ dptnArcTime inst e = dptnRunningArcTime inst e +
    if dptnIsTransferArc inst ⟨u, v, e⟩ then inst.transferPenalty else 0)
    (fun _ _ _ ↦ by simp [dptnRunningArcTime, dptnIsTransferArc])
    (fun _ _ _ ↦ by simp [dptnRunningArcTime, dptnIsTransferArc])
    (fun _ ↦ by simp [dptnRunningArcTime, dptnIsTransferArc])
    (fun s c₁ c₂ hc₁ hc₂ hne ↦ by
      have h0 : dptnIsTransferArc inst ⟨_, _, DPTNHom.dwell s c₁ c₂ hc₁ hc₂ hne⟩ = false := rfl
      simp [h0, dptnRunningArcTime])
    (fun s c₁ c₂ hc₁ hc₂ hne ↦ by
      have h1 : dptnIsTransferArc inst ⟨_, _, DPTNHom.transfer s c₁ c₂ hc₁ hc₂ hne⟩ = true := rfl
      simp [h1, dptnRunningArcTime]) e

/-- `dptnIsTransferArc` reflects `DPTNHom.isTransfer`. -/
theorem dptnIsTransferArc_eq_true_iff (a : Σ u v : DPTNVertex inst, DPTNHom inst u v) :
    dptnIsTransferArc inst a = true ↔ DPTNHom.isTransfer a.2.2 := by
  rcases a with ⟨u, v, e⟩
  exact dptnHom_cases inst (P := fun {u v} e ↦
    dptnIsTransferArc inst ⟨u, v, e⟩ = true ↔ DPTNHom.isTransfer e)
    (fun _ _ _ ↦ by rw [DPTNHom.isTransfer_def]; simp [dptnIsTransferArc])
    (fun _ _ _ ↦ by rw [DPTNHom.isTransfer_def]; simp [dptnIsTransferArc])
    (fun _ ↦ by rw [DPTNHom.isTransfer_def]; simp [dptnIsTransferArc])
    (fun s c₁ c₂ hc₁ hc₂ hne ↦ by
      have h0 : dptnIsTransferArc inst ⟨_, _, DPTNHom.dwell s c₁ c₂ hc₁ hc₂ hne⟩ = false := rfl
      rw [h0, DPTNHom.isTransfer_def]; exact ⟨Bool.noConfusion, DPTNMoveKind.noConfusion⟩)
    (fun s c₁ c₂ hc₁ hc₂ hne ↦ by
      have h1 : dptnIsTransferArc inst ⟨_, _, DPTNHom.transfer s c₁ c₂ hc₁ hc₂ hne⟩ = true := rfl
      simp [h1]) e

private lemma walkCost_dptnArcTime_eq {a b : DPTNVertex inst}
    (q : TauCeti.ArrowWalk (DPTNHom inst) a b) :
    TauCeti.walkCost (dptnArcTime inst) q = TauCeti.walkCost (dptnRunningArcTime inst) q +
      inst.transferPenalty * ((q.arrows.filter (dptnIsTransferArc inst)).length : ℝ) := by
  induction q with
  | nil => simp
  | @cons x y q e ih =>
    change TauCeti.walkCost (dptnArcTime inst) (TauCeti.ArrowWalk.cons q e) = _
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.ArrowWalk.arrows_cons,
      List.filter_append, List.length_append, ih, dptnArcTime_eq_add_transfer inst e]
    cases h : dptnIsTransferArc inst ⟨x, y, e⟩ <;> simp [h] <;> ring

/-- Total travel time of a DPTN route equals its running time plus `\sigma` per transfer arc. -/
theorem dptnRouteTime_eq_running_add_transfers {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) :
    dptnRouteTime inst q =
      dptnRunningTime inst q + inst.transferPenalty * (dptnRouteTransfers inst q : ℝ) := by
  rw [dptnRouteTime_def, dptnRunningTime_def, dptnRouteTransfers_def]
  exact walkCost_dptnArcTime_eq inst q.1

/-- Project a DPTN directed walk to an undirected walk in the PTN by keeping running arcs and
contracting boarding, alighting, dwelling, and transfer arcs. -/
def dptnWalkToPTN {a : DPTNVertex inst} :
    ∀ {b : DPTNVertex inst}, TauCeti.ArrowWalk (DPTNHom inst) a b →
      inst.ptn.Walk (dptnVertexStation inst a) (dptnVertexStation inst b)
  | _, .nil _ => .nil
  | b, .cons (t := x) q e =>
    match x, b, e with
    | .od _, .trv _ _ _ .dep, e => (dptnWalkToPTN q).copy rfl e.down
    | .trv _ _ _ .arr, .od _, e => (dptnWalkToPTN q).copy rfl e.down
    | .trv _ _ _ .arr, .trv _ _ _ .dep, e => (dptnWalkToPTN q).copy rfl e.1.down.1
    | .trv _ _ _ .dep, .trv _ _ _ .arr, e => (dptnWalkToPTN q).concat e.down.2.1
    | .od _, .od _, e | .od _, .trv _ _ _ .arr, e | .trv _ _ _ .dep, .od _, e
    | .trv _ _ _ .arr, .trv _ _ _ .arr, e | .trv _ _ _ .dep, .trv _ _ _ .dep, e => PEmpty.elim e

/-- The projection of the empty DPTN walk is the empty PTN walk. -/
@[simp]
theorem dptnWalkToPTN_nil (a : DPTNVertex inst) :
    dptnWalkToPTN inst (TauCeti.ArrowWalk.nil a) = SimpleGraph.Walk.nil := by rfl

private lemma dptnWalkToPTN_props {a b : DPTNVertex inst}
    (q : TauCeti.ArrowWalk (DPTNHom inst) a b) :
    ptnWalkTime inst (dptnWalkToPTN inst q) = TauCeti.walkCost (dptnRunningArcTime inst) q ∧
    ∀ d ∈ (dptnWalkToPTN inst q).darts, dptnRunArrow inst d ∈ q.arrows := by
  induction q with
  | nil => exact ⟨by simp [ptnWalkTime], fun _ hd ↦ by simp at hd⟩
  | @cons x y q e ih =>
    have hnr : ∀ {x y : DPTNVertex inst} (e : DPTNHom inst x y)
        (q : TauCeti.ArrowWalk (DPTNHom inst) a x),
        (ptnWalkTime inst (dptnWalkToPTN inst q) = TauCeti.walkCost (dptnRunningArcTime inst) q ∧
          ∀ d ∈ (dptnWalkToPTN inst q).darts, dptnRunArrow inst d ∈ q.arrows) →
        ptnWalkTime inst (dptnWalkToPTN inst (q.cons e)) =
          ptnWalkTime inst (dptnWalkToPTN inst q) →
        (dptnWalkToPTN inst (q.cons e)).darts = (dptnWalkToPTN inst q).darts →
        dptnRunningArcTime inst e = 0 →
        ptnWalkTime inst (dptnWalkToPTN inst (q.cons e)) =
          TauCeti.walkCost (dptnRunningArcTime inst) (q.cons e) ∧
        ∀ d ∈ (dptnWalkToPTN inst (q.cons e)).darts, dptnRunArrow inst d ∈ (q.cons e).arrows := by
      intro _ _ e q ⟨ht, ha⟩ hwt hdts h0
      rw [TauCeti.walkCost_cons, TauCeti.ArrowWalk.arrows_cons, hwt, hdts, ht, h0, add_zero]
      exact ⟨rfl, fun d hd ↦ List.mem_append_left _ (ha d hd)⟩
    exact dptnHom_cases inst (P := fun {x y} e ↦ ∀ (q : TauCeti.ArrowWalk (DPTNHom inst) a x),
      (ptnWalkTime inst (dptnWalkToPTN inst q) = TauCeti.walkCost (dptnRunningArcTime inst) q ∧
        ∀ d ∈ (dptnWalkToPTN inst q).darts, dptnRunArrow inst d ∈ q.arrows) →
      ptnWalkTime inst (dptnWalkToPTN inst (q.cons e)) =
        TauCeti.walkCost (dptnRunningArcTime inst) (q.cons e) ∧
      ∀ d ∈ (dptnWalkToPTN inst (q.cons e)).darts, dptnRunArrow inst d ∈ (q.cons e).arrows)
      (fun _ _ _ q ih ↦ hnr _ q ih rfl rfl rfl) (fun _ _ _ q ih ↦ hnr _ q ih rfl rfl rfl)
      (fun _ q ⟨ht, ha⟩ ↦ by
        rw [TauCeti.walkCost_cons, TauCeti.ArrowWalk.arrows_cons]; dsimp [dptnWalkToPTN]
        refine ⟨by rw [ptnWalkTime_concat, ht, dptnRunningArcTime_def]; rfl, fun d hd ↦ ?_⟩
        rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hd
        exact hd.elim (fun h ↦ List.mem_append_left _ (ha d h))
          (fun h ↦ List.mem_append_right _ (List.mem_singleton.mpr (h ▸ rfl))))
      (fun _ _ _ _ _ _ q ih ↦ hnr _ q ih rfl rfl rfl)
      (fun _ _ _ _ _ _ q ih ↦ hnr _ q ih rfl rfl rfl) e q ih

/-- Any PTN route obtained by loop-erasing the projection of a DPTN route has travel time at most
the DPTN route's travel time. -/
theorem ptnPathTime_dptnWalkToPTN_le [DecidableEq S] {k : OD} (q : DPTNRoute inst k) :
    inst.ptnPathTime (dptnWalkToPTN inst q.1).toPath ≤ dptnRouteTime inst q := by
  rw [dptnRouteTime_eq_running_add_transfers, dptnRunningTime_def]
  have h1 := (ptnPathTime_toPath_le inst _).trans (le_of_eq (dptnWalkToPTN_props inst q.1).1)
  have h2 := mul_nonneg inst.transferPenalty_nonneg (Nat.cast_nonneg (dptnRouteTransfers inst q))
  linarith

/-- The sets of lines traversing opposite running arcs `d` and `d.symm` in the DPTN are disjoint,
since no simple directed line traverses both orientations of an edge. -/
theorem disjoint_dptnLines_run_symm [Fintype L] (d : inst.ptn.Dart) :
    Disjoint (dptnLines inst (DPTNHom.run d)) (dptnLines inst (DPTNHom.run d.symm)) := by
  refine Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ ?_
  rw [mem_dptnLines_run_iff] at h1 h2; exact (inst.line ℓ).symm_notMem_darts h1 h2

/-- Every feasible `DPTN` solution projects to a feasible `PTN` solution of no greater objective
value (`z(PTN) <= z(DPTN)`). -/
theorem ptnOptVal_le_dptnOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : ptnOptVal inst ≤ dptnOptVal inst := by
  classical
  refine le_csInf ⟨_, _, _, _, _, isDPTNFeasible_zero inst, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, hdptn, rfl⟩
  rw [isDPTNFeasible_def] at hdptn; obtain ⟨hx0, hu0, hdem, hcap, hlp⟩ := hdptn
  rw [isDPTNCapacity_def] at hcap
  let proj : ∀ {k : OD}, DPTNRoute inst k → PTNRoute inst k := fun q ↦
    (dptnWalkToPTN inst q.1).toPath
  let x' : ∀ k : OD, PTNRoute inst k → ℝ := fun k r ↦
    ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ proj q = r), x k q
  have hcap' : ∀ c : inst.ptn.edgeSet,
      ∑ k : OD, ∑ r ∈ (ptnRouteFinset inst k).filter (fun r ↦ ptnRouteUsesEdge inst r c), x' k r ≤
        ∑ ℓ ∈ inst.linesOnEdge c, inst.lineCap ℓ * (y ℓ : ℝ) := by
    intro ⟨e, he⟩; induction e using Sym2.ind with
    | _ u₀ v₀ =>
      let d₀ : inst.ptn.Dart := ⟨(u₀, v₀), he⟩
      have hcap_d : ∀ d : inst.ptn.Dart,
          ∑ k : OD, ∑ q ∈ (dptnRouteFinset inst k).filter
            (fun q ↦ dptnRunArrow inst d ∈ q.1.arrows), x k q ≤
            ∑ ℓ ∈ dptnLines inst (DPTNHom.run d), inst.lineCap ℓ * (y ℓ : ℝ) := fun d ↦
        (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl).trans_le
          (hcap (dptnRunArrow inst d) (DPTNHom.isRD_run d))
      calc
        _ = ∑ k : OD, ∑ q ∈ (dptnRouteFinset inst k).filter
              (fun q ↦ ptnRouteUsesEdge inst (proj q) ⟨s(u₀, v₀), he⟩), x k q :=
            Finset.sum_congr rfl fun k _ ↦
              sum_filter_pushforward _ _ proj (fun q _ ↦ mem_ptnRouteFinset inst _) _ (x k)
        _ ≤ ∑ k : OD, ∑ q ∈ (dptnRouteFinset inst k).filter
              (fun q ↦ dptnRunArrow inst d₀ ∈ q.1.arrows), x k q +
            ∑ k : OD, ∑ q ∈ (dptnRouteFinset inst k).filter
              (fun q ↦ dptnRunArrow inst d₀.symm ∈ q.1.arrows), x k q := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
            simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun q _ ↦ ?_
            split_ifs with hp h1 h2 h2 <;> try linarith [hx0 k q]
            exfalso; rw [ptnRouteUsesEdge_def] at hp
            have hmem_map := SimpleGraph.Walk.edges_eq_map_darts _ ▸
              SimpleGraph.Walk.edges_bypass_subset_edges _ hp
            obtain ⟨d', hd'_mem, hd'_edge⟩ := List.mem_map.mp hmem_map
            have hmem := (dptnWalkToPTN_props inst q.1).2 d' hd'_mem
            rcases (SimpleGraph.dart_edge_eq_iff d' d₀).mp hd'_edge with rfl | rfl
            · exact h1 hmem
            · exact h2 hmem
        _ ≤ ∑ ℓ ∈ dptnLines inst (DPTNHom.run d₀) ∪ dptnLines inst (DPTNHom.run d₀.symm),
              inst.lineCap ℓ * (y ℓ : ℝ) := by
            rw [Finset.sum_union (disjoint_dptnLines_run_symm inst d₀)]
            exact add_le_add (hcap_d d₀) (hcap_d d₀.symm)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ by
            rw [Finset.mem_union, mem_dptnLines_run_iff, mem_dptnLines_run_iff] at hℓ
            rw [inst.mem_linesOnEdge_iff]
            exact hℓ.elim DirectedLine.usesEdge_of_mem_darts fun h2 ↦
              (Subtype.ext (SimpleGraph.Dart.edge_symm d₀) :
                (⟨d₀.symm.edge, d₀.symm.edge_mem⟩ : inst.ptn.edgeSet) = ⟨s(u₀, v₀), he⟩) ▸
                DirectedLine.usesEdge_of_mem_darts h2)
            fun ℓ _ _ ↦ mul_nonneg (inst.lineCap_nonneg ℓ) (Nat.cast_nonneg _)
  have hfeas : IsPTNFeasible inst x' u y z := (isPTNFeasible_iff inst x' u y z).mpr
    ⟨fun k r ↦ Finset.sum_nonneg fun q _ ↦ hx0 k q, hu0, fun k ↦ by
      rw [Finset.sum_fiberwise_of_maps_to (g := proj) (fun q _ ↦ mem_ptnRouteFinset inst _) _]
      exact hdem k, hcap', hlp⟩
  refine (ptnOptVal_le_of_feasible inst hfeas).trans ?_
  rw [ptnObj_def, dptnObj_def]
  exact add_le_add (Finset.sum_le_sum fun k _ ↦ sum_cost_pushforward_le _ _ proj
    (fun q _ ↦ mem_ptnRouteFinset inst _) _ _ (x k) (fun q _ ↦ hx0 k q)
    (fun q _ ↦ ptnPathTime_dptnWalkToPTN_le inst q)) le_rfl

end DPTNToPTN

/-! ### DPTN Zero-Transfer Characterization (Section 6) -/

section DPTNTransferCharacterization

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Predicate selecting boarding or alighting (access) arcs `\mathcal{E}^A` of `G^{\text{DPTN}}`.
-/
def dptnIsBoardOrAlight {a b : DPTNVertex inst} (_ : DPTNHom inst a b) : Prop :=
  match a, b with
  | .od _, .trv _ _ _ .dep | .trv _ _ _ .arr, .od _ => True
  | _, _ => False

/-- Unfolding lemma for `dptnIsBoardOrAlight`. -/
lemma dptnIsBoardOrAlight_def {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    dptnIsBoardOrAlight inst e = match a, b with
      | .od _, .trv _ _ _ .dep | .trv _ _ _ .arr, .od _ => True | _, _ => False := by rfl

private lemma dptnHom_not_isTransfer_iff {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    ¬ DPTNHom.isTransfer e ↔ DPTNHom.isRD e ∨ dptnIsBoardOrAlight inst e :=
  dptnHom_cases inst (P := fun e ↦
    ¬ DPTNHom.isTransfer e ↔ DPTNHom.isRD e ∨ dptnIsBoardOrAlight inst e)
    (fun _ _ _ ↦ by rw [DPTNHom.isTransfer_def, dptnIsBoardOrAlight_def]; simp)
    (fun _ _ _ ↦ by rw [DPTNHom.isTransfer_def, dptnIsBoardOrAlight_def]; simp)
    (fun d ↦ by rw [DPTNHom.isTransfer_def]; simp [DPTNHom.isRD_run d])
    (fun s c₁ c₂ hc₁ hc₂ hne ↦ by
      rw [DPTNHom.isTransfer_def]
      exact ⟨fun _ ↦ Or.inl (DPTNHom.isRD_dwell s c₁ c₂ hc₁ hc₂ hne),
        fun _ h ↦ DPTNMoveKind.noConfusion h⟩)
    (fun _ _ _ _ _ _ ↦ by
      simp [DPTNHom.isTransfer_transfer, DPTNHom.not_isRD_transfer, dptnIsBoardOrAlight_def]) e

/-- A DPTN route has zero transfers iff none of its arcs is a transfer arc. -/
theorem dptnRouteTransfers_eq_zero_iff_no_transfer {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) :
    dptnRouteTransfers inst q = 0 ↔ ∀ a ∈ q.1.arrows, ¬ DPTNHom.isTransfer a.2.2 := by
  rw [dptnRouteTransfers_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  exact forall₂_congr fun a _ ↦ by rw [← dptnIsTransferArc_eq_true_iff]

/-- A DPTN route has zero transfers iff every arc it uses is a running, dwelling, or
boarding/alighting arc (`Section 6.1`, Implementation details). -/
theorem dptnRouteTransfers_eq_zero_iff_rd_or_access {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) :
    dptnRouteTransfers inst q = 0 ↔
      ∀ a ∈ q.1.arrows, DPTNHom.isRD a.2.2 ∨ dptnIsBoardOrAlight inst a.2.2 := by
  rw [dptnRouteTransfers_eq_zero_iff_no_transfer]
  exact forall₂_congr fun a _ ↦ dptnHom_not_isTransfer_iff inst a.2.2

/-- A zero-transfer (direct) DPTN route incurs zero transfer penalty. -/
theorem dptnRouteTime_eq_running_of_transfers_eq_zero {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) (hz : dptnRouteTransfers inst q = 0) :
    dptnRouteTime inst q = dptnRunningTime inst q := by
  rw [dptnRouteTime_eq_running_add_transfers, hz, Nat.cast_zero, mul_zero, add_zero]

/-- Any indirect DPTN route (`0 < dptnRouteTransfers`) incurs at least one transfer penalty above
its running time. -/
theorem dptnRunningTime_add_penalty_le_of_transfers_pos {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d))
    (hpos : 0 < dptnRouteTransfers inst q) :
    dptnRunningTime inst q + inst.transferPenalty ≤ dptnRouteTime inst q := by
  rw [dptnRouteTime_eq_running_add_transfers]
  have h1 : (1 : ℝ) ≤ (dptnRouteTransfers inst q : ℝ) := by exact_mod_cast hpos
  linarith [mul_le_mul_of_nonneg_left h1 inst.transferPenalty_nonneg]

end DPTNTransferCharacterization

end Papers.arxiv_2606_24386
