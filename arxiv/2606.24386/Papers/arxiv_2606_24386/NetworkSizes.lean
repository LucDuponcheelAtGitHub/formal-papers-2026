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

public import Papers.arxiv_2606_24386.Network

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Network Size Bounds (Table `tab:models`)

Exact vertex count formulas and arc cardinality upper bounds for the PTN, DPTN, and CGN network
representations in *Line Planning at Scale: Models, Methods, and Insights* (`arXiv:2606.24386`,
Section 4.2 and Table `tab:models`).

## Main declarations

- `card_cgnVertex_le`: `|\mathcal{V}| \le |\mathcal{S}| + |\mathcal{S}||\mathcal{L}|`.
- `card_cgnArc_le`: `|\mathcal{A}| \le 5|\mathcal{C}||\mathcal{L}|`.
- `card_dptnVertex_eq`: `|\mathcal{W}| = |\mathcal{S}| + 4|\mathcal{C}|`.
- `card_dptnArc_le`: `|\mathcal{E}| \le (6 + 4\Delta)|\mathcal{C}|`.

## Source correspondence

- `Sections/4Models.tex` (Section 4.2) and `tables/networkSizes.tex` (Table `tab:models`):
  `card_cgnVertex_le`, `card_cgnArc_le`, `card_dptnVertex_eq`, `card_dptnArc_le`.

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

section NetworkSizes

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

private abbrev CGNArcTotal (inst : LinePlanningInstance S L OD) :=
  (Σ ℓ : L, { s : S // s ∈ (inst.line ℓ).support }) ⊕
  (Σ ℓ : L, { s : S // s ∈ (inst.line ℓ).support }) ⊕
  (Σ ℓ : L, { d : inst.ptn.Dart // d ∈ (inst.line ℓ).darts })

private lemma travel_sigma_eq {ℓ : L} {s₁ s₂ t₁ t₂ : S}
    {hs₁ : s₁ ∈ (inst.line ℓ).support} {hs₂ : s₂ ∈ (inst.line ℓ).support}
    {ht₁ : t₁ ∈ (inst.line ℓ).support} {ht₂ : t₂ ∈ (inst.line ℓ).support}
    (hs : s₁ = s₂) (ht : t₁ = t₂)
    (e₁ : CGNHom inst (.travel ℓ s₁ hs₁) (.travel ℓ t₁ ht₁))
    (e₂ : CGNHom inst (.travel ℓ s₂ hs₂) (.travel ℓ t₂ ht₂)) :
    (⟨.travel ℓ s₁ hs₁, .travel ℓ t₁ ht₁, e₁⟩ : Σ a b : CGNVertex inst, CGNHom inst a b) =
      ⟨.travel ℓ s₂ hs₂, .travel ℓ t₂ ht₂, e₂⟩ := by
  subst hs; subst ht
  simp [Subsingleton.elim e₁ e₂]

private noncomputable def cgnArcEquiv :
    (Σ a b : CGNVertex inst, CGNHom inst a b) ≃ CGNArcTotal inst where
  toFun
    | ⟨.station _, .travel ℓ s' hs', _⟩ => .inl ⟨ℓ, ⟨s', hs'⟩⟩
    | ⟨.travel ℓ s hs, .station _, _⟩ => .inr (.inl ⟨ℓ, ⟨s, hs⟩⟩)
    | ⟨.travel ℓ _ _, .travel _ _ _, h⟩ => by
      classical
      exact .inr (.inr ⟨ℓ, ⟨Classical.choose h.down.2, (Classical.choose_spec h.down.2).1⟩⟩)
    | ⟨.station _, .station _, e⟩ => PEmpty.elim e
  invFun
    | .inl ⟨ℓ, ⟨s, hs⟩⟩ => ⟨.station s, .travel ℓ s hs, CGNHom.board ℓ s hs⟩
    | .inr (.inl ⟨ℓ, ⟨s, hs⟩⟩) => ⟨.travel ℓ s hs, .station s, CGNHom.alight ℓ s hs⟩
    | .inr (.inr ⟨ℓ, ⟨d, hd⟩⟩) =>
      ⟨.travel ℓ d.fst (DirectedLine.fst_mem_support_of_mem_darts hd),
        .travel ℓ d.snd (DirectedLine.snd_mem_support_of_mem_darts hd),
        CGNHom.run ℓ d hd⟩
  left_inv x := by
    classical
    rcases x with ⟨a, b, e⟩
    cases a <;> cases b
    · exact PEmpty.elim e
    · rcases e with ⟨rfl⟩; rfl
    · rcases e with ⟨rfl⟩; rfl
    · rcases e with ⟨⟨rfl, hd⟩⟩
      obtain ⟨hd1, hfst, hsnd⟩ := Classical.choose_spec hd
      exact travel_sigma_eq inst hfst hsnd _ _
  right_inv y := by
    classical
    rcases y with ⟨ℓ, ⟨s, hs⟩⟩ | (⟨ℓ, ⟨s, hs⟩⟩ | ⟨ℓ, ⟨d, hd⟩⟩)
    · rfl
    · rfl
    · simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
      exact Subtype.ext (DirectedLine.eq_of_mem_darts_fst_eq
        (Classical.choose_spec (⟨d, hd, rfl, rfl⟩ :
          ∃ d' ∈ (inst.line ℓ).darts, d'.fst = d.fst ∧ d'.snd = d.snd)).1
        hd
        (Classical.choose_spec (⟨d, hd, rfl, rfl⟩ :
          ∃ d' ∈ (inst.line ℓ).darts, d'.fst = d.fst ∧ d'.snd = d.snd)).2.1)

variable [Fintype S] [DecidableEq S]

/-- Node count bound for the CGN
(`|\mathcal{V}| \le |\mathcal{S}| + |\mathcal{S}||\mathcal{L}|`). -/
theorem card_cgnVertex_le [Fintype L] :
    Fintype.card (CGNVertex inst) ≤ Fintype.card S + Fintype.card S * Fintype.card L := by
  classical
  rw [Fintype.card_congr (cgnVertexEquiv inst), Fintype.card_sum, Fintype.card_sigma]
  refine Nat.add_le_add_left ?_ _
  calc
    ∑ ℓ : L, Fintype.card { s : S // s ∈ (inst.line ℓ).support }
      ≤ ∑ _ℓ : L, Fintype.card S := Finset.sum_le_sum fun ℓ _ ↦ Fintype.card_subtype_le _
    _ = Fintype.card L * Fintype.card S := by simp
    _ = Fintype.card S * Fintype.card L := mul_comm _ _

/-- Arc count bound for the CGN (`|\mathcal{A}| \le 5|\mathcal{C}||\mathcal{L}|`). -/
theorem card_cgnArc_le [Fintype L] [DecidableEq L] [Fintype inst.ptn.edgeSet] :
    ∑ a : CGNVertex inst, ∑ b : CGNVertex inst, Fintype.card (CGNHom inst a b) ≤
      5 * Fintype.card inst.ptn.edgeSet * Fintype.card L := by
  classical
  have hsum :
      ∑ a : CGNVertex inst, ∑ b : CGNVertex inst, Fintype.card (CGNHom inst a b) =
        Fintype.card (Σ a b : CGNVertex inst, CGNHom inst a b) := by
    simp only [Fintype.card_sigma]
  rw [hsum, Fintype.card_congr (cgnArcEquiv inst), Fintype.card_sum, Fintype.card_sum]
  simp_rw [Fintype.card_sigma]
  have hV : ∀ ℓ : L,
      Fintype.card { s : S // s ∈ (inst.line ℓ).support } ≤ 2 * Fintype.card inst.ptn.edgeSet := by
    intro ℓ
    have h1 :
        Fintype.card { s : S // s ∈ (inst.line ℓ).support } = (inst.line ℓ).support.length := by
      rw [Fintype.card_of_subtype (inst.line ℓ).support.toFinset (by simp)]
      exact List.toFinset_card_of_nodup (inst.line ℓ).support_nodup
    have h2 := (inst.line ℓ).length_support_le_two_mul_length
    have h3 := (inst.line ℓ).length_darts_le_card_edgeSet
    rw [DirectedLine.darts_def, SimpleGraph.Walk.length_darts] at h3
    omega
  have hE : ∀ ℓ : L,
      Fintype.card { d : inst.ptn.Dart // d ∈ (inst.line ℓ).darts } ≤
        Fintype.card inst.ptn.edgeSet := by
    intro ℓ
    have h1 :
        Fintype.card { d : inst.ptn.Dart // d ∈ (inst.line ℓ).darts } =
          (inst.line ℓ).darts.length := by
      rw [Fintype.card_of_subtype (inst.line ℓ).darts.toFinset (by simp)]
      exact List.toFinset_card_of_nodup (inst.line ℓ).darts_nodup
    exact h1 ▸ (inst.line ℓ).length_darts_le_card_edgeSet
  have hsumV : ∑ ℓ : L, Fintype.card { s : S // s ∈ (inst.line ℓ).support } ≤
      2 * Fintype.card inst.ptn.edgeSet * Fintype.card L := by
    calc
      ∑ ℓ : L, Fintype.card { s : S // s ∈ (inst.line ℓ).support }
        ≤ ∑ _ℓ : L, 2 * Fintype.card inst.ptn.edgeSet := Finset.sum_le_sum fun ℓ _ ↦ hV ℓ
      _ = Fintype.card L * (2 * Fintype.card inst.ptn.edgeSet) := by simp
      _ = 2 * Fintype.card inst.ptn.edgeSet * Fintype.card L := by ring
  have hsumE : ∑ ℓ : L, Fintype.card { d : inst.ptn.Dart // d ∈ (inst.line ℓ).darts } ≤
      Fintype.card inst.ptn.edgeSet * Fintype.card L := by
    calc
      ∑ ℓ : L, Fintype.card { d : inst.ptn.Dart // d ∈ (inst.line ℓ).darts }
        ≤ ∑ _ℓ : L, Fintype.card inst.ptn.edgeSet := Finset.sum_le_sum fun ℓ _ ↦ hE ℓ
      _ = Fintype.card L * Fintype.card inst.ptn.edgeSet := by simp
      _ = Fintype.card inst.ptn.edgeSet * Fintype.card L := mul_comm _ _
  calc
    ∑ ℓ : L, Fintype.card { s : S // s ∈ (inst.line ℓ).support } +
        (∑ ℓ : L, Fintype.card { s : S // s ∈ (inst.line ℓ).support } +
          ∑ ℓ : L, Fintype.card { d : inst.ptn.Dart // d ∈ (inst.line ℓ).darts })
      ≤ 2 * Fintype.card inst.ptn.edgeSet * Fintype.card L +
          (2 * Fintype.card inst.ptn.edgeSet * Fintype.card L +
            Fintype.card inst.ptn.edgeSet * Fintype.card L) :=
        Nat.add_le_add hsumV (Nat.add_le_add hsumV hsumE)
    _ = 5 * Fintype.card inst.ptn.edgeSet * Fintype.card L := by ring

private lemma card_incident_edges_eq_degree [Fintype inst.ptn.edgeSet]
    [DecidableRel inst.ptn.Adj] (s : S) :
    Fintype.card { c : inst.ptn.edgeSet // s ∈ c.1 } = inst.ptn.degree s := by
  classical
  let fin : Finset inst.ptn.edgeSet := Finset.univ.filter fun c ↦ s ∈ c.1
  have hcard : Fintype.card { c : inst.ptn.edgeSet // s ∈ c.1 } = fin.card :=
    Fintype.card_of_subtype fin (by simp [fin])
  rw [hcard, ← inst.ptn.card_incidenceFinset_eq_degree s]
  refine Finset.card_bij (fun c _ ↦ c.1) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc
    rw [inst.ptn.incidenceFinset_eq_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨c.2, hc.2⟩
  · intro c₁ _ c₂ _ h
    exact Subtype.ext h
  · intro e he
    rw [inst.ptn.incidenceFinset_eq_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    exact ⟨⟨e, he.1⟩, by simp [fin, he.2], rfl⟩

private lemma card_edgeFinset_eq_card_edgeSet {S : Type u} (G : SimpleGraph S)
    (f₁ f₂ : Fintype G.edgeSet) :
    @Finset.card (Sym2 S) (@SimpleGraph.edgeFinset S G f₁) = @Fintype.card G.edgeSet f₂ := by
  rw [← @SimpleGraph.card_edgeSet S G f₁]
  exact congrArg (@Fintype.card G.edgeSet) (Subsingleton.elim f₁ f₂)

/-- Exact node count formula for the DPTN (`|\mathcal{W}| = |\mathcal{S}| + 4|\mathcal{C}|`). -/
theorem card_dptnVertex_eq [Fintype inst.ptn.edgeSet] :
    Fintype.card (DPTNVertex inst) = Fintype.card S + 4 * Fintype.card inst.ptn.edgeSet := by
  classical
  rw [Fintype.card_congr (dptnVertexEquiv inst), Fintype.card_sum, Fintype.card_sigma]
  congr 1
  calc
    ∑ s : S, Fintype.card ({ c : inst.ptn.edgeSet // s ∈ c.1 } × DPTNStopKind)
      = ∑ s : S, inst.ptn.degree s * 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Fintype.card_prod, card_incident_edges_eq_degree, card_dptnStopKind]
    _ = (∑ s : S, inst.ptn.degree s) * 2 := by rw [← Finset.sum_mul]
    _ = (2 * Fintype.card inst.ptn.edgeSet) * 2 := by
        have hdeg : ∑ s : S, inst.ptn.degree s = 2 * Fintype.card inst.ptn.edgeSet := by
          rw [inst.ptn.sum_degrees_eq_twice_card_edges]
          congr 1
          exact card_edgeFinset_eq_card_edgeSet inst.ptn _ _
        rw [hdeg]
    _ = 4 * Fintype.card inst.ptn.edgeSet := by ring

private abbrev DPTNArcTotal (inst : LinePlanningInstance S L OD) :=
  inst.ptn.Dart ⊕
  (Σ s : S, { c : inst.ptn.edgeSet // s ∈ c.1 }) ⊕
  (Σ s : S, { c : inst.ptn.edgeSet // s ∈ c.1 }) ⊕
  (Σ s : S, Σ c₁ : { c : inst.ptn.edgeSet // s ∈ c.1 },
    Σ c₂ : { c : inst.ptn.edgeSet // s ∈ c.1 }, PLift (c₁.1 ≠ c₂.1) × DPTNMoveKind)

private noncomputable def dptnArcEquiv :
    (Σ a b : DPTNVertex inst, DPTNHom inst a b) ≃ DPTNArcTotal inst where
  toFun
    | ⟨.od s, .trv s' c' hc' .dep, _h⟩ =>
      .inr (.inl ⟨s', ⟨c', hc'⟩⟩)
    | ⟨.trv s c hc .arr, .od _s', _h⟩ =>
      .inr (.inr (.inl ⟨s, ⟨c, hc⟩⟩))
    | ⟨.trv s _c _hc .dep, .trv s' _c' _hc' .arr, h⟩ =>
      .inl ⟨(s, s'), h.down.2.1⟩
    | ⟨.trv s c hc .arr, .trv _s' c' hc' .dep, h⟩ =>
      .inr (.inr (.inr ⟨s, ⟨c, hc⟩, ⟨c', h.1.down.1 ▸ hc'⟩,
        ⟨⟨h.1.down.2⟩, h.2⟩⟩))
    | ⟨.od _, .od _, e⟩ => PEmpty.elim e
    | ⟨.od _, .trv _ _ _ .arr, e⟩ => PEmpty.elim e
    | ⟨.trv _ _ _ .arr, .trv _ _ _ .arr, e⟩ => PEmpty.elim e
    | ⟨.trv _ _ _ .dep, .od _, e⟩ => PEmpty.elim e
    | ⟨.trv _ _ _ .dep, .trv _ _ _ .dep, e⟩ => PEmpty.elim e
  invFun
    | .inl d =>
      ⟨.trv d.fst ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_left d.fst d.snd) .dep,
        .trv d.snd ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_right d.fst d.snd) .arr,
        DPTNHom.run d⟩
    | .inr (.inl ⟨s, ⟨c, hc⟩⟩) =>
      ⟨.od s, .trv s c hc .dep, DPTNHom.board s c hc⟩
    | .inr (.inr (.inl ⟨s, ⟨c, hc⟩⟩)) =>
      ⟨.trv s c hc .arr, .od s, DPTNHom.alight s c hc⟩
    | .inr (.inr (.inr ⟨s, ⟨c, hc⟩, ⟨c', hc'⟩, ⟨hne, mv⟩⟩)) =>
      ⟨.trv s c hc .arr, .trv s c' hc' .dep, (⟨⟨rfl, hne.down⟩⟩, mv)⟩
  left_inv x := by
    rcases x with ⟨a, b, e⟩
    cases a with
    | od s =>
      cases b with
      | od s' => exact PEmpty.elim e
      | trv s' c' hc' k' =>
        cases k' with
        | arr => exact PEmpty.elim e
        | dep => rcases e with ⟨rfl⟩; rfl
    | trv s c hc k =>
      cases k with
      | arr =>
        cases b with
        | od s' => rcases e with ⟨rfl⟩; rfl
        | trv s' c' hc' k' =>
          cases k' with
          | arr => exact PEmpty.elim e
          | dep =>
            rcases e with ⟨⟨rfl, hne⟩, mv⟩
            rfl
      | dep =>
        cases b with
        | od s' => exact PEmpty.elim e
        | trv s' c' hc' k' =>
          cases k' with
          | dep => exact PEmpty.elim e
          | arr =>
            rcases e with ⟨⟨rfl, hadj, hedge⟩⟩
            dsimp
            rcases c with ⟨e, he⟩
            cases hedge
            rfl
  right_inv y := by
    rcases y with d | ⟨s, ⟨c, hc⟩⟩ | ⟨s, ⟨c, hc⟩⟩ | ⟨s, ⟨c, hc⟩, ⟨c', hc'⟩, ⟨hne, mv⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl

/-- Arc count bound for the DPTN (`|\mathcal{E}| \le (6 + 4\Delta)|\mathcal{C}|`). -/
theorem card_dptnArc_le [Fintype inst.ptn.edgeSet] [DecidableRel inst.ptn.Adj] :
    ∑ a : DPTNVertex inst, ∑ b : DPTNVertex inst, Fintype.card (DPTNHom inst a b) ≤
      (6 + 4 * inst.ptn.maxDegree) * Fintype.card inst.ptn.edgeSet := by
  classical
  have hsum :
      ∑ a : DPTNVertex inst, ∑ b : DPTNVertex inst, Fintype.card (DPTNHom inst a b) =
        Fintype.card (Σ a b : DPTNVertex inst, DPTNHom inst a b) := by
    simp only [Fintype.card_sigma]
  rw [hsum, Fintype.card_congr (dptnArcEquiv inst), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum]
  have hdart : Fintype.card inst.ptn.Dart = 2 * Fintype.card inst.ptn.edgeSet := by
    rw [inst.ptn.dart_card_eq_twice_card_edges]
    congr 1
    exact card_edgeFinset_eq_card_edgeSet inst.ptn _ _
  have hboard :
      Fintype.card (Σ s : S, { c : inst.ptn.edgeSet // s ∈ c.1 }) =
        2 * Fintype.card inst.ptn.edgeSet := by
    rw [Fintype.card_sigma]
    simp_rw [card_incident_edges_eq_degree]
    rw [inst.ptn.sum_degrees_eq_twice_card_edges]
    congr 1
    exact card_edgeFinset_eq_card_edgeSet inst.ptn _ _
  have hdwell :
      Fintype.card (Σ s : S, Σ c₁ : { c : inst.ptn.edgeSet // s ∈ c.1 },
        Σ c₂ : { c : inst.ptn.edgeSet // s ∈ c.1 }, PLift (c₁.1 ≠ c₂.1) × DPTNMoveKind) ≤
        4 * inst.ptn.maxDegree * Fintype.card inst.ptn.edgeSet := by
    rw [Fintype.card_sigma]
    calc
      ∑ s : S, Fintype.card (Σ c₁ : { c : inst.ptn.edgeSet // s ∈ c.1 },
          Σ c₂ : { c : inst.ptn.edgeSet // s ∈ c.1 }, PLift (c₁.1 ≠ c₂.1) × DPTNMoveKind)
        ≤ ∑ s : S, inst.ptn.degree s * (inst.ptn.degree s * 2) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [Fintype.card_sigma]
          calc
            ∑ c₁ : { c : inst.ptn.edgeSet // s ∈ c.1 },
                Fintype.card (Σ c₂ : { c : inst.ptn.edgeSet // s ∈ c.1 },
                  PLift (c₁.1 ≠ c₂.1) × DPTNMoveKind)
              ≤ ∑ _c₁ : { c : inst.ptn.edgeSet // s ∈ c.1 }, inst.ptn.degree s * 2 := by
                refine Finset.sum_le_sum fun c₁ _ ↦ ?_
                rw [Fintype.card_sigma]
                calc
                  ∑ c₂ : { c : inst.ptn.edgeSet // s ∈ c.1 },
                      Fintype.card (PLift (c₁.1 ≠ c₂.1) × DPTNMoveKind)
                    ≤ ∑ _c₂ : { c : inst.ptn.edgeSet // s ∈ c.1 }, 2 := by
                      refine Finset.sum_le_sum fun c₂ _ ↦ ?_
                      rw [Fintype.card_prod, card_dptnMoveKind]
                      by_cases h : c₁.1 ≠ c₂.1
                      · have h1 : Fintype.card (PLift (c₁.1 ≠ c₂.1)) = 1 :=
                          Fintype.card_eq_one_iff.mpr ⟨⟨h⟩, fun _ ↦ rfl⟩
                        simp [h1]
                      · have : IsEmpty (PLift (c₁.1 ≠ c₂.1)) := ⟨fun p ↦ h p.down⟩
                        simp [Fintype.card_eq_zero]
                  _ = inst.ptn.degree s * 2 := by
                    rw [Finset.sum_const, Finset.card_univ, card_incident_edges_eq_degree,
                      smul_eq_mul]
            _ = inst.ptn.degree s * (inst.ptn.degree s * 2) := by
              rw [Finset.sum_const, Finset.card_univ, card_incident_edges_eq_degree, smul_eq_mul]
      _ ≤ ∑ s : S, inst.ptn.maxDegree * (inst.ptn.degree s * 2) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          exact Nat.mul_le_mul_right _ (inst.ptn.degree_le_maxDegree s)
      _ = inst.ptn.maxDegree * ((∑ s : S, inst.ptn.degree s) * 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 4 * inst.ptn.maxDegree * Fintype.card inst.ptn.edgeSet := by
          have hdeg : ∑ s : S, inst.ptn.degree s = 2 * Fintype.card inst.ptn.edgeSet := by
            rw [inst.ptn.sum_degrees_eq_twice_card_edges]
            congr 1
            exact card_edgeFinset_eq_card_edgeSet inst.ptn _ _
          rw [hdeg]
          ring
  rw [hdart, hboard]
  nlinarith

end NetworkSizes

end Papers.arxiv_2606_24386
