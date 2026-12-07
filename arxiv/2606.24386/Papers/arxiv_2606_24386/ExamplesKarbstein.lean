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
public import Papers.arxiv_2606_24386.Benders

/-!
# Karbstein Failure Example and `PTN-BDC < PTN-FDC` Separation (Section 4.1.1)

Formalizes the concrete Karbstein failure instance (`fig:karbFail`, Section 4.1.1) from
*Line Planning at Scale: Models, Methods, and Insights* (`arXiv:2606.24386`):

- `KarbStation`, `karbPTN`, `KarbLine`, `KarbOD`, `karbLine`, and `karbInstance`.
- `karbRoute_eq`: unique simple PTN routes on the path graph `A - B - C - D`.
- `karb_directSupportingLines_incomparable`: supporting line sets `{\ell_1, \ell_2}` and
  `{\ell_1, \ell_3}` are incomparable under inclusion.
- `karb_ptnBDC_feasible_zero`, `karb_dcmetric_cut_violated`, `karb_not_isDirectRealizable`:
  explicit `PTN-BDC`-feasible zero-cost solution violated by a dual dcmetric cut.
- `karb_ptnBDCOptVal_eq`, `karb_ptnFDCOptVal_eq`, `karb_ptnBDCOptVal_lt_ptnFDCOptVal`:
  exact values `z(PTN-BDC) = 0 < \sigma = z(PTN-FDC)`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2606_24386

open Finset

/-! ### Private helpers -/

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

private lemma walk_isPath_eq_nil {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hw : w.IsPath) : w = .nil := by
  cases w with
  | nil => rfl
  | cons _ w' =>
    have hnd := hw.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact absurd w'.end_mem_support hnd.1

/-! ### Karbstein Failure Example (`fig:karbFail`, Section 4.1.1) -/

/-- Four stations `A - B - C - D` of the Karbstein failure path PTN. -/
inductive KarbStation : Type where | A | B | C | D deriving DecidableEq
instance instFintypeKarbStation : Fintype KarbStation :=
  ⟨{.A, .B, .C, .D}, fun x ↦ by cases x <;> simp⟩

/-- Path graph `A - B - C - D` underlying the Karbstein failure example. -/
@[expose] def karbPTN : SimpleGraph KarbStation where
  Adj | .A, .B | .B, .A | .B, .C | .C, .B | .C, .D | .D, .C => True | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

instance instDecidableRelKarbPTNAdj : DecidableRel karbPTN.Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp only [karbPTN] <;> infer_instance

/-- Connection `A - B` in `karbPTN`. -/
abbrev karbEdgeAB : karbPTN.edgeSet := ⟨s(.A, .B), trivial⟩
/-- Connection `B - C` in `karbPTN`. -/
abbrev karbEdgeBC : karbPTN.edgeSet := ⟨s(.B, .C), trivial⟩
/-- Connection `C - D` in `karbPTN`. -/
abbrev karbEdgeCD : karbPTN.edgeSet := ⟨s(.C, .D), trivial⟩

private lemma karbEdge_ne :
    karbEdgeAB ≠ karbEdgeBC ∧ karbEdgeAB ≠ karbEdgeCD ∧ karbEdgeBC ≠ karbEdgeCD := by decide

private lemma karbEdge_eq (c : karbPTN.edgeSet) :
    c = karbEdgeAB ∨ c = karbEdgeBC ∨ c = karbEdgeCD := by
  rcases c with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
    cases u <;> cases v <;> simp [karbPTN] at he; all_goals simp [Sym2.eq_swap]

/-- Four candidate lines: `l1 = A→B→C→D`, `l2 = A→B→C`, `l3 = B→C→D`, `l4 = B→C`. -/
inductive KarbLine : Type where | l1 | l2 | l3 | l4 deriving DecidableEq
instance instFintypeKarbLine : Fintype KarbLine :=
  ⟨{.l1, .l2, .l3, .l4}, fun ℓ ↦ by cases ℓ <;> simp⟩

/-- Two OD pairs `A → C` and `B → D` in the Karbstein failure example. -/
inductive KarbOD : Type where | AC | BD deriving DecidableEq
instance instFintypeKarbOD : Fintype KarbOD := ⟨{.AC, .BD}, fun k ↦ by cases k <;> simp⟩

/-- Path walk `A → B → C` in `karbPTN`. -/
def karbWalkAC : karbPTN.Walk .A .C :=
  .cons (show karbPTN.Adj .A .B from trivial) (.cons (show karbPTN.Adj .B .C from trivial) .nil)
/-- Path walk `B → C → D` in `karbPTN`. -/
def karbWalkBD : karbPTN.Walk .B .D :=
  .cons (show karbPTN.Adj .B .C from trivial) (.cons (show karbPTN.Adj .C .D from trivial) .nil)
/-- Path walk `B → C` in `karbPTN`. -/
def karbWalkBC : karbPTN.Walk .B .C := .cons (show karbPTN.Adj .B .C from trivial) .nil
/-- Path walk `A → B → C → D` in `karbPTN`. -/
def karbWalkAD : karbPTN.Walk .A .D := .cons (show karbPTN.Adj .A .B from trivial) karbWalkBD

/-- Candidate line pool for the Karbstein failure example. -/
def karbLine : KarbLine → DirectedLine karbPTN
  | .l1 => ⟨.A, .D,
      ⟨karbWalkAD, by rw [SimpleGraph.Walk.isPath_def]; simp [karbWalkAD, karbWalkBD]⟩, by decide⟩
  | .l2 => ⟨.A, .C,
      ⟨karbWalkAC, by rw [SimpleGraph.Walk.isPath_def]; simp [karbWalkAC]⟩, by decide⟩
  | .l3 => ⟨.B, .D,
      ⟨karbWalkBD, by rw [SimpleGraph.Walk.isPath_def]; simp [karbWalkBD]⟩, by decide⟩
  | .l4 => ⟨.B, .C,
      ⟨karbWalkBC, by rw [SimpleGraph.Walk.isPath_def]; simp [karbWalkBC]⟩, by decide⟩

/-- Origin station of each OD pair in the Karbstein failure example. -/
abbrev karbOrigin : KarbOD → KarbStation | .AC => .A | .BD => .B
/-- Destination station of each OD pair in the Karbstein failure example. -/
abbrev karbDest : KarbOD → KarbStation | .AC => .C | .BD => .D

/-- Complete `LinePlanningInstance` realizing the Karbstein failure example parameterized by
transfer penalty `σ > 0`. -/
abbrev karbInstance (σ : ℝ) (hσ : 0 < σ) : LinePlanningInstance KarbStation KarbLine KarbOD where
  ptn := karbPTN; connTime _ := 0; connTime_nonneg _ := le_rfl
  maxFreq c := if c = karbEdgeBC then 2 else 1; maxFreq_nonneg c := by split_ifs <;> norm_num
  line := karbLine; lineCap _ := 1; lineCap_nonneg _ := by norm_num
  varCost | .l1 => 1 | .l2 => 2 | .l3 => 2 | .l4 => 1
  varCost_nonneg ℓ := by cases ℓ <;> norm_num
  fixCost _ := 0; fixCost_nonneg _ := le_rfl; budget := 2; budget_nonneg := by norm_num
  origin := karbOrigin; dest := karbDest; origin_ne_dest k := by cases k <;> decide
  demand _ := 1; demand_nonneg _ := by norm_num
  penalty _ := 3 * σ; penalty_nonneg _ := by linarith
  transferPenalty := σ; transferPenalty_nonneg := hσ.le

/-- Unique simple PTN route `A → B → C` for OD pair `AC`. -/
def karbRouteAC (σ : ℝ) (hσ : 0 < σ) : PTNRoute (karbInstance σ hσ) .AC :=
  ⟨karbWalkAC, by rw [SimpleGraph.Walk.isPath_def]; simp [karbWalkAC]⟩
/-- Unique simple PTN route `B → C → D` for OD pair `BD`. -/
def karbRouteBD (σ : ℝ) (hσ : 0 < σ) : PTNRoute (karbInstance σ hσ) .BD :=
  ⟨karbWalkBD, by rw [SimpleGraph.Walk.isPath_def]; simp [karbWalkBD]⟩
/-- Unique simple PTN route for OD pair `k` in `karbInstance`. -/
def karbRoute (σ : ℝ) (hσ : 0 < σ) : ∀ k : KarbOD, PTNRoute (karbInstance σ hσ) k
  | .AC => karbRouteAC σ hσ | .BD => karbRouteBD σ hσ

/-- Because `karbPTN` is a path tree, each OD pair has a unique simple PTN route. -/
theorem karbRoute_eq (σ : ℝ) (hσ : 0 < σ) {k : KarbOD}
    (r : PTNRoute (karbInstance σ hσ) k) : r = karbRoute σ hσ k := by
  rcases r with ⟨w, hw⟩; apply Subtype.ext; dsimp only
  cases k with
  | AC =>
    cases w with | @cons _ v₁ _ h₁ w₁ =>
      cases v₁ <;> try exact False.elim h₁
      cases w₁ with | @cons _ v₂ _ h₂ w₂ =>
        cases v₂ <;> try exact False.elim h₂
        · have hnd := hw.support_nodup; simp at hnd
        · rw [walk_isPath_eq_nil hw.of_cons.of_cons]; rfl
  | BD =>
    cases w with | @cons _ v₁ _ h₁ w₁ =>
      cases v₁ <;> try exact False.elim h₁
      · cases w₁ with | @cons _ v₂ _ h₂ w₂ =>
          cases v₂ <;> try exact False.elim h₂
          have hnd := hw.support_nodup; simp at hnd
      · cases w₁ with | @cons _ v₂ _ h₂ w₂ =>
          cases v₂ <;> try exact False.elim h₂
          · have hnd := hw.support_nodup; simp at hnd
          · rw [walk_isPath_eq_nil hw.of_cons.of_cons]; rfl

private lemma karb_supports_iff (σ : ℝ) (hσ : 0 < σ) (ℓ : KarbLine) :
    (SupportsDirectRoute (karbInstance σ hσ) ℓ (karbRouteAC σ hσ) ↔ ℓ = .l1 ∨ ℓ = .l2) ∧
    (SupportsDirectRoute (karbInstance σ hσ) ℓ (karbRouteBD σ hσ) ↔ ℓ = .l1 ∨ ℓ = .l3) := by
  constructor <;>
    · rw [supportsDirectRoute_iff, SimpleGraph.Walk.isSubwalk_iff_support_isInfix]
      cases ℓ <;> simp only [karbLine, karbRouteAC, karbRouteBD, karbWalkAD, karbWalkAC,
        karbWalkBD, karbWalkBC, DirectedLine.walk_def, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil] <;> decide

/-- Supporting line sets `\mathcal{L}_{A\to C} = \{\ell_1, \ell_2\}` and
`\mathcal{L}_{B\to D} = \{\ell_1, \ell_3\}` are incomparable under inclusion. -/
theorem karb_directSupportingLines_incomparable (σ : ℝ) (hσ : 0 < σ) :
    directSupportingLines (karbInstance σ hσ) (karbRouteAC σ hσ) = {.l1, .l2} ∧
    directSupportingLines (karbInstance σ hσ) (karbRouteBD σ hσ) = {.l1, .l3} ∧
    ¬ (directSupportingLines (karbInstance σ hσ) (karbRouteAC σ hσ) ⊆
        directSupportingLines (karbInstance σ hσ) (karbRouteBD σ hσ)) ∧
    ¬ (directSupportingLines (karbInstance σ hσ) (karbRouteBD σ hσ) ⊆
        directSupportingLines (karbInstance σ hσ) (karbRouteAC σ hσ)) := by
  have hAC : directSupportingLines (karbInstance σ hσ) (karbRouteAC σ hσ) = {.l1, .l2} := by
    ext ℓ; rw [mem_directSupportingLines_iff, (karb_supports_iff σ hσ ℓ).1]; simp
  have hBD : directSupportingLines (karbInstance σ hσ) (karbRouteBD σ hσ) = {.l1, .l3} := by
    ext ℓ; rw [mem_directSupportingLines_iff, (karb_supports_iff σ hσ ℓ).2]; simp
  refine ⟨hAC, hBD, ?_, ?_⟩
  · rw [hAC, hBD]; intro hsub; exact absurd (hsub (by simp : KarbLine.l2 ∈ _)) (by simp)
  · rw [hAC, hBD]; intro hsub; exact absurd (hsub (by simp : KarbLine.l3 ∈ _)) (by simp)

private lemma karb_linesOnEdge (σ : ℝ) (hσ : 0 < σ) :
    (karbInstance σ hσ).linesOnEdge karbEdgeAB = {.l1, .l2} ∧
    (karbInstance σ hσ).linesOnEdge karbEdgeBC = {.l1, .l2, .l3, .l4} ∧
    (karbInstance σ hσ).linesOnEdge karbEdgeCD = {.l1, .l3} := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext ℓ; rw [LinePlanningInstance.mem_linesOnEdge_iff, DirectedLine.usesEdge_def,
        DirectedLine.edges_def, DirectedLine.walk_def]
      cases ℓ <;> simp [karbLine, karbWalkAD, karbWalkAC, karbWalkBD, karbWalkBC]

private lemma karb_routeUsesEdge (σ : ℝ) (hσ : 0 < σ) (c : karbPTN.edgeSet) :
    (ptnRouteUsesEdge (karbInstance σ hσ) (karbRoute σ hσ .AC) c ↔
      c = karbEdgeAB ∨ c = karbEdgeBC) ∧
    (ptnRouteUsesEdge (karbInstance σ hσ) (karbRoute σ hσ .BD) c ↔
      c = karbEdgeBC ∨ c = karbEdgeCD) := by
  rcases karbEdge_eq c with rfl | rfl | rfl <;>
    simp [ptnRouteUsesEdge_def, karbRoute, karbRouteAC, karbRouteBD, karbWalkAC, karbWalkBD,
      karbEdge_ne.1, karbEdge_ne.1.symm, karbEdge_ne.2.1, karbEdge_ne.2.1.symm,
      karbEdge_ne.2.2, karbEdge_ne.2.2.symm]

/-- Line frequency vector `y = (1, 0, 0, 1)` for the Karbstein failure witness. -/
def karbY : KarbLine → ℕ | .l1 => 1 | .l2 => 0 | .l3 => 0 | .l4 => 1
/-- Line activation vector `z = (true, false, false, true)` for `karbY`. -/
def karbZ : KarbLine → Bool | .l1 => true | .l2 => false | .l3 => false | .l4 => true
/-- Direct flow `x0 = 1` on both `AC` and `BD` for the Karbstein failure witness. -/
def karbX0 (σ : ℝ) (hσ : 0 < σ) : ∀ k : KarbOD, PTNRoute (karbInstance σ hσ) k → ℝ := fun _ _ ↦ 1

private lemma karb_linePlanFeasible_witness (σ : ℝ) (hσ : 0 < σ) :
    IsLinePlanFeasible (karbInstance σ hσ) karbY karbZ := by
  rw [isLinePlanFeasible_iff]; have hlines := karb_linesOnEdge σ hσ
  refine ⟨fun c ↦ ?_, fun ℓ ↦ ?_, ?_⟩
  · rcases karbEdge_eq c with rfl | rfl | rfl
    · rw [hlines.1]; simp [karbY, karbEdge_ne.1]
    · rw [hlines.2.1]; simp [karbY]; norm_num
    · rw [hlines.2.2]; simp [karbY, karbEdge_ne.2.2.symm]
  · cases ℓ <;> try (simp [karbY, karbZ]; done)
    all_goals
      rw [show karbY _ = 1 from rfl, show karbZ _ = true from rfl, boolIndicator_true, mul_one,
        Nat.cast_one, LinePlanningInstance.le_maxLineFreq_iff]
      intro c _; dsimp; split_ifs <;> norm_num
  · have huniv : (Finset.univ : Finset KarbLine) = {.l1, .l2, .l3, .l4} := rfl
    rw [huniv]; simp [karbY, karbZ]; norm_num

private lemma karb_directRouteFinset (σ : ℝ) (hσ : 0 < σ) (k : KarbOD) :
    ptnDirectRouteFinset (karbInstance σ hσ) k = {karbRoute σ hσ k} := by
  refine ptnDirectRouteFinset_singleton _ _ (karbRoute_eq σ hσ) ?_; rw [isDirectRoute_def]
  cases k with
  | AC => exact ⟨.l1, (karb_supports_iff σ hσ .l1).1.mpr (Or.inl rfl)⟩
  | BD => exact ⟨.l1, (karb_supports_iff σ hσ .l1).2.mpr (Or.inl rfl)⟩

/-- In `karbInstance`, assigning `x0 = 1` on both `AC` and `BD` under `y = (1, 0, 0, 1)` is
`PTN-BDC`-feasible with objective value `0`. -/
theorem karb_ptnBDC_feasible_zero (σ : ℝ) (hσ : 0 < σ) :
    IsPTNBDCFeasible (karbInstance σ hσ) (karbX0 σ hσ) (fun _ _ ↦ 0) (fun _ ↦ 0) karbY karbZ ∧
    ptnDCObj (karbInstance σ hσ) (karbX0 σ hσ) (fun _ _ ↦ 0) (fun _ ↦ 0) = 0 := by
  have hlines := karb_linesOnEdge σ hσ
  have hincomp := karb_directSupportingLines_incomparable σ hσ
  have hkod : (Finset.univ : Finset KarbOD) = {.AC, .BD} := rfl
  refine ⟨?_, by rw [ptnDCObj_def]
                 simp [fun k r ↦ ptnPathTime_zero (karbInstance σ hσ) (fun _ ↦ rfl) (r := r)]⟩
  rw [isPTNBDCFeasible_def]
  refine ⟨fun _ _ ↦ by norm_num [karbX0], fun _ _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun k ↦ by rw [karb_directRouteFinset σ hσ k]; simp [karbX0],
    ?_, karb_linePlanFeasible_witness σ hσ⟩
  rw [isBasicDirectCapacity_iff_unaggregated]; classical
  refine ⟨fun c ↦ ?_, fun k r _ c _ ↦ ?_⟩
  · simp only [Finset.sum_const_zero, add_zero]
    rw [hkod, Finset.sum_pair (by decide),
      karb_directRouteFinset σ hσ .AC, karb_directRouteFinset σ hσ .BD]
    rcases karbEdge_eq c with rfl | rfl | rfl
    · rw [hlines.1]; simp [Finset.filter_singleton, (karb_routeUsesEdge σ hσ karbEdgeAB).1,
        (karb_routeUsesEdge σ hσ karbEdgeAB).2, karbEdge_ne.1, karbEdge_ne.2.1, karbX0, karbY]
    · rw [hlines.2.1]; simp [Finset.filter_singleton, (karb_routeUsesEdge σ hσ karbEdgeBC).1,
        (karb_routeUsesEdge σ hσ karbEdgeBC).2, karbX0, karbY]
    · rw [hlines.2.2]; simp [Finset.filter_singleton, (karb_routeUsesEdge σ hσ karbEdgeCD).1,
        (karb_routeUsesEdge σ hσ karbEdgeCD).2, karbEdge_ne.2.1.symm, karbEdge_ne.2.2.symm,
        karbX0, karbY]
  · have hr := karbRoute_eq σ hσ r; subst hr
    rw [hkod, Finset.sum_pair (by decide),
      karb_directRouteFinset σ hσ .AC, karb_directRouteFinset σ hσ .BD]
    cases k with
    | AC =>
      rw [show karbRoute σ hσ .AC = karbRouteAC σ hσ from rfl,
        show karbRoute σ hσ .BD = karbRouteBD σ hσ from rfl, hincomp.1]
      have hnot :
          ¬ (directSupportingLines (karbInstance σ hσ) (karbRouteBD σ hσ) ⊆ {.l1, .l2}) :=
        hincomp.1 ▸ hincomp.2.2.2
      simp [Finset.filter_singleton, hnot, karbX0, karbY]; split_ifs <;> norm_num
    | BD =>
      rw [show karbRoute σ hσ .AC = karbRouteAC σ hσ from rfl,
        show karbRoute σ hσ .BD = karbRouteBD σ hσ from rfl, hincomp.2.1]
      have hnot :
          ¬ (directSupportingLines (karbInstance σ hσ) (karbRouteAC σ hσ) ⊆ {.l1, .l3}) :=
        hincomp.2.1 ▸ hincomp.2.2.1
      simp [Finset.filter_singleton, hnot, karbX0, karbY]; split_ifs <;> norm_num

/-- Dual multiplier `β` placing weight `1` on connection `B - C` for lines `l1, l2, l3`. -/
def karbDualBeta (σ : ℝ) (hσ : 0 < σ) : KarbLine → (karbInstance σ hσ).ptn.edgeSet → ℝ :=
  fun ℓ c ↦ if c = karbEdgeBC ∧ ℓ ≠ .l4 then 1 else 0

private lemma karbDual_feasible (σ : ℝ) (hσ : 0 < σ) :
    IsDSDualFeasible (karbInstance σ hσ) (fun _ _ ↦ 0) (karbDualBeta σ hσ) := by
  classical
  rw [isDSDualFeasible_iff]
  refine ⟨fun _ _ ↦ le_rfl, fun ℓ c ↦ by dsimp [karbDualBeta]; split_ifs <;> norm_num,
    fun k r _ ℓ hℓ ↦ ?_⟩
  have hr := karbRoute_eq σ hσ r; subst hr; rw [zero_add]
  have hmemBC : karbEdgeBC ∈ Finset.univ.filter
      (fun c : karbPTN.edgeSet ↦ ptnRouteUsesEdge (karbInstance σ hσ) (karbRoute σ hσ k) c) := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    cases k with
    | AC => exact (karb_routeUsesEdge σ hσ karbEdgeBC).1.mpr (Or.inr rfl)
    | BD => exact (karb_routeUsesEdge σ hσ karbEdgeBC).2.mpr (Or.inl rfl)
  have hne4 : ℓ ≠ .l4 := by
    rw [mem_directSupportingLines_iff] at hℓ
    cases k with
    | AC => rcases (karb_supports_iff σ hσ ℓ).1.mp hℓ with rfl | rfl <;> decide
    | BD => rcases (karb_supports_iff σ hσ ℓ).2.mp hℓ with rfl | rfl <;> decide
  simpa [karbDualBeta, hne4] using Finset.single_le_sum (f := fun c ↦ karbDualBeta σ hσ ℓ c)
    (fun c _ ↦ by dsimp [karbDualBeta]; split_ifs <;> norm_num) hmemBC

private lemma karbDual_rhs (σ : ℝ) (hσ : 0 < σ) (y : KarbLine → ℕ) :
    ∑ ℓ : KarbLine, ∑ c ∈ (karbInstance σ hσ).lineEdgeFinset ℓ,
      karbDualBeta σ hσ ℓ c * ((karbInstance σ hσ).lineCap ℓ * (y ℓ : ℝ)) =
      (y .l1 : ℝ) + (y .l2 : ℝ) + (y .l3 : ℝ) := by
  have hBC_in : ∀ ℓ : KarbLine, karbEdgeBC ∈ (karbInstance σ hσ).lineEdgeFinset ℓ := fun ℓ ↦ by
    rw [LinePlanningInstance.mem_lineEdgeFinset_iff, ← LinePlanningInstance.mem_linesOnEdge_iff,
      (karb_linesOnEdge σ hσ).2.1]
    cases ℓ <;> simp
  have hinner : ∀ ℓ : KarbLine, ∑ c ∈ (karbInstance σ hσ).lineEdgeFinset ℓ,
      karbDualBeta σ hσ ℓ c * ((karbInstance σ hσ).lineCap ℓ * (y ℓ : ℝ)) =
      if ℓ ≠ .l4 then (y ℓ : ℝ) else 0 := fun ℓ ↦ by
    rw [Finset.sum_eq_single karbEdgeBC]
    · by_cases h4 : ℓ = .l4 <;> simp [karbDualBeta, h4]
    · intro c _ hne; simp [karbDualBeta, hne]
    · intro hnot; exact absurd (hBC_in ℓ) hnot
  simp_rw [hinner]; have huniv : (Finset.univ : Finset KarbLine) = {.l1, .l2, .l3, .l4} := rfl
  rw [huniv]; simp [add_assoc]

/-- The explicit dual `(α = 0, β = karbDualBeta)` is dual-feasible for `DS(karbY, karbX0)`, has
dual objective `1`, and strictly violates the dcmetric cut (`2 > 1`). -/
theorem karb_dcmetric_cut_violated (σ : ℝ) (hσ : 0 < σ) :
    IsDSDualFeasible (karbInstance σ hσ) (fun _ _ ↦ 0) (karbDualBeta σ hσ) ∧
    dsDualObj (karbInstance σ hσ) karbY (karbX0 σ hσ) (fun _ _ ↦ 0) (karbDualBeta σ hσ) = 1 ∧
    ¬ IsDCMetricCut (karbInstance σ hσ) (fun _ _ ↦ 0) (karbDualBeta σ hσ)
      (karbX0 σ hσ) karbY := by
  have hdual := karbDual_feasible σ hσ
  have hobj : dsDualObj (karbInstance σ hσ) karbY (karbX0 σ hσ) (fun _ _ ↦ 0)
      (karbDualBeta σ hσ) = 1 := by
    rw [dsDualObj_def, karbDual_rhs σ hσ karbY]; simp [karbY]
  refine ⟨hdual, hobj, ?_⟩
  rw [isDCMetricCut_iff, karbDual_rhs σ hσ karbY]
  have hkod : (Finset.univ : Finset KarbOD) = {.AC, .BD} := rfl
  rw [hkod, Finset.sum_pair (by decide), karb_directRouteFinset σ hσ .AC,
    karb_directRouteFinset σ hσ .BD]
  simp [karbX0, karbY]

/-- `(karbX0, karbY)` is not directly realizable, and every primal-feasible disaggregation flow
`w` assigns at most `1 < 2` units of direct passenger flow. -/
theorem karb_not_isDirectRealizable (σ : ℝ) (hσ : 0 < σ) :
    ¬ IsDirectRealizable (karbInstance σ hσ) (karbX0 σ hσ) karbY ∧
    ∀ w, IsDSPrimalFeasible (karbInstance σ hσ) karbY (karbX0 σ hσ) w →
      dsPrimalObj (karbInstance σ hσ) w ≤ 1 := by
  obtain ⟨hdual, hobj, hviol⟩ := karb_dcmetric_cut_violated σ hσ
  exact ⟨fun hreal ↦ hviol (IsDCMetricCut.valid_of_isDirectRealizable _ hdual hreal),
    fun w hw ↦ (ds_weak_duality (karbInstance σ hσ) hw hdual).trans_eq hobj⟩

/-- Optimal `PTN-BDC` objective value of `karbInstance σ hσ` is `0`. -/
theorem karb_ptnBDCOptVal_eq (σ : ℝ) (hσ : 0 < σ) : ptnBDCOptVal (karbInstance σ hσ) = 0 := by
  obtain ⟨hfeas, hobj⟩ := karb_ptnBDC_feasible_zero σ hσ
  exact le_antisymm ((ptnBDCOptVal_le_of_feasible _ hfeas).trans_eq hobj) (ptnBDCOptVal_nonneg _)

/-- Optimal `PTN-FDC` objective value of `karbInstance σ hσ` is `σ`. -/
theorem karb_ptnFDCOptVal_eq (σ : ℝ) (hσ : 0 < σ) : ptnFDCOptVal (karbInstance σ hσ) = σ := by
  have hlines := karb_linesOnEdge σ hσ
  have hkod : (Finset.univ : Finset KarbOD) = {.AC, .BD} := rfl
  refine le_antisymm ?_ ?_
  · obtain ⟨hbdc, hobj0⟩ := karb_ptnBDC_feasible_zero σ hσ
    let w : ∀ k : KarbOD, PTNRoute (karbInstance σ hσ) k → KarbLine → ℝ := fun k _ ℓ ↦
      match k, ℓ with | .AC, .l1 => 1 | _, _ => 0
    have hw : IsDSPrimalFeasible (karbInstance σ hσ) karbY (karbX0 σ hσ) w := by
      classical
      rw [isDSPrimalFeasible_iff]
      refine ⟨fun k _ ℓ ↦ by cases k <;> cases ℓ <;> norm_num [w], fun k r _ ↦ ?_,
        fun ℓ c _ ↦ ?_⟩
      · have hr := karbRoute_eq σ hσ r; subst hr
        cases k with
        | AC => rw [show karbRoute σ hσ .AC = karbRouteAC σ hσ from rfl,
            (karb_directSupportingLines_incomparable σ hσ).1]; simp [w, karbX0]
        | BD => rw [show karbRoute σ hσ .BD = karbRouteBD σ hσ from rfl,
            (karb_directSupportingLines_incomparable σ hσ).2.1]; simp [w, karbX0]
      · rw [hkod, Finset.sum_pair (by decide), karb_directRouteFinset σ hσ .AC,
          karb_directRouteFinset σ hσ .BD]
        cases ℓ with
        | l1 =>
          simp only [w, karbY, Finset.filter_singleton, Nat.cast_one, one_mul]
          split_ifs <;> simp
        | l2 | l3 | l4 => simp [w, karbY]
    obtain ⟨x0', x1', hx0', hx1', _, hdem', hbasic', hreal', hobj'⟩ :=
      exists_ptnDC_transfer_of_dsPrimalFeasible (karbInstance σ hσ) hbdc.2.1 hbdc.2.2.2.1
        hbdc.2.2.2.2.1.1 hw
    have hfdc : IsPTNFDCFeasible (karbInstance σ hσ) x0' x1' (fun _ ↦ 0) karbY karbZ :=
      ⟨⟨hx0', hx1', fun _ ↦ le_rfl, hdem', hbasic', hbdc.2.2.2.2.2⟩, hreal'⟩
    have hds : dsPrimalObj (karbInstance σ hσ) w = 1 := by
      rw [dsPrimalObj_def, hkod, Finset.sum_pair (by decide), karb_directRouteFinset σ hσ .AC,
        karb_directRouteFinset σ hσ .BD, Finset.sum_singleton, Finset.sum_singleton,
        show karbRoute σ hσ .AC = karbRouteAC σ hσ from rfl,
        show karbRoute σ hσ .BD = karbRouteBD σ hσ from rfl,
        (karb_directSupportingLines_incomparable σ hσ).1,
        (karb_directSupportingLines_incomparable σ hσ).2.1]; simp [w]
    have hx0sum : ∑ k : KarbOD, ∑ r ∈ ptnDirectRouteFinset (karbInstance σ hσ) k,
        karbX0 σ hσ k r = 2 := by
      rw [hkod, Finset.sum_pair (by decide), karb_directRouteFinset σ hσ .AC,
        karb_directRouteFinset σ hσ .BD]; simp [karbX0]; norm_num
    rw [hobj0, hx0sum, hds] at hobj'
    exact (ptnFDCOptVal_le_of_feasible _ hfdc).trans_eq (by rw [hobj']; ring)
  · refine le_csInf ⟨_, _, _, _, _, _, isPTNFDCFeasible_zero _, rfl⟩ ?_
    rintro obj ⟨x0, x1, u, y, z, ⟨hbdc, hreal⟩, rfl⟩
    have hAB : (y .l1 : ℝ) + y .l2 ≤ 1 := by
      simpa [hlines.1, karbEdge_ne.1] using hbdc.2.2.2.2.2.freq_le karbEdgeAB
    have hCD : (y .l1 : ℝ) + y .l3 ≤ 1 := by
      simpa [hlines.2.2, karbEdge_ne.2.2.symm] using hbdc.2.2.2.2.2.freq_le karbEdgeCD
    have hbud : (y .l1 : ℝ) + 2 * y .l2 + 2 * y .l3 + y .l4 ≤ 2 := by
      have hb := hbdc.2.2.2.2.2.budget_le
      have hunivL : (Finset.univ : Finset KarbLine) = {.l1, .l2, .l3, .l4} := rfl
      rw [hunivL] at hb; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true, one_mul, zero_mul,
        add_zero] at hb; linarith
    have hy12 : y .l1 + y .l2 ≤ 1 := by exact_mod_cast hAB
    have hy13 : y .l1 + y .l3 ≤ 1 := by exact_mod_cast hCD
    have hybud : y .l1 + 2 * y .l2 + 2 * y .l3 + y .l4 ≤ 2 :=
      (@Nat.cast_le ℝ _ _ _ _).mp (by push_cast; linarith)
    have hy123 : (y .l1 : ℝ) + (y .l2 : ℝ) + (y .l3 : ℝ) ≤ 1 := by
      exact_mod_cast (show y .l1 + y .l2 + y .l3 ≤ 1 by omega)
    have hcut := IsDCMetricCut.valid_of_isDirectRealizable (karbInstance σ hσ)
      (karbDual_feasible σ hσ) hreal
    rw [isDCMetricCut_iff, karbDual_rhs σ hσ y, hkod, Finset.sum_pair (by decide),
      karb_directRouteFinset σ hσ .AC, karb_directRouteFinset σ hσ .BD] at hcut
    simp only [Finset.sum_singleton, sub_zero, one_mul] at hcut
    have hdemAC := hbdc.2.2.2.1 .AC; have hdemBD := hbdc.2.2.2.1 .BD
    rw [karb_directRouteFinset σ hσ .AC, ptnRouteFinset_singleton _ _ (karbRoute_eq σ hσ)]
      at hdemAC
    rw [karb_directRouteFinset σ hσ .BD, ptnRouteFinset_singleton _ _ (karbRoute_eq σ hσ)]
      at hdemBD
    simp only [Finset.sum_singleton] at hdemAC hdemBD
    rw [ptnDCObj_def, hkod, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), karb_directRouteFinset σ hσ .AC,
      karb_directRouteFinset σ hσ .BD,
      ptnRouteFinset_singleton _ _ (karbRoute_eq σ hσ (k := .AC)),
      ptnRouteFinset_singleton _ _ (karbRoute_eq σ hσ (k := .BD))]
    simp only [Finset.sum_singleton,
      fun k r ↦ ptnPathTime_zero (karbInstance σ hσ) (fun _ ↦ rfl) (r := r),
      zero_mul, add_zero, zero_add]
    have huAC := hbdc.2.2.1 .AC; have huBD := hbdc.2.2.1 .BD; nlinarith

/-- Strict separation `z(PTN-BDC) < z(PTN-FDC)` on `karbInstance σ hσ` (`0 < σ`). -/
theorem karb_ptnBDCOptVal_lt_ptnFDCOptVal (σ : ℝ) (hσ : 0 < σ) :
    ptnBDCOptVal (karbInstance σ hσ) < ptnFDCOptVal (karbInstance σ hσ) := by
  rw [karb_ptnBDCOptVal_eq σ hσ, karb_ptnFDCOptVal_eq σ hσ]; exact hσ

end Papers.arxiv_2606_24386
