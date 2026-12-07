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

public import Papers.arxiv_2606_24386.DPTNProjection

/-!
# DPTN Hierarchy (`z(DPTN) <= z(CGN)`), Full Five-Model Hierarchy, and Direct Line Routes

Formalizes the CGN-to-DPTN loop-erasure projection (`z(DPTN) <= z(CGN)`), the combined
five-model Section 4.3 hierarchy, and the canonical zero-transfer DPTN realizations of direct
CGN routes and directed lines for *Line Planning at Scale: Models, Methods, and Insights*
(`arXiv:2606.24386`).

## Main declarations

- `exists_cgnRouteToDPTN`, `cgnRouteToDPTN`, `isDPTNRoute_cgnRouteToDPTN`,
  `dptnRouteTransfers_cgnRouteToDPTN_le`, `dptnRouteTime_cgnRouteToDPTN_le`,
  `exists_cgnRunArrow_of_mem_cgnRouteToDPTN_run`,
  `exists_cgnRunArrow_of_mem_cgnRouteToDPTN_dwell`, `dptnOptVal_le_cgnOptVal`.
- `model_hierarchy`: complete Section 4.3 hierarchy combining the PTN-BDC/PTN-FDC and DPTN
  branches.
- `dptnRouteTransfers_cgnRouteToDPTN_eq_zero`, `exists_lineToDPTNRoute`, `lineToDPTNRoute`,
  `isDPTNRoute_lineToDPTNRoute`, `dptnRouteTransfers_lineToDPTNRoute`,
  `dptnRouteTime_lineToDPTNRoute`, `mem_dptnLines_of_mem_lineToDPTNRoute`.

## Source correspondence

- `Sections/4Models.tex` (Section 4.3 `ss:comp`): `cgnRouteToDPTN`, `dptnOptVal_le_cgnOptVal`,
  `model_hierarchy`.
- `Sections/6Results.tex` (Section 6.1, Implementation details):
  `dptnRouteTransfers_cgnRouteToDPTN_eq_zero`, `lineToDPTNRoute`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### CGN Step Extraction, Loop Erasure, and `DPTN <= CGN` -/

section CGNToDPTN

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

private lemma dart_fst_mem_edge {G : SimpleGraph S} (d : G.Dart) :
    d.fst ∈ (⟨d.edge, d.edge_mem⟩ : G.edgeSet).1 := Sym2.mem_mk_left d.fst d.snd

private lemma dart_snd_mem_edge {G : SimpleGraph S} (d : G.Dart) :
    d.snd ∈ (⟨d.edge, d.edge_mem⟩ : G.edgeSet).1 := Sym2.mem_mk_right d.fst d.snd

private structure CGNStep where
  line : L
  dart : inst.ptn.Dart
  mem_darts : dart ∈ (inst.line line).darts
  dwellFromPrev : Bool

private lemma cgnStep_ext {st₁ st₂ : CGNStep inst} (h1 : st₁.line = st₂.line)
    (h2 : st₁.dart = st₂.dart) (h3 : st₁.dwellFromPrev = st₂.dwellFromPrev) : st₁ = st₂ := by
  rcases st₁ with ⟨_, _, _, _⟩; rcases st₂ with ⟨_, _, _, _⟩; subst h1; subst h2; subst h3; rfl

private def cgnStepAdj (st₁ st₂ : CGNStep inst) : Prop :=
  st₁.dart.snd = st₂.dart.fst ∧ (st₂.dwellFromPrev = true → st₁.line = st₂.line)

private def stepStations : List (CGNStep inst) → List S
  | [] => []
  | st :: rest => st.dart.fst :: (st :: rest).map (fun x ↦ x.dart.snd)

private lemma stepStations_length {steps : List (CGNStep inst)} (hne : steps ≠ []) :
    (stepStations inst steps).length = steps.length + 1 := by
  cases steps with | nil => exact absurd rfl hne | cons _ _ => simp [stepStations]
private lemma stepStations_getElem_succ {steps : List (CGNStep inst)} (hne : steps ≠ [])
    (i : ℕ) (hi : i < steps.length) :
    (stepStations inst steps)[i + 1]'(by rw [stepStations_length inst hne]; omega) =
      steps[i].dart.snd := by
  cases steps with | nil => exact absurd rfl hne | cons _ _ => cases i <;> simp [stepStations]
private lemma stepStations_getElem {steps : List (CGNStep inst)} (hne : steps ≠ [])
    (hchain : steps.IsChain (cgnStepAdj inst)) (i : ℕ) (hi : i < steps.length) :
    (stepStations inst steps)[i]'(by rw [stepStations_length inst hne]; omega) =
      steps[i].dart.fst := by
  cases i with
  | zero => cases steps with | nil => exact absurd rfl hne | cons _ _ => rfl
  | succ i =>
    rw [stepStations_getElem_succ inst hne i (Nat.lt_of_succ_lt hi)]
    exact ((List.isChain_iff_getElem.mp hchain) i hi).1
private lemma stepStations_getElem_last {steps : List (CGNStep inst)} (hne : steps ≠ []) :
    (stepStations inst steps)[steps.length]'(by rw [stepStations_length inst hne]; omega) =
      (steps.getLast hne).dart.snd := by
  have hpos := List.length_pos_of_ne_nil hne
  have h2 : steps.length - 1 + 1 = steps.length := by omega
  simpa [h2, List.getLast_eq_getElem] using
    stepStations_getElem_succ inst hne (steps.length - 1) (by omega)
private lemma stepStations_cons_cons {st₁ st₂ : CGNStep inst} {rest : List (CGNStep inst)}
    (hlink : st₁.dart.snd = st₂.dart.fst) :
    stepStations inst (st₁ :: st₂ :: rest) = st₁.dart.fst :: stepStations inst (st₂ :: rest) := by
  simp [stepStations, hlink]

private structure ValidCGNSteps (o d : S) where
  steps : List (CGNStep inst)
  ne_nil : steps ≠ []
  start_eq : (steps.head ne_nil).dart.fst = o
  end_eq : (steps.getLast ne_nil).dart.snd = d
  head_false : (steps.head ne_nil).dwellFromPrev = false
  chain : steps.IsChain (cgnStepAdj inst)

private def setHeadFalse : List (CGNStep inst) → List (CGNStep inst)
  | [] => [] | st :: rest => { st with dwellFromPrev := false } :: rest

private lemma length_setHeadFalse (l : List (CGNStep inst)) :
    (setHeadFalse inst l).length = l.length := by cases l <;> rfl
private lemma map_setHeadFalse (l : List (CGNStep inst)) :
    (setHeadFalse inst l).map (fun st ↦ (st.line, st.dart)) =
      l.map (fun st ↦ (st.line, st.dart)) := by cases l <;> rfl
private lemma getLast_setHeadFalse_dart {l : List (CGNStep inst)} (hl : l ≠ []) :
    ((setHeadFalse inst l).getLast (by cases l <;> simp [setHeadFalse] at hl ⊢)).dart =
      (l.getLast hl).dart := by
  cases l with | nil => exact absurd rfl hl | cons _ rest => cases rest <;> rfl
private lemma isChain_setHeadFalse {l : List (CGNStep inst)} (h : l.IsChain (cgnStepAdj inst)) :
    (setHeadFalse inst l).IsChain (cgnStepAdj inst) := by
  cases l with
  | nil => simp [setHeadFalse]
  | cons _ rest => cases rest with
    | nil => simp [setHeadFalse]
    | cons _ _ => dsimp only [setHeadFalse]; rw [List.isChain_cons_cons] at h ⊢; exact h
private lemma filter_false_setHeadFalse_le (l : List (CGNStep inst)) :
    ((setHeadFalse inst l).filter (fun st ↦ !st.dwellFromPrev)).length ≤
      (l.filter (fun st ↦ !st.dwellFromPrev)).length + 1 := by
  cases l with
  | nil => simp [setHeadFalse] | cons st _ => cases h : st.dwellFromPrev <;> simp [setHeadFalse, h]

private lemma exists_false_between_of_same_station
    {steps : List (CGNStep inst)} (hne : steps ≠ []) (hchain : steps.IsChain (cgnStepAdj inst))
    {a b : ℕ} (hab : a < b) (hb : b ≤ steps.length)
    (heq : (stepStations inst steps)[a]'(by rw [stepStations_length inst hne]; omega) =
      (stepStations inst steps)[b]'(by rw [stepStations_length inst hne]; omega)) :
    ∃ j, a < j ∧ j < b ∧ ∃ hj : j < steps.length, (steps[j]'hj).dwellFromPrev = false := by
  classical
  by_contra hno
  have hall : ∀ j, a < j → j < b → ∀ hj : j < steps.length, (steps[j]'hj).dwellFromPrev = true :=
    fun j haj hjb hj ↦ by
      cases hdj : (steps[j]'hj).dwellFromPrev with
      | true => rfl | false => exact False.elim (hno ⟨j, haj, hjb, hj, hdj⟩)
  have hsame : ∀ k (_ : a ≤ k) (_ : k < b),
      (steps[k]'(by omega)).line = (steps[a]'(by omega)).line := fun k hka hkb ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hka
    induction t with
    | zero => simp
    | succ t ih => exact (((List.isChain_iff_getElem.mp hchain) (a + t) (by omega)).2
        (hall (a + t + 1) (by omega) hkb (by omega))).symm.trans (ih (by omega) (by omega))
  let ℓ : L := (steps[a]'(by omega)).line
  have hidx : ∀ t (_ : a + t ≤ b),
      (inst.line ℓ).support.idxOf
          ((stepStations inst steps)[a + t]'(by rw [stepStations_length inst hne]; omega)) =
        (inst.line ℓ).support.idxOf
          ((stepStations inst steps)[a]'(by rw [stepStations_length inst hne]; omega)) + t := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hd_mem : (steps[a + t]'(by omega)).dart ∈ (inst.line ℓ).darts := by
        simpa [hsame (a + t) (by omega) (by omega)] using (steps[a + t]'(by omega)).mem_darts
      have h1 := stepStations_getElem inst hne hchain (a + t) (by omega)
      have h2' : (stepStations inst steps)[a + (t + 1)]'
            (by rw [stepStations_length inst hne]; omega) = (steps[a + t]'(by omega)).dart.snd := by
        have hidx_eq : a + (t + 1) = a + t + 1 := by omega
        simp only [hidx_eq]; exact stepStations_getElem_succ inst hne (a + t) (by omega)
      rw [h2', directedLine_idxOf_snd (inst.line ℓ) hd_mem, ← h1, ih (by omega)]; omega
  have hfinal := hidx (b - a) (by omega); have hba : a + (b - a) = b := by omega
  simp only [hba] at hfinal; rw [← heq] at hfinal; omega

private lemma eraseStepLoopOnce {o d : S} (hod : o ≠ d) (v : ValidCGNSteps inst o d)
    (hnd : ¬ (stepStations inst v.steps).Nodup) :
    ∃ v' : ValidCGNSteps inst o d, v'.steps.length < v.steps.length ∧
      (v'.steps.map fun st ↦ (st.line, st.dart)).Sublist
        (v.steps.map fun st ↦ (st.line, st.dart)) ∧
      (v'.steps.filter fun st ↦ !st.dwellFromPrev).length ≤
        (v.steps.filter fun st ↦ !st.dwellFromPrev).length := by
  classical
  have hlen_st := stepStations_length inst v.ne_nil
  have hnotinj : ¬ Function.Injective (fun i : Fin (stepStations inst v.steps).length ↦
      (stepStations inst v.steps)[i.1]'i.2) := fun h ↦ hnd (List.nodup_iff_injective_getElem.mpr h)
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  obtain ⟨a, b, hab, hb, heq⟩ : ∃ (a b : ℕ) (_ : a < b) (_ : b ≤ v.steps.length),
      (stepStations inst v.steps)[a]'(by omega) = (stepStations inst v.steps)[b]'(by omega) :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne)).elim
      (fun h ↦ ⟨i.1, j.1, h, by have := j.2; omega, hij_eq⟩)
      (fun h ↦ ⟨j.1, i.1, h, by have := i.2; omega, hij_eq.symm⟩)
  have hs0 : (stepStations inst v.steps)[0]'(by omega) = o := by
    rw [stepStations_getElem inst v.ne_nil v.chain 0 (List.length_pos_of_ne_nil v.ne_nil),
      ← List.head_eq_getElem_zero v.ne_nil, v.start_eq]
  have hsl : (stepStations inst v.steps)[v.steps.length]'(by omega) = d := by
    rw [stepStations_getElem_last inst v.ne_nil, v.end_eq]
  have hsa_pos : ∀ (_ : 0 < a), (stepStations inst v.steps)[a]'(by omega) =
      (v.steps[a - 1]'(by omega)).dart.snd := fun ha ↦ by
    have h2 : a - 1 + 1 = a := by omega
    simpa [h2] using stepStations_getElem_succ inst v.ne_nil (a - 1) (by omega)
  let newSteps := v.steps.take a ++ setHeadFalse inst (v.steps.drop b)
  have hne : newSteps ≠ [] := fun hnil ↦ by
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp hnil
    have ha0 : a = 0 := (List.take_eq_nil_iff.mp h1).resolve_right v.ne_nil
    have hdb : v.steps.drop b = [] := by cases h : v.steps.drop b <;> simp [setHeadFalse, h] at h2 ⊢
    have hbe : b = v.steps.length := le_antisymm hb (List.drop_eq_nil_iff.mp hdb)
    subst ha0; subst hbe; exact hod (hs0.symm.trans (heq.trans hsl))
  have hstart_head :
      (newSteps.head hne).dart.fst = o ∧ (newSteps.head hne).dwellFromPrev = false := by
    by_cases ha0 : a = 0
    · subst ha0
      have hblt : b < v.steps.length := lt_of_not_ge fun h ↦
        hne (by simp [newSteps, List.drop_eq_nil_of_le h, setHeadFalse])
      have hns : newSteps = { v.steps[b]'hblt with dwellFromPrev := false } ::
          v.steps.drop (b + 1) := by
        dsimp only [newSteps]; rw [List.take_zero, List.nil_append, List.drop_eq_getElem_cons hblt]
        rfl
      simp only [hns, List.head_cons]
      exact ⟨(stepStations_getElem inst v.ne_nil v.chain b hblt).symm.trans (heq.symm.trans hs0),
        trivial⟩
    · have hta_ne : v.steps.take a ≠ [] := fun h ↦
        ha0 ((List.take_eq_nil_iff.mp h).resolve_right v.ne_nil)
      have hhead : newSteps.head hne = v.steps.head v.ne_nil := by
        rw [List.head_append_of_ne_nil hta_ne, List.head_eq_getElem_zero hta_ne,
          List.getElem_take, List.head_eq_getElem_zero v.ne_nil]
      rw [hhead]; exact ⟨v.start_eq, v.head_false⟩
  have hend : (newSteps.getLast hne).dart.snd = d := by
    by_cases hblt : b < v.steps.length
    · have hdb_ne : v.steps.drop b ≠ [] := fun h ↦ by have := List.drop_eq_nil_iff.mp h; omega
      have hsh_ne : setHeadFalse inst (v.steps.drop b) ≠ [] := by
        cases h : v.steps.drop b <;> simp [setHeadFalse, h] at hdb_ne ⊢
      rw [List.getLast_append_of_ne_nil _ hsh_ne, getLast_setHeadFalse_dart inst hdb_ne]
      refine (congrArg (fun st : CGNStep inst ↦ st.dart.snd) ?_).trans v.end_eq
      rw [List.getLast_eq_getElem, List.getElem_drop, List.getLast_eq_getElem]
      congr 1; rw [List.length_drop]; omega
    · have hbe : b = v.steps.length := by omega
      have hne_eq : newSteps = v.steps.take a := by
        simp [newSteps, List.drop_eq_nil_of_le (le_of_eq hbe.symm), setHeadFalse]
      have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h ↦ by simp [hne_eq, h] at hne
      have hlast : newSteps.getLast hne = v.steps[a - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]; simp only [hne_eq, List.getElem_take, List.length_take]
        congr 1; omega
      rw [hlast]; subst hbe; exact (hsa_pos ha_pos).symm.trans (heq.trans hsl)
  have hchain : newSteps.IsChain (cgnStepAdj inst) := by
    refine List.isChain_append.mpr
      ⟨(List.isChain_append.mp ((List.take_append_drop a v.steps).symm ▸ v.chain)).1,
       isChain_setHeadFalse inst
        (List.isChain_append.mp ((List.take_append_drop b v.steps).symm ▸ v.chain)).2.1,
       fun x hx y hy ↦ ?_⟩
    have hta_ne : v.steps.take a ≠ [] := fun h ↦ by simp [h] at hx
    have hdb_ne : v.steps.drop b ≠ [] := fun h ↦ by simp [h, setHeadFalse] at hy
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hta_ne
    have hblt : b < v.steps.length := lt_of_not_ge fun h ↦ hdb_ne (List.drop_eq_nil_of_le h)
    have hx_eq : x = v.steps[a - 1]'(by omega) := by
      rw [List.getLast?_eq_some_getLast hta_ne, Option.mem_some_iff] at hx
      rw [← hx, List.getLast_eq_getElem, List.getElem_take]; congr 1; rw [List.length_take]; omega
    have hy_eq : y = { v.steps[b]'hblt with dwellFromPrev := false } := by
      rw [List.drop_eq_getElem_cons hblt] at hy
      simp only [setHeadFalse, List.head?_cons, Option.mem_some_iff] at hy; exact hy.symm
    rw [hx_eq, hy_eq]
    exact ⟨(hsa_pos ha_pos).symm.trans
      (heq.trans (stepStations_getElem inst v.ne_nil v.chain b hblt)), Bool.noConfusion⟩
  let mid := (v.steps.drop a).take (b - a)
  have hdecomp : v.steps = v.steps.take a ++ (mid ++ v.steps.drop b) := by
    have h2 := (List.take_append_drop (b - a) (v.steps.drop a)).symm
    rw [List.drop_drop, show a + (b - a) = b by omega] at h2; rw [← h2, List.take_append_drop]
  refine ⟨⟨newSteps, hne, hstart_head.1, hend, hstart_head.2, hchain⟩, ?_, ?_, ?_⟩
  · simp only [newSteps, List.length_append, List.length_take, length_setHeadFalse,
      List.length_drop]; omega
  · conv_rhs => rw [hdecomp]
    simp only [newSteps, List.map_append, map_setHeadFalse]
    exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)
  · obtain ⟨j, haj, hjb, hj, hdj⟩ :=
      exists_false_between_of_same_station inst v.ne_nil v.chain hab hb heq
    have hlt : j - a < mid.length := by simp only [mid, List.length_take, List.length_drop]; omega
    have hget : mid[j - a]'hlt = v.steps[j]'hj := by
      simp only [mid, List.getElem_take, List.getElem_drop]; congr 1; omega
    have hmid_pos : 1 ≤ (mid.filter (fun st ↦ !st.dwellFromPrev)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hget ▸ List.getElem_mem hlt, by simp [hdj]⟩)
    have hsh_le := filter_false_setHeadFalse_le inst (v.steps.drop b)
    have hrhs : (v.steps.filter (fun st ↦ !st.dwellFromPrev)).length =
        ((v.steps.take a).filter (fun st ↦ !st.dwellFromPrev)).length +
          (mid.filter (fun st ↦ !st.dwellFromPrev)).length +
          ((v.steps.drop b).filter (fun st ↦ !st.dwellFromPrev)).length := by
      conv_lhs => rw [hdecomp]
      simp only [List.filter_append, List.length_append]; omega
    simp only [newSteps, List.filter_append, List.length_append]; omega

private lemma exists_erased_validCGNSteps {o d : S} (hod : o ≠ d) (v : ValidCGNSteps inst o d) :
    ∃ v' : ValidCGNSteps inst o d, (stepStations inst v'.steps).Nodup ∧
      (v'.steps.map fun st ↦ (st.line, st.dart)).Sublist
        (v.steps.map fun st ↦ (st.line, st.dart)) ∧
      (v'.steps.filter fun st ↦ !st.dwellFromPrev).length ≤
        (v.steps.filter fun st ↦ !st.dwellFromPrev).length := by
  generalize hn : v.steps.length = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hnd : (stepStations inst v.steps).Nodup
    · exact ⟨v, hnd, List.Sublist.refl _, le_rfl⟩
    · obtain ⟨w₁, hlt, hsub₁, htr₁⟩ := eraseStepLoopOnce inst hod v hnd
      obtain ⟨v', hnd', hsub₂, htr₂⟩ := ih w₁.steps.length (hn ▸ hlt) w₁ rfl
      exact ⟨v', hnd', hsub₂.trans hsub₁, htr₂.trans htr₁⟩

/-! #### Extracting running steps from CGN walks -/

private lemma cgnHom_cases {P : ∀ {u v : CGNVertex inst}, CGNHom inst u v → Prop}
    (hboard : ∀ ℓ s hs, P (CGNHom.board ℓ s hs))
    (halight : ∀ ℓ s hs, P (CGNHom.alight ℓ s hs))
    (hrun : ∀ ℓ d hd, P (CGNHom.run ℓ d hd))
    {u v : CGNVertex inst} (e : CGNHom inst u v) : P e := by
  cases u with
  | station s => cases v with
    | station _ => exact PEmpty.elim e
    | travel ℓ _ hs' => rcases e with ⟨rfl⟩; exact hboard ℓ s hs'
  | travel ℓ s hs => cases v with
    | station _ => rcases e with ⟨rfl⟩; exact halight ℓ s hs
    | travel _ _ _ => rcases e with ⟨⟨rfl, d, hd, rfl, rfl⟩⟩; exact hrun ℓ d hd

private lemma cgnWalk_rec {o : S}
    {P : ∀ {v : CGNVertex inst}, TauCeti.ArrowWalk (CGNHom inst) (.station o) v → Prop}
    (hnil : P (.nil (CGNVertex.station o)))
    (hboard : ∀ ℓ s hs q, P q → P (q.cons (CGNHom.board ℓ s hs)))
    (halight : ∀ ℓ s hs q, P q → P (q.cons (CGNHom.alight ℓ s hs)))
    (hrun : ∀ ℓ d hd q, P q → P (q.cons (CGNHom.run ℓ d hd)))
    {v : CGNVertex inst} (q : TauCeti.ArrowWalk (CGNHom inst) (.station o) v) : P q := by
  induction q with
  | nil => exact hnil
  | @cons x y q e ih =>
    exact cgnHom_cases inst (P := fun {x y} e ↦ ∀ q, P q → P (q.cons e)) hboard halight hrun e q ih

private def cgnWalkEndsWithRun {o : S} :
    ∀ {v : CGNVertex inst}, TauCeti.ArrowWalk (CGNHom inst) (.station o) v → Bool
  | .travel _ _ _, .cons (t := .travel _ _ _) _ _ => true
  | _, _ => false

private def cgnWalkEndsWithBoard {o : S} :
    ∀ {v : CGNVertex inst}, TauCeti.ArrowWalk (CGNHom inst) (.station o) v → Bool
  | .travel _ _ _, .cons (t := .station _) _ _ => true
  | _, _ => false

private noncomputable def extractCGNSteps {o : S} :
    ∀ {v : CGNVertex inst}, TauCeti.ArrowWalk (CGNHom inst) (.station o) v → List (CGNStep inst)
  | _, .nil _ => []
  | b, .cons (t := x) q e => match x, b, e with
    | .station _, .station _, e => PEmpty.elim e
    | .station _, .travel _ _ _, _ | .travel _ _ _, .station _, _ => extractCGNSteps q
    | .travel ℓ _ _, .travel _ _ _, e =>
      let hspec := Classical.choose_spec e.down.2
      extractCGNSteps q ++ [⟨ℓ, Classical.choose e.down.2, hspec.1, cgnWalkEndsWithRun inst q⟩]

private lemma extractCGNSteps_cons_run {o : S} (ℓ : L) (d : inst.ptn.Dart)
    (hd : d ∈ (inst.line ℓ).darts)
    (q : TauCeti.ArrowWalk (CGNHom inst) (.station o)
      (.travel ℓ d.fst (DirectedLine.fst_mem_support_of_mem_darts hd))) :
    extractCGNSteps inst (q.cons (CGNHom.run ℓ d hd)) =
      extractCGNSteps inst q ++ [⟨ℓ, d, hd, cgnWalkEndsWithRun inst q⟩] := by
  dsimp [extractCGNSteps]
  have hspec := Classical.choose_spec (CGNHom.run ℓ d hd).down.2
  have hdeq : Classical.choose (CGNHom.run ℓ d hd).down.2 = d :=
    SimpleGraph.Dart.ext _ _ (Prod.ext hspec.2.1 hspec.2.2)
  exact congrArg (extractCGNSteps inst q ++ [·]) (cgnStep_ext inst rfl hdeq rfl)

private lemma extractCGNSteps_time_and_arrows {o : S} {v : CGNVertex inst}
    (q : TauCeti.ArrowWalk (CGNHom inst) (.station o) v) :
    ((extractCGNSteps inst q).map fun st ↦ inst.connTime ⟨st.dart.edge, st.dart.edge_mem⟩).sum =
      TauCeti.walkCost (cgnRunningArcTime inst) q ∧
    ∀ st ∈ extractCGNSteps inst q, cgnRunArrow inst st.line st.dart st.mem_darts ∈ q.arrows := by
  induction q using cgnWalk_rec with
  | hnil => simp [extractCGNSteps]
  | hboard _ _ _ _ ih =>
    rw [TauCeti.walkCost_cons, TauCeti.ArrowWalk.arrows_cons, cgnRunningArcTime_board, add_zero]
    exact ⟨ih.1, fun st hst ↦ List.mem_append_left _ (ih.2 st hst)⟩
  | halight _ _ _ _ ih =>
    rw [TauCeti.walkCost_cons, TauCeti.ArrowWalk.arrows_cons, cgnRunningArcTime_alight, add_zero]
    exact ⟨ih.1, fun st hst ↦ List.mem_append_left _ (ih.2 st hst)⟩
  | hrun ℓ d hd _ ih =>
    rw [extractCGNSteps_cons_run, TauCeti.walkCost_cons, TauCeti.ArrowWalk.arrows_cons,
      cgnRunningArcTime_run, List.map_append, List.sum_append, ih.1]
    refine ⟨by simp, fun st hst ↦ ?_⟩
    rcases List.mem_append.mp hst with hst | hst
    · exact List.mem_append_left _ (ih.2 st hst)
    · rw [List.mem_singleton] at hst; subst hst
      exact List.mem_append_right _ (List.mem_singleton.mpr (cgnRunArrow_def inst ℓ d hd).symm)

private lemma extractCGNSteps_invariants {o : S} {v : CGNVertex inst}
    (q : TauCeti.ArrowWalk (CGNHom inst) (.station o) v) :
    (extractCGNSteps inst q = [] →
      cgnVertexStation inst v = o ∧ cgnWalkEndsWithRun inst q = false) ∧
    (∀ hne : extractCGNSteps inst q ≠ [],
      ((extractCGNSteps inst q).head hne).dart.fst = o ∧
      ((extractCGNSteps inst q).head hne).dwellFromPrev = false ∧
      ((extractCGNSteps inst q).getLast hne).dart.snd = cgnVertexStation inst v ∧
      (∀ ℓ s hs, v = .travel ℓ s hs → cgnWalkEndsWithRun inst q = true →
        ((extractCGNSteps inst q).getLast hne).line = ℓ)) ∧
    (extractCGNSteps inst q).IsChain (cgnStepAdj inst) := by
  induction q using cgnWalk_rec with
  | hnil => exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hne ↦ absurd rfl hne, List.IsChain.nil⟩
  | hboard _ _ _ _ ih =>
    exact ⟨fun h ↦ ⟨(ih.1 h).1, rfl⟩, fun hne ↦ ⟨(ih.2.1 hne).1, (ih.2.1 hne).2.1,
      (ih.2.1 hne).2.2.1, fun _ _ _ _ hr ↦ Bool.noConfusion hr⟩, ih.2.2⟩
  | halight _ _ _ _ ih =>
    exact ⟨fun h ↦ ⟨(ih.1 h).1, rfl⟩, fun hne ↦ ⟨(ih.2.1 hne).1, (ih.2.1 hne).2.1,
      (ih.2.1 hne).2.2.1, fun _ _ _ hv _ ↦ by cases hv⟩, ih.2.2⟩
  | hrun ℓ d hd q ih =>
    rw [extractCGNSteps_cons_run]
    let st : CGNStep inst := ⟨ℓ, d, hd, cgnWalkEndsWithRun inst q⟩
    refine ⟨fun h ↦ absurd h (by simp), fun _ ↦ ?_, ?_⟩
    · by_cases hq : extractCGNSteps inst q = []
      · have h0 := ih.1 hq
        exact ⟨by simp [hq, h0.1], by simp [hq, h0.2], by simp [hq],
          fun _ _ _ hv _ ↦ by cases hv; simp [hq]⟩
      · obtain ⟨hstart, hhd, _, _⟩ := ih.2.1 hq
        exact ⟨by rw [List.head_append_of_ne_nil hq]; exact hstart,
          by rw [List.head_append_of_ne_nil hq]; exact hhd, by simp,
          fun _ _ _ hv _ ↦ by cases hv; simp⟩
    · refine List.isChain_append.mpr ⟨ih.2.2, List.isChain_singleton _, fun a ha b hb ↦ ?_⟩
      have hb_eq : b = st := (by simpa using hb : st = b).symm; subst hb_eq
      have hq : extractCGNSteps inst q ≠ [] := fun h ↦ by simp [h] at ha
      obtain ⟨_, _, hlast, hline⟩ := ih.2.1 hq
      rw [List.getLast?_eq_some_getLast hq, Option.mem_some_iff] at ha; subst ha
      exact ⟨hlast, fun hr ↦ hline ℓ d.fst (DirectedLine.fst_mem_support_of_mem_darts hd) rfl hr⟩

private lemma cgnWalk_vertices_dropLast_cons {o : S} {x y : CGNVertex inst}
    (q : TauCeti.ArrowWalk (CGNHom inst) (.station o) x) (e : CGNHom inst x y) :
    ((q.cons e).vertices.dropLast.filter (cgnIsStation inst)).length =
      (q.vertices.dropLast.filter (cgnIsStation inst)).length +
        if cgnIsStation inst x then 1 else 0 := by
  have hne : TauCeti.ArrowWalk.vertices q ≠ [] :=
    @Quiver.Path.vertices_ne_nil (CGNVertex inst) ⟨CGNHom inst⟩ _ _ q
  have hlast : (TauCeti.ArrowWalk.vertices q).getLast hne = x :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans
      (TauCeti.ArrowWalk.vertices_getLast? q))
  have hsp : TauCeti.ArrowWalk.vertices q = (TauCeti.ArrowWalk.vertices q).dropLast ++ [x] := by
    have h1 := (List.dropLast_append_getLast hne).symm; rwa [hlast] at h1
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
  conv_lhs => rw [hsp, List.filter_append, List.length_append]
  cases h : cgnIsStation inst x <;> simp [h]

private lemma extractCGNSteps_false_count_le {o : S} {v : CGNVertex inst}
    (q : TauCeti.ArrowWalk (CGNHom inst) (.station o) v) :
    ((extractCGNSteps inst q).filter (fun st ↦ !st.dwellFromPrev)).length +
        (if cgnWalkEndsWithBoard inst q then 1 else 0) ≤
      (q.vertices.dropLast.filter (cgnIsStation inst)).length := by
  induction q using cgnWalk_rec with
  | hnil => simp [extractCGNSteps, cgnWalkEndsWithBoard]
  | hboard ℓ s hs q ih =>
    rw [cgnWalk_vertices_dropLast_cons, cgnIsStation_def]
    change ((extractCGNSteps inst q).filter _).length + (if true = true then 1 else 0) ≤ _
    simp only [↓reduceIte]; omega
  | halight ℓ s hs q ih =>
    rw [cgnWalk_vertices_dropLast_cons, cgnIsStation_def]
    change ((extractCGNSteps inst q).filter _).length + (if false = true then 1 else 0) ≤ _
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
  | hrun ℓ d hd q ih =>
    rw [extractCGNSteps_cons_run, cgnWalk_vertices_dropLast_cons, cgnIsStation_def,
      List.filter_append, List.length_append]
    have h2 : cgnWalkEndsWithBoard inst (q.cons (CGNHom.run ℓ d hd)) = false := rfl
    rw [h2]; simp only [List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
    cases q with
    | @cons w _ _ _ => cases w with
      | station _ => simp only [cgnWalkEndsWithRun, cgnWalkEndsWithBoard, Bool.not_false,
          ↓reduceIte, List.length_cons, List.length_nil] at ih ⊢; omega
      | travel _ _ _ => simp only [cgnWalkEndsWithRun, cgnWalkEndsWithBoard, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero] at ih ⊢; omega

private lemma dropLast_stations_eq_transfers_add_one {k : OD} (p : CGNRoute inst k) :
    (p.1.vertices.dropLast.filter (cgnIsStation inst)).length = cgnRouteTransfers inst p + 1 := by
  have hcons : p.1.vertices = .station (inst.origin k) :: p.1.vertices.tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? (CGNVertex inst) ⟨CGNHom inst⟩ _ _ p.1)
  have htail_ne : p.1.vertices.tail ≠ [] := fun ht ↦ by
    have hlen : p.1.vertices.length = 1 := by rw [hcons, ht]; rfl
    have hlen2 : p.1.vertices.length =
        @Quiver.Path.length (CGNVertex inst) ⟨CGNHom inst⟩ _ _ p.1 + 1 :=
      @Quiver.Path.vertices_length (CGNVertex inst) ⟨CGNHom inst⟩ _ _ p.1
    exact inst.origin_ne_dest k (CGNVertex.station.inj
      (@Quiver.Path.eq_of_length_zero (CGNVertex inst) ⟨CGNHom inst⟩ _ _ p.1 (by omega)))
  have hdl : p.1.vertices.dropLast = .station (inst.origin k) :: p.1.vertices.tail.dropLast := by
    conv_lhs => rw [hcons]
    cases ht : p.1.vertices.tail with | nil => exact absurd ht htail_ne | cons _ _ => rfl
  rw [hdl, List.filter_cons, cgnIsStation_def]
  simp only [↓reduceIte, List.length_cons, cgnRouteTransfers_def]

/-! #### Building a simple DPTN route from a station-`Nodup` step sequence -/

private lemma edge_ne_of_stepStations_nodup {st₁ st₂ : CGNStep inst} {rest : List (CGNStep inst)}
    (hlink : st₁.dart.snd = st₂.dart.fst) (hnd : (stepStations inst (st₁ :: st₂ :: rest)).Nodup) :
    (⟨st₁.dart.edge, st₁.dart.edge_mem⟩ : inst.ptn.edgeSet) ≠
      ⟨st₂.dart.edge, st₂.dart.edge_mem⟩ := by
  rw [stepStations_cons_cons inst hlink, List.nodup_cons] at hnd
  intro he
  rcases (Sym2.eq_iff).mp (congrArg Subtype.val he) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact st₁.dart.fst_ne_snd (h1.trans hlink.symm)
  · exact hnd.1 (h1 ▸ by simp [stepStations])

private def dptnBoardHom {o s : S} {c : inst.ptn.edgeSet} (hc : s ∈ c.1) (h : o = s) :
    DPTNHom inst (.od o) (.trv s c hc .dep) := ⟨h⟩
private def dptnAlightHom {s d : S} {c : inst.ptn.edgeSet} (hc : s ∈ c.1) (h : s = d) :
    DPTNHom inst (.trv s c hc .arr) (.od d) := ⟨h⟩
private def dptnRunHom (d : inst.ptn.Dart) :
    DPTNHom inst (.trv d.fst ⟨d.edge, d.edge_mem⟩ (dart_fst_mem_edge d) .dep)
      (.trv d.snd ⟨d.edge, d.edge_mem⟩ (dart_snd_mem_edge d) .arr) := ⟨⟨rfl, d.adj, rfl⟩⟩
private def dptnTransHom {s₁ s₂ : S} {c₁ c₂ : inst.ptn.edgeSet} (hc₁ : s₁ ∈ c₁.1)
    (hc₂ : s₂ ∈ c₂.1) (hs : s₁ = s₂) (hne : c₁ ≠ c₂) (mk : DPTNMoveKind) :
    DPTNHom inst (.trv s₁ c₁ hc₁ .arr) (.trv s₂ c₂ hc₂ .dep) := (⟨⟨hs, hne⟩⟩, mk)

private lemma not_isRD_dptnBoardHom {o s : S} {c : inst.ptn.edgeSet} {hc : s ∈ c.1} (h : o = s) :
    ¬ DPTNHom.isRD (dptnBoardHom inst hc h) := by subst h; exact DPTNHom.not_isRD_board _ _ _
private lemma not_isRD_dptnAlightHom {s d : S} {c : inst.ptn.edgeSet} {hc : s ∈ c.1} (h : s = d) :
    ¬ DPTNHom.isRD (dptnAlightHom inst hc h) := by subst h; exact DPTNHom.not_isRD_alight _ _ _
private lemma not_isRD_dptnTransHom_transfer {s₁ s₂ : S} {c₁ c₂ : inst.ptn.edgeSet}
    {hc₁ : s₁ ∈ c₁.1} {hc₂ : s₂ ∈ c₂.1} (hs : s₁ = s₂) (hne : c₁ ≠ c₂) :
    ¬ DPTNHom.isRD (dptnTransHom inst hc₁ hc₂ hs hne .transfer) := by
  subst hs; exact DPTNHom.not_isRD_transfer _ _ _ _ _ hne
private lemma dptnTransArrow_eq_dwell {s₁ s₂ : S} {c₁ c₂ : inst.ptn.edgeSet}
    {hc₁ : s₁ ∈ c₁.1} {hc₂ : s₂ ∈ c₂.1} (hs : s₁ = s₂) (hne : c₁ ≠ c₂) :
    (⟨.trv s₁ c₁ hc₁ .arr, .trv s₂ c₂ hc₂ .dep,
      dptnTransHom inst hc₁ hc₂ hs hne .dwell⟩ : Σ u v : DPTNVertex inst, DPTNHom inst u v) =
      dptnDwellArrow inst s₁ c₁ c₂ hc₁ (hs ▸ hc₂) hne := by
  subst hs; rfl
private lemma dptnIsTransferArc_transHom {s₁ s₂ : S} {c₁ c₂ : inst.ptn.edgeSet}
    (hc₁ : s₁ ∈ c₁.1) (hc₂ : s₂ ∈ c₂.1) (hs : s₁ = s₂) (hne : c₁ ≠ c₂) (b : Bool) :
    dptnIsTransferArc inst ⟨_, _,
      dptnTransHom inst hc₁ hc₂ hs hne (if b then .dwell else .transfer)⟩ = !b := by
  rw [dptnIsTransferArc_def]; cases b <;> rfl

private def IsStepDwell (st₁ st₂ : CGNStep inst)
    (a : Σ u v : DPTNVertex inst, DPTNHom inst u v) : Prop :=
  st₁.line = st₂.line ∧ ∃ (hs : st₁.dart.snd = st₂.dart.fst)
    (hne : (⟨st₁.dart.edge, st₁.dart.edge_mem⟩ : inst.ptn.edgeSet) ≠
      ⟨st₂.dart.edge, st₂.dart.edge_mem⟩),
    a = dptnDwellArrow inst st₁.dart.snd ⟨st₁.dart.edge, st₁.dart.edge_mem⟩
      ⟨st₂.dart.edge, st₂.dart.edge_mem⟩ (dart_snd_mem_edge _) (hs ▸ dart_fst_mem_edge _) hne

private def dptnStepVertices : List (CGNStep inst) → List (DPTNVertex inst)
  | [] => []
  | st :: rest =>
    .trv st.dart.fst ⟨st.dart.edge, st.dart.edge_mem⟩ (dart_fst_mem_edge _) .dep ::
    .trv st.dart.snd ⟨st.dart.edge, st.dart.edge_mem⟩ (dart_snd_mem_edge _) .arr ::
    dptnStepVertices rest

private lemma mem_dptnStepVertices_is_trv {steps : List (CGNStep inst)} {w : DPTNVertex inst}
    (hw : w ∈ dptnStepVertices inst steps) : ∃ s c hc k, w = .trv s c hc k := by
  induction steps with
  | nil => simp [dptnStepVertices] at hw
  | cons _ _ ih =>
    simp only [dptnStepVertices, List.mem_cons] at hw
    exact hw.elim (fun h ↦ ⟨_, _, _, _, h⟩) fun h ↦ h.elim (fun h' ↦ ⟨_, _, _, _, h'⟩) ih

private lemma dptnStepVertices_nodup {steps : List (CGNStep inst)}
    (hchain : steps.IsChain (cgnStepAdj inst)) (hnd : (stepStations inst steps).Nodup) :
    (dptnStepVertices inst steps).Nodup := by
  have hstat : ∀ {l : List (CGNStep inst)}, l.IsChain (cgnStepAdj inst) →
      ∀ {w}, w ∈ dptnStepVertices inst l → dptnVertexStation inst w ∈ stepStations inst l := by
    intro l; induction l with
    | nil => intro _ _ hw; simp [dptnStepVertices] at hw
    | cons _ rest ih =>
      intro hc w hw; simp only [dptnStepVertices, List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · simp [stepStations]
      · simp [stepStations]
      · cases rest with
        | nil => simp [dptnStepVertices] at hw
        | cons _ _ =>
          rw [List.isChain_cons_cons] at hc; rw [stepStations_cons_cons inst hc.1.1]
          exact List.mem_cons_of_mem _ (ih hc.2 hw)
  have harr : ∀ {l : List (CGNStep inst)} {s c hc},
      DPTNVertex.trv s c hc .arr ∈ dptnStepVertices inst l → s ∈ l.map (·.dart.snd) := by
    intro l; induction l with
    | nil => intro _ _ _ hw; simp [dptnStepVertices] at hw
    | cons _ _ ih =>
      intro _ _ _ hw; simp only [dptnStepVertices, List.mem_cons] at hw
      rcases hw with h1 | h2 | h3
      · cases h1
      · cases h2; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h3)
  induction steps with
  | nil => simp [dptnStepVertices]
  | cons _ rest ih =>
    simp only [dptnStepVertices, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hmem with h1 | h2
      · exact absurd (DPTNVertex.trv.inj h1).2.2 (by decide)
      · cases rest with
        | nil => simp [dptnStepVertices] at h2
        | cons _ _ =>
          rw [List.isChain_cons_cons] at hchain
          rw [stepStations_cons_cons inst hchain.1.1, List.nodup_cons] at hnd
          exact hnd.1 (hstat hchain.2 h2)
    · simp only [stepStations, List.map_cons, List.nodup_cons] at hnd; exact hnd.2.1 (harr hmem)
    · cases rest with
      | nil => simp [dptnStepVertices]
      | cons _ _ =>
        rw [List.isChain_cons_cons] at hchain
        rw [stepStations_cons_cons inst hchain.1.1, List.nodup_cons] at hnd
        exact ih hchain.2 hnd.2

private def stepLast (a : CGNStep inst) : List (CGNStep inst) → CGNStep inst
  | [] => a | b :: rest => stepLast b rest

private lemma stepLast_eq_getLast (a : CGNStep inst) (rest : List (CGNStep inst)) :
    stepLast inst a rest = (a :: rest).getLast (List.cons_ne_nil _ _) := by
  induction rest generalizing a with | nil => rfl | cons b _ ih => exact ih b

private def dptnWalkFromStepsAux {o : S} :
    ∀ {prev : CGNStep inst}
      (_w : TauCeti.ArrowWalk (DPTNHom inst) (.od o)
        (.trv prev.dart.snd ⟨prev.dart.edge, prev.dart.edge_mem⟩ (dart_snd_mem_edge _) .arr))
      (rest : List (CGNStep inst)) (_hchain : (prev :: rest).IsChain (cgnStepAdj inst))
      (_hnd : (stepStations inst (prev :: rest)).Nodup),
      TauCeti.ArrowWalk (DPTNHom inst) (.od o)
        (.trv (stepLast inst prev rest).dart.snd
          ⟨(stepLast inst prev rest).dart.edge, (stepLast inst prev rest).dart.edge_mem⟩
          (dart_snd_mem_edge _) .arr)
  | _, w, [], _, _ => w
  | _, w, next :: rest', hchain, hnd =>
    have hlink := (List.isChain_cons_cons.mp hchain).1.1
    have hne := edge_ne_of_stepStations_nodup inst hlink hnd
    dptnWalkFromStepsAux
      ((w.cons (dptnTransHom inst (dart_snd_mem_edge _) (dart_fst_mem_edge _) hlink hne
        (if next.dwellFromPrev then .dwell else .transfer))).cons (dptnRunHom inst next.dart))
      rest' (List.isChain_cons_cons.mp hchain).2
      (by rw [stepStations_cons_cons inst hlink, List.nodup_cons] at hnd; exact hnd.2)

private lemma dptnWalkFromStepsAux_props {o : S} {prev : CGNStep inst}
    (w : TauCeti.ArrowWalk (DPTNHom inst) (.od o)
      (.trv prev.dart.snd ⟨prev.dart.edge, prev.dart.edge_mem⟩ (dart_snd_mem_edge _) .arr))
    (rest : List (CGNStep inst)) (hchain : (prev :: rest).IsChain (cgnStepAdj inst))
    (hnd : (stepStations inst (prev :: rest)).Nodup) :
    (dptnWalkFromStepsAux inst w rest hchain hnd).vertices =
      w.vertices ++ dptnStepVertices inst rest ∧
    TauCeti.walkCost (dptnRunningArcTime inst) (dptnWalkFromStepsAux inst w rest hchain hnd) =
      TauCeti.walkCost (dptnRunningArcTime inst) w +
        (rest.map fun st ↦ inst.connTime ⟨st.dart.edge, st.dart.edge_mem⟩).sum ∧
    ((dptnWalkFromStepsAux inst w rest hchain hnd).arrows.filter (dptnIsTransferArc inst)).length =
      (w.arrows.filter (dptnIsTransferArc inst)).length +
        (rest.filter (fun st ↦ !st.dwellFromPrev)).length ∧
    ∀ a ∈ (dptnWalkFromStepsAux inst w rest hchain hnd).arrows,
      a ∈ w.arrows ∨ (∃ st ∈ rest, a = dptnRunArrow inst st.dart) ∨
      (∃ st₁ st₂, st₁ ∈ prev :: rest ∧ st₂ ∈ rest ∧ IsStepDwell inst st₁ st₂ a) ∨
      ¬ DPTNHom.isRD a.2.2 := by
  induction rest generalizing prev with
  | nil =>
    refine ⟨by simp [dptnWalkFromStepsAux, stepLast, dptnStepVertices],
      by simp [dptnWalkFromStepsAux, stepLast],
      by simp [dptnWalkFromStepsAux, stepLast], fun _ h ↦ Or.inl h⟩
  | cons next rest' ih =>
    dsimp only [dptnWalkFromStepsAux, stepLast]
    obtain ⟨hv, hcost, htr, har⟩ := ih _ _ _
    refine ⟨?_, ?_, ?_, fun a ha ↦ ?_⟩
    · rw [hv]; simp [dptnStepVertices, List.concat_eq_append, List.append_assoc]
    · rw [hcost, TauCeti.walkCost_cons, TauCeti.walkCost_cons, dptnRunningArcTime_def,
        dptnRunningArcTime_def]
      simp only [List.map_cons, List.sum_cons, add_zero]; ring
    · have h1 := dptnIsTransferArc_transHom inst (dart_snd_mem_edge prev.dart)
        (dart_fst_mem_edge next.dart) (List.isChain_cons_cons.mp hchain).1.1
        (edge_ne_of_stepStations_nodup inst (List.isChain_cons_cons.mp hchain).1.1 hnd)
        next.dwellFromPrev
      have h2 : dptnIsTransferArc inst ⟨_, _, dptnRunHom inst next.dart⟩ = false := by
        rw [dptnIsTransferArc_def]
      rw [htr, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons, List.filter_append,
        List.filter_append, List.length_append, List.length_append, List.filter_cons,
        List.filter_cons, List.filter_cons, List.filter_nil, h1, h2]
      cases next.dwellFromPrev with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_cons,
          List.length_nil, add_zero]
        omega
      | true => simp
    · rcases har a ha with hw' | ⟨st, hst, rfl⟩ | ⟨st₁, st₂, h1, h2, hdw⟩ | hnot
      · rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
          List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hw'
        rcases hw' with (hw | rfl) | rfl
        · exact Or.inl hw
        · have hlink := (List.isChain_cons_cons.mp hchain).1.1
          have hne := edge_ne_of_stepStations_nodup inst hlink hnd
          cases hdw : next.dwellFromPrev with
          | true =>
            exact Or.inr (Or.inr (Or.inl ⟨prev, next, List.mem_cons_self, List.mem_cons_self,
              (List.isChain_cons_cons.mp hchain).1.2 hdw, hlink, hne,
              by simpa [hdw] using dptnTransArrow_eq_dwell inst hlink hne⟩))
          | false => exact Or.inr (Or.inr (Or.inr
              (by simpa [hdw] using not_isRD_dptnTransHom_transfer inst hlink hne)))
        · exact Or.inr (Or.inl ⟨next, List.mem_cons_self, (dptnRunArrow_def inst next.dart).symm⟩)
      · exact Or.inr (Or.inl ⟨st, List.mem_cons_of_mem _ hst, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨st₁, st₂, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, hdw⟩))
      · exact Or.inr (Or.inr (Or.inr hnot))

private lemma exists_dptnRoute_of_validSteps {o d : S} (hod : o ≠ d)
    (v : ValidCGNSteps inst o d) (hnd : (stepStations inst v.steps).Nodup) :
    ∃ q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d),
      IsDPTNRoute inst q ∧
      dptnRunningTime inst q =
        (v.steps.map fun st ↦ inst.connTime ⟨st.dart.edge, st.dart.edge_mem⟩).sum ∧
      dptnRouteTransfers inst q = (v.steps.tail.filter (fun st ↦ !st.dwellFromPrev)).length ∧
      ∀ a ∈ q.1.arrows, (∃ st ∈ v.steps, a = dptnRunArrow inst st.dart) ∨
        (∃ st₁ st₂, st₁ ∈ v.steps ∧ st₂ ∈ v.steps ∧ IsStepDwell inst st₁ st₂ a) ∨
        ¬ DPTNHom.isRD a.2.2 := by
  rcases v with ⟨steps, hne, hstart, hend, _, hchain⟩
  cases steps with
  | nil => exact absurd rfl hne
  | cons first rest =>
    simp only [List.head_cons] at hstart
    let w0 := ((TauCeti.ArrowWalk.nil (.od o)).cons
      (dptnBoardHom inst (dart_fst_mem_edge first.dart) hstart.symm)).cons
      (dptnRunHom inst first.dart)
    let wBody := dptnWalkFromStepsAux inst w0 rest hchain hnd
    have hend' : (stepLast inst first rest).dart.snd = d := by rw [stepLast_eq_getLast]; exact hend
    let wFull := wBody.cons (dptnAlightHom inst (dart_snd_mem_edge _) hend')
    obtain ⟨hv_b, hcost_b, htr_b, har_b⟩ := dptnWalkFromStepsAux_props inst w0 rest hchain hnd
    have hv : wFull.vertices = .od o :: dptnStepVertices inst (first :: rest) ++ [.od d] := by
      simp only [wFull, wBody, w0, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        hv_b, TauCeti.ArrowWalk.vertices_nil, dptnStepVertices]; simp
    have hnot_od : ∀ {w}, w ∈ dptnStepVertices inst (first :: rest) → ∀ s, w ≠ .od s :=
      fun hw _ h ↦ by
        obtain ⟨_, _, _, _, hEq⟩ := mem_dptnStepVertices_is_trv inst hw; rw [hEq] at h; cases h
    have hpath : wFull.IsPath := by
      rw [TauCeti.ArrowWalk.isPath_def, hv, List.cons_append, List.nodup_cons]
      refine ⟨?_, List.nodup_append.mpr ⟨dptnStepVertices_nodup inst hchain hnd,
        List.nodup_singleton _, fun _ hw _ hw' ↦ (List.mem_singleton.mp hw') ▸ hnot_od hw d⟩⟩
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm ↦ hnot_od hm o rfl, fun h ↦ hod (DPTNVertex.od.inj h)⟩
    refine ⟨⟨wFull, hpath⟩, ?_, ?_, ?_, ?_⟩
    · rw [isDPTNRoute_def]; intro w hw s; change w ∈ wFull.vertices.tail.dropLast at hw
      rw [hv, List.cons_append, List.tail_cons, List.dropLast_concat] at hw; exact hnot_od hw s
    · rw [dptnRunningTime_def]
      change TauCeti.walkCost (dptnRunningArcTime inst) (wBody.cons _) = _
      rw [TauCeti.walkCost_cons, dptnRunningArcTime_def, add_zero, hcost_b,
        TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil,
        dptnRunningArcTime_def, dptnRunningArcTime_def]; simp
    · rw [dptnRouteTransfers_def]
      change ((wBody.cons _).arrows.filter (dptnIsTransferArc inst)).length = _
      rw [TauCeti.ArrowWalk.arrows_cons, List.filter_append, List.length_append, htr_b]
      have hw0_tr : (w0.arrows.filter (dptnIsTransferArc inst)).length = 0 := by
        simp only [w0, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
          List.filter_append, List.filter_cons, List.filter_nil, dptnIsTransferArc_def]; simp
      rw [hw0_tr]; simp [dptnIsTransferArc_def]
    · intro a ha; change a ∈ (wBody.cons _).arrows at ha
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with hbody | rfl
      · rcases har_b a hbody with hw0 | ⟨st, hst, rfl⟩ | ⟨st₁, st₂, h1, h2, hdw⟩ | hnot
        · simp only [w0, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
            List.nil_append, List.mem_append, List.mem_singleton] at hw0
          exact hw0.elim (fun h ↦ h ▸ Or.inr (Or.inr (not_isRD_dptnBoardHom inst hstart.symm)))
            (fun h ↦ h ▸ Or.inl
              ⟨first, List.mem_cons_self, (dptnRunArrow_def inst first.dart).symm⟩)
        · exact Or.inl ⟨st, List.mem_cons_of_mem _ hst, rfl⟩
        · exact Or.inr (Or.inl ⟨st₁, st₂, h1, List.mem_cons_of_mem _ h2, hdw⟩)
        · exact Or.inr (Or.inr hnot)
      · exact Or.inr (Or.inr (not_isRD_dptnAlightHom inst hend'))

/-- Existence of a loop-erased feasible DPTN route for every CGN route `p`, preserving running
and dwelling arc coverage without increasing travel time or transfers. -/
theorem exists_cgnRouteToDPTN {k : OD} (p : CGNRoute inst k) :
    ∃ q : DPTNRoute inst k,
      IsDPTNRoute inst q ∧
      dptnRouteTransfers inst q ≤ cgnRouteTransfers inst p ∧
      dptnRouteTime inst q ≤ cgnRouteTime inst p ∧
      (∀ d : inst.ptn.Dart, dptnRunArrow inst d ∈ q.1.arrows →
        ∃ (ℓ : L) (hd : d ∈ (inst.line ℓ).darts), cgnRunArrow inst ℓ d hd ∈ p.1.arrows) ∧
      (∀ (s : S) (c₁ c₂ : inst.ptn.edgeSet) (hc₁ : s ∈ c₁.1) (hc₂ : s ∈ c₂.1) (hne : c₁ ≠ c₂),
        dptnDwellArrow inst s c₁ c₂ hc₁ hc₂ hne ∈ q.1.arrows →
        ∃ (ℓ : L) (d₁ d₂ : inst.ptn.Dart) (hd₁ : d₁ ∈ (inst.line ℓ).darts),
          (inst.line ℓ).ConsecutiveDarts s d₁ d₂ ∧ d₁.edge = c₁.1 ∧ d₂.edge = c₂.1 ∧
          cgnRunArrow inst ℓ d₁ hd₁ ∈ p.1.arrows) := by
  have hinv := extractCGNSteps_invariants inst p.1
  have hne : extractCGNSteps inst p.1 ≠ [] := fun hnil ↦ inst.origin_ne_dest k (hinv.1 hnil).1.symm
  let v₀ : ValidCGNSteps inst (inst.origin k) (inst.dest k) :=
    ⟨extractCGNSteps inst p.1, hne, (hinv.2.1 hne).1, (hinv.2.1 hne).2.2.1,
      (hinv.2.1 hne).2.1, hinv.2.2⟩
  obtain ⟨v, hnd, hsub, htr⟩ := exists_erased_validCGNSteps inst (inst.origin_ne_dest k) v₀
  obtain ⟨q, hroute, hrun_eq, htr_eq, harrows⟩ :=
    exists_dptnRoute_of_validSteps inst (inst.origin_ne_dest k) v hnd
  have htr_le : dptnRouteTransfers inst q ≤ cgnRouteTransfers inst p := by
    rw [htr_eq]
    have h1 : (v.steps.filter (fun st ↦ !st.dwellFromPrev)).length =
        (v.steps.tail.filter (fun st ↦ !st.dwellFromPrev)).length + 1 := by
      cases hs : v.steps with
      | nil => exact absurd hs v.ne_nil
      | cons _ _ => have hhd := v.head_false; simp only [hs, List.head_cons] at hhd; simp [hhd]
    have h2 := extractCGNSteps_false_count_le inst p.1
    rw [dropLast_stations_eq_transfers_add_one] at h2
    change (v₀.steps.filter (fun st ↦ !st.dwellFromPrev)).length + _ ≤ _ at h2; omega
  have htime_le : dptnRouteTime inst q ≤ cgnRouteTime inst p := by
    rw [dptnRouteTime_eq_running_add_transfers, cgnRouteTime_def, hrun_eq, cgnRunningTime_def,
      ← (extractCGNSteps_time_and_arrows inst p.1).1]
    have hrun_le : (v.steps.map fun st ↦ inst.connTime ⟨st.dart.edge, st.dart.edge_mem⟩).sum ≤
        ((extractCGNSteps inst p.1).map
          fun st ↦ inst.connTime ⟨st.dart.edge, st.dart.edge_mem⟩).sum := by
      simpa only [v₀, List.map_map, Function.comp_def] using list_sum_map_le_of_sublist hsub
        (fun x : L × inst.ptn.Dart ↦ inst.connTime ⟨x.2.edge, x.2.edge_mem⟩)
        fun _ _ ↦ inst.connTime_nonneg _
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htr_le) inst.transferPenalty_nonneg]
  have hstep_mem : ∀ st ∈ v.steps, cgnRunArrow inst st.line st.dart st.mem_darts ∈ p.1.arrows := by
    intro st hst; obtain ⟨st₀, hst₀, heq⟩ := List.mem_map.mp (hsub.subset (List.mem_map_of_mem hst))
    have h0 := (extractCGNSteps_time_and_arrows inst p.1).2 st₀ hst₀
    rcases st with ⟨_, _, _, _⟩; rcases st₀ with ⟨_, _, _, _⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h0
  refine ⟨q, hroute, htr_le, htime_le, fun d hmem ↦ ?_, fun s c₁ c₂ hc₁ hc₂ hne hmem ↦ ?_⟩
  · rcases harrows _ hmem with ⟨st, hst, har⟩ | ⟨_, _, _, _, _, _, _, har⟩ | hnot
    · have hv1 := congrArg Sigma.fst har
      have hv2 := congrArg (fun x : Σ u v : DPTNVertex inst, DPTNHom inst u v ↦ x.2.1) har
      simp only [dptnRunArrow_def] at hv1 hv2
      have hdeq : d = st.dart :=
        SimpleGraph.Dart.ext _ _ (Prod.ext (DPTNVertex.trv.inj hv1).1 (DPTNVertex.trv.inj hv2).1)
      subst hdeq; exact ⟨st.line, st.mem_darts, hstep_mem st hst⟩
    · have hv := congrArg Sigma.fst har; simp only [dptnRunArrow_def, dptnDwellArrow_def] at hv
      exact absurd (DPTNVertex.trv.inj hv).2.2 (by decide)
    · exact False.elim (hnot (DPTNHom.isRD_run d))
  · rcases harrows _ hmem with ⟨_, _, har⟩ | ⟨st₁, st₂, hst₁, _, hℓ, hs, _, har⟩ | hnot
    · have hv := congrArg Sigma.fst har; simp only [dptnRunArrow_def, dptnDwellArrow_def] at hv
      exact absurd (DPTNVertex.trv.inj hv).2.2 (by decide)
    · have hv1 := congrArg Sigma.fst har
      have hv2 := congrArg (fun x : Σ u v : DPTNVertex inst, DPTNHom inst u v ↦ x.2.1) har
      simp only [dptnDwellArrow_def] at hv1 hv2
      have hs_eq : s = st₁.dart.snd := (DPTNVertex.trv.inj hv1).1
      refine ⟨st₁.line, st₁.dart, st₂.dart, st₁.mem_darts,
        (DirectedLine.consecutiveDarts_iff _ _ _ _).mpr
          ⟨st₁.mem_darts, hℓ ▸ st₂.mem_darts, hs_eq.symm, hs.symm.trans hs_eq.symm⟩,
        (congrArg Subtype.val (DPTNVertex.trv.inj hv1).2.1).symm,
        (congrArg Subtype.val (DPTNVertex.trv.inj hv2).2.1).symm, hstep_mem st₁ hst₁⟩
    · exact False.elim (hnot (DPTNHom.isRD_dwell s c₁ c₂ hc₁ hc₂ hne))

/-- Loop-erased DPTN route associated with a CGN simple route `p`. -/
noncomputable def cgnRouteToDPTN {k : OD} (p : CGNRoute inst k) : DPTNRoute inst k :=
  Classical.choose (exists_cgnRouteToDPTN inst p)

/-- Every CGN route maps to a feasible DPTN route (visiting no intermediate OD nodes). -/
theorem isDPTNRoute_cgnRouteToDPTN {k : OD} (p : CGNRoute inst k) :
    IsDPTNRoute inst (cgnRouteToDPTN inst p) :=
  (Classical.choose_spec (exists_cgnRouteToDPTN inst p)).1

/-- Mapping a CGN route to the DPTN never increases the number of transfers. -/
theorem dptnRouteTransfers_cgnRouteToDPTN_le {k : OD} (p : CGNRoute inst k) :
    dptnRouteTransfers inst (cgnRouteToDPTN inst p) ≤ cgnRouteTransfers inst p :=
  (Classical.choose_spec (exists_cgnRouteToDPTN inst p)).2.1

/-- Mapping a CGN route to the DPTN never increases total travel time. -/
theorem dptnRouteTime_cgnRouteToDPTN_le {k : OD} (p : CGNRoute inst k) :
    dptnRouteTime inst (cgnRouteToDPTN inst p) ≤ cgnRouteTime inst p :=
  (Classical.choose_spec (exists_cgnRouteToDPTN inst p)).2.2.1

/-- Every DPTN running arc used by `cgnRouteToDPTN inst p` is backed by a CGN running arc of `p`
on some line traversing that dart. -/
theorem exists_cgnRunArrow_of_mem_cgnRouteToDPTN_run [Fintype L] {k : OD} (p : CGNRoute inst k)
    (d : inst.ptn.Dart) (hmem : dptnRunArrow inst d ∈ (cgnRouteToDPTN inst p).1.arrows) :
    ∃ ℓ ∈ dptnLines inst (DPTNHom.run d),
      ∃ hd : d ∈ (inst.line ℓ).darts, cgnRunArrow inst ℓ d hd ∈ p.1.arrows := by
  obtain ⟨ℓ, hd, har⟩ := (Classical.choose_spec (exists_cgnRouteToDPTN inst p)).2.2.2.1 d hmem
  exact ⟨ℓ, (mem_dptnLines_run_iff inst d ℓ).mpr hd, hd, har⟩

/-- Every DPTN dwelling arc used by `cgnRouteToDPTN inst p` is backed by a CGN running arc of `p`
on a line traversing that dwelling transition. -/
theorem exists_cgnRunArrow_of_mem_cgnRouteToDPTN_dwell [Fintype L] {k : OD} (p : CGNRoute inst k)
    (s : S) (c₁ c₂ : inst.ptn.edgeSet) (hc₁ : s ∈ c₁.1) (hc₂ : s ∈ c₂.1) (hne : c₁ ≠ c₂)
    (hmem : dptnDwellArrow inst s c₁ c₂ hc₁ hc₂ hne ∈ (cgnRouteToDPTN inst p).1.arrows) :
    ∃ ℓ ∈ dptnLines inst (DPTNHom.dwell s c₁ c₂ hc₁ hc₂ hne),
      ∃ (d₁ : inst.ptn.Dart) (hd₁ : d₁ ∈ (inst.line ℓ).darts),
        d₁.edge = c₁.1 ∧ cgnRunArrow inst ℓ d₁ hd₁ ∈ p.1.arrows := by
  obtain ⟨ℓ, d₁, d₂, hd₁, hcons, he₁, he₂, har⟩ :=
    (Classical.choose_spec (exists_cgnRouteToDPTN inst p)).2.2.2.2 s c₁ c₂ hc₁ hc₂ hne hmem
  exact ⟨ℓ, (mem_dptnLines_dwell_iff inst s c₁ c₂ hc₁ hc₂ hne ℓ).mpr ⟨d₁, d₂, hcons, he₁, he₂⟩,
    d₁, hd₁, he₁, har⟩

/-- Every feasible `CGN` solution maps via `cgnRouteToDPTN` to a feasible `DPTN` solution of no
greater objective value (`z(DPTN) <= z(CGN)`). -/
theorem dptnOptVal_le_cgnOptVal [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] : dptnOptVal inst ≤ cgnOptVal inst := by
  classical
  refine le_csInf ⟨_, _, _, _, _, isCGNFeasible_zero inst, rfl⟩ ?_
  rintro obj ⟨x, u, y, z, hcgn, rfl⟩
  have hx0 := hcgn.1.1; have hu0 := hcgn.1.2.1; have hdem := hcgn.1.2.2.1
  have hcgncap := (isCGNCapacity_iff_forall_run inst x y).mp hcgn.1.2.2.2
  let proj : ∀ {k : OD}, CGNRoute inst k → DPTNRoute inst k := fun p ↦ cgnRouteToDPTN inst p
  have hmaps : ∀ {k : OD} (p : CGNRoute inst k), proj p ∈ dptnRouteFinset inst k := fun p ↦
    (mem_dptnRouteFinset_iff inst).mpr (isDPTNRoute_cgnRouteToDPTN inst p)
  let x' : ∀ k : OD, DPTNRoute inst k → ℝ := fun k q ↦
    ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ proj p = q), x k p
  have hcap' : IsDPTNCapacity inst x' y := by
    rw [isDPTNCapacity_def]; intro a ha
    calc
      _ = ∑ k : OD, ∑ q ∈ (dptnRouteFinset inst k).filter (fun q ↦ a ∈ q.1.arrows), x' k q :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
      _ = ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter (fun p ↦ a ∈ (proj p).1.arrows), x k p :=
          Finset.sum_congr rfl fun k _ ↦ sum_filter_pushforward _ _ proj (fun p _ ↦ hmaps p) _ (x k)
      _ ≤ _ := by
        rcases a with ⟨u₁, v₁, e⟩
        refine dptnHom_cases inst (P := fun {u₁ v₁} e ↦ DPTNHom.isRD e →
          ∑ k : OD, ∑ p ∈ (cgnRouteFinset inst k).filter
            (fun p ↦ (⟨u₁, v₁, e⟩ : Σ u v : DPTNVertex inst, DPTNHom inst u v) ∈ (proj p).1.arrows),
            x k p ≤ ∑ ℓ ∈ dptnLines inst e, inst.lineCap ℓ * (y ℓ : ℝ)) ?_ ?_ ?_ ?_ ?_ e ha
        · intro s c hc h; exact absurd h (DPTNHom.not_isRD_board s c hc)
        · intro s c hc h; exact absurd h (DPTNHom.not_isRD_alight s c hc)
        · intro d _
          refine sum_cap_biUnion_le (cgnRouteFinset inst) (dptnLines inst (DPTNHom.run d)) _
            (fun ℓ _ p ↦ ∃ hℓ : ℓ ∈ dptnLines inst (DPTNHom.run d),
              cgnRunArrow inst ℓ d ((mem_dptnLines_run_iff inst d ℓ).mp hℓ) ∈ p.1.arrows)
            x hx0 _ (fun _ p _ hp ↦ ?_) (fun ℓ hℓ ↦ ?_)
          · obtain ⟨ℓ, hℓ, _, har'⟩ := exists_cgnRunArrow_of_mem_cgnRouteToDPTN_run inst p d hp
            exact ⟨ℓ, hℓ, hℓ, har'⟩
          · exact (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (by ext p; simp [hℓ])
              fun _ _ ↦ rfl).trans_le (hcgncap ℓ d ((mem_dptnLines_run_iff inst d ℓ).mp hℓ))
        · intro s c₁ c₂ hc₁ hc₂ hne _
          have hex_d1 : ∀ ℓ ∈ dptnLines inst (DPTNHom.dwell s c₁ c₂ hc₁ hc₂ hne),
              ∃ d₁ ∈ (inst.line ℓ).darts, d₁.edge = c₁.1 := fun ℓ hℓ ↦ by
            obtain ⟨d₁, _, hcons, hed₁, _⟩ :=
              (mem_dptnLines_dwell_iff inst s c₁ c₂ hc₁ hc₂ hne ℓ).mp hℓ
            exact ⟨d₁, hcons.1, hed₁⟩
          choose d₁ hd₁ hed₁ using hex_d1
          refine sum_cap_biUnion_le (cgnRouteFinset inst)
            (dptnLines inst (DPTNHom.dwell s c₁ c₂ hc₁ hc₂ hne)) _
            (fun ℓ _ p ↦ ∃ hℓ : ℓ ∈ dptnLines inst (DPTNHom.dwell s c₁ c₂ hc₁ hc₂ hne),
              cgnRunArrow inst ℓ (d₁ ℓ hℓ) (hd₁ ℓ hℓ) ∈ p.1.arrows)
            x hx0 _ (fun _ p _ hp ↦ ?_) (fun ℓ hℓ ↦ ?_)
          · obtain ⟨ℓ, hℓ, d', hd', hed', har'⟩ :=
              exists_cgnRunArrow_of_mem_cgnRouteToDPTN_dwell inst p s c₁ c₂ hc₁ hc₂ hne hp
            have hdeq :=
              directedLine_dart_eq_of_edge_eq hd' (hd₁ ℓ hℓ) (hed'.trans (hed₁ ℓ hℓ).symm)
            subst hdeq; exact ⟨ℓ, hℓ, hℓ, har'⟩
          · exact (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (by ext p; simp [hℓ])
              fun _ _ ↦ rfl).trans_le (hcgncap ℓ (d₁ ℓ hℓ) (hd₁ ℓ hℓ))
        · intro s c₁ c₂ hc₁ hc₂ hne h
          exact absurd h (DPTNHom.not_isRD_transfer s c₁ c₂ hc₁ hc₂ hne)
  have hfeas : IsDPTNFeasible inst x' u y z := by
    rw [isDPTNFeasible_def]
    exact ⟨fun k q ↦ Finset.sum_nonneg fun p _ ↦ hx0 k p, hu0, fun k ↦ by
      rw [Finset.sum_fiberwise_of_maps_to (g := proj) (fun p _ ↦ hmaps p) _]; exact hdem k,
      hcap', hcgn.2⟩
  refine (dptnOptVal_le_of_feasible inst hfeas).trans ?_
  rw [dptnObj_def, cgnObj_def]
  exact add_le_add (Finset.sum_le_sum fun k _ ↦ sum_cost_pushforward_le _ _ proj
    (fun p _ ↦ hmaps p) _ _ (x k) (fun p _ ↦ hx0 k p)
    (fun p _ ↦ dptnRouteTime_cgnRouteToDPTN_le inst p)) le_rfl

end CGNToDPTN

/-! ### Complete Section 4.3 Model Hierarchy -/

section FullHierarchy

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Complete Section 4.3 optimal objective value hierarchy:
`z(PTN) <= z(PTN-BDC) <= z(PTN-FDC) <= z(CGN)` and `z(PTN) <= z(DPTN) <= z(CGN)`. -/
theorem model_hierarchy [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    (ptnOptVal inst ≤ ptnBDCOptVal inst ∧
      ptnBDCOptVal inst ≤ ptnFDCOptVal inst ∧
      ptnFDCOptVal inst ≤ cgnOptVal inst) ∧
    (ptnOptVal inst ≤ dptnOptVal inst ∧ dptnOptVal inst ≤ cgnOptVal inst) :=
  ⟨⟨ptnOptVal_le_ptnBDCOptVal inst, ptnBDCOptVal_le_ptnFDCOptVal inst,
    ptnFDCOptVal_le_cgnOptVal inst⟩,
   ⟨ptnOptVal_le_dptnOptVal inst, dptnOptVal_le_cgnOptVal inst⟩⟩

end FullHierarchy

/-! ### Direct CGN Routes and Directed Lines as Zero-Transfer DPTN Routes (Section 6) -/

section DirectAndLineCharacterization

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Every direct CGN route (`cgnRouteTransfers = 0`) maps to a zero-transfer DPTN route. -/
theorem dptnRouteTransfers_cgnRouteToDPTN_eq_zero {k : OD} (p : CGNRoute inst k)
    (hz : cgnRouteTransfers inst p = 0) :
    dptnRouteTransfers inst (cgnRouteToDPTN inst p) = 0 :=
  Nat.eq_zero_of_le_zero (hz ▸ dptnRouteTransfers_cgnRouteToDPTN_le inst p)

private def walkToSteps (ℓ : L) :
    ∀ {u v : S} (w : inst.ptn.Walk u v),
      (∀ d ∈ w.darts, d ∈ (inst.line ℓ).darts) → Bool → List (CGNStep inst)
  | _, _, .nil, _, _ => []
  | u, _, .cons h w', hmem, flg =>
    ⟨ℓ, ⟨(u, _), h⟩, hmem _ List.mem_cons_self, flg⟩ ::
      walkToSteps ℓ w' (fun d hd ↦ hmem d (List.mem_cons_of_mem _ hd)) true

private lemma walk_eq_nil_props {x v : S} (w : inst.ptn.Walk x v) (h : w.darts = []) :
    x = v ∧ w.support = [x] := by cases w with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => cases h

private lemma walkToSteps_props (ℓ : L) {u v : S} (w : inst.ptn.Walk u v)
    (hmem : ∀ d ∈ w.darts, d ∈ (inst.line ℓ).darts) (flg : Bool) :
    (walkToSteps inst ℓ w hmem flg).map (·.dart) = w.darts ∧
    (∀ st ∈ walkToSteps inst ℓ w hmem flg, st.line = ℓ) ∧
    (flg = true → ∀ st ∈ walkToSteps inst ℓ w hmem flg, st.dwellFromPrev = true) ∧
    (walkToSteps inst ℓ w hmem flg).IsChain (cgnStepAdj inst) ∧
    (∀ hne : walkToSteps inst ℓ w hmem flg ≠ [],
      ((walkToSteps inst ℓ w hmem flg).head hne).dart.fst = u ∧
      ((walkToSteps inst ℓ w hmem flg).head hne).dwellFromPrev = flg ∧
      ((walkToSteps inst ℓ w hmem flg).getLast hne).dart.snd = v ∧
      stepStations inst (walkToSteps inst ℓ w hmem flg) = w.support ∧
      ∀ st ∈ (walkToSteps inst ℓ w hmem flg).tail, st.dwellFromPrev = true) := by
  induction w generalizing flg with
  | nil =>
    refine ⟨rfl, ?_, ?_, List.IsChain.nil, fun h ↦ absurd rfl h⟩
    · simp [walkToSteps]
    · simp [walkToSteps]
  | @cons u x v h w' ih =>
    dsimp only [walkToSteps]
    let hm' : ∀ d ∈ w'.darts, d ∈ (inst.line ℓ).darts :=
      fun d hd ↦ hmem d (List.mem_cons_of_mem _ hd)
    obtain ⟨hmap', hl', ht', hc', hne'⟩ := ih hm' true
    let st₀ : CGNStep inst := ⟨ℓ, ⟨(u, x), h⟩, hmem _ List.mem_cons_self, flg⟩
    set ls' := walkToSteps inst ℓ w' hm' true
    change (st₀ :: ls').map (·.dart) = _ ∧ (∀ st ∈ st₀ :: ls', _) ∧
      (flg = true → ∀ st ∈ st₀ :: ls', _) ∧ (st₀ :: ls').IsChain _ ∧
      ∀ hne : st₀ :: ls' ≠ [],
        ((st₀ :: ls').head hne).dart.fst = u ∧
        ((st₀ :: ls').head hne).dwellFromPrev = flg ∧
        ((st₀ :: ls').getLast hne).dart.snd = v ∧
        stepStations inst (st₀ :: ls') = (SimpleGraph.Walk.cons h w').support ∧
        ∀ st ∈ (st₀ :: ls').tail, st.dwellFromPrev = true
    refine ⟨congrArg (st₀.dart :: ·) hmap',
      fun st hst ↦ (List.mem_cons.mp hst).elim (fun h ↦ h ▸ rfl) (hl' st),
      fun hf st hst ↦ (List.mem_cons.mp hst).elim (fun h ↦ h ▸ hf) (ht' rfl st), ?_, ?_⟩
    · by_cases hls : ls' = []
      · rw [hls]; exact List.isChain_singleton _
      · obtain ⟨hst1, _, _, _, _⟩ := hne' hls
        obtain ⟨st₁, rest, hcons⟩ := List.exists_cons_of_ne_nil hls
        have hl1 : st₁.line = ℓ := hl' st₁ (hcons ▸ List.mem_cons_self)
        have hst1' : st₁.dart.fst = x := by
          have := hst1; simp only [hcons, List.head_cons] at this; exact this
        rw [hcons, List.isChain_cons_cons]
        exact ⟨⟨hst1'.symm, fun _ ↦ hl1.symm⟩, hcons ▸ hc'⟩
    · intro _; refine ⟨rfl, rfl, ?_, ?_, ht' rfl⟩
      · by_cases hls : ls' = []
        · have hw0 : w'.darts = [] := by rw [← hmap']; simp [hls]
          simp only [hls, List.getLast_singleton]; exact (walk_eq_nil_props inst w' hw0).1
        · rw [List.getLast_cons hls]; exact (hne' hls).2.2.1
      · by_cases hls : ls' = []
        · have hw0 : w'.darts = [] := by rw [← hmap']; simp [hls]
          simp [st₀, hls, stepStations, (walk_eq_nil_props inst w' hw0).2]
        · obtain ⟨hst1, _, _, hstat', _⟩ := hne' hls
          obtain ⟨st₁, rest, hcons⟩ := List.exists_cons_of_ne_nil hls
          have hst1' : st₁.dart.fst = x := by
            have := hst1; simp only [hcons, List.head_cons] at this; exact this
          rw [hcons, stepStations_cons_cons inst hst1'.symm, ← hcons, hstat']; rfl

/-- Existence of the canonical zero-transfer DPTN route realizing a directed line `ℓ`. -/
theorem exists_lineToDPTNRoute (ℓ : L) :
    ∃ q : TauCeti.SimplePath (DPTNHom inst) (.od (inst.line ℓ).src) (.od (inst.line ℓ).dst),
      IsDPTNRoute inst q ∧ dptnRouteTransfers inst q = 0 ∧
      dptnRouteTime inst q = inst.ptnPathTime (inst.line ℓ).path ∧
      ∀ a ∈ q.1.arrows, DPTNHom.isRD a.2.2 →
        (∃ d ∈ (inst.line ℓ).darts, a = dptnRunArrow inst d) ∨
        (∃ (s : S) (c₁ c₂ : inst.ptn.edgeSet) (hc₁ : s ∈ c₁.1) (hc₂ : s ∈ c₂.1) (hne : c₁ ≠ c₂),
          a = dptnDwellArrow inst s c₁ c₂ hc₁ hc₂ hne ∧
          ∃ d₁ d₂ : inst.ptn.Dart, (inst.line ℓ).ConsecutiveDarts s d₁ d₂ ∧
            d₁.edge = c₁.1 ∧ d₂.edge = c₂.1) := by
  let hmem : ∀ d ∈ (inst.line ℓ).walk.darts, d ∈ (inst.line ℓ).darts :=
    fun _ h ↦ DirectedLine.darts_def (inst.line ℓ) ▸ h
  let ls := walkToSteps inst ℓ (inst.line ℓ).walk hmem false
  obtain ⟨hmap, hline, _, hchain, hne_props⟩ :=
    walkToSteps_props inst ℓ (inst.line ℓ).walk hmem false
  have hne : ls ≠ [] := fun h ↦ (inst.line ℓ).darts_ne_nil (by
    rw [DirectedLine.darts_def, ← hmap]; change ls.map (·.dart) = []; rw [h]; rfl)
  obtain ⟨hstart, hhead, hend, hstat, htail⟩ := hne_props hne
  let v : ValidCGNSteps inst (inst.line ℓ).src (inst.line ℓ).dst :=
    ⟨ls, hne, hstart, hend, hhead, hchain⟩
  obtain ⟨q, hroute, hrun_eq, htr_eq, harrows⟩ :=
    exists_dptnRoute_of_validSteps inst (directedLine_src_ne_dst (inst.line ℓ)) v
      (hstat.symm ▸ (DirectedLine.support_def (inst.line ℓ) ▸ (inst.line ℓ).support_nodup))
  have htr0 : dptnRouteTransfers inst q = 0 := by
    rw [htr_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro st hst; simp [htail st hst]
  have htime : dptnRouteTime inst q = inst.ptnPathTime (inst.line ℓ).path := by
    rw [dptnRouteTime_eq_running_of_transfers_eq_zero inst q htr0, hrun_eq,
      LinePlanningInstance.ptnPathTime_eq_sum_darts, ← DirectedLine.walk_def, ← hmap]
    change (ls.map _).sum = ((ls.map (·.dart)).map _).sum
    rw [List.map_map]; rfl
  refine ⟨q, hroute, htr0, htime, fun a ha hrd ↦ ?_⟩
  rcases harrows a ha with ⟨st, hst, rfl⟩ | ⟨st₁, st₂, hst₁, hst₂, _, hs, hne', rfl⟩ | hnot
  · exact Or.inl ⟨st.dart, hline st hst ▸ st.mem_darts, rfl⟩
  · exact Or.inr ⟨st₁.dart.snd, _, _, _, _, hne', rfl, st₁.dart, st₂.dart,
      (DirectedLine.consecutiveDarts_iff _ _ _ _).mpr
        ⟨hline st₁ hst₁ ▸ st₁.mem_darts, hline st₂ hst₂ ▸ st₂.mem_darts, rfl, hs.symm⟩, rfl, rfl⟩
  · exact False.elim (hnot hrd)

/-- Canonical zero-transfer DPTN route realizing directed line `ℓ` via running/dwelling arcs. -/
noncomputable def lineToDPTNRoute (ℓ : L) :
    TauCeti.SimplePath (DPTNHom inst) (.od (inst.line ℓ).src) (.od (inst.line ℓ).dst) :=
  Classical.choose (exists_lineToDPTNRoute inst ℓ)

/-- The canonical DPTN route of every directed line `ℓ` is a valid DPTN route. -/
theorem isDPTNRoute_lineToDPTNRoute (ℓ : L) : IsDPTNRoute inst (lineToDPTNRoute inst ℓ) :=
  (Classical.choose_spec (exists_lineToDPTNRoute inst ℓ)).1

/-- The canonical DPTN route of every directed line `ℓ` makes zero transfers. -/
theorem dptnRouteTransfers_lineToDPTNRoute (ℓ : L) :
    dptnRouteTransfers inst (lineToDPTNRoute inst ℓ) = 0 :=
  (Classical.choose_spec (exists_lineToDPTNRoute inst ℓ)).2.1

/-- The travel time of `lineToDPTNRoute inst ℓ` equals the PTN path travel time of `ℓ`. -/
theorem dptnRouteTime_lineToDPTNRoute (ℓ : L) :
    dptnRouteTime inst (lineToDPTNRoute inst ℓ) = inst.ptnPathTime (inst.line ℓ).path :=
  (Classical.choose_spec (exists_lineToDPTNRoute inst ℓ)).2.2.1

/-- Every running or dwelling arc traversed by `lineToDPTNRoute inst ℓ` is supported by line `ℓ`. -/
theorem mem_dptnLines_of_mem_lineToDPTNRoute [Fintype L] (ℓ : L)
    {a : Σ u v : DPTNVertex inst, DPTNHom inst u v}
    (ha : a ∈ (lineToDPTNRoute inst ℓ).1.arrows) (hrd : DPTNHom.isRD a.2.2) :
    ℓ ∈ dptnLines inst a.2.2 := by
  rcases (Classical.choose_spec (exists_lineToDPTNRoute inst ℓ)).2.2.2 a ha hrd with
    ⟨d, hd, rfl⟩ | ⟨s, c₁, c₂, hc₁, hc₂, hne, rfl, d₁, d₂, hcons, he₁, he₂⟩
  · exact (mem_dptnLines_run_iff inst d ℓ).mpr hd
  · exact (mem_dptnLines_dwell_iff inst s c₁ c₂ hc₁ hc₂ hne ℓ).mpr ⟨d₁, d₂, hcons, he₁, he₂⟩

end DirectAndLineCharacterization

end Papers.arxiv_2606_24386
