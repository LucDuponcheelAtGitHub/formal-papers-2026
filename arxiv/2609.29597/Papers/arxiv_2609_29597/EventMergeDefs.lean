module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, Christine Solnon, "KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle
   Routing Problem with Time Windows - Extended Version", arXiv:2609.29597,
   https://arxiv.org/abs/2609.29597. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29597.Defs

/-!
# Value-Axis Event Merge Algorithm and Step Bounds

Core algorithm definitions for the value-axis event merge (`composeChain`, Algorithm 1
`algo:compose_NDLCF`), linear breakpoint and sweep-step complexity bounds, and binary bracketing
tree evaluation (`Bracketing.evalChain`) for Florian Rascoussier, Romain Billot, Lina Fahed, and
Christine Solnon, *KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle Routing
Problem with Time Windows - Extended Version* (`arXiv:2609.29597v3`).

## Main declarations

- **Event merge algorithm and tree evaluation**:
  `emitPoint`, `MergeEvent`, `MergeEvent.emit`, `MergeEvent.rawPoints`, `advanceWhile`,
  `chooseEventVal`, `extractAxisSlice`, `nextMergeStep`, `composeRun`, `composeEvents`,
  `composeChain`, `composeEventCount`, `composeConsumedCount`, `Bracketing.evalChain`.
- **Linear complexity bounds**:
  `length_composeChain_le`, `composeEventCount_le`, `composeConsumedCount_le`.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `algo:compose_NDLCF` (`subsec:composition`): `emitPoint`, `MergeEvent`, `MergeEvent.emit`,
    `composeEvents`, `composeChain`, `composeEventCount`, `composeConsumedCount`,
    `Bracketing.evalChain`.
  - `theorem:merge` (`subsec:taxonomy`, complexity in `app:taxonomy-proofs`):
    `length_composeChain_le`, `composeEventCount_le`, `composeConsumedCount_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_29597

/-! ### 1. Exact Value-Axis Event Merge Algorithm and Step Bounds -/

/-- Appends `pt` to `acc` unless `acc` is non-empty and its last element already equals `pt`. -/
noncomputable def emitPoint (acc : List (ℝ × ℝ)) (pt : ℝ × ℝ) : List (ℝ × ℝ) :=
  if h : acc ≠ [] then
    @ite _ (acc.getLast h = pt) (Classical.propDecidable _) acc (acc ++ [pt])
  else [pt]

theorem emitPoint_def (acc : List (ℝ × ℝ)) (pt : ℝ × ℝ) :
    emitPoint acc pt =
      if h : acc ≠ [] then
        @ite _ (acc.getLast h = pt) (Classical.propDecidable _) acc (acc ++ [pt])
      else [pt] := by rfl

@[simp, grind =]
theorem emitPoint_nil (pt : ℝ × ℝ) : emitPoint [] pt = [pt] := by simp [emitPoint_def]

@[simp]
theorem emitPoint_of_getLast_eq {acc : List (ℝ × ℝ)} (h : acc ≠ []) {pt : ℝ × ℝ}
    (heq : acc.getLast h = pt) : emitPoint acc pt = acc := by
  classical simp [emitPoint_def, h, heq]

theorem emitPoint_of_getLast_ne {acc : List (ℝ × ℝ)} (h : acc ≠ []) {pt : ℝ × ℝ}
    (hne : acc.getLast h ≠ pt) : emitPoint acc pt = acc ++ [pt] := by
  classical simp [emitPoint_def, h, hne]

@[simp]
theorem emitPoint_ne_nil (acc : List (ℝ × ℝ)) (pt : ℝ × ℝ) : emitPoint acc pt ≠ [] := by
  classical
  rcases eq_or_ne acc [] with rfl | h
  · simp
  · by_cases heq : acc.getLast h = pt <;> simp [emitPoint_def, h, heq]

@[simp, grind =]
theorem getLast_emitPoint (acc : List (ℝ × ℝ)) (pt : ℝ × ℝ) :
    (emitPoint acc pt).getLast (emitPoint_ne_nil acc pt) = pt := by
  classical
  rcases eq_or_ne acc [] with rfl | h
  · simp
  · by_cases heq : acc.getLast h = pt
    · simp [emitPoint_of_getLast_eq h heq, heq]
    · simp [emitPoint_of_getLast_ne h heq]

@[simp, grind =]
theorem mem_emitPoint_iff {acc : List (ℝ × ℝ)} {pt q : ℝ × ℝ} :
    q ∈ emitPoint acc pt ↔ q ∈ acc ∨ q = pt := by
  classical
  rcases eq_or_ne acc [] with rfl | h
  · simp
  · by_cases heq : acc.getLast h = pt
    · rw [emitPoint_of_getLast_eq h heq]
      exact ⟨Or.inl, fun hq ↦ hq.elim id fun hqp ↦ hqp ▸ heq ▸ List.getLast_mem h⟩
    · simp [emitPoint_of_getLast_ne h heq]

/-- Appending a point via `emitPoint` increases chain length by at most `1`. -/
theorem length_emitPoint_le (acc : List (ℝ × ℝ)) (pt : ℝ × ℝ) :
    (emitPoint acc pt).length ≤ acc.length + 1 := by
  classical
  rcases eq_or_ne acc [] with rfl | h
  · simp
  · by_cases heq : acc.getLast h = pt
    · rw [emitPoint_of_getLast_eq h heq]; omega
    · rw [emitPoint_of_getLast_ne h heq]; simp

/-- If `acc` is a breakpoint chain whose last point is coordinatewise `≤ pt`, then
`emitPoint acc pt` is also a breakpoint chain. -/
theorem IsBreakpointChain.emitPoint {acc : List (ℝ × ℝ)} {pt : ℝ × ℝ}
    (hacc : IsBreakpointChain acc)
    (hle : ∀ h : acc ≠ [], (acc.getLast h).1 ≤ pt.1 ∧ (acc.getLast h).2 ≤ pt.2) :
    IsBreakpointChain (emitPoint acc pt) := by
  classical
  rcases eq_or_ne acc [] with rfl | h
  · simp
  · by_cases heq : acc.getLast h = pt
    · rwa [emitPoint_of_getLast_eq h heq]
    · rw [emitPoint_of_getLast_ne h heq, isBreakpointChain_def]
      rw [isBreakpointChain_def] at hacc
      exact hacc.append (List.isChain_singleton pt) fun x hx y hy ↦ by
        rw [Option.mem_def, List.getLast?_eq_some_getLast h, Option.some.injEq] at hx
        rw [List.head?_cons, Option.mem_some_iff] at hy
        subst hx; subst hy
        exact ⟨(hle h).1, (hle h).2, heq⟩

/-- Single event record `(ev, ys, ts)` produced during one iteration of the value-axis sweep in
`composeChain`, storing the event value `ev`, the gathered or interpolated outer ordinates `ys`,
and the gathered or interpolated inner abscissae `ts`. -/
@[ext]
structure MergeEvent where
  /-- Event value on the shared inner-ordinate / outer-abscissa axis. -/
  ev : ℝ
  /-- Gathered outer ordinates at `ev` (or single interpolated value `f(ev)`). -/
  ys : List ℝ
  /-- Gathered inner abscissae at value `ev` (or single interpolated abscissa). -/
  ts : List ℝ

/-- Emits the bottom edge `(t, ys₁)` for `t ∈ e.ts` followed by the right edge `(ts_last, y)` for
`y ∈ e.ys.tail` onto `acc`. -/
noncomputable def MergeEvent.emit (acc : List (ℝ × ℝ)) (e : MergeEvent) : List (ℝ × ℝ) :=
  if h : e.ys ≠ [] ∧ e.ts ≠ [] then
    let y₁ := e.ys.head h.1
    let tLast := e.ts.getLast h.2
    let acc₁ := e.ts.foldl (fun a t ↦ emitPoint a (t, y₁)) acc
    e.ys.tail.foldl (fun a y ↦ emitPoint a (tLast, y)) acc₁
  else acc

theorem MergeEvent.emit_def (acc : List (ℝ × ℝ)) (e : MergeEvent) :
    e.emit acc =
      if h : e.ys ≠ [] ∧ e.ts ≠ [] then
        let y₁ := e.ys.head h.1
        let tLast := e.ts.getLast h.2
        let acc₁ := e.ts.foldl (fun a t ↦ emitPoint a (t, y₁)) acc
        e.ys.tail.foldl (fun a y ↦ emitPoint a (tLast, y)) acc₁
      else acc := by rfl

/-- Raw un-deduplicated sequence of bottom-edge and right-edge points emitted by a `MergeEvent`. -/
noncomputable def MergeEvent.rawPoints (e : MergeEvent) : List (ℝ × ℝ) :=
  if h : e.ys ≠ [] ∧ e.ts ≠ [] then
    e.ts.map (fun t ↦ (t, e.ys.head h.1)) ++ e.ys.tail.map (fun y ↦ (e.ts.getLast h.2, y))
  else []

theorem MergeEvent.rawPoints_def (e : MergeEvent) :
    e.rawPoints =
      if h : e.ys ≠ [] ∧ e.ts ≠ [] then
        e.ts.map (fun t ↦ (t, e.ys.head h.1)) ++ e.ys.tail.map (fun y ↦ (e.ts.getLast h.2, y))
      else [] := rfl

private lemma MergeEvent.emit_eq_foldl_rawPoints (acc : List (ℝ × ℝ)) (e : MergeEvent) :
    e.emit acc = e.rawPoints.foldl emitPoint acc := by
  rw [MergeEvent.emit_def, MergeEvent.rawPoints]
  split_ifs with hne
  · simp only [List.foldl_append, List.foldl_map]
  · simp

private lemma length_foldl_emitPoint_le (pts acc : List (ℝ × ℝ)) :
    (pts.foldl emitPoint acc).length ≤ acc.length + pts.length := by
  induction pts generalizing acc with
  | nil => simp
  | cons p rest ih =>
    have := ih (emitPoint acc p); have := length_emitPoint_le acc p
    simp only [List.foldl_cons, List.length_cons]; omega

/-- Membership in `pts.foldl emitPoint acc` reduces to membership in `acc` or `pts`. -/
theorem mem_foldl_emitPoint_iff_mem (pts acc : List (ℝ × ℝ)) (q : ℝ × ℝ) :
    q ∈ pts.foldl emitPoint acc ↔ q ∈ acc ∨ q ∈ pts := by
  induction pts generalizing acc with
  | nil => simp
  | cons p rest ih => simp only [List.foldl_cons, ih, mem_emitPoint_iff, List.mem_cons, or_assoc]

/-- Folding `MergeEvent.emit` across `es` equals folding `emitPoint` over
`es.flatMap MergeEvent.rawPoints`. -/
theorem foldl_emit_eq_foldl_flatMap (es : List MergeEvent) (acc : List (ℝ × ℝ)) :
    es.foldl MergeEvent.emit acc = (es.flatMap MergeEvent.rawPoints).foldl emitPoint acc := by
  induction es generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append,
      ← MergeEvent.emit_eq_foldl_rawPoints, ih]

private lemma MergeEvent.length_emit_le (acc : List (ℝ × ℝ)) (e : MergeEvent) :
    (e.emit acc).length ≤
      if e.ys ≠ [] ∧ e.ts ≠ [] then acc.length + e.ts.length + (e.ys.length - 1)
      else acc.length := by
  rw [MergeEvent.emit_eq_foldl_rawPoints]
  have h1 := length_foldl_emitPoint_le e.rawPoints acc
  split_ifs with hne
  · have hraw : e.rawPoints.length = e.ts.length + (e.ys.length - 1) := by
      simp [MergeEvent.rawPoints, hne]
    omega
  · simp only [MergeEvent.rawPoints, hne, ↓reduceDIte, List.length_nil] at h1
    simp only [MergeEvent.rawPoints, hne, ↓reduceDIte, List.foldl_nil, le_refl]

/-- Advances index `k` through `β` while predicate `P` holds. -/
noncomputable def advanceWhile (P : ℝ × ℝ → Prop) (β : List (ℝ × ℝ)) (k : ℕ) : ℕ := by
  classical
  exact if hk : k < β.length then
    if P (β[k]'hk) then advanceWhile P β (k + 1) else k
  else k
termination_by β.length - k

private lemma advanceWhile_of_lt_pos {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)} {k : ℕ}
    (hk : k < β.length) (hP : P (β[k]'hk)) : advanceWhile P β k = advanceWhile P β (k + 1) := by
  rw [advanceWhile]; classical simp [hk, hP]

private lemma advanceWhile_of_lt_neg {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)} {k : ℕ}
    (hk : k < β.length) (hP : ¬ P (β[k]'hk)) : advanceWhile P β k = k := by
  rw [advanceWhile]; classical simp [hk, hP]

private lemma advanceWhile_of_le {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)} {k : ℕ}
    (hk : β.length ≤ k) : advanceWhile P β k = k := by
  rw [advanceWhile]; simp [Nat.not_lt.2 hk]

theorem le_advanceWhile (P : ℝ × ℝ → Prop) (β : List (ℝ × ℝ)) (k : ℕ) :
    k ≤ advanceWhile P β k := by
  classical
  by_cases hk : k < β.length
  · by_cases hP : P (β[k]'hk)
    · rw [advanceWhile_of_lt_pos hk hP]; exact Nat.le_of_lt (le_advanceWhile P β (k + 1))
    · rw [advanceWhile_of_lt_neg hk hP]
  · rw [advanceWhile_of_le (Nat.not_lt.1 hk)]
termination_by β.length - k

theorem advanceWhile_le_length {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)} {k : ℕ}
    (hk : k ≤ β.length) : advanceWhile P β k ≤ β.length := by
  classical
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [advanceWhile_of_le le_rfl]
  · by_cases hP : P (β[k]'hlt)
    · rw [advanceWhile_of_lt_pos hlt hP]; exact advanceWhile_le_length (Nat.succ_le_of_lt hlt)
    · rw [advanceWhile_of_lt_neg hlt hP]; exact hk
termination_by β.length - k

theorem prop_of_lt_advanceWhile {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)} {k m : ℕ}
    (hkm : k ≤ m) (hmlt : m < advanceWhile P β k) :
    ∃ hm : m < β.length, P (β[m]'hm) := by
  classical
  by_cases hk : k < β.length
  · by_cases hP : P (β[k]'hk)
    · rw [advanceWhile_of_lt_pos hk hP] at hmlt
      rcases eq_or_lt_of_le hkm with rfl | hklt
      · exact ⟨hk, hP⟩
      · exact prop_of_lt_advanceWhile (Nat.succ_le_of_lt hklt) hmlt
    · rw [advanceWhile_of_lt_neg hk hP] at hmlt; omega
  · rw [advanceWhile_of_le (Nat.not_lt.1 hk)] at hmlt; omega
termination_by β.length - k

theorem not_prop_advanceWhile {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)} {k : ℕ}
    (hlt : advanceWhile P β k < β.length) : ¬ P (β[advanceWhile P β k]'hlt) := by
  classical
  by_cases hk : k < β.length
  · by_cases hP : P (β[k]'hk)
    · have hlt' : advanceWhile P β (k + 1) < β.length := by rwa [← advanceWhile_of_lt_pos hk hP]
      simpa only [advanceWhile_of_lt_pos hk hP] using not_prop_advanceWhile hlt'
    · simpa only [advanceWhile_of_lt_neg hk hP] using hP
  · exact absurd (lt_of_le_of_lt (by rw [advanceWhile_of_le (Nat.not_lt.1 hk)]) hlt) hk
termination_by β.length - k

theorem lt_advanceWhile_of_prop {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)} {k : ℕ}
    (hk : k < β.length) (hP : P (β[k]'hk)) : k < advanceWhile P β k := by
  rw [advanceWhile_of_lt_pos hk hP]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_advanceWhile P β (k + 1))

/-- Selects the smallest in-band outer abscissa or inner ordinate at indices `(i, j)`. -/
noncomputable def chooseEventVal (βf βg : List (ℝ × ℝ)) (hi : ℝ) (i j : ℕ) : ℝ := by
  classical
  exact if hfi : i < βf.length then
    if (βf[i]'hfi).1 ≤ hi then
      if hgj : j < βg.length then
        if (βg[j]'hgj).2 ≤ hi then min (βf[i]'hfi).1 (βg[j]'hgj).2
        else (βf[i]'hfi).1
      else (βf[i]'hfi).1
    else if hgj : j < βg.length then (βg[j]'hgj).2 else hi
  else if hgj : j < βg.length then (βg[j]'hgj).2 else hi

/-- Extracts consecutive coordinates at `ev` or interpolates across the enclosing piece. -/
noncomputable def extractAxisSlice (valProj : ℝ × ℝ → ℝ)
    (interp : ℝ × ℝ → ℝ × ℝ → ℝ → ℝ) (β : List (ℝ × ℝ)) (ev : ℝ) (k k' : ℕ) : List ℝ :=
  let raw := ((β.drop k).take (k' - k)).map valProj
  if raw = [] then
    if h : 0 < k' ∧ k' < β.length then [interp (β[k' - 1]'(by omega)) (β[k']'h.2) ev] else []
  else raw

theorem extractAxisSlice_def (valProj : ℝ × ℝ → ℝ)
    (interp : ℝ × ℝ → ℝ × ℝ → ℝ → ℝ) (β : List (ℝ × ℝ)) (ev : ℝ) (k k' : ℕ) :
    extractAxisSlice valProj interp β ev k k' =
      let raw := ((β.drop k).take (k' - k)).map valProj
      if raw = [] then
        if h : 0 < k' ∧ k' < β.length then [interp (β[k' - 1]'(by omega)) (β[k']'h.2) ev] else []
      else raw := rfl

/-- Executes one value-axis event step from indices `(i, j)` up to upper bound `hi`. -/
noncomputable def nextMergeStep (βf βg : List (ℝ × ℝ)) (hi : ℝ) (i j : ℕ) :
    MergeEvent × ℕ × ℕ :=
  let ev := chooseEventVal βf βg hi i j
  let i' := advanceWhile (fun p ↦ p.1 = ev) βf i
  let j' := advanceWhile (fun p ↦ p.2 = ev) βg j
  (⟨ev, extractAxisSlice Prod.snd linearInterp βf ev i i',
    extractAxisSlice Prod.fst ordinateInterp βg ev j j'⟩, i', j')

theorem chooseEventVal_spec {βf βg : List (ℝ × ℝ)} {hi : ℝ} {i j : ℕ}
    (hguard : (∃ hf : i < βf.length, (βf[i]'hf).1 ≤ hi) ∨
      (∃ hg : j < βg.length, (βg[j]'hg).2 ≤ hi)) :
    let ev := chooseEventVal βf βg hi i j
    ev ≤ hi ∧ (∀ hf : i < βf.length, ev ≤ (βf[i]'hf).1) ∧
      (∀ hg : j < βg.length, ev ≤ (βg[j]'hg).2) ∧
      ((∃ hf : i < βf.length, (βf[i]'hf).1 = ev) ∨
        (∃ hg : j < βg.length, (βg[j]'hg).2 = ev)) := by
  classical
  by_cases hfi : i < βf.length
  · by_cases hfle : (βf[i]'hfi).1 ≤ hi
    · by_cases hgj : j < βg.length
      · by_cases hgle : (βg[j]'hgj).2 ≤ hi
        · have hev : chooseEventVal βf βg hi i j = min (βf[i]'hfi).1 (βg[j]'hgj).2 := by
            simp [chooseEventVal, hfi, hfle, hgj, hgle]
          rw [hev]
          refine ⟨le_trans (min_le_left _ _) hfle, fun _ ↦ min_le_left _ _,
            fun _ ↦ min_le_right _ _, ?_⟩
          rcases min_choice (βf[i]'hfi).1 (βg[j]'hgj).2 with hmin | hmin
          · exact Or.inl ⟨hfi, hmin.symm⟩
          · exact Or.inr ⟨hgj, hmin.symm⟩
        · have hev : chooseEventVal βf βg hi i j = (βf[i]'hfi).1 := by
            simp [chooseEventVal, hfi, hfle, hgj, hgle]
          rw [hev]
          exact ⟨hfle, fun _ ↦ le_rfl,
            fun _ ↦ le_of_lt (lt_of_le_of_lt hfle (not_le.1 hgle)), Or.inl ⟨hfi, rfl⟩⟩
      · have hev : chooseEventVal βf βg hi i j = (βf[i]'hfi).1 := by
          simp [chooseEventVal, hfi, hfle, hgj]
        rw [hev]
        exact ⟨hfle, fun _ ↦ le_rfl, fun hg ↦ absurd hg hgj, Or.inl ⟨hfi, rfl⟩⟩
    · rcases hguard with ⟨_, hfle'⟩ | ⟨hgj, hgle⟩
      · exact absurd hfle' hfle
      · have hev : chooseEventVal βf βg hi i j = (βg[j]'hgj).2 := by
          simp [chooseEventVal, hfi, hfle, hgj]
        rw [hev]
        exact ⟨hgle, fun _ ↦ le_of_lt (lt_of_le_of_lt hgle (not_le.1 hfle)),
          fun _ ↦ le_rfl, Or.inr ⟨hgj, rfl⟩⟩
  · rcases hguard with ⟨hf', _⟩ | ⟨hgj, hgle⟩
    · exact absurd hf' hfi
    · have hev : chooseEventVal βf βg hi i j = (βg[j]'hgj).2 := by
        simp [chooseEventVal, hfi, hgj]
      rw [hev]
      exact ⟨hgle, fun hf ↦ absurd hf hfi, fun _ ↦ le_rfl, Or.inr ⟨hgj, rfl⟩⟩

private lemma nextMergeStep_progress {βf βg : List (ℝ × ℝ)} {hi : ℝ} {i j : ℕ}
    (hguard : (∃ hf : i < βf.length, (βf[i]'hf).1 ≤ hi) ∨
      (∃ hg : j < βg.length, (βg[j]'hg).2 ≤ hi)) :
    let step := nextMergeStep βf βg hi i j
    i ≤ step.2.1 ∧ j ≤ step.2.2 ∧
      ((i < step.2.1 ∧ i < βf.length) ∨ (j < step.2.2 ∧ j < βg.length)) := by
  obtain ⟨_, _, _, hhit⟩ := chooseEventVal_spec hguard
  refine ⟨le_advanceWhile _ βf i, le_advanceWhile _ βg j, ?_⟩
  rcases hhit with ⟨hfi, heq⟩ | ⟨hgj, heq⟩
  · exact Or.inl ⟨lt_advanceWhile_of_prop hfi heq, hfi⟩
  · exact Or.inr ⟨lt_advanceWhile_of_prop hgj heq, hgj⟩

theorem nextMergeStep_measure_lt {βf βg : List (ℝ × ℝ)} {hi : ℝ} {i j : ℕ}
    (hguard : (∃ hf : i < βf.length, (βf[i]'hf).1 ≤ hi) ∨
      (∃ hg : j < βg.length, (βg[j]'hg).2 ≤ hi)) :
    let step := nextMergeStep βf βg hi i j
    (βf.length - step.2.1) + (βg.length - step.2.2) < (βf.length - i) + (βg.length - j) := by
  obtain ⟨hi_le, hj_le, hprog⟩ := nextMergeStep_progress hguard
  omega

/-- Tail-recursive sweep producing the sequence of `MergeEvent`s and final indices `(i, j)`. -/
noncomputable def composeRun (βf βg : List (ℝ × ℝ)) (hi : ℝ) (i j : ℕ) :
    List MergeEvent × ℕ × ℕ := by
  classical
  exact if hguard : (∃ hf : i < βf.length, (βf[i]'hf).1 ≤ hi) ∨
      (∃ hg : j < βg.length, (βg[j]'hg).2 ≤ hi) then
    let step := nextMergeStep βf βg hi i j
    have _ := nextMergeStep_measure_lt hguard
    let rest := composeRun βf βg hi step.2.1 step.2.2
    (step.1 :: rest.1, rest.2)
  else ([], i, j)
termination_by (βf.length - i) + (βg.length - j)

/-- Sequence of `MergeEvent` records executed during the value-axis sweep of
`composeChain βf βg`. -/
noncomputable def composeEvents (βf βg : List (ℝ × ℝ)) : List MergeEvent := by
  classical
  exact if hf : βf = [] then []
  else if hg : βg = [] then []
  else
    let lo := max (βf.head hf).1 (βg.head hg).2
    let hi := min (βf.getLast hf).1 (βg.getLast hg).2
    if hi < lo then []
    else
      (composeRun βf βg hi (advanceWhile (fun p ↦ p.1 < lo) βf 0)
        (advanceWhile (fun p ↦ p.2 < lo) βg 0)).1

/-- Composes two NDLCF breakpoint chains `βf` and `βg` by sweeping the shared value axis
`[max x^f₁ y^g₁, min x^f_{φ_f} y^g_{φ_g}]`, gathering or interpolating outer ordinates `ys` and
inner abscissae `ts` at each event, and emitting the bottom edge followed by the right edge of
`ts × ys` with consecutive exact-duplicate suppression. -/
noncomputable def composeChain (βf βg : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  (composeEvents βf βg).foldl MergeEvent.emit []

/-- Number of value-axis while-loop events executed by `composeChain βf βg`. -/
noncomputable def composeEventCount (βf βg : List (ℝ × ℝ)) : ℕ :=
  (composeEvents βf βg).length

theorem composeEventCount_def (βf βg : List (ℝ × ℝ)) :
    composeEventCount βf βg = (composeEvents βf βg).length := by rfl

/-- Total number of input breakpoints skipped at initialization or consumed across all events of
`composeChain βf βg` (`0` when `composeChain` exits before entering the sweep). -/
noncomputable def composeConsumedCount (βf βg : List (ℝ × ℝ)) : ℕ := by
  classical
  exact if hf : βf = [] then 0
  else if hg : βg = [] then 0
  else
    let lo := max (βf.head hf).1 (βg.head hg).2
    let hi := min (βf.getLast hf).1 (βg.getLast hg).2
    if hi < lo then 0
    else
      let ij := (composeRun βf βg hi (advanceWhile (fun p ↦ p.1 < lo) βf 0)
        (advanceWhile (fun p ↦ p.2 < lo) βg 0)).2
      ij.1 + ij.2

@[simp, grind =]
theorem composeEvents_nil_left (βg : List (ℝ × ℝ)) : composeEvents [] βg = [] := by
  simp [composeEvents]

@[simp, grind =]
theorem composeEvents_nil_right (βf : List (ℝ × ℝ)) : composeEvents βf [] = [] := by
  classical by_cases hf : βf = [] <;> simp [composeEvents, hf]

@[simp, grind =]
theorem composeChain_nil_left (βg : List (ℝ × ℝ)) : composeChain [] βg = [] := by
  simp [composeChain]

@[simp, grind =]
theorem composeChain_nil_right (βf : List (ℝ × ℝ)) : composeChain βf [] = [] := by
  simp [composeChain]

@[simp, grind =]
theorem composeEventCount_nil_left (βg : List (ℝ × ℝ)) : composeEventCount [] βg = 0 := by
  simp [composeEventCount]

@[simp, grind =]
theorem composeEventCount_nil_right (βf : List (ℝ × ℝ)) : composeEventCount βf [] = 0 := by
  simp [composeEventCount]

/-- `composeChain βf βg` equals left-folding `MergeEvent.emit` across `composeEvents βf βg` from
`[]`. -/
theorem composeChain_eq_foldl_composeEvents (βf βg : List (ℝ × ℝ)) :
    composeChain βf βg = (composeEvents βf βg).foldl MergeEvent.emit [] := by rfl

private lemma length_extractAxisSlice_le (valProj : ℝ × ℝ → ℝ)
    (interp : ℝ × ℝ → ℝ × ℝ → ℝ → ℝ) (β : List (ℝ × ℝ)) (ev : ℝ) (k k' : ℕ) :
    (extractAxisSlice valProj interp β ev k k').length ≤ max 1 (k' - k) := by
  dsimp only [extractAxisSlice]; split_ifs <;> simp_all

private lemma nextMergeStep_emit_length_le {βf βg : List (ℝ × ℝ)} {hi : ℝ} {i j : ℕ}
    (hguard : (∃ hf : i < βf.length, (βf[i]'hf).1 ≤ hi) ∨
      (∃ hg : j < βg.length, (βg[j]'hg).2 ≤ hi)) (acc : List (ℝ × ℝ)) :
    let step := nextMergeStep βf βg hi i j
    (step.1.emit acc).length ≤ acc.length + ((step.2.1 - i) + (step.2.2 - j)) := by
  obtain ⟨hi_le, hj_le, hprog⟩ := nextMergeStep_progress hguard
  set step := nextMergeStep βf βg hi i j
  have hle := MergeEvent.length_emit_le acc step.1
  have hys_len : step.1.ys.length ≤ max 1 (step.2.1 - i) :=
    length_extractAxisSlice_le _ _ _ _ _ _
  have hts_len : step.1.ts.length ≤ max 1 (step.2.2 - j) :=
    length_extractAxisSlice_le _ _ _ _ _ _
  have hsum : max 1 (step.2.2 - j) + (max 1 (step.2.1 - i) - 1) ≤
      (step.2.1 - i) + (step.2.2 - j) := by
    rcases hprog with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  split_ifs at hle <;> omega

private lemma composeRun_bounds {βf βg : List (ℝ × ℝ)} (hi : ℝ) {i j : ℕ}
    (hi_le : i ≤ βf.length) (hj_le : j ≤ βg.length) (acc : List (ℝ × ℝ)) :
    let run := composeRun βf βg hi i j
    run.2.1 ≤ βf.length ∧ run.2.2 ≤ βg.length ∧ i ≤ run.2.1 ∧ j ≤ run.2.2 ∧
      run.1.length ≤ (run.2.1 - i) + (run.2.2 - j) ∧
      (run.1.foldl MergeEvent.emit acc).length ≤ acc.length + ((run.2.1 - i) + (run.2.2 - j)) := by
  classical
  rw [composeRun]
  split_ifs with hguard
  · obtain ⟨hi'_le, hj'_le, hprog⟩ := nextMergeStep_progress hguard
    have _ := nextMergeStep_measure_lt hguard
    have hi'_len : (nextMergeStep βf βg hi i j).2.1 ≤ βf.length := advanceWhile_le_length hi_le
    have hj'_len : (nextMergeStep βf βg hi i j).2.2 ≤ βg.length := advanceWhile_le_length hj_le
    have ih := composeRun_bounds hi hi'_len hj'_len ((nextMergeStep βf βg hi i j).1.emit acc)
    have hemit := nextMergeStep_emit_length_le hguard acc
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨ih.1, ih.2.1, le_trans hi'_le ih.2.2.1, le_trans hj'_le ih.2.2.2.1, ?_, ?_⟩
    · rcases hprog with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · omega
  · simp [hi_le, hj_le]
termination_by (βf.length - i) + (βg.length - j)

private lemma composeBounds_combined (βf βg : List (ℝ × ℝ)) :
    composeConsumedCount βf βg ≤ βf.length + βg.length ∧
      composeEventCount βf βg ≤ composeConsumedCount βf βg ∧
      (composeChain βf βg).length ≤ composeConsumedCount βf βg := by
  classical
  rw [composeEventCount_def, composeChain_eq_foldl_composeEvents]
  unfold composeConsumedCount composeEvents
  dsimp only
  split_ifs with hf hg hlt
  · simp
  · simp
  · simp
  · have hi₀ : advanceWhile (fun p ↦ p.1 < max (βf.head hf).1 (βg.head hg).2) βf 0 ≤ βf.length :=
      advanceWhile_le_length (Nat.zero_le _)
    have hj₀ : advanceWhile (fun p ↦ p.2 < max (βf.head hf).1 (βg.head hg).2) βg 0 ≤ βg.length :=
      advanceWhile_le_length (Nat.zero_le _)
    have hb := composeRun_bounds (min (βf.getLast hf).1 (βg.getLast hg).2) hi₀ hj₀ []
    simp only [List.length_nil, Nat.zero_add] at hb
    refine ⟨by omega, by omega, by omega⟩

/-- Total skipped plus consumed input breakpoints never exceed `βf.length + βg.length`. -/
theorem composeConsumedCount_le (βf βg : List (ℝ × ℝ)) :
    composeConsumedCount βf βg ≤ βf.length + βg.length :=
  (composeBounds_combined βf βg).1

/-- The number of value-axis events executed by `composeChain βf βg` is at most
`composeConsumedCount βf βg`. -/
theorem composeEventCount_le_consumed (βf βg : List (ℝ × ℝ)) :
    composeEventCount βf βg ≤ composeConsumedCount βf βg :=
  (composeBounds_combined βf βg).2.1

/-- Linear sweep event bound: `composeChain βf βg` executes at most `βf.length + βg.length`
while-loop events. -/
theorem composeEventCount_le (βf βg : List (ℝ × ℝ)) :
    composeEventCount βf βg ≤ βf.length + βg.length :=
  le_trans (composeEventCount_le_consumed βf βg) (composeConsumedCount_le βf βg)

/-- Breakpoint count bound: the output chain of `composeChain βf βg` has at most
`composeConsumedCount βf βg` breakpoints. -/
theorem length_composeChain_le_consumed (βf βg : List (ℝ × ℝ)) :
    (composeChain βf βg).length ≤ composeConsumedCount βf βg :=
  (composeBounds_combined βf βg).2.2

/-- Breakpoint count bound: `(composeChain βf βg).length ≤ βf.length + βg.length` for all lists
`βf` and `βg`. -/
theorem length_composeChain_le (βf βg : List (ℝ × ℝ)) :
    (composeChain βf βg).length ≤ βf.length + βg.length :=
  le_trans (length_composeChain_le_consumed βf βg) (composeConsumedCount_le βf βg)

/-- Evaluates a binary composition tree (bracketing) of breakpoint chains via `composeChain` at
each internal node. -/
noncomputable def Bracketing.evalChain : Bracketing (List (ℝ × ℝ)) → List (ℝ × ℝ)
  | .leaf β => β
  | .node o i => composeChain o.evalChain i.evalChain

@[simp, grind =]
theorem Bracketing.evalChain_leaf (β : List (ℝ × ℝ)) :
    (Bracketing.leaf β).evalChain = β := by rfl

@[simp, grind =]
theorem Bracketing.evalChain_node (o i : Bracketing (List (ℝ × ℝ))) :
    (Bracketing.node o i).evalChain = composeChain o.evalChain i.evalChain := by rfl

/-- For non-empty `βf, βg` with `lo ≤ hi`, `composeEvents βf βg` equals the event trace of
`composeRun` from the initial `advanceWhile` indices. -/
theorem composeEvents_eq_composeRun_of_le {βf βg : List (ℝ × ℝ)}
    (hf_ne : βf ≠ []) (hg_ne : βg ≠ [])
    (hle : max (βf.head hf_ne).1 (βg.head hg_ne).2 ≤
      min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2) :
    let lo := max (βf.head hf_ne).1 (βg.head hg_ne).2
    let hi := min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2
    composeEvents βf βg = (composeRun βf βg hi
      (advanceWhile (fun p ↦ p.1 < lo) βf 0) (advanceWhile (fun p ↦ p.2 < lo) βg 0)).1 := by
  unfold composeEvents; simp [hf_ne, hg_ne, not_lt.2 hle]

/-- When `min (last βf).1 (last βg).2 < max (head βf).1 (head βg).2`, `composeChain βf βg = []`. -/
theorem composeChain_eq_nil_of_lt {βf βg : List (ℝ × ℝ)}
    (hf_ne : βf ≠ []) (hg_ne : βg ≠ [])
    (hlt : min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 <
      max (βf.head hf_ne).1 (βg.head hg_ne).2) :
    composeChain βf βg = [] := by
  unfold composeChain composeEvents; simp [hf_ne, hg_ne, hlt]

/-- When `min (last βf).1 (last βg).2 < max (head βf).1 (head βg).2`, `composeEvents βf βg = []`. -/
theorem composeEvents_eq_nil_of_lt {βf βg : List (ℝ × ℝ)}
    (hf_ne : βf ≠ []) (hg_ne : βg ≠ [])
    (hlt : min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 <
      max (βf.head hf_ne).1 (βg.head hg_ne).2) :
    composeEvents βf βg = [] := by
  unfold composeEvents; simp [hf_ne, hg_ne, hlt]

/-- Membership in `composeChain βf βg` is equivalent to membership in `e.rawPoints` for some
`e ∈ composeEvents βf βg`. -/
theorem mem_composeChain_iff_exists_event (βf βg : List (ℝ × ℝ)) (q : ℝ × ℝ) :
    q ∈ composeChain βf βg ↔ ∃ e ∈ composeEvents βf βg, q ∈ e.rawPoints := by
  rw [composeChain_eq_foldl_composeEvents, foldl_emit_eq_foldl_flatMap,
    mem_foldl_emitPoint_iff_mem, List.mem_flatMap]
  simp

/-- Every `t ∈ e.ts` emits `(t, e.ys.head hys)` on the bottom edge of `e.rawPoints`. -/
theorem mem_rawPoints_head {e : MergeEvent} (hys : e.ys ≠ []) (hts : e.ts ≠ [])
    {t : ℝ} (ht : t ∈ e.ts) : (t, e.ys.head hys) ∈ e.rawPoints := by
  have hne : e.ys ≠ [] ∧ e.ts ≠ [] := ⟨hys, hts⟩
  dsimp only [MergeEvent.rawPoints]
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩)

/-- The top-right corner `(e.ts.getLast hts, e.ys.getLast hys)` belongs to `e.rawPoints`. -/
theorem mem_rawPoints_getLast {e : MergeEvent} (hys : e.ys ≠ []) (hts : e.ts ≠ []) :
    (e.ts.getLast hts, e.ys.getLast hys) ∈ e.rawPoints := by
  have hne : e.ys ≠ [] ∧ e.ts ≠ [] := ⟨hys, hts⟩
  dsimp only [MergeEvent.rawPoints]
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  rcases List.exists_cons_of_ne_nil hys with ⟨y₀, yRest, hy_eq⟩
  rcases eq_or_ne yRest [] with rfl | hrest
  · refine List.mem_append_left _ (List.mem_map.2 ⟨e.ts.getLast hts, List.getLast_mem hts, ?_⟩)
    simp [hy_eq]
  · refine List.mem_append_right _ (List.mem_map.2 ⟨yRest.getLast hrest, ?_, ?_⟩)
    · simp [hy_eq, List.getLast_mem hrest]
    · simp [hy_eq, List.getLast_cons hrest]

/-- Decomposition of `p ∈ e.rawPoints` into bottom-edge and right-edge points. -/
theorem mem_rawPoints_cases {e : MergeEvent} (hys : e.ys ≠ []) (hts : e.ts ≠ []) {p : ℝ × ℝ}
    (hp : p ∈ e.rawPoints) :
    (∃ t ∈ e.ts, (t, e.ys.head hys) = p) ∨ (∃ y ∈ e.ys.tail, (e.ts.getLast hts, y) = p) := by
  have hne : e.ys ≠ [] ∧ e.ts ≠ [] := ⟨hys, hts⟩
  dsimp only [MergeEvent.rawPoints] at hp
  rw [dite_eq_left_of_eq_true (eq_true hne)] at hp
  rcases List.mem_append.1 hp with hbot | hright
  · left; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hbot; exact ⟨t, ht, rfl⟩
  · right; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hright; exact ⟨y, hy, rfl⟩
/-- Any non-empty list whose head satisfies `P` and whose last element falsifies `P` contains an
adjacent transition `β[k]` satisfying `P` and `β[k + 1]` falsifying `P`. -/
theorem exists_enclosing_piece_of_prop {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)}
    (hne : β ≠ []) (h0 : P (β.head hne)) (hlast : ¬ P (β.getLast hne)) :
    ∃ (k : ℕ) (hk : k + 1 < β.length),
      P (β[k]'(Nat.lt_of_succ_lt hk)) ∧ ¬ P (β[k + 1]'hk) := by
  set m := advanceWhile P β 0
  have hm_pos : 0 < m := lt_advanceWhile_of_prop (List.length_pos_of_ne_nil hne)
    (by rw [← List.head_eq_getElem_zero hne]; exact h0)
  have hm_lt : m < β.length := not_le.1 fun hge ↦ hlast ((List.getLast_eq_getElem hne).symm ▸
    (prop_of_lt_advanceWhile (Nat.zero_le (β.length - 1)) (by omega)).2)
  have hk : (m - 1) + 1 < β.length := by omega
  have hsub : (m - 1) + 1 = m := by omega
  refine ⟨m - 1, hk, (prop_of_lt_advanceWhile (Nat.zero_le (m - 1)) (by omega)).2, ?_⟩
  have hnot := not_prop_advanceWhile (P := P) (β := β) (k := 0) hm_lt
  simpa only [hsub] using hnot

/-- Coordinatewise monotonicity across indexed elements `i ≤ j` of a breakpoint chain. -/
theorem pairwise_getElem_le_of_chain {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    {i j : ℕ} (hi : i < β.length) (hj : j < β.length) (hij : i ≤ j) :
    (β[i]'hi).1 ≤ (β[j]'hj).1 ∧ (β[i]'hi).2 ≤ (β[j]'hj).2 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact ⟨le_rfl, le_rfl⟩
  · exact List.pairwise_iff_getElem.1 hβ.pairwise_le i j hi hj hlt

/-- Step unfolding of `advanceWhile` when `k < β.length` and `P (β[k])` holds. -/
theorem advanceWhile_step_pos {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)} {k : ℕ}
    (hk : k < β.length) (hP : P (β[k]'hk)) : advanceWhile P β k = advanceWhile P β (k + 1) :=
  advanceWhile_of_lt_pos hk hP

/-- Termination of `advanceWhile` when `k < β.length` and `¬ P (β[k])`. -/
theorem advanceWhile_step_neg {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)} {k : ℕ}
    (hk : k < β.length) (hP : ¬ P (β[k]'hk)) : advanceWhile P β k = k :=
  advanceWhile_of_lt_neg hk hP

/-- Termination of `advanceWhile` past the end of `β`. -/
theorem advanceWhile_step_ge {P : ℝ × ℝ → Prop} {β : List (ℝ × ℝ)} {k : ℕ}
    (hk : β.length ≤ k) : advanceWhile P β k = k :=
  advanceWhile_of_le hk

/-- Step unfolding of `composeRun` when at least one operand remains within `hi`. -/
theorem composeRun_step {βf βg : List (ℝ × ℝ)} {hi : ℝ} {i j : ℕ}
    (hguard : (∃ hf : i < βf.length, (βf[i]'hf).1 ≤ hi) ∨
      (∃ hg : j < βg.length, (βg[j]'hg).2 ≤ hi)) :
    (composeRun βf βg hi i j).1 =
      let s := nextMergeStep βf βg hi i j
      s.1 :: (composeRun βf βg hi s.2.1 s.2.2).1 := by
  rw [composeRun, dite_eq_left_of_eq_true (eq_true hguard)]

/-- Termination of `composeRun` when neither operand has an in-band element remaining. -/
theorem composeRun_stop {βf βg : List (ℝ × ℝ)} {hi : ℝ} {i j : ℕ}
    (hnot : ¬ ((∃ hf : i < βf.length, (βf[i]'hf).1 ≤ hi) ∨
      (∃ hg : j < βg.length, (βg[j]'hg).2 ≤ hi))) :
    (composeRun βf βg hi i j).1 = [] := by
  rw [composeRun, dite_eq_right_of_eq_false (eq_false hnot)]

/-- Definitional unfolding of `nextMergeStep`. -/
theorem nextMergeStep_def (βf βg : List (ℝ × ℝ)) (hi : ℝ) (i j : ℕ) :
    nextMergeStep βf βg hi i j =
      let ev := chooseEventVal βf βg hi i j
      let i' := advanceWhile (fun p ↦ p.1 = ev) βf i
      let j' := advanceWhile (fun p ↦ p.2 = ev) βg j
      (⟨ev, extractAxisSlice Prod.snd linearInterp βf ev i i',
        extractAxisSlice Prod.fst ordinateInterp βg ev j j'⟩, i', j') := rfl

/-- Evaluation of `chooseEventVal` when both operands have in-band coordinates. -/
theorem chooseEventVal_both {βf βg : List (ℝ × ℝ)} {hi : ℝ} {i j : ℕ}
    (hf : i < βf.length) (hg : j < βg.length)
    (hfle : (βf[i]'hf).1 ≤ hi) (hgle : (βg[j]'hg).2 ≤ hi) :
    chooseEventVal βf βg hi i j = min (βf[i]'hf).1 (βg[j]'hg).2 := by
  classical simp [chooseEventVal, hf, hg, hfle, hgle]

/-- Evaluation of `chooseEventVal` when only the outer chain has an in-band coordinate. -/
theorem chooseEventVal_left {βf βg : List (ℝ × ℝ)} {hi : ℝ} {i j : ℕ}
    (hf : i < βf.length) (hfle : (βf[i]'hf).1 ≤ hi)
    (hno : ∀ hg : j < βg.length, ¬ (βg[j]'hg).2 ≤ hi) :
    chooseEventVal βf βg hi i j = (βf[i]'hf).1 := by
  classical by_cases hg : j < βg.length <;> simp [chooseEventVal, hf, hfle, hg, hno]

/-- Evaluation of `chooseEventVal` when only the inner chain has an in-band coordinate. -/
theorem chooseEventVal_right {βf βg : List (ℝ × ℝ)} {hi : ℝ} {i j : ℕ}
    (hno : ∀ hf : i < βf.length, ¬ (βf[i]'hf).1 ≤ hi)
    (hg : j < βg.length) :
    chooseEventVal βf βg hi i j = (βg[j]'hg).2 := by
  classical by_cases hf : i < βf.length <;> simp [chooseEventVal, hf, hno, hg]

/-- First index `m` of `β` carrying the same abscissa as `p ∈ β`, where `selectedFun β` attains
`(β[m]).2`. -/
theorem exists_first_idx_at_abscissa {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    {p : ℝ × ℝ} (hp : p ∈ β) :
    ∃ (m : ℕ) (hm : m < β.length),
      (β[m]'hm).1 = p.1 ∧ evalTotal (selectedFun β) p.1 = (β[m]'hm).2 ∧
      (β[m]'hm).2 ≤ p.2 ∧ ∀ (k : ℕ) (hk : k < β.length), (β[k]'hk).1 = p.1 → m ≤ k := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
  set m := advanceWhile (fun r ↦ r.1 < (β[n]'hn).1) β 0
  have hm_le_n : m ≤ n :=
    not_lt.1 fun hnm ↦ (prop_of_lt_advanceWhile (Nat.zero_le n) hnm).2.ne rfl
  have hm : m < β.length := lt_of_le_of_lt hm_le_n hn
  have hge : (β[n]'hn).1 ≤ (β[m]'hm).1 := not_lt.1 (not_prop_advanceWhile hm)
  have hmn := pairwise_getElem_le_of_chain hβ hm hn hm_le_n
  have hfst : (β[m]'hm).1 = (β[n]'hn).1 := le_antisymm hmn.1 hge
  have hsplit : β = β.take m ++ (β[m]'hm) :: β.drop (m + 1) := by
    conv_lhs => rw [← List.take_append_drop m β, List.drop_eq_getElem_cons hm]
  have heval : evalTotal (selectedFun β) (β[m]'hm).1 = (β[m]'hm).2 := by
    refine evalTotal_selectedFun_at_first hβ hsplit fun r hr ↦ ?_
    obtain ⟨k, hk_take, hr_eq⟩ := List.getElem_of_mem hr
    have hkm : k < m := by simp only [List.length_take] at hk_take; omega
    have hkr : β[k]'(by omega) = r := by simpa [List.getElem_take] using hr_eq
    rw [← hkr, hfst]
    exact (prop_of_lt_advanceWhile (Nat.zero_le k) hkm).2
  refine ⟨m, hm, hfst, hfst ▸ heval, hmn.2, fun k hk hkeq ↦ not_lt.1 fun hkm ↦ ?_⟩
  exact (prop_of_lt_advanceWhile (Nat.zero_le k) hkm).2.ne hkeq

end Papers.arxiv_2609_29597
