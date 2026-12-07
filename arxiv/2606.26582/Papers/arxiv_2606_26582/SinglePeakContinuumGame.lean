module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26582.ContinuumExtensiveGames
public import Papers.arxiv_2606_26582.ContinuumTreeExamples

/-!
# Section 8 Single-Peak Continuum Extensive Game Example

Formalization of the concrete non-degenerate `ContinuumExtensiveGame` on
`ExcursionTree singlePeakExcursion` from Section 8 of Shravan
Luckraz, "Time Structure in Infinite Extensive Games" (`arXiv:2606.26582v3`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `dist_eq_abs_sub_treeHeight_singlePeak`, `singlePeak_treePrefix_iff`: metric and rooted prefix
  characterizations on `ExcursionTree singlePeakExcursion`.
- `singlePeakContinuumGame`: concrete non-degenerate `ContinuumExtensiveGame` on
  `ExcursionTree singlePeakExcursion` with players `Fin 2` and information sets `Fin 3`.
- `singlePeakContinuumGame_infoDigraph_adj`, `singlePeakContinuumGame_infoDigraph_isAcyclic`,
  `singlePeakContinuumGame_transition_step`: adjacency (`0 → 1 → 2`), acyclicity, and transition
  witness for `singlePeakContinuumGame`.

## Source correspondence

- `newtreeinfinite.tex` (`arXiv:2606.26582v3`), Section 8
  (`\label{sec:kuhn_continuum}`, lines 540–601).
-/

public section

namespace Papers.arxiv_2606_26582

open Filter Metric Set Topology

section SinglePeakExample

private lemma continuation_dist_root_endpoint {g : ExcursionFn} {h : ExcursionTree g}
    (c : Continuation g h) :
    dist h c.endpoint = c.len := by
  have heq : dist h c.endpoint =
      dist (c.path ⟨0, le_rfl, c.len_nonneg⟩) (c.path ⟨c.len, c.len_nonneg, le_rfl⟩) := by
    rw [c.path_zero, Continuation.endpoint_def]
  rw [heq, c.isometry_path.dist_eq]
  change dist (0 : ℝ) c.len = c.len
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg c.len_nonneg]

private lemma singlePeak_root_iso_endpoint :
    (singlePeakIso (excursionRoot singlePeakExcursion)).1 = 0 ∨
      (singlePeakIso (excursionRoot singlePeakExcursion)).1 = 1 := by
  let r0 := singlePeakIso (excursionRoot singlePeakExcursion)
  let m1 := singlePeakIso (excursionProj singlePeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩)
  have hdist : dist r0 m1 = 1 := by
    rw [singlePeakIso.dist_eq, dist_excursionRoot_excursionProj, singlePeakExcursion_apply]
    norm_num
  have hreal : |r0.1 - m1.1| = 1 := by
    change dist r0.1 m1.1 = 1 at hdist
    rwa [Real.dist_eq] at hdist
  have hr0 := r0.2
  have hm1 := m1.2
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hreal with h | h
  · right; linarith [hr0.1, hr0.2, hm1.1, hm1.2]
  · left; linarith [hr0.1, hr0.2, hm1.1, hm1.2]

/-- In `ExcursionTree singlePeakExcursion`, `dist x y` equals
`|treeHeight singlePeakExcursion x - treeHeight singlePeakExcursion y|`. -/
theorem dist_eq_abs_sub_treeHeight_singlePeak (x y : ExcursionTree singlePeakExcursion) :
    dist x y = |treeHeight singlePeakExcursion x - treeHeight singlePeakExcursion y| := by
  have hth : ∀ z : ExcursionTree singlePeakExcursion,
      treeHeight singlePeakExcursion z =
        dist (singlePeakIso (excursionRoot singlePeakExcursion)) (singlePeakIso z) := fun z ↦ by
    rw [treeHeight_def, singlePeakIso.dist_eq]
  rw [hth x, hth y, ← singlePeakIso.dist_eq]
  change dist (singlePeakIso x).1 (singlePeakIso y).1 =
    |dist (singlePeakIso (excursionRoot singlePeakExcursion)).1 (singlePeakIso x).1 -
      dist (singlePeakIso (excursionRoot singlePeakExcursion)).1 (singlePeakIso y).1|
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases singlePeak_root_iso_endpoint with hr | hr <;> rw [hr]
  · rw [zero_sub, zero_sub, abs_neg, abs_neg,
      abs_of_nonneg (singlePeakIso x).2.1, abs_of_nonneg (singlePeakIso y).2.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr (singlePeakIso x).2.2),
      abs_of_nonneg (sub_nonneg.mpr (singlePeakIso y).2.2)]
    rw [show (1 - (singlePeakIso x).1) - (1 - (singlePeakIso y).1) =
        -((singlePeakIso x).1 - (singlePeakIso y).1) by ring, abs_neg]

/-- In `ExcursionTree singlePeakExcursion`, `TreePrefix singlePeakExcursion x y` holds iff
`treeHeight singlePeakExcursion x < treeHeight singlePeakExcursion y`. -/
theorem singlePeak_treePrefix_iff {x y : ExcursionTree singlePeakExcursion} :
    TreePrefix singlePeakExcursion x y ↔
      treeHeight singlePeakExcursion x < treeHeight singlePeakExcursion y := by
  rw [treePrefix_iff, Metric.mem_metricSegment_iff, ← treeHeight_def, ← treeHeight_def,
    dist_eq_abs_sub_treeHeight_singlePeak x y]
  constructor
  · rintro ⟨hne, hsum⟩
    have hpos : 0 < dist x y := dist_pos.mpr hne
    rw [dist_eq_abs_sub_treeHeight_singlePeak x y] at hpos
    linarith
  · intro hlt
    have hne : x ≠ y := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
    refine ⟨hne, ?_⟩
    rw [abs_of_neg (sub_neg.mpr hlt)]
    ring

private noncomputable def singlePeakWitness (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ExcursionTree singlePeakExcursion :=
  excursionProj singlePeakExcursion ⟨c / 2, by linarith, by linarith⟩

private lemma treeHeight_singlePeakWitness {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    treeHeight singlePeakExcursion (singlePeakWitness c hc0 hc1) = c := by
  rw [singlePeakWitness, treeHeight_excursionProj, singlePeakExcursion_eq_left (by linarith)]
  ring

private noncomputable def singlePeakCell (x : ExcursionTree singlePeakExcursion) : Fin 3 :=
  if treeHeight singlePeakExcursion x < 1 / 3 then 0
  else if treeHeight singlePeakExcursion x < 2 / 3 then 1
  else 2

private noncomputable def singlePeakPlayer (x : ExcursionTree singlePeakExcursion) : Fin 2 :=
  if singlePeakCell x = 1 then 1 else 0

private lemma singlePeak_val_of_cell (k : Fin 3) {h : ExcursionTree singlePeakExcursion}
    (hd : treeHeight singlePeakExcursion h = 1 / 6 ∨
      treeHeight singlePeakExcursion h = 1 / 2 ∨
      treeHeight singlePeakExcursion h = 5 / 6)
    (hi : singlePeakCell h = k) :
    treeHeight singlePeakExcursion h =
      if k = 0 then (1 / 6 : ℝ) else if k = 1 then 1 / 2 else 5 / 6 := by
  fin_cases k <;> dsimp [singlePeakCell] at hi ⊢ <;> rcases hd with h0 | h0 | h0 <;>
    rw [h0] at hi ⊢ <;> norm_num at hi

private lemma singlePeak_actionGraph_measurableSet :
    MeasurableSet
      {p : ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion |
        ∃ (_hh : treeHeight singlePeakExcursion p.1 = 1 / 6 ∨
            treeHeight singlePeakExcursion p.1 = 1 / 2 ∨
            treeHeight singlePeakExcursion p.1 = 5 / 6)
          (a : Continuation singlePeakExcursion p.1),
          a ∈ ({c : Continuation singlePeakExcursion p.1 | 0 < c.len} :
            Set (Continuation singlePeakExcursion p.1)) ∧ a.endpoint = p.2} := by
  have heq : {p : ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion |
      ∃ (_hh : treeHeight singlePeakExcursion p.1 = 1 / 6 ∨
          treeHeight singlePeakExcursion p.1 = 1 / 2 ∨
          treeHeight singlePeakExcursion p.1 = 5 / 6)
        (a : Continuation singlePeakExcursion p.1),
        a ∈ ({c : Continuation singlePeakExcursion p.1 | 0 < c.len} :
          Set (Continuation singlePeakExcursion p.1)) ∧ a.endpoint = p.2} =
      {p : ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion |
        treeHeight singlePeakExcursion p.1 = 1 / 6 ∨
          treeHeight singlePeakExcursion p.1 = 1 / 2 ∨
          treeHeight singlePeakExcursion p.1 = 5 / 6} ∩
        {p | p.1 ≤ p.2} ∩ {p | p.1 ≠ p.2} := by
    ext ⟨h, v⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hh, a, ha, rfl⟩
      have hlt : 0 < dist h a.endpoint := by
        rw [continuation_dist_root_endpoint]; exact ha
      exact ⟨⟨hh, a.le_endpoint⟩, dist_pos.mp hlt⟩
    · rintro ⟨⟨hh, hle⟩, hne⟩
      refine ⟨hh, extEquivContinuation singlePeakExcursion h
          ⟨v, (mem_ext_iff singlePeakExcursion).mpr hle⟩, ?_,
        extEquivContinuation_apply_endpoint singlePeakExcursion h
          ⟨v, (mem_ext_iff singlePeakExcursion).mpr hle⟩⟩
      rw [← continuation_dist_root_endpoint, extEquivContinuation_apply_endpoint]
      exact dist_pos.mpr hne
  rw [heq]
  have hcont := continuous_treeHeight singlePeakExcursion
  have hset : {p : ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion |
      treeHeight singlePeakExcursion p.1 = 1 / 6 ∨
        treeHeight singlePeakExcursion p.1 = 1 / 2 ∨
        treeHeight singlePeakExcursion p.1 = 5 / 6} =
      (treeHeight singlePeakExcursion ∘ Prod.fst) ⁻¹' {(1 / 6 : ℝ), 1 / 2, 5 / 6} := by
    ext p; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1 : MeasurableSet
      {p : ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion |
        treeHeight singlePeakExcursion p.1 = 1 / 6 ∨
          treeHeight singlePeakExcursion p.1 = 1 / 2 ∨
          treeHeight singlePeakExcursion p.1 = 5 / 6} := by
    rw [hset]
    exact (hcont.comp continuous_fst).measurable
      (((measurableSet_singleton (5 / 6 : ℝ)).insert (1 / 2)).insert (1 / 6))
  have h2 : MeasurableSet
      {p : ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion | p.1 ≤ p.2} :=
    isClosed_le_prod.measurableSet
  have h3 : MeasurableSet
      {p : ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion | p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  exact (h1.inter h2).inter h3

/-- Concrete non-degenerate `ContinuumExtensiveGame` on `ExcursionTree singlePeakExcursion` with
players `Fin 2` and information sets `Fin 3` partitioning `[0, 1]` into `[0, 1/3)`,
`[1/3, 2/3)`, and `[2/3, 1]` via `treeHeight` (matching `singlePeakIso` up to endpoint
orientation) and inducing the strict order `0 → 1 → 2` on `infoDigraph`. -/
noncomputable def singlePeakContinuumGame :
    ContinuumExtensiveGame singlePeakExcursion (Fin 2) (Fin 3) where
  isDecision x :=
    treeHeight singlePeakExcursion x = 1 / 6 ∨
      treeHeight singlePeakExcursion x = 1 / 2 ∨
      treeHeight singlePeakExcursion x = 5 / 6
  measurableSet_isDecision := by
    have hcont : Continuous (treeHeight singlePeakExcursion) :=
      continuous_treeHeight singlePeakExcursion
    have heq : {x : ExcursionTree singlePeakExcursion |
        treeHeight singlePeakExcursion x = 1 / 6 ∨
          treeHeight singlePeakExcursion x = 1 / 2 ∨
          treeHeight singlePeakExcursion x = 5 / 6} =
        treeHeight singlePeakExcursion ⁻¹' {(1 / 6 : ℝ), 1 / 2, 5 / 6} := by
      ext x; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [heq]
    exact hcont.measurable
      (((measurableSet_singleton (5 / 6 : ℝ)).insert (1 / 2)).insert (1 / 6))
  playerOf := singlePeakPlayer
  measurable_playerOf := by
    refine measurable_to_countable' fun p ↦ ?_
    have hcont : Continuous (treeHeight singlePeakExcursion) :=
      continuous_treeHeight singlePeakExcursion
    have h1 : MeasurableSet {x : ExcursionTree singlePeakExcursion |
        treeHeight singlePeakExcursion x < 1 / 3} :=
      (isOpen_Iio.preimage hcont).measurableSet
    have h2 : MeasurableSet {x : ExcursionTree singlePeakExcursion |
        treeHeight singlePeakExcursion x < 2 / 3} :=
      (isOpen_Iio.preimage hcont).measurableSet
    have hcell1 : MeasurableSet {x : ExcursionTree singlePeakExcursion |
        singlePeakCell x = 1} := by
      have heq : {x : ExcursionTree singlePeakExcursion | singlePeakCell x = 1} =
          {x | ¬ treeHeight singlePeakExcursion x < 1 / 3} ∩
            {x | treeHeight singlePeakExcursion x < 2 / 3} := by
        ext x
        rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        dsimp only [singlePeakCell]
        split_ifs with hlt1 hlt2
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd hlt1 h.1⟩
        · exact ⟨fun _ ↦ ⟨hlt1, hlt2⟩, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h.2 hlt2⟩
      rw [heq]
      exact h1.compl.inter h2
    fin_cases p
    · change MeasurableSet (singlePeakPlayer ⁻¹' {(0 : Fin 2)})
      have heq : singlePeakPlayer ⁻¹' {(0 : Fin 2)} =
          {x : ExcursionTree singlePeakExcursion | singlePeakCell x = 1}ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_ofPred_eq, singlePeakPlayer]
        split_ifs with hc <;> simp [hc]
      rw [heq]
      exact hcell1.compl
    · change MeasurableSet (singlePeakPlayer ⁻¹' {(1 : Fin 2)})
      have heq : singlePeakPlayer ⁻¹' {(1 : Fin 2)} =
          {x : ExcursionTree singlePeakExcursion | singlePeakCell x = 1} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, singlePeakPlayer]
        split_ifs with hc <;> simp [hc]
      rw [heq]
      exact hcell1
  infoOf := singlePeakCell
  info_nonempty i := by
    fin_cases i
    · refine ⟨singlePeakWitness (1 / 6) (by norm_num) (by norm_num), ?_, ?_⟩
      · simp [treeHeight_singlePeakWitness]
      · simp [singlePeakCell, treeHeight_singlePeakWitness]; norm_num
    · refine ⟨singlePeakWitness (1 / 2) (by norm_num) (by norm_num), ?_, ?_⟩
      · simp [treeHeight_singlePeakWitness]
      · simp [singlePeakCell, treeHeight_singlePeakWitness]; norm_num
    · refine ⟨singlePeakWitness (5 / 6) (by norm_num) (by norm_num), ?_, ?_⟩
      · simp [treeHeight_singlePeakWitness]
      · simp [singlePeakCell, treeHeight_singlePeakWitness]; norm_num
  measurableSet_infoSet i := by
    have hcont : Continuous (treeHeight singlePeakExcursion) :=
      continuous_treeHeight singlePeakExcursion
    have hpt : ∀ c : ℝ, MeasurableSet {x : ExcursionTree singlePeakExcursion |
        treeHeight singlePeakExcursion x = c} := fun c ↦
      (isClosed_eq hcont continuous_const).measurableSet
    fin_cases i
    · change MeasurableSet {x : ExcursionTree singlePeakExcursion |
        (treeHeight singlePeakExcursion x = 1 / 6 ∨
          treeHeight singlePeakExcursion x = 1 / 2 ∨
          treeHeight singlePeakExcursion x = 5 / 6) ∧ singlePeakCell x = 0}
      have heq : {x : ExcursionTree singlePeakExcursion |
          (treeHeight singlePeakExcursion x = 1 / 6 ∨
            treeHeight singlePeakExcursion x = 1 / 2 ∨
            treeHeight singlePeakExcursion x = 5 / 6) ∧ singlePeakCell x = 0} =
          {x | treeHeight singlePeakExcursion x = 1 / 6} := by
        ext x; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨hd, hi⟩ ↦ by simpa using singlePeak_val_of_cell 0 hd hi,
          fun hx ↦ ⟨Or.inl hx, by dsimp [singlePeakCell]; rw [hx]; norm_num⟩⟩
      rw [heq]; exact hpt (1 / 6)
    · change MeasurableSet {x : ExcursionTree singlePeakExcursion |
        (treeHeight singlePeakExcursion x = 1 / 6 ∨
          treeHeight singlePeakExcursion x = 1 / 2 ∨
          treeHeight singlePeakExcursion x = 5 / 6) ∧ singlePeakCell x = 1}
      have heq : {x : ExcursionTree singlePeakExcursion |
          (treeHeight singlePeakExcursion x = 1 / 6 ∨
            treeHeight singlePeakExcursion x = 1 / 2 ∨
            treeHeight singlePeakExcursion x = 5 / 6) ∧ singlePeakCell x = 1} =
          {x | treeHeight singlePeakExcursion x = 1 / 2} := by
        ext x; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨hd, hi⟩ ↦ by simpa using singlePeak_val_of_cell 1 hd hi,
          fun hx ↦ ⟨Or.inr (Or.inl hx), by dsimp [singlePeakCell]; rw [hx]; norm_num⟩⟩
      rw [heq]; exact hpt (1 / 2)
    · change MeasurableSet {x : ExcursionTree singlePeakExcursion |
        (treeHeight singlePeakExcursion x = 1 / 6 ∨
          treeHeight singlePeakExcursion x = 1 / 2 ∨
          treeHeight singlePeakExcursion x = 5 / 6) ∧ singlePeakCell x = 2}
      have heq : {x : ExcursionTree singlePeakExcursion |
          (treeHeight singlePeakExcursion x = 1 / 6 ∨
            treeHeight singlePeakExcursion x = 1 / 2 ∨
            treeHeight singlePeakExcursion x = 5 / 6) ∧ singlePeakCell x = 2} =
          {x | treeHeight singlePeakExcursion x = 5 / 6} := by
        ext x; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨hd, hi⟩ ↦ by simpa using singlePeak_val_of_cell 2 hd hi,
          fun hx ↦ ⟨Or.inr (Or.inr hx), by dsimp [singlePeakCell]; rw [hx]; norm_num⟩⟩
      rw [heq]; exact hpt (5 / 6)
  same_player h₁ h₂ _ _ hinfo := by
    dsimp [singlePeakPlayer]; rw [hinfo]
  actionSet h _ := {c : Continuation singlePeakExcursion h | 0 < c.len}
  measurableSet_actionSet h _ :=
    (isOpen_Ioi.preimage (continuous_continuation_len singlePeakExcursion h)).measurableSet
  measurableSet_actionGraph := singlePeak_actionGraph_measurableSet
  transition _ _ a := a.endpoint
  transition_mem_ext _ _ a _ := a.le_endpoint
  measurableSet_transitionGraph := by
    let actionGraph : Set (ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion) :=
      {p | ∃ (hh : treeHeight singlePeakExcursion p.1 = 1 / 6 ∨
            treeHeight singlePeakExcursion p.1 = 1 / 2 ∨
            treeHeight singlePeakExcursion p.1 = 5 / 6)
          (a : Continuation singlePeakExcursion p.1),
          a ∈ ({c : Continuation singlePeakExcursion p.1 | 0 < c.len} :
            Set (Continuation singlePeakExcursion p.1)) ∧ a.endpoint = p.2}
    have htr_eq : {p : ExcursionTree singlePeakExcursion ×
          ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion |
        ∃ (hh : treeHeight singlePeakExcursion p.1 = 1 / 6 ∨
            treeHeight singlePeakExcursion p.1 = 1 / 2 ∨
            treeHeight singlePeakExcursion p.1 = 5 / 6)
          (a : Continuation singlePeakExcursion p.1),
          a ∈ ({c : Continuation singlePeakExcursion p.1 | 0 < c.len} :
            Set (Continuation singlePeakExcursion p.1)) ∧
            a.endpoint = p.2.1 ∧ a.endpoint = p.2.2} =
        ((fun p : ExcursionTree singlePeakExcursion ×
            ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion ↦
          (p.1, p.2.1)) ⁻¹' actionGraph) ∩
          {p : ExcursionTree singlePeakExcursion ×
            ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion |
            p.2.1 = p.2.2} := by
      ext ⟨h, v, w⟩
      simp only [actionGraph, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hh, a, ha, hv, hw⟩ ↦ ⟨⟨hh, a, ha, hv⟩, hv.symm.trans hw⟩,
        fun ⟨⟨hh, a, ha, hv⟩, hvw⟩ ↦ ⟨hh, a, ha, hv, hv.trans hvw⟩⟩
    rw [htr_eq]
    have hproj : Measurable (fun p : ExcursionTree singlePeakExcursion ×
        ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion ↦ (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hdiag : IsClosed {p : ExcursionTree singlePeakExcursion ×
        ExcursionTree singlePeakExcursion × ExcursionTree singlePeakExcursion |
        p.2.1 = p.2.2} :=
      isClosed_eq (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    exact (singlePeak_actionGraph_measurableSet.preimage hproj).inter hdiag.measurableSet
  action_consistent i h₁ h₂ hd₁ hd₂ hi₁ hi₂ := by
    have hdist0 : dist h₁ h₂ = 0 := by
      rw [dist_eq_abs_sub_treeHeight_singlePeak, singlePeak_val_of_cell i hd₁ hi₁,
        singlePeak_val_of_cell i hd₂ hi₂, sub_self, abs_zero]
    have heq : h₁ = h₂ := dist_eq_zero.mp hdist0
    subst heq
    exact ⟨MeasurableEquiv.refl _⟩
  no_self_ancestry i h₁ h₂ hd₁ hi₁ hd₂ hi₂ hpre := by
    rw [singlePeak_treePrefix_iff, singlePeak_val_of_cell i hd₁ hi₁,
      singlePeak_val_of_cell i hd₂ hi₂] at hpre
    exact lt_irrefl _ hpre

/-- The informational digraph of `singlePeakContinuumGame` has edges `i < j` (`0 → 1 → 2` plus
`0 → 2`). -/
theorem singlePeakContinuumGame_infoDigraph_adj (i j : Fin 3) :
    singlePeakContinuumGame.infoDigraph.Adj i j ↔ i < j := by
  rw [ContinuumExtensiveGame.infoDigraph_adj]
  have hmem : ∀ (k : Fin 3) (h : ExcursionTree singlePeakExcursion),
      h ∈ singlePeakContinuumGame.infoSet k →
        treeHeight singlePeakExcursion h =
          if k = 0 then (1 / 6 : ℝ) else if k = 1 then 1 / 2 else 5 / 6 := fun k h hk ↦ by
    rw [ContinuumExtensiveGame.mem_infoSet_iff] at hk
    exact singlePeak_val_of_cell k hk.1 hk.2
  constructor
  · rintro ⟨h₁, hh₁, h₂, hh₂, hpre⟩
    rw [singlePeak_treePrefix_iff, hmem i h₁ hh₁, hmem j h₂ hh₂] at hpre
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hpre
  · intro hij
    have hex : ∀ k : Fin 3, ∃ h ∈ singlePeakContinuumGame.infoSet k,
        treeHeight singlePeakExcursion h =
          if k = 0 then (1 / 6 : ℝ) else if k = 1 then 1 / 2 else 5 / 6 := by
      intro k
      obtain ⟨h, hh1, hh2⟩ := singlePeakContinuumGame.info_nonempty k
      have hh : h ∈ singlePeakContinuumGame.infoSet k :=
        (ContinuumExtensiveGame.mem_infoSet_iff).mpr ⟨hh1, hh2⟩
      exact ⟨h, hh, hmem k h hh⟩
    obtain ⟨h₁, hh₁, ht₁⟩ := hex i
    obtain ⟨h₂, hh₂, ht₂⟩ := hex j
    refine ⟨h₁, hh₁, h₂, hh₂, ?_⟩
    rw [singlePeak_treePrefix_iff, ht₁, ht₂]
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- The informational digraph of `singlePeakContinuumGame` is acyclic. -/
theorem singlePeakContinuumGame_infoDigraph_isAcyclic :
    singlePeakContinuumGame.infoDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  exact ⟨inferInstance, fun i j h ↦ (singlePeakContinuumGame_infoDigraph_adj i j).mp h⟩

/-- Concrete action and transition witness in `singlePeakContinuumGame`: the decision vertex at
height `1/6` (information set `0`) admits a positive-length continuation action whose transition
reaches the decision vertex at height `1/2` (information set `1`). -/
theorem singlePeakContinuumGame_transition_step :
    ∃ (h₀ h₁ : ExcursionTree singlePeakExcursion)
      (hh₀ : singlePeakContinuumGame.isDecision h₀)
      (a : Continuation singlePeakExcursion h₀),
      h₀ ∈ singlePeakContinuumGame.infoSet 0 ∧
      a ∈ singlePeakContinuumGame.actionSet h₀ hh₀ ∧
      singlePeakContinuumGame.transition h₀ hh₀ a = h₁ ∧
      h₁ ∈ singlePeakContinuumGame.infoSet 1 ∧
      StandardBorelSpace (singlePeakContinuumGame.actionSet h₀ hh₀) := by
  let h₀ := singlePeakWitness (1 / 6) (by norm_num) (by norm_num)
  let h₁ := singlePeakWitness (1 / 2) (by norm_num) (by norm_num)
  have hh₀ : singlePeakContinuumGame.isDecision h₀ := by
    change treeHeight singlePeakExcursion h₀ = 1 / 6 ∨ _
    exact Or.inl (treeHeight_singlePeakWitness (by norm_num) (by norm_num))
  have hh₁_ht : treeHeight singlePeakExcursion h₁ = 1 / 2 :=
    treeHeight_singlePeakWitness (by norm_num) (by norm_num)
  have hh₀_ht : treeHeight singlePeakExcursion h₀ = 1 / 6 :=
    treeHeight_singlePeakWitness (by norm_num) (by norm_num)
  have hlt : h₀ < h₁ := by
    rw [excursionTree_lt_iff, singlePeak_treePrefix_iff, hh₀_ht, hh₁_ht]
    norm_num
  let a := extEquivContinuation singlePeakExcursion h₀
    ⟨h₁, (mem_ext_iff singlePeakExcursion).mpr hlt.le⟩
  refine ⟨h₀, h₁, hh₀, a, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ContinuumExtensiveGame.mem_infoSet_iff]
    refine ⟨hh₀, ?_⟩
    dsimp [singlePeakContinuumGame, singlePeakCell]
    rw [hh₀_ht]
    norm_num
  · change 0 < a.len
    have heq : a.endpoint = h₁ := extEquivContinuation_apply_endpoint singlePeakExcursion h₀ _
    rw [← continuation_dist_root_endpoint a, heq]
    exact dist_pos.mpr hlt.ne
  · change a.endpoint = h₁
    exact extEquivContinuation_apply_endpoint singlePeakExcursion h₀
      ⟨h₁, (mem_ext_iff singlePeakExcursion).mpr hlt.le⟩
  · rw [ContinuumExtensiveGame.mem_infoSet_iff]
    refine ⟨Or.inr (Or.inl hh₁_ht), ?_⟩
    dsimp [singlePeakContinuumGame, singlePeakCell]
    rw [hh₁_ht]
    norm_num
  · exact singlePeakContinuumGame.standardBorelSpace_actionSet h₀ hh₀

/-- Unconditional, non-degenerate joint-hypothesis witness instantiating
`ContinuumExtensiveGame.exists_action_transition_selector` on `singlePeakContinuumGame`. -/
theorem singlePeakContinuumGame_action_transition_selector_witness :
    ∃ (F : singlePeakContinuumGame.decisionSet → Set (ExcursionTree singlePeakExcursion))
      (s : singlePeakContinuumGame.decisionSet → ExcursionTree singlePeakExcursion)
      (act : ∀ h : singlePeakContinuumGame.decisionSet, Continuation singlePeakExcursion h.1),
      (∀ h, (F h).Nonempty) ∧
      (∀ h, IsClosed (F h)) ∧
      MeasureTheory.IsEffrosMeasurable F ∧
      Measurable s ∧
      ∀ h : singlePeakContinuumGame.decisionSet,
        s h ∈ F h ∧
        act h ∈ singlePeakContinuumGame.actionSet h.1
          (ContinuumExtensiveGame.mem_decisionSet_iff.mp h.2) ∧
        (act h).endpoint = s h ∧
        (h.1, s h, singlePeakContinuumGame.transition h.1
          (ContinuumExtensiveGame.mem_decisionSet_iff.mp h.2) (act h)) ∈
          singlePeakContinuumGame.transitionGraph ∧
        h.1 ≤ singlePeakContinuumGame.transition h.1
          (ContinuumExtensiveGame.mem_decisionSet_iff.mp h.2) (act h) := by
  let w1 := singlePeakWitness (1 / 2) (by norm_num) (by norm_num)
  let w2 := singlePeakWitness (5 / 6) (by norm_num) (by norm_num)
  let w3 := singlePeakWitness 1 (by norm_num) (by norm_num)
  let f : singlePeakContinuumGame.decisionSet → ExcursionTree singlePeakExcursion := fun h ↦
    if treeHeight singlePeakExcursion h.1 < 1 / 3 then w1
    else if treeHeight singlePeakExcursion h.1 < 2 / 3 then w2
    else w3
  let F : singlePeakContinuumGame.decisionSet → Set (ExcursionTree singlePeakExcursion) :=
    fun h ↦ {f h}
  have h_ne : ∀ h : singlePeakContinuumGame.decisionSet, (F h).Nonempty := fun h ↦
    Set.singleton_nonempty (f h)
  have h_closed : ∀ h : singlePeakContinuumGame.decisionSet, IsClosed (F h) := fun _ ↦
    isClosed_singleton
  have hth_meas : Measurable
      (fun h : singlePeakContinuumGame.decisionSet ↦ treeHeight singlePeakExcursion h.1) :=
    (continuous_treeHeight singlePeakExcursion).measurable.comp measurable_subtype_coe
  have hm1 : MeasurableSet
      {h : singlePeakContinuumGame.decisionSet | treeHeight singlePeakExcursion h.1 < 1 / 3} :=
    measurableSet_Iio.preimage hth_meas
  have hm2 : MeasurableSet
      {h : singlePeakContinuumGame.decisionSet | treeHeight singlePeakExcursion h.1 < 2 / 3} :=
    measurableSet_Iio.preimage hth_meas
  have hf_meas : Measurable f :=
    Measurable.ite hm1 measurable_const (Measurable.ite hm2 measurable_const measurable_const)
  have h_meas : MeasureTheory.IsEffrosMeasurable F :=
    MeasureTheory.isEffrosMeasurable_singleton hf_meas
  have h_sub : ∀ h : singlePeakContinuumGame.decisionSet, ∀ v ∈ F h,
      ∃ a ∈ singlePeakContinuumGame.actionSet h.1
        (ContinuumExtensiveGame.mem_decisionSet_iff.mp h.2), a.endpoint = v := by
    intro h v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    have hd : treeHeight singlePeakExcursion h.1 = 1 / 6 ∨
        treeHeight singlePeakExcursion h.1 = 1 / 2 ∨
        treeHeight singlePeakExcursion h.1 = 5 / 6 :=
      ContinuumExtensiveGame.mem_decisionSet_iff.mp h.2
    have hlt_ht : treeHeight singlePeakExcursion h.1 < treeHeight singlePeakExcursion (f h) := by
      dsimp only [f]
      split_ifs with h1 h2
      · rw [treeHeight_singlePeakWitness (by norm_num) (by norm_num)]; linarith
      · rw [treeHeight_singlePeakWitness (by norm_num) (by norm_num)]; linarith
      · rw [treeHeight_singlePeakWitness (by norm_num) (by norm_num)]
        rcases hd with hh | hh | hh <;> rw [hh] <;> norm_num
    have hlt : h.1 < f h := by
      rw [excursionTree_lt_iff, singlePeak_treePrefix_iff]
      exact hlt_ht
    let a := extEquivContinuation singlePeakExcursion h.1
      ⟨f h, (mem_ext_iff singlePeakExcursion).mpr hlt.le⟩
    refine ⟨a, ?_, extEquivContinuation_apply_endpoint singlePeakExcursion h.1 _⟩
    change 0 < a.len
    have heq : a.endpoint = f h := extEquivContinuation_apply_endpoint singlePeakExcursion h.1 _
    rw [← continuation_dist_root_endpoint a, heq]
    exact dist_pos.mpr hlt.ne
  obtain ⟨s, act, hs_meas, hs_spec⟩ :=
    singlePeakContinuumGame.exists_action_transition_selector F h_ne h_closed h_meas h_sub
  exact ⟨F, s, act, h_ne, h_closed, h_meas, hs_meas, hs_spec⟩

end SinglePeakExample

end Papers.arxiv_2606_26582
