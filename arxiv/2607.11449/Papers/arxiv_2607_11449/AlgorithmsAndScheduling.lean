module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanshika Datta, C. Nahak, "Robust sensor
   coverage in the presence of spatial obstacles and exclusion zones", arXiv:2607.11449v3,
   https://arxiv.org/abs/2607.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Optimization.LinearProgramming.RobustFeasibility

/-!
# Robust Grid Coverage, Target $k$-Coverage, and Sleep Scheduling Algorithms

Formalization of Sections 4.3, 4.4, and 4.5 (Algorithms 1–3) of Vanshika Datta and C. Nahak,
*Robust sensor coverage in the presence of spatial obstacles and exclusion zones*
(`arXiv:2607.11449v3`, `main.tex`), in namespace `Papers.arxiv_2607_11449`.

## Main declarations

- **RAGC (4.3, Alg. 1)**: `gridCovSet`, `gridCovIndicator`, `gridCovObjective`,
  `gridCovObjective_eq_card`, `ragcBestAngle`, `ragcSensorStep`, `ragcSweep`,
  `gridCovObjective_le_ragcSensorStep`, `gridCovObjective_ragcBestAngle_ge_mem`,
  `gridCovObjective_le_ragcSweep`, `ragcSweep_inactive_eq`.
- **RATC & $k$-Coverage (4.4, Alg. 2)**: `targetCovMatrix`, `targetCovLevel`, `IsKTargetCovered`,
  `isKTargetCovered_iff`, `IsKTargetCovered.mono`, `isKTargetCovered_one_iff`,
  `activeFlag`, `activeSensorCount`, `activeTargetCovLevel`, `IsActiveKTargetCovered`,
  `coveredTargetsCount`, `newlyCoveredTargetsCount`, `ratcBestAngle`, `ratcSensorStep`, `ratcSweep`,
  `isActiveKTargetCovered_one_iff_coveredTargetsCount_eq`, `coveredTargetsCount_le_ratcSensorStep`,
  `coveredTargetsCount_le_ratcSweep`, `ratcSweep_inactive_eq`, `ratcSweep_preserves_oneCoverage`.
- **RATS (4.5, Alg. 3)**: `ratsStep`, `ratsSchedule`, `activeSensorCount_ratsSchedule_le`,
  `ratsSchedule_preserves_oneCoverage`, `ratsSchedule_active_has_private_target`, `ratsStepK`,
  `ratsScheduleK`, `ratsScheduleK_preserves_kCoverage`, `erratum_rats_kCoverage_counterexample`.
- **Witness & RRF**: `witnessSensors`, `witnessCov`, `witnessGrid`, `witnessTargets`,
  `witnessCands`, `witnessInitOrient`, `witness_ragcSweep_eval`,
  `witness_pipeline_preserves_oneCoverage_and_reduces_active`, `inactive_sensor_filtered_witness`,
  `witness_rrf_feasible_margin`.

## Source correspondence

`main.tex` (`arXiv:2607.11449v3`):
- Section 4.3 (Eq. (4.5), Algorithm 1 (RAGC)): `gridCovSet`, `gridCovIndicator`,
  `gridCovObjective`, `ragcBestAngle`, `ragcSensorStep`, `ragcSweep`,
  `gridCovObjective_le_ragcSweep`, `ragcSweep_inactive_eq`.
- Section 4.4 (Eqs. (4.6)–(4.8), Algorithm 2 (RATC)): `targetCovMatrix`, `targetCovLevel`,
  `IsKTargetCovered`, `coveredTargetsCount`, `newlyCoveredTargetsCount`, `ratcBestAngle`,
  `ratcSensorStep`, `ratcSweep`, `coveredTargetsCount_le_ratcSweep`,
  `ratcSweep_preserves_oneCoverage`, `ratcSweep_inactive_eq`.
- Section 4.5 (Eqs. (4.9)–(4.10), Algorithm 3 (RATS)): `activeFlag`, `activeSensorCount`,
  `activeTargetCovLevel`, `IsActiveKTargetCovered`, `ratsStep`, `ratsSchedule`,
  `activeSensorCount_ratsSchedule_le`, `ratsSchedule_preserves_oneCoverage`,
  `ratsSchedule_active_has_private_target`, `ratsStepK`, `ratsScheduleK`,
  `ratsScheduleK_preserves_kCoverage`, `erratum_rats_kCoverage_counterexample`.
-/
public section
namespace Papers.arxiv_2607_11449
open scoped BigOperators InnerProductSpace

/-! ### Private fold helpers -/
private lemma foldl_bestAngle_ge_init (score : ℝ → ℕ) (init : ℝ) (cands : List ℝ) :
    score init ≤
      score (cands.foldl (fun best β ↦ if score best < score β then β else best) init) := by
  induction cands generalizing init with
  | nil => exact le_rfl
  | cons β rest ih =>
    simp only [List.foldl_cons]; split_ifs with h
    · exact le_trans h.le (ih β)
    · exact ih init
private lemma foldl_bestAngle_ge_mem (score : ℝ → ℕ) (init : ℝ) {cands : List ℝ} {β₀ : ℝ}
    (hβ₀ : β₀ ∈ cands) :
    score β₀ ≤
      score (cands.foldl (fun best β ↦ if score best < score β then β else best) init) := by
  induction cands generalizing init with
  | nil => cases hβ₀
  | cons β rest ih =>
    simp only [List.foldl_cons]; rcases List.mem_cons.mp hβ₀ with rfl | hmem
    · split_ifs with h
      · exact foldl_bestAngle_ge_init score β₀ rest
      · exact le_trans (Nat.not_lt.mp h) (foldl_bestAngle_ge_init score init rest)
    · exact ih _ hmem
private lemma foldl_bestAngle_eq_init (score : ℝ → ℕ) {init : ℝ} {cands : List ℝ}
    (hmax : ∀ β ∈ cands, score β ≤ score init) :
    cands.foldl (fun best β ↦ if score best < score β then β else best) init = init := by
  induction cands with
  | nil => rfl
  | cons β rest ih =>
    simp only [List.foldl_cons]; split_ifs with h
    · exact absurd h (Nat.not_lt.mpr (hmax β List.mem_cons_self))
    · exact ih (fun x hx ↦ hmax x (List.mem_cons_of_mem β hx))
private lemma foldl_bestAngle_eq_unique_max (score : ℝ → ℕ) {init c : ℝ} {cands : List ℝ}
    (hc : c ∈ cands) (hinit : score init < score c)
    (huniq : ∀ β ∈ cands, β ≠ c → score β < score c) :
    cands.foldl (fun best β ↦ if score best < score β then β else best) init = c := by
  induction cands generalizing init with
  | nil => cases hc
  | cons β rest ih =>
    simp only [List.foldl_cons]; rcases List.mem_cons.mp hc with hbc | hmem
    · rw [← hbc]; split_ifs
      exact foldl_bestAngle_eq_init score fun x hx ↦
        if hxc : x = c then hxc ▸ le_rfl else (huniq x (hbc ▸ List.mem_cons_of_mem β hx) hxc).le
    · have hrest : ∀ x ∈ rest, x ≠ c → score x < score c :=
        fun x hx hne ↦ huniq x (List.mem_cons_of_mem β hx) hne
      split_ifs
      · by_cases hbc : β = c
        · rw [hbc]; exact foldl_bestAngle_eq_init score fun x hx ↦
            if hxc : x = c then hxc ▸ le_rfl else (hrest x hx hxc).le
        · exact ih hmem (huniq β List.mem_cons_self hbc) hrest
      · exact ih hmem hinit hrest
private lemma foldl_orient_sweep_mono {m : ℕ} (score : (Fin m → ℝ) → ℕ)
    (step : (Fin m → ℝ) → Fin m → Fin m → ℝ) (active : Fin m → Bool)
    (hstep : ∀ cur i, active i = true → score cur ≤ score (step cur i))
    (l : List (Fin m)) (o : Fin m → ℝ) :
    score o ≤ score (l.foldl (fun cur i ↦ if active i then step cur i else cur) o) := by
  induction l generalizing o with
  | nil => exact le_rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]; split_ifs with hi
    · exact le_trans (hstep o i hi) (ih _)
    · exact ih o
private lemma foldl_orient_sweep_inactive {m : ℕ} (step : (Fin m → ℝ) → Fin m → Fin m → ℝ)
    (hstep : ∀ cur i j, j ≠ i → step cur i j = cur j) (active : Fin m → Bool)
    (l : List (Fin m)) (o : Fin m → ℝ) {j : Fin m} (hj : active j = false) :
    (l.foldl (fun cur i ↦ if active i then step cur i else cur) o) j = o j := by
  induction l generalizing o with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]; split_ifs with hi
    · have hne : j ≠ i := fun h ↦ by subst h; simp [hj] at hi
      rw [ih _, hstep o i j hne]
    · exact ih o
private lemma foldl_bool_imp {m : ℕ} (step : (Fin m → Bool) → Fin m → Fin m → Bool)
    (himp : ∀ z k s, step z k s = true → z s = true) (l : List (Fin m)) (z : Fin m → Bool)
    (s : Fin m) (hs : (l.foldl step z) s = true) : z s = true := by
  induction l generalizing z with
  | nil => exact hs
  | cons k rest ih => simp only [List.foldl_cons] at hs; exact himp z k s (ih (step z k) hs)

/-! ### 1. Robust Aerial Grid Coverage Optimization (RAGC) -/

section RAGC
variable {m : ℕ}
section
variable (active : Fin m → Bool) (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
/-- Subset of `grid` covered by at least one active sensor (`active i = true`) under `o`. -/
@[expose] noncomputable def gridCovSet (o : Fin m → ℝ) (grid : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.filter _ (fun p ↦ ∃ i : Fin m, active i = true ∧ p ∈ cov i (o i))
    (Classical.decPred _) grid
/-- Definitional unfolding of `Papers.arxiv_2607_11449.gridCovSet`. -/
theorem gridCovSet_def (o : Fin m → ℝ) (grid : Finset (EuclideanSpace ℝ (Fin 2))) :
    gridCovSet active cov o grid =
      @Finset.filter _ (fun p ↦ ∃ i : Fin m, active i = true ∧ p ∈ cov i (o i))
        (Classical.decPred _) grid := rfl
/-- Binary $0/1$ grid coverage indicator $I(p)$ for whether `p` is covered by an active
sensor (`active i = true`). -/
@[expose] noncomputable def gridCovIndicator (o : Fin m → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  @ite ℕ (∃ i : Fin m, active i = true ∧ p ∈ cov i (o i)) (Classical.propDecidable _) 1 0
/-- Definitional unfolding of `Papers.arxiv_2607_11449.gridCovIndicator`. -/
theorem gridCovIndicator_def (o : Fin m → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gridCovIndicator active cov o p =
      @ite ℕ (∃ i : Fin m, active i = true ∧ p ∈ cov i (o i)) (Classical.propDecidable _) 1 0 :=
  rfl
/-- Total grid coverage objective $\sum_{p \in \mathcal{G}} I(p)$ over active sensors. -/
@[expose] noncomputable def gridCovObjective (o : Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  ∑ p ∈ grid, gridCovIndicator active cov o p
theorem gridCovObjective_def (o : Fin m → ℝ) (grid : Finset (EuclideanSpace ℝ (Fin 2))) :
    gridCovObjective active cov o grid = ∑ p ∈ grid, gridCovIndicator active cov o p := rfl
end
@[grind =]
theorem mem_gridCovSet_iff {active : Fin m → Bool}
    {cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))} {o : Fin m → ℝ}
    {grid : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gridCovSet active cov o grid ↔
      p ∈ grid ∧ ∃ i : Fin m, active i = true ∧ p ∈ cov i (o i) := by
  classical
  simp [gridCovSet]
/-- Every point in `gridCovSet active cov o grid` belongs to `grid`. -/
theorem gridCovSet_subset (active : Fin m → Bool)
    (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))) (o : Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (Fin 2))) : gridCovSet active cov o grid ⊆ grid :=
  fun _ hp ↦ (mem_gridCovSet_iff.mp hp).1
theorem gridCovIndicator_eq_one_iff {active : Fin m → Bool}
    {cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {o : Fin m → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    gridCovIndicator active cov o p = 1 ↔ ∃ i : Fin m, active i = true ∧ p ∈ cov i (o i) := by
  classical
  simp [gridCovIndicator]
theorem gridCovIndicator_eq_zero_iff {active : Fin m → Bool}
    {cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {o : Fin m → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    gridCovIndicator active cov o p = 0 ↔ ¬ ∃ i : Fin m, active i = true ∧ p ∈ cov i (o i) := by
  classical
  simp [gridCovIndicator]
section
variable (active : Fin m → Bool) (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
/-- Exact equality between `gridCovObjective` and `(gridCovSet active cov o grid).card`. -/
theorem gridCovObjective_eq_card (o : Fin m → ℝ) (grid : Finset (EuclideanSpace ℝ (Fin 2))) :
    gridCovObjective active cov o grid = (gridCovSet active cov o grid).card := by
  classical
  rw [gridCovObjective_def]; dsimp [gridCovSet]; rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : ∃ i : Fin m, active i = true ∧ p ∈ cov i (o i)
  · simp [h, gridCovIndicator_eq_one_iff.mpr h]
  · simp [h, gridCovIndicator_eq_zero_iff.mpr h]
/-- Greedy orientation selection for sensor `i` maximizing active `gridCovObjective` over `cands`.
-/
@[expose] noncomputable def ragcBestAngle (o : Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (Fin 2))) (cands : List ℝ) (i : Fin m) : ℝ :=
  cands.foldl (fun best β ↦
    if gridCovObjective active cov (Function.update o i best) grid <
        gridCovObjective active cov (Function.update o i β) grid then β else best) (o i)
theorem ragcBestAngle_def (o : Fin m → ℝ) (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (cands : List ℝ) (i : Fin m) :
    ragcBestAngle active cov o grid cands i = cands.foldl (fun best β ↦
      if gridCovObjective active cov (Function.update o i best) grid <
          gridCovObjective active cov (Function.update o i β) grid then β else best) (o i) := rfl
/-- Single-sensor orientation update step in RAGC. -/
@[expose] noncomputable def ragcSensorStep (o : Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (Fin 2))) (cands : List ℝ) (i : Fin m) : Fin m → ℝ :=
  Function.update o i (ragcBestAngle active cov o grid cands i)
theorem ragcSensorStep_def (o : Fin m → ℝ) (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (cands : List ℝ) (i : Fin m) :
    ragcSensorStep active cov o grid cands i =
      Function.update o i (ragcBestAngle active cov o grid cands i) := rfl
/-- Each candidate `β ∈ cands` yields at most the objective achieved by `ragcBestAngle`. -/
theorem gridCovObjective_ragcBestAngle_ge_mem (o : Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (Fin 2))) {cands : List ℝ} {β : ℝ} (hβ : β ∈ cands)
    (i : Fin m) :
    gridCovObjective active cov (Function.update o i β) grid ≤
      gridCovObjective active cov
        (Function.update o i (ragcBestAngle active cov o grid cands i)) grid :=
  foldl_bestAngle_ge_mem (fun θ ↦ gridCovObjective active cov (Function.update o i θ) grid)
    (o i) hβ
/-- A single `ragcSensorStep` never decreases `gridCovObjective`. -/
theorem gridCovObjective_le_ragcSensorStep (o : Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (Fin 2))) (cands : List ℝ) (i : Fin m) :
    gridCovObjective active cov o grid ≤
      gridCovObjective active cov (ragcSensorStep active cov o grid cands i) grid := by
  have hle := foldl_bestAngle_ge_init
    (fun θ ↦ gridCovObjective active cov (Function.update o i θ) grid) (o i) cands
  simpa [ragcSensorStep_def, ragcBestAngle_def, Function.update_self] using hle
end
/-- Full orientation sweep over active sensors (`active i = true`) in order `0, ..., m - 1`. -/
@[expose] noncomputable def ragcSweep (active : Fin m → Bool)
    (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))) (o : Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (Fin 2))) (cands : List ℝ) : Fin m → ℝ :=
  (List.finRange m).foldl
    (fun cur i ↦ if active i then ragcSensorStep active cov cur grid cands i else cur) o
theorem ragcSweep_def (active : Fin m → Bool) (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (o : Fin m → ℝ) (grid : Finset (EuclideanSpace ℝ (Fin 2))) (cands : List ℝ) :
    ragcSweep active cov o grid cands = (List.finRange m).foldl
      (fun cur i ↦ if active i then ragcSensorStep active cov cur grid cands i else cur) o := rfl
/-- `ragcSweep` leaves the orientations of inactive sensors (`active i = false`) unchanged. -/
theorem ragcSweep_inactive_eq (active : Fin m → Bool)
    (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))) (o : Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (Fin 2))) (cands : List ℝ) {j : Fin m}
    (hj : active j = false) :
    ragcSweep active cov o grid cands j = o j :=
  foldl_orient_sweep_inactive (fun cur i ↦ ragcSensorStep active cov cur grid cands i)
    (fun _ _ _ hne ↦ Function.update_of_ne hne _ _) active (List.finRange m) o hj
/-- A full `ragcSweep` over active sensors never decreases active `gridCovObjective`. -/
theorem gridCovObjective_le_ragcSweep (active : Fin m → Bool)
    (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))) (o : Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (Fin 2))) (cands : List ℝ) :
    gridCovObjective active cov o grid ≤
      gridCovObjective active cov (ragcSweep active cov o grid cands) grid :=
  foldl_orient_sweep_mono (fun cur ↦ gridCovObjective active cov cur grid)
    (fun cur i ↦ ragcSensorStep active cov cur grid cands i) active
    (fun cur i _ ↦ gridCovObjective_le_ragcSensorStep active cov cur grid cands i)
    (List.finRange m) o
end RAGC

/-! ### 2. Robust Aerial Target Coverage and $k$-Coverage Analysis (RATC) -/

section RATC
variable {m t : ℕ}
/-- Binary $0/1$ target incidence matrix indicating whether sensor `i` covers `targets j`. -/
@[expose] noncomputable def targetCovMatrix (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (o : Fin m → ℝ) (i : Fin m) (j : Fin t) : ℕ :=
  @ite ℕ (targets j ∈ cov i (o i)) (Classical.propDecidable _) 1 0
/-- Definitional unfolding of `Papers.arxiv_2607_11449.targetCovMatrix`. -/
theorem targetCovMatrix_def (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (o : Fin m → ℝ) (i : Fin m) (j : Fin t) :
    targetCovMatrix cov targets o i j =
      @ite ℕ (targets j ∈ cov i (o i)) (Classical.propDecidable _) 1 0 := rfl
@[simp]
theorem targetCovMatrix_of_mem {cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {targets : Fin t → EuclideanSpace ℝ (Fin 2)} {o : Fin m → ℝ} {i : Fin m} {j : Fin t}
    (hp : targets j ∈ cov i (o i)) :
    targetCovMatrix cov targets o i j = 1 := by
  classical
  simp [targetCovMatrix, hp]
@[simp]
theorem targetCovMatrix_of_notMem {cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {targets : Fin t → EuclideanSpace ℝ (Fin 2)} {o : Fin m → ℝ} {i : Fin m} {j : Fin t}
    (hp : targets j ∉ cov i (o i)) :
    targetCovMatrix cov targets o i j = 0 := by
  classical
  simp [targetCovMatrix, hp]
@[grind =]
theorem targetCovMatrix_eq_one_iff {cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {targets : Fin t → EuclideanSpace ℝ (Fin 2)} {o : Fin m → ℝ} {i : Fin m} {j : Fin t} :
    targetCovMatrix cov targets o i j = 1 ↔ targets j ∈ cov i (o i) := by
  classical
  simp [targetCovMatrix]
@[grind =]
theorem targetCovMatrix_eq_zero_iff {cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {targets : Fin t → EuclideanSpace ℝ (Fin 2)} {o : Fin m → ℝ} {i : Fin m} {j : Fin t} :
    targetCovMatrix cov targets o i j = 0 ↔ targets j ∉ cov i (o i) := by
  classical
  simp [targetCovMatrix]
/-- Every entry of `targetCovMatrix` takes value `0` or `1`. -/
theorem targetCovMatrix_zero_or_one (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (o : Fin m → ℝ) (i : Fin m) (j : Fin t) :
    targetCovMatrix cov targets o i j = 0 ∨ targetCovMatrix cov targets o i j = 1 := by
  classical
  dsimp [targetCovMatrix]; split_ifs <;> simp
/-- Coverage multiplicity $K_j = \sum_{i=0}^{m-1} G_{ij}$ of target `j` under matrix `G`. -/
@[expose] def targetCovLevel (G : Fin m → Fin t → ℕ) (j : Fin t) : ℕ := ∑ i : Fin m, G i j
theorem targetCovLevel_def (G : Fin m → Fin t → ℕ) (j : Fin t) :
    targetCovLevel G j = ∑ i : Fin m, G i j := rfl
/-- Target $k$-coverage predicate: every target `j` has coverage multiplicity at least `k`. -/
@[expose] def IsKTargetCovered (G : Fin m → Fin t → ℕ) (k : ℕ) : Prop :=
  ∀ j : Fin t, k ≤ targetCovLevel G j
theorem isKTargetCovered_def (G : Fin m → Fin t → ℕ) (k : ℕ) :
    IsKTargetCovered G k ↔ ∀ j : Fin t, k ≤ targetCovLevel G j := Iff.rfl
@[grind =]
theorem isKTargetCovered_iff {G : Fin m → Fin t → ℕ} {k : ℕ} :
    IsKTargetCovered G k ↔ ∀ j : Fin t, k ≤ targetCovLevel G j := Iff.rfl
/-- Downward monotonicity of `IsKTargetCovered` in the multiplicity threshold `k`. -/
theorem IsKTargetCovered.mono {G : Fin m → Fin t → ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsKTargetCovered G k₂) : IsKTargetCovered G k₁ := fun j ↦ le_trans hk (h j)
/-- Entrywise monotonicity of `IsKTargetCovered` in the coverage matrix `G`. -/
theorem IsKTargetCovered.of_le {G₁ G₂ : Fin m → Fin t → ℕ} {k : ℕ}
    (hle : ∀ i j, G₁ i j ≤ G₂ i j) (h : IsKTargetCovered G₁ k) : IsKTargetCovered G₂ k :=
  fun j ↦ le_trans (h j) (Finset.sum_le_sum fun i _ ↦ hle i j)
/-- Characterization of $1$-target coverage for general nonnegative integer matrices `G`. -/
theorem isKTargetCovered_one_iff (G : Fin m → Fin t → ℕ) :
    IsKTargetCovered G 1 ↔ ∀ j : Fin t, ∃ i : Fin m, 1 ≤ G i j := by
  refine forall_congr' fun j ↦ ?_; rw [targetCovLevel_def]; constructor
  · intro hj
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin m, G i j ≠ 0)
    exact ⟨i, Nat.pos_of_ne_zero hi⟩
  · rintro ⟨i, hi⟩; exact le_trans hi (Finset.single_le_sum (f := fun s ↦ G s j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
/-- Characterization of $1$-target coverage for binary $0/1$ matrices `G`. -/
theorem isKTargetCovered_one_iff_of_zero_one {G : Fin m → Fin t → ℕ}
    (hG : ∀ i j, G i j = 0 ∨ G i j = 1) :
    IsKTargetCovered G 1 ↔ ∀ j : Fin t, ∃ i : Fin m, G i j = 1 := by
  rw [isKTargetCovered_one_iff]; refine forall_congr' fun j ↦ exists_congr fun i ↦ ?_
  rcases hG i j with h | h <;> simp [h]
theorem isKTargetCovered_targetCovMatrix_one_iff
    (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (o : Fin m → ℝ) :
    IsKTargetCovered (targetCovMatrix cov targets o) 1 ↔
      ∀ j : Fin t, ∃ i : Fin m, targets j ∈ cov i (o i) := by
  rw [isKTargetCovered_one_iff_of_zero_one (targetCovMatrix_zero_or_one cov targets o)]
  simp [targetCovMatrix_eq_one_iff]

/-- Binary activation variable $z_i \in \{0, 1\}$ (`1` if `z i = true`, `0` if `z i = false`). -/
@[expose] def activeFlag (z : Fin m → Bool) (i : Fin m) : ℕ := if z i then 1 else 0
/-- Definitional unfolding of `Papers.arxiv_2607_11449.activeFlag`. -/
theorem activeFlag_def (z : Fin m → Bool) (i : Fin m) :
    activeFlag z i = if z i then 1 else 0 := rfl

@[simp, grind =]
theorem activeFlag_of_true {z : Fin m → Bool} {i : Fin m} (h : z i = true) :
    activeFlag z i = 1 := by simp [activeFlag, h]
@[simp, grind =]
theorem activeFlag_of_false {z : Fin m → Bool} {i : Fin m} (h : z i = false) :
    activeFlag z i = 0 := by simp [activeFlag, h]
/-- Every activation flag `activeFlag z i` is at most `1`. -/
theorem activeFlag_le_one (z : Fin m → Bool) (i : Fin m) : activeFlag z i ≤ 1 := by
  cases hz : z i <;> simp [hz]

/-- Total number of active sensors $\sum_{i=0}^{m-1} z_i$. -/
@[expose] def activeSensorCount (z : Fin m → Bool) : ℕ := ∑ i : Fin m, activeFlag z i
theorem activeSensorCount_def (z : Fin m → Bool) :
    activeSensorCount z = ∑ i : Fin m, activeFlag z i := rfl
/-- The number of active sensors `activeSensorCount z` never exceeds `m`. -/
theorem activeSensorCount_le (z : Fin m → Bool) : activeSensorCount z ≤ m :=
  (Finset.sum_le_sum fun i _ ↦ activeFlag_le_one z i).trans (by simp)

private lemma activeSensorCount_le_of_imp {z₁ z₂ : Fin m → Bool}
    (himp : ∀ i : Fin m, z₂ i = true → z₁ i = true) :
    activeSensorCount z₂ ≤ activeSensorCount z₁ := by
  refine Finset.sum_le_sum fun i _ ↦ ?_; cases hz2 : z₂ i <;> simp [hz2, himp i]

section
variable (G : Fin m → Fin t → ℕ)

/-- Active target coverage multiplicity $\sum_{i=0}^{m-1} z_i G_{ij}$ of target `j`. -/
@[expose] def activeTargetCovLevel (z : Fin m → Bool) (j : Fin t) : ℕ :=
  ∑ i : Fin m, activeFlag z i * G i j
theorem activeTargetCovLevel_def (z : Fin m → Bool) (j : Fin t) :
    activeTargetCovLevel G z j = ∑ i : Fin m, activeFlag z i * G i j := rfl
@[simp] theorem activeTargetCovLevel_const_true (j : Fin t) :
    activeTargetCovLevel G (fun _ ↦ true) j = targetCovLevel G j := by
  simp [activeTargetCovLevel, targetCovLevel]

/-- Target $k$-coverage predicate under active assignment `z`. -/
@[expose] def IsActiveKTargetCovered (z : Fin m → Bool) (k : ℕ) : Prop :=
  ∀ j : Fin t, k ≤ activeTargetCovLevel G z j
theorem isActiveKTargetCovered_def (z : Fin m → Bool) (k : ℕ) :
    IsActiveKTargetCovered G z k ↔ ∀ j : Fin t, k ≤ activeTargetCovLevel G z j := Iff.rfl
theorem isActiveKTargetCovered_const_true_iff (k : ℕ) :
    IsActiveKTargetCovered G (fun _ ↦ true) k ↔ IsKTargetCovered G k := by
  simp [IsActiveKTargetCovered, IsKTargetCovered]
end

section
variable (active : Fin m → Bool) (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
  (targets : Fin t → EuclideanSpace ℝ (Fin 2))
/-- Number of targets covered by at least one active sensor (`active i = true`) under `o`. -/
@[expose] noncomputable def coveredTargetsCount (o : Fin m → ℝ) : ℕ :=
  (@Finset.filter _ (fun j : Fin t ↦ ∃ i : Fin m, active i = true ∧ targets j ∈ cov i (o i))
    (Classical.decPred _) Finset.univ).card
/-- Definitional unfolding of `Papers.arxiv_2607_11449.coveredTargetsCount`. -/
theorem coveredTargetsCount_def (o : Fin m → ℝ) :
    coveredTargetsCount active cov targets o =
      (@Finset.filter _ (fun j : Fin t ↦ ∃ i : Fin m, active i = true ∧ targets j ∈ cov i (o i))
        (Classical.decPred _) Finset.univ).card := rfl
theorem isActiveKTargetCovered_one_iff_coveredTargetsCount_eq (o : Fin m → ℝ) :
    IsActiveKTargetCovered (targetCovMatrix cov targets o) active 1 ↔
      coveredTargetsCount active cov targets o = t := by
  classical
  have hconv : coveredTargetsCount active cov targets o =
      (Finset.univ.filter fun j : Fin t ↦
        ∃ i : Fin m, active i = true ∧ targets j ∈ cov i (o i)).card := by
    rw [coveredTargetsCount_def]; congr 2
  have hcov_iff : IsActiveKTargetCovered (targetCovMatrix cov targets o) active 1 ↔
      ∀ j : Fin t, ∃ i : Fin m, active i = true ∧ targets j ∈ cov i (o i) := by
    refine forall_congr' fun j ↦ ?_
    rw [activeTargetCovLevel_def]; constructor
    · intro hj
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by omega : ∑ i : Fin m, activeFlag active i * targetCovMatrix cov targets o i j ≠ 0)
      have ha : active i = true := by cases h : active i <;> simp_all
      have hc : targets j ∈ cov i (o i) := by
        rcases targetCovMatrix_zero_or_one cov targets o i j with h0 | h1
        · simp [h0] at hi
        · exact targetCovMatrix_eq_one_iff.mp h1
      exact ⟨i, ha, hc⟩
    · rintro ⟨i, ha, hc⟩
      have hterm : activeFlag active i * targetCovMatrix cov targets o i j = 1 := by
        simp [ha, targetCovMatrix_of_mem hc]
      exact hterm ▸ Finset.single_le_sum
        (f := fun s ↦ activeFlag active s * targetCovMatrix cov targets o s j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [hcov_iff, hconv]; constructor
  · intro h
    have hsub : Finset.univ.filter (fun j : Fin t ↦
        ∃ i : Fin m, active i = true ∧ targets j ∈ cov i (o i)) = Finset.univ := by
      ext j; simp [h j]
    rw [hsub, Finset.card_univ, Fintype.card_fin]
  · intro hcard j
    have hsub := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      rw [Finset.card_univ (α := Fin t), Fintype.card_fin, hcard])
    have hj : j ∈ Finset.univ.filter (fun j : Fin t ↦
        ∃ i : Fin m, active i = true ∧ targets j ∈ cov i (o i)) := by
      rw [hsub]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
theorem isKTargetCovered_one_iff_coveredTargetsCount_eq (o : Fin m → ℝ) :
    IsKTargetCovered (targetCovMatrix cov targets o) 1 ↔
      coveredTargetsCount (fun _ ↦ true) cov targets o = t := by
  rw [← isActiveKTargetCovered_const_true_iff]
  exact isActiveKTargetCovered_one_iff_coveredTargetsCount_eq (fun _ ↦ true) cov targets o
/-- Number of targets newly covered by sensor `i` at angle `θ` not covered by any active
sensor `i' ≠ i`. -/
@[expose] noncomputable def newlyCoveredTargetsCount (o : Fin m → ℝ) (i : Fin m) (θ : ℝ) : ℕ :=
  (@Finset.filter _
    (fun j : Fin t ↦ targets j ∈ cov i θ ∧
      ∀ i' : Fin m, i' ≠ i → active i' = true → targets j ∉ cov i' (o i'))
    (Classical.decPred _) Finset.univ).card
/-- Definitional unfolding of `Papers.arxiv_2607_11449.newlyCoveredTargetsCount`. -/
theorem newlyCoveredTargetsCount_def (o : Fin m → ℝ) (i : Fin m) (θ : ℝ) :
    newlyCoveredTargetsCount active cov targets o i θ =
      (@Finset.filter _
        (fun j : Fin t ↦ targets j ∈ cov i θ ∧
          ∀ i' : Fin m, i' ≠ i → active i' = true → targets j ∉ cov i' (o i'))
        (Classical.decPred _) Finset.univ).card := rfl
private lemma coveredTargetsCount_update_eq (o : Fin m → ℝ) {i : Fin m} (hi : active i = true)
    (θ : ℝ) :
    coveredTargetsCount active cov targets (Function.update o i θ) =
      (@Finset.filter _
        (fun j : Fin t ↦ ∃ i' : Fin m, i' ≠ i ∧ active i' = true ∧ targets j ∈ cov i' (o i'))
        (Classical.decPred _) Finset.univ).card +
        newlyCoveredTargetsCount active cov targets o i θ := by
  classical
  have hc : coveredTargetsCount active cov targets (Function.update o i θ) =
      (Finset.univ.filter fun j : Fin t ↦
        ∃ k : Fin m, active k = true ∧ targets j ∈ cov k (Function.update o i θ k)).card := by
    rw [coveredTargetsCount_def]; congr 2
  have ho : (@Finset.filter _
      (fun j : Fin t ↦ ∃ i' : Fin m, i' ≠ i ∧ active i' = true ∧ targets j ∈ cov i' (o i'))
      (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter fun j : Fin t ↦
        ∃ i' : Fin m, i' ≠ i ∧ active i' = true ∧ targets j ∈ cov i' (o i')).card := by congr 2
  have hn : newlyCoveredTargetsCount active cov targets o i θ =
      (Finset.univ.filter fun j : Fin t ↦ targets j ∈ cov i θ ∧
        ∀ i' : Fin m, i' ≠ i → active i' = true → targets j ∉ cov i' (o i')).card := by
    rw [newlyCoveredTargetsCount_def]; congr 2
  rw [hc, ho, hn]
  set other := Finset.univ.filter fun j : Fin t ↦
    ∃ i' : Fin m, i' ≠ i ∧ active i' = true ∧ targets j ∈ cov i' (o i')
  set newly := Finset.univ.filter fun j : Fin t ↦
    targets j ∈ cov i θ ∧ ∀ i' : Fin m, i' ≠ i → active i' = true → targets j ∉ cov i' (o i')
  have hdisj : Disjoint other newly := by
    rw [Finset.disjoint_filter]; rintro j _ ⟨i', hne, ha', hi'⟩ ⟨_, hno⟩; exact hno i' hne ha' hi'
  have hunion : Finset.univ.filter
      (fun j : Fin t ↦ ∃ k : Fin m, active k = true ∧ targets j ∈ cov k (Function.update o i θ k)) =
        other ∪ newly := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, other, newly]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hak, hk⟩; by_cases hki : k = i
      · subst hki; rw [Function.update_self] at hk
        by_cases ho : ∃ i' : Fin m, i' ≠ k ∧ active i' = true ∧ targets j ∈ cov i' (o i')
        · exact Or.inl ho
        · push Not at ho; exact Or.inr ⟨hk, ho⟩
      · exact Or.inl ⟨k, hki, hak, by rwa [Function.update_of_ne hki] at hk⟩
    · rintro (⟨i', hne, ha', hi'⟩ | ⟨hcov, _⟩)
      · exact ⟨i', ha', by rwa [Function.update_of_ne hne]⟩
      · exact ⟨i, hi, by rwa [Function.update_self]⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
/-- Greedy orientation selection for sensor `i` maximizing active `newlyCoveredTargetsCount`. -/
@[expose] noncomputable def ratcBestAngle (o : Fin m → ℝ) (cands : List ℝ) (i : Fin m) : ℝ :=
  cands.foldl (fun best β ↦
    if newlyCoveredTargetsCount active cov targets o i best <
        newlyCoveredTargetsCount active cov targets o i β then β else best) (o i)
theorem ratcBestAngle_def (o : Fin m → ℝ) (cands : List ℝ) (i : Fin m) :
    ratcBestAngle active cov targets o cands i = cands.foldl (fun best β ↦
      if newlyCoveredTargetsCount active cov targets o i best <
          newlyCoveredTargetsCount active cov targets o i β then β else best) (o i) := rfl
/-- Single-sensor orientation update step in RATC. -/
@[expose] noncomputable def ratcSensorStep (o : Fin m → ℝ) (cands : List ℝ) (i : Fin m) :
    Fin m → ℝ :=
  Function.update o i (ratcBestAngle active cov targets o cands i)
theorem ratcSensorStep_def (o : Fin m → ℝ) (cands : List ℝ) (i : Fin m) :
    ratcSensorStep active cov targets o cands i =
      Function.update o i (ratcBestAngle active cov targets o cands i) := rfl
/-- Each candidate `β ∈ cands` yields at most as many newly covered targets as `ratcBestAngle`. -/
theorem newlyCoveredTargetsCount_ratcBestAngle_ge_mem (o : Fin m → ℝ) {cands : List ℝ} {β : ℝ}
    (hβ : β ∈ cands) (i : Fin m) :
    newlyCoveredTargetsCount active cov targets o i β ≤
      newlyCoveredTargetsCount active cov targets o i
        (ratcBestAngle active cov targets o cands i) :=
  foldl_bestAngle_ge_mem (newlyCoveredTargetsCount active cov targets o i) (o i) hβ
/-- A single `ratcSensorStep` on an active sensor never decreases active `coveredTargetsCount`. -/
theorem coveredTargetsCount_le_ratcSensorStep (o : Fin m → ℝ) (cands : List ℝ) {i : Fin m}
    (hi : active i = true) :
    coveredTargetsCount active cov targets o ≤
      coveredTargetsCount active cov targets (ratcSensorStep active cov targets o cands i) := by
  have hnew := foldl_bestAngle_ge_init (newlyCoveredTargetsCount active cov targets o i) (o i) cands
  have hupd : coveredTargetsCount active cov targets (Function.update o i (o i)) ≤
      coveredTargetsCount active cov targets
        (Function.update o i (ratcBestAngle active cov targets o cands i)) := by
    rw [coveredTargetsCount_update_eq active cov targets o hi,
      coveredTargetsCount_update_eq active cov targets o hi]
    exact Nat.add_le_add_left hnew _
  simpa [ratcSensorStep_def, Function.update_self] using hupd
end
/-- Full target-oriented orientation sweep over active sensors (`active i = true`). -/
@[expose] noncomputable def ratcSweep (active : Fin m → Bool)
    (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (o : Fin m → ℝ) (cands : List ℝ) : Fin m → ℝ :=
  (List.finRange m).foldl
    (fun cur i ↦ if active i then ratcSensorStep active cov targets cur cands i else cur) o
theorem ratcSweep_def (active : Fin m → Bool) (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (o : Fin m → ℝ) (cands : List ℝ) :
    ratcSweep active cov targets o cands = (List.finRange m).foldl
      (fun cur i ↦ if active i then ratcSensorStep active cov targets cur cands i else cur) o := rfl
/-- `ratcSweep` leaves the orientations of inactive sensors (`active i = false`) unchanged. -/
theorem ratcSweep_inactive_eq (active : Fin m → Bool)
    (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (o : Fin m → ℝ) (cands : List ℝ)
    {j : Fin m} (hj : active j = false) :
    ratcSweep active cov targets o cands j = o j :=
  foldl_orient_sweep_inactive (fun cur i ↦ ratcSensorStep active cov targets cur cands i)
    (fun _ _ _ hne ↦ Function.update_of_ne hne _ _) active (List.finRange m) o hj
/-- A full `ratcSweep` over active sensors never decreases active `coveredTargetsCount`. -/
theorem coveredTargetsCount_le_ratcSweep (active : Fin m → Bool)
    (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (o : Fin m → ℝ) (cands : List ℝ) :
    coveredTargetsCount active cov targets o ≤
      coveredTargetsCount active cov targets (ratcSweep active cov targets o cands) :=
  foldl_orient_sweep_mono (coveredTargetsCount active cov targets)
    (fun cur i ↦ ratcSensorStep active cov targets cur cands i) active
    (fun cur _ hi ↦ coveredTargetsCount_le_ratcSensorStep active cov targets cur cands hi)
    (List.finRange m) o
/-- If active sensors already satisfy $1$-target coverage, `ratcSweep` preserves it. -/
theorem ratcSweep_preserves_oneCoverage (active : Fin m → Bool)
    (cov : Fin m → ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (o : Fin m → ℝ) (cands : List ℝ)
    (h1 : IsActiveKTargetCovered (targetCovMatrix cov targets o) active 1) :
    IsActiveKTargetCovered (targetCovMatrix cov targets (ratcSweep active cov targets o cands))
      active 1 := by
  classical
  rw [isActiveKTargetCovered_one_iff_coveredTargetsCount_eq] at h1 ⊢
  have hle := h1 ▸ coveredTargetsCount_le_ratcSweep active cov targets o cands
  have hge : coveredTargetsCount active cov targets (ratcSweep active cov targets o cands) ≤ t := by
    dsimp [coveredTargetsCount]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin t)
  exact le_antisymm hge hle
end RATC

/-! ### 3. Energy-Efficient Sleep Scheduling (RATS) -/

section RATS

variable {m t : ℕ}

section
variable (G : Fin m → Fin t → ℕ)

/-- Single-sensor sleep-scheduling step: deactivates sensor `i` when `z i = true` and every target
`j` with `G i j = 1` is also covered by some other active sensor `i' ≠ i`. -/
@[expose] noncomputable def ratsStep (z : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
  @ite (Fin m → Bool) (z i = true ∧
      (∀ j : Fin t, G i j = 1 → ∃ i' : Fin m, i' ≠ i ∧ z i' = true ∧ G i' j = 1))
    (Classical.propDecidable _) (Function.update z i false) z
/-- Definitional unfolding of `Papers.arxiv_2607_11449.ratsStep`. -/
theorem ratsStep_def (z : Fin m → Bool) (i : Fin m) :
    ratsStep G z i =
      @ite (Fin m → Bool) (z i = true ∧
          (∀ j : Fin t, G i j = 1 → ∃ i' : Fin m, i' ≠ i ∧ z i' = true ∧ G i' j = 1))
        (Classical.propDecidable _) (Function.update z i false) z := rfl

/-- Full sleep-scheduling pass sweeping sequentially over sensors `0, ..., m - 1`. -/
@[expose] noncomputable def ratsSchedule (z : Fin m → Bool) : Fin m → Bool :=
  (List.finRange m).foldl (ratsStep G) z
theorem ratsSchedule_def (z : Fin m → Bool) :
    ratsSchedule G z = (List.finRange m).foldl (ratsStep G) z := rfl

private lemma ratsStep_imp (z : Fin m → Bool) (k s : Fin m) (hs : ratsStep G z k s = true) :
    z s = true := by
  classical
  dsimp [ratsStep] at hs; split_ifs at hs
  · by_cases hsk : s = k; · subst hsk; simp at hs
    · rwa [Function.update_of_ne hsk] at hs
  · exact hs
private lemma ratsStep_of_ne (z : Fin m → Bool) {k s : Fin m} (hne : s ≠ k) :
    ratsStep G z k s = z s := by
  classical
  dsimp [ratsStep]; split_ifs
  · simp [Function.update_of_ne hne]
  · rfl
/-- `ratsSchedule` never increases the number of active sensors. -/
theorem activeSensorCount_ratsSchedule_le (z : Fin m → Bool) :
    activeSensorCount (ratsSchedule G z) ≤ activeSensorCount z :=
  activeSensorCount_le_of_imp
    (fun i hi ↦ foldl_bool_imp (ratsStep G) (ratsStep_imp G) (List.finRange m) z i hi)
end

@[grind =]
theorem isActiveKTargetCovered_iff {G : Fin m → Fin t → ℕ} {z : Fin m → Bool} {k : ℕ} :
    IsActiveKTargetCovered G z k ↔ ∀ j : Fin t, k ≤ activeTargetCovLevel G z j := Iff.rfl
/-- Downward monotonicity of `IsActiveKTargetCovered` in the multiplicity threshold `k`. -/
theorem IsActiveKTargetCovered.mono {G : Fin m → Fin t → ℕ} {z : Fin m → Bool} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsActiveKTargetCovered G z k₂) : IsActiveKTargetCovered G z k₁ :=
  fun j ↦ le_trans hk (h j)

private lemma ratsStep_self_true {G : Fin m → Fin t → ℕ} {z : Fin m → Bool} {i : Fin m}
    (hi : ratsStep G z i i = true) :
    z i = true ∧ ∃ j : Fin t, G i j = 1 ∧ ∀ i' : Fin m, i' ≠ i → ¬ (z i' = true ∧ G i' j = 1) := by
  classical
  have hzi : z i = true := ratsStep_imp G z i i hi
  refine ⟨hzi, ?_⟩; dsimp [ratsStep] at hi; split_ifs at hi with hcond
  · simp at hi
  · push Not at hcond; obtain ⟨j, hj, huniq⟩ := hcond hzi
    exact ⟨j, hj, fun i' hne ⟨hi'z, hi'G⟩ ↦ huniq i' hne hi'z hi'G⟩

/-- **Irredundancy / private-target property**: for any binary $0/1$ matrix `G`, every sensor `i`
kept active by `ratsSchedule` covers at least one target `j` uniquely among active sensors. -/
theorem ratsSchedule_active_has_private_target {G : Fin m → Fin t → ℕ}
    (hG : ∀ i j, G i j = 0 ∨ G i j = 1) {z : Fin m → Bool} {i : Fin m}
    (hi : ratsSchedule G z i = true) :
    ∃ j : Fin t, G i j = 1 ∧
      (∀ i' : Fin m, i' ≠ i → ratsSchedule G z i' = true → G i' j = 0) ∧
      activeTargetCovLevel G (ratsSchedule G z) j = 1 := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange i)
  have hsched : ratsSchedule G z = l₂.foldl (ratsStep G)
      (ratsStep G (l₁.foldl (ratsStep G) z) i) := by
    rw [ratsSchedule_def, hl, List.foldl_append, List.foldl_cons]
  obtain ⟨_, j, hGij, huniq⟩ := ratsStep_self_true (foldl_bool_imp (ratsStep G) (ratsStep_imp G) l₂
    (ratsStep G (l₁.foldl (ratsStep G) z) i) i (hsched ▸ hi))
  have hother : ∀ i' : Fin m, i' ≠ i → ratsSchedule G z i' = true → G i' j = 0 := by
    intro i' hne hi'
    have hcur' := foldl_bool_imp (ratsStep G) (ratsStep_imp G) l₂
      (ratsStep G (l₁.foldl (ratsStep G) z) i) i' (hsched ▸ hi')
    rw [ratsStep_of_ne G _ hne] at hcur'
    rcases hG i' j with h | h
    · exact h
    · exact absurd ⟨hcur', h⟩ (huniq i' hne)
  refine ⟨j, hGij, hother, ?_⟩; rw [activeTargetCovLevel_def]
  have hsum : ∑ s : Fin m, activeFlag (ratsSchedule G z) s * G s j =
      activeFlag (ratsSchedule G z) i * G i j := by
    refine Finset.sum_eq_single i (fun s _ hsne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
    cases hsz : ratsSchedule G z s <;> simp [hsz, hother s hsne]
  rw [hsum, activeFlag_of_true hi, hGij, mul_one]
section
variable (G : Fin m → Fin t → ℕ)
/-- Generalized $k$-coverage sleep-scheduling step: deactivates sensor `i` when `z i = true` and
removing `i` leaves active coverage at least `k` on every target `j` covered by `i`. -/
@[expose] noncomputable def ratsStepK (k : ℕ) (z : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
  @ite (Fin m → Bool) (z i = true ∧
      (∀ j : Fin t, 0 < G i j → k ≤ activeTargetCovLevel G (Function.update z i false) j))
    (Classical.propDecidable _) (Function.update z i false) z
/-- Definitional unfolding of `Papers.arxiv_2607_11449.ratsStepK`. -/
theorem ratsStepK_def (k : ℕ) (z : Fin m → Bool) (i : Fin m) :
    ratsStepK G k z i =
      @ite (Fin m → Bool) (z i = true ∧
          (∀ j : Fin t, 0 < G i j → k ≤ activeTargetCovLevel G (Function.update z i false) j))
        (Classical.propDecidable _) (Function.update z i false) z := rfl
/-- Generalized $k$-coverage sleep-scheduling pass sweeping over `0, ..., m - 1`. -/
@[expose] noncomputable def ratsScheduleK (k : ℕ) (z : Fin m → Bool) : Fin m → Bool :=
  (List.finRange m).foldl (ratsStepK G k) z
theorem ratsScheduleK_def (k : ℕ) (z : Fin m → Bool) :
    ratsScheduleK G k z = (List.finRange m).foldl (ratsStepK G k) z := rfl
private lemma ratsStepK_imp (k : ℕ) (z : Fin m → Bool) (s p : Fin m)
    (hp : ratsStepK G k z s p = true) : z p = true := by
  classical
  dsimp [ratsStepK] at hp; split_ifs at hp
  · by_cases hps : p = s; · subst hps; simp at hp
    · rwa [Function.update_of_ne hps] at hp
  · exact hp
/-- `ratsScheduleK` never increases the number of active sensors. -/
theorem activeSensorCount_ratsScheduleK_le (k : ℕ) (z : Fin m → Bool) :
    activeSensorCount (ratsScheduleK G k z) ≤ activeSensorCount z :=
  activeSensorCount_le_of_imp
    (fun i hi ↦ foldl_bool_imp (ratsStepK G k) (ratsStepK_imp G k) (List.finRange m) z i hi)
/-- A single `ratsStepK` preserves `IsActiveKTargetCovered G _ k` for every `k : ℕ`. -/
theorem ratsStepK_preserves_kCoverage (k : ℕ) {z : Fin m → Bool} (hk : IsActiveKTargetCovered G z k)
    (i : Fin m) : IsActiveKTargetCovered G (ratsStepK G k z i) k := by
  classical
  dsimp [ratsStepK]; split_ifs with hcond
  · intro j; by_cases hpos : 0 < G i j; · exact hcond.2 j hpos
    · have heq : activeTargetCovLevel G (Function.update z i false) j =
          activeTargetCovLevel G z j := Finset.sum_congr rfl fun s _ ↦ by
        by_cases hsi : s = i; · subst hsi; simp [Nat.eq_zero_of_not_pos hpos]
        · dsimp [activeFlag]; rw [Function.update_of_ne hsi]
      rw [heq]; exact hk j
  · exact hk
/-- `ratsScheduleK` preserves `IsActiveKTargetCovered G _ k` for every `k : ℕ`. -/
theorem ratsScheduleK_preserves_kCoverage (k : ℕ) {z : Fin m → Bool}
    (hk : IsActiveKTargetCovered G z k) : IsActiveKTargetCovered G (ratsScheduleK G k z) k := by
  rw [ratsScheduleK_def]
  suffices h : ∀ (l : List (Fin m)) (cur : Fin m → Bool), IsActiveKTargetCovered G cur k →
      IsActiveKTargetCovered G (l.foldl (ratsStepK G k) cur) k from h (List.finRange m) z hk
  intro l cur hcur; induction l generalizing cur with
  | nil => exact hcur
  | cons i rest ih =>
    simp only [List.foldl_cons]; exact ih _ (ratsStepK_preserves_kCoverage G k hcur i)
end
/-- At `k = 1`, for any binary $0/1$ matrix `G`, `ratsScheduleK G 1` equals `ratsSchedule G`. -/
theorem ratsScheduleK_one_eq_ratsSchedule {G : Fin m → Fin t → ℕ}
    (hG : ∀ i j, G i j = 0 ∨ G i j = 1) (z : Fin m → Bool) :
    ratsScheduleK G 1 z = ratsSchedule G z := by
  classical
  have hfn : ratsStepK G 1 = ratsStep G := by
    funext cur i; dsimp [ratsStepK, ratsStep]
    have hiff :
        (∀ j : Fin t, 0 < G i j → 1 ≤ activeTargetCovLevel G (Function.update cur i false) j) ↔
          (∀ j : Fin t, G i j = 1 → ∃ i' : Fin m, i' ≠ i ∧ cur i' = true ∧ G i' j = 1) := by
      refine forall_congr' fun j ↦ ?_
      rw [show (0 < G i j ↔ G i j = 1) by rcases hG i j with h | h <;> simp [h]]
      refine imp_congr_right fun _ ↦ ?_; rw [activeTargetCovLevel_def]; constructor
      · intro _
        obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
          omega : ∑ s : Fin m, activeFlag (Function.update cur i false) s * G s j ≠ 0)
        have hsn : s ≠ i := by intro hsi; subst hsi; simp at hs
        have hcur_s : cur s = true := by
          cases h : cur s <;> simp [Function.update_of_ne hsn, h] at hs ⊢
        exact ⟨s, hsn, hcur_s, by rcases hG s j with h | h <;> simp_all⟩
      · rintro ⟨i', hne', hi'z, hi'G⟩
        have hterm : activeFlag (Function.update cur i false) i' * G i' j = 1 := by
          simp [Function.update_of_ne hne', hi'z, hi'G]
        have hle := Finset.single_le_sum
          (f := fun u ↦ activeFlag (Function.update cur i false) u * G u j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i')
        linarith
    simp [hiff]
  rw [ratsScheduleK_def, ratsSchedule_def, hfn]
/-- `ratsSchedule` preserves exact $1$-target coverage for any binary $0/1$ matrix `G`. -/
theorem ratsSchedule_preserves_oneCoverage {G : Fin m → Fin t → ℕ}
    (hG : ∀ i j, G i j = 0 ∨ G i j = 1) {z : Fin m → Bool} (h1 : IsActiveKTargetCovered G z 1) :
    IsActiveKTargetCovered G (ratsSchedule G z) 1 := by
  rw [← ratsScheduleK_one_eq_ratsSchedule hG]; exact ratsScheduleK_preserves_kCoverage G 1 h1
end RATS
/-- **Source discrepancy witness (`k = 2, m = 2, t = 1`)**: when two active sensors both cover a
single target (`G = fun _ _ ↦ 1`), `ratsSchedule` deactivates the first sensor, dropping coverage
multiplicity from `2` to `1 < 2`, whereas `ratsScheduleK` preserves $2$-target coverage. -/
theorem erratum_rats_kCoverage_counterexample :
    let G : Fin 2 → Fin 1 → ℕ := fun _ _ ↦ 1
    let z₀ : Fin 2 → Bool := fun _ ↦ true
    (∀ i j, G i j = 0 ∨ G i j = 1) ∧ IsActiveKTargetCovered G z₀ 2 ∧
      activeTargetCovLevel G z₀ 0 = 2 ∧ activeTargetCovLevel G (ratsSchedule G z₀) 0 = 1 ∧
      ¬ IsActiveKTargetCovered G (ratsSchedule G z₀) 2 ∧
      IsActiveKTargetCovered G (ratsScheduleK G 2 z₀) 2 := by
  classical
  intro G z₀
  have hinit : IsActiveKTargetCovered G z₀ 2 := fun j ↦ by
    fin_cases j; simp [activeTargetCovLevel, G, z₀]
  have hsched : ratsSchedule G z₀ = Function.update z₀ 0 false := by
    rw [ratsSchedule_def, show (List.finRange 2 : List (Fin 2)) = [0, 1] from rfl,
      List.foldl_cons, List.foldl_cons, List.foldl_nil]
    rw [show ratsStep G z₀ 0 = Function.update z₀ 0 false by
        dsimp [ratsStep]; split_ifs with h; · rfl
        · exfalso; exact h ⟨rfl, fun _ _ ↦ ⟨1, by decide, rfl, rfl⟩⟩,
      show ratsStep G (Function.update z₀ 0 false) 1 = Function.update z₀ 0 false by
        dsimp [ratsStep]; split_ifs with h
        · exfalso; obtain ⟨i', _, _, _⟩ := h.2 0 rfl; fin_cases i' <;> simp_all [z₀]
        · rfl]
  have hlevel_after : activeTargetCovLevel G (ratsSchedule G z₀) 0 = 1 := by
    rw [hsched, activeTargetCovLevel_def, Fin.sum_univ_two]; simp [G, z₀]
  exact ⟨fun _ _ ↦ Or.inr rfl, hinit, by simp [activeTargetCovLevel, G, z₀], hlevel_after,
    fun h ↦ by have h0 := h 0; omega, ratsScheduleK_preserves_kCoverage G 2 hinit⟩

/-! ### 4. Concrete Euclidean Multi-Sensor Witness and RRF Certification -/

section Witness
open EuclideanGeometry

private lemma cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.cos_add]; simp
private lemma sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.sin_add]; simp
private lemma add_smul_unitDir_mem_quarterSector_iff {s : EuclideanSpace ℝ (Fin 2)}
    {r R d φ o : ℝ} (hd : 0 < d) (hrd : r ≤ d) (hdR : d ≤ R)
    (hφ : φ = 0 ∨ φ = Real.pi / 2 ∨ φ = Real.pi ∨ φ = 3 * Real.pi / 2)
    (ho : o = 0 ∨ o = Real.pi / 2 ∨ o = Real.pi ∨ o = 3 * Real.pi / 2) :
    s + d • unitDir φ ∈ annularSector s r R o (Real.pi / 2) ↔ o = φ := by
  have hdist : dist (s + d • unitDir φ) s = d := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le,
      norm_unitDir, mul_one]
  rw [mem_annularSector_iff, hdist, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le,
    norm_unitDir, mul_one, inner_smul_right, inner_unitDir_unitDir,
    show Real.pi / 2 / 2 = Real.pi / 4 by ring, mul_le_mul_iff_right₀ hd]
  simp only [hrd, hdR, true_and]; constructor
  · intro hcos; by_contra hne
    have hcos4 : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    have hle0 : Real.cos (o - φ) ≤ 0 := by
      rw [Real.cos_sub]
      rcases ho with rfl | rfl | rfl | rfl <;> rcases hφ with rfl | rfl | rfl | rfl <;>
        simp [cos_three_pi_div_two, sin_three_pi_div_two] at hne ⊢
    linarith
  · rintro rfl; rw [sub_self, Real.cos_zero]; exact Real.cos_le_one _

/-- Nominal locations of the three planar directional sensors in `EuclideanSpace ℝ (Fin 2)`. -/
def witnessSensors : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPoint 0 0 | 1 => planarPoint 5 0 | 2 => planarPoint 5 3
/-- Annular sector footprint (`r = 1 / 2`, `R = 2`, field of view `π / 2`) of sensor `i`. -/
noncomputable def witnessCov (i : Fin 3) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  annularSector (witnessSensors i) (1 / 2) 2 θ (Real.pi / 2)
/-- Four-point monitoring grid in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessGrid : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {planarPoint 1 0, planarPoint 2 0, planarPoint 5 1, planarPoint 5 (5 / 2)}
/-- Two monitoring targets in `EuclideanSpace ℝ (Fin 2)`: `(0, 1)` and `(5, 1)`. -/
def witnessTargets : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPoint 0 1 | 1 => planarPoint 5 1
/-- Discrete candidate orientations `[0, π / 2, π, 3 * π / 2]`. -/
noncomputable def witnessCands : List ℝ := [0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]
/-- Initial sensor orientations pointing west (`π`). -/
noncomputable def witnessInitOrient : Fin 3 → ℝ := fun _ ↦ Real.pi

private lemma finRange_three : List.finRange 3 = [0, 1, 2] := rfl
private lemma forall_fin_three (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma witness_iff_notMem {p : EuclideanSpace ℝ (Fin 2)} {i : Fin 3} {θ : ℝ} {P : Prop}
    (h : 4 < (p 0 - witnessSensors i 0) ^ 2 + (p 1 - witnessSensors i 1) ^ 2) (hP : ¬P) :
    p ∈ witnessCov i θ ↔ P :=
  ⟨fun hp ↦ absurd hp (fun hmem ↦ by
    have hd2 : dist p (witnessSensors i) ^ 2 ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (mem_annularSector_iff.mp hmem).2.1 2
    rw [dist_sq_eq] at hd2; linarith), fun hp ↦ absurd hp hP⟩
private lemma witness_pos_cov {p : EuclideanSpace ℝ (Fin 2)} {i : Fin 3} {d φ θ : ℝ}
    (hd : 0 < d) (hrd : 1 / 2 ≤ d) (hdR : d ≤ 2) (h0 : p 0 = witnessSensors i 0 + d * Real.cos φ)
    (h1 : p 1 = witnessSensors i 1 + d * Real.sin φ)
    (hφ : φ = 0 ∨ φ = Real.pi / 2 ∨ φ = Real.pi ∨ φ = 3 * Real.pi / 2)
    (hθ : θ ∈ witnessCands) : p ∈ witnessCov i θ ↔ θ = φ := by
  have hp : p = witnessSensors i + d • unitDir φ := by ext k; fin_cases k <;> simp [h0, h1]
  rw [witnessCov, hp]; exact add_smul_unitDir_mem_quarterSector_iff hd hrd hdR hφ
    (by simpa [witnessCands] using hθ)
private lemma witness_grid01_cov {x : ℝ} (hx : x = 1 ∨ x = 2) {i : Fin 3} {θ : ℝ}
    (hθ : θ ∈ witnessCands) : planarPoint x 0 ∈ witnessCov i θ ↔ i = 0 ∧ θ = 0 := by
  fin_cases i <;> dsimp only
  · rcases hx with rfl | rfl
    · rw [witness_pos_cov (d := 1) (φ := 0) (by norm_num) (by norm_num) (by norm_num)
        (by simp [witnessSensors]) (by simp [witnessSensors]) (Or.inl rfl) hθ]; simp
    · rw [witness_pos_cov (d := 2) (φ := 0) (by norm_num) (by norm_num) (by norm_num)
        (by simp [witnessSensors]) (by simp [witnessSensors]) (Or.inl rfl) hθ]; simp
  · exact witness_iff_notMem (by rcases hx with rfl | rfl <;> simp [witnessSensors] <;> norm_num)
      (by simp)
  · exact witness_iff_notMem (by rcases hx with rfl | rfl <;> simp [witnessSensors] <;> norm_num)
      (by simp)
private lemma witness_grid2_cov {i : Fin 3} {θ : ℝ} (hθ : θ ∈ witnessCands) :
    planarPoint 5 1 ∈ witnessCov i θ ↔
      (i = 1 ∧ θ = Real.pi / 2) ∨ (i = 2 ∧ θ = 3 * Real.pi / 2) := by
  fin_cases i <;> dsimp only
  · exact witness_iff_notMem (by simp [witnessSensors]; norm_num) (by simp)
  · rw [witness_pos_cov (d := 1) (φ := Real.pi / 2) (by norm_num) (by norm_num) (by norm_num)
      (by simp [witnessSensors]) (by simp [witnessSensors]) (Or.inr (Or.inl rfl)) hθ]; simp
  · rw [witness_pos_cov (d := 2) (φ := 3 * Real.pi / 2) (by norm_num) (by norm_num) (by norm_num)
      (by simp [witnessSensors, cos_three_pi_div_two])
      (by simp [witnessSensors, sin_three_pi_div_two]; norm_num)
      (Or.inr (Or.inr (Or.inr rfl))) hθ]; simp
private lemma witness_grid3_cov {i : Fin 3} {θ : ℝ} (hθ : θ ∈ witnessCands) :
    planarPoint 5 (5 / 2) ∈ witnessCov i θ ↔ i = 2 ∧ θ = 3 * Real.pi / 2 := by
  fin_cases i <;> dsimp only
  · exact witness_iff_notMem (by simp [witnessSensors]; norm_num) (by simp)
  · exact witness_iff_notMem (by simp [witnessSensors]; norm_num) (by simp)
  · rw [witness_pos_cov (d := 1 / 2) (φ := 3 * Real.pi / 2) (by norm_num) (by norm_num)
      (by norm_num) (by simp [witnessSensors, cos_three_pi_div_two])
      (by simp [witnessSensors, sin_three_pi_div_two]; norm_num)
      (Or.inr (Or.inr (Or.inr rfl))) hθ]; simp
private lemma witness_tgt0_cov {i : Fin 3} {θ : ℝ} (hθ : θ ∈ witnessCands) :
    witnessTargets 0 ∈ witnessCov i θ ↔ i = 0 ∧ θ = Real.pi / 2 := by
  fin_cases i <;> dsimp only
  · rw [witness_pos_cov (d := 1) (φ := Real.pi / 2) (by norm_num) (by norm_num) (by norm_num)
      (by simp [witnessTargets, witnessSensors]) (by simp [witnessTargets, witnessSensors])
      (Or.inr (Or.inl rfl)) hθ]; simp
  · exact witness_iff_notMem (by simp [witnessTargets, witnessSensors]; norm_num) (by simp)
  · exact witness_iff_notMem (by simp [witnessTargets, witnessSensors]; norm_num) (by simp)
private lemma witnessGrid_ne :
    planarPoint 1 0 ≠ planarPoint 2 0 ∧ planarPoint 1 0 ≠ planarPoint 5 1 ∧
    planarPoint 1 0 ≠ planarPoint 5 (5 / 2) ∧ planarPoint 2 0 ≠ planarPoint 5 1 ∧
    planarPoint 2 0 ≠ planarPoint 5 (5 / 2) ∧ planarPoint 5 1 ≠ planarPoint 5 (5 / 2) :=
  ⟨by simp, by simp, by simp, by simp, by simp, fun h ↦ by
    have h1 := congrArg (· 1) h; simp at h1; norm_num at h1⟩
private lemma witness_gridCovObjective_eval {o : Fin 3 → ℝ} (ho : ∀ i : Fin 3, o i ∈ witnessCands) :
    gridCovObjective (fun _ ↦ true) witnessCov o witnessGrid = (if o 0 = 0 then 2 else 0) +
      (if o 1 = Real.pi / 2 ∨ o 2 = 3 * Real.pi / 2 then 1 else 0) +
      (if o 2 = 3 * Real.pi / 2 then 1 else 0) := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := witnessGrid_ne
  rw [gridCovObjective_def, witnessGrid, Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  have hind : ∀ p P, ((∃ i : Fin 3, p ∈ witnessCov i (o i)) ↔ P) →
      gridCovIndicator (fun _ ↦ true) witnessCov o p = if P then 1 else 0 := fun p P h ↦ by
    by_cases hP : P
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hP hn), gridCovIndicator_eq_one_iff]
      simpa using h.mpr hP
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hP), gridCovIndicator_eq_zero_iff]
      simpa using fun hc ↦ hP (h.mp hc)
  rw [hind (planarPoint 1 0) (o 0 = 0) (by simp [witness_grid01_cov (Or.inl rfl) (ho _)]),
    hind (planarPoint 2 0) (o 0 = 0) (by simp [witness_grid01_cov (Or.inr rfl) (ho _)]),
    hind (planarPoint 5 1) (o 1 = Real.pi / 2 ∨ o 2 = 3 * Real.pi / 2)
      (by simp [witness_grid2_cov (ho _), exists_or]),
    hind (planarPoint 5 (5 / 2)) (o 2 = 3 * Real.pi / 2) (by simp [witness_grid3_cov (ho _)])]
  split_ifs <;> omega
private lemma witness_newlyCovered_eval {o : Fin 3 → ℝ} (ho : ∀ s : Fin 3, o s ∈ witnessCands)
    (i : Fin 3) {θ : ℝ} (hθ : θ ∈ witnessCands) :
    newlyCoveredTargetsCount (fun _ ↦ true) witnessCov witnessTargets o i θ = match i with
      | 0 => if θ = Real.pi / 2 then 1 else 0
      | 1 => if θ = Real.pi / 2 ∧ o 2 ≠ 3 * Real.pi / 2 then 1 else 0
      | 2 => if θ = 3 * Real.pi / 2 ∧ o 1 ≠ Real.pi / 2 then 1 else 0 := by
  classical
  have ht1 : witnessTargets 1 = planarPoint 5 1 := rfl
  rw [newlyCoveredTargetsCount, Finset.card_filter, Fin.sum_univ_two]
  simp only [ht1, witness_tgt0_cov hθ, witness_tgt0_cov (ho _),
    witness_grid2_cov hθ, witness_grid2_cov (ho _), forall_fin_three]
  fin_cases i <;> simp
private lemma witness_update_mem {o : Fin 3 → ℝ} (ho : ∀ s : Fin 3, o s ∈ witnessCands)
    (i : Fin 3) {θ : ℝ} (hθ : θ ∈ witnessCands) :
    ∀ s : Fin 3, Function.update o i θ s ∈ witnessCands := fun s ↦ by
  by_cases h : s = i <;> simp [h, hθ, ho s]
private lemma pi_cands_ne :
    (0 : ℝ) ≠ Real.pi / 2 ∧ (0 : ℝ) ≠ Real.pi ∧ (0 : ℝ) ≠ 3 * Real.pi / 2 ∧
    Real.pi / 2 ≠ Real.pi ∧ Real.pi / 2 ≠ 3 * Real.pi / 2 ∧ Real.pi ≠ 3 * Real.pi / 2 := by
  have hpi := Real.pi_pos
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
/-- After `ragcSweep` from `witnessInitOrient`, orientations are `![0, π / 2, 3 * π / 2]` and
all `4` grid points are covered (`gridCovObjective = 4` and `witnessGrid.card = 4`). -/
theorem witness_ragcSweep_eval :
    let o₁ := ragcSweep (fun _ ↦ true) witnessCov witnessInitOrient witnessGrid witnessCands
    o₁ 0 = 0 ∧ o₁ 1 = Real.pi / 2 ∧ o₁ 2 = 3 * Real.pi / 2 ∧ witnessGrid.card = 4 ∧
      gridCovObjective (fun _ ↦ true) witnessCov witnessInitOrient witnessGrid = 0 ∧
      gridCovObjective (fun _ ↦ true) witnessCov o₁ witnessGrid = 4 := by
  classical
  obtain ⟨_, hne02, _, hne12, _, hne23⟩ := pi_cands_ne
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := witnessGrid_ne
  have ⟨hc0, hc1, hc3⟩ : (0 : ℝ) ∈ witnessCands ∧ Real.pi / 2 ∈ witnessCands ∧
      3 * Real.pi / 2 ∈ witnessCands := by simp [witnessCands]
  have hm0 : ∀ s : Fin 3, witnessInitOrient s ∈ witnessCands := by
    simp [witnessInitOrient, witnessCands]
  have hobj (o : Fin 3 → ℝ) (ho : ∀ s, o s ∈ witnessCands) (i : Fin 3) {θ}
      (hθ : θ ∈ witnessCands) := witness_gridCovObjective_eval (witness_update_mem ho i hθ)
  have hs0 : ragcBestAngle (fun _ ↦ true) witnessCov witnessInitOrient witnessGrid witnessCands 0 =
      0 := by
    rw [ragcBestAngle_def]; refine foldl_bestAngle_eq_unique_max _ hc0 ?_ fun β hβ hne ↦ ?_
    · rw [hobj _ hm0 0 (hm0 0), hobj _ hm0 0 hc0]
      simp [witnessInitOrient, hne02.symm, hne12.symm, hne23]
    · rw [hobj _ hm0 0 hβ, hobj _ hm0 0 hc0]; simp [witnessInitOrient, hne, hne12.symm, hne23]
  let c1 := Function.update witnessInitOrient 0 0
  have hm1 : ∀ s : Fin 3, c1 s ∈ witnessCands := witness_update_mem hm0 0 hc0
  have hc1v : c1 0 = 0 ∧ c1 1 = Real.pi ∧ c1 2 = Real.pi := by simp [c1, witnessInitOrient]
  have hs1 : ragcBestAngle (fun _ ↦ true) witnessCov c1 witnessGrid witnessCands 1 =
      Real.pi / 2 := by
    rw [ragcBestAngle_def]; refine foldl_bestAngle_eq_unique_max _ hc1 ?_ fun β hβ hne ↦ ?_
    · rw [hobj c1 hm1 1 (hm1 1), hobj c1 hm1 1 hc1]
      simp [hc1v.1, hc1v.2.1, hc1v.2.2, hne12.symm, hne23]
    · rw [hobj c1 hm1 1 hβ, hobj c1 hm1 1 hc1]; simp [hc1v.1, hc1v.2.2, hne, hne23]
  let c2 := Function.update c1 1 (Real.pi / 2)
  have hm2 : ∀ s : Fin 3, c2 s ∈ witnessCands := witness_update_mem hm1 1 hc1
  have hc2v : c2 0 = 0 ∧ c2 1 = Real.pi / 2 ∧ c2 2 = Real.pi := by simp [c2, hc1v]
  have hs2 : ragcBestAngle (fun _ ↦ true) witnessCov c2 witnessGrid witnessCands 2 =
      3 * Real.pi / 2 := by
    rw [ragcBestAngle_def]; refine foldl_bestAngle_eq_unique_max _ hc3 ?_ fun β hβ hne ↦ ?_
    · rw [hobj c2 hm2 2 (hm2 2), hobj c2 hm2 2 hc3]; simp [hc2v.1, hc2v.2.1, hc2v.2.2, hne23]
    · rw [hobj c2 hm2 2 hβ, hobj c2 hm2 2 hc3]; simp [hc2v.1, hc2v.2.1, hne]
  let o₁ := ragcSweep (fun _ ↦ true) witnessCov witnessInitOrient witnessGrid witnessCands
  have ho1_eq : o₁ = Function.update c2 2 (3 * Real.pi / 2) := by
    dsimp [o₁]; rw [ragcSweep_def, finRange_three, List.foldl_cons, List.foldl_cons,
      List.foldl_cons, List.foldl_nil]; simp only [↓reduceIte]
    rw [show ragcSensorStep (fun _ ↦ true) witnessCov witnessInitOrient witnessGrid witnessCands 0 =
        c1 by simp [ragcSensorStep_def, hs0, c1],
      show ragcSensorStep (fun _ ↦ true) witnessCov c1 witnessGrid witnessCands 1 = c2 by
        simp [ragcSensorStep_def, hs1, c2],
      show ragcSensorStep (fun _ ↦ true) witnessCov c2 witnessGrid witnessCands 2 =
        Function.update c2 2 (3 * Real.pi / 2) by simp [ragcSensorStep_def, hs2]]
  have ho1_v : o₁ 0 = 0 ∧ o₁ 1 = Real.pi / 2 ∧ o₁ 2 = 3 * Real.pi / 2 := by rw [ho1_eq]; simp [hc2v]
  have hinit0 : gridCovObjective (fun _ ↦ true) witnessCov witnessInitOrient witnessGrid = 0 := by
    rw [witness_gridCovObjective_eval hm0]; simp [witnessInitOrient, hne02.symm, hne12.symm, hne23]
  have hobj4 : gridCovObjective (fun _ ↦ true) witnessCov o₁ witnessGrid = 4 := by
    rw [witness_gridCovObjective_eval (ho1_eq ▸ witness_update_mem hm2 2 hc3)]; simp [ho1_v]
  exact ⟨ho1_v.1, ho1_v.2.1, ho1_v.2.2,
    by simp [witnessGrid, Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23],
    hinit0, hobj4⟩
/-- **Concrete Euclidean multi-sensor end-to-end witness**: on `witnessSensors` (`3` sensors in
`EuclideanSpace ℝ (Fin 2)` with `annularSector` footprints), `witnessGrid` (`4` grid points),
`witnessTargets` (`2` targets), and `witnessCands = [0, π / 2, π, 3 * π / 2]`, running
`ragcSweep -> ratcSweep -> ratsSchedule` strictly increases grid coverage (`0 < 4`), strictly
increases target coverage (`1 < 2`), preserves $1$-target coverage, and strictly reduces active
sensors (`activeSensorCount = 2 < 3`). -/
theorem witness_pipeline_preserves_oneCoverage_and_reduces_active :
    let o₁ := ragcSweep (fun _ ↦ true) witnessCov witnessInitOrient witnessGrid witnessCands
    let o₂ := ratcSweep (fun _ ↦ true) witnessCov witnessTargets o₁ witnessCands
    let z := ratsSchedule (targetCovMatrix witnessCov witnessTargets o₂) (fun _ ↦ true)
    gridCovObjective (fun _ ↦ true) witnessCov witnessInitOrient witnessGrid <
        gridCovObjective (fun _ ↦ true) witnessCov o₁ witnessGrid ∧
      coveredTargetsCount (fun _ ↦ true) witnessCov witnessTargets o₁ <
        coveredTargetsCount (fun _ ↦ true) witnessCov witnessTargets o₂ ∧
      IsKTargetCovered (targetCovMatrix witnessCov witnessTargets o₂) 1 ∧
      IsActiveKTargetCovered (targetCovMatrix witnessCov witnessTargets o₂) z 1 ∧
      activeSensorCount z = 2 ∧ activeSensorCount z < 3 := by
  classical
  obtain ⟨hne01, _, _, _, _, _⟩ := pi_cands_ne
  obtain ⟨ho1_0, ho1_1, ho1_2, _, hobj0, hobj4⟩ := witness_ragcSweep_eval
  have hc1 : Real.pi / 2 ∈ witnessCands := by simp [witnessCands]
  set o₁ := ragcSweep (fun _ ↦ true) witnessCov witnessInitOrient witnessGrid witnessCands
  have hm1 : ∀ s : Fin 3, o₁ s ∈ witnessCands := fun s ↦ by
    fin_cases s <;> simp [ho1_0, ho1_1, ho1_2, witnessCands]
  have htgt : ∀ {o : Fin 3 → ℝ}, (∀ s : Fin 3, o s ∈ witnessCands) →
      coveredTargetsCount (fun _ ↦ true) witnessCov witnessTargets o =
        (if o 0 = Real.pi / 2 then 1 else 0) +
        (if o 1 = Real.pi / 2 ∨ o 2 = 3 * Real.pi / 2 then 1 else 0) := by
    intro o ho; have ht1 : witnessTargets 1 = planarPoint 5 1 := rfl
    rw [coveredTargetsCount, Finset.card_filter, Fin.sum_univ_two]
    simp [ht1, witness_tgt0_cov (ho _), witness_grid2_cov (ho _), exists_or]
  have hcov1 : coveredTargetsCount (fun _ ↦ true) witnessCov witnessTargets o₁ = 1 := by
    rw [htgt hm1]; simp [ho1_0, ho1_1, ho1_2, hne01]
  have hs0 : ratcBestAngle (fun _ ↦ true) witnessCov witnessTargets o₁ witnessCands 0 =
      Real.pi / 2 := by
    rw [ratcBestAngle_def]; refine foldl_bestAngle_eq_unique_max _ hc1 ?_ fun β hβ hne ↦ ?_
    · rw [ho1_0, witness_newlyCovered_eval hm1 0 (by simp [witnessCands]),
        witness_newlyCovered_eval hm1 0 hc1]; simp [hne01]
    · rw [witness_newlyCovered_eval hm1 0 hβ, witness_newlyCovered_eval hm1 0 hc1]; simp [hne]
  let c1 := Function.update o₁ 0 (Real.pi / 2)
  have hmc1 : ∀ s : Fin 3, c1 s ∈ witnessCands := witness_update_mem hm1 0 hc1
  have hc1v : c1 0 = Real.pi / 2 ∧ c1 1 = Real.pi / 2 ∧ c1 2 = 3 * Real.pi / 2 := by
    simp [c1, ho1_1, ho1_2]
  have hs1 : ratcBestAngle (fun _ ↦ true) witnessCov witnessTargets c1 witnessCands 1 =
      Real.pi / 2 := by
    rw [ratcBestAngle_def, ← hc1v.2.1]; refine foldl_bestAngle_eq_init _ fun β hβ ↦ ?_
    rw [witness_newlyCovered_eval hmc1 1 hβ]; simp [hc1v.2.2]
  have hs2 : ratcBestAngle (fun _ ↦ true) witnessCov witnessTargets c1 witnessCands 2 =
      3 * Real.pi / 2 := by
    rw [ratcBestAngle_def, ← hc1v.2.2]; refine foldl_bestAngle_eq_init _ fun β hβ ↦ ?_
    rw [witness_newlyCovered_eval hmc1 2 hβ]; simp [hc1v.2.1]
  set o₂ := ratcSweep (fun _ ↦ true) witnessCov witnessTargets o₁ witnessCands
  have ho2_eq : o₂ = c1 := by
    dsimp [o₂]; rw [ratcSweep_def, finRange_three, List.foldl_cons, List.foldl_cons,
      List.foldl_cons, List.foldl_nil]; simp only [↓reduceIte]
    rw [show ratcSensorStep (fun _ ↦ true) witnessCov witnessTargets o₁ witnessCands 0 = c1 by
        simp [ratcSensorStep_def, hs0, c1],
      show ratcSensorStep (fun _ ↦ true) witnessCov witnessTargets c1 witnessCands 1 = c1 by
        rw [ratcSensorStep_def, hs1, Function.update_eq_self_iff.mpr hc1v.2.1.symm],
      show ratcSensorStep (fun _ ↦ true) witnessCov witnessTargets c1 witnessCands 2 = c1 by
        rw [ratcSensorStep_def, hs2, Function.update_eq_self_iff.mpr hc1v.2.2.symm]]
  have ho2_v : o₂ 0 = Real.pi / 2 ∧ o₂ 1 = Real.pi / 2 ∧ o₂ 2 = 3 * Real.pi / 2 := ho2_eq ▸ hc1v
  have hm2 : ∀ s : Fin 3, o₂ s ∈ witnessCands := ho2_eq ▸ hmc1
  have hcov2 : coveredTargetsCount (fun _ ↦ true) witnessCov witnessTargets o₂ = 2 := by
    rw [htgt hm2]; simp [ho2_v]
  have hone : IsKTargetCovered (targetCovMatrix witnessCov witnessTargets o₂) 1 :=
    (isKTargetCovered_one_iff_coveredTargetsCount_eq witnessCov witnessTargets o₂).mpr hcov2
  set G := targetCovMatrix witnessCov witnessTargets o₂
  have hG00 : G 0 0 = 1 :=
    targetCovMatrix_eq_one_iff.mpr ((witness_tgt0_cov (hm2 0)).mpr ⟨rfl, ho2_v.1⟩)
  have hG10 : G 1 0 = 0 := targetCovMatrix_eq_zero_iff.mpr (fun h ↦ by
    have := (witness_tgt0_cov (hm2 1)).mp h; exact absurd this.1 (by decide))
  have hG20 : G 2 0 = 0 := targetCovMatrix_eq_zero_iff.mpr (fun h ↦ by
    have := (witness_tgt0_cov (hm2 2)).mp h; exact absurd this.1 (by decide))
  have hG21 : G 2 1 = 1 :=
    targetCovMatrix_eq_one_iff.mpr ((witness_grid2_cov (hm2 2)).mpr (Or.inr ⟨rfl, ho2_v.2.2⟩))
  set z := ratsSchedule G (fun _ ↦ true)
  have hz_eq : z = Function.update (fun _ : Fin 3 ↦ true) 1 false := by
    dsimp [z]; rw [ratsSchedule_def, finRange_three, List.foldl_cons, List.foldl_cons,
      List.foldl_cons, List.foldl_nil]
    rw [show ratsStep G (fun _ ↦ true) 0 = fun _ ↦ true by
        dsimp [ratsStep]; split_ifs with h
        · exfalso; obtain ⟨i', _, _, _⟩ := h.2 0 hG00; fin_cases i' <;> simp_all
        · rfl,
      show ratsStep G (fun _ ↦ true) 1 = Function.update (fun _ ↦ true) 1 false by
        dsimp [ratsStep]; split_ifs with h
        · rfl
        · exfalso; refine h ⟨rfl, fun j hj ↦ ?_⟩; fin_cases j <;> dsimp only at hj
          · exact absurd (hj.symm.trans hG10) (by decide)
          · exact ⟨2, by decide, rfl, hG21⟩,
      show ratsStep G (Function.update (fun _ ↦ true) 1 false) 2 =
          Function.update (fun _ ↦ true) 1 false by
        dsimp [ratsStep]; split_ifs with h
        · exfalso; obtain ⟨i', _, _, _⟩ := h.2 1 hG21
          have hG01 : G 0 1 = 0 := targetCovMatrix_eq_zero_iff.mpr (fun h' ↦ by
            rcases (witness_grid2_cov (hm2 0)).mp h' with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
              exact absurd h0 (by decide))
          fin_cases i' <;> simp_all
        · rfl]
  have hz_act : activeSensorCount z = 2 := by
    rw [hz_eq, activeSensorCount_def, Fin.sum_univ_three]; simp
  refine ⟨lt_of_eq_of_lt hobj0 (by rw [hobj4]; decide), lt_of_eq_of_lt hcov1 ?_, hone,
    ratsSchedule_preserves_oneCoverage (targetCovMatrix_zero_or_one witnessCov witnessTargets o₂)
      ((isActiveKTargetCovered_const_true_iff G 1).mpr hone), hz_act, ?_⟩
  · change 1 < coveredTargetsCount (fun _ ↦ true) witnessCov witnessTargets o₂; rw [hcov2]; decide
  · change activeSensorCount z < 3; rw [hz_act]; decide
/-- **Inactive-sensor filtering witness**: when `active = ![false, true]` (sensor `0` inactive,
sensor `1` active), sensor `0` is ignored by `gridCovIndicator`, `coveredTargetsCount`, and
`newlyCoveredTargetsCount`, and its orientation is preserved by `ragcSweep` and `ratcSweep`. -/
theorem inactive_sensor_filtered_witness :
    let active : Fin 2 → Bool := ![false, true]
    let p : EuclideanSpace ℝ (Fin 2) := planarPoint 0 0
    let cov : Fin 2 → ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun i θ ↦ if i = 0 then Set.univ else if θ = 1 then {p} else ∅
    let targets : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ p
    let o : Fin 2 → ℝ := ![0, 0]
    gridCovIndicator active cov o p = 0 ∧
      coveredTargetsCount active cov targets o = 0 ∧
      newlyCoveredTargetsCount active cov targets o 1 1 = 1 ∧
      ragcSweep active cov o {p} [0, 1] 0 = 0 ∧
      ratcSweep active cov targets o [0, 1] 0 = 0 ∧
      ratcSweep active cov targets o [0, 1] 1 = 1 := by
  classical
  dsimp only
  have hg : gridCovIndicator ![false, true]
      (fun i θ ↦ if i = 0 then Set.univ else if θ = 1 then {planarPoint 0 0} else ∅)
      ![0, 0] (planarPoint 0 0) = 0 := by
    rw [gridCovIndicator_eq_zero_iff]; rintro ⟨i, ha, hc⟩; fin_cases i <;> simp at ha hc
  have hc : coveredTargetsCount ![false, true]
      (fun i θ ↦ if i = 0 then Set.univ else if θ = 1 then {planarPoint 0 0} else ∅)
      (fun _ : Fin 1 ↦ planarPoint 0 0) ![0, 0] = 0 := by
    rw [coveredTargetsCount_def, Finset.card_filter, Fin.sum_univ_one]
    simp only [ite_eq_right_iff, one_ne_zero]
    rintro ⟨i, ha, hc⟩; fin_cases i <;> simp at ha hc
  have hn : newlyCoveredTargetsCount ![false, true]
      (fun i θ ↦ if i = 0 then Set.univ else if θ = 1 then {planarPoint 0 0} else ∅)
      (fun _ : Fin 1 ↦ planarPoint 0 0) ![0, 0] 1 1 = 1 := by
    rw [newlyCoveredTargetsCount_def, Finset.card_filter, Fin.sum_univ_one]; simp
  have hr1 : ragcSweep ![false, true]
      (fun i θ ↦ if i = 0 then Set.univ else if θ = 1 then {planarPoint 0 0} else ∅)
      ![0, 0] {planarPoint 0 0} [0, 1] 0 = 0 :=
    ragcSweep_inactive_eq _ _ _ _ _ (by decide)
  have hr2 : ratcSweep ![false, true]
      (fun i θ ↦ if i = 0 then Set.univ else if θ = 1 then {planarPoint 0 0} else ∅)
      (fun _ : Fin 1 ↦ planarPoint 0 0) ![0, 0] [0, 1] 0 = 0 :=
    ratcSweep_inactive_eq _ _ _ _ _ (by decide)
  have hr3 : ratcSweep ![false, true]
      (fun i θ ↦ if i = 0 then Set.univ else if θ = 1 then {planarPoint 0 0} else ∅)
      (fun _ : Fin 1 ↦ planarPoint 0 0) ![0, 0] [0, 1] 1 = 1 := by
    rw [ratcSweep_def, show (List.finRange 2 : List (Fin 2)) = [0, 1] from rfl,
      List.foldl_cons, List.foldl_cons, List.foldl_nil]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte,
      ratcSensorStep_def, Function.update_self, ratcBestAngle_def, List.foldl_cons, List.foldl_nil]
    have h0 : newlyCoveredTargetsCount ![false, true]
        (fun i θ ↦ if i = 0 then Set.univ else if θ = 1 then {planarPoint 0 0} else ∅)
        (fun _ : Fin 1 ↦ planarPoint 0 0) ![0, 0] 1 0 = 0 := by
      rw [newlyCoveredTargetsCount_def, Finset.card_filter, Fin.sum_univ_one]; simp
    simp [h0, hn]
  exact ⟨hg, hc, hn, hr1, hr2, hr3⟩
/-- ROI linear constraint matrix for RRF certification of the three witness sensors. -/
def witnessRoiA : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPoint (-1) 0 | 1 => planarPoint 1 0 | 2 => planarPoint 0 (-1) | 3 => planarPoint 0 1
/-- ROI linear constraint right-hand sides for the box `-1 ≤ x ≤ 6`, `-1 ≤ y ≤ 4`. -/
def witnessRoiB : Fin 4 → ℝ
  | 0 => 1 | 1 => 6 | 2 => 1 | 3 => 4
private lemma fin2_inner_planar (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
private lemma fin2_norm_sq_planar (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_planar]; ring
/-- All three witness sensor locations lie in the robust counterpart of `(witnessRoiA, witnessRoiB)`
under the Euclidean product closed ball at perturbation radius `1 / 8`, certifying
`1 / 8 ≤ radiusRobustFeas witnessRoiA witnessRoiB`. -/
theorem witness_rrf_feasible_margin :
    (∀ i : Fin 3, witnessSensors i ∈
      LinearProgramming.robustCounterpartFeasible witnessRoiA witnessRoiB
        (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin 2))) (1 / 8)) ∧
      1 / 8 ≤ LinearProgramming.radiusRobustFeas witnessRoiA witnessRoiB
        (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin 2))) := by
  have hmem : ∀ i : Fin 3, witnessSensors i ∈
      LinearProgramming.robustCounterpartFeasible witnessRoiA witnessRoiB
        (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin 2))) (1 / 8) := by
    intro i
    rw [LinearProgramming.mem_robustCounterpartFeasible_eucProdClosedBall_iff (by norm_num)]
    intro k; rw [fin2_inner_planar, fin2_norm_sq_planar]
    have hle : (1 / 8 : ℝ) * Real.sqrt (witnessSensors i 0 ^ 2 + witnessSensors i 1 ^ 2 + 1) ≤
        3 / 4 := by
      have hdot : witnessSensors i 0 ^ 2 + witnessSensors i 1 ^ 2 + 1 ≤ 6 ^ 2 := by
        fin_cases i <;> simp [witnessSensors] <;> norm_num
      linarith [(Real.sqrt_le_sqrt hdot).trans_eq (Real.sqrt_sq (by norm_num))]
    have hbnd : witnessRoiA k 0 * witnessSensors i 0 + witnessRoiA k 1 * witnessSensors i 1 +
        3 / 4 ≤ witnessRoiB k := by
      fin_cases i <;> fin_cases k <;> simp [witnessSensors, witnessRoiA, witnessRoiB] <;> norm_num
    linarith
  refine ⟨hmem, ?_⟩; rw [LinearProgramming.radiusRobustFeas_def]
  have hS_bdd : BddAbove {α : ℝ | 0 ≤ α ∧
      (LinearProgramming.robustCounterpartFeasible witnessRoiA witnessRoiB
        (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin 2))) α).Nonempty} := by
    refine ⟨7 / 2, fun α ⟨hα, x, hx⟩ ↦ ?_⟩
    rw [LinearProgramming.mem_robustCounterpartFeasible_eucProdClosedBall_iff hα] at hx
    have h0 := hx 0; have h1 := hx 1; rw [fin2_inner_planar, fin2_norm_sq_planar] at h0 h1
    simp only [witnessRoiA, witnessRoiB, planarPoint_apply_zero, planarPoint_apply_one, zero_mul,
      add_zero, neg_mul, one_mul] at h0 h1
    have hsq1 : 1 ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + 1) := (Real.sqrt_sq zero_le_one).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]))
    nlinarith
  exact le_csSup hS_bdd ⟨by norm_num, witnessSensors 0, hmem 0⟩
end Witness
end Papers.arxiv_2607_11449
