module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Directional Coverage Certificate

This module formalizes the directional coverage certificate $C_{\mathrm{dir}}$ from Section 4.1
of `main.tex` (`arXiv:2605.09545`): normalized displacement vectors
`unitDisplacement`, pairwise separation `IsSeparatedSet`, deterministic greedy separated selection
`greedySeparatedList`, maximum separated subset cardinality `maxSeparatedCount`, angular and chord
separation predicates `angleSep` and `chordSep`, multi-resolution coverage ratio
`directionalCoverage`, and the composed trajectory coverage `trajectoryDirectionalCoverage`.

## Main declarations

* `Papers.arxiv_2605_09545.unitDisplacement`,
  `Papers.arxiv_2605_09545.unitDisplacement_def`,
  `Papers.arxiv_2605_09545.unitDisplacement_apply`,
  `Papers.arxiv_2605_09545.unitDisplacement_self`,
  `Papers.arxiv_2605_09545.unitDisplacement_eq_zero_of_eq`,
  `Papers.arxiv_2605_09545.norm_unitDisplacement_eq`,
  `Papers.arxiv_2605_09545.norm_unitDisplacement_lt_one`
* `Papers.arxiv_2605_09545.IsSeparatedSet`, `Papers.arxiv_2605_09545.IsSeparatedSet_def`,
  `Papers.arxiv_2605_09545.IsSeparatedSet_iff`,
  `Papers.arxiv_2605_09545.isSeparatedSet_empty`,
  `Papers.arxiv_2605_09545.isSeparatedSet_singleton`,
  `Papers.arxiv_2605_09545.IsSeparatedSet.subset`
* `Papers.arxiv_2605_09545.greedySeparatedList`,
  `Papers.arxiv_2605_09545.greedySeparatedList_def`,
  `Papers.arxiv_2605_09545.greedySeparatedList_nil`,
  `Papers.arxiv_2605_09545.greedySeparatedList_nodup`,
  `Papers.arxiv_2605_09545.greedySeparatedList_subset`,
  `Papers.arxiv_2605_09545.greedySeparatedList_pairwise`,
  `Papers.arxiv_2605_09545.greedySeparatedList_isSeparated`
* `Papers.arxiv_2605_09545.maxSeparatedCount`,
  `Papers.arxiv_2605_09545.maxSeparatedCount_def`,
  `Papers.arxiv_2605_09545.card_le_maxSeparatedCount`,
  `Papers.arxiv_2605_09545.maxSeparatedCount_le_card`,
  `Papers.arxiv_2605_09545.exists_isSeparatedSet_card_eq_maxSeparatedCount`,
  `Papers.arxiv_2605_09545.greedySeparatedList_length_le_maxSeparatedCount`
* `Papers.arxiv_2605_09545.angleSep`, `Papers.arxiv_2605_09545.angleSep_def`,
  `Papers.arxiv_2605_09545.angleSep_iff`, `Papers.arxiv_2605_09545.angleSep.symm`,
  `Papers.arxiv_2605_09545.not_angleSep_self`
* `Papers.arxiv_2605_09545.chordSep`, `Papers.arxiv_2605_09545.chordSep_def`,
  `Papers.arxiv_2605_09545.chordSep_iff`, `Papers.arxiv_2605_09545.chordSep.symm`,
  `Papers.arxiv_2605_09545.not_chordSep_self`
* `Papers.arxiv_2605_09545.directionalCoverage`,
  `Papers.arxiv_2605_09545.directionalCoverage_def`,
  `Papers.arxiv_2605_09545.directionalCoverage_nonneg`,
  `Papers.arxiv_2605_09545.directionalCoverage_pos`,
  `Papers.arxiv_2605_09545.directionalCoverage_le_of_mem`,
  `Papers.arxiv_2605_09545.le_directionalCoverage_iff`
* `Papers.arxiv_2605_09545.displacementList`,
  `Papers.arxiv_2605_09545.nonzeroDisplacementList`,
  `Papers.arxiv_2605_09545.greedyDirectionalCount`,
  `Papers.arxiv_2605_09545.greedyDirectionalCount_const_eq_zero`,
  `Papers.arxiv_2605_09545.greedyDirectionalCount_leading_zero_witness`,
  `Papers.arxiv_2605_09545.trajectoryDirectionalCoverage`,
  `Papers.arxiv_2605_09545.trajectoryDirectionalCoverage_nonneg`,
  `Papers.arxiv_2605_09545.trajectoryDirectionalCoverage_le_maxSeparatedCount_nonzero_div`,
  `Papers.arxiv_2605_09545.trajectoryDirectionalCoverage_le_maxSeparatedCount_div`

## Source correspondence

* `main.tex`, Section 4.1 ("Directional coverage", lines 166–179): Equations (8)–(9).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset

section DirectionalCoverage

/-- Normalized displacement vector `(‖xNext - x‖ + eps)⁻¹ • (xNext - x)` between consecutive
states `x` and `xNext` in `EuclideanSpace ℝ (Fin nx)`. -/
def unitDisplacement {nx : ℕ} (eps : ℝ) (x xNext : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nx) :=
  (‖xNext - x‖ + eps)⁻¹ • (xNext - x)

/-- Definitional unfolding of `unitDisplacement`. -/
lemma unitDisplacement_def {nx : ℕ} (eps : ℝ) (x xNext : EuclideanSpace ℝ (Fin nx)) :
    unitDisplacement eps x xNext = (‖xNext - x‖ + eps)⁻¹ • (xNext - x) := by rfl

@[simp, grind =]
lemma unitDisplacement_apply {nx : ℕ} (eps : ℝ) (x xNext : EuclideanSpace ℝ (Fin nx))
    (i : Fin nx) :
    unitDisplacement eps x xNext i = (‖xNext - x‖ + eps)⁻¹ * (xNext i - x i) := by
  rw [unitDisplacement_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

@[simp, grind =]
lemma unitDisplacement_self {nx : ℕ} (eps : ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    unitDisplacement eps x x = 0 := by
  rw [unitDisplacement_def, sub_self, smul_zero]

/-- Equal endpoints produce a zero `unitDisplacement` vector. -/
theorem unitDisplacement_eq_zero_of_eq {nx : ℕ} (eps : ℝ) {x xNext : EuclideanSpace ℝ (Fin nx)}
    (h : x = xNext) : unitDisplacement eps x xNext = 0 := by
  subst h
  exact unitDisplacement_self eps x

/-- Exact Euclidean norm formula `‖xNext - x‖ / (‖xNext - x‖ + eps)` when `0 ≤ eps`. -/
theorem norm_unitDisplacement_eq {nx : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (x xNext : EuclideanSpace ℝ (Fin nx)) :
    ‖unitDisplacement eps x xNext‖ = ‖xNext - x‖ / (‖xNext - x‖ + eps) := by
  have hden : 0 ≤ ‖xNext - x‖ + eps := add_nonneg (norm_nonneg _) heps
  rw [unitDisplacement_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hden),
    div_eq_inv_mul]

/-- For `0 < eps`, `unitDisplacement eps x xNext` has norm strictly less than `1`. -/
theorem norm_unitDisplacement_lt_one {nx : ℕ} {eps : ℝ} (heps : 0 < eps)
    (x xNext : EuclideanSpace ℝ (Fin nx)) :
    ‖unitDisplacement eps x xNext‖ < 1 := by
  have hden : 0 < ‖xNext - x‖ + eps := add_pos_of_nonneg_of_pos (norm_nonneg _) heps
  rw [norm_unitDisplacement_eq heps.le, div_lt_one hden]
  linarith

/-- Predicate stating that every pair of distinct elements in `S : Finset α` satisfies `sep`. -/
def IsSeparatedSet {α : Type*} (sep : α → α → Prop) (S : Finset α) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → sep u v

/-- Definitional unfolding of `IsSeparatedSet`. -/
lemma IsSeparatedSet_def {α : Type*} (sep : α → α → Prop) (S : Finset α) :
    IsSeparatedSet sep S = ∀ u ∈ S, ∀ v ∈ S, u ≠ v → sep u v := by rfl

@[simp, grind =]
lemma IsSeparatedSet_iff {α : Type*} (sep : α → α → Prop) (S : Finset α) :
    IsSeparatedSet sep S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → sep u v := by rfl

/-- The empty set is vacuously `sep`-separated. -/
lemma isSeparatedSet_empty {α : Type*} (sep : α → α → Prop) : IsSeparatedSet sep ∅ := by
  intro u hu
  simp at hu

/-- Every singleton finset is vacuously `sep`-separated. -/
lemma isSeparatedSet_singleton {α : Type*} (sep : α → α → Prop) (a : α) :
    IsSeparatedSet sep {a} := by
  intro u hu v hv huv
  simp only [Finset.mem_singleton] at hu hv
  exact (huv (hu.trans hv.symm)).elim

/-- Downward closure of `IsSeparatedSet` under subset inclusion. -/
lemma IsSeparatedSet.subset {α : Type*} {sep : α → α → Prop} {S T : Finset α}
    (hT : IsSeparatedSet sep T) (hST : S ⊆ T) : IsSeparatedSet sep S :=
  fun u hu v hv huv ↦ hT u (hST hu) v (hST hv) huv

/-- Deterministic greedy scan over `xs : List α` appending `x` whenever it is distinct from and
mutually `sep`-separated from all previously accepted elements. -/
def greedySeparatedList {α : Type*} (sep : α → α → Prop) [DecidableRel sep] (xs : List α) :
    List α :=
  let _ : DecidableEq α := Classical.decEq α
  xs.foldl (fun acc x ↦ if ∀ y ∈ acc, sep y x ∧ sep x y ∧ y ≠ x then acc ++ [x] else acc) []

/-- Definitional unfolding of `greedySeparatedList`. -/
lemma greedySeparatedList_def {α : Type*} (sep : α → α → Prop) [DecidableRel sep]
    (xs : List α) :
    greedySeparatedList sep xs =
      let _ : DecidableEq α := Classical.decEq α
      xs.foldl
        (fun acc x ↦ if ∀ y ∈ acc, sep y x ∧ sep x y ∧ y ≠ x then acc ++ [x] else acc) [] :=
  by rfl

@[simp, grind =]
lemma greedySeparatedList_nil {α : Type*} (sep : α → α → Prop) [DecidableRel sep] :
    greedySeparatedList sep [] = [] := by rfl

private lemma foldl_greedySeparated_pairwise {α : Type*} (sep : α → α → Prop)
    [DecidableRel sep] [DecidableEq α] (xs acc : List α)
    (hacc : acc.Pairwise (fun u v ↦ sep u v ∧ sep v u ∧ u ≠ v)) :
    (xs.foldl
      (fun acc x ↦ if ∀ y ∈ acc, sep y x ∧ sep x y ∧ y ≠ x then acc ++ [x] else acc)
      acc).Pairwise (fun u v ↦ sep u v ∧ sep v u ∧ u ≠ v) := by
  induction xs generalizing acc with
  | nil => simpa using hacc
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    split_ifs with h
    · rw [List.pairwise_append]
      exact ⟨hacc, List.pairwise_singleton _ _, fun y hy z hz ↦ by
        rw [List.mem_singleton] at hz
        subst hz
        exact h y hy⟩
    · exact hacc

private lemma foldl_greedySeparated_subset {α : Type*} (sep : α → α → Prop)
    [DecidableRel sep] [DecidableEq α] (xs acc : List α) :
    ∀ z ∈ xs.foldl
      (fun acc x ↦ if ∀ y ∈ acc, sep y x ∧ sep x y ∧ y ≠ x then acc ++ [x] else acc) acc,
      z ∈ acc ∨ z ∈ xs := by
  induction xs generalizing acc with
  | nil =>
    intro z hz
    exact Or.inl hz
  | cons x xs ih =>
    intro z hz
    rw [List.foldl_cons] at hz
    rcases ih _ z hz with hstep | htail
    · split_ifs at hstep
      · rcases List.mem_append.mp hstep with hacc | hsingle
        · exact Or.inl hacc
        · rw [List.mem_singleton] at hsingle
          exact Or.inr (hsingle ▸ List.mem_cons_self)
      · exact Or.inl hstep
    · exact Or.inr (List.mem_cons_of_mem x htail)

/-- Ordered pairwise mutual separation and distinctness along `greedySeparatedList sep xs`. -/
theorem greedySeparatedList_pairwise {α : Type*} (sep : α → α → Prop) [DecidableRel sep]
    (xs : List α) :
    (greedySeparatedList sep xs).Pairwise (fun u v ↦ sep u v ∧ sep v u ∧ u ≠ v) :=
  @foldl_greedySeparated_pairwise _ sep _ (Classical.decEq α) xs [] List.Pairwise.nil

/-- `greedySeparatedList sep xs` contains no duplicate elements. -/
theorem greedySeparatedList_nodup {α : Type*} (sep : α → α → Prop) [DecidableRel sep]
    (xs : List α) : (greedySeparatedList sep xs).Nodup :=
  (greedySeparatedList_pairwise sep xs).imp (fun h ↦ h.2.2)

/-- Every element returned by `greedySeparatedList sep xs` belongs to `xs`. -/
theorem greedySeparatedList_subset {α : Type*} (sep : α → α → Prop) [DecidableRel sep]
    (xs : List α) : ∀ x ∈ greedySeparatedList sep xs, x ∈ xs := by
  intro x hx
  rcases @foldl_greedySeparated_subset _ sep _ (Classical.decEq α) xs [] x hx with hnil | hmem
  · simp at hnil
  · exact hmem

private lemma isSeparatedSet_of_pairwise_symm {α : Type*} [DecidableEq α]
    {sep : α → α → Prop} {L : List α}
    (hP : L.Pairwise (fun u v ↦ sep u v ∧ sep v u ∧ u ≠ v)) :
    IsSeparatedSet sep L.toFinset := by
  induction L with
  | nil =>
    simp only [List.toFinset_nil]
    exact isSeparatedSet_empty sep
  | cons a t ih =>
    rw [List.pairwise_cons] at hP
    intro u hu v hv huv
    rw [List.mem_toFinset, List.mem_cons] at hu hv
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact (huv rfl).elim
      · exact (hP.1 v hv).1
    · rcases hv with rfl | hv
      · exact (hP.1 u hu).2.1
      · exact ih hP.2 u (List.mem_toFinset.mpr hu) v (List.mem_toFinset.mpr hv) huv

/-- The elements produced by `greedySeparatedList sep xs` form a separated set for `sep`. -/
theorem greedySeparatedList_isSeparated {α : Type*} [DecidableEq α]
    (sep : α → α → Prop) [DecidableRel sep] (xs : List α) :
    IsSeparatedSet sep (greedySeparatedList sep xs).toFinset :=
  isSeparatedSet_of_pairwise_symm (greedySeparatedList_pairwise sep xs)

/-- Maximum cardinality among `sep`-separated subsets of `dirs : Finset α`. -/
def maxSeparatedCount {α : Type*} (sep : α → α → Prop) (dirs : Finset α) : ℕ :=
  let _ : DecidablePred (IsSeparatedSet sep) := Classical.decPred _
  (dirs.powerset.filter (IsSeparatedSet sep)).sup Finset.card

/-- Definitional unfolding of `maxSeparatedCount`. -/
lemma maxSeparatedCount_def {α : Type*} (sep : α → α → Prop) (dirs : Finset α) :
    maxSeparatedCount sep dirs =
      let _ : DecidablePred (IsSeparatedSet sep) := Classical.decPred _
      (dirs.powerset.filter (IsSeparatedSet sep)).sup Finset.card := by rfl

/-- Every `sep`-separated subset `S ⊆ dirs` has cardinality at most `maxSeparatedCount sep dirs`. -/
theorem card_le_maxSeparatedCount {α : Type*} {sep : α → α → Prop} {dirs S : Finset α}
    (hS_sub : S ⊆ dirs) (hS_sep : IsSeparatedSet sep S) :
    S.card ≤ maxSeparatedCount sep dirs := by
  classical
  rw [maxSeparatedCount_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, hS_sep⟩)

/-- `maxSeparatedCount sep dirs` never exceeds `dirs.card`. -/
theorem maxSeparatedCount_le_card {α : Type*} (sep : α → α → Prop) (dirs : Finset α) :
    maxSeparatedCount sep dirs ≤ dirs.card := by
  classical
  rw [maxSeparatedCount_def]
  refine Finset.sup_le fun S hS ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact Finset.card_le_card hS.1

/-- Some `sep`-separated subset `S ⊆ dirs` attains `maxSeparatedCount sep dirs`. -/
theorem exists_isSeparatedSet_card_eq_maxSeparatedCount {α : Type*} (sep : α → α → Prop)
    (dirs : Finset α) :
    ∃ S ⊆ dirs, IsSeparatedSet sep S ∧ S.card = maxSeparatedCount sep dirs := by
  classical
  let F := dirs.powerset.filter (IsSeparatedSet sep)
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isSeparatedSet_empty sep⟩⟩
  obtain ⟨S, hSF, hSmax⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hSF
  refine ⟨S, hSF.1, hSF.2, ?_⟩
  rw [maxSeparatedCount_def]
  exact hSmax.symm

/-- Monotonicity of `maxSeparatedCount` in the candidate direction set. -/
theorem maxSeparatedCount_mono {α : Type*} (sep : α → α → Prop) {dirs₁ dirs₂ : Finset α}
    (hsub : dirs₁ ⊆ dirs₂) : maxSeparatedCount sep dirs₁ ≤ maxSeparatedCount sep dirs₂ := by
  classical
  rw [maxSeparatedCount_def, maxSeparatedCount_def]
  refine Finset.sup_le fun S hS ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hS.1.trans hsub), hS.2⟩)

/-- The length of `greedySeparatedList sep xs` is bounded above by
`maxSeparatedCount sep xs.toFinset`. -/
theorem greedySeparatedList_length_le_maxSeparatedCount {α : Type*} [DecidableEq α]
    (sep : α → α → Prop) [DecidableRel sep] (xs : List α) :
    (greedySeparatedList sep xs).length ≤ maxSeparatedCount sep xs.toFinset := by
  have hnodup := greedySeparatedList_nodup sep xs
  have hsub : (greedySeparatedList sep xs).toFinset ⊆ xs.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact greedySeparatedList_subset sep xs x hx
  rw [← List.toFinset_card_of_nodup hnodup]
  exact card_le_maxSeparatedCount hsub (greedySeparatedList_isSeparated sep xs)

/-- Angular separation predicate requiring both vectors to be nonzero and their unoriented angle
to be at least `δ`. -/
def angleSep {nx : ℕ} (δ : ℝ) (u v : EuclideanSpace ℝ (Fin nx)) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ δ ≤ InnerProductGeometry.angle u v

/-- Definitional unfolding of `angleSep`. -/
lemma angleSep_def {nx : ℕ} (δ : ℝ) (u v : EuclideanSpace ℝ (Fin nx)) :
    angleSep δ u v = (u ≠ 0 ∧ v ≠ 0 ∧ δ ≤ InnerProductGeometry.angle u v) := by rfl

@[simp, grind =]
lemma angleSep_iff {nx : ℕ} (δ : ℝ) (u v : EuclideanSpace ℝ (Fin nx)) :
    angleSep δ u v ↔ u ≠ 0 ∧ v ≠ 0 ∧ δ ≤ InnerProductGeometry.angle u v := by rfl

/-- Symmetry of `angleSep`. -/
lemma angleSep.symm {nx : ℕ} {δ : ℝ} {u v : EuclideanSpace ℝ (Fin nx)} (h : angleSep δ u v) :
    angleSep δ v u := by
  rcases h with ⟨hu, hv, hang⟩
  exact ⟨hv, hu, by simpa [InnerProductGeometry.angle_comm] using hang⟩

/-- For `0 < δ`, no vector is `angleSep δ`-separated from itself. -/
lemma not_angleSep_self {nx : ℕ} {δ : ℝ} (hδ : 0 < δ) (u : EuclideanSpace ℝ (Fin nx)) :
    ¬ angleSep δ u u := by
  rintro ⟨hu, -, hang⟩
  rw [InnerProductGeometry.angle_self hu] at hang
  exact hδ.not_ge hang

/-- Euclidean chord separation predicate `δ ≤ ‖u - v‖`. -/
def chordSep {nx : ℕ} (δ : ℝ) (u v : EuclideanSpace ℝ (Fin nx)) : Prop :=
  δ ≤ ‖u - v‖

/-- Definitional unfolding of `chordSep`. -/
lemma chordSep_def {nx : ℕ} (δ : ℝ) (u v : EuclideanSpace ℝ (Fin nx)) :
    chordSep δ u v = (δ ≤ ‖u - v‖) := by rfl

@[simp, grind =]
lemma chordSep_iff {nx : ℕ} (δ : ℝ) (u v : EuclideanSpace ℝ (Fin nx)) :
    chordSep δ u v ↔ δ ≤ ‖u - v‖ := by rfl

/-- Symmetry of `chordSep`. -/
lemma chordSep.symm {nx : ℕ} {δ : ℝ} {u v : EuclideanSpace ℝ (Fin nx)} (h : chordSep δ u v) :
    chordSep δ v u := by
  rwa [chordSep_iff, norm_sub_rev]

/-- For `0 < δ`, no vector is `chordSep δ`-separated from itself. -/
lemma not_chordSep_self {nx : ℕ} {δ : ℝ} (hδ : 0 < δ) (u : EuclideanSpace ℝ (Fin nx)) :
    ¬ chordSep δ u u := by
  rw [chordSep_iff, sub_self, norm_zero]
  exact hδ.not_ge

/-- Directional coverage certificate `C_dir = min_{l ∈ R} (mCount l / mTarget l)`. -/
def directionalCoverage {ι : Type*} (R : Finset ι) (hR : R.Nonempty) (mCount mTarget : ι → ℝ) :
    ℝ :=
  R.inf' hR (fun l ↦ mCount l / mTarget l)

/-- Definitional unfolding of `directionalCoverage`. -/
lemma directionalCoverage_def {ι : Type*} (R : Finset ι) (hR : R.Nonempty)
    (mCount mTarget : ι → ℝ) :
    directionalCoverage R hR mCount mTarget = R.inf' hR (fun l ↦ mCount l / mTarget l) := by rfl

/-- When counts are nonnegative and reference targets are strictly positive on `R`,
`directionalCoverage` is nonnegative. -/
theorem directionalCoverage_nonneg {ι : Type*} {R : Finset ι} (hR : R.Nonempty)
    {mCount mTarget : ι → ℝ} (hm : ∀ l ∈ R, 0 ≤ mCount l) (ht : ∀ l ∈ R, 0 < mTarget l) :
    0 ≤ directionalCoverage R hR mCount mTarget := by
  rw [directionalCoverage_def, Finset.le_inf'_iff]
  intro l hl
  exact div_nonneg (hm l hl) (ht l hl).le

/-- When counts and reference targets are strictly positive on `R`, `directionalCoverage` is
strictly positive. -/
theorem directionalCoverage_pos {ι : Type*} {R : Finset ι} (hR : R.Nonempty)
    {mCount mTarget : ι → ℝ} (hm : ∀ l ∈ R, 0 < mCount l) (ht : ∀ l ∈ R, 0 < mTarget l) :
    0 < directionalCoverage R hR mCount mTarget := by
  rw [directionalCoverage_def, Finset.lt_inf'_iff]
  intro l hl
  exact div_pos (hm l hl) (ht l hl)

/-- Componentwise upper bound `directionalCoverage R hR mCount mTarget ≤ mCount l / mTarget l`
for every resolution `l ∈ R`. -/
theorem directionalCoverage_le_of_mem {ι : Type*} {R : Finset ι} (hR : R.Nonempty)
    (mCount mTarget : ι → ℝ) {l : ι} (hl : l ∈ R) :
    directionalCoverage R hR mCount mTarget ≤ mCount l / mTarget l := by
  rw [directionalCoverage_def]
  exact Finset.inf'_le (fun k ↦ mCount k / mTarget k) hl

/-- Lower-bound equivalence for `directionalCoverage`. -/
theorem le_directionalCoverage_iff {ι : Type*} {R : Finset ι} (hR : R.Nonempty)
    (mCount mTarget : ι → ℝ) (c : ℝ) :
    c ≤ directionalCoverage R hR mCount mTarget ↔ ∀ l ∈ R, c ≤ mCount l / mTarget l := by
  rw [directionalCoverage_def, Finset.le_inf'_iff]

/-- List of normalized displacements `[d_0, ..., d_{N-1}]` along a finite trajectory
`x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)`. -/
def displacementList {N nx : ℕ} (eps : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) :
    List (EuclideanSpace ℝ (Fin nx)) :=
  List.ofFn fun k : Fin N ↦ unitDisplacement eps (x k.castSucc) (x k.succ)

/-- Definitional unfolding of `displacementList`. -/
lemma displacementList_def {N nx : ℕ} (eps : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) :
    displacementList eps x =
      List.ofFn fun k : Fin N ↦ unitDisplacement eps (x k.castSucc) (x k.succ) := by rfl

/-- Nonzero normalized displacements along a finite trajectory
`x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)`. -/
def nonzeroDisplacementList {N nx : ℕ} (eps : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) : List (EuclideanSpace ℝ (Fin nx)) :=
  let _ : DecidablePred (fun d : EuclideanSpace ℝ (Fin nx) ↦ d ≠ 0) := Classical.decPred _
  (displacementList eps x).filter (fun d ↦ decide (d ≠ 0))

/-- Definitional unfolding of `nonzeroDisplacementList`. -/
lemma nonzeroDisplacementList_def {N nx : ℕ} (eps : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) :
    nonzeroDisplacementList eps x =
      let _ : DecidablePred (fun d : EuclideanSpace ℝ (Fin nx) ↦ d ≠ 0) := Classical.decPred _
      (displacementList eps x).filter (fun d ↦ decide (d ≠ 0)) := by rfl

/-- Membership characterization for `nonzeroDisplacementList`. -/
lemma mem_nonzeroDisplacementList_iff {N nx : ℕ} (eps : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) (d : EuclideanSpace ℝ (Fin nx)) :
    d ∈ nonzeroDisplacementList eps x ↔ d ∈ displacementList eps x ∧ d ≠ 0 := by
  classical
  simp [nonzeroDisplacementList_def]

/-- `nonzeroDisplacementList` elements form a subset of `(displacementList eps x).toFinset`. -/
lemma nonzeroDisplacementList_toFinset_subset {N nx : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin nx))]
    (eps : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) :
    (nonzeroDisplacementList eps x).toFinset ⊆ (displacementList eps x).toFinset := by
  intro d hd
  rw [List.mem_toFinset, mem_nonzeroDisplacementList_iff] at hd
  exact List.mem_toFinset.mpr hd.1

/-- Greedy `δ`-angularly separated direction count on nonzero normalized trajectory
displacements. -/
def greedyDirectionalCount {N nx : ℕ} (eps δ : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) : ℕ :=
  let _ : DecidableRel (angleSep (nx := nx) δ) := Classical.decRel _
  (greedySeparatedList (angleSep δ) (nonzeroDisplacementList eps x)).length

/-- Definitional unfolding of `greedyDirectionalCount`. -/
lemma greedyDirectionalCount_def {N nx : ℕ} (eps δ : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) :
    greedyDirectionalCount eps δ x =
      let _ : DecidableRel (angleSep (nx := nx) δ) := Classical.decRel _
      (greedySeparatedList (angleSep δ) (nonzeroDisplacementList eps x)).length := by rfl

/-- On a stationary trajectory (`∀ k, x k.castSucc = x k.succ`), every displacement vanishes and
`greedyDirectionalCount` equals `0`. -/
theorem greedyDirectionalCount_const_eq_zero {N nx : ℕ} (eps δ : ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (hconst : ∀ k : Fin N, x k.castSucc = x k.succ) :
    greedyDirectionalCount eps δ x = 0 := by
  classical
  have hnil : nonzeroDisplacementList eps x = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro d hd
    rw [mem_nonzeroDisplacementList_iff, displacementList_def, List.mem_ofFn] at hd
    rcases hd with ⟨⟨k, rfl⟩, hne⟩
    exact hne (unitDisplacement_eq_zero_of_eq eps (hconst k))
  rw [greedyDirectionalCount_def, hnil]
  dsimp only
  rw [greedySeparatedList_nil, List.length_nil]

/-- Trajectory-level directional coverage certificate `C_dir` computed from greedy separated
displacement counts at angular resolutions `delta l` against reference targets `mTarget l`. -/
def trajectoryDirectionalCoverage {N nx : ℕ} {ι : Type*} (R : Finset ι) (hR : R.Nonempty)
    (eps : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) (delta mTarget : ι → ℝ) : ℝ :=
  directionalCoverage R hR (fun l ↦ (greedyDirectionalCount eps (delta l) x : ℝ)) mTarget

/-- Definitional unfolding of `trajectoryDirectionalCoverage`. -/
lemma trajectoryDirectionalCoverage_def {N nx : ℕ} {ι : Type*} (R : Finset ι) (hR : R.Nonempty)
    (eps : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) (delta mTarget : ι → ℝ) :
    trajectoryDirectionalCoverage R hR eps x delta mTarget =
      directionalCoverage R hR (fun l ↦ (greedyDirectionalCount eps (delta l) x : ℝ)) mTarget :=
  by rfl

/-- `trajectoryDirectionalCoverage` is nonnegative whenever reference targets are strictly positive
on `R`. -/
theorem trajectoryDirectionalCoverage_nonneg {N nx : ℕ} {ι : Type*} {R : Finset ι}
    (hR : R.Nonempty) (eps : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (delta : ι → ℝ) {mTarget : ι → ℝ} (ht : ∀ l ∈ R, 0 < mTarget l) :
    0 ≤ trajectoryDirectionalCoverage R hR eps x delta mTarget := by
  rw [trajectoryDirectionalCoverage_def]
  exact directionalCoverage_nonneg hR (fun _ _ ↦ Nat.cast_nonneg _) ht

/-- `trajectoryDirectionalCoverage` is bounded above at every resolution `l ∈ R` by the
corresponding maximum separated count ratio over nonzero normalized displacements. -/
theorem trajectoryDirectionalCoverage_le_maxSeparatedCount_nonzero_div {N nx : ℕ} {ι : Type*}
    {R : Finset ι} (hR : R.Nonempty) (eps : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (delta : ι → ℝ) {mTarget : ι → ℝ} {l : ι} (hl : l ∈ R) (ht : 0 < mTarget l) :
    trajectoryDirectionalCoverage R hR eps x delta mTarget ≤
      (maxSeparatedCount (angleSep (delta l)) (nonzeroDisplacementList eps x).toFinset : ℝ) /
        mTarget l := by
  classical
  rw [trajectoryDirectionalCoverage_def]
  have h1 := directionalCoverage_le_of_mem hR
    (fun k ↦ (greedyDirectionalCount eps (delta k) x : ℝ)) mTarget hl
  have h2 : greedyDirectionalCount eps (delta l) x ≤
      maxSeparatedCount (angleSep (delta l)) (nonzeroDisplacementList eps x).toFinset := by
    rw [greedyDirectionalCount_def]
    exact greedySeparatedList_length_le_maxSeparatedCount _ _
  have h2r : (greedyDirectionalCount eps (delta l) x : ℝ) ≤
      maxSeparatedCount (angleSep (delta l)) (nonzeroDisplacementList eps x).toFinset :=
    Nat.cast_le.mpr h2
  exact h1.trans (div_le_div_of_nonneg_right h2r ht.le)

/-- `trajectoryDirectionalCoverage` is bounded above at every resolution `l ∈ R` by the
corresponding maximum separated count ratio. -/
theorem trajectoryDirectionalCoverage_le_maxSeparatedCount_div {N nx : ℕ} {ι : Type*}
    {R : Finset ι} (hR : R.Nonempty) (eps : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (delta : ι → ℝ) {mTarget : ι → ℝ} {l : ι} (hl : l ∈ R) (ht : 0 < mTarget l) :
    trajectoryDirectionalCoverage R hR eps x delta mTarget ≤
      (maxSeparatedCount (angleSep (delta l)) (displacementList eps x).toFinset : ℝ) /
        mTarget l := by
  classical
  refine (trajectoryDirectionalCoverage_le_maxSeparatedCount_nonzero_div
    hR eps x delta hl ht).trans ?_
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (maxSeparatedCount_mono _ (nonzeroDisplacementList_toFinset_subset eps x)))
    ht.le

/-- Leading-zero non-poisoning witness: on `![0, 0, e₀, e₀ + e₁]` with `eps = 1` and
`δ = Real.pi / 4`, the initial zero displacement is filtered out so both orthogonal steps are
counted (`greedyDirectionalCount = 2`). -/
theorem greedyDirectionalCount_leading_zero_witness :
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![0, 0, e0, e0 + e1]
    greedyDirectionalCount 1 (Real.pi / 4) x = 2 := by
  classical
  intro e0 e1 x
  let d1 : EuclideanSpace ℝ (Fin 2) := unitDisplacement 1 0 e0
  let d2 : EuclideanSpace ℝ (Fin 2) := unitDisplacement 1 e0 (e0 + e1)
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [e0]
    nlinarith [norm_nonneg e0]
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [e1]
    nlinarith [norm_nonneg e1]
  have hd1_eq : d1 = (1 / 2 : ℝ) • e0 := by
    simp [d1, unitDisplacement_def, he0_norm]
    norm_num
  have hd2_eq : d2 = (1 / 2 : ℝ) • e1 := by
    simp [d2, unitDisplacement_def, add_sub_cancel_left, he1_norm]
    norm_num
  have hd1_ne : d1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [hd1_eq, e0] at h0
  have hd2_ne : d2 ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [hd2_eq, e1] at h1
  have hdisp : displacementList 1 x = [0, d1, d2] := by
    simp [displacementList_def, List.ofFn_succ, x, d1, d2]
  have hnz : nonzeroDisplacementList 1 x = [d1, d2] := by
    simp [nonzeroDisplacementList_def, hdisp, hd1_ne, hd2_ne]
  have hinner : @inner ℝ _ _ d1 d2 = 0 := by
    rw [hd1_eq, hd2_eq, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, e0, e1]
  have hangle : InnerProductGeometry.angle d1 d2 = Real.pi / 2 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two d1 d2).mp hinner
  have hsep12 : angleSep (Real.pi / 4) d1 d2 := by
    refine ⟨hd1_ne, hd2_ne, ?_⟩
    rw [hangle]
    linarith [Real.pi_pos]
  have hsep21 : angleSep (Real.pi / 4) d2 d1 := hsep12.symm
  have hne12 : d1 ≠ d2 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [hd1_eq, hd2_eq, e0, e1] at h0
  rw [greedyDirectionalCount_def, hnz]
  dsimp only
  rw [greedySeparatedList_def]
  simp only [List.foldl_cons, List.foldl_nil, List.not_mem_nil, false_implies, implies_true,
    ↓reduceIte, List.nil_append, List.mem_singleton, forall_eq]
  split_ifs with h
  · simp
  · exact False.elim (h ⟨hsep12, hsep21, hne12⟩)

end DirectionalCoverage

end Papers.arxiv_2605_09545
