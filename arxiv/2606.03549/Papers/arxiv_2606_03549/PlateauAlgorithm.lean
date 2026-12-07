module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, "How Many Trees in a Random Forest?
A Revisited Approach With Plateau Search and Optuna Integration", arXiv:2606.03549 (v2),
https://arxiv.org/abs/2606.03549 (IEEE Access 14, 2026, pp. 93670-93693, DOI:
10.1109/ACCESS.2026.3705574). Original paper copyright (c) 2026 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_03549.Defs
public import Papers.arxiv_2606_03549.EnsembleVariance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triplet-Based OOB Plateau Search Algorithm and Drift Elimination

This module formalizes Sections 3.1 and 3.2 (Algorithm 1, Figure 1 regimes, two-parameter real
and nearest-integer triplet updates, optimization and revisit phases, and signed vs. absolute
noise-drift elimination) of Porvatov, Dukhovny, and Lange, *How Many Trees in a Random Forest? A
Revisited Approach With Plateau Search and Optuna Integration* (`arXiv:2606.03549v2`).

## Main declarations

- `Papers.«arxiv-2606.03549».classifyRegime`, `Papers.«arxiv-2606.03549».actionOfRegime`: exact
  four-regime classification (`insufficient`, `sufficient`, `excessive`, `anomalous`) and
  equivalence with the three-way shift rule (`shiftRight`, `stay`, `shiftLeft`) grouping
  `anomalous` with `insufficient`.
- `Papers.«arxiv-2606.03549».initRealTriplet`,
  `Papers.«arxiv-2606.03549».RealTriplet.shiftRight`,
  `Papers.«arxiv-2606.03549».RealTriplet.shiftLeft`: two-parameter continuous triplet updates,
  equivalence with multiplicative scaling/division by `sf`, geometric-grid invariant
  `T_0 * sf^(r - l)`, and strict ordering preservation.
- `Papers.«arxiv-2606.03549».roundTreeCount`, `Papers.«arxiv-2606.03549».initTreeTriplet`,
  `Papers.«arxiv-2606.03549».TreeTriplet.shiftRight`,
  `Papers.«arxiv-2606.03549».TreeTriplet.shiftLeft`: nearest-integer tree-count updates,
  positivity/strict-ordering preservation, and asymptotic ratio `R(B) / (sf * B) → 1`.
- `Papers.«arxiv-2606.03549».optTrialStep`, `Papers.«arxiv-2606.03549».runOptimizationPhase`,
  `Papers.«arxiv-2606.03549».mem_runOptimizationPhase_spec`,
  `Papers.«arxiv-2606.03549».selectBestTrial`, `Papers.«arxiv-2606.03549».runRevisitPhase`,
  `Papers.«arxiv-2606.03549».runPlateauSearch`,
  `Papers.«arxiv-2606.03549».runPlateauSearch_eq_some_spec`: complete formalization of Algorithm 1
  (optimization phase, empty-pool `none` return, best-trial selection, and left-shifting revisit
  phase), with exact pruning, registration, and termination theorems.
- `Papers.«arxiv-2606.03549».signedAction`, `Papers.«arxiv-2606.03549».absAction`,
  `Papers.«arxiv-2606.03549».absAction_neg_neg`,
  `Papers.«arxiv-2606.03549».signedAction_drift_probabilities`,
  `Papers.«arxiv-2606.03549».covariance_rfPrediction_increment_eq_zero`: sign-flip invariance of
  the absolute rule, exact `(1/2, 1/4, 1/4)` shift probabilities of the signed rule under
  symmetric continuous noise at `ε = 0`, zero covariance of nested-forest increments `S_B - S_L`
  and `S_R - S_B`, and a concrete product-measure witness.

## Source correspondence

- `main.tex`:
  - Section 3.1–3.2 (`\label{fig:plateau}`, `\label{alg:tune_rf_oob_plateau}`, `\eqref{plat_L_R}`,
    lines 724–944).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_03549

/-! ### Four-regime classification and three-way action equivalence -/

/-- Classifies `(plat_L, plat_R)` relative to tolerance `ε` into the four plateau regimes:
`insufficient`, `sufficient`, `excessive`, and `anomalous`. -/
def classifyRegime (ε pL pR : ℝ) : PlateauRegime :=
  if ε < pR then
    if ε < pL then .insufficient else .anomalous
  else
    if ε < pL then .sufficient else .excessive

/-- Unfolding formula for `classifyRegime`. -/
theorem classifyRegime_def (ε pL pR : ℝ) :
    classifyRegime ε pL pR =
      if ε < pR then
        if ε < pL then .insufficient else .anomalous
      else
        if ε < pL then .sufficient else .excessive :=
  rfl

/-- Maps each of the four regimes to its triplet update action, grouping `anomalous` with
`insufficient` into `shiftRight`. -/
def actionOfRegime : PlateauRegime → TripletAction
  | .insufficient => .shiftRight
  | .sufficient => .stay
  | .excessive => .shiftLeft
  | .anomalous => .shiftRight

/-- Characterization of the `insufficient` regime (`plat_L > ε` and `plat_R > ε`). -/
@[simp, grind =]
theorem classifyRegime_eq_insufficient_iff (ε pL pR : ℝ) :
    classifyRegime ε pL pR = .insufficient ↔ ε < pL ∧ ε < pR := by
  rw [classifyRegime_def]
  split_ifs <;> simp_all

/-- Characterization of the `sufficient` regime (`plat_L > ε` and `plat_R ≤ ε`). -/
@[simp, grind =]
theorem classifyRegime_eq_sufficient_iff (ε pL pR : ℝ) :
    classifyRegime ε pL pR = .sufficient ↔ ε < pL ∧ pR ≤ ε := by
  rw [classifyRegime_def]
  split_ifs <;> simp_all

/-- Characterization of the `excessive` regime (`plat_L ≤ ε` and `plat_R ≤ ε`). -/
@[simp, grind =]
theorem classifyRegime_eq_excessive_iff (ε pL pR : ℝ) :
    classifyRegime ε pL pR = .excessive ↔ pL ≤ ε ∧ pR ≤ ε := by
  rw [classifyRegime_def]
  split_ifs <;> simp_all

/-- Characterization of the `anomalous` regime (`plat_L ≤ ε` and `plat_R > ε`). -/
@[simp, grind =]
theorem classifyRegime_eq_anomalous_iff (ε pL pR : ℝ) :
    classifyRegime ε pL pR = .anomalous ↔ pL ≤ ε ∧ ε < pR := by
  rw [classifyRegime_def]
  split_ifs <;> simp_all

/-- Grouping `anomalous` with `insufficient` makes `actionOfRegime` identical to the two-step
conditional branch `if plat_R ≤ ε then (if plat_L ≤ ε then .shiftLeft else .stay) else .shiftRight`.
-/
theorem actionOfRegime_classifyRegime_eq (ε pL pR : ℝ) :
    actionOfRegime (classifyRegime ε pL pR) =
      if pR ≤ ε then (if pL ≤ ε then .shiftLeft else .stay) else .shiftRight := by
  rw [classifyRegime_def]
  rcases lt_or_ge ε pR with hR | hR <;> rcases lt_or_ge ε pL with hL | hL
  · simp [actionOfRegime, hR, hL, not_le.mpr hR]
  · simp [actionOfRegime, hR, not_lt.mpr hL, not_le.mpr hR]
  · simp [actionOfRegime, not_lt.mpr hR, hR, hL, not_le.mpr hL]
  · have hnL : ¬ε < pL := not_lt.mpr hL
    simp [actionOfRegime, not_lt.mpr hR, hR, hnL, hL]

/-! ### Continuous real triplet updates and geometric-grid invariant -/

/-- Initial continuous triplet `[T_0 / sf, T_0, T_0 * sf]`. -/
def initRealTriplet (T₀ sf : ℝ) : RealTriplet :=
  { left := T₀ / sf, base := T₀, right := T₀ * sf }

/-- Unfolding formula for `initRealTriplet`. -/
theorem initRealTriplet_def (T₀ sf : ℝ) :
    initRealTriplet T₀ sf = { left := T₀ / sf, base := T₀, right := T₀ * sf } :=
  rfl

/-- Two-parameter continuous right shift `[L, B, R] ↦ [B, R, R * sf]`. -/
def RealTriplet.shiftRight (sf : ℝ) (t : RealTriplet) : RealTriplet :=
  { left := t.base, base := t.right, right := t.right * sf }

/-- Two-parameter continuous left shift `[L, B, R] ↦ [L / sf, L, B]`. -/
def RealTriplet.shiftLeft (sf : ℝ) (t : RealTriplet) : RealTriplet :=
  { left := t.left / sf, base := t.left, right := t.base }

/-- Applying a `TripletAction` to a `RealTriplet`. -/
def RealTriplet.applyAction (sf : ℝ) (a : TripletAction) (t : RealTriplet) : RealTriplet :=
  match a with
  | .shiftRight => t.shiftRight sf
  | .stay => t
  | .shiftLeft => t.shiftLeft sf

/-- On a geometric triplet `(B / sf, B, B * sf)` with `sf ≠ 0`, `[B, R, R * sf]` equals
`[L * sf, B * sf, R * sf]`. -/
theorem RealTriplet.shiftRight_eq_scale {B sf : ℝ} (hsf : sf ≠ 0) :
    (initRealTriplet B sf).shiftRight sf =
      { left := (B / sf) * sf, base := B * sf, right := (B * sf) * sf } := by
  ext <;> simp [initRealTriplet, RealTriplet.shiftRight, div_mul_cancel₀ _ hsf]

/-- On a geometric triplet `(B / sf, B, B * sf)` with `sf ≠ 0`, `[L / sf, L, B]` equals
`[L / sf, B / sf, R / sf]`. -/
theorem RealTriplet.shiftLeft_eq_div {B sf : ℝ} (hsf : sf ≠ 0) :
    (initRealTriplet B sf).shiftLeft sf =
      { left := (B / sf) / sf, base := B / sf, right := (B * sf) / sf } := by
  ext <;> simp [initRealTriplet, RealTriplet.shiftLeft, mul_div_cancel_right₀ _ hsf]

/-- Closed-form geometric triplet centered at `T_0 * sf ^ j` for integer grid index `j : ℤ`. -/
def geomRealTriplet (T₀ sf : ℝ) (j : ℤ) : RealTriplet :=
  { left := T₀ * sf ^ (j - 1)
    base := T₀ * sf ^ j
    right := T₀ * sf ^ (j + 1) }

/-- Unfolding formula for `geomRealTriplet`. -/
theorem geomRealTriplet_def (T₀ sf : ℝ) (j : ℤ) :
    geomRealTriplet T₀ sf j =
      { left := T₀ * sf ^ (j - 1), base := T₀ * sf ^ j, right := T₀ * sf ^ (j + 1) } :=
  rfl

/-- Shifting a geometric triplet right increments its integer grid index `j ↦ j + 1`. -/
theorem geomRealTriplet_shiftRight (T₀ : ℝ) {sf : ℝ} (hsf : sf ≠ 0) (j : ℤ) :
    (geomRealTriplet T₀ sf j).shiftRight sf = geomRealTriplet T₀ sf (j + 1) := by
  ext
  · simp [geomRealTriplet, RealTriplet.shiftRight]
  · simp [geomRealTriplet, RealTriplet.shiftRight]
  · simp only [geomRealTriplet, RealTriplet.shiftRight]
    rw [mul_assoc, ← zpow_add_one₀ hsf (j + 1)]

/-- Shifting a geometric triplet left decrements its integer grid index `j ↦ j - 1`. -/
theorem geomRealTriplet_shiftLeft (T₀ : ℝ) {sf : ℝ} (hsf : sf ≠ 0) (j : ℤ) :
    (geomRealTriplet T₀ sf j).shiftLeft sf = geomRealTriplet T₀ sf (j - 1) := by
  ext
  · simp only [geomRealTriplet, RealTriplet.shiftLeft]
    rw [div_eq_mul_inv, mul_assoc, ← zpow_sub_one₀ hsf (j - 1)]
  · simp [geomRealTriplet, RealTriplet.shiftLeft]
  · simp only [geomRealTriplet, RealTriplet.shiftLeft]
    rw [sub_add_cancel]

/-- Every geometric triplet with `T_0 > 0` and `sf > 1` satisfies `0 < L < B < R`. -/
theorem geomRealTriplet_ordered {T₀ sf : ℝ} (hT₀ : 0 < T₀) (hsf : 1 < sf) (j : ℤ) :
    0 < (geomRealTriplet T₀ sf j).left ∧
      (geomRealTriplet T₀ sf j).left < (geomRealTriplet T₀ sf j).base ∧
      (geomRealTriplet T₀ sf j).base < (geomRealTriplet T₀ sf j).right := by
  have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
  refine ⟨mul_pos hT₀ (zpow_pos hsf_pos _), ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left ((zpow_lt_zpow_iff_right₀ hsf).mpr (by omega)) hT₀
  · exact mul_lt_mul_of_pos_left ((zpow_lt_zpow_iff_right₀ hsf).mpr (by omega)) hT₀

/-- After applying any list of `TripletAction`s starting from `initRealTriplet T_0 sf` (`sf ≠ 0`),
the resulting triplet equals `geomRealTriplet T_0 sf (r - l)` where `r` and `l` are the counts of
right and left shifts. -/
theorem foldl_applyAction_geomRealTriplet (T₀ : ℝ) {sf : ℝ} (hsf : sf ≠ 0)
    (actions : List TripletAction) :
    actions.foldl (fun t a ↦ t.applyAction sf a) (initRealTriplet T₀ sf) =
      geomRealTriplet T₀ sf
        ((actions.count .shiftRight : ℤ) - (actions.count .shiftLeft : ℤ)) := by
  have hinit : initRealTriplet T₀ sf = geomRealTriplet T₀ sf 0 := by
    ext <;> simp [initRealTriplet, geomRealTriplet, div_eq_mul_inv]
  rw [hinit]
  suffices h : ∀ (as : List TripletAction) (j : ℤ),
      as.foldl (fun t a ↦ t.applyAction sf a) (geomRealTriplet T₀ sf j) =
        geomRealTriplet T₀ sf (j + ((as.count .shiftRight : ℤ) - (as.count .shiftLeft : ℤ))) by
    simpa using h actions 0
  intro as
  induction as with
  | nil =>
    intro j
    simp
  | cons a rest ih =>
    intro j
    rw [List.foldl_cons]
    cases a with
    | shiftRight =>
      change rest.foldl (fun t x ↦ t.applyAction sf x)
          ((geomRealTriplet T₀ sf j).shiftRight sf) = _
      rw [geomRealTriplet_shiftRight T₀ hsf j, ih (j + 1)]
      have hcr : (TripletAction.shiftRight :: rest).count .shiftRight =
          rest.count .shiftRight + 1 := by
        simp
      have hcl : (TripletAction.shiftRight :: rest).count .shiftLeft =
          rest.count .shiftLeft := by
        simp
      rw [hcr, hcl]
      congr 1
      omega
    | stay =>
      change rest.foldl (fun t x ↦ t.applyAction sf x) (geomRealTriplet T₀ sf j) = _
      rw [ih j]
      have hcr : (TripletAction.stay :: rest).count .shiftRight =
          rest.count .shiftRight := by
        simp
      have hcl : (TripletAction.stay :: rest).count .shiftLeft =
          rest.count .shiftLeft := by
        simp
      rw [hcr, hcl]
    | shiftLeft =>
      change rest.foldl (fun t x ↦ t.applyAction sf x)
          ((geomRealTriplet T₀ sf j).shiftLeft sf) = _
      rw [geomRealTriplet_shiftLeft T₀ hsf j, ih (j - 1)]
      have hcr : (TripletAction.shiftLeft :: rest).count .shiftRight =
          rest.count .shiftRight := by
        simp
      have hcl : (TripletAction.shiftLeft :: rest).count .shiftLeft =
          rest.count .shiftLeft + 1 := by
        simp
      rw [hcr, hcl]
      congr 1
      omega

/-! ### Nearest-integer tree-count updates and asymptotic scaling -/

/-- Nearest-integer rounding `⌊x + 1/2⌋` for nonnegative real tree-count updates. -/
def roundTreeCount (x : ℝ) : ℕ :=
  Nat.floor (x + 1 / 2)

/-- Unfolding formula for `roundTreeCount`. -/
theorem roundTreeCount_def (x : ℝ) : roundTreeCount x = Nat.floor (x + 1 / 2) :=
  rfl

/-- Characterization of `roundTreeCount x = n` for `x ≥ 0`. -/
theorem roundTreeCount_eq_iff {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    roundTreeCount x = n ↔ (n : ℝ) - 1 / 2 ≤ x ∧ x < (n : ℝ) + 1 / 2 := by
  rw [roundTreeCount_def, Nat.floor_eq_iff (by positivity)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Whenever `1 / 2 ≤ x`, `roundTreeCount x ≥ 1` (preventing zero tree counts). -/
theorem one_le_roundTreeCount {x : ℝ} (hx : 1 / 2 ≤ x) : 1 ≤ roundTreeCount x := by
  rw [roundTreeCount_def, Nat.one_le_floor_iff]
  linarith

/-- Whenever `n ≥ 1` and `sf ≥ 1 + 1 / (2 * n)`, `n < roundTreeCount (n * sf)`. -/
theorem lt_roundTreeCount_mul {n : ℕ} (hn : 1 ≤ n) {sf : ℝ}
    (hsf : 1 + 1 / (2 * (n : ℝ)) ≤ sf) :
    n < roundTreeCount ((n : ℝ) * sf) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [roundTreeCount_def]
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) * sf + 1 / 2 := by
    push_cast
    calc
      (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (2 * (n : ℝ))) + 1 / 2 := by
        field_simp [hn_pos.ne']
        ring
      _ ≤ (n : ℝ) * sf + 1 / 2 := by
        gcongr
  exact Nat.lt_of_add_one_le (Nat.le_floor h1)

/-- As `B → ∞`, the ratio `roundTreeCount (sf * B) / (sf * B)` converges to `1` for any
`sf > 0`. -/
theorem tendsto_roundTreeCount_mul_div {sf : ℝ} (hsf : 0 < sf) :
    Tendsto (fun B : ℕ ↦ (roundTreeCount (sf * (B : ℝ)) : ℝ) / (sf * (B : ℝ)))
      atTop (nhds 1) := by
  have hlo : (fun B : ℕ ↦ 1 - (1 / 2) / (sf * (B : ℝ))) ≤ᶠ[atTop]
      fun B : ℕ ↦ (roundTreeCount (sf * (B : ℝ)) : ℝ) / (sf * (B : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with B hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have hden_pos : 0 < sf * (B : ℝ) := mul_pos hsf hB_pos
    have h1 : sf * (B : ℝ) - 1 / 2 < (roundTreeCount (sf * (B : ℝ)) : ℝ) := by
      have hlt := Nat.lt_floor_add_one (sf * (B : ℝ) + 1 / 2)
      rw [← roundTreeCount_def] at hlt
      linarith
    rw [one_sub_div hden_pos.ne']
    exact div_le_div_of_nonneg_right h1.le hden_pos.le
  have hhi : (fun B : ℕ ↦ (roundTreeCount (sf * (B : ℝ)) : ℝ) / (sf * (B : ℝ))) ≤ᶠ[atTop]
      fun B : ℕ ↦ 1 + (1 / 2) / (sf * (B : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with B hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have hden_pos : 0 < sf * (B : ℝ) := mul_pos hsf hB_pos
    have h2 : (roundTreeCount (sf * (B : ℝ)) : ℝ) ≤ sf * (B : ℝ) + 1 / 2 := by
      rw [roundTreeCount_def]
      exact Nat.floor_le (by positivity)
    rw [one_add_div hden_pos.ne']
    exact div_le_div_of_nonneg_right h2 hden_pos.le
  have hlim_lo : Tendsto (fun B : ℕ ↦ 1 - (1 / 2) / (sf * (B : ℝ))) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hsf))
  have hlim_hi : Tendsto (fun B : ℕ ↦ 1 + (1 / 2) / (sf * (B : ℝ))) atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hsf))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hlo hhi

/-- Initial rounded integer tree-count triplet `[round(T_0 / sf), T_0, round(T_0 * sf)]`. -/
def initTreeTriplet (T₀ : ℕ) (sf : ℝ) : TreeTriplet :=
  { left := roundTreeCount ((T₀ : ℝ) / sf)
    base := T₀
    right := roundTreeCount ((T₀ : ℝ) * sf) }

/-- Two-parameter rounded integer right shift `[L, B, R] ↦ [B, R, round(R * sf)]`. -/
def TreeTriplet.shiftRight (sf : ℝ) (t : TreeTriplet) : TreeTriplet :=
  { left := t.base, base := t.right, right := roundTreeCount ((t.right : ℝ) * sf) }

/-- Two-parameter rounded integer left shift `[L, B, R] ↦ [round(L / sf), L, B]`. -/
def TreeTriplet.shiftLeft (sf : ℝ) (t : TreeTriplet) : TreeTriplet :=
  { left := roundTreeCount ((t.left : ℝ) / sf), base := t.left, right := t.base }

/-- Whenever `1 ≤ t.left < t.base < t.right` and `sf ≥ 1 + 1 / (2 * t.right)`, the right-shifted
integer triplet preserves strict positivity and ordering `1 ≤ left < base < right`. -/
theorem TreeTriplet.shiftRight_ordered {t : TreeTriplet} (hpos : 1 ≤ t.left)
    (hlb : t.left < t.base) (hbr : t.base < t.right) {sf : ℝ}
    (hsf : 1 + 1 / (2 * (t.right : ℝ)) ≤ sf) :
    1 ≤ (t.shiftRight sf).left ∧
      (t.shiftRight sf).left < (t.shiftRight sf).base ∧
      (t.shiftRight sf).base < (t.shiftRight sf).right := by
  have hr_pos : 1 ≤ t.right := by omega
  dsimp only [TreeTriplet.shiftRight]
  exact ⟨by omega, hbr, lt_roundTreeCount_mul hr_pos hsf⟩

/-- Whenever `sf / 2 ≤ t.left < t.base` and `1 ≤ sf`, the left-shifted integer triplet
preserves strict positivity `1 ≤ left` and ordering `left ≤ base < right`. -/
theorem TreeTriplet.shiftLeft_ordered {t : TreeTriplet} (hlb : t.left < t.base)
    {sf : ℝ} (hsf : 1 ≤ sf) (hl : sf / 2 ≤ (t.left : ℝ)) :
    1 ≤ (t.shiftLeft sf).left ∧
      (t.shiftLeft sf).left ≤ (t.shiftLeft sf).base ∧
      (t.shiftLeft sf).base < (t.shiftLeft sf).right := by
  have hsf_pos : 0 < sf := lt_of_lt_of_le zero_lt_one hsf
  have hdiv : 1 / 2 ≤ (t.left : ℝ) / sf := by
    rw [le_div_iff₀ hsf_pos]
    linarith
  dsimp only [TreeTriplet.shiftLeft]
  refine ⟨one_le_roundTreeCount hdiv, ?_, hlb⟩
  rw [roundTreeCount_def]
  have hlt : (t.left : ℝ) / sf + 1 / 2 < ((t.left + 1 : ℕ) : ℝ) := by
    have h1 : (t.left : ℝ) / sf ≤ (t.left : ℝ) := div_le_self (Nat.cast_nonneg _) hsf
    push_cast
    linarith
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr hlt)

/-! ### Complete triplet-based OOB plateau search (optimization phase + revisit phase) -/

/-- Single optimization-phase trial step in the triplet-based OOB plateau search:
- if `plat_R ≤ ε` and `shouldPrune`, prune the trial and keep triplet `t`;
- else if `plat_R ≤ ε`, register `S_B` with `[L, B, R]` and shift left iff `plat_L ≤ ε`;
- else (`plat_R > ε`), shift right and plateau-prune the trial. -/
def optTrialStep (sf ε : ℝ) (k : ℕ) (t : TreeTriplet) (tr : PlateauTrial) :
    TreeTriplet × Option RegisteredTrial :=
  let pL := platLeft tr.oobLeft tr.oobBase
  let pR := platRight tr.oobBase tr.oobRight
  if pR ≤ ε then
    if tr.shouldPrune then
      (t, none)
    else
      let tNext := if pL ≤ ε then t.shiftLeft sf else t
      (tNext, some { trialIndex := k, score := tr.oobBase, triplet := t, nextTriplet := tNext })
  else
    (t.shiftRight sf, none)

/-- Unfolding formula for `optTrialStep`. -/
theorem optTrialStep_def (sf ε : ℝ) (k : ℕ) (t : TreeTriplet) (tr : PlateauTrial) :
    optTrialStep sf ε k t tr =
      let pL := platLeft tr.oobLeft tr.oobBase
      let pR := platRight tr.oobBase tr.oobRight
      if pR ≤ ε then
        if tr.shouldPrune then
          (t, none)
        else
          let tNext := if pL ≤ ε then t.shiftLeft sf else t
          (tNext, some { trialIndex := k, score := tr.oobBase, triplet := t, nextTriplet := tNext })
      else
        (t.shiftRight sf, none) :=
  rfl

/-- Exact characterization of when an optimization trial is pruned (`none`) vs. registered. -/
theorem optTrialStep_snd_eq_none_iff (sf ε : ℝ) (k : ℕ) (t : TreeTriplet) (tr : PlateauTrial) :
    (optTrialStep sf ε k t tr).2 = none ↔
      (platRight tr.oobBase tr.oobRight ≤ ε ∧ tr.shouldPrune = true) ∨
        ε < platRight tr.oobBase tr.oobRight := by
  rw [optTrialStep_def]
  dsimp only
  by_cases hR : platRight tr.oobBase tr.oobRight ≤ ε
  · rw [ite_eq_left hR]
    cases hP : tr.shouldPrune
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some_ne_none, hR, and_false, false_or,
        false_iff, not_lt]
    · simp only [↓reduceIte, hR, and_self, true_or]
  · have hlt : ε < platRight tr.oobBase tr.oobRight := lt_of_not_ge hR
    rw [ite_eq_right hR]
    simp only [hR, false_and, hlt, or_true]

/-- Executes the optimization phase over a finite list of trials, returning the final working
triplet and the list of registered trials. -/
def runOptimizationPhase (T₀ : ℕ) (sf ε : ℝ) (trials : List PlateauTrial) :
    TreeTriplet × List RegisteredTrial :=
  let step : TreeTriplet × List RegisteredTrial → ℕ × PlateauTrial →
      TreeTriplet × List RegisteredTrial :=
    fun acc ⟨k, tr⟩ ↦
      let res := optTrialStep sf ε k acc.1 tr
      match res.2 with
      | none => (res.1, acc.2)
      | some reg => (res.1, acc.2 ++ [reg])
  trials.zipIdx.foldl (fun acc ⟨tr, k⟩ ↦ step acc ⟨k, tr⟩) (initTreeTriplet T₀ sf, [])

/-- Helper step for `runOptimizationPhase` preserving `acc.2 = []` iff every trial is pruned. -/
private theorem foldl_opt_nil_iff (sf ε : ℝ)
    (indexed : List (PlateauTrial × ℕ)) (t₀ : TreeTriplet) (acc : List RegisteredTrial) :
    (indexed.foldl (fun (st : TreeTriplet × List RegisteredTrial) ⟨tr, k⟩ ↦
        let res := optTrialStep sf ε k st.1 tr
        match res.2 with
        | none => (res.1, st.2)
        | some reg => (res.1, st.2 ++ [reg])) (t₀, acc)).2 = [] ↔
      acc = [] ∧ ∀ p ∈ indexed,
        (platRight p.1.oobBase p.1.oobRight ≤ ε ∧ p.1.shouldPrune = true) ∨
          ε < platRight p.1.oobBase p.1.oobRight := by
  induction indexed generalizing t₀ acc with
  | nil =>
    simp
  | cons hd tl ih =>
    rcases hd with ⟨tr, k⟩
    rw [List.foldl_cons]
    dsimp only
    have hnone := optTrialStep_snd_eq_none_iff sf ε k t₀ tr
    cases hres : (optTrialStep sf ε k t₀ tr).2 with
    | none =>
      rw [ih (optTrialStep sf ε k t₀ tr).1 acc]
      have hhd : (platRight tr.oobBase tr.oobRight ≤ ε ∧ tr.shouldPrune = true) ∨
          ε < platRight tr.oobBase tr.oobRight := hnone.mp hres
      constructor
      · rintro ⟨hacc, hall⟩
        refine ⟨hacc, fun p hp ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hhd
        · exact hall p hmem
      · rintro ⟨hacc, hall⟩
        exact ⟨hacc, fun p hp ↦ hall p (List.mem_cons_of_mem _ hp)⟩
    | some reg =>
      rw [ih (optTrialStep sf ε k t₀ tr).1 (acc ++ [reg])]
      have hnot : ¬((platRight tr.oobBase tr.oobRight ≤ ε ∧ tr.shouldPrune = true) ∨
          ε < platRight tr.oobBase tr.oobRight) := by
        rw [← hnone, hres]
        simp
      constructor
      · rintro ⟨hacc, _⟩
        simp at hacc
      · rintro ⟨_, hall⟩
        exact False.elim (hnot (hall (tr, k) List.mem_cons_self))

/-- Selects the best registered trial according to a strict score preference `better s_cur s_cand`
(e.g., `fun a b ↦ decide (a < b)` when higher scores are better). -/
def selectBestTrial (better : ℝ → ℝ → Bool) : List RegisteredTrial → Option RegisteredTrial
  | [] => none
  | r :: rs =>
    some (rs.foldl (fun best cur ↦ if better best.score cur.score then cur else best) r)

/-- `selectBestTrial` returns `none` if and only if the registered trial list is empty. -/
@[simp, grind =]
theorem selectBestTrial_eq_none_iff (better : ℝ → ℝ → Bool) (rs : List RegisteredTrial) :
    selectBestTrial better rs = none ↔ rs = [] := by
  cases rs <;> simp [selectBestTrial]

/-- Helper: folding `selectBestTrial`'s comparator keeps the result inside `acc :: rs`. -/
private theorem foldl_select_mem (better : ℝ → ℝ → Bool)
    (rs : List RegisteredTrial) (acc : RegisteredTrial) :
    rs.foldl (fun best cur ↦ if better best.score cur.score then cur else best) acc ∈
      acc :: rs := by
  induction rs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons]
    by_cases h : better acc.score hd.score
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_of_mem acc (ih hd)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp (ih acc) with hacc | hmem
      · rw [hacc]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem acc (List.mem_cons_of_mem hd hmem)

/-- Any trial returned by `selectBestTrial` is a member of the input list `rs`. -/
theorem selectBestTrial_mem (better : ℝ → ℝ → Bool) (rs : List RegisteredTrial)
    {best : RegisteredTrial} (h : selectBestTrial better rs = some best) :
    best ∈ rs := by
  cases rs with
  | nil => simp [selectBestTrial] at h
  | cons r tl =>
    simp only [selectBestTrial, Option.some.injEq] at h
    rw [← h]
    exact foldl_select_mem better tl r

/-- Helper: under higher-is-better score comparison, `foldl` achieves at least `acc.score` and
at least `r.score` for every `r ∈ rs`. -/
private theorem foldl_select_max_le (rs : List RegisteredTrial) (acc : RegisteredTrial) :
    acc.score ≤ (rs.foldl
      (fun best cur ↦ if decide (best.score < cur.score) then cur else best) acc).score ∧
    ∀ r ∈ rs, r.score ≤ (rs.foldl
      (fun best cur ↦ if decide (best.score < cur.score) then cur else best) acc).score := by
  induction rs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons]
    by_cases h : decide (acc.score < hd.score) = true
    · simp only [h, ↓reduceIte]
      have hlt : acc.score < hd.score := decide_eq_true_eq.mp h
      obtain ⟨ih1, ih2⟩ := ih hd
      refine ⟨le_trans hlt.le ih1, fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact ih1
      · exact ih2 r hmem
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hle : hd.score ≤ acc.score := not_lt.mp (fun hlt ↦ h (decide_eq_true hlt))
      obtain ⟨ih1, ih2⟩ := ih acc
      refine ⟨ih1, fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact le_trans hle ih1
      · exact ih2 r hmem

/-- Under higher-is-better score comparison (`fun a b ↦ decide (a < b)`), any trial selected by
`selectBestTrial` attains the maximum score among all registered trials in `rs`. -/
theorem le_score_selectBestTrial (rs : List RegisteredTrial) {best : RegisteredTrial}
    (h : selectBestTrial (fun a b ↦ decide (a < b)) rs = some best) :
    ∀ r ∈ rs, r.score ≤ best.score := by
  cases rs with
  | nil => simp [selectBestTrial] at h
  | cons hd tl =>
    simp only [selectBestTrial, Option.some.injEq] at h
    rw [← h]
    obtain ⟨h1, h2⟩ := foldl_select_max_le tl hd
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact h1
    · exact h2 r hmem

/-- Executes the post-optimization revisit phase starting from `bBest` and `t = [L_best^next, ...]`
across a finite list of post-optimization evaluations `(S_L, S_B, S_R)`. -/
def runRevisitPhase (sf ε : ℝ) : ℕ → TreeTriplet → List (ℝ × ℝ × ℝ) → ℕ
  | bBest, _, [] => bBest
  | bBest, t, (sL, sB, sR) :: rest =>
    if platRight sB sR ≤ ε then
      if platLeft sL sB ≤ ε then
        runRevisitPhase sf ε t.base (t.shiftLeft sf) rest
      else
        t.base
    else
      bBest

/-- If the revisit phase encounters `plat_R ≤ ε` and `plat_L > ε` (`sufficient`), it terminates
immediately returning `t.base`. -/
theorem runRevisitPhase_stop_sufficient (sf ε : ℝ) (bBest : ℕ) (t : TreeTriplet)
    (sL sB sR : ℝ) (rest : List (ℝ × ℝ × ℝ))
    (hR : platRight sB sR ≤ ε) (hL : ε < platLeft sL sB) :
    runRevisitPhase sf ε bBest t ((sL, sB, sR) :: rest) = t.base := by
  rw [runRevisitPhase, ite_eq_left hR, ite_eq_right (not_le_of_gt hL)]

/-- If the revisit phase encounters `plat_R > ε` (next plateau lost), it terminates immediately
returning the previously confirmed `bBest`. -/
theorem runRevisitPhase_stop_insufficient (sf ε : ℝ) (bBest : ℕ) (t : TreeTriplet)
    (sL sB sR : ℝ) (rest : List (ℝ × ℝ × ℝ))
    (hR : ε < platRight sB sR) :
    runRevisitPhase sf ε bBest t ((sL, sB, sR) :: rest) = bBest := by
  rw [runRevisitPhase, ite_eq_right (not_le_of_gt hR)]

/-- If the revisit phase encounters `plat_R ≤ ε` and `plat_L ≤ ε` (`excessive`), it updates `bBest`
to `t.base` and shifts left to `t.shiftLeft sf`. -/
theorem runRevisitPhase_step_excessive (sf ε : ℝ) (bBest : ℕ) (t : TreeTriplet)
    (sL sB sR : ℝ) (rest : List (ℝ × ℝ × ℝ))
    (hR : platRight sB sR ≤ ε) (hL : platLeft sL sB ≤ ε) :
    runRevisitPhase sf ε bBest t ((sL, sB, sR) :: rest) =
      runRevisitPhase sf ε t.base (t.shiftLeft sf) rest := by
  rw [runRevisitPhase, ite_eq_left hR, ite_eq_left hL]

/-- Helper: every element of `l` appears with some index in `l.zipIdx`. -/
private theorem exists_mem_zipIdx {α : Type*} (l : List α) {x : α} (hx : x ∈ l) :
    ∃ k, (x, k) ∈ l.zipIdx := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩⟩

/-- Helper: first projection of any member of `l.zipIdx` belongs to `l`. -/
private theorem mem_of_mem_zipIdx {α : Type*} {l : List α} {p : α × ℕ} (hp : p ∈ l.zipIdx) :
    p.1 ∈ l := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
  have hi' : i < l.length := by simpa using hi
  have h1 : (l.zipIdx[i]).1 = l[i] := by simp
  rw [← hget, h1]
  exact List.getElem_mem hi'

/-- Complete triplet-based OOB plateau search (`tune_rf_oob_plateau`), returning `none` if no trial
reaches a non-pruned plateau and `some output` otherwise. -/
def runPlateauSearch (T₀ : ℕ) (sf ε : ℝ) (better : ℝ → ℝ → Bool)
    (trials : List PlateauTrial) (revisitEvals : List (ℝ × ℝ × ℝ)) :
    Option PlateauSearchOutput :=
  let optRes := runOptimizationPhase T₀ sf ε trials
  match selectBestTrial better optRes.2 with
  | none => none
  | some best =>
    let finalTrees := runRevisitPhase sf ε best.triplet.base best.nextTriplet revisitEvals
    some { bestTrialIndex := best.trialIndex, bestScore := best.score, bestTrees := finalTrees }

/-- The triplet-based OOB plateau search returns `none` if and only if every trial in `trials` is
pruned (either by `SHOULD_PRUNE(S_R)` or by `plat_R > ε`). -/
theorem runPlateauSearch_eq_none_iff (T₀ : ℕ) (sf ε : ℝ) (better : ℝ → ℝ → Bool)
    (trials : List PlateauTrial) (revisitEvals : List (ℝ × ℝ × ℝ)) :
    runPlateauSearch T₀ sf ε better trials revisitEvals = none ↔
      ∀ tr ∈ trials,
        (platRight tr.oobBase tr.oobRight ≤ ε ∧ tr.shouldPrune = true) ∨
          ε < platRight tr.oobBase tr.oobRight := by
  rw [runPlateauSearch]
  cases hsel : selectBestTrial better (runOptimizationPhase T₀ sf ε trials).2 with
  | none =>
    simp only [true_iff]
    rw [selectBestTrial_eq_none_iff, runOptimizationPhase] at hsel
    have hfold := (foldl_opt_nil_iff sf ε trials.zipIdx (initTreeTriplet T₀ sf) []).mp hsel
    intro tr htr
    obtain ⟨k, hk⟩ := exists_mem_zipIdx trials htr
    exact hfold.2 (tr, k) hk
  | some best =>
    simp only [Option.some_ne_none, false_iff]
    have hne : (runOptimizationPhase T₀ sf ε trials).2 ≠ [] := by
      intro hempty
      rw [hempty, selectBestTrial] at hsel
      cases hsel
    rw [runOptimizationPhase] at hne
    intro hall
    exact hne ((foldl_opt_nil_iff sf ε trials.zipIdx (initTreeTriplet T₀ sf) []).mpr
      ⟨rfl, fun p hp ↦ hall p.1 (mem_of_mem_zipIdx hp)⟩)

/-- Concrete non-vacuity execution of `runPlateauSearch` on `sufficientTrialWitness`, confirming
that the algorithm registers the trial and returns `some` with `bestTrees = 100`. -/
theorem runPlateauSearch_witness_eq_some :
    runPlateauSearch 100 (3 / 2) (1 / 1000) (fun a b ↦ decide (a < b))
      [sufficientTrialWitness] [] =
      some (PlateauSearchOutput.mk 0 sufficientTrialWitness.oobBase 100) := by
  have hpR : platRight sufficientTrialWitness.oobBase sufficientTrialWitness.oobRight ≤
      1 / 1000 := by
    rw [platRight_def, sufficientTrialWitness_oobBase, sufficientTrialWitness_oobRight]
    norm_num
  have hpL : ¬(platLeft sufficientTrialWitness.oobLeft sufficientTrialWitness.oobBase ≤
      1 / 1000) := by
    rw [platLeft_def, sufficientTrialWitness_oobLeft, sufficientTrialWitness_oobBase]
    norm_num
  rw [runPlateauSearch, runOptimizationPhase]
  simp only [List.zipIdx_cons, List.zipIdx_nil, zero_add, List.foldl_cons, List.foldl_nil,
    optTrialStep_def, hpR, hpL, sufficientTrialWitness_shouldPrune, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, selectBestTrial, runRevisitPhase, initTreeTriplet]

/-! ### Signed vs. absolute rule drift-elimination analysis -/

/-- Helper: finite sum of `L²(P)` base-tree predictions is in `L²(P)`. -/
private theorem memLp_sum_rf {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (T : ℕ) (h : ℕ → Ω → 𝒳 → ℝ) (x : 𝒳)
    (hL2 : ∀ t : ℕ, MemLp (fun ω ↦ h t ω x) 2 P) :
    MemLp (fun ω ↦ ∑ t : Fin T, h t.1 ω x) 2 P := by
  have heq_sum : (fun ω ↦ ∑ t : Fin T, h t.1 ω x) =
      Finset.univ.sum (fun t : Fin T ↦ fun ω ↦ h t.1 ω x) := by
    ext ω
    simp
  rw [heq_sum]
  exact Finset.univ.sum_induction _ (fun f ↦ MemLp f 2 P) (fun f g hf hg ↦ hf.add hg)
    (memLp_const 0) (fun t _ ↦ hL2 t.1)

/-- Exact nested-forest covariance identity: for pairwise uncorrelated `L²` base trees
`h : ℕ → Ω → 𝒳 → ℝ` with common conditional variance `σ²` and any `1 ≤ T₁ ≤ T₂`, the conditional
covariance of the nested ensemble predictions `S_{T₁}` and `S_{T₂}` equals `σ² / T₂`. -/
theorem covariance_rfPrediction_nested {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {T₁ T₂ : ℕ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    (h : ℕ → Ω → 𝒳 → ℝ) (x : 𝒳) (σSq : ℝ)
    (hL2 : ∀ t : ℕ, MemLp (fun ω ↦ h t ω x) 2 P)
    (hUncorr : Pairwise (fun s t : ℕ ↦ cov[fun ω ↦ h s ω x, fun ω ↦ h t ω x; P] = 0))
    (hVar : ∀ t : ℕ, Var[fun ω ↦ h t ω x; P] = σSq) :
    cov[fun ω ↦ rfPrediction T₁ (fun t ↦ h t.1 ω) x,
        fun ω ↦ rfPrediction T₂ (fun t ↦ h t.1 ω) x; P] = σSq / (T₂ : ℝ) := by
  have hT₂ : 0 < T₂ := lt_of_lt_of_le hT₁ hT₁₂
  have hT₂_ne : (T₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT₂.ne'
  have h1 : (fun ω ↦ rfPrediction T₁ (fun t ↦ h t.1 ω) x) =
      fun ω ↦ (T₁ : ℝ)⁻¹ * ∑ t : Fin T₁, h t.1 ω x := by
    ext ω
    rw [rfPrediction_def, div_eq_inv_mul]
  have h2 : (fun ω ↦ rfPrediction T₂ (fun t ↦ h t.1 ω) x) =
      fun ω ↦ (T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, h t.1 ω x := by
    ext ω
    rw [rfPrediction_def, div_eq_inv_mul]
  rw [h1, h2, covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_left (fun t : Fin T₁ ↦ hL2 t.1) (memLp_sum_rf P T₂ h x hL2)]
  have hsum : (∑ s : Fin T₁, cov[fun ω ↦ h s.1 ω x, fun ω ↦ ∑ t : Fin T₂, h t.1 ω x; P]) =
      (T₁ : ℝ) * σSq := by
    have hinner : ∀ s : Fin T₁,
        cov[fun ω ↦ h s.1 ω x, fun ω ↦ ∑ t : Fin T₂, h t.1 ω x; P] = σSq := by
      intro s
      rw [covariance_fun_sum_right (fun t : Fin T₂ ↦ hL2 t.1) (hL2 s.1)]
      let s₂ : Fin T₂ := ⟨s.1, lt_of_lt_of_le s.2 hT₁₂⟩
      rw [Finset.sum_eq_single_of_mem s₂ (Finset.mem_univ s₂) fun t _ hts ↦ ?_]
      · rw [covariance_self (hL2 s.1).aemeasurable, hVar s.1]
      · exact hUncorr (fun hval ↦ hts (Fin.ext hval.symm))
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hT₁_ne : (T₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT₁.ne'
  field_simp [hT₁_ne, hT₂_ne]

/-- Zero covariance of successive nested-forest score increments: for pairwise uncorrelated `L²`
base trees `h` with common variance `σ²` and `1 ≤ L ≤ B ≤ R`, the increments `S_B - S_L` and
`S_R - S_B` satisfy `cov[S_B - S_L, S_R - S_B; P] = 0`. -/
theorem covariance_rfPrediction_increment_eq_zero {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {L B R : ℕ} (hL : 0 < L) (hLB : L ≤ B) (hBR : B ≤ R)
    (h : ℕ → Ω → 𝒳 → ℝ) (x : 𝒳) (σSq : ℝ)
    (hL2 : ∀ t : ℕ, MemLp (fun ω ↦ h t ω x) 2 P)
    (hUncorr : Pairwise (fun s t : ℕ ↦ cov[fun ω ↦ h s ω x, fun ω ↦ h t ω x; P] = 0))
    (hVar : ∀ t : ℕ, Var[fun ω ↦ h t ω x; P] = σSq) :
    cov[fun ω ↦ rfPrediction B (fun t ↦ h t.1 ω) x - rfPrediction L (fun t ↦ h t.1 ω) x,
        fun ω ↦ rfPrediction R (fun t ↦ h t.1 ω) x - rfPrediction B (fun t ↦ h t.1 ω) x;
      P] = 0 := by
  have hB : 0 < B := lt_of_lt_of_le hL hLB
  have hmem : ∀ T : ℕ, MemLp (fun ω ↦ rfPrediction T (fun t ↦ h t.1 ω) x) 2 P := fun T ↦ by
    have heq : (fun ω ↦ rfPrediction T (fun t ↦ h t.1 ω) x) =
        fun ω ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, h t.1 ω x := by
      ext ω
      rw [rfPrediction_def, div_eq_inv_mul]
    rw [heq]
    exact (memLp_sum_rf P T h x hL2).const_mul _
  let fL : Ω → ℝ := fun ω ↦ rfPrediction L (fun t ↦ h t.1 ω) x
  let fB : Ω → ℝ := fun ω ↦ rfPrediction B (fun t ↦ h t.1 ω) x
  let fR : Ω → ℝ := fun ω ↦ rfPrediction R (fun t ↦ h t.1 ω) x
  change cov[fB - fL, fR - fB; P] = 0
  rw [covariance_sub_left (hmem B) (hmem L) ((hmem R).sub (hmem B)),
    covariance_sub_right (hmem B) (hmem R) (hmem B),
    covariance_sub_right (hmem L) (hmem R) (hmem B),
    covariance_rfPrediction_nested P hB hBR h x σSq hL2 hUncorr hVar,
    covariance_rfPrediction_nested P hB le_rfl h x σSq hL2 hUncorr hVar,
    covariance_rfPrediction_nested P hL (le_trans hLB hBR) h x σSq hL2 hUncorr hVar,
    covariance_rfPrediction_nested P hL hLB h x σSq hL2 hUncorr hVar]
  ring

/-- Signed triplet decision rule using signed relative differences `d_L = (S_B - S_L) / S_B` and
`d_R = (S_R - S_B) / S_B` without absolute values. -/
def signedAction (ε dL dR : ℝ) : TripletAction :=
  if dR ≤ ε then
    if dL ≤ ε then .shiftLeft else .stay
  else
    .shiftRight

/-- Absolute triplet decision rule using `|d_L|` and `|d_R|`. -/
def absAction (ε dL dR : ℝ) : TripletAction :=
  if |dR| ≤ ε then
    if |dL| ≤ ε then .shiftLeft else .stay
  else
    .shiftRight

/-- Taking absolute values makes the triplet update rule completely invariant under simultaneous
sign flip `(d_L, d_R) ↦ (-d_L, -d_R)` for every tolerance `ε`. -/
@[simp, grind =]
theorem absAction_neg_neg (ε dL dR : ℝ) :
    absAction ε (-dL) (-dR) = absAction ε dL dR := by
  simp [absAction, abs_neg]

/-- Under independent continuous mean-zero symmetric fluctuations `D_L, D_R` around
`S_L = S_B = S_R` at `ε = 0`, the signed rule triggers a right shift with probability `1/2`, stays
with probability `1/4`, and triggers a left shift with probability `1/4` (a net upward drift of
`1/4`). -/
theorem signedAction_drift_probabilities {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {D_L D_R : Ω → ℝ}
    (hL_meas : Measurable D_L) (hR_meas : Measurable D_R)
    (hIndep : IndepFun D_L D_R P)
    (hL_pos : P.real {ω | 0 < D_L ω} = 1 / 2)
    (hL_nonpos : P.real {ω | D_L ω ≤ 0} = 1 / 2)
    (hR_pos : P.real {ω | 0 < D_R ω} = 1 / 2)
    (hR_nonpos : P.real {ω | D_R ω ≤ 0} = 1 / 2) :
    P.real {ω | signedAction 0 (D_L ω) (D_R ω) = .shiftRight} = 1 / 2 ∧
      P.real {ω | signedAction 0 (D_L ω) (D_R ω) = .stay} = 1 / 4 ∧
      P.real {ω | signedAction 0 (D_L ω) (D_R ω) = .shiftLeft} = 1 / 4 := by
  have h_sr : {ω | signedAction 0 (D_L ω) (D_R ω) = .shiftRight} = {ω | 0 < D_R ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, signedAction]
    split_ifs with hR hL <;> simp_all [not_le]
  have h_st : {ω | signedAction 0 (D_L ω) (D_R ω) = .stay} =
      {ω | D_L ω ≤ 0}ᶜ ∩ {ω | D_R ω ≤ 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, signedAction]
    split_ifs with hR hL <;> simp_all [and_comm]
  have h_sl : {ω | signedAction 0 (D_L ω) (D_R ω) = .shiftLeft} =
      {ω | D_L ω ≤ 0} ∩ {ω | D_R ω ≤ 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, signedAction]
    split_ifs with hR hL <;> simp_all
  have hmL_nonpos : MeasurableSet {ω | D_L ω ≤ 0} := hL_meas measurableSet_Iic
  have hmR_nonpos : MeasurableSet {ω | D_R ω ≤ 0} := hR_meas measurableSet_Iic
  have hind_nonpos : P ({ω | D_L ω ≤ 0} ∩ {ω | D_R ω ≤ 0}) =
      P {ω | D_L ω ≤ 0} * P {ω | D_R ω ≤ 0} :=
    hIndep.measure_inter_preimage_eq_mul (Set.Iic 0) (Set.Iic 0)
      measurableSet_Iic measurableSet_Iic
  have hind_stay : P ({ω | D_L ω ≤ 0}ᶜ ∩ {ω | D_R ω ≤ 0}) =
      P {ω | D_L ω ≤ 0}ᶜ * P {ω | D_R ω ≤ 0} := by
    have hc : ({ω | D_L ω ≤ 0}ᶜ : Set Ω) = D_L ⁻¹' (Set.Iic 0)ᶜ := rfl
    have hr : ({ω | D_R ω ≤ 0} : Set Ω) = D_R ⁻¹' Set.Iic 0 := rfl
    rw [hc, hr]
    exact hIndep.measure_inter_preimage_eq_mul (Set.Iic 0)ᶜ (Set.Iic 0)
      measurableSet_Iic.compl measurableSet_Iic
  refine ⟨?_, ?_, ?_⟩
  · rw [h_sr, hR_pos]
  · rw [h_st, measureReal_def, hind_stay, ENNReal.toReal_mul]
    have hc_eq : {ω | D_L ω ≤ 0}ᶜ = {ω | 0 < D_L ω} := by
      ext ω
      simp [not_le]
    rw [hc_eq, ← measureReal_def, ← measureReal_def, hL_pos, hR_nonpos]
    norm_num
  · rw [h_sl, measureReal_def, hind_nonpos, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, hL_nonpos, hR_nonpos]
    norm_num

/-- Concrete probability-space witness on `[0, 1] × [0, 1]` under Lebesgue product measure
instantiating `signedAction_drift_probabilities` via centered uniform perturbations
`D_L(u, v) = u - 1/2`, `D_R(u, v) = v - 1/2`. -/
theorem signedAction_drift_uniform_witness :
    let P : Measure (ℝ × ℝ) :=
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1))
    P.real {ω : ℝ × ℝ | signedAction 0 (ω.1 - 1 / 2) (ω.2 - 1 / 2) = .shiftRight} = 1 / 2 ∧
      P.real {ω : ℝ × ℝ | signedAction 0 (ω.1 - 1 / 2) (ω.2 - 1 / 2) = .stay} = 1 / 4 ∧
      P.real {ω : ℝ × ℝ | signedAction 0 (ω.1 - 1 / 2) (ω.2 - 1 / 2) = .shiftLeft} = 1 / 4 := by
  intro P
  let μ : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, Real.volume_Icc]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have : IsProbabilityMeasure P := inferInstance
  have hIndep : IndepFun (fun ω : ℝ × ℝ ↦ ω.1 - 1 / 2) (fun ω : ℝ × ℝ ↦ ω.2 - 1 / 2) P := by
    have hcoord := indepFun_prod₀ (μ := μ) (ν := μ) aemeasurable_id aemeasurable_id
    exact hcoord.comp (measurable_id.sub_const (1 / 2)) (measurable_id.sub_const (1 / 2))
  have h_half_pos : ∀ f : ℝ × ℝ → ℝ, (f = fun ω ↦ ω.1 - 1 / 2) ∨ (f = fun ω ↦ ω.2 - 1 / 2) →
      P.real {ω | 0 < f ω} = 1 / 2 := by
    intro f hf
    rcases hf with rfl | rfl
    · have hset : {ω : ℝ × ℝ | 0 < ω.1 - 1 / 2} = Set.Ioi (1 / 2 : ℝ) ×ˢ Set.univ := by
        ext ⟨x, y⟩
        simp [sub_pos]
      rw [hset, measureReal_def, Measure.prod_prod, hμ_univ, mul_one]
      have hinter : Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 / 2) 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
      rw [Measure.restrict_apply measurableSet_Ioi, hinter, Real.volume_Ioc]
      norm_num
    · have hset : {ω : ℝ × ℝ | 0 < ω.2 - 1 / 2} = Set.univ ×ˢ Set.Ioi (1 / 2 : ℝ) := by
        ext ⟨x, y⟩
        simp [sub_pos]
      rw [hset, measureReal_def, Measure.prod_prod, hμ_univ, one_mul]
      have hinter : Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 / 2) 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
      rw [Measure.restrict_apply measurableSet_Ioi, hinter, Real.volume_Ioc]
      norm_num
  have h_half_nonpos : ∀ f : ℝ × ℝ → ℝ,
      (f = fun ω ↦ ω.1 - 1 / 2) ∨ (f = fun ω ↦ ω.2 - 1 / 2) →
      P.real {ω | f ω ≤ 0} = 1 / 2 := by
    intro f hf
    have hcomp : {ω | f ω ≤ 0} = {ω | 0 < f ω}ᶜ := by
      ext ω
      simp [not_lt]
    have hm : MeasurableSet {ω | 0 < f ω} := by
      rcases hf with rfl | rfl
      · exact (measurable_fst.sub_const _) measurableSet_Ioi
      · exact (measurable_snd.sub_const _) measurableSet_Ioi
    rw [hcomp, measureReal_compl hm, measureReal_def, measure_univ, ENNReal.toReal_one,
      h_half_pos f hf]
    norm_num
  exact signedAction_drift_probabilities P
    (measurable_fst.sub_const _) (measurable_snd.sub_const _) hIndep
    (h_half_pos _ (Or.inl rfl)) (h_half_nonpos _ (Or.inl rfl))
    (h_half_pos _ (Or.inr rfl)) (h_half_nonpos _ (Or.inr rfl))

private theorem optTrialStep_snd_eq_some_imp {sf ε : ℝ} {k : ℕ} {t : TreeTriplet}
    {tr : PlateauTrial} {r : RegisteredTrial} (h : (optTrialStep sf ε k t tr).2 = some r) :
    platRight tr.oobBase tr.oobRight ≤ ε ∧
      tr.shouldPrune = false ∧
      r.trialIndex = k ∧
      r.score = tr.oobBase := by
  rw [optTrialStep_def] at h
  dsimp only at h
  by_cases hR : platRight tr.oobBase tr.oobRight ≤ ε
  · rw [ite_eq_left hR] at h
    cases hP : tr.shouldPrune
    · rw [hP] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨hR, rfl, rfl, rfl⟩
    · rw [hP] at h
      simp at h
  · rw [ite_eq_right hR] at h
    simp at h

private theorem foldl_opt_mem_spec (sf ε : ℝ)
    (indexed : List (PlateauTrial × ℕ)) (t₀ : TreeTriplet) (acc : List RegisteredTrial)
    (r : RegisteredTrial)
    (hr : r ∈ (indexed.foldl (fun (st : TreeTriplet × List RegisteredTrial) ⟨tr, k⟩ ↦
        let res := optTrialStep sf ε k st.1 tr
        match res.2 with
        | none => (res.1, st.2)
        | some reg => (res.1, st.2 ++ [reg])) (t₀, acc)).2) :
    r ∈ acc ∨ ∃ tr, (tr, r.trialIndex) ∈ indexed ∧
      platRight tr.oobBase tr.oobRight ≤ ε ∧
      tr.shouldPrune = false ∧
      r.score = tr.oobBase := by
  induction indexed generalizing t₀ acc with
  | nil =>
    exact Or.inl hr
  | cons hd tl ih =>
    rcases hd with ⟨tr, k⟩
    rw [List.foldl_cons] at hr
    dsimp only at hr
    cases hres : (optTrialStep sf ε k t₀ tr).2 with
    | none =>
      rw [hres] at hr
      rcases ih (optTrialStep sf ε k t₀ tr).1 acc hr with hacc | ⟨tr', hmem, hpR, hpr, hsc⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨tr', List.mem_cons_of_mem _ hmem, hpR, hpr, hsc⟩
    | some reg =>
      rw [hres] at hr
      rcases ih (optTrialStep sf ε k t₀ tr).1 (acc ++ [reg]) hr with
          hacc | ⟨tr', hmem, hpR, hpr, hsc⟩
      · rcases List.mem_append.mp hacc with hacc' | hreg
        · exact Or.inl hacc'
        · rw [← List.mem_singleton.mp hreg] at hres
          obtain ⟨hpR, hpr, hk, hsc⟩ := optTrialStep_snd_eq_some_imp hres
          exact Or.inr ⟨tr, hk ▸ List.mem_cons_self, hpR, hpr, hsc⟩
      · exact Or.inr ⟨tr', List.mem_cons_of_mem _ hmem, hpR, hpr, hsc⟩

/-- Every trial `r` registered by `runOptimizationPhase` has an in-bounds index
`r.trialIndex < trials.length` and corresponds to a non-pruned trial `trials[r.trialIndex]`
satisfying the right-side plateau condition `platRight ≤ ε` with `r.score = oobBase`. -/
theorem mem_runOptimizationPhase_spec (T₀ : ℕ) (sf ε : ℝ) (trials : List PlateauTrial)
    {r : RegisteredTrial} (hr : r ∈ (runOptimizationPhase T₀ sf ε trials).2) :
    ∃ hlt : r.trialIndex < trials.length,
      platRight trials[r.trialIndex].oobBase trials[r.trialIndex].oobRight ≤ ε ∧
      trials[r.trialIndex].shouldPrune = false ∧
      r.score = trials[r.trialIndex].oobBase := by
  rw [runOptimizationPhase] at hr
  rcases foldl_opt_mem_spec sf ε trials.zipIdx (initTreeTriplet T₀ sf) [] r hr with
      hnil | ⟨tr, hmem, hpR, hpr, hsc⟩
  · cases hnil
  · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hi_len : i < trials.length := by simpa using hi
    have hfst : trials[i] = tr := by
      have h1 : (trials.zipIdx[i]).1 = trials[i] := by simp
      exact h1.symm.trans (Prod.ext_iff.mp hget).1
    have hsnd : i = r.trialIndex := by
      have h2 : (trials.zipIdx[i]).2 = i := by simp
      exact h2.symm.trans (Prod.ext_iff.mp hget).2
    subst hsnd hfst
    exact ⟨hi_len, hpR, hpr, hsc⟩

/-- Whenever `runPlateauSearch` succeeds (`= some out`), there exists a registered trial `best`
selected from `(runOptimizationPhase T₀ sf ε trials).2` whose index `best.trialIndex` is in bounds
for `trials`, whose trial satisfied `platRight ≤ ε` and `shouldPrune = false`, whose score is
maximal among all registered trials (for `better = fun a b ↦ decide (a < b)`), and whose revisit
trace yields `out.bestTrees`. -/
theorem runPlateauSearch_eq_some_spec (T₀ : ℕ) (sf ε : ℝ)
    (trials : List PlateauTrial) (revisitEvals : List (ℝ × ℝ × ℝ))
    {out : PlateauSearchOutput}
    (h : runPlateauSearch T₀ sf ε (fun a b ↦ decide (a < b)) trials revisitEvals = some out) :
    ∃ best ∈ (runOptimizationPhase T₀ sf ε trials).2,
      (∃ hlt : best.trialIndex < trials.length,
        platRight trials[best.trialIndex].oobBase trials[best.trialIndex].oobRight ≤ ε ∧
        trials[best.trialIndex].shouldPrune = false ∧
        best.score = trials[best.trialIndex].oobBase) ∧
      (∀ r ∈ (runOptimizationPhase T₀ sf ε trials).2, r.score ≤ best.score) ∧
      out =
        { bestTrialIndex := best.trialIndex
          bestScore := best.score
          bestTrees := runRevisitPhase sf ε best.triplet.base best.nextTriplet revisitEvals } := by
  rw [runPlateauSearch] at h
  cases hsel : selectBestTrial (fun a b ↦ decide (a < b))
      (runOptimizationPhase T₀ sf ε trials).2 with
  | none =>
    rw [hsel] at h
    cases h
  | some best =>
    rw [hsel, Option.some.injEq] at h
    have hmem := selectBestTrial_mem _ _ hsel
    exact ⟨best, hmem, mem_runOptimizationPhase_spec T₀ sf ε trials hmem,
      le_score_selectBestTrial _ hsel, h.symm⟩

end Papers.arxiv_2606_03549
