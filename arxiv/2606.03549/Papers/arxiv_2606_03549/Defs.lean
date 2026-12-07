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

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.NormNum

/-!
# Core Data Structures and Relative Plateau Statistics for Triplet Search

This module defines the foundational data structures and relative difference statistics used in the
triplet-based out-of-bag (OOB) plateau search algorithm from Porvatov, Dukhovny, and Lange,
*How Many Trees in a Random Forest? A Revisited Approach With Plateau Search and Optuna
Integration* (`arXiv:2606.03549v2`, Section 3.1).

## Main declarations

- `Papers.«arxiv-2606.03549».PlateauRegime`: the four plateau regimes (`insufficient`, `sufficient`,
  `excessive`, `anomalous`) partitioning relative left/right score changes.
- `Papers.«arxiv-2606.03549».TripletAction`: the three triplet update actions (`shiftRight`,
  `stay`, `shiftLeft`).
- `Papers.«arxiv-2606.03549».RealTriplet`: real-valued triplet `(left, base, right)` of ensemble
  sizes.
- `Papers.«arxiv-2606.03549».TreeTriplet`: integer-valued triplet `(left, base, right)` of tree
  counts.
- `Papers.«arxiv-2606.03549».PlateauTrial`: per-trial OOB evaluations `(oobLeft, oobBase,
  oobRight)` and external pruner signal.
- `Papers.«arxiv-2606.03549».RegisteredTrial`: registered non-pruned trial storing its objective
  score `S_B`, evaluation triplet `[L_k, B_k, R_k]`, and next triplet `[L_k^next, B_k^next,
  R_k^next]`.
- `Papers.«arxiv-2606.03549».PlateauSearchOutput`: non-null output of the plateau search
  algorithm.
- `Papers.«arxiv-2606.03549».platLeft`, `Papers.«arxiv-2606.03549».platRight`: relative OOB
  plateau differences `|S_B - S_L| / |S_B|` and `|S_R - S_B| / |S_B|`.

## Source correspondence

- `main.tex`:
  - Section 3.1 (`\label{fig:plateau}`, `\label{alg:tune_rf_oob_plateau}`, `\eqref{plat_L_R}`).
-/

@[expose] public section

namespace Papers.arxiv_2606_03549

/-- The four decision regimes for the current tree-count triplet `(L, B, R)` based on the left
and right relative OOB plateau statistics `plat_L` and `plat_R`. -/
inductive PlateauRegime : Type
  | insufficient
  | sufficient
  | excessive
  | anomalous
  deriving DecidableEq, Repr

/-- The three update actions applied to the tree-count triplet `(L, B, R)`. -/
inductive TripletAction : Type
  | shiftRight
  | stay
  | shiftLeft
  deriving DecidableEq, Repr

/-- A continuous triplet `(L, B, R)` of ensemble sizes. -/
@[ext]
structure RealTriplet : Type where
  /-- Left ensemble size `L = B / sf`. -/
  left : ℝ
  /-- Central baseline ensemble size `B`. -/
  base : ℝ
  /-- Right ensemble size `R = B * sf`. -/
  right : ℝ

/-- An integer triplet `(L, B, R)` of Random Forest tree counts after nearest-integer rounding. -/
@[ext]
structure TreeTriplet : Type where
  /-- Left tree count `L`. -/
  left : ℕ
  /-- Central baseline tree count `B`. -/
  base : ℕ
  /-- Right tree count `R`. -/
  right : ℕ

/-- Observed OOB evaluations and external pruner signal in a single HPO trial. -/
@[ext]
structure PlateauTrial : Type where
  /-- OOB score `S_L` at the left ensemble size `L`. -/
  oobLeft : ℝ
  /-- OOB score `S_B` at the central ensemble size `B`. -/
  oobBase : ℝ
  /-- OOB score `S_R` at the right ensemble size `R`. -/
  oobRight : ℝ
  /-- External pruner decision `SHOULD_PRUNE(S_R)`. -/
  shouldPrune : Bool

/-- A non-pruned trial registered during the optimization phase of plateau search. -/
@[ext]
structure RegisteredTrial : Type where
  /-- One-based or zero-based trial index `k`. -/
  trialIndex : ℕ
  /-- Objective score `Score_k = S_B` reported for the trial. -/
  score : ℝ
  /-- Triplet `[L_k, B_k, R_k]` evaluated during trial `k`. -/
  triplet : TreeTriplet
  /-- Updated triplet `[L_k^next, B_k^next, R_k^next]` saved after trial `k`. -/
  nextTriplet : TreeTriplet

/-- Non-null output returned by the triplet-based OOB plateau search algorithm. -/
@[ext]
structure PlateauSearchOutput : Type where
  /-- Index `k_best` of the best registered trial. -/
  bestTrialIndex : ℕ
  /-- OOB score `Score_{k_best}` of the best registered trial. -/
  bestScore : ℝ
  /-- Final selected number of trees `T = B_best`. -/
  bestTrees : ℕ

/-- Left relative OOB score difference `plat_L = |S_B - S_L| / |S_B|`. -/
noncomputable def platLeft (sL sB : ℝ) : ℝ :=
  |sB - sL| / |sB|

/-- Right relative OOB score difference `plat_R = |S_R - S_B| / |S_B|`. -/
noncomputable def platRight (sB sR : ℝ) : ℝ :=
  |sR - sB| / |sB|

/-- Unfolding formula for `platLeft`. -/
theorem platLeft_def (sL sB : ℝ) : platLeft sL sB = |sB - sL| / |sB| := rfl

/-- Unfolding formula for `platRight`. -/
theorem platRight_def (sB sR : ℝ) : platRight sB sR = |sR - sB| / |sB| := rfl

/-- Alternative form `|(S_B - S_L) / S_B|` for `platLeft`. -/
@[simp, grind =]
theorem platLeft_eq_abs_div (sL sB : ℝ) : platLeft sL sB = |(sB - sL) / sB| := by
  rw [platLeft_def, abs_div]

/-- Alternative form `|(S_R - S_B) / S_B|` for `platRight`. -/
@[simp, grind =]
theorem platRight_eq_abs_div (sB sR : ℝ) : platRight sB sR = |(sR - sB) / sB| := by
  rw [platRight_def, abs_div]

/-- Symmetry of the numerator `|S_B - S_L| = |S_L - S_B|` in `platLeft`. -/
theorem platLeft_eq_abs_sub_comm (sL sB : ℝ) : platLeft sL sB = |sL - sB| / |sB| := by
  rw [platLeft_def, abs_sub_comm]

/-- `platLeft` is nonnegative for all real scores. -/
theorem platLeft_nonneg (sL sB : ℝ) : 0 ≤ platLeft sL sB := by
  rw [platLeft_def]
  positivity

/-- `platRight` is nonnegative for all real scores. -/
theorem platRight_nonneg (sB sR : ℝ) : 0 ≤ platRight sB sR := by
  rw [platRight_def]
  positivity

/-- Concrete default real triplet at `(T_0 = 100, sf = 3/2)`. -/
noncomputable def defaultRealTriplet : RealTriplet :=
  { left := 200 / 3, base := 100, right := 150 }

/-- Concrete default integer triplet at `(T_0 = 100, sf = 3/2)`. -/
def defaultTreeTriplet : TreeTriplet :=
  { left := 67, base := 100, right := 150 }

/-- Concrete non-degenerate trial witness entering the `sufficient` regime at `ε = 10⁻³`. -/
noncomputable def sufficientTrialWitness : PlateauTrial :=
  { oobLeft := 0.780, oobBase := 0.784, oobRight := 0.7842, shouldPrune := false }

/-- Left OOB score of `sufficientTrialWitness`. -/
@[simp, grind =]
theorem sufficientTrialWitness_oobLeft : sufficientTrialWitness.oobLeft = 0.780 := rfl

/-- Central OOB score of `sufficientTrialWitness`. -/
@[simp, grind =]
theorem sufficientTrialWitness_oobBase : sufficientTrialWitness.oobBase = 0.784 := rfl

/-- Right OOB score of `sufficientTrialWitness`. -/
@[simp, grind =]
theorem sufficientTrialWitness_oobRight : sufficientTrialWitness.oobRight = 0.7842 := rfl

/-- Pruner flag of `sufficientTrialWitness`. -/
@[simp, grind =]
theorem sufficientTrialWitness_shouldPrune : sufficientTrialWitness.shouldPrune = false := rfl

/-- Concrete registered-trial witness corresponding to `sufficientTrialWitness`. -/
noncomputable def registeredTrialWitness : RegisteredTrial :=
  { trialIndex := 0
    score := sufficientTrialWitness.oobBase
    triplet := defaultTreeTriplet
    nextTriplet := defaultTreeTriplet }

/-- Concrete output witness for `registeredTrialWitness`. -/
noncomputable def searchOutputWitness : PlateauSearchOutput :=
  { bestTrialIndex := registeredTrialWitness.trialIndex
    bestScore := registeredTrialWitness.score
    bestTrees := registeredTrialWitness.triplet.base }

end Papers.arxiv_2606_03549
