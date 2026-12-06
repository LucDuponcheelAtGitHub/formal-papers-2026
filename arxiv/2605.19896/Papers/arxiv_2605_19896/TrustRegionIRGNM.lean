module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger, Thomas
   Schuster, "Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
   Materials", arXiv:2605.19896 (v1), https://arxiv.org/abs/2605.19896. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import PaperLib.Optimization.TrustRegion.SubspaceUpdate
public import Papers.arxiv_2605_19896.ReducedBasisModel

import Mathlib.Analysis.Matrix.PosDef

/-!
# Trust-Region IRGNM, Adaptive Basis Enrichment, and POD Bridge (`arXiv:2605.19896v1`)

Formalization of the radius-based reduced-basis trust-region framework, adaptive Gram-orthonormal
reduced-basis enrichment, POD snapshot compression bridge, and outer TR-IRGNM iteration from
Section 4 and Section 4.1 of *Adaptive Reduced-Basis Trust-Region
Methods for Defect Identification in Elastic Materials* (`arXiv:2605.19896v1`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_19896.trustRegionSet`, `Papers.arxiv_2605_19896.mem_trustRegionSet_self`,
  `Papers.arxiv_2605_19896.isClosed_trustRegionSet`,
  `Papers.arxiv_2605_19896.convex_trustRegionSet`,
  `Papers.arxiv_2605_19896.isCompact_trustRegionSet`,
  `Papers.arxiv_2605_19896.continuousOn_romJ_of_posSemidef`,
  `Papers.arxiv_2605_19896.exists_trustRegion_minimizer`: radius-based reduced trust region and
  subproblem well-posedness (`\eqref{eq:TR_Problem}`).
* `Papers.arxiv_2605_19896.fomDiscrepancyHolds`,
  `Papers.arxiv_2605_19896.romDiscrepancyHolds`,
  `Papers.arxiv_2605_19896.trialDecayHolds`,
  `Papers.arxiv_2605_19896.agreementRatio`,
  `Papers.arxiv_2605_19896.updateRadius`,
  `Papers.arxiv_2605_19896.updateRadiusGe`: discrepancy principles, acceptance criterion,
  agreement ratio, and trust-region radius update (`main.tex:1032-1082`, `1133-1143`).
* `Papers.arxiv_2605_19896.gramOrthonormalDim`,
  `Papers.arxiv_2605_19896.gramOrthonormalMatrix`,
  `Papers.arxiv_2605_19896.initRBData`, `Papers.arxiv_2605_19896.enrichRBData`,
  `Papers.arxiv_2605_19896.first_order_consistency_initRBData`,
  `Papers.arxiv_2605_19896.first_order_consistency_enrichRBData`: Gram-orthonormal basis
  builders, nested enrichment, and exact first-order surrogate consistency
  (`\eqref{eq:tr_compliance_cond}`).
* `Papers.arxiv_2605_19896.podBasis_orthonormal_and_residual_le`,
  `Papers.arxiv_2605_19896.mWeightedPodMatrix`,
  `Papers.arxiv_2605_19896.mWeightedPod_orthonormal_and_residual_le`: POD snapshot compression
  bridge in `EuclideanSpace` and `M_V`-weighted discrete state space (`main.tex:1119-1120`).
* `Papers.arxiv_2605_19896.TRIRGNMConfig`, `Papers.arxiv_2605_19896.TRIRGNMState`,
  `Papers.arxiv_2605_19896.trIRGNMStep`, `Papers.arxiv_2605_19896.trIRGNMIter`,
  `Papers.arxiv_2605_19896.trIRGNMIter_invariant`,
  `Papers.arxiv_2605_19896.trIRGNMIter_fomJ_antitone`,
  `Papers.arxiv_2605_19896.trIRGNMIter_eta_consecutive_reject`,
  `Papers.arxiv_2605_19896.trIRGNMIter_stopping_stable`: outer Algorithm 1 iteration, invariants,
  monotone descent, geometric contraction on rejections, and discrepancy stopping stability.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19896v1`), Section 4
(`\label{sec:TR_IRGNM}`, lines 1023-1083), Section 4.1 (`\label{ssec:enrichement}`, lines
1084-1120), and Algorithm 1 (`\label{algo:TR_IRGNM}`, lines 1121-1148).

## Formalization Notes

None (we document and cover both the non-strict enlargement threshold `\varrho^{(i)} \ge \beta_2`
at `main.tex:1079` via `updateRadiusGe` and the strict threshold `\varrho^{(i)} > \beta_2` in
Algorithm 1 at `main.tex:1138` via `updateRadius`, and use `M_V`-orthogonal projection
`RBData.ofProjInit` for the initial reduced state as in `ReducedBasisModel.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open Matrix PaperLib
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Radius-Based Trust Region, Subproblem Well-Posedness & Discrepancy Principles -/

section TrustRegionAndPrinciples

/-- Radius-based reduced trust-region set
`T^{(i)} := \{ q_r \in Q_{\mathrm{ad},r} \mid \|q_r - q_{\mathrm{center}}\| \le \eta \}`
(`main.tex:1045`). Under `IsOrthonormalRB F R`, `M_{Q,r} = I_{n_Q}` so the `Q_r`-norm is the
Euclidean norm `‖·‖` on `Q_h R.n_Q`. -/
def trustRegionSet (F : FOMData) (R : RBData F) (Qad_h : Set (Q_h F.N_Q))
    (q_center : Q_h R.n_Q) (η : ℝ) : Set (Q_h R.n_Q) :=
  {q_r ∈ Qad_r F R Qad_h | ‖q_r - q_center‖ ≤ η}

lemma trustRegionSet_def (F : FOMData) (R : RBData F) (Qad_h : Set (Q_h F.N_Q))
    (q_center : Q_h R.n_Q) (η : ℝ) :
    trustRegionSet F R Qad_h q_center η = {q_r ∈ Qad_r F R Qad_h | ‖q_r - q_center‖ ≤ η} := by
  rfl

@[simp] lemma mem_trustRegionSet_iff (F : FOMData) (R : RBData F) (Qad_h : Set (Q_h F.N_Q))
    (q_center : Q_h R.n_Q) (η : ℝ) (q_r : Q_h R.n_Q) :
    q_r ∈ trustRegionSet F R Qad_h q_center η ↔
      q_r ∈ Qad_r F R Qad_h ∧ ‖q_r - q_center‖ ≤ η := by rfl

/-- Characterization of `trustRegionSet` in terms of the full-order `M_Q`-norm of the lifted
displacement under `IsOrthonormalRB F R`. -/
theorem mem_trustRegionSet_iff_mNormSq {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R)
    (Qad_h : Set (Q_h F.N_Q)) (q_center : Q_h R.n_Q) {η : ℝ} (hη : 0 ≤ η) (q_r : Q_h R.n_Q) :
    q_r ∈ trustRegionSet F R Qad_h q_center η ↔
      q_r ∈ Qad_r F R Qad_h ∧ mNormSq F.M_Q (R.liftQ (q_r - q_center)).ofLp ≤ η ^ 2 := by
  rw [mem_trustRegionSet_iff, mNormSq_M_Q_liftQ_eq_norm_sq hR]
  exact and_congr_right fun _ ↦ (sq_le_sq₀ (norm_nonneg _) hη).symm

/-- The trust-region center belongs to `trustRegionSet` whenever it is reduced-admissible and
`0 ≤ η` (`main.tex:1117`). -/
theorem mem_trustRegionSet_self {F : FOMData} {R : RBData F} {Qad_h : Set (Q_h F.N_Q)}
    {q_center : Q_h R.n_Q} (hq : q_center ∈ Qad_r F R Qad_h) {η : ℝ} (hη : 0 ≤ η) :
    q_center ∈ trustRegionSet F R Qad_h q_center η :=
  ⟨hq, by simpa only [sub_self, norm_zero] using hη⟩

/-- Nonemptiness of `trustRegionSet` when the center lies in `Qad_r` and `0 ≤ η`. -/
theorem nonempty_trustRegionSet {F : FOMData} {R : RBData F} {Qad_h : Set (Q_h F.N_Q)}
    {q_center : Q_h R.n_Q} (hq : q_center ∈ Qad_r F R Qad_h) {η : ℝ} (hη : 0 ≤ η) :
    (trustRegionSet F R Qad_h q_center η).Nonempty :=
  ⟨q_center, mem_trustRegionSet_self hq hη⟩

private lemma trustRegionSet_eq_inter (F : FOMData) (R : RBData F) (Qad_h : Set (Q_h F.N_Q))
    (q_center : Q_h R.n_Q) (η : ℝ) :
    trustRegionSet F R Qad_h q_center η = Qad_r F R Qad_h ∩ Metric.closedBall q_center η := by
  ext q_r
  simp only [mem_trustRegionSet_iff, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]

/-- Closedness of `trustRegionSet` when `Qad_h` is closed. -/
theorem isClosed_trustRegionSet {F : FOMData} (R : RBData F) {Qad_h : Set (Q_h F.N_Q)}
    (hclosed : IsClosed Qad_h) (q_center : Q_h R.n_Q) (η : ℝ) :
    IsClosed (trustRegionSet F R Qad_h q_center η) := by
  rw [trustRegionSet_eq_inter]
  exact (isClosed_Qad_r R hclosed).inter Metric.isClosed_closedBall

/-- Convexity of `trustRegionSet` when `Qad_h` is convex. -/
theorem convex_trustRegionSet {F : FOMData} (R : RBData F) {Qad_h : Set (Q_h F.N_Q)}
    (hconv : Convex ℝ Qad_h) (q_center : Q_h R.n_Q) (η : ℝ) :
    Convex ℝ (trustRegionSet F R Qad_h q_center η) := by
  rw [trustRegionSet_eq_inter]
  exact (convex_Qad_r R hconv).inter (convex_closedBall q_center η)

/-- Compactness of `trustRegionSet` when `Qad_h` is closed (using finite dimensionality of
`Q_h R.n_Q`). -/
theorem isCompact_trustRegionSet {F : FOMData} (R : RBData F) {Qad_h : Set (Q_h F.N_Q)}
    (hclosed : IsClosed Qad_h) (q_center : Q_h R.n_Q) (η : ℝ) :
    IsCompact (trustRegionSet F R Qad_h q_center η) := by
  rw [trustRegionSet_eq_inter]
  exact (isCompact_closedBall q_center η).inter_left (isClosed_Qad_r R hclosed)

/-- Continuity of `romJ F R` at any `q_r` where `A_r F R q_r` is positive semidefinite, under
`IsWellPosedFOM F` and `IsOrthonormalRB F R`. -/
theorem continuousAt_romJ_of_posSemidef {F : FOMData} (hF : IsWellPosedFOM F)
    {R : RBData F} (hR : IsOrthonormalRB F R) {q_r : Q_h R.n_Q}
    (hAr : (A_r F R q_r.ofLp).PosSemidef) :
    ContinuousAt (romJ F R) q_r := by
  obtain ⟨_, hdt, hζ, hρ, _, hMH, _, hMC, _, _⟩ := (isWellPosedFOM_def F).mp hF
  have hζ0 : 0 ≤ F.ζ := by linarith [hζ.1]
  have hζ_ne : F.ζ ≠ 0 := by linarith [hζ.1]
  have hS : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ) := by
    refine (S_h_posDef (F := romAsFOM F R) hρ (M_Hr_posDef hMH hR) ?_
      (mul_nonneg hζ0 hζ0)).isUnit
    rw [A_h_romAsFOM]
    exact hAr
  exact (hasFDerivAt_romJ hdt.ne' hζ_ne (isHermitian_iff_isSymm.mp hMH.isHermitian)
    (isHermitian_iff_isSymm.mp hMC.isHermitian) R hS).continuousAt

/-- Continuity of `romJ F R` on any subset `S` where `A_r F R q_r` is positive semidefinite, under
`IsWellPosedFOM F` and `IsOrthonormalRB F R`. -/
theorem continuousOn_romJ_of_posSemidef {F : FOMData} (hF : IsWellPosedFOM F)
    {R : RBData F} (hR : IsOrthonormalRB F R) {S : Set (Q_h R.n_Q)}
    (hAr : ∀ q_r ∈ S, (A_r F R q_r.ofLp).PosSemidef) :
    ContinuousOn (romJ F R) S :=
  fun q_r hq ↦ (continuousAt_romJ_of_posSemidef hF hR (hAr q_r hq)).continuousWithinAt

/-- Existence of a global minimizer of `romJ F R` on `trustRegionSet F R Qad_h q_center η`
(`\eqref{eq:TR_Problem}`) whenever `Qad_h` is closed, `q_center ∈ Qad_r`, `0 ≤ η`, and `romJ F R`
is continuous on the trust region. -/
theorem exists_trustRegion_minimizer {F : FOMData} (R : RBData F) {Qad_h : Set (Q_h F.N_Q)}
    (hclosed : IsClosed Qad_h) {q_center : Q_h R.n_Q} (hq : q_center ∈ Qad_r F R Qad_h)
    {η : ℝ} (hη : 0 ≤ η)
    (hcont : ContinuousOn (romJ F R) (trustRegionSet F R Qad_h q_center η)) :
    ∃ q_min, IsROMMinimizer F R (trustRegionSet F R Qad_h q_center η) q_min := by
  obtain ⟨q_min, hmem, hmin⟩ := (isCompact_trustRegionSet R hclosed q_center η).exists_isMinOn
    (nonempty_trustRegionSet hq hη) hcont
  exact ⟨q_min, (isROMMinimizer_iff F R _ q_min).mpr ⟨hmem, fun y hy ↦ hmin hy⟩⟩

/-- Well-posedness of the reduced trust-region subproblem (`\eqref{eq:TR_Problem}`) under
`IsWellPosedFOM F`, `IsOrthonormalRB F R`, closed `Qad_h`, and positive semidefiniteness of `A_h`
on `Qad_h`. -/
theorem exists_trustRegion_minimizer_of_isWellPosed {F : FOMData} (hF : IsWellPosedFOM F)
    {R : RBData F} (hR : IsOrthonormalRB F R) {Qad_h : Set (Q_h F.N_Q)}
    (hclosed : IsClosed Qad_h) (hpsd : ∀ q ∈ Qad_h, (A_h F q.ofLp).PosSemidef)
    {q_center : Q_h R.n_Q} (hq : q_center ∈ Qad_r F R Qad_h) {η : ℝ} (hη : 0 ≤ η) :
    ∃ q_min, IsROMMinimizer F R (trustRegionSet F R Qad_h q_center η) q_min :=
  exists_trustRegion_minimizer R hclosed hq hη
    (continuousOn_romJ_of_posSemidef hF hR fun q_r hq_r ↦
      A_r_posSemidef (by
        rw [← ofLp_liftQ]
        exact hpsd (R.liftQ q_r)
          (mem_Qad_r_iff.mp ((mem_trustRegionSet_iff F R Qad_h q_center η q_r).mp hq_r).1)))

/-- Full-order discrepancy principle `J_h(q) \le \frac{1}{2}(\tau\delta)^2`
(`main.tex:1032`, `1128`). -/
def fomDiscrepancyHolds (F : FOMData) (τ δ : ℝ) (q : Q_h F.N_Q) : Prop :=
  fomJ F q ≤ (1 / 2) * (τ * δ) ^ 2

lemma fomDiscrepancyHolds_def (F : FOMData) (τ δ : ℝ) (q : Q_h F.N_Q) :
    fomDiscrepancyHolds F τ δ q ↔ fomJ F q ≤ (1 / 2) * (τ * δ) ^ 2 := by rfl

@[simp] lemma fomDiscrepancyHolds_iff (F : FOMData) (τ δ : ℝ) (q : Q_h F.N_Q) :
    fomDiscrepancyHolds F τ δ q ↔ fomJ F q ≤ (1 / 2) * (τ * δ) ^ 2 := by rfl

lemma fomDiscrepancyHolds_iff_sq (F : FOMData) (τ δ : ℝ) (q : Q_h F.N_Q) :
    fomDiscrepancyHolds F τ δ q ↔ fomJ F q ≤ (1 / 2) * τ ^ 2 * δ ^ 2 := by
  rw [fomDiscrepancyHolds_def, mul_pow, mul_assoc]

/-- Reduced discrepancy principle `J_r(q_r) < \frac{1}{2}\tilde{\tau}^2\tilde{\delta}^2`
(`\eqref{eq:red_disc_princ}`, `main.tex:1041`). -/
def romDiscrepancyHolds (F : FOMData) (R : RBData F) (τ_tilde δ_tilde : ℝ)
    (q_r : Q_h R.n_Q) : Prop :=
  romJ F R q_r < (1 / 2) * τ_tilde ^ 2 * δ_tilde ^ 2

lemma romDiscrepancyHolds_def (F : FOMData) (R : RBData F) (τ_tilde δ_tilde : ℝ)
    (q_r : Q_h R.n_Q) :
    romDiscrepancyHolds F R τ_tilde δ_tilde q_r ↔
      romJ F R q_r < (1 / 2) * τ_tilde ^ 2 * δ_tilde ^ 2 := by rfl

@[simp] lemma romDiscrepancyHolds_iff (F : FOMData) (R : RBData F) (τ_tilde δ_tilde : ℝ)
    (q_r : Q_h R.n_Q) :
    romDiscrepancyHolds F R τ_tilde δ_tilde q_r ↔
      romJ F R q_r < (1 / 2) * τ_tilde ^ 2 * δ_tilde ^ 2 := by rfl

/-- Trial decay acceptance condition `J_h(q_{\mathrm{trial}}) < J_h(q_{\mathrm{curr}})`
(`\eqref{eq:decay_cond}`, `main.tex:1063`). -/
def trialDecayHolds (F : FOMData) (q_curr q_trial : Q_h F.N_Q) : Prop :=
  fomJ F q_trial < fomJ F q_curr

lemma trialDecayHolds_def (F : FOMData) (q_curr q_trial : Q_h F.N_Q) :
    trialDecayHolds F q_curr q_trial ↔ fomJ F q_trial < fomJ F q_curr := by rfl

@[simp] lemma trialDecayHolds_iff (F : FOMData) (q_curr q_trial : Q_h F.N_Q) :
    trialDecayHolds F q_curr q_trial ↔ fomJ F q_trial < fomJ F q_curr := by rfl

/-- Trust-region agreement ratio
`\varrho^{(i)} := (J_h(\Psi_Q q_r) - J_h(\Psi_Q q_{\mathrm{trial},r})) /
(J_r(q_r) - J_r(q_{\mathrm{trial},r}))` (`\eqref{eq:TR_enlarge_cond}`, `main.tex:1077-1078`). -/
def agreementRatio (F : FOMData) (R : RBData F) (q_curr_r q_trial_r : Q_h R.n_Q) : ℝ :=
  (fomJ F (R.liftQ q_curr_r) - fomJ F (R.liftQ q_trial_r)) /
    (romJ F R q_curr_r - romJ F R q_trial_r)

lemma agreementRatio_def (F : FOMData) (R : RBData F) (q_curr_r q_trial_r : Q_h R.n_Q) :
    agreementRatio F R q_curr_r q_trial_r =
      (fomJ F (R.liftQ q_curr_r) - fomJ F (R.liftQ q_trial_r)) /
        (romJ F R q_curr_r - romJ F R q_trial_r) := by rfl

/-- Trust-region radius update rule from Algorithm 1 (`main.tex:1134-1143`) with strict
enlargement threshold `\varrho > \beta_2`. -/
def updateRadius (β₂ β₃ η_max : ℝ) (accepted : Bool) (ρ_val η : ℝ) : ℝ :=
  if !accepted then β₃ * η
  else if β₂ < ρ_val then min η_max (β₃⁻¹ * η)
  else η

lemma updateRadius_def (β₂ β₃ η_max : ℝ) (accepted : Bool) (ρ_val η : ℝ) :
    updateRadius β₂ β₃ η_max accepted ρ_val η =
      if !accepted then β₃ * η else if β₂ < ρ_val then min η_max (β₃⁻¹ * η) else η := by rfl

@[simp] lemma updateRadius_false (β₂ β₃ η_max ρ_val η : ℝ) :
    updateRadius β₂ β₃ η_max false ρ_val η = β₃ * η := by simp [updateRadius_def]

lemma updateRadius_true_enlarge {β₂ β₃ η_max ρ_val η : ℝ} (hρ : β₂ < ρ_val) :
    updateRadius β₂ β₃ η_max true ρ_val η = min η_max (β₃⁻¹ * η) := by
  simp [updateRadius_def, hρ]

lemma updateRadius_true_keep {β₂ β₃ η_max ρ_val η : ℝ} (hρ : ρ_val ≤ β₂) :
    updateRadius β₂ β₃ η_max true ρ_val η = η := by
  simp [updateRadius_def, not_lt.mpr hρ]

/-- Trust-region radius invariant `0 < \eta' \le \eta_{\max}` for `updateRadius`. -/
theorem updateRadius_pos_and_le {β₂ β₃ η_max ρ_val η : ℝ} (hβ₃_lo : 0 < β₃) (hβ₃_hi : β₃ < 1)
    (hη_max : 0 < η_max) (hη_lo : 0 < η) (hη_hi : η ≤ η_max) (accepted : Bool) :
    0 < updateRadius β₂ β₃ η_max accepted ρ_val η ∧
      updateRadius β₂ β₃ η_max accepted ρ_val η ≤ η_max := by
  cases accepted
  · rw [updateRadius_false]
    exact ⟨mul_pos hβ₃_lo hη_lo, (mul_le_of_le_one_left hη_lo.le hβ₃_hi.le).trans hη_hi⟩
  · by_cases hρ : β₂ < ρ_val
    · rw [updateRadius_true_enlarge hρ]
      exact ⟨lt_min hη_max (mul_pos (inv_pos.mpr hβ₃_lo) hη_lo), min_le_left _ _⟩
    · rw [updateRadius_true_keep (not_lt.mp hρ)]
      exact ⟨hη_lo, hη_hi⟩

/-- Trust-region radius update rule from `main.tex:1068-1082` with non-strict enlargement
threshold `\varrho \ge \beta_2`. -/
def updateRadiusGe (β₂ β₃ η_max : ℝ) (accepted : Bool) (ρ_val η : ℝ) : ℝ :=
  if !accepted then β₃ * η
  else if β₂ ≤ ρ_val then min η_max (β₃⁻¹ * η)
  else η

lemma updateRadiusGe_def (β₂ β₃ η_max : ℝ) (accepted : Bool) (ρ_val η : ℝ) :
    updateRadiusGe β₂ β₃ η_max accepted ρ_val η =
      if !accepted then β₃ * η else if β₂ ≤ ρ_val then min η_max (β₃⁻¹ * η) else η := by rfl

@[simp] lemma updateRadiusGe_false (β₂ β₃ η_max ρ_val η : ℝ) :
    updateRadiusGe β₂ β₃ η_max false ρ_val η = β₃ * η := by simp [updateRadiusGe_def]

/-- Trust-region radius invariant `0 < \eta' \le \eta_{\max}` for `updateRadiusGe`. -/
theorem updateRadiusGe_pos_and_le {β₂ β₃ η_max ρ_val η : ℝ} (hβ₃_lo : 0 < β₃) (hβ₃_hi : β₃ < 1)
    (hη_max : 0 < η_max) (hη_lo : 0 < η) (hη_hi : η ≤ η_max) (accepted : Bool) :
    0 < updateRadiusGe β₂ β₃ η_max accepted ρ_val η ∧
      updateRadiusGe β₂ β₃ η_max accepted ρ_val η ≤ η_max := by
  cases accepted
  · rw [updateRadiusGe_false]
    exact ⟨mul_pos hβ₃_lo hη_lo, (mul_le_of_le_one_left hη_lo.le hβ₃_hi.le).trans hη_hi⟩
  · by_cases hρ : β₂ ≤ ρ_val
    · simp only [updateRadiusGe_def, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hρ]
      exact ⟨lt_min hη_max (mul_pos (inv_pos.mpr hβ₃_lo) hη_lo), min_le_left _ _⟩
    · simp only [updateRadiusGe_def, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hρ]
      exact ⟨hη_lo, hη_hi⟩

/-- Agreement between strict and non-strict trust-region radius updates away from `\rho = \beta_2`.
-/
theorem updateRadius_eq_updateRadiusGe_of_ne (β₂ β₃ η_max : ℝ) (accepted : Bool)
    {ρ_val : ℝ} (hne : ρ_val ≠ β₂) (η : ℝ) :
    updateRadius β₂ β₃ η_max accepted ρ_val η = updateRadiusGe β₂ β₃ η_max accepted ρ_val η := by
  cases accepted
  · simp
  · rw [updateRadius_def, updateRadiusGe_def]
    by_cases hle : β₂ ≤ ρ_val
    · have hlt : β₂ < ρ_val := lt_of_le_of_ne hle hne.symm
      simp [hle, hlt]
    · have hnlt : ¬ β₂ < ρ_val := fun h ↦ hle h.le
      simp [hle, hnlt]

end TrustRegionAndPrinciples

/-! ### 2. Adaptive Gram-Orthonormal Basis Enrichment & POD Truncation -/

section EnrichmentAndPOD

private lemma mInner_one_eq_inner_local {n : ℕ} (q₁ q₂ : Q_h n) :
    mInner (1 : Matrix (Fin n) (Fin n) ℝ) q₁.ofLp q₂.ofLp = ⟪q₁, q₂⟫_ℝ := by
  rw [mInner_def, one_mulVec, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Spectral square-root factor `S = \mathrm{diag}(\sqrt{\lambda_i}) U^\top` for a
positive-definite matrix `M = U \mathrm{diag}(\lambda) U^\top`. -/
def posDefFactor {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.PosDef) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (hM.isHermitian.eigenvalues i)) *
    (hM.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ

/-- Inverse spectral factor `S^{-1} = U \mathrm{diag}(\lambda_i^{-1/2})`. -/
def posDefFactorInv {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.PosDef) : Matrix (Fin N) (Fin N) ℝ :=
  (hM.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
    Matrix.diagonal (fun i ↦ (Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹)

private lemma posDefFactor_transpose_mul_self {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.PosDef) :
    (posDefFactor M hM)ᵀ * posDefFactor M hM = M := by
  let U : Matrix (Fin N) (Fin N) ℝ :=
    (hM.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let d : Fin N → ℝ := fun i ↦ Real.sqrt (hM.isHermitian.eigenvalues i)
  have hspec := hM.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstar : (star hM.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = Uᵀ := rfl
  have hdiag : (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) = hM.isHermitian.eigenvalues := rfl
  rw [hstar, hdiag] at hspec
  have hd_mul :
      Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal hM.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    exact Real.mul_self_sqrt (hM.eigenvalues_pos i).le
  have hPT : (posDefFactor M hM)ᵀ = U * Matrix.diagonal d := by
    change (Matrix.diagonal d * Uᵀ)ᵀ = U * Matrix.diagonal d
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc (posDefFactor M hM)ᵀ * posDefFactor M hM
      = (U * Matrix.diagonal d) * (Matrix.diagonal d * Uᵀ) := by rw [hPT]; rfl
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal hM.isHermitian.eigenvalues * Uᵀ := by rw [hd_mul]
    _ = M := hspec.symm

private lemma posDefFactor_mul_inv {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.PosDef) :
    posDefFactor M hM * posDefFactorInv M hM = 1 := by
  let U : Matrix (Fin N) (Fin N) ℝ :=
    (hM.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let d : Fin N → ℝ := fun i ↦ Real.sqrt (hM.isHermitian.eigenvalues i)
  have hUU : Uᵀ * U = 1 := by
    change star (hM.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * U = 1
    exact Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hd_mul : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ 1 := funext fun i ↦
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hM.eigenvalues_pos i)).ne'
    rw [h1, Matrix.diagonal_one]
  calc posDefFactor M hM * posDefFactorInv M hM
      = (Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹)) := rfl
    _ = Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by rw [hUU, Matrix.mul_one]
    _ = 1 := hd_mul

private lemma posDefFactorInv_mul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.PosDef) :
    posDefFactorInv M hM * posDefFactor M hM = 1 := by
  let U : Matrix (Fin N) (Fin N) ℝ :=
    (hM.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let d : Fin N → ℝ := fun i ↦ Real.sqrt (hM.isHermitian.eigenvalues i)
  have hUU : U * Uᵀ = 1 := by
    change U * star (hM.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = 1
    exact Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hd_mul : Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ (d i)⁻¹ * d i) = fun _ ↦ 1 := funext fun i ↦
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hM.eigenvalues_pos i)).ne'
    rw [h1, Matrix.diagonal_one]
  calc posDefFactorInv M hM * posDefFactor M hM
      = (U * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * (Matrix.diagonal d * Uᵀ) := rfl
    _ = U * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hd_mul, Matrix.mul_one]
    _ = 1 := hUU

private lemma mInner_eq_inner_posDefFactor {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.PosDef)
    (v₁ v₂ : Fin N → ℝ) :
    mInner M v₁ v₂ =
      ⟪WithLp.toLp 2 (posDefFactor M hM *ᵥ v₁), WithLp.toLp 2 (posDefFactor M hM *ᵥ v₂)⟫_ℝ := by
  rw [← mInner_one_eq_inner_local, WithLp.ofLp_toLp, WithLp.ofLp_toLp, mInner_def, mInner_def,
    one_mulVec]
  conv_lhs => rw [← posDefFactor_transpose_mul_self M hM, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

/-- Transformed candidate span in `EuclideanSpace ℝ (Fin N)` under `posDefFactor M hM`. -/
def gramSpanSubmodule {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.PosDef)
    {ι : Type*} (c : ι → Fin N → ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ (Set.range fun i ↦ WithLp.toLp 2 (posDefFactor M hM *ᵥ c i))

/-- Dimension of the `M`-orthonormal basis spanning the finite candidate family `c`. -/
abbrev gramOrthonormalDim {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.PosDef)
    {ι : Type*} (c : ι → Fin N → ℝ) : ℕ :=
  Module.finrank ℝ (gramSpanSubmodule M hM c)

/-- Matrix whose columns form an `M`-orthonormal basis (`\Psi^\top M \Psi = I`) spanning
`Submodule.span ℝ (Set.range c)` when `M.PosDef`. -/
def gramOrthonormalMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.PosDef)
    {ι : Type*} (c : ι → Fin N → ℝ) :
    Matrix (Fin N) (Fin (gramOrthonormalDim M hM c)) ℝ :=
  let b := stdOrthonormalBasis ℝ (gramSpanSubmodule M hM c)
  Matrix.of fun r j ↦ (posDefFactorInv M hM *ᵥ (b j : EuclideanSpace ℝ (Fin N)).ofLp) r

/-- Exact `M`-orthonormality `\Psi^\top M \Psi = I` of `gramOrthonormalMatrix`. -/
theorem gramOrthonormalMatrix_orth {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.PosDef)
    {ι : Type*} (c : ι → Fin N → ℝ) :
    (gramOrthonormalMatrix M hM c)ᵀ * M * gramOrthonormalMatrix M hM c = 1 := by
  let W := gramSpanSubmodule M hM c
  let b := stdOrthonormalBasis ℝ W
  let Ψ := gramOrthonormalMatrix M hM c
  ext i j
  have hcol : ∀ k : Fin (Module.finrank ℝ W),
      posDefFactor M hM *ᵥ (fun r ↦ Ψ r k) = (b k : EuclideanSpace ℝ (Fin N)).ofLp := fun k ↦ by
    have hΨk : (fun r ↦ Ψ r k) =
        posDefFactorInv M hM *ᵥ (b k : EuclideanSpace ℝ (Fin N)).ofLp := rfl
    rw [hΨk, mulVec_mulVec, posDefFactor_mul_inv M hM, one_mulVec]
  have hij : (Ψᵀ * M * Ψ) i j = mInner M (fun r ↦ Ψ r i) (fun r ↦ Ψ r j) := by
    rw [mInner_def, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [transpose_apply, mulVec, dotProduct, Matrix.mul_apply]
  rw [hij, mInner_eq_inner_posDefFactor M hM, hcol i, hcol j, WithLp.toLp_ofLp,
    WithLp.toLp_ofLp]
  have hb : ⟪(b i : EuclideanSpace ℝ (Fin N)), (b j : EuclideanSpace ℝ (Fin N))⟫_ℝ =
      if i = j then 1 else 0 := by
    rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal i j]
  rw [hb, Matrix.one_apply]

/-- Exact column-span characterization: the range of `gramOrthonormalMatrix` equals
`Submodule.span ℝ (Set.range c)`. -/
theorem range_gramOrthonormalMatrix_mulVecLin {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.PosDef) {ι : Type*} (c : ι → Fin N → ℝ) :
    LinearMap.range (gramOrthonormalMatrix M hM c).mulVecLin = Submodule.span ℝ (Set.range c) := by
  let W := gramSpanSubmodule M hM c
  let b := stdOrthonormalBasis ℝ W
  let Ψ := gramOrthonormalMatrix M hM c
  let fromEuc : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun w ↦ posDefFactorInv M hM *ᵥ w.ofLp
      map_add' := fun w₁ w₂ ↦ by simp [mulVec_add]
      map_smul' := fun a w ↦ by simp [mulVec_smul] }
  have hΨ_col : ∀ j : Fin (Module.finrank ℝ W),
      (fun r ↦ Ψ r j) = fromEuc (b j : EuclideanSpace ℝ (Fin N)) := fun _ ↦ rfl
  have hW_map : W.map fromEuc = Submodule.span ℝ (Set.range c) := by
    rw [show W = Submodule.span ℝ (Set.range fun i ↦ WithLp.toLp 2 (posDefFactor M hM *ᵥ c i)) from
      rfl, Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, fromEuc, LinearMap.coe_mk,
      AddHom.coe_mk, mulVec_mulVec, posDefFactorInv_mul M hM, one_mulVec]
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [Matrix.mulVecLin_apply, show Ψ *ᵥ z = ∑ j, z j • (fun r ↦ Ψ r j) from by
      ext r; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
    simp_rw [hΨ_col, ← map_smul, ← map_sum]
    rw [← hW_map]
    exact Submodule.mem_map_of_mem (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).2)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    let x : W := ⟨WithLp.toLp 2 (posDefFactor M hM *ᵥ c i),
      Submodule.subset_span ⟨i, rfl⟩⟩
    have hx : (x : EuclideanSpace ℝ (Fin N)) =
        ∑ j, (b.toBasis.repr x j) • (b j : EuclideanSpace ℝ (Fin N)) := by
      have h := congrArg Subtype.val (b.toBasis.sum_repr x).symm
      rw [h, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Submodule.coe_smul_of_tower _ _
    refine ⟨fun j ↦ b.toBasis.repr x j, ?_⟩
    have hfx : fromEuc x =
        ∑ j, (b.toBasis.repr x j) • fromEuc (b j : EuclideanSpace ℝ (Fin N)) := by
      rw [hx, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    have hfrom : fromEuc x = c i := by
      simp only [fromEuc, x, LinearMap.coe_mk, AddHom.coe_mk, mulVec_mulVec,
        posDefFactorInv_mul M hM, one_mulVec]
    rw [hfrom] at hfx
    rw [Matrix.mulVecLin_apply, hfx]
    simp_rw [← hΨ_col]
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma mem_range_gramOrthonormalMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.PosDef) {ι : Type*} (c : ι → Fin N → ℝ) (i : ι) :
    c i ∈ LinearMap.range (gramOrthonormalMatrix M hM c).mulVecLin := by
  rw [range_gramOrthonormalMatrix_mulVecLin]
  exact Submodule.subset_span ⟨i, rfl⟩

private def initParamCandidates (F : FOMData) (q₀ q_circ : Q_h F.N_Q) :
    Fin 3 → (Fin F.N_Q → ℝ)
  | 0 => q₀.ofLp
  | 1 => q_circ.ofLp
  | 2 => (fomGradJ F q₀).ofLp

private abbrev InitStateIdx (K : ℕ) := Unit ⊕ Unit ⊕ Fin (K + 1) ⊕ Fin (K + 1)

private def initStateCandidates (F : FOMData) (q₀ : Q_h F.N_Q) :
    InitStateIdx F.K → (Fin F.N_V → ℝ)
  | Sum.inl () => F.u₀
  | Sum.inr (Sum.inl ()) => F.v₀
  | Sum.inr (Sum.inr (Sum.inl k)) => fomPrimalU F q₀.ofLp k
  | Sum.inr (Sum.inr (Sum.inr k)) => fomAdjointP F q₀ k

/-- Initial reduced-basis model (`main.tex:1100-1102`, `1127`) constructed by `M_Q`- and
`M_V`-orthonormalization of `\{q_0, q_\circ, \nabla J_h(q_0)\}` and
`\{u_h^0, \dot{u}_h^0\} \cup \{u_h(q_0)\} \cup \{p_h(q_0)\}` with `M_V`-projected initial data. -/
def initRBData (F : FOMData) (hF : IsWellPosedFOM F) (q₀ q_circ : Q_h F.N_Q) : RBData F :=
  RBData.ofProjInit F
    (gramOrthonormalMatrix F.M_Q ((isWellPosedFOM_def F).mp hF).2.2.2.2.1
      (initParamCandidates F q₀ q_circ))
    (gramOrthonormalMatrix F.M_V ((isWellPosedFOM_def F).mp hF).2.2.2.2.2.2.1
      (initStateCandidates F q₀))

lemma initRBData_u0_r (F : FOMData) (hF : IsWellPosedFOM F) (q₀ q_circ : Q_h F.N_Q) :
    (initRBData F hF q₀ q_circ).u0_r = projV F (initRBData F hF q₀ q_circ) F.u₀ := by
  rw [projV_def]; rfl

lemma initRBData_v0_r (F : FOMData) (hF : IsWellPosedFOM F) (q₀ q_circ : Q_h F.N_Q) :
    (initRBData F hF q₀ q_circ).v0_r = projV F (initRBData F hF q₀ q_circ) F.v₀ := by
  rw [projV_def]; rfl

/-- Gram-orthonormality of `initRBData F hF q₀ q_circ`. -/
theorem isOrthonormalRB_initRBData (F : FOMData) (hF : IsWellPosedFOM F)
    (q₀ q_circ : Q_h F.N_Q) :
    IsOrthonormalRB F (initRBData F hF q₀ q_circ) :=
  (isOrthonormalRB_iff F _).mpr
    ⟨gramOrthonormalMatrix_orth F.M_V ((isWellPosedFOM_def F).mp hF).2.2.2.2.2.2.1 _,
      gramOrthonormalMatrix_orth F.M_Q ((isWellPosedFOM_def F).mp hF).2.2.2.2.1 _⟩

private lemma mem_range_liftQ_of_mem_mulVecLin {F : FOMData} {R : RBData F} {q : Q_h F.N_Q}
    (hq : q.ofLp ∈ LinearMap.range R.Ψ_Q.mulVecLin) :
    q ∈ Set.range R.liftQ := by
  obtain ⟨z, hz⟩ := hq
  refine ⟨WithLp.toLp 2 z, WithLp.ofLp_injective 2 ?_⟩
  rw [ofLp_liftQ, WithLp.ofLp_toLp, ← Matrix.mulVecLin_apply]
  exact hz

private lemma mem_range_liftV_of_mem_mulVecLin {F : FOMData} {R : RBData F} {u : Fin F.N_V → ℝ}
    (hu : u ∈ LinearMap.range R.Ψ_V.mulVecLin) :
    u ∈ Set.range R.liftV := by
  obtain ⟨z, hz⟩ := hu
  refine ⟨z, ?_⟩
  rw [liftV_def, ← Matrix.mulVecLin_apply]
  exact hz

/-- Inclusion of `q₀`, `q_circ`, and `fomGradJ F q₀` in
`Set.range (initRBData F hF q₀ q_circ).liftQ`. -/
theorem initRBData_mem_range_liftQ (F : FOMData) (hF : IsWellPosedFOM F)
    (q₀ q_circ : Q_h F.N_Q) :
    q₀ ∈ Set.range (initRBData F hF q₀ q_circ).liftQ ∧
      q_circ ∈ Set.range (initRBData F hF q₀ q_circ).liftQ ∧
      fomGradJ F q₀ ∈ Set.range (initRBData F hF q₀ q_circ).liftQ := by
  have hMQ := ((isWellPosedFOM_def F).mp hF).2.2.2.2.1
  let c := initParamCandidates F q₀ q_circ
  exact ⟨mem_range_liftQ_of_mem_mulVecLin (R := initRBData F hF q₀ q_circ)
      (mem_range_gramOrthonormalMatrix F.M_Q hMQ c 0),
    mem_range_liftQ_of_mem_mulVecLin (R := initRBData F hF q₀ q_circ)
      (mem_range_gramOrthonormalMatrix F.M_Q hMQ c 1),
    mem_range_liftQ_of_mem_mulVecLin (R := initRBData F hF q₀ q_circ)
      (mem_range_gramOrthonormalMatrix F.M_Q hMQ c 2)⟩

/-- Exact span equality for the parameter space of `initRBData` (`main.tex:1100-1102`). -/
theorem range_liftQ_initRBData (F : FOMData) (hF : IsWellPosedFOM F) (q₀ q_circ : Q_h F.N_Q) :
    Set.range (initRBData F hF q₀ q_circ).liftQ =
      (Submodule.span ℝ ({q₀, q_circ, fomGradJ F q₀} : Set (Q_h F.N_Q)) : Set (Q_h F.N_Q)) := by
  have hMQ := ((isWellPosedFOM_def F).mp hF).2.2.2.2.1
  let c := initParamCandidates F q₀ q_circ
  have hrange := range_gramOrthonormalMatrix_mulVecLin F.M_Q hMQ c
  ext q
  constructor
  · rintro ⟨q_r, rfl⟩
    have hmem : ((initRBData F hF q₀ q_circ).liftQ q_r).ofLp ∈ Submodule.span ℝ (Set.range c) := by
      rw [← hrange, ofLp_liftQ]
      exact ⟨fun j ↦ q_r.ofLp j, rfl⟩
    let toQ : (Fin F.N_Q → ℝ) →ₗ[ℝ] Q_h F.N_Q :=
      (WithLp.linearEquiv 2 ℝ (Fin F.N_Q → ℝ)).symm.toLinearMap
    have hmap := Submodule.mem_map_of_mem (f := toQ) hmem
    rw [Submodule.map_span] at hmap
    have heq_q : toQ ((initRBData F hF q₀ q_circ).liftQ q_r).ofLp =
        (initRBData F hF q₀ q_circ).liftQ q_r := rfl
    rw [heq_q] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · intro hq
    have hsub : Submodule.span ℝ ({q₀, q_circ, fomGradJ F q₀} : Set (Q_h F.N_Q)) ≤
        LinearMap.range (liftQCLM (initRBData F hF q₀ q_circ)).toLinearMap := by
      rw [Submodule.span_le]
      have h3 := initRBData_mem_range_liftQ F hF q₀ q_circ
      rintro x (rfl | rfl | rfl)
      · obtain ⟨y, hy⟩ := h3.1; exact ⟨y, by simpa using hy⟩
      · obtain ⟨y, hy⟩ := h3.2.1; exact ⟨y, by simpa using hy⟩
      · obtain ⟨y, hy⟩ := h3.2.2; exact ⟨y, by simpa using hy⟩
    obtain ⟨y, hy⟩ := hsub hq
    exact ⟨y, by simpa using hy⟩

/-- Inclusion of initial data, primal trajectory, and adjoint trajectory in
`Set.range (initRBData F hF q₀ q_circ).liftV`. -/
theorem initRBData_mem_range_liftV (F : FOMData) (hF : IsWellPosedFOM F)
    (q₀ q_circ : Q_h F.N_Q) :
    F.u₀ ∈ Set.range (initRBData F hF q₀ q_circ).liftV ∧
      F.v₀ ∈ Set.range (initRBData F hF q₀ q_circ).liftV ∧
      (∀ k, fomPrimalU F q₀.ofLp k ∈ Set.range (initRBData F hF q₀ q_circ).liftV) ∧
      (∀ k, fomAdjointP F q₀ k ∈ Set.range (initRBData F hF q₀ q_circ).liftV) := by
  have hMV := ((isWellPosedFOM_def F).mp hF).2.2.2.2.2.2.1
  let c := initStateCandidates F q₀
  exact ⟨mem_range_liftV_of_mem_mulVecLin (R := initRBData F hF q₀ q_circ)
      (mem_range_gramOrthonormalMatrix F.M_V hMV c (Sum.inl ())),
    mem_range_liftV_of_mem_mulVecLin (R := initRBData F hF q₀ q_circ)
      (mem_range_gramOrthonormalMatrix F.M_V hMV c (Sum.inr (Sum.inl ()))),
    fun k ↦ mem_range_liftV_of_mem_mulVecLin (R := initRBData F hF q₀ q_circ)
      (mem_range_gramOrthonormalMatrix F.M_V hMV c (Sum.inr (Sum.inr (Sum.inl k)))),
    fun k ↦ mem_range_liftV_of_mem_mulVecLin (R := initRBData F hF q₀ q_circ)
      (mem_range_gramOrthonormalMatrix F.M_V hMV c (Sum.inr (Sum.inr (Sum.inr k))))⟩

private def enrichParamCandidates (F : FOMData) (R : RBData F) (q_next : Q_h F.N_Q) :
    Fin R.n_Q ⊕ Fin 2 → (Fin F.N_Q → ℝ)
  | Sum.inl j => fun p ↦ R.Ψ_Q p j
  | Sum.inr 0 => q_next.ofLp
  | Sum.inr 1 => (fomGradJ F q_next).ofLp

private def enrichStateCandidates (F : FOMData) (R : RBData F) (q_next : Q_h F.N_Q) :
    Fin R.n_V ⊕ Fin (F.K + 1) ⊕ Fin (F.K + 1) → (Fin F.N_V → ℝ)
  | Sum.inl j => fun r ↦ R.Ψ_V r j
  | Sum.inr (Sum.inl k) => fomPrimalU F q_next.ofLp k
  | Sum.inr (Sum.inr k) => fomAdjointP F q_next k

/-- Adaptive reduced-basis enrichment step (`main.tex:1091-1117`, `1137`): augments `R`'s
parameter basis with `\{q_{\mathrm{next}}, \nabla J_h(q_{\mathrm{next}})\}` and state basis with
`\{u_h(q_{\mathrm{next}})\} \cup \{p_h(q_{\mathrm{next}})\}`, re-orthonormalizing in `M_Q` and
`M_V`. -/
def enrichRBData (F : FOMData) (hF : IsWellPosedFOM F) (R : RBData F) (q_next : Q_h F.N_Q) :
    RBData F :=
  RBData.ofProjInit F
    (gramOrthonormalMatrix F.M_Q ((isWellPosedFOM_def F).mp hF).2.2.2.2.1
      (enrichParamCandidates F R q_next))
    (gramOrthonormalMatrix F.M_V ((isWellPosedFOM_def F).mp hF).2.2.2.2.2.2.1
      (enrichStateCandidates F R q_next))

lemma enrichRBData_u0_r (F : FOMData) (hF : IsWellPosedFOM F) (R : RBData F)
    (q_next : Q_h F.N_Q) :
    (enrichRBData F hF R q_next).u0_r = projV F (enrichRBData F hF R q_next) F.u₀ := by
  rw [projV_def]; rfl

lemma enrichRBData_v0_r (F : FOMData) (hF : IsWellPosedFOM F) (R : RBData F)
    (q_next : Q_h F.N_Q) :
    (enrichRBData F hF R q_next).v0_r = projV F (enrichRBData F hF R q_next) F.v₀ := by
  rw [projV_def]; rfl

/-- Gram-orthonormality of `enrichRBData F hF R q_next`. -/
theorem isOrthonormalRB_enrichRBData (F : FOMData) (hF : IsWellPosedFOM F) (R : RBData F)
    (q_next : Q_h F.N_Q) :
    IsOrthonormalRB F (enrichRBData F hF R q_next) :=
  (isOrthonormalRB_iff F _).mpr
    ⟨gramOrthonormalMatrix_orth F.M_V ((isWellPosedFOM_def F).mp hF).2.2.2.2.2.2.1 _,
      gramOrthonormalMatrix_orth F.M_Q ((isWellPosedFOM_def F).mp hF).2.2.2.2.1 _⟩

/-- Nestedness of reduced parameter spaces under `enrichRBData` (`main.tex:1093`). -/
theorem range_liftQ_subset_enrichRBData (F : FOMData) (hF : IsWellPosedFOM F) (R : RBData F)
    (q_next : Q_h F.N_Q) :
    Set.range R.liftQ ⊆ Set.range (enrichRBData F hF R q_next).liftQ := by
  have hMQ := ((isWellPosedFOM_def F).mp hF).2.2.2.2.1
  let c := enrichParamCandidates F R q_next
  rintro _ ⟨q_r, rfl⟩
  refine mem_range_liftQ_of_mem_mulVecLin (R := enrichRBData F hF R q_next) ?_
  change (R.liftQ q_r).ofLp ∈ LinearMap.range (gramOrthonormalMatrix F.M_Q hMQ c).mulVecLin
  rw [range_gramOrthonormalMatrix_mulVecLin, ofLp_liftQ,
    show R.Ψ_Q *ᵥ q_r.ofLp = ∑ j : Fin R.n_Q, q_r.ofLp j • (fun p ↦ R.Ψ_Q p j) from by
      ext p; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)

/-- Nestedness of reduced state spaces under `enrichRBData` (`main.tex:1095`). -/
theorem range_liftV_subset_enrichRBData (F : FOMData) (hF : IsWellPosedFOM F) (R : RBData F)
    (q_next : Q_h F.N_Q) :
    Set.range R.liftV ⊆ Set.range (enrichRBData F hF R q_next).liftV := by
  have hMV := ((isWellPosedFOM_def F).mp hF).2.2.2.2.2.2.1
  let c := enrichStateCandidates F R q_next
  rintro _ ⟨u_r, rfl⟩
  refine mem_range_liftV_of_mem_mulVecLin (R := enrichRBData F hF R q_next) ?_
  change R.liftV u_r ∈ LinearMap.range (gramOrthonormalMatrix F.M_V hMV c).mulVecLin
  rw [range_gramOrthonormalMatrix_mulVecLin, liftV_def,
    show R.Ψ_V *ᵥ u_r = ∑ j : Fin R.n_V, u_r j • (fun r ↦ R.Ψ_V r j) from by
      ext r; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)

/-- Inclusion of `q_next` and `fomGradJ F q_next` in
`Set.range (enrichRBData F hF R q_next).liftQ`. -/
theorem enrichRBData_mem_range_liftQ (F : FOMData) (hF : IsWellPosedFOM F) (R : RBData F)
    (q_next : Q_h F.N_Q) :
    q_next ∈ Set.range (enrichRBData F hF R q_next).liftQ ∧
      fomGradJ F q_next ∈ Set.range (enrichRBData F hF R q_next).liftQ := by
  have hMQ := ((isWellPosedFOM_def F).mp hF).2.2.2.2.1
  let c := enrichParamCandidates F R q_next
  exact ⟨mem_range_liftQ_of_mem_mulVecLin (R := enrichRBData F hF R q_next)
      (mem_range_gramOrthonormalMatrix F.M_Q hMQ c (Sum.inr 0)),
    mem_range_liftQ_of_mem_mulVecLin (R := enrichRBData F hF R q_next)
      (mem_range_gramOrthonormalMatrix F.M_Q hMQ c (Sum.inr 1))⟩

/-- Inclusion of primal and adjoint trajectories at `q_next` in
`Set.range (enrichRBData F hF R q_next).liftV`. -/
theorem enrichRBData_mem_range_liftV (F : FOMData) (hF : IsWellPosedFOM F) (R : RBData F)
    (q_next : Q_h F.N_Q) :
    (∀ k, fomPrimalU F q_next.ofLp k ∈ Set.range (enrichRBData F hF R q_next).liftV) ∧
      (∀ k, fomAdjointP F q_next k ∈ Set.range (enrichRBData F hF R q_next).liftV) := by
  have hMV := ((isWellPosedFOM_def F).mp hF).2.2.2.2.2.2.1
  let c := enrichStateCandidates F R q_next
  exact ⟨fun k ↦ mem_range_liftV_of_mem_mulVecLin (R := enrichRBData F hF R q_next)
      (mem_range_gramOrthonormalMatrix F.M_V hMV c (Sum.inr (Sum.inl k))),
    fun k ↦ mem_range_liftV_of_mem_mulVecLin (R := enrichRBData F hF R q_next)
      (mem_range_gramOrthonormalMatrix F.M_V hMV c (Sum.inr (Sum.inr k)))⟩

private lemma first_order_consistency_of_mem {F : FOMData} (hF : IsWellPosedFOM F)
    {R : RBData F} (hR : IsOrthonormalRB F R) {Qad_h : Set (Q_h F.N_Q)} {q : Q_h F.N_Q}
    (hq : q ∈ Qad_h) (hAq : (A_h F q.ofLp).PosSemidef) (η : ℝ) (hη : 0 ≤ η)
    (hq_mem : q ∈ Set.range R.liftQ) (hg_mem : fomGradJ F q ∈ Set.range R.liftQ)
    (hu0_mem : F.u₀ ∈ Set.range R.liftV) (hv0_mem : F.v₀ ∈ Set.range R.liftV)
    (hu_mem : ∀ k, fomPrimalU F q.ofLp k ∈ Set.range R.liftV)
    (hp_mem : ∀ k, fomAdjointP F q k ∈ Set.range R.liftV)
    (hu0_eq : R.u0_r = projV F R F.u₀) (hv0_eq : R.v0_r = projV F R F.v₀) :
    (projQ F R q ∈ Qad_r F R Qad_h ∧ R.liftQ (projQ F R q) = q) ∧
      projQ F R q ∈ trustRegionSet F R Qad_h (projQ F R q) η ∧
      romJ F R (projQ F R q) = fomJ F q ∧
      R.liftQ (romGradJ F R (projQ F R q)) = fomGradJ F q := by
  have hlift : R.liftQ (projQ F R q) = q := liftQ_projQ_of_mem_range hR hq_mem
  have hq_ad : projQ F R q ∈ Qad_r F R Qad_h := by rwa [mem_Qad_r_iff, hlift]
  have hcons := rom_first_order_consistency hF hR (q_r := projQ F R q)
    (by rw [hlift]; exact hAq)
    (by rw [hu0_eq]; exact liftV_projV_of_mem_range hR hu0_mem)
    (by rw [hv0_eq]; exact liftV_projV_of_mem_range hR hv0_mem)
    (by rw [hlift]; exact hu_mem)
    (by rw [hlift]; exact hp_mem)
    (by rw [hlift]; exact hg_mem)
  rw [hlift] at hcons
  exact ⟨⟨hq_ad, hlift⟩, mem_trustRegionSet_self hq_ad hη, hcons.1, hcons.2⟩

/-- Exact first-order surrogate consistency (`\eqref{eq:tr_compliance_cond}`, `main.tex:1108-1117`)
at the initial reduced model `initRBData F hF q q_circ`. -/
theorem first_order_consistency_initRBData {F : FOMData} (hF : IsWellPosedFOM F)
    {Qad_h : Set (Q_h F.N_Q)} {q q_circ : Q_h F.N_Q} (hq : q ∈ Qad_h)
    (hAq : (A_h F q.ofLp).PosSemidef) (η : ℝ) (hη : 0 ≤ η) :
    let R' := initRBData F hF q q_circ
    (projQ F R' q ∈ Qad_r F R' Qad_h ∧ R'.liftQ (projQ F R' q) = q) ∧
      projQ F R' q ∈ trustRegionSet F R' Qad_h (projQ F R' q) η ∧
      romJ F R' (projQ F R' q) = fomJ F q ∧
      R'.liftQ (romGradJ F R' (projQ F R' q)) = fomGradJ F q := by
  have hQ := initRBData_mem_range_liftQ F hF q q_circ
  have hV := initRBData_mem_range_liftV F hF q q_circ
  exact first_order_consistency_of_mem hF (isOrthonormalRB_initRBData F hF q q_circ) hq hAq η hη
    hQ.1 hQ.2.2 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2
    (initRBData_u0_r F hF q q_circ) (initRBData_v0_r F hF q q_circ)

/-- Exact first-order surrogate consistency (`\eqref{eq:tr_compliance_cond}`, `main.tex:1108-1117`)
after an adaptive enrichment step `enrichRBData F hF R q` when `F.v₀ ∈ Set.range R.liftV`. -/
theorem first_order_consistency_enrichRBData {F : FOMData} (hF : IsWellPosedFOM F)
    (R : RBData F) {Qad_h : Set (Q_h F.N_Q)} {q : Q_h F.N_Q} (hq : q ∈ Qad_h)
    (hAq : (A_h F q.ofLp).PosSemidef) (hv0 : F.v₀ ∈ Set.range R.liftV) (η : ℝ) (hη : 0 ≤ η) :
    let R' := enrichRBData F hF R q
    (projQ F R' q ∈ Qad_r F R' Qad_h ∧ R'.liftQ (projQ F R' q) = q) ∧
      projQ F R' q ∈ trustRegionSet F R' Qad_h (projQ F R' q) η ∧
      romJ F R' (projQ F R' q) = fomJ F q ∧
      R'.liftQ (romGradJ F R' (projQ F R' q)) = fomGradJ F q := by
  have hQ := enrichRBData_mem_range_liftQ F hF R q
  have hV := enrichRBData_mem_range_liftV F hF R q
  have hu0_mem : F.u₀ ∈ Set.range (enrichRBData F hF R q).liftV := by
    simpa only [fomPrimalU_zero] using hV.1 0
  have hv0_mem : F.v₀ ∈ Set.range (enrichRBData F hF R q).liftV :=
    range_liftV_subset_enrichRBData F hF R q hv0
  exact first_order_consistency_of_mem hF (isOrthonormalRB_enrichRBData F hF R q) hq hAq η hη
    hQ.1 hQ.2 hu0_mem hv0_mem hV.1 hV.2
    (enrichRBData_u0_r F hF R q) (enrichRBData_v0_r F hF R q)

/-- POD snapshot compression bridge (`main.tex:1119-1120`) in `EuclideanSpace ℝ (Fin N_V)`:
for any snapshot family `U` with Sirovich correlation eigensystem `(σ, a)` and truncation rank
`d ≤ M` satisfying `(M : ℝ) * podResidualEnergy σ d ≤ ε_POD ^ 2` with positive retained eigenvalues,
the `d`-mode POD basis is orthonormal and achieves squared projection error `≤ ε_POD ^ 2`. -/
theorem podBasis_orthonormal_and_residual_le {N_V M d : ℕ}
    {U : Fin M → EuclideanSpace ℝ (Fin N_V)} {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem U σ a) (hM : 0 < M) (hd : d ≤ M)
    (hpos : ∀ i : Fin d, 0 < σ (Fin.castLE hd i)) {ε_POD : ℝ}
    (hres : (M : ℝ) * ReducedOrder.podResidualEnergy σ d ≤ ε_POD ^ 2) :
    Orthonormal ℝ (ReducedOrder.snapshotPodBasis U σ a d hd) ∧
      ∑ m : Fin M,
          ‖U m - ReducedOrder.podProject (ReducedOrder.snapshotPodBasis U σ a d hd) (U m)‖ ^ 2 ≤
        ε_POD ^ 2 := by
  refine ⟨ReducedOrder.orthonormal_snapshotPodBasis heig hM hd hpos, ?_⟩
  rw [ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq heig hd,
    ← ReducedOrder.podResidualEnergy_def]
  exact hres

/-- `M_V`-orthonormal POD basis matrix built from discrete state snapshots
`V_snap : Fin M → (Fin F.N_V → ℝ)` via the spectral factor of `F.M_V`. -/
def mWeightedPodMatrix (F : FOMData) (hMV : F.M_V.PosDef) {M d : ℕ}
    (V_snap : Fin M → (Fin F.N_V → ℝ)) (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ) (hd : d ≤ M) :
    Matrix (Fin F.N_V) (Fin d) ℝ :=
  let U : Fin M → EuclideanSpace ℝ (Fin F.N_V) :=
    fun m ↦ WithLp.toLp 2 (posDefFactor F.M_V hMV *ᵥ V_snap m)
  let ϕ := ReducedOrder.snapshotPodBasis U σ a d hd
  Matrix.of fun r j ↦ (posDefFactorInv F.M_V hMV *ᵥ (ϕ j).ofLp) r

/-- Discrete `M_V`-weighted POD compression theorem (`main.tex:1119-1120`): connects state
snapshots in `(Fin F.N_V → ℝ, mInner F.M_V)` directly to `ReducedOrder.IsCorrelationEigenSystem`,
producing an `M_V`-orthonormal matrix `\Psi_{\mathrm{POD}}` with exact `M_V`-projection residual
bounded by `(M : ℝ) * podResidualEnergy σ d ≤ ε_POD ^ 2`. -/
theorem mWeightedPod_orthonormal_and_residual_le {F : FOMData} (hMV : F.M_V.PosDef) {M d : ℕ}
    (V_snap : Fin M → (Fin F.N_V → ℝ)) {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem
      (fun m ↦ WithLp.toLp 2 (posDefFactor F.M_V hMV *ᵥ V_snap m)) σ a)
    (hM : 0 < M) (hd : d ≤ M) (hpos : ∀ i : Fin d, 0 < σ (Fin.castLE hd i)) {ε_POD : ℝ}
    (hres : (M : ℝ) * ReducedOrder.podResidualEnergy σ d ≤ ε_POD ^ 2) :
    let Ψ := mWeightedPodMatrix F hMV V_snap σ a hd
    Ψᵀ * F.M_V * Ψ = 1 ∧
      ∑ m : Fin M, mNormSq F.M_V (V_snap m - Ψ *ᵥ (Ψᵀ *ᵥ (F.M_V *ᵥ V_snap m))) ≤ ε_POD ^ 2 := by
  intro Ψ
  let U : Fin M → EuclideanSpace ℝ (Fin F.N_V) :=
    fun m ↦ WithLp.toLp 2 (posDefFactor F.M_V hMV *ᵥ V_snap m)
  let ϕ := ReducedOrder.snapshotPodBasis U σ a d hd
  have hϕ : Orthonormal ℝ ϕ := ReducedOrder.orthonormal_snapshotPodBasis heig hM hd hpos
  have hcol : ∀ j : Fin d,
      posDefFactor F.M_V hMV *ᵥ (fun r ↦ Ψ r j) = (ϕ j).ofLp := fun j ↦ by
    have hΨj : (fun r ↦ Ψ r j) = posDefFactorInv F.M_V hMV *ᵥ (ϕ j).ofLp := rfl
    rw [hΨj, mulVec_mulVec, posDefFactor_mul_inv F.M_V hMV, one_mulVec]
  have hΨ_orth : Ψᵀ * F.M_V * Ψ = 1 := by
    ext i j
    have hij : (Ψᵀ * F.M_V * Ψ) i j = mInner F.M_V (fun r ↦ Ψ r i) (fun r ↦ Ψ r j) := by
      rw [mInner_def, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [transpose_apply, mulVec, dotProduct, Matrix.mul_apply]
    rw [hij, mInner_eq_inner_posDefFactor F.M_V hMV, hcol i, hcol j, WithLp.toLp_ofLp,
      WithLp.toLp_ofLp, orthonormal_iff_ite.mp hϕ i j, Matrix.one_apply]
  refine ⟨hΨ_orth, ?_⟩
  have hproj : ∀ m : Fin M,
      WithLp.toLp 2 (posDefFactor F.M_V hMV *ᵥ (Ψ *ᵥ (Ψᵀ *ᵥ (F.M_V *ᵥ V_snap m)))) =
        ReducedOrder.podProject ϕ (U m) := fun m ↦ by
    rw [ReducedOrder.podProject_def]
    let w : Fin d → ℝ := Ψᵀ *ᵥ (F.M_V *ᵥ V_snap m)
    have hcoeff : ∀ j : Fin d, w j = ⟪U m, ϕ j⟫_ℝ := fun j ↦ by
      have hm : w j = mInner F.M_V (fun r ↦ Ψ r j) (V_snap m) := by
        simp only [w, mInner_def, mulVec, dotProduct, transpose_apply]
      rw [hm, mInner_eq_inner_posDefFactor F.M_V hMV, hcol j, WithLp.toLp_ofLp, real_inner_comm]
    have hmul : Ψ *ᵥ w = ∑ j : Fin d, ⟪U m, ϕ j⟫_ℝ • (fun r ↦ Ψ r j) := by
      ext r
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j, mul_comm]
    change WithLp.toLp 2 (posDefFactor F.M_V hMV *ᵥ (Ψ *ᵥ w)) = _
    rw [hmul, mulVec_sum]
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec_smul]
    have hsum_ofLp :
        (∑ j : Fin d, ⟪U m, ϕ j⟫_ℝ • ϕ j).ofLp r =
          ∑ j : Fin d, ⟪U m, ϕ j⟫_ℝ * (ϕ j).ofLp r := by
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum_ofLp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [congr_fun (hcol j) r]
  have hnorm : ∀ m : Fin M,
      mNormSq F.M_V (V_snap m - Ψ *ᵥ (Ψᵀ *ᵥ (F.M_V *ᵥ V_snap m))) =
        ‖U m - ReducedOrder.podProject ϕ (U m)‖ ^ 2 := fun m ↦ by
    rw [mNormSq_def, mInner_eq_inner_posDefFactor F.M_V hMV, mulVec_sub,
      show WithLp.toLp 2 (posDefFactor F.M_V hMV *ᵥ V_snap m -
          posDefFactor F.M_V hMV *ᵥ (Ψ *ᵥ (Ψᵀ *ᵥ (F.M_V *ᵥ V_snap m)))) =
        U m - WithLp.toLp 2 (posDefFactor F.M_V hMV *ᵥ (Ψ *ᵥ (Ψᵀ *ᵥ (F.M_V *ᵥ V_snap m)))) from
        rfl,
      hproj m, real_inner_self_eq_norm_sq]
  simp_rw [hnorm]
  exact (podBasis_orthonormal_and_residual_le heig hM hd hpos hres).2

end EnrichmentAndPOD

/-! ### 3. Algorithm 1: Outer TR-IRGNM Iteration & Invariants -/

section AlgorithmOne

/-- Algorithm 1 (`\label{algo:TR_IRGNM}`, `main.tex:1126`) configuration parameters. -/
@[ext]
structure TRIRGNMConfig where
  /-- Measurement noise level `\delta > 0`. -/
  δ : ℝ
  /-- Full-order discrepancy principle multiplier `\tau > 1`. -/
  τ : ℝ
  /-- Reduced discrepancy principle multiplier `\tilde{\tau} > 1`. -/
  τ_tilde : ℝ
  /-- Agreement ratio enlargement threshold `\beta_2 \in [3/4, 1)`. -/
  β₂ : ℝ
  /-- Trust-region radius shrinking factor `\beta_3 \in (0, 1)`. -/
  β₃ : ℝ
  /-- Maximal trust-region radius `\eta_{\max} > 0`. -/
  η_max : ℝ
  /-- Positivity of noise level `\delta > 0`. -/
  hδ : 0 < δ
  /-- Discrepancy factor `\tau > 1`. -/
  hτ : 1 < τ
  /-- Reduced discrepancy factor `\tilde{\tau} > 1`. -/
  hτ_tilde : 1 < τ_tilde
  /-- Lower bound `\beta_2 \ge 3/4`. -/
  hβ₂_lo : 3 / 4 ≤ β₂
  /-- Upper bound `\beta_2 < 1`. -/
  hβ₂_hi : β₂ < 1
  /-- Positivity `\beta_3 > 0`. -/
  hβ₃_lo : 0 < β₃
  /-- Contraction bound `\beta_3 < 1`. -/
  hβ₃_hi : β₃ < 1
  /-- Positivity of maximal radius `\eta_{\max} > 0`. -/
  hη_max : 0 < η_max

/-- State of the outer TR-IRGNM iteration (`main.tex:1127-1147`). -/
structure TRIRGNMState (F : FOMData) where
  /-- Current full-order parameter iterate `q^{(i)} \in Q_h`. -/
  q : Q_h F.N_Q
  /-- Current reduced-basis surrogate `(Q_r^{(i)}, V_r^{(i)})`. -/
  R : RBData F
  /-- Current reduced-space parameter coordinates `q_r^{(i)} \in Q_r^{(i)}`. -/
  q_r : Q_h R.n_Q
  /-- Current trust-region radius `\eta^{(i)}`. -/
  η : ℝ

/-- Initial state of Algorithm 1 (`main.tex:1127`) constructed from `initRBData F hF q₀ q_circ`. -/
def initTRIRGNMState (F : FOMData) (hF : IsWellPosedFOM F) (q₀ q_circ : Q_h F.N_Q)
    (η₀ : ℝ) : TRIRGNMState F :=
  let R₀ := initRBData F hF q₀ q_circ
  { q := q₀
    R := R₀
    q_r := projQ F R₀ q₀
    η := η₀ }

lemma initTRIRGNMState_q (F : FOMData) (hF : IsWellPosedFOM F) (q₀ q_circ : Q_h F.N_Q)
    (η₀ : ℝ) : (initTRIRGNMState F hF q₀ q_circ η₀).q = q₀ := by rfl

lemma initTRIRGNMState_R (F : FOMData) (hF : IsWellPosedFOM F) (q₀ q_circ : Q_h F.N_Q)
    (η₀ : ℝ) : (initTRIRGNMState F hF q₀ q_circ η₀).R = initRBData F hF q₀ q_circ := by rfl

lemma initTRIRGNMState_η (F : FOMData) (hF : IsWellPosedFOM F) (q₀ q_circ : Q_h F.N_Q)
    (η₀ : ℝ) : (initTRIRGNMState F hF q₀ q_circ η₀).η = η₀ := by rfl

/-- Single step of Algorithm 1 (`\label{algo:TR_IRGNM}`, `main.tex:1128-1147`) given trial reduced
candidate `q_trial_r : Q_h st.R.n_Q`. -/
def trIRGNMStep (F : FOMData) (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    (st : TRIRGNMState F) (q_trial_r : Q_h st.R.n_Q) : TRIRGNMState F := by
  classical
  exact if fomDiscrepancyHolds F cfg.τ cfg.δ st.q then
    st
  else
    let q_trial := st.R.liftQ q_trial_r
    if fomJ F st.q ≤ fomJ F q_trial then
      { q := st.q
        R := st.R
        q_r := st.q_r
        η := updateRadius cfg.β₂ cfg.β₃ cfg.η_max false 0 st.η }
    else
      let R' := enrichRBData F hF st.R q_trial
      let ρ_val := agreementRatio F st.R st.q_r q_trial_r
      { q := q_trial
        R := R'
        q_r := projQ F R' q_trial
        η := updateRadius cfg.β₂ cfg.β₃ cfg.η_max true ρ_val st.η }

lemma trIRGNMStep_of_stop (F : FOMData) (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    {st : TRIRGNMState F} (hstop : fomDiscrepancyHolds F cfg.τ cfg.δ st.q)
    (q_trial_r : Q_h st.R.n_Q) :
    trIRGNMStep F hF cfg st q_trial_r = st := by
  classical
  change (if fomDiscrepancyHolds F cfg.τ cfg.δ st.q then st else _) = st
  exact ite_eq_left hstop

lemma trIRGNMStep_of_reject (F : FOMData) (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    {st : TRIRGNMState F} (hact : ¬ fomDiscrepancyHolds F cfg.τ cfg.δ st.q)
    {q_trial_r : Q_h st.R.n_Q} (hrej : fomJ F st.q ≤ fomJ F (st.R.liftQ q_trial_r)) :
    trIRGNMStep F hF cfg st q_trial_r =
      { q := st.q, R := st.R, q_r := st.q_r,
        η := updateRadius cfg.β₂ cfg.β₃ cfg.η_max false 0 st.η } := by
  classical
  change (if fomDiscrepancyHolds F cfg.τ cfg.δ st.q then st else _) = _
  rw [ite_eq_right hact]
  exact ite_eq_left hrej

lemma trIRGNMStep_of_accept (F : FOMData) (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    {st : TRIRGNMState F} (hact : ¬ fomDiscrepancyHolds F cfg.τ cfg.δ st.q)
    {q_trial_r : Q_h st.R.n_Q} (hacc : ¬ fomJ F st.q ≤ fomJ F (st.R.liftQ q_trial_r)) :
    let q_trial := st.R.liftQ q_trial_r
    let R' := enrichRBData F hF st.R q_trial
    let ρ_val := agreementRatio F st.R st.q_r q_trial_r
    trIRGNMStep F hF cfg st q_trial_r =
      { q := q_trial, R := R', q_r := projQ F R' q_trial,
        η := updateRadius cfg.β₂ cfg.β₃ cfg.η_max true ρ_val st.η } := by
  classical
  intro q_trial R' ρ_val
  change (if fomDiscrepancyHolds F cfg.τ cfg.δ st.q then st else _) = _
  rw [ite_eq_right hact]
  exact ite_eq_right hacc

/-- Iterated trajectory of Algorithm 1 (`Nat.rec`) driven by a trial subproblem solver `solve`. -/
def trIRGNMIter (F : FOMData) (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    (st₀ : TRIRGNMState F) (solve : (st : TRIRGNMState F) → Q_h st.R.n_Q) :
    ℕ → TRIRGNMState F
  | 0 => st₀
  | i + 1 =>
    let st := trIRGNMIter F hF cfg st₀ solve i
    trIRGNMStep F hF cfg st (solve st)

@[simp] lemma trIRGNMIter_zero (F : FOMData) (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    (st₀ : TRIRGNMState F) (solve : (st : TRIRGNMState F) → Q_h st.R.n_Q) :
    trIRGNMIter F hF cfg st₀ solve 0 = st₀ := by rfl

lemma trIRGNMIter_succ (F : FOMData) (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    (st₀ : TRIRGNMState F) (solve : (st : TRIRGNMState F) → Q_h st.R.n_Q) (i : ℕ) :
    trIRGNMIter F hF cfg st₀ solve (i + 1) =
      trIRGNMStep F hF cfg (trIRGNMIter F hF cfg st₀ solve i)
        (solve (trIRGNMIter F hF cfg st₀ solve i)) := by rfl

/-- Inductive state invariant for Algorithm 1: admissibility, Gram-orthonormality, coordinate
consistency, snapshot and initial-state inclusions, and trust-region radius bounds. -/
def trIRGNMStateInv (F : FOMData) (cfg : TRIRGNMConfig) (Qad_h : Set (Q_h F.N_Q))
    (st : TRIRGNMState F) : Prop :=
  st.q ∈ Qad_h ∧
    IsOrthonormalRB F st.R ∧
    st.R.liftQ st.q_r = st.q ∧
    st.R.liftV st.R.u0_r = F.u₀ ∧
    st.R.liftV st.R.v0_r = F.v₀ ∧
    F.v₀ ∈ Set.range st.R.liftV ∧
    (∀ k, fomPrimalU F st.q.ofLp k ∈ Set.range st.R.liftV) ∧
    (∀ k, fomAdjointP F st.q k ∈ Set.range st.R.liftV) ∧
    fomGradJ F st.q ∈ Set.range st.R.liftQ ∧
    0 < st.η ∧
    st.η ≤ cfg.η_max

private lemma trIRGNMStateInv_init (F : FOMData) (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    {Qad_h : Set (Q_h F.N_Q)} {q₀ : Q_h F.N_Q} (hq₀ : q₀ ∈ Qad_h) (q_circ : Q_h F.N_Q)
    {η₀ : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ cfg.η_max) :
    trIRGNMStateInv F cfg Qad_h (initTRIRGNMState F hF q₀ q_circ η₀) := by
  let R₀ := initRBData F hF q₀ q_circ
  have hR₀ := isOrthonormalRB_initRBData F hF q₀ q_circ
  have hQ := initRBData_mem_range_liftQ F hF q₀ q_circ
  have hV := initRBData_mem_range_liftV F hF q₀ q_circ
  have hu0 : R₀.liftV R₀.u0_r = F.u₀ := by
    rw [initRBData_u0_r F hF q₀ q_circ]
    exact liftV_projV_of_mem_range hR₀ hV.1
  have hv0 : R₀.liftV R₀.v0_r = F.v₀ := by
    rw [initRBData_v0_r F hF q₀ q_circ]
    exact liftV_projV_of_mem_range hR₀ hV.2.1
  exact ⟨hq₀, hR₀, liftQ_projQ_of_mem_range hR₀ hQ.1, hu0, hv0, hV.2.1, hV.2.2.1, hV.2.2.2,
    hQ.2.2, hη₀_pos, hη₀_le⟩

private lemma trIRGNMStateInv_step {F : FOMData} (hF : IsWellPosedFOM F) {cfg : TRIRGNMConfig}
    {Qad_h : Set (Q_h F.N_Q)} {st : TRIRGNMState F} (hst : trIRGNMStateInv F cfg Qad_h st)
    {q_trial_r : Q_h st.R.n_Q} (htrial : q_trial_r ∈ trustRegionSet F st.R Qad_h st.q_r st.η) :
    trIRGNMStateInv F cfg Qad_h (trIRGNMStep F hF cfg st q_trial_r) := by
  rcases hst with ⟨hq, hR, hlift, hu0, hv0, hv0_mem, hu_mem, hp_mem, hg_mem, hη_lo, hη_hi⟩
  by_cases hstop : fomDiscrepancyHolds F cfg.τ cfg.δ st.q
  · rw [trIRGNMStep_of_stop F hF cfg hstop]
    exact ⟨hq, hR, hlift, hu0, hv0, hv0_mem, hu_mem, hp_mem, hg_mem, hη_lo, hη_hi⟩
  · by_cases hrej : fomJ F st.q ≤ fomJ F (st.R.liftQ q_trial_r)
    · rw [trIRGNMStep_of_reject F hF cfg hstop hrej]
      have hη' := updateRadius_pos_and_le (β₂ := cfg.β₂) (ρ_val := 0) cfg.hβ₃_lo cfg.hβ₃_hi
        cfg.hη_max hη_lo hη_hi false
      exact ⟨hq, hR, hlift, hu0, hv0, hv0_mem, hu_mem, hp_mem, hg_mem, hη'.1, hη'.2⟩
    · rw [trIRGNMStep_of_accept F hF cfg hstop hrej]
      let q' := st.R.liftQ q_trial_r
      let R' := enrichRBData F hF st.R q'
      have hR' := isOrthonormalRB_enrichRBData F hF st.R q'
      have hQ' := enrichRBData_mem_range_liftQ F hF st.R q'
      have hV' := enrichRBData_mem_range_liftV F hF st.R q'
      have hv0_mem' : F.v₀ ∈ Set.range R'.liftV :=
        range_liftV_subset_enrichRBData F hF st.R q' hv0_mem
      have hu0_mem' : F.u₀ ∈ Set.range R'.liftV := by
        simpa only [fomPrimalU_zero] using hV'.1 0
      have hu0' : R'.liftV R'.u0_r = F.u₀ := by
        rw [enrichRBData_u0_r F hF st.R q']
        exact liftV_projV_of_mem_range hR' hu0_mem'
      have hv0' : R'.liftV R'.v0_r = F.v₀ := by
        rw [enrichRBData_v0_r F hF st.R q']
        exact liftV_projV_of_mem_range hR' hv0_mem'
      have hη' := updateRadius_pos_and_le (β₂ := cfg.β₂)
        (ρ_val := agreementRatio F st.R st.q_r q_trial_r) cfg.hβ₃_lo cfg.hβ₃_hi
        cfg.hη_max hη_lo hη_hi true
      have hq'_ad : q' ∈ Qad_h :=
        mem_Qad_r_iff.mp ((mem_trustRegionSet_iff F st.R Qad_h st.q_r st.η q_trial_r).mp htrial).1
      exact ⟨hq'_ad, hR', liftQ_projQ_of_mem_range hR' hQ'.1, hu0', hv0',
        hv0_mem', hV'.1, hV'.2, hQ'.2, hη'.1, hη'.2⟩

/-- **Algorithm 1 Invariant Theorem (`\label{algo:TR_IRGNM}`, `\eqref{eq:tr_compliance_cond}`)**:
for any trial solver returning reduced trust-region candidates, every iterate `i : ℕ` preserves
admissibility, Gram-orthonormality, lifted coordinates, radius bounds, and exact first-order
surrogate consistency. -/
theorem trIRGNMIter_invariant {F : FOMData} (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    {Qad_h : Set (Q_h F.N_Q)} (hpsd : ∀ q ∈ Qad_h, (A_h F q.ofLp).PosSemidef)
    {q₀ : Q_h F.N_Q} (hq₀ : q₀ ∈ Qad_h) (q_circ : Q_h F.N_Q)
    {η₀ : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ cfg.η_max)
    (solve : (st : TRIRGNMState F) → Q_h st.R.n_Q)
    (hsolve : ∀ st, st.q_r ∈ Qad_r F st.R Qad_h → 0 ≤ st.η →
      solve st ∈ trustRegionSet F st.R Qad_h st.q_r st.η)
    (i : ℕ) :
    let st := trIRGNMIter F hF cfg (initTRIRGNMState F hF q₀ q_circ η₀) solve i
    st.q ∈ Qad_h ∧
      IsOrthonormalRB F st.R ∧
      st.R.liftQ st.q_r = st.q ∧
      0 < st.η ∧
      st.η ≤ cfg.η_max ∧
      romJ F st.R st.q_r = fomJ F st.q ∧
      st.R.liftQ (romGradJ F st.R st.q_r) = fomGradJ F st.q := by
  let st₀ := initTRIRGNMState F hF q₀ q_circ η₀
  have hinv : ∀ j, trIRGNMStateInv F cfg Qad_h (trIRGNMIter F hF cfg st₀ solve j) := by
    intro j
    induction j with
    | zero => exact trIRGNMStateInv_init F hF cfg hq₀ q_circ hη₀_pos hη₀_le
    | succ k ih =>
      rw [trIRGNMIter_succ]
      let stk := trIRGNMIter F hF cfg st₀ solve k
      have hq_r : stk.q_r ∈ Qad_r F stk.R Qad_h := by
        rw [mem_Qad_r_iff, ih.2.2.1]
        exact ih.1
      exact trIRGNMStateInv_step hF ih (hsolve stk hq_r ih.2.2.2.2.2.2.2.2.2.1.le)
  rcases hinv i with ⟨hq, hR, hlift, hu0, hv0, _, hu_mem, hp_mem, hg_mem, hη_lo, hη_hi⟩
  have hcons := rom_first_order_consistency hF hR
    (q_r := (trIRGNMIter F hF cfg st₀ solve i).q_r)
    (by rw [hlift]; exact hpsd _ hq) hu0 hv0
    (by rw [hlift]; exact hu_mem)
    (by rw [hlift]; exact hp_mem)
    (by rw [hlift]; exact hg_mem)
  rw [hlift] at hcons
  exact ⟨hq, hR, hlift, hη_lo, hη_hi, hcons.1, hcons.2⟩

/-- **Monotone Full-Order Objective Descent**: each step of Algorithm 1 never increases `fomJ`,
and strictly decreases `fomJ` whenever the trial step is active and accepted. -/
theorem trIRGNMStep_fomJ_le {F : FOMData} (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    (st : TRIRGNMState F) (q_trial_r : Q_h st.R.n_Q) :
    fomJ F (trIRGNMStep F hF cfg st q_trial_r).q ≤ fomJ F st.q ∧
      (¬ fomDiscrepancyHolds F cfg.τ cfg.δ st.q →
        trialDecayHolds F st.q (st.R.liftQ q_trial_r) →
        fomJ F (trIRGNMStep F hF cfg st q_trial_r).q < fomJ F st.q) := by
  by_cases hstop : fomDiscrepancyHolds F cfg.τ cfg.δ st.q
  · rw [trIRGNMStep_of_stop F hF cfg hstop]
    exact ⟨le_rfl, fun hnot _ ↦ absurd hstop hnot⟩
  · by_cases hrej : fomJ F st.q ≤ fomJ F (st.R.liftQ q_trial_r)
    · rw [trIRGNMStep_of_reject F hF cfg hstop hrej]
      exact ⟨le_rfl, fun _ hlt ↦
        absurd ((trialDecayHolds_def F st.q (st.R.liftQ q_trial_r)).mp hlt) (not_lt.mpr hrej)⟩
    · rw [trIRGNMStep_of_accept F hF cfg hstop hrej]
      have hlt : fomJ F (st.R.liftQ q_trial_r) < fomJ F st.q := not_le.mp hrej
      exact ⟨hlt.le, fun _ _ ↦ hlt⟩

/-- **Monotone Full-Order Objective Descent along `trIRGNMIter`**: `i ↦ fomJ F (st i).q` is
antitone on `ℕ`. -/
theorem trIRGNMIter_fomJ_antitone (F : FOMData) (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig)
    (st₀ : TRIRGNMState F) (solve : (st : TRIRGNMState F) → Q_h st.R.n_Q) :
    Antitone (fun i ↦ fomJ F (trIRGNMIter F hF cfg st₀ solve i).q) :=
  antitone_nat_of_succ_le fun i ↦
    (trIRGNMStep_fomJ_le hF cfg (trIRGNMIter F hF cfg st₀ solve i)
      (solve (trIRGNMIter F hF cfg st₀ solve i))).1

/-- Strict full-order objective descent on every active accepted iteration of `trIRGNMIter`. -/
theorem trIRGNMIter_fomJ_strict_of_accepted (F : FOMData) (hF : IsWellPosedFOM F)
    (cfg : TRIRGNMConfig) (st₀ : TRIRGNMState F)
    (solve : (st : TRIRGNMState F) → Q_h st.R.n_Q) {i : ℕ}
    (hact : ¬ fomDiscrepancyHolds F cfg.τ cfg.δ (trIRGNMIter F hF cfg st₀ solve i).q)
    (hacc : trialDecayHolds F (trIRGNMIter F hF cfg st₀ solve i).q
      ((trIRGNMIter F hF cfg st₀ solve i).R.liftQ
        (solve (trIRGNMIter F hF cfg st₀ solve i)))) :
    fomJ F (trIRGNMIter F hF cfg st₀ solve (i + 1)).q <
      fomJ F (trIRGNMIter F hF cfg st₀ solve i).q :=
  (trIRGNMStep_fomJ_le hF cfg (trIRGNMIter F hF cfg st₀ solve i)
    (solve (trIRGNMIter F hF cfg st₀ solve i))).2 hact hacc

/-- **Geometric Trust-Region Contraction on Consecutive Rejections**: if `m` consecutive steps
starting at `i` are active and rejected, `(st (i + m)).η = cfg.β₃ ^ m * (st i).η`. -/
theorem trIRGNMIter_eta_consecutive_reject (F : FOMData) (hF : IsWellPosedFOM F)
    (cfg : TRIRGNMConfig) (st₀ : TRIRGNMState F)
    (solve : (st : TRIRGNMState F) → Q_h st.R.n_Q) (i m : ℕ)
    (hrej : ∀ k < m,
      ¬ fomDiscrepancyHolds F cfg.τ cfg.δ (trIRGNMIter F hF cfg st₀ solve (i + k)).q ∧
      fomJ F (trIRGNMIter F hF cfg st₀ solve (i + k)).q ≤
        fomJ F ((trIRGNMIter F hF cfg st₀ solve (i + k)).R.liftQ
          (solve (trIRGNMIter F hF cfg st₀ solve (i + k))))) :
    (trIRGNMIter F hF cfg st₀ solve (i + m)).η =
      cfg.β₃ ^ m * (trIRGNMIter F hF cfg st₀ solve i).η := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := hrej m (Nat.lt_succ_self m)
    have ih' := ih fun k hk ↦ hrej k (Nat.lt_succ_of_lt hk)
    rw [← add_assoc, trIRGNMIter_succ, trIRGNMStep_of_reject F hF cfg hm.1 hm.2,
      updateRadius_false, ih']
    ring

/-- Trust-region radius converges to `0` under sustained consecutive active rejections
(`0 < β₃ < 1`). -/
theorem tendsto_trIRGNMIter_eta_of_always_reject (F : FOMData) (hF : IsWellPosedFOM F)
    (cfg : TRIRGNMConfig) (st₀ : TRIRGNMState F)
    (solve : (st : TRIRGNMState F) → Q_h st.R.n_Q) (i : ℕ)
    (hrej : ∀ k : ℕ,
      ¬ fomDiscrepancyHolds F cfg.τ cfg.δ (trIRGNMIter F hF cfg st₀ solve (i + k)).q ∧
      fomJ F (trIRGNMIter F hF cfg st₀ solve (i + k)).q ≤
        fomJ F ((trIRGNMIter F hF cfg st₀ solve (i + k)).R.liftQ
          (solve (trIRGNMIter F hF cfg st₀ solve (i + k))))) :
    Filter.Tendsto (fun m ↦ (trIRGNMIter F hF cfg st₀ solve (i + m)).η) Filter.atTop (𝓝 0) := by
  have heq : (fun m ↦ (trIRGNMIter F hF cfg st₀ solve (i + m)).η) =
      fun m ↦ cfg.β₃ ^ m * (trIRGNMIter F hF cfg st₀ solve i).η :=
    funext fun m ↦ trIRGNMIter_eta_consecutive_reject F hF cfg st₀ solve i m fun k _ ↦ hrej k
  rw [heq]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one cfg.hβ₃_lo.le cfg.hβ₃_hi).mul_const _

/-- **Discrepancy Stopping Stability (`main.tex:1032`, `1128`)**: once `fomDiscrepancyHolds` holds
at iteration `i₀`, all subsequent states remain fixed (`st (i₀ + k) = st i₀`) and
`fomDiscrepancyHolds` holds for all `j ≥ i₀`. -/
theorem trIRGNMIter_stopping_stable (F : FOMData) (hF : IsWellPosedFOM F)
    (cfg : TRIRGNMConfig) (st₀ : TRIRGNMState F)
    (solve : (st : TRIRGNMState F) → Q_h st.R.n_Q) {i₀ : ℕ}
    (hstop : fomDiscrepancyHolds F cfg.τ cfg.δ (trIRGNMIter F hF cfg st₀ solve i₀).q) :
    (∀ k : ℕ, trIRGNMIter F hF cfg st₀ solve (i₀ + k) = trIRGNMIter F hF cfg st₀ solve i₀) ∧
      ∀ j : ℕ, i₀ ≤ j →
        fomDiscrepancyHolds F cfg.τ cfg.δ (trIRGNMIter F hF cfg st₀ solve j).q := by
  have hconst : ∀ k : ℕ,
      trIRGNMIter F hF cfg st₀ solve (i₀ + k) = trIRGNMIter F hF cfg st₀ solve i₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc, trIRGNMIter_succ, ih, trIRGNMStep_of_stop F hF cfg hstop]
  refine ⟨hconst, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rwa [hconst k]

/-- Lower bound `(1 / 2) * (cfg.τ * cfg.δ) ^ 2 ≤ fomJ F (st i).q` prior to discrepancy
termination (`main.tex:1032`). -/
theorem trIRGNMIter_discrepancy_before_stop (F : FOMData) (hF : IsWellPosedFOM F)
    (cfg : TRIRGNMConfig) (st₀ : TRIRGNMState F)
    (solve : (st : TRIRGNMState F) → Q_h st.R.n_Q) {i₀ : ℕ}
    (hmin : ∀ i < i₀, ¬ fomDiscrepancyHolds F cfg.τ cfg.δ (trIRGNMIter F hF cfg st₀ solve i).q)
    {i : ℕ} (hi : i < i₀) :
    (1 / 2) * (cfg.τ * cfg.δ) ^ 2 ≤ fomJ F (trIRGNMIter F hF cfg st₀ solve i).q :=
  le_of_not_ge (hmin i hi)

/-- Concrete global-minimizer subproblem solver (`\eqref{eq:TR_Problem}`) built directly from
`exists_trustRegion_minimizer_of_isWellPosed`. -/
def trMinimizerSolver (F : FOMData) (hF : IsWellPosedFOM F) (Qad_h : Set (Q_h F.N_Q))
    (hclosed : IsClosed Qad_h) (hpsd : ∀ q ∈ Qad_h, (A_h F q.ofLp).PosSemidef)
    (st : TRIRGNMState F) : Q_h st.R.n_Q := by
  classical
  exact if h : IsOrthonormalRB F st.R ∧ st.q_r ∈ Qad_r F st.R Qad_h ∧ 0 ≤ st.η then
    (exists_trustRegion_minimizer_of_isWellPosed hF h.1 hclosed hpsd h.2.1 h.2.2).choose
  else
    st.q_r

/-- Every candidate produced by `trMinimizerSolver` is an exact global minimizer in
`trustRegionSet`. -/
theorem trMinimizerSolver_isROMMinimizer {F : FOMData} (hF : IsWellPosedFOM F)
    {Qad_h : Set (Q_h F.N_Q)} (hclosed : IsClosed Qad_h)
    (hpsd : ∀ q ∈ Qad_h, (A_h F q.ofLp).PosSemidef) {st : TRIRGNMState F}
    (hR : IsOrthonormalRB F st.R) (hq_r : st.q_r ∈ Qad_r F st.R Qad_h) (hη : 0 ≤ st.η) :
    IsROMMinimizer F st.R (trustRegionSet F st.R Qad_h st.q_r st.η)
      (trMinimizerSolver F hF Qad_h hclosed hpsd st) := by
  classical
  change IsROMMinimizer F st.R (trustRegionSet F st.R Qad_h st.q_r st.η)
    (if h : IsOrthonormalRB F st.R ∧ st.q_r ∈ Qad_r F st.R Qad_h ∧ 0 ≤ st.η then
      (exists_trustRegion_minimizer_of_isWellPosed hF h.1 hclosed hpsd h.2.1 h.2.2).choose
    else st.q_r)
  rw [dite_eq_left ⟨hR, hq_r, hη⟩]
  exact (exists_trustRegion_minimizer_of_isWellPosed hF hR hclosed hpsd hq_r hη).choose_spec

/-- Full invariant specialization for `trIRGNMIter` driven by `trMinimizerSolver`. -/
theorem trIRGNMIter_minimizerSolver_invariant {F : FOMData} (hF : IsWellPosedFOM F)
    (cfg : TRIRGNMConfig) {Qad_h : Set (Q_h F.N_Q)} (hclosed : IsClosed Qad_h)
    (hpsd : ∀ q ∈ Qad_h, (A_h F q.ofLp).PosSemidef) {q₀ : Q_h F.N_Q} (hq₀ : q₀ ∈ Qad_h)
    (q_circ : Q_h F.N_Q) {η₀ : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ cfg.η_max) (i : ℕ) :
    let st := trIRGNMIter F hF cfg (initTRIRGNMState F hF q₀ q_circ η₀)
      (trMinimizerSolver F hF Qad_h hclosed hpsd) i
    st.q ∈ Qad_h ∧
      IsOrthonormalRB F st.R ∧
      st.R.liftQ st.q_r = st.q ∧
      0 < st.η ∧
      st.η ≤ cfg.η_max ∧
      romJ F st.R st.q_r = fomJ F st.q ∧
      st.R.liftQ (romGradJ F st.R st.q_r) = fomGradJ F st.q := by
  let st₀ := initTRIRGNMState F hF q₀ q_circ η₀
  let solve := trMinimizerSolver F hF Qad_h hclosed hpsd
  have hinv : ∀ j, trIRGNMStateInv F cfg Qad_h (trIRGNMIter F hF cfg st₀ solve j) := by
    intro j
    induction j with
    | zero => exact trIRGNMStateInv_init F hF cfg hq₀ q_circ hη₀_pos hη₀_le
    | succ k ih =>
      rw [trIRGNMIter_succ]
      let stk := trIRGNMIter F hF cfg st₀ solve k
      have hq_r : stk.q_r ∈ Qad_r F stk.R Qad_h := by
        rw [mem_Qad_r_iff, ih.2.2.1]; exact ih.1
      have hmin := trMinimizerSolver_isROMMinimizer hF hclosed hpsd ih.2.1 hq_r
        ih.2.2.2.2.2.2.2.2.2.1.le
      exact trIRGNMStateInv_step hF ih
        ((isROMMinimizer_iff F stk.R _ (solve stk)).mp hmin).1
  rcases hinv i with ⟨hq, hR, hlift, hu0, hv0, _, hu_mem, hp_mem, hg_mem, hη_lo, hη_hi⟩
  have hcons := rom_first_order_consistency hF hR
    (q_r := (trIRGNMIter F hF cfg st₀ solve i).q_r)
    (by rw [hlift]; exact hpsd _ hq) hu0 hv0
    (by rw [hlift]; exact hu_mem)
    (by rw [hlift]; exact hp_mem)
    (by rw [hlift]; exact hg_mem)
  rw [hlift] at hcons
  exact ⟨hq, hR, hlift, hη_lo, hη_hi, hcons.1, hcons.2⟩

end AlgorithmOne

/-! ### 4. Concrete Nontrivial Domain Witness -/

section Witness

/-- Concrete nontrivial 2D-parameter, 2D-state `FOMData` and `TRIRGNMConfig` witness jointly
satisfying `IsWellPosedFOM`, `IsAdmissibleFOMSet`, and all Algorithm 1 invariants at every
iteration `i : ℕ`. -/
theorem trIRGNM_nontrivial_witness :
    ∃ (F : FOMData) (hF : IsWellPosedFOM F) (cfg : TRIRGNMConfig) (Qad_h : Set (Q_h F.N_Q))
      (hQad : IsAdmissibleFOMSet F Qad_h) (q₀ q_circ : Q_h F.N_Q),
      q₀ ∈ Qad_h ∧
        ∀ i : ℕ,
          let st := trIRGNMIter F hF cfg (initTRIRGNMState F hF q₀ q_circ cfg.η_max)
            (trMinimizerSolver F hF Qad_h
              ((isAdmissibleFOMSet_def F Qad_h).mp hQad).2.1
              (fun q hq ↦ (((isAdmissibleFOMSet_def F Qad_h).mp hQad).2.2.2 q hq).posSemidef)) i
          st.q ∈ Qad_h ∧ IsOrthonormalRB F st.R ∧ romJ F st.R st.q_r = fomJ F st.q := by
  let F : FOMData :=
    { N_Q := 2
      N_V := 2
      N_C := 1
      K := 1
      dt := 1
      ζ := 1 / 2
      ρ := 1
      M_Q := 1
      M_H := 1
      M_V := 1
      M_C := 1
      C_mat := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
      A₀ := 1
      Ap := fun _ ↦ 1
      u₀ := 0
      v₀ := fun j ↦ if j = 0 then 1 else 0
      l_h := 0
      y_h_delta := 0 }
  have h1_pd : ∀ {n : ℕ}, (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := fun {n} ↦ by
    refine .of_dotProduct_mulVec_pos isHermitian_one fun x hx ↦ ?_
    simp only [star_trivial, one_mulVec]
    obtain ⟨j, hj⟩ : ∃ j : Fin n, x j ≠ 0 :=
      by_contra fun h ↦ hx (funext fun j ↦ by_contra fun hj ↦ h ⟨j, hj⟩)
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (x k))
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  have hF : IsWellPosedFOM F :=
    (isWellPosedFOM_def F).mpr ⟨Nat.zero_lt_one, zero_lt_one, ⟨le_rfl, by norm_num⟩, zero_lt_one,
      h1_pd, h1_pd, h1_pd, h1_pd, isSymm_one, fun _ ↦ isSymm_one⟩
  let cfg : TRIRGNMConfig :=
    { δ := 1 / 4
      τ := 2
      τ_tilde := 2
      β₂ := 3 / 4
      β₃ := 1 / 2
      η_max := 1
      hδ := by norm_num
      hτ := by norm_num
      hτ_tilde := by norm_num
      hβ₂_lo := le_rfl
      hβ₂_hi := by norm_num
      hβ₃_lo := by norm_num
      hβ₃_hi := by norm_num
      hη_max := one_pos }
  let Qad_h : Set (Q_h 2) := {q | ∀ p : Fin 2, 0 ≤ q.ofLp p}
  have hQad : IsAdmissibleFOMSet F Qad_h := by
    refine (isAdmissibleFOMSet_def F Qad_h).mpr ⟨⟨0, fun _ ↦ le_rfl⟩, ?_, ?_, ?_⟩
    · have heq : Qad_h = ⋂ p : Fin 2, {q : Q_h 2 | 0 ≤ q.ofLp p} := by ext q; simp [Qad_h]
      rw [heq]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ p)
    · intro x hx y hy a b ha hb _ p
      exact add_nonneg (mul_nonneg ha (hx p)) (mul_nonneg hb (hy p))
    · intro q hq
      refine .of_dotProduct_mulVec_pos
        (isHermitian_iff_isSymm.mpr (A_h_isSymm isSymm_one (fun _ ↦ isSymm_one) q.ofLp))
        fun x hx ↦ ?_
      simp only [star_trivial, A_h_def, add_mulVec, sum_mulVec, smul_mulVec,
        dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul, F, one_mulVec]
      have hxx : 0 < dotProduct x x := by
        simpa only [star_trivial, one_mulVec] using h1_pd.dotProduct_mulVec_pos hx
      have hsum : 0 ≤ ∑ p : Fin 2, q.ofLp p * dotProduct x x :=
        Finset.sum_nonneg fun p _ ↦ mul_nonneg (hq p) hxx.le
      linarith
  let q₀ : Q_h 2 := WithLp.toLp 2 (fun _ ↦ 1)
  have hq₀ : q₀ ∈ Qad_h := fun _ ↦ zero_le_one
  refine ⟨F, hF, cfg, Qad_h, hQad, q₀, 0, hq₀, fun i ↦ ?_⟩
  have hinv := trIRGNMIter_minimizerSolver_invariant hF cfg
    ((isAdmissibleFOMSet_def F Qad_h).mp hQad).2.1
    (fun q hq ↦ (((isAdmissibleFOMSet_def F Qad_h).mp hQad).2.2.2 q hq).posSemidef)
    hq₀ 0 cfg.hη_max le_rfl i
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.2.2.2.1⟩

end Witness

end Papers.arxiv_2605_19896

end
