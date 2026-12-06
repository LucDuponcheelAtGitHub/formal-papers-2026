module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2603_12713.BendixsonNoCycles
public import Papers.arxiv_2603_12713.ReplicatorGame

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gain-Scaling Symmetry, Numerical Scheme Properties, and Murine Intestinal Crypt Case Study

Formalization of uniform gain-scaling symmetry (`subsec:scaling_invariance`), conservative
finite-volume discrete remapping, upwind transport, bracket-and-refine Nash solver soundness
(`alg:nash`), and balance-law residual consistency (`subsec:schemes`, `subsubsec:balance_residual`),
together with the calibrated murine small-intestinal crypt case study and post-injury
dedifferentiation mechanism (`sec:case_study`) of `arXiv:2603.12713`, inside
`namespace Papers.«arxiv-2603.12713»`.

## Main declarations

* `HillCoeffs.scaleGains`, `isAdmissibleHill_scaleGains`, `scaleGains_toFeedback_p₁`,
  `scaleGains_toFeedback_p₂`, `scaleGains_toFeedback_λP`, `scaleGains_toFeedback_λR`,
  `gain_scaling_equilibrium_iff`, `gain_scaling_ratio_eq`, `gain_scaling_stemFrequency_eq`,
  `eqLawCoeffs_scaleGains_two`: uniform gain amplification symmetry on Hill feedback families,
  exact equilibrium rescaling, ratio and stem-frequency invariance, and an explicit rational
  witness.
* `discreteMass`, `cellOverlap`, `sum_cellOverlap`, `cellOverlap_eq_zero_of_lt_floor`,
  `cellOverlap_eq_zero_of_floor_add_two_le`, `discreteDilation`,
  `discreteDilation_mass_conservation`, `discreteDilation_nonneg`, `discreteBirthP`,
  `discreteBirthW`, `discreteBirthP_add_discreteBirthW_mass`: conservative overlap-weighted
  finite-volume dilation with two-cell sparsity, nonnegativity, and exact discrete birth mass
  conservation.
* `upwindStep`, `upwindStep_nonneg_of_cfl`, `upwindStep_mass_balance`,
  `upwindStep_mass_conservation_of_zero_boundary`: first-order upwind finite-volume transport
  positivity under the CFL bound and exact discrete mass balance.
* `continuousOn_slopeReductionR_of_standing`, `nash_bracket_exists_interiorEquilibrium`,
  `nash_bracket_existsUnique_of_strictMonoOn`, `nash_bracket_existsUnique_of_strictAntiOn`:
  soundness and uniqueness of the bracket-and-refine Nash equilibrium solver (`alg:nash`).
* `balanceResidualP`, `balanceResidualW`, `balanceResidualM`,
  `balanceResidualP_add_balanceResidualW`: exact total-mass residual consistency identity
  `R_P + R_W = R_M`.
* `cryptTargetP`, `cryptTargetW`, `cryptTarget_stemFrequency`, `cryptTarget_stemFrequency_bounds`,
  `cryptTarget_ratioLaw_rate`, `cryptTarget_ratioLaw_rate_bounds`, `slopeReductionR_crypt_277_neg`,
  `slopeReductionR_crypt_279_pos`, `cryptHillCoeffs_exists_interiorEquilibrium_Ioo`,
  `stem_source_decomposition_signs`, `stem_drift_neg_without_dedifferentiation`,
  `no_interiorEquilibrium_without_dedifferentiation`, `stem_strictAntiOn_without_dedifferentiation`,
  `cryptHillCoeffs_depleted_recovery_witness`: murine intestinal crypt aggregate targets,
  certified interior equilibrium bracket in `(277, 279)`, and post-injury dedifferentiation flux
  necessity.

## Source correspondence

* `subsec:scaling_invariance` (`prop:gain_scaling`, `eq:scaling_map`, `arXiv:2603.12713`):
  `HillCoeffs.scaleGains`, `isAdmissibleHill_scaleGains`, `scaleGains_toFeedback_*`,
  `gain_scaling_equilibrium_iff`, `gain_scaling_ratio_eq`, `gain_scaling_stemFrequency_eq`.
* `subsec:schemes` (`eq:num_upwind_flux`, `eq:num_fv_transport`, `eq:num_conservative_remap`,
  `eq:num_exact_conservation`, `eq:num_CFL`, `alg:nash`, `arXiv:2603.12713`): `cellOverlap`,
  `sum_cellOverlap`, `discreteDilation`, `discreteDilation_mass_conservation`, `discreteBirthP`,
  `discreteBirthW`, `discreteBirthP_add_discreteBirthW_mass`, `upwindStep`,
  `upwindStep_nonneg_of_cfl`, `upwindStep_mass_balance`, `nash_bracket_exists_interiorEquilibrium`,
  `nash_bracket_existsUnique_of_strictMonoOn`, `nash_bracket_existsUnique_of_strictAntiOn`.
* `subsubsec:balance_residual` (`eq:num_residual_P`, `arXiv:2603.12713`): `balanceResidualP`,
  `balanceResidualW`, `balanceResidualM`, `balanceResidualP_add_balanceResidualW`.
* `sec:case_study` (`subsec:crypt_mapping`, `subsec:crypt_calibration`, `subsec:crypt_regeneration`,
  `arXiv:2603.12713`): `cryptTargetP`, `cryptTargetW`, `cryptTarget_stemFrequency`,
  `cryptTarget_ratioLaw_rate`, `cryptHillCoeffs_exists_interiorEquilibrium_Ioo`,
  `stem_source_decomposition_signs`, `stem_drift_neg_without_dedifferentiation`,
  `stem_strictAntiOn_without_dedifferentiation`, `cryptHillCoeffs_depleted_recovery_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_12713

open Filter Set Topology

/-! ### Section 5.4: Uniform Gain-Scaling Symmetry -/

namespace HillCoeffs

/-- Uniform gain amplification `kᵢ ↦ A * kᵢ` on a `HillCoeffs` parameter record, leaving
open-loop values and Hill exponents unchanged (`subsec:scaling_invariance`). -/
noncomputable def scaleGains (c : HillCoeffs) (A : ℝ) : HillCoeffs where
  pHat₁ := c.pHat₁; pHat₂ := c.pHat₂; «λHatP» := c.«λHatP»; «λHatR» := c.«λHatR»
  k₁ := A * c.k₁; k₂ := A * c.k₂; k₃ := A * c.k₃; k₄ := A * c.k₄
  m₁ := c.m₁; m₂ := c.m₂; m₃ := c.m₃; m₄ := c.m₄

/-- Definitional unfolding of `HillCoeffs.scaleGains`. -/
theorem scaleGains_def (c : HillCoeffs) (A : ℝ) :
    c.scaleGains A = ⟨c.pHat₁, c.pHat₂, c.«λHatP», c.«λHatR»,
      A * c.k₁, A * c.k₂, A * c.k₃, A * c.k₄, c.m₁, c.m₂, c.m₃, c.m₄⟩ := by rfl
/-- Field `pHat₁` of `c.scaleGains A`. -/
@[simp, grind =] theorem scaleGains_pHat₁ (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).pHat₁ = c.pHat₁ := by rfl
/-- Field `pHat₂` of `c.scaleGains A`. -/
@[simp, grind =] theorem scaleGains_pHat₂ (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).pHat₂ = c.pHat₂ := by rfl
/-- Field `λHatP` of `c.scaleGains A`. -/
@[simp, grind =] theorem «scaleGains_λHatP» (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).«λHatP» = c.«λHatP» := by rfl
/-- Field `λHatR` of `c.scaleGains A`. -/
@[simp, grind =] theorem «scaleGains_λHatR» (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).«λHatR» = c.«λHatR» := by rfl
/-- Field `k₁` of `c.scaleGains A`. -/
@[simp, grind =] theorem scaleGains_k₁ (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).k₁ = A * c.k₁ := by rfl
/-- Field `k₂` of `c.scaleGains A`. -/
@[simp, grind =] theorem scaleGains_k₂ (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).k₂ = A * c.k₂ := by rfl
/-- Field `k₃` of `c.scaleGains A`. -/
@[simp, grind =] theorem scaleGains_k₃ (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).k₃ = A * c.k₃ := by rfl
/-- Field `k₄` of `c.scaleGains A`. -/
@[simp, grind =] theorem scaleGains_k₄ (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).k₄ = A * c.k₄ := by rfl
/-- Field `m₁` of `c.scaleGains A`. -/
@[simp, grind =] theorem scaleGains_m₁ (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).m₁ = c.m₁ := by rfl
/-- Field `m₂` of `c.scaleGains A`. -/
@[simp, grind =] theorem scaleGains_m₂ (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).m₂ = c.m₂ := by rfl
/-- Field `m₃` of `c.scaleGains A`. -/
@[simp, grind =] theorem scaleGains_m₃ (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).m₃ = c.m₃ := by rfl
/-- Field `m₄` of `c.scaleGains A`. -/
@[simp, grind =] theorem scaleGains_m₄ (c : HillCoeffs) (A : ℝ) :
    (c.scaleGains A).m₄ = c.m₄ := by rfl
/-- Scaling gains by `1` leaves `HillCoeffs` unchanged. -/
@[simp] theorem scaleGains_one (c : HillCoeffs) : c.scaleGains 1 = c := by ext <;> simp
/-- Composition of two gain scalings multiplies the scaling factors. -/
theorem scaleGains_mul (c : HillCoeffs) (A B : ℝ) :
    (c.scaleGains A).scaleGains B = c.scaleGains (B * A) := by ext <;> simp [mul_assoc]

end HillCoeffs

/-- Positive uniform gain amplification preserves `IsAdmissibleHill`. -/
theorem isAdmissibleHill_scaleGains (c : HillCoeffs) [hc : IsAdmissibleHill c]
    {A : ℝ} (hA : 0 < A) : IsAdmissibleHill (c.scaleGains A) :=
  ⟨hc.pHat₁_nonneg, hc.pHat₂_nonneg, hc.pHat₁_add_pHat₂_le_one, hc.«λHatP_nonneg»,
    hc.«λHatR_nonneg», mul_pos hA hc.k₁_pos, mul_pos hA hc.k₂_pos, mul_pos hA hc.k₃_pos,
    mul_pos hA hc.k₄_pos, hc.one_le_m₁, hc.one_le_m₂, hc.one_le_m₃, hc.one_le_m₄⟩

/-- Exact gain-argument scaling identity `hillMap a (A * k) m (x / A) = hillMap a k m x` for
nonzero `A`. -/
theorem hillMap_mul_gain_div {a k m A x : ℝ} (hA : A ≠ 0) :
    hillMap a (A * k) m (x / A) = hillMap a k m x := by
  rw [hillMap_def, hillMap_def, show A * k * (x / A) = k * x by field_simp [hA]]

/-- Exact scaling identity for `p₁` under uniform gain amplification
(`subsec:scaling_invariance`). -/
theorem scaleGains_toFeedback_p₁ (c : HillCoeffs) {A : ℝ} (hA : A ≠ 0) (w : ℝ) :
    (c.scaleGains A).toFeedback.p₁ (w / A) = c.toFeedback.p₁ w := hillMap_mul_gain_div hA

/-- Exact scaling identity for `p₂` under uniform gain amplification
(`subsec:scaling_invariance`). -/
theorem scaleGains_toFeedback_p₂ (c : HillCoeffs) {A : ℝ} (hA : A ≠ 0) (w : ℝ) :
    (c.scaleGains A).toFeedback.p₂ (w / A) = c.toFeedback.p₂ w := hillMap_mul_gain_div hA

/-- Exact scaling identity for `λ_P` under uniform gain amplification
(`subsec:scaling_invariance`). -/
theorem «scaleGains_toFeedback_λP» (c : HillCoeffs) {A : ℝ} (hA : A ≠ 0) (w : ℝ) :
    (c.scaleGains A).toFeedback.«λP» (w / A) = c.toFeedback.«λP» w := hillMap_mul_gain_div hA

/-- Exact scaling identity for `λ_R` under uniform gain amplification
(`subsec:scaling_invariance`). -/
theorem «scaleGains_toFeedback_λR» (c : HillCoeffs) {A : ℝ} (hA : A ≠ 0) (p : ℝ) :
    (c.scaleGains A).toFeedback.«λR» (p / A) = c.toFeedback.«λR» p := hillMap_mul_gain_div hA

/-- Invariance of the compartment ratio `P̄ / W̄` under uniform scaling
`(P̄, W̄) ↦ (P̄ / A, W̄ / A)` (`prop:gain_scaling`). -/
theorem gain_scaling_ratio_eq {P W A : ℝ} (hA : A ≠ 0) : (P / A) / (W / A) = P / W :=
  div_div_div_cancel_right₀ hA P W

/-- Invariance of the stem frequency `s = P̄ / (P̄ + W̄)` under uniform scaling
`(P̄, W̄) ↦ (P̄ / A, W̄ / A)`. -/
theorem gain_scaling_stemFrequency_eq {P W A : ℝ} (hA : A ≠ 0) :
    stemFrequency (P / A, W / A) = stemFrequency (P, W) := by
  rw [stemFrequency_apply, stemFrequency_apply, ← add_div, div_div_div_cancel_right₀ hA]

/-- Equivalence of the Equalization law under uniform gain scaling (`prop:gain_scaling`). -/
theorem scaleGains_satisfiesEqualizationLaw_iff (c : HillCoeffs) (δ : ℝ)
    {A P W : ℝ} (hA : A ≠ 0) :
    SatisfiesEqualizationLaw (c.scaleGains A).toFeedback δ (P / A, W / A) ↔
      SatisfiesEqualizationLaw c.toFeedback δ (P, W) := by
  rw [satisfiesEqualizationLaw_iff, satisfiesEqualizationLaw_iff,
    scaleGains_toFeedback_p₁ c hA W, scaleGains_toFeedback_p₂ c hA W,
    «scaleGains_toFeedback_λR» c hA P]

/-- Equivalence of the Ratio law under uniform gain scaling (`prop:gain_scaling`). -/
theorem scaleGains_satisfiesRatioLaw_iff (c : HillCoeffs) (δ : ℝ)
    {A P W : ℝ} (hA : A ≠ 0) :
    SatisfiesRatioLaw (c.scaleGains A).toFeedback δ (P / A, W / A) ↔
      SatisfiesRatioLaw c.toFeedback δ (P, W) := by
  rw [satisfiesRatioLaw_iff, satisfiesRatioLaw_iff,
    gain_scaling_ratio_eq hA, «scaleGains_toFeedback_λP» c hA W]

/-- **Gain-scaling symmetry (`prop:gain_scaling`, `eq:scaling_map`)**: under uniform death `δ > 0`
and Hill-type feedback `c`, `(P, W) ∈ (0, ∞)²` is an interior equilibrium if and only if
`(P / A, W / A)` is an interior equilibrium of the gain-scaled system `c.scaleGains A` for `A > 0`.
-/
theorem gain_scaling_equilibrium_iff (c : HillCoeffs) {δ A P W : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hP : 0 < P) (hW : 0 < W) :
    IsInteriorEquilibrium c.toFeedback δ (P, W) ↔
      IsInteriorEquilibrium (c.scaleGains A).toFeedback δ (P / A, W / A) := by
  rw [isInteriorEquilibrium_iff_satisfiesLaws c.toFeedback δ hδ hP hW,
    isInteriorEquilibrium_iff_satisfiesLaws (c.scaleGains A).toFeedback δ hδ
      (div_pos hP hA) (div_pos hW hA),
    scaleGains_satisfiesEqualizationLaw_iff c δ hA.ne',
    scaleGains_satisfiesRatioLaw_iff c δ hA.ne']

/-- Concrete witness for `prop:gain_scaling`: scaling `eqLawCoeffs` by `A = 2` maps the exact
interior equilibrium `(2, 1)` at `δ = 1` to `(1, 1 / 2)` while preserving admissibility, ratio `2`,
and stem frequency `2 / 3`. -/
theorem eqLawCoeffs_scaleGains_two :
    IsAdmissibleHill (eqLawCoeffs.scaleGains 2) ∧
      IsInteriorEquilibrium (eqLawCoeffs.scaleGains 2).toFeedback 1 (1, 1 / 2) ∧
      (1 : ℝ) / (1 / 2) = (2 : ℝ) / 1 ∧ stemFrequency (1, 1 / 2) = 2 / 3 := by
  have heq_scaled := (gain_scaling_equilibrium_iff eqLawCoeffs one_pos (by norm_num) (by norm_num)
    one_pos (A := 2)).mp eqLawCoeffs_isInteriorEquilibrium.2.2
  refine ⟨isAdmissibleHill_scaleGains eqLawCoeffs (by norm_num),
    by simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using heq_scaled,
    by norm_num,
    ?_⟩
  rw [show ((1 : ℝ), (1 / 2 : ℝ)) = (2 / 2, 1 / 2) by norm_num,
    gain_scaling_stemFrequency_eq (by norm_num), stemFrequency_apply]
  norm_num

/-! ### Section 6.1: Conservative Finite-Volume Remapping and Upwind Transport -/

/-- Discrete cell-weighted total mass `∑_{j=0}^{N-1} u_j Δx` on a uniform finite-volume grid. -/
noncomputable def discreteMass (dx : ℝ) (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, u j * dx

/-- Definitional unfolding of `discreteMass`. -/
theorem discreteMass_def (dx : ℝ) (N : ℕ) (u : ℕ → ℝ) :
    discreteMass dx N u = ∑ j ∈ Finset.range N, u j * dx := by rfl
/-- Evaluation lemma for `discreteMass`. -/
@[simp, grind =] theorem discreteMass_apply (dx : ℝ) (N : ℕ) (u : ℕ → ℝ) :
    discreteMass dx N u = ∑ j ∈ Finset.range N, u j * dx := by rfl

/-- Nonnegativity of `discreteMass` for nonnegative cell values and grid spacing. -/
theorem discreteMass_nonneg {dx : ℝ} (hdx : 0 ≤ dx) (N : ℕ) {u : ℕ → ℝ}
    (hu : ∀ j < N, 0 ≤ u j) : 0 ≤ discreteMass dx N u :=
  Finset.sum_nonneg fun j hj ↦ mul_nonneg (hu j (Finset.mem_range.mp hj)) hdx

/-- Overlap length `ω_{jk}(α) = |α C_k ∩ C_j|` between the dilated source cell
`α C_k = [α k Δx, α (k + 1) Δx]` and target cell `C_j = [j Δx, (j + 1) Δx]`
(`eq:num_conservative_remap`). -/
noncomputable def cellOverlap (α dx : ℝ) (j k : ℕ) : ℝ :=
  max 0 (min (((j : ℝ) + 1) * dx) (α * (((k : ℝ) + 1) * dx)) -
    max ((j : ℝ) * dx) (α * ((k : ℝ) * dx)))

/-- Definitional unfolding of `cellOverlap`. -/
theorem cellOverlap_def (α dx : ℝ) (j k : ℕ) : cellOverlap α dx j k =
    max 0 (min (((j : ℝ) + 1) * dx) (α * (((k : ℝ) + 1) * dx)) -
      max ((j : ℝ) * dx) (α * ((k : ℝ) * dx))) := by rfl
/-- Evaluation lemma for `cellOverlap`. -/
@[simp, grind =] theorem cellOverlap_apply (α dx : ℝ) (j k : ℕ) : cellOverlap α dx j k =
    max 0 (min (((j : ℝ) + 1) * dx) (α * (((k : ℝ) + 1) * dx)) -
      max ((j : ℝ) * dx) (α * ((k : ℝ) * dx))) := by rfl
/-- Nonnegativity of `cellOverlap`. -/
theorem cellOverlap_nonneg (α dx : ℝ) (j k : ℕ) : 0 ≤ cellOverlap α dx j k := le_max_left _ _

private lemma intervalOverlap_add {a b c m d : ℝ} (hcm : c ≤ m) (hmd : m ≤ d) :
    max 0 (min m b - max c a) + max 0 (min d b - max m a) =
      max 0 (min d b - max c a) := by
  rcases le_or_gt b m with hbm | hmb
  · have h3 : b - max m a ≤ 0 := sub_nonpos.mpr (hbm.trans (le_max_left m a))
    rw [min_eq_right hbm, min_eq_right (hbm.trans hmd), max_eq_left h3, add_zero]
  · rcases le_or_gt m a with hma | ham
    · have h1 : min m b - max c a ≤ 0 :=
        sub_nonpos.mpr ((min_le_left m b).trans (hma.trans (le_max_right c a)))
      rw [max_eq_left h1, zero_add, max_eq_right hma, max_eq_right (hcm.trans hma)]
    · have hca : max c a ≤ m := max_le hcm ham.le
      have hdb : m ≤ min d b := le_min hmd hmb.le
      rw [min_eq_left hmb.le, max_eq_left ham.le, max_eq_right (sub_nonneg.mpr hca),
        max_eq_right (sub_nonneg.mpr hdb), max_eq_right (sub_nonneg.mpr (hca.trans hdb))]
      ring

private lemma sum_intervalOverlap_range {dx a b : ℝ} (hdx : 0 ≤ dx) (N : ℕ) :
    ∑ j ∈ Finset.range N, max 0 (min (((j : ℝ) + 1) * dx) b - max ((j : ℝ) * dx) a) =
      max 0 (min ((N : ℝ) * dx) b - max 0 a) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
    exact (max_eq_left (sub_nonpos.mpr ((min_le_left 0 b).trans (le_max_left 0 a)))).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    exact intervalOverlap_add (mul_nonneg (Nat.cast_nonneg n) hdx)
      (mul_le_mul_of_nonneg_right (by linarith) hdx)

/-- Exact partition-of-length identity `∑_{j=0}^{N-1} ω_{jk}(α) = α Δx` for every source cell
`k < N` whenever `0 ≤ α ≤ 1` and `0 ≤ Δx` (`subsec:schemes`). -/
theorem sum_cellOverlap {α dx : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hdx : 0 ≤ dx)
    {k N : ℕ} (hk : k < N) : ∑ j ∈ Finset.range N, cellOverlap α dx j k = α * dx := by
  simp only [cellOverlap_apply]
  rw [sum_intervalOverlap_range hdx N]
  have ha_nn : 0 ≤ α * ((k : ℝ) * dx) := mul_nonneg hα0 (mul_nonneg (Nat.cast_nonneg k) hdx)
  have hk1_le : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hb_le : α * (((k : ℝ) + 1) * dx) ≤ (N : ℝ) * dx :=
    (mul_le_mul_of_nonneg_right hα1 (mul_nonneg (by positivity) hdx)).trans
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right hk1_le hdx)
  rw [min_eq_right hb_le, max_eq_right ha_nn,
    show α * (((k : ℝ) + 1) * dx) - α * ((k : ℝ) * dx) = α * dx by ring,
    max_eq_right (mul_nonneg hα0 hdx)]

/-- Left sparsity of overlap weights (`subsec:schemes`): `ω_{jk}(α) = 0` for `j < ⌊α k⌋₊`. -/
theorem cellOverlap_eq_zero_of_lt_floor {α dx : ℝ} (hα : 0 ≤ α) (hdx : 0 ≤ dx)
    {j k : ℕ} (hj : j < ⌊α * (k : ℝ)⌋₊) : cellOverlap α dx j k = 0 := by
  rw [cellOverlap_apply]
  have hj1 : ((j : ℝ) + 1) ≤ α * (k : ℝ) := by
    have hnat : ((j + 1 : ℕ) : ℝ) ≤ (⌊α * (k : ℝ)⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have hfl := Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg k))
    linarith [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by exact_mod_cast Nat.cast_succ j]
  have hle : ((j : ℝ) + 1) * dx ≤ α * ((k : ℝ) * dx) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hj1 hdx
  exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (hle.trans (le_max_right _ _))))

/-- Right sparsity of overlap weights (`subsec:schemes`): `ω_{jk}(α) = 0` for `⌊α k⌋₊ + 2 ≤ j`
when `α ≤ 1` and `0 ≤ Δx`, showing each dilated cell overlaps at most two target cells. -/
theorem cellOverlap_eq_zero_of_floor_add_two_le {α dx : ℝ} (hα1 : α ≤ 1) (hdx : 0 ≤ dx)
    {j k : ℕ} (hj : ⌊α * (k : ℝ)⌋₊ + 2 ≤ j) : cellOverlap α dx j k = 0 := by
  rw [cellOverlap_apply]
  have hlt : α * (k : ℝ) < (⌊α * (k : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_ge : (⌊α * (k : ℝ)⌋₊ : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hj
  have hle : α * (((k : ℝ) + 1) * dx) ≤ (j : ℝ) * dx := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hdx
  exact max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (hle.trans (le_max_left _ _))))

/-- Conservative finite-volume discrete dilation operator `[𝒯_{α,h} P]_j`
(`eq:num_conservative_remap`). -/
noncomputable def discreteDilation (α dx : ℝ) (N : ℕ) (P : ℕ → ℝ) (j : ℕ) : ℝ :=
  (α * dx)⁻¹ * ∑ k ∈ Finset.range N, P k * cellOverlap α dx j k

/-- Definitional unfolding of `discreteDilation`. -/
theorem discreteDilation_def (α dx : ℝ) (N : ℕ) (P : ℕ → ℝ) (j : ℕ) :
    discreteDilation α dx N P j =
      (α * dx)⁻¹ * ∑ k ∈ Finset.range N, P k * cellOverlap α dx j k := by rfl

/-- **Exact discrete dilation mass conservation (`eq:num_exact_conservation`)**: for `0 < α ≤ 1`
and `0 < Δx`, the overlap-weighted finite-volume remapping preserves total cell mass exactly. -/
theorem discreteDilation_mass_conservation {α dx : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdx : 0 < dx) (N : ℕ) (P : ℕ → ℝ) :
    ∑ j ∈ Finset.range N, discreteDilation α dx N P j * dx =
      ∑ k ∈ Finset.range N, P k * dx := by
  calc ∑ j ∈ Finset.range N, discreteDilation α dx N P j * dx
      = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((α * dx)⁻¹ * dx) * (P k * cellOverlap α dx j k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [discreteDilation_def, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ((α * dx)⁻¹ * dx) * (P k * cellOverlap α dx j k) := Finset.sum_comm
    _ = ∑ k ∈ Finset.range N, P k * dx := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum,
          sum_cellOverlap hα0.le hα1 hdx.le (Finset.mem_range.mp hk)]
        field_simp [hα0.ne', hdx.ne']

/-- Positivity preservation of `discreteDilation` on nonnegative grid vectors. -/
theorem discreteDilation_nonneg {α dx : ℝ} (hα : 0 ≤ α) (hdx : 0 ≤ dx) (N : ℕ)
    {P : ℕ → ℝ} (hP : ∀ k < N, 0 ≤ P k) (j : ℕ) : 0 ≤ discreteDilation α dx N P j := by
  rw [discreteDilation_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hα hdx))
    (Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hP k (Finset.mem_range.mp hk)) (cellOverlap_nonneg α dx j k))

/-- Discrete stem-compartment birth operator `[ℬ_{P,h} P]_j` (`subsec:schemes`). -/
noncomputable def discreteBirthP (F : LineageFeedback) (α₁ α₂ γ₁ dx : ℝ)
    (N : ℕ) (P W : ℕ → ℝ) (j : ℕ) : ℝ :=
  F.p₁ (discreteMass dx N W) * F.«λP» (discreteMass dx N W) *
      (discreteDilation α₁ dx N P j + discreteDilation α₂ dx N P j) +
    F.p₃ (discreteMass dx N W) * F.«λP» (discreteMass dx N W) *
      discreteDilation γ₁ dx N P j

/-- Definitional unfolding of `discreteBirthP`. -/
theorem discreteBirthP_def (F : LineageFeedback) (α₁ α₂ γ₁ dx : ℝ)
    (N : ℕ) (P W : ℕ → ℝ) (j : ℕ) :
    discreteBirthP F α₁ α₂ γ₁ dx N P W j =
      F.p₁ (discreteMass dx N W) * F.«λP» (discreteMass dx N W) *
          (discreteDilation α₁ dx N P j + discreteDilation α₂ dx N P j) +
        F.p₃ (discreteMass dx N W) * F.«λP» (discreteMass dx N W) *
          discreteDilation γ₁ dx N P j := by rfl

/-- Discrete TD-compartment birth operator `[ℬ_{W,h} P]_j` (`subsec:schemes`). -/
noncomputable def discreteBirthW (F : LineageFeedback) (β₁ β₂ γ₂ dx : ℝ)
    (N : ℕ) (P W : ℕ → ℝ) (j : ℕ) : ℝ :=
  F.p₂ (discreteMass dx N W) * F.«λP» (discreteMass dx N W) *
      (discreteDilation β₁ dx N P j + discreteDilation β₂ dx N P j) +
    F.p₃ (discreteMass dx N W) * F.«λP» (discreteMass dx N W) *
      discreteDilation γ₂ dx N P j

/-- Definitional unfolding of `discreteBirthW`. -/
theorem discreteBirthW_def (F : LineageFeedback) (β₁ β₂ γ₂ dx : ℝ)
    (N : ℕ) (P W : ℕ → ℝ) (j : ℕ) :
    discreteBirthW F β₁ β₂ γ₂ dx N P W j =
      F.p₂ (discreteMass dx N W) * F.«λP» (discreteMass dx N W) *
          (discreteDilation β₁ dx N P j + discreteDilation β₂ dx N P j) +
        F.p₃ (discreteMass dx N W) * F.«λP» (discreteMass dx N W) *
          discreteDilation γ₂ dx N P j := by rfl

private lemma sum_birth_dilations {c₁ c₂ a₁ a₂ g dx : ℝ}
    (ha₁0 : 0 < a₁) (ha₁1 : a₁ ≤ 1) (ha₂0 : 0 < a₂) (ha₂1 : a₂ ≤ 1)
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hdx : 0 < dx) (N : ℕ) (P : ℕ → ℝ) :
    ∑ j ∈ Finset.range N,
        (c₁ * (discreteDilation a₁ dx N P j + discreteDilation a₂ dx N P j) +
          c₂ * discreteDilation g dx N P j) * dx =
      (2 * c₁ + c₂) * discreteMass dx N P := by
  have hrew : ∀ j ∈ Finset.range N,
      (c₁ * (discreteDilation a₁ dx N P j + discreteDilation a₂ dx N P j) +
        c₂ * discreteDilation g dx N P j) * dx =
        c₁ * (discreteDilation a₁ dx N P j * dx) + c₁ * (discreteDilation a₂ dx N P j * dx) +
          c₂ * (discreteDilation g dx N P j * dx) := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    discreteDilation_mass_conservation ha₁0 ha₁1 hdx N P,
    discreteDilation_mass_conservation ha₂0 ha₂1 hdx N P,
    discreteDilation_mass_conservation hg0 hg1 hdx N P, ← discreteMass_def]
  ring

/-- Exact total mass of the discrete stem birth operator `ℬ_{P,h}`. -/
theorem discreteBirthP_mass (F : LineageFeedback) {α₁ α₂ γ₁ dx : ℝ}
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ ≤ 1)
    (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1) (hdx : 0 < dx) (N : ℕ) (P W : ℕ → ℝ) :
    ∑ j ∈ Finset.range N, discreteBirthP F α₁ α₂ γ₁ dx N P W j * dx =
      (2 * F.p₁ (discreteMass dx N W) + F.p₃ (discreteMass dx N W)) *
        F.«λP» (discreteMass dx N W) * discreteMass dx N P := by
  simp only [discreteBirthP_def]
  rw [sum_birth_dilations hα₁0 hα₁1 hα₂0 hα₂1 hγ₁0 hγ₁1 hdx N P]; ring

/-- Exact total mass of the discrete TD birth operator `ℬ_{W,h}`. -/
theorem discreteBirthW_mass (F : LineageFeedback) {β₁ β₂ γ₂ dx : ℝ}
    (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1) (hdx : 0 < dx) (N : ℕ) (P W : ℕ → ℝ) :
    ∑ j ∈ Finset.range N, discreteBirthW F β₁ β₂ γ₂ dx N P W j * dx =
      (2 * F.p₂ (discreteMass dx N W) + F.p₃ (discreteMass dx N W)) *
        F.«λP» (discreteMass dx N W) * discreteMass dx N P := by
  simp only [discreteBirthW_def]
  rw [sum_birth_dilations hβ₁0 hβ₁1 hβ₂0 hβ₂1 hγ₂0 hγ₂1 hdx N P]; ring

/-- **Exact discrete birth mass conservation (`subsec:schemes`)**: summing the discrete stem and
TD birth operators yields `2 λ_P(W̄_h) P̄_h`, the exact discrete analogue of `lem:birth_mass`. -/
theorem discreteBirthP_add_discreteBirthW_mass (F : LineageFeedback)
    {α₁ α₂ γ₁ β₁ β₂ γ₂ dx : ℝ}
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ ≤ 1)
    (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1) (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ ≤ 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ ≤ 1) (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1)
    (hdx : 0 < dx) (N : ℕ) (P W : ℕ → ℝ) :
    ∑ j ∈ Finset.range N,
        (discreteBirthP F α₁ α₂ γ₁ dx N P W j + discreteBirthW F β₁ β₂ γ₂ dx N P W j) * dx =
      2 * F.«λP» (discreteMass dx N W) * discreteMass dx N P := by
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib,
    discreteBirthP_mass F hα₁0 hα₁1 hα₂0 hα₂1 hγ₁0 hγ₁1 hdx N P W,
    discreteBirthW_mass F hβ₁0 hβ₁1 hβ₂0 hβ₂1 hγ₂0 hγ₂1 hdx N P W]
  have hp := F.p₁_add_p₂_add_p₃ (discreteMass dx N W)
  linear_combination 2 * F.«λP» (discreteMass dx N W) * discreteMass dx N P * hp

/-- First-order upwind finite-volume transport step with homogeneous inflow boundary flux `0` at
`j = 0` (`eq:num_upwind_flux`, `eq:num_fv_transport`). -/
noncomputable def upwindStep (v dt dx : ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  u j - (dt / dx) * (v * u j - if j = 0 then 0 else v * u (j - 1))

/-- Definitional unfolding of `upwindStep`. -/
theorem upwindStep_def (v dt dx : ℝ) (u : ℕ → ℝ) (j : ℕ) : upwindStep v dt dx u j =
    u j - (dt / dx) * (v * u j - if j = 0 then 0 else v * u (j - 1)) := by rfl
/-- Evaluation of `upwindStep` at the inflow boundary cell `j = 0`. -/
@[simp, grind =] theorem upwindStep_zero (v dt dx : ℝ) (u : ℕ → ℝ) :
    upwindStep v dt dx u 0 = u 0 - dt / dx * (v * u 0) := by simp [upwindStep_def]
/-- Evaluation of `upwindStep` at an interior cell `j + 1`. -/
@[simp, grind =] theorem upwindStep_succ (v dt dx : ℝ) (u : ℕ → ℝ) (j : ℕ) :
    upwindStep v dt dx u (j + 1) = u (j + 1) - dt / dx * (v * u (j + 1) - v * u j) := by
  simp [upwindStep_def]

/-- **CFL positivity preservation (`eq:num_CFL`)**: under `0 ≤ v`, `0 ≤ Δt`, `0 < Δx`, and the
CFL condition `v Δt ≤ Δx`, `upwindStep` maps nonnegative cell profiles to nonnegative cell
profiles. -/
theorem upwindStep_nonneg_of_cfl {v dt dx : ℝ} (hv : 0 ≤ v) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : v * dt ≤ dx) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (j : ℕ) :
    0 ≤ upwindStep v dt dx u j := by
  have h1 : 0 ≤ (1 - v * dt / dx) * u j :=
    mul_nonneg (sub_nonneg.mpr ((div_le_one hdx).mpr hcfl)) (hu j)
  have hin : 0 ≤ if j = 0 then 0 else v * u (j - 1) := by
    split_ifs <;> [exact le_rfl; exact mul_nonneg hv (hu (j - 1))]
  have h2 : 0 ≤ (dt / dx) * (if j = 0 then 0 else v * u (j - 1)) :=
    mul_nonneg (div_nonneg hdt hdx.le) hin
  have hrew : upwindStep v dt dx u j =
      (1 - v * dt / dx) * u j + (dt / dx) * (if j = 0 then 0 else v * u (j - 1)) := by
    rw [upwindStep_def]; ring
  linarith

/-- **Exact upwind finite-volume mass balance (`eq:num_upwind_flux`, `eq:num_fv_transport`)**:
summing `upwindStep` over `N > 0` cells conserves total mass up to the right-boundary outflow flux
`Δt v u_{N-1}`. -/
theorem upwindStep_mass_balance {v dt dx : ℝ} (hdx : dx ≠ 0) {N : ℕ} (hN : 0 < N) (u : ℕ → ℝ) :
    ∑ j ∈ Finset.range N, upwindStep v dt dx u j * dx =
      (∑ j ∈ Finset.range N, u j * dx) - dt * v * u (N - 1) := by
  let flux : ℕ → ℝ := fun k ↦ if k = 0 then 0 else v * u (k - 1)
  have hterm : ∀ j ∈ Finset.range N,
      upwindStep v dt dx u j * dx = u j * dx - dt * (flux (j + 1) - flux j) := fun j _ ↦ by
    rw [upwindStep_def]
    simp only [flux, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    field_simp [hdx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub flux N]
  simp only [flux, hN.ne', ↓reduceIte, sub_zero]; ring

/-- When the rightmost cell vanishes (`u (N - 1) = 0`), the upwind transport step conserves total
discrete mass identically (`subsubsec:balance_residual`). -/
theorem upwindStep_mass_conservation_of_zero_boundary {v dt dx : ℝ} (hdx : dx ≠ 0)
    {N : ℕ} (hN : 0 < N) {u : ℕ → ℝ} (hbdy : u (N - 1) = 0) :
    discreteMass dx N (upwindStep v dt dx u) = discreteMass dx N u := by
  rw [discreteMass_def, upwindStep_mass_balance hdx hN u, hbdy, mul_zero, sub_zero,
    discreteMass_def]

/-! ### Bracket-and-Refine Nash Solver Soundness and Balance-Law Residuals -/

/-- Continuity of the 1D equilibrium reduction residual `slopeReductionR F δ` on `[w₁, w₂] ⊆ [0, ∞)`
whenever `F` satisfies `IsStandingFeedback`, `0 < δ`, and `0 < F.λP` on `[w₁, w₂]`. -/
theorem continuousOn_slopeReductionR_of_standing {F : LineageFeedback} [IsStandingFeedback F]
    {δ w₁ w₂ : ℝ} (hδ : 0 < δ) (hw₁ : 0 ≤ w₁) (hlP : ∀ w ∈ Icc w₁ w₂, 0 < F.«λP» w) :
    ContinuousOn (slopeReductionR F δ) (Icc w₁ w₂) := by
  have hsub : Icc w₁ w₂ ⊆ Ici (0 : ℝ) := fun _ hw ↦ hw₁.trans hw.1
  have hratio : ContinuousOn (ratioCurve F δ) (Icc w₁ w₂) := by
    rw [show ratioCurve F δ = fun w ↦ δ * w / F.«λP» w from funext (ratioCurve_apply F δ)]
    exact (continuousOn_const.mul continuousOn_id).div
      ((IsStandingFeedback.«continuousOn_λP» (F := F)).mono hsub) fun w hw ↦ (hlP w hw).ne'
  have hmaps : MapsTo (ratioCurve F δ) (Icc w₁ w₂) (Ici (0 : ℝ)) := fun w hw ↦ by
    rw [mem_Ici, ratioCurve_apply]; exact div_nonneg (mul_nonneg hδ.le (hsub hw)) (hlP w hw).le
  rw [show slopeReductionR F δ = fun w ↦ δ * (F.p₂ w - F.p₁ w) - F.«λR» (ratioCurve F δ w) from
    funext fun w ↦ by rw [slopeReductionR_apply, LineageFeedback.diffGap_apply]]
  exact (continuousOn_const.mul (((IsStandingFeedback.continuousOn_p₂ (F := F)).mono hsub).sub
    ((IsStandingFeedback.continuousOn_p₁ (F := F)).mono hsub))).sub
    ((IsStandingFeedback.«continuousOn_λR» (F := F)).comp hratio hmaps)

/-- **Soundness of the bracket-and-refine Nash solver (`alg:nash`)**: any sign-changing bracket
`[w₁, w₂] ⊂ (0, ∞)` where `slopeReductionR F δ` is continuous and `F.λP > 0` contains an interior
root `w* ∈ (w₁, w₂)` such that `(ratioCurve F δ w*, w*)` is an interior equilibrium satisfying both
the Equalization law and the Ratio law. -/
theorem nash_bracket_exists_interiorEquilibrium {F : LineageFeedback} {δ w₁ w₂ : ℝ}
    (hδ : 0 < δ) (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (hcont : ContinuousOn (slopeReductionR F δ) (Icc w₁ w₂))
    (hlP : ∀ w ∈ Icc w₁ w₂, 0 < F.«λP» w)
    (hsign : slopeReductionR F δ w₁ * slopeReductionR F δ w₂ < 0) :
    ∃ wStar ∈ Ioo w₁ w₂,
      IsInteriorEquilibrium F δ (ratioCurve F δ wStar, wStar) ∧
        SatisfiesEqualizationLaw F δ (ratioCurve F δ wStar, wStar) ∧
        SatisfiesRatioLaw F δ (ratioCurve F δ wStar, wStar) := by
  have hroot : ∃ wStar ∈ Ioo w₁ w₂, slopeReductionR F δ wStar = 0 := by
    rcases mul_neg_iff.mp hsign with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · obtain ⟨wStar, hw_mem, hw_eq⟩ := intermediate_value_Icc' hw.le hcont ⟨hneg.le, hpos.le⟩
      exact ⟨wStar, ⟨lt_of_le_of_ne hw_mem.1 fun h ↦ by rw [← h] at hw_eq; linarith,
        lt_of_le_of_ne hw_mem.2 fun h ↦ by rw [h] at hw_eq; linarith⟩, hw_eq⟩
    · obtain ⟨wStar, hw_mem, hw_eq⟩ := intermediate_value_Icc hw.le hcont ⟨hneg.le, hpos.le⟩
      exact ⟨wStar, ⟨lt_of_le_of_ne hw_mem.1 fun h ↦ by rw [← h] at hw_eq; linarith,
        lt_of_le_of_ne hw_mem.2 fun h ↦ by rw [h] at hw_eq; linarith⟩, hw_eq⟩
  obtain ⟨wStar, hw_mem, hw_eq⟩ := hroot
  have hw_pos : 0 < wStar := hw₁.trans hw_mem.1
  have hlP_star : 0 < F.«λP» wStar := hlP wStar (Ioo_subset_Icc_self hw_mem)
  have heq : IsInteriorEquilibrium F δ (ratioCurve F δ wStar, wStar) :=
    (isInteriorEquilibrium_iff_ratioCurve_slopeReductionR F hδ hlP_star hw_pos).mpr hw_eq
  have hP_pos : 0 < ratioCurve F δ wStar := by
    rw [ratioCurve_apply]; exact div_pos (mul_pos hδ hw_pos) hlP_star
  obtain ⟨heqlaw, hratlaw⟩ :=
    (isInteriorEquilibrium_iff_satisfiesLaws F δ hδ hP_pos hw_pos).mp heq
  exact ⟨wStar, hw_mem, heq, heqlaw, hratlaw⟩

private lemma nash_bracket_existsUnique_of_injOn {F : LineageFeedback} {δ w₁ w₂ : ℝ}
    (hδ : 0 < δ) (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (hcont : ContinuousOn (slopeReductionR F δ) (Icc w₁ w₂))
    (hlP : ∀ w ∈ Icc w₁ w₂, 0 < F.«λP» w)
    (hsign : slopeReductionR F δ w₁ * slopeReductionR F δ w₂ < 0)
    (hinj : InjOn (slopeReductionR F δ) (Icc w₁ w₂)) :
    ∃! z : ℝ × ℝ, z.2 ∈ Icc w₁ w₂ ∧ IsInteriorEquilibrium F δ z := by
  obtain ⟨wStar, hw_mem, heq, _, _⟩ :=
    nash_bracket_exists_interiorEquilibrium hδ hw₁ hw hcont hlP hsign
  have hwStar_icc : wStar ∈ Icc w₁ w₂ := Ioo_subset_Icc_self hw_mem
  have hrStar : slopeReductionR F δ wStar = 0 :=
    (isInteriorEquilibrium_iff_ratioCurve_slopeReductionR F hδ
      (hlP wStar hwStar_icc) (hw₁.trans hw_mem.1)).mp heq
  refine ⟨(ratioCurve F δ wStar, wStar), ⟨hwStar_icc, heq⟩, fun z ⟨hz_icc, hz_eq⟩ ↦ ?_⟩
  obtain ⟨_, hz_ratio, hz_root⟩ := (isInteriorEquilibrium_iff_eq_ratioCurve_and_slopeReductionR
    F hδ (lt_of_lt_of_le hw₁ hz_icc.1)).mp hz_eq
  have hw_eq : z.2 = wStar := hinj hz_icc hwStar_icc (hz_root.trans hrStar.symm)
  exact Prod.ext (by rw [hz_ratio, hw_eq]) hw_eq

/-- Uniqueness of the bracketed interior equilibrium in `[w₁, w₂]` when `slopeReductionR F δ` is
strictly increasing on `[w₁, w₂]` (`alg:nash`). -/
theorem nash_bracket_existsUnique_of_strictMonoOn {F : LineageFeedback} {δ w₁ w₂ : ℝ}
    (hδ : 0 < δ) (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (hcont : ContinuousOn (slopeReductionR F δ) (Icc w₁ w₂))
    (hlP : ∀ w ∈ Icc w₁ w₂, 0 < F.«λP» w)
    (hsign : slopeReductionR F δ w₁ * slopeReductionR F δ w₂ < 0)
    (hmono : StrictMonoOn (slopeReductionR F δ) (Icc w₁ w₂)) :
    ∃! z : ℝ × ℝ, z.2 ∈ Icc w₁ w₂ ∧ IsInteriorEquilibrium F δ z :=
  nash_bracket_existsUnique_of_injOn hδ hw₁ hw hcont hlP hsign hmono.injOn

/-- Uniqueness of the bracketed interior equilibrium in `[w₁, w₂]` when `slopeReductionR F δ` is
strictly decreasing on `[w₁, w₂]` (`alg:nash`). -/
theorem nash_bracket_existsUnique_of_strictAntiOn {F : LineageFeedback} {δ w₁ w₂ : ℝ}
    (hδ : 0 < δ) (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (hcont : ContinuousOn (slopeReductionR F δ) (Icc w₁ w₂))
    (hlP : ∀ w ∈ Icc w₁ w₂, 0 < F.«λP» w)
    (hsign : slopeReductionR F δ w₁ * slopeReductionR F δ w₂ < 0)
    (hanti : StrictAntiOn (slopeReductionR F δ) (Icc w₁ w₂)) :
    ∃! z : ℝ × ℝ, z.2 ∈ Icc w₁ w₂ ∧ IsInteriorEquilibrium F δ z :=
  nash_bracket_existsUnique_of_injOn hδ hw₁ hw hcont hlP hsign hanti.injOn

/-- Stem compartment balance-law residual `R_P` (`eq:num_residual_P`): numerical time derivative
`dP` minus the exact stem balance-law right-hand side `(reducedField F δ (P, W)).1`. -/
noncomputable def balanceResidualP (F : LineageFeedback) (δ P W dP : ℝ) : ℝ :=
  dP - (reducedField F δ (P, W)).1
/-- Definitional unfolding of `balanceResidualP`. -/
theorem balanceResidualP_def (F : LineageFeedback) (δ P W dP : ℝ) :
    balanceResidualP F δ P W dP = dP - (reducedField F δ (P, W)).1 := by rfl
/-- Evaluation lemma for `balanceResidualP`. -/
@[simp, grind =] theorem balanceResidualP_apply (F : LineageFeedback) (δ P W dP : ℝ) :
    balanceResidualP F δ P W dP = dP - (reducedField F δ (P, W)).1 := by rfl

/-- TD compartment balance-law residual `R_W` (`subsubsec:balance_residual`): numerical time
derivative `dW` minus the exact TD balance-law right-hand side `(reducedField F δ (P, W)).2`. -/
noncomputable def balanceResidualW (F : LineageFeedback) (δ P W dW : ℝ) : ℝ :=
  dW - (reducedField F δ (P, W)).2
/-- Definitional unfolding of `balanceResidualW`. -/
theorem balanceResidualW_def (F : LineageFeedback) (δ P W dW : ℝ) :
    balanceResidualW F δ P W dW = dW - (reducedField F δ (P, W)).2 := by rfl
/-- Evaluation lemma for `balanceResidualW`. -/
@[simp, grind =] theorem balanceResidualW_apply (F : LineageFeedback) (δ P W dW : ℝ) :
    balanceResidualW F δ P W dW = dW - (reducedField F δ (P, W)).2 := by rfl

/-- Total-mass balance residual `R_M` (`subsubsec:balance_residual`) computed directly from the
total-mass balance identity `dM/dt = λ_P(W̄) P̄ - δ W̄`. -/
noncomputable def balanceResidualM (F : LineageFeedback) (δ P W dM : ℝ) : ℝ :=
  dM - (F.«λP» W * P - δ * W)
/-- Definitional unfolding of `balanceResidualM`. -/
theorem balanceResidualM_def (F : LineageFeedback) (δ P W dM : ℝ) :
    balanceResidualM F δ P W dM = dM - (F.«λP» W * P - δ * W) := by rfl
/-- Evaluation lemma for `balanceResidualM`. -/
@[simp, grind =] theorem balanceResidualM_apply (F : LineageFeedback) (δ P W dM : ℝ) :
    balanceResidualM F δ P W dM = dM - (F.«λP» W * P - δ * W) := by rfl

/-- **Balance-law residual consistency (`subsubsec:balance_residual`, `eq:num_residual_P`)**:
`R_P + R_W` agrees identically with the direct total-mass residual `R_M` evaluated at `dP + dW`. -/
theorem balanceResidualP_add_balanceResidualW (F : LineageFeedback) (δ P W dP dW : ℝ) :
    balanceResidualP F δ P W dP + balanceResidualW F δ P W dW =
      balanceResidualM F δ P W (dP + dW) := by
  rw [balanceResidualP_apply, balanceResidualW_apply, balanceResidualM_apply,
    reducedField_fst, reducedField_snd]; ring

/-! ### Section 7: Murine Intestinal Crypt Case Study and Post-Injury Regeneration -/

/-- Aggregate homeostatic stem-cell calibration target `P̄* = 14` for the murine small-intestinal
crypt (`subsec:crypt_mapping`). -/
def cryptTargetP : ℝ := 14
/-- Definitional unfolding of `cryptTargetP`. -/
theorem cryptTargetP_def : cryptTargetP = 14 := by rfl

/-- Aggregate homeostatic TD-compartment calibration target `W̄* = 278` for the murine
small-intestinal crypt (`subsec:crypt_mapping`). -/
def cryptTargetW : ℝ := 278
/-- Definitional unfolding of `cryptTargetW`. -/
theorem cryptTargetW_def : cryptTargetW = 278 := by rfl

private lemma cryptDelta_eq : cryptDelta = 1 / 4 := rfl

/-- Exact aggregate stem frequency `s* = 14 / 292 = 7 / 146` for the murine crypt target
(`subsec:crypt_mapping`). -/
theorem cryptTarget_stemFrequency : stemFrequency (cryptTargetP, cryptTargetW) = 7 / 146 := by
  rw [stemFrequency_apply, cryptTargetP_def, cryptTargetW_def]; norm_num

/-- Certified decimal bracket `0.0479 < s* < 0.0480` for the crypt homeostatic stem frequency
(`subsec:crypt_mapping`). -/
theorem cryptTarget_stemFrequency_bounds :
    (479 / 10000 : ℝ) < stemFrequency (cryptTargetP, cryptTargetW) ∧
      stemFrequency (cryptTargetP, cryptTargetW) < 480 / 10000 := by
  rw [cryptTarget_stemFrequency]; norm_num

/-- Exact aggregate effective production rate `δ * (W̄* / P̄*) = 139 / 28` prescribed by the
Ratio law for the murine crypt target (`subsec:crypt_calibration`). -/
theorem cryptTarget_ratioLaw_rate : cryptDelta * (cryptTargetW / cryptTargetP) = 139 / 28 := by
  rw [cryptDelta_eq, cryptTargetP_def, cryptTargetW_def]; norm_num

/-- Certified decimal bracket `4.9642 < δ * (W̄* / P̄*) < 4.9643` matching the reported
`≈ 4.9643 day⁻¹` effective production rate (`subsec:crypt_calibration`). -/
theorem cryptTarget_ratioLaw_rate_bounds :
    (49642 / 10000 : ℝ) < cryptDelta * (cryptTargetW / cryptTargetP) ∧
      cryptDelta * (cryptTargetW / cryptTargetP) < 49643 / 10000 := by
  rw [cryptTarget_ratioLaw_rate]; norm_num

private lemma hillMap_sq (a k x : ℝ) : hillMap a k 2 x = a / (1 + (k * x) ^ 2) := by
  rw [hillMap_def, Real.rpow_two]

private lemma crypt_p₁_val (w : ℝ) :
    cryptHillCoeffs.toFeedback.p₁ w = (76603 / 1000000 : ℝ) / (1 + (4260 / 1000000 * w) ^ 2) := by
  rw [HillCoeffs.toFeedback_p₁]; exact hillMap_sq _ _ _

private lemma crypt_p₂_val (w : ℝ) :
    cryptHillCoeffs.toFeedback.p₂ w = (222652 / 1000000 : ℝ) / (1 + (4260 / 1000000 * w) ^ 2) := by
  rw [HillCoeffs.toFeedback_p₂]; exact hillMap_sq _ _ _

private lemma crypt_lamP_val (w : ℝ) : cryptHillCoeffs.toFeedback.«λP» w =
    (5884502 / 1000000 : ℝ) / (1 + (1549 / 1000000 * w) ^ 2) := by
  rw [HillCoeffs.«toFeedback_λP»]; exact hillMap_sq _ _ _

private lemma crypt_lamR_val (p : ℝ) : cryptHillCoeffs.toFeedback.«λR» p =
    (39233 / 1000000 : ℝ) / (1 + (89821 / 1000000 * p) ^ 2) := by
  rw [HillCoeffs.«toFeedback_λR»]; exact hillMap_sq _ _ _

/-- Certified negative lower bracket `r(277) < 0` for the calibrated crypt Hill model
(`subsec:crypt_calibration`). -/
theorem slopeReductionR_crypt_277_neg :
    slopeReductionR cryptHillCoeffs.toFeedback cryptDelta 277 < 0 := by
  rw [slopeReductionR_apply, LineageFeedback.diffGap_apply, ratioCurve_apply,
    crypt_p₁_val, crypt_p₂_val, crypt_lamP_val, crypt_lamR_val, cryptDelta_eq]
  norm_num

/-- Certified positive upper bracket `0 < r(279)` for the calibrated crypt Hill model
(`subsec:crypt_calibration`). -/
theorem slopeReductionR_crypt_279_pos :
    0 < slopeReductionR cryptHillCoeffs.toFeedback cryptDelta 279 := by
  rw [slopeReductionR_apply, LineageFeedback.diffGap_apply, ratioCurve_apply,
    crypt_p₁_val, crypt_p₂_val, crypt_lamP_val, crypt_lamR_val, cryptDelta_eq]
  norm_num

/-- **Certified interior equilibrium for the calibrated murine intestinal crypt model
(`subsec:crypt_calibration`, `subsec:crypt_nash`, `alg:nash`)**: sign-change bracketing on
`[277, 279]` guarantees an interior equilibrium `(ratioCurve _ _ w*, w*)` with `w* ∈ (277, 279)`
satisfying both the Equalization law and the Ratio law. -/
theorem cryptHillCoeffs_exists_interiorEquilibrium_Ioo :
    ∃ wStar ∈ Ioo (277 : ℝ) 279,
      IsInteriorEquilibrium cryptHillCoeffs.toFeedback cryptDelta
          (ratioCurve cryptHillCoeffs.toFeedback cryptDelta wStar, wStar) ∧
        SatisfiesEqualizationLaw cryptHillCoeffs.toFeedback cryptDelta
          (ratioCurve cryptHillCoeffs.toFeedback cryptDelta wStar, wStar) ∧
        SatisfiesRatioLaw cryptHillCoeffs.toFeedback cryptDelta
          (ratioCurve cryptHillCoeffs.toFeedback cryptDelta wStar, wStar) := by
  have hlP_pos : ∀ w ∈ Icc (277 : ℝ) 279, 0 < cryptHillCoeffs.toFeedback.«λP» w := fun w _ ↦ by
    rw [crypt_lamP_val]; positivity
  exact nash_bracket_exists_interiorEquilibrium cryptDelta_pos (by norm_num) (by norm_num)
    (continuousOn_slopeReductionR_of_standing cryptDelta_pos (by norm_num) hlP_pos) hlP_pos
    (mul_neg_of_neg_of_pos slopeReductionR_crypt_277_neg slopeReductionR_crypt_279_pos)

/-- **Post-injury stem source sign decomposition (`subsec:crypt_regeneration`)**: under
compensatory feedback (`p₁ < p₂`), `λ_P(W̄) > 0`, and `λ_R(P̄) > 0`, at every interior state
`(P̄, W̄) ∈ (0, ∞)²` the net division contribution `(p₁ - p₂) λ_P P̄` is strictly negative while the
dedifferentiation flux `λ_R(P̄) W̄` is strictly positive. -/
theorem stem_source_decomposition_signs {F : LineageFeedback} [IsCompensatoryFeedback F]
    {p w : ℝ} (hp : 0 < p) (hw : 0 < w) (hlP : 0 < F.«λP» w) (hlR : 0 < F.«λR» p) :
    (F.p₁ w - F.p₂ w) * F.«λP» w * p < 0 ∧ 0 < F.«λR» p * w :=
  ⟨mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (sub_neg.mpr (IsCompensatoryFeedback.diffGap_pos (F := F) w hw)) hlP) hp, mul_pos hlR hw⟩

/-- Without dedifferentiation (`λ_R(P̄) = 0`), compensatory feedback makes the stem-compartment
drift `(reducedField F δ (P̄, W̄)).1` strictly negative at every interior state `(P̄, W̄) ∈ (0, ∞)²`
(`subsec:crypt_regeneration`). -/
theorem stem_drift_neg_without_dedifferentiation {F : LineageFeedback} [IsCompensatoryFeedback F]
    (δ : ℝ) {p w : ℝ} (hp : 0 < p) (hw : 0 < w) (hlP : 0 < F.«λP» w) (hlR0 : F.«λR» p = 0) :
    (reducedField F δ (p, w)).1 < 0 := by
  rw [reducedField_fst, hlR0, zero_mul, add_zero]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (sub_neg.mpr (IsCompensatoryFeedback.diffGap_pos (F := F) w hw)) hlP) hp

/-- Under compensatory feedback with positive `λ_P` and zero dedifferentiation (`λ_R ≡ 0` on
`(0, ∞)`), no interior equilibrium exists (`subsec:crypt_regeneration`). -/
theorem no_interiorEquilibrium_without_dedifferentiation {F : LineageFeedback}
    [IsCompensatoryFeedback F] (δ : ℝ)
    (hlP : ∀ w ∈ Ioi (0 : ℝ), 0 < F.«λP» w) (hlR0 : ∀ p ∈ Ioi (0 : ℝ), F.«λR» p = 0)
    (z : ℝ × ℝ) : ¬ IsInteriorEquilibrium F δ z := by
  rintro ⟨hz₁, hz₂, h0⟩
  have hneg := stem_drift_neg_without_dedifferentiation δ hz₁ hz₂ (hlP z.2 hz₂) (hlR0 z.1 hz₁)
  rw [show (z.1, z.2) = z from Prod.eta z, h0, Prod.fst_zero] at hneg
  exact lt_irrefl 0 hneg

/-- Under compensatory feedback with positive `λ_P` and `λ_R ≡ 0`, the stem mass `P̄(t)` along any
differentiable trajectory of `reducedField F δ` staying in `(0, ∞)²` is strictly decreasing on
`[0, ∞)` (no recovery without dedifferentiation, `subsec:crypt_regeneration`). -/
theorem stem_strictAntiOn_without_dedifferentiation {F : LineageFeedback}
    [IsCompensatoryFeedback F] {δ : ℝ}
    (hlP : ∀ w ∈ Ioi (0 : ℝ), 0 < F.«λP» w) (hlR0 : ∀ p ∈ Ioi (0 : ℝ), F.«λR» p = 0)
    {z : ℝ → ℝ × ℝ}
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivAt z (reducedField F δ (z t)) t)
    (hz_quad : ∀ t ∈ Ici (0 : ℝ), 0 < (z t).1 ∧ 0 < (z t).2) :
    StrictAntiOn (fun t ↦ (z t).1) (Ici 0) := by
  have hp_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ (z s).1) (reducedField F δ (z t)).1 t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz_sol t ht)
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun t ht ↦ (hp_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht_ici : t ∈ Ici (0 : ℝ) := Ioi_subset_Ici_self ht
  rw [(hp_deriv t ht_ici).deriv]
  obtain ⟨hp, hw⟩ := hz_quad t ht_ici
  simpa only [Prod.eta] using
    stem_drift_neg_without_dedifferentiation δ hp hw (hlP (z t).2 hw) (hlR0 (z t).1 hp)

/-- Concrete post-irradiation depleted-state witness on `cryptHillCoeffs`: at `(P̄, W̄) = (1, 278)`,
the net division contribution is negative while the dedifferentiation flux is positive and drives
strictly positive stem recovery `dP̄/dt > 0`, whereas ablating dedifferentiation (`λ̂_R = 0`) leaves
strictly negative stem drift everywhere on `(0, ∞)²`. -/
theorem cryptHillCoeffs_depleted_recovery_witness :
    let F := cryptHillCoeffs.toFeedback
    let F₀ := ({ cryptHillCoeffs with «λHatR» := 0 }).toFeedback
    (F.p₁ 278 - F.p₂ 278) * F.«λP» 278 * 1 < 0 ∧ 0 < F.«λR» 1 * 278 ∧
      0 < (reducedField F cryptDelta (1, 278)).1 ∧
      (∀ p w : ℝ, 0 < p → 0 < w → (reducedField F₀ cryptDelta (p, w)).1 < 0) := by
  intro F F₀
  have hsigns := stem_source_decomposition_signs (F := F) (p := 1) (w := 278) one_pos (by norm_num)
    (by rw [crypt_lamP_val]; positivity) (by rw [crypt_lamR_val]; positivity)
  have hrec : 0 < (reducedField F cryptDelta (1, 278)).1 := by
    rw [reducedField_fst, crypt_p₁_val, crypt_p₂_val, crypt_lamP_val, crypt_lamR_val]; norm_num
  refine ⟨hsigns.1, hsigns.2, hrec, fun p w hp hw ↦ ?_⟩
  have hcomp : IsCompensatoryFeedback F₀ :=
    ⟨IsCompensatoryFeedback.differentiableOn_p₁ (F := F),
      IsCompensatoryFeedback.differentiableOn_p₂ (F := F),
      IsCompensatoryFeedback.deriv_diffGap_neg (F := F),
      IsCompensatoryFeedback.diffGap_pos (F := F)⟩
  have hlP_w : 0 < F₀.«λP» w := by
    change 0 < F.«λP» w; rw [crypt_lamP_val]; positivity
  have hlR0 : F₀.«λR» p = 0 := by
    rw [HillCoeffs.«toFeedback_λR», hillMap_def]; exact zero_div _
  exact stem_drift_neg_without_dedifferentiation (F := F₀) cryptDelta hp hw hlP_w hlR0

attribute [nolint defsWithUnderscore]
  HillCoeffs.scaleGains discreteMass cellOverlap discreteDilation
  discreteBirthP discreteBirthW upwindStep balanceResidualP
  balanceResidualW balanceResidualM cryptTargetP cryptTargetW

end Papers.arxiv_2603_12713
end
