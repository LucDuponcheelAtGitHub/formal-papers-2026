module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Roohi and Christopher J. McDevitt,
   "Regional accuracy of physics-informed neural networks (PINNs) for recirculation in a deep
   lid-driven cavity", arXiv:2610.38814 (v1), https://arxiv.org/abs/2610.38814. Original paper
   copyright (c) 2026 Ehsan Roohi, Christopher J. McDevitt, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Upper-Corner Mask, Scaled Residual Loss, Regional Collocation, and Optimization

This module formalizes Sections 3.2--3.4 of Roohi and McDevitt, *Regional accuracy of
physics-informed neural networks (PINNs) for recirculation in a deep lid-driven cavity*
(`arXiv:2610.38814v1`):

1. **Upper-corner residual mask**:
   `M(x, y) = [1 - exp(-(x² + (1 - y)²)/r_m²)] [1 - exp(-((x - W)² + (1 - y)²)/r_m²)]`
   with `r_m = 0.01 W`, proving `C^∞` smoothness, corner vanishing at `(0, 1)` and `(W, 1)`,
   strict positivity off the two upper corners, and reflection symmetry.
2. **Envelope-scaled and soft-residual PINN loss functionals**: `J(θ)` (`MR / E`) and its
   soft-residual variant (`MR / √E`), proving nonnegativity, exact zero-loss equivalences, direct
   bridge to `NeuralNetwork.physicsLoss`, and exact chunking invariance (`N = 131072 = 2 * 65536`).
3. **Regional collocation mixture and logarithmic lower-corner polar map**: the four-component
   regional mixture `q = 0.50 q_Ω + 0.30 q_upper + 0.15 q_floor + 0.05 q_corner`, the precursor
   three-component mixture `0.50 q_Ω + 0.30 q_floor + 0.20 q_corner`, geometric inclusion of the
   logarithmic lower-corner polar neighborhoods inside the open cavity and outside the `0.02 W`
   upper-corner exclusion disks, and the log-uniform radial density and pushforward law.
4. **Two-phase SOAP and self-scaled Broyden (SSB) optimization**: exact hyperparameter
   specifications, positive-definite inverse-Hessian descent direction, and strong Wolfe
   curvature positivity `⟨s_k, y_k⟩ > 0` for `c₂ = 0.9 < 1`.

## Main declarations

* **Upper-corner mask**: `Papers.arxiv_2610_38814.upperCornerMask`,
  `contDiff_upperCornerMask`, `upperCornerMask_topLeft`,
  `upperCornerMask_topRight`, `upperCornerMask_nonneg`,
  `upperCornerMask_lt_one`, `upperCornerMask_pos_of_ne`,
  `Papers.arxiv_2610_38814.upperCornerMask_symm`.
* **Residual loss & batch chunking**: `Papers.arxiv_2610_38814.envelopeScaledLoss`,
  `Papers.arxiv_2610_38814.softResidualLoss`, `Papers.arxiv_2610_38814.envelopeScaledLoss_nonneg`,
  `softResidualLoss_nonneg`, `envelopeScaledLoss_eq_zero_iff`,
  `softResidualLoss_eq_zero_iff`, `envelopeScaledLoss_chunk_two`,
  `Papers.arxiv_2610_38814.envelopeScaledLoss_eq_pinnLoss`.
* **Regional collocation & log-polar sampling**: `RegionalCollocationWeights`,
  `Papers.arxiv_2610_38814.IsNormalizedMixture`, `Papers.arxiv_2610_38814.balancedMixtureWeights`,
  `Papers.arxiv_2610_38814.refinedPrecursorWeights`, `Papers.arxiv_2610_38814.upperCornerExcluded`,
  `Papers.arxiv_2610_38814.lowerLeftCornerMap`, `Papers.arxiv_2610_38814.lowerRightCornerMap`,
  `Papers.arxiv_2610_38814.lowerLeftCornerMap_mem_interior`,
  `Papers.arxiv_2610_38814.lowerRightCornerMap_mem_interior`,
  `Papers.arxiv_2610_38814.lowerLeftCornerMap_upperCornerExcluded`,
  `Papers.arxiv_2610_38814.lowerRightCornerMap_upperCornerExcluded`,
  `Papers.arxiv_2610_38814.logUniformDensity`, `Papers.arxiv_2610_38814.logUniformCDF`,
  `hasDerivAt_logUniformCDF`, `logUniformCDF_pushforward`.
* **Staged SOAP and self-scaled Broyden optimization**: `Papers.arxiv_2610_38814.OptimizerSchedule`,
  `Papers.arxiv_2610_38814.detailedWorkflowSchedule`, `Papers.arxiv_2610_38814.ssbSearchDirection`,
  `Papers.arxiv_2610_38814.ssbNextIterate`, `Papers.arxiv_2610_38814.ssbDescentDirection_neg`,
  `Papers.arxiv_2610_38814.wolfeCurvature_inner_pos`.

## Source correspondence

* `main.tex`, Sections 3.2--3.4 (Eqs. (18)--(21) and Fig. 1).
-/

public section

namespace Papers.arxiv_2610_38814

open scoped ContDiff

/-! ### Upper-Corner Residual Mask -/

/-- Upper-corner residual mask
`M(x, y) = [1 - exp(-(x² + (1 - y)²)/r_m²)] [1 - exp(-((x - W)² + (1 - y)²)/r_m²)]`. -/
@[expose] noncomputable def upperCornerMask (W rm x y : ℝ) : ℝ :=
  (1 - Real.exp (-(x ^ 2 + (1 - y) ^ 2) / rm ^ 2)) *
    (1 - Real.exp (-((x - W) ^ 2 + (1 - y) ^ 2) / rm ^ 2))

lemma upperCornerMask_def (W rm x y : ℝ) :
    upperCornerMask W rm x y =
      (1 - Real.exp (-(x ^ 2 + (1 - y) ^ 2) / rm ^ 2)) *
        (1 - Real.exp (-((x - W) ^ 2 + (1 - y) ^ 2) / rm ^ 2)) := rfl

/-- The upper-corner mask `upperCornerMask W rm` is `C^∞` smooth on `ℝ²`. -/
theorem contDiff_upperCornerMask (W rm : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (upperCornerMask W rm)) := by
  change ContDiff ℝ ⊤ fun q : ℝ × ℝ ↦
    (1 - Real.exp (-(q.1 ^ 2 + (1 - q.2) ^ 2) / rm ^ 2)) *
      (1 - Real.exp (-((q.1 - W) ^ 2 + (1 - q.2) ^ 2) / rm ^ 2))
  fun_prop

/-- Vanishing of the upper-corner mask at the top-left junction `(0, 1)`. -/
@[simp, grind =]
theorem upperCornerMask_topLeft (W rm : ℝ) : upperCornerMask W rm 0 1 = 0 := by
  simp [upperCornerMask]

/-- Vanishing of the upper-corner mask at the top-right junction `(W, 1)`. -/
@[simp, grind =]
theorem upperCornerMask_topRight (W rm : ℝ) : upperCornerMask W rm W 1 = 0 := by
  simp [upperCornerMask]

/-- Nonnegativity `0 ≤ M(x, y)` for all `(x, y) ∈ ℝ²`. -/
theorem upperCornerMask_nonneg (W rm x y : ℝ) : 0 ≤ upperCornerMask W rm x y := by
  have h1 : Real.exp (-(x ^ 2 + (1 - y) ^ 2) / rm ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (add_nonneg (sq_nonneg x) (sq_nonneg (1 - y)))) (sq_nonneg rm))
  have h2 : Real.exp (-((x - W) ^ 2 + (1 - y) ^ 2) / rm ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (add_nonneg (sq_nonneg (x - W)) (sq_nonneg (1 - y)))) (sq_nonneg rm))
  exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)

/-- Strict upper bound `M(x, y) < 1` for all `(x, y) ∈ ℝ²`. -/
theorem upperCornerMask_lt_one (W rm x y : ℝ) : upperCornerMask W rm x y < 1 := by
  have h1_nn : 0 ≤ 1 - Real.exp (-(x ^ 2 + (1 - y) ^ 2) / rm ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (add_nonneg (sq_nonneg x) (sq_nonneg (1 - y)))) (sq_nonneg rm)))
  have h2_le : 1 - Real.exp (-((x - W) ^ 2 + (1 - y) ^ 2) / rm ^ 2) ≤ 1 := by
    linarith [Real.exp_pos (-((x - W) ^ 2 + (1 - y) ^ 2) / rm ^ 2)]
  have h1_lt : 1 - Real.exp (-(x ^ 2 + (1 - y) ^ 2) / rm ^ 2) < 1 := by
    linarith [Real.exp_pos (-(x ^ 2 + (1 - y) ^ 2) / rm ^ 2)]
  have hmul : upperCornerMask W rm x y ≤ (1 - Real.exp (-(x ^ 2 + (1 - y) ^ 2) / rm ^ 2)) * 1 :=
    mul_le_mul_of_nonneg_left h2_le h1_nn
  linarith

/-- Strict positivity `0 < M(x, y)` away from the two upper corners `(0, 1)` and `(W, 1)`
whenever `rm ≠ 0`. -/
theorem upperCornerMask_pos_of_ne {W rm x y : ℝ} (hrm : rm ≠ 0)
    (hL : (x, y) ≠ (0, 1)) (hR : (x, y) ≠ (W, 1)) :
    0 < upperCornerMask W rm x y := by
  have hsq1 : 0 < x ^ 2 + (1 - y) ^ 2 := by
    by_contra h
    push Not at h
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg (1 - y)]
    have hy : y = 1 := by nlinarith [sq_nonneg x, sq_nonneg (1 - y)]
    exact hL (Prod.ext hx hy)
  have hsq2 : 0 < (x - W) ^ 2 + (1 - y) ^ 2 := by
    by_contra h
    push Not at h
    have hx : x = W := by nlinarith [sq_nonneg (x - W), sq_nonneg (1 - y)]
    have hy : y = 1 := by nlinarith [sq_nonneg (x - W), sq_nonneg (1 - y)]
    exact hR (Prod.ext hx hy)
  have he1 : Real.exp (-(x ^ 2 + (1 - y) ^ 2) / rm ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hsq1) (sq_pos_of_ne_zero hrm))
  have he2 : Real.exp (-((x - W) ^ 2 + (1 - y) ^ 2) / rm ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hsq2) (sq_pos_of_ne_zero hrm))
  exact mul_pos (sub_pos.mpr he1) (sub_pos.mpr he2)

/-- Horizontal reflection symmetry `M(W - x, y) = M(x, y)`. -/
@[simp]
theorem upperCornerMask_symm (W rm x y : ℝ) :
    upperCornerMask W rm (W - x) y = upperCornerMask W rm x y := by
  simp only [upperCornerMask]
  have h1 : -(((W - x) - W) ^ 2 + (1 - y) ^ 2) / rm ^ 2 =
      -(x ^ 2 + (1 - y) ^ 2) / rm ^ 2 := by ring
  have h2 : -((W - x) ^ 2 + (1 - y) ^ 2) / rm ^ 2 =
      -((x - W) ^ 2 + (1 - y) ^ 2) / rm ^ 2 := by ring
  rw [h1, h2, mul_comm]

/-! ### Envelope-Scaled and Soft-Residual PINN Objectives -/

section ResidualLosses

variable {ι : Type*} [Fintype ι]

/-- Envelope-scaled masked momentum collocation objective
`J(θ) = N⁻¹ ∑_{i=1}^N [ (M_i R_{x,i} / E_i)² + (M_i R_{y,i} / E_i)² ]`. -/
@[expose] noncomputable def envelopeScaledLoss (M E Rx Ry : ι → ℝ) : ℝ :=
  (∑ i : ι, ((M i * Rx i / E i) ^ 2 + (M i * Ry i / E i) ^ 2)) / (Fintype.card ι : ℝ)

lemma envelopeScaledLoss_def (M E Rx Ry : ι → ℝ) :
    envelopeScaledLoss M E Rx Ry =
      (∑ i : ι, ((M i * Rx i / E i) ^ 2 + (M i * Ry i / E i) ^ 2)) /
        (Fintype.card ι : ℝ) := rfl

/-- Soft-residual masked momentum collocation objective replacing `MR / E` with `MR / √E`. -/
@[expose] noncomputable def softResidualLoss (M E Rx Ry : ι → ℝ) : ℝ :=
  (∑ i : ι, ((M i * Rx i / Real.sqrt (E i)) ^ 2 + (M i * Ry i / Real.sqrt (E i)) ^ 2)) /
    (Fintype.card ι : ℝ)

lemma softResidualLoss_def (M E Rx Ry : ι → ℝ) :
    softResidualLoss M E Rx Ry =
      (∑ i : ι, ((M i * Rx i / Real.sqrt (E i)) ^ 2 + (M i * Ry i / Real.sqrt (E i)) ^ 2)) /
        (Fintype.card ι : ℝ) := rfl

/-- Nonnegativity of `envelopeScaledLoss`. -/
theorem envelopeScaledLoss_nonneg (M E Rx Ry : ι → ℝ) :
    0 ≤ envelopeScaledLoss M E Rx Ry :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Nat.cast_nonneg _)

/-- Nonnegativity of `softResidualLoss`. -/
theorem softResidualLoss_nonneg (M E Rx Ry : ι → ℝ) :
    0 ≤ softResidualLoss M E Rx Ry :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Nat.cast_nonneg _)

/-- On a nonempty collocation batch where the mask and envelope are nonzero, `envelopeScaledLoss`
vanishes if and only if both steady momentum residuals vanish at every collocation point. -/
theorem envelopeScaledLoss_eq_zero_iff [Nonempty ι] {M E Rx Ry : ι → ℝ}
    (hM : ∀ i, M i ≠ 0) (hE : ∀ i, E i ≠ 0) :
    envelopeScaledLoss M E Rx Ry = 0 ↔ ∀ i, Rx i = 0 ∧ Ry i = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [envelopeScaledLoss_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [(h i).1, (h i).2]⟩
  have hi := h i (Finset.mem_univ i)
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at hi
  rcases hi with ⟨hx, hy⟩
  rw [sq_eq_zero_iff, div_eq_zero_iff, mul_eq_zero, or_iff_left (hE i),
    or_iff_right (hM i)] at hx hy
  exact ⟨hx, hy⟩

/-- On a nonempty collocation batch where `M_i ≠ 0` and `E_i > 0`, `softResidualLoss` vanishes if
and only if both steady momentum residuals vanish at every collocation point. -/
theorem softResidualLoss_eq_zero_iff [Nonempty ι] {M E Rx Ry : ι → ℝ}
    (hM : ∀ i, M i ≠ 0) (hE : ∀ i, 0 < E i) :
    softResidualLoss M E Rx Ry = 0 ↔ ∀ i, Rx i = 0 ∧ Ry i = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [softResidualLoss_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [(h i).1, (h i).2]⟩
  have hi := h i (Finset.mem_univ i)
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at hi
  rcases hi with ⟨hx, hy⟩
  have hsE : Real.sqrt (E i) ≠ 0 := (Real.sqrt_pos.mpr (hE i)).ne'
  rw [sq_eq_zero_iff, div_eq_zero_iff, mul_eq_zero, or_iff_left hsE,
    or_iff_right (hM i)] at hx hy
  exact ⟨hx, hy⟩

/-- Exact bridge between `envelopeScaledLoss` and `NeuralNetwork.physicsLoss` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem envelopeScaledLoss_eq_pinnLoss {X Y : Type*} (M E : X → ℝ)
    (Rx Ry : (X → Y) → X → ℝ) (pts : ι → X) (u : X → Y) :
    envelopeScaledLoss (fun i ↦ M (pts i)) (fun i ↦ E (pts i))
      (fun i ↦ Rx u (pts i)) (fun i ↦ Ry u (pts i)) =
      NeuralNetwork.physicsLoss
        (fun w x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![M x * Rx w x / E x, M x * Ry w x / E x])
        0 pts u := by
  rw [NeuralNetwork.physicsLoss_euclideanSpace_eq]
  simp only [Pi.zero_apply, PiLp.zero_apply, sub_zero, Fin.sum_univ_two,
    WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    envelopeScaledLoss_def]

/-- Exact memory-chunking invariance for two equal sub-batches (`N = 2 * m`, such as
`131072 = 2 * 65536`): summing each chunk divided by the global batch size `2 * m` reproduces
the full-batch objective identically. -/
theorem envelopeScaledLoss_chunk_two (m : ℕ) (M E Rx Ry : Fin (2 * m) → ℝ) :
    (∑ i : Fin m,
        ((M (Fin.castLE (by omega) i) * Rx (Fin.castLE (by omega) i) /
            E (Fin.castLE (by omega) i)) ^ 2 +
         (M (Fin.castLE (by omega) i) * Ry (Fin.castLE (by omega) i) /
            E (Fin.castLE (by omega) i)) ^ 2)) / ((2 * m : ℕ) : ℝ) +
      (∑ i : Fin m,
        ((M ⟨m + i.1, by omega⟩ * Rx ⟨m + i.1, by omega⟩ /
            E ⟨m + i.1, by omega⟩) ^ 2 +
         (M ⟨m + i.1, by omega⟩ * Ry ⟨m + i.1, by omega⟩ /
            E ⟨m + i.1, by omega⟩) ^ 2)) / ((2 * m : ℕ) : ℝ) =
      envelopeScaledLoss M E Rx Ry := by
  rw [envelopeScaledLoss_def, Fintype.card_fin, ← add_div]
  congr 1
  let f : Fin (2 * m) → ℝ := fun k ↦ (M k * Rx k / E k) ^ 2 + (M k * Ry k / E k) ^ 2
  have hsplit := Fin.sum_univ_add (fun k : Fin (m + m) ↦ f (Fin.cast (two_mul m).symm k))
  have htot : ∑ k : Fin (m + m), f (Fin.cast (two_mul m).symm k) = ∑ k : Fin (2 * m), f k :=
    Fintype.sum_equiv (Fin.castOrderIso (two_mul m).symm).toEquiv _ _ fun _ ↦ rfl
  exact hsplit.symm.trans htot

end ResidualLosses

/-! ### Regional Collocation Mixture and Logarithmic Lower-Corner Sampling -/

/-- Four-component regional collocation mixture weights `(w_Ω, w_upper, w_floor, w_corner)`. -/
@[ext]
structure RegionalCollocationWeights where
  /-- Full-domain uniform component weight `w_Ω`. -/
  wDomain : ℝ
  /-- Upper one-width strip component weight `w_upper`. -/
  wUpper : ℝ
  /-- Floor one-width strip component weight `w_floor`. -/
  wFloor : ℝ
  /-- Lower-corner logarithmic neighborhood weight `w_corner`. -/
  wCorner : ℝ

/-- Normalization predicate asserting that all four mixture weights are nonnegative and sum to
unity. -/
class IsNormalizedMixture (w : RegionalCollocationWeights) : Prop where
  /-- Nonnegative full-domain weight. -/
  wDomain_nonneg : 0 ≤ w.wDomain
  /-- Nonnegative upper-strip weight. -/
  wUpper_nonneg : 0 ≤ w.wUpper
  /-- Nonnegative floor-strip weight. -/
  wFloor_nonneg : 0 ≤ w.wFloor
  /-- Nonnegative lower-corner weight. -/
  wCorner_nonneg : 0 ≤ w.wCorner
  /-- Partition-of-unity sum `w_Ω + w_upper + w_floor + w_corner = 1`. -/
  sum_eq_one : w.wDomain + w.wUpper + w.wFloor + w.wCorner = 1

/-- Balanced regional collocation mixture
`q = 0.50 q_Ω + 0.30 q_upper + 0.15 q_floor + 0.05 q_corner` used across all four detailed
`Re = 1000` workflows. -/
@[expose] noncomputable def balancedMixtureWeights : RegionalCollocationWeights where
  wDomain := 0.50
  wUpper := 0.30
  wFloor := 0.15
  wCorner := 0.05

lemma balancedMixtureWeights_wDomain : balancedMixtureWeights.wDomain = 0.50 := rfl

lemma balancedMixtureWeights_wUpper : balancedMixtureWeights.wUpper = 0.30 := rfl

lemma balancedMixtureWeights_wFloor : balancedMixtureWeights.wFloor = 0.15 := rfl

lemma balancedMixtureWeights_wCorner : balancedMixtureWeights.wCorner = 0.05 := rfl

/-- Witness that `balancedMixtureWeights` (`0.50, 0.30, 0.15, 0.05`) is a normalized mixture. -/
instance instIsNormalizedMixtureBalanced : IsNormalizedMixture balancedMixtureWeights where
  wDomain_nonneg := by norm_num [balancedMixtureWeights]
  wUpper_nonneg := by norm_num [balancedMixtureWeights]
  wFloor_nonneg := by norm_num [balancedMixtureWeights]
  wCorner_nonneg := by norm_num [balancedMixtureWeights]
  sum_eq_one := by norm_num [balancedMixtureWeights]

/-- Precursor regional collocation mixture `0.50 q_Ω + 0.30 q_floor + 0.20 q_corner` used to train
the `Re = 1000` refined initializer. -/
@[expose] noncomputable def refinedPrecursorWeights : RegionalCollocationWeights where
  wDomain := 0.50
  wUpper := 0
  wFloor := 0.30
  wCorner := 0.20

lemma refinedPrecursorWeights_wDomain : refinedPrecursorWeights.wDomain = 0.50 := rfl

lemma refinedPrecursorWeights_wUpper : refinedPrecursorWeights.wUpper = 0 := rfl

lemma refinedPrecursorWeights_wFloor : refinedPrecursorWeights.wFloor = 0.30 := rfl

lemma refinedPrecursorWeights_wCorner : refinedPrecursorWeights.wCorner = 0.20 := rfl

/-- Witness that `refinedPrecursorWeights` (`0.50, 0, 0.30, 0.20`) is a normalized mixture. -/
instance instIsNormalizedMixturePrecursor : IsNormalizedMixture refinedPrecursorWeights where
  wDomain_nonneg := by norm_num [refinedPrecursorWeights]
  wUpper_nonneg := by norm_num [refinedPrecursorWeights]
  wFloor_nonneg := by norm_num [refinedPrecursorWeights]
  wCorner_nonneg := by norm_num [refinedPrecursorWeights]
  sum_eq_one := by norm_num [refinedPrecursorWeights]

/-- Upper-corner collocation exclusion predicate: `(x, y)` lies outside both open disks of radius
`rExcl` (`0.02 W`) centered at the two lid junctions `(0, 1)` and `(W, 1)`. -/
@[expose] def upperCornerExcluded (W rExcl x y : ℝ) : Prop :=
  rExcl ^ 2 ≤ x ^ 2 + (1 - y) ^ 2 ∧ rExcl ^ 2 ≤ (x - W) ^ 2 + (1 - y) ^ 2

@[simp, grind =]
lemma upperCornerExcluded_iff (W rExcl x y : ℝ) :
    upperCornerExcluded W rExcl x y ↔
      rExcl ^ 2 ≤ x ^ 2 + (1 - y) ^ 2 ∧ rExcl ^ 2 ≤ (x - W) ^ 2 + (1 - y) ^ 2 := Iff.rfl

/-- Polar map into the lower-left corner neighborhood `(x, y) = (r cos θ, 1 - D + r sin θ)`. -/
@[expose] noncomputable def lowerLeftCornerMap (D r θ : ℝ) : ℝ × ℝ :=
  (r * Real.cos θ, 1 - D + r * Real.sin θ)

/-- Polar map into the lower-right corner neighborhood
`(x, y) = (W - r cos θ, 1 - D + r sin θ)`. -/
@[expose] noncomputable def lowerRightCornerMap (W D r θ : ℝ) : ℝ × ℝ :=
  (W - r * Real.cos θ, 1 - D + r * Real.sin θ)

private lemma polar_quadrant_bounds {W r θ : ℝ} (hW : 0 < W)
    (hr_lo : 1e-4 * W ≤ r) (hr_hi : r ≤ 0.25 * W)
    (hθ_lo : 0.01 ≤ θ) (hθ_hi : θ ≤ Real.pi / 2 - 0.01) :
    0 < r * Real.cos θ ∧ r * Real.cos θ < W ∧
    0 < r * Real.sin θ ∧ r * Real.sin θ ≤ 0.25 * W := by
  have hr_pos : 0 < r := by linarith
  have hθ_pos : 0 < θ := by linarith
  have hθ_lt_pi : θ < Real.pi := by linarith [Real.two_le_pi]
  have hθ_mem : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_mem
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hrcos_pos : 0 < r * Real.cos θ := mul_pos hr_pos hcos_pos
  have hrsin_pos : 0 < r * Real.sin θ := mul_pos hr_pos hsin_pos
  have hrcos_lt : r * Real.cos θ < W := by
    calc r * Real.cos θ ≤ r * 1 := mul_le_mul_of_nonneg_left hcos_le hr_pos.le
      _ = r := mul_one r
      _ ≤ 0.25 * W := hr_hi
      _ < W := by linarith
  have hrsin_le : r * Real.sin θ ≤ 0.25 * W := by
    calc r * Real.sin θ ≤ r * 1 := mul_le_mul_of_nonneg_left hsin_le hr_pos.le
      _ = r := mul_one r
      _ ≤ 0.25 * W := hr_hi
  exact ⟨hrcos_pos, hrcos_lt, hrsin_pos, hrsin_le⟩

/-- Every sample from the logarithmic lower-left corner neighborhood (`r / W ∈ [10⁻⁴, 0.25]`,
`θ ∈ [0.01, π/2 - 0.01]`, `0.25 W < D`) lies strictly inside `(0, W) × (1 - D, 1)`. -/
theorem lowerLeftCornerMap_mem_interior {W D r θ : ℝ} (hW : 0 < W) (hD : 0.25 * W < D)
    (hr_lo : 1e-4 * W ≤ r) (hr_hi : r ≤ 0.25 * W)
    (hθ_lo : 0.01 ≤ θ) (hθ_hi : θ ≤ Real.pi / 2 - 0.01) :
    let q := lowerLeftCornerMap D r θ
    0 < q.1 ∧ q.1 < W ∧ 1 - D < q.2 ∧ q.2 < 1 := by
  obtain ⟨hcx, hcxW, hsy, hsyW⟩ := polar_quadrant_bounds hW hr_lo hr_hi hθ_lo hθ_hi
  refine ⟨hcx, hcxW, by simp [lowerLeftCornerMap]; linarith,
    by simp [lowerLeftCornerMap]; linarith⟩

/-- Every sample from the logarithmic lower-right corner neighborhood (`r / W ∈ [10⁻⁴, 0.25]`,
`θ ∈ [0.01, π/2 - 0.01]`, `0.25 W < D`) lies strictly inside `(0, W) × (1 - D, 1)`. -/
theorem lowerRightCornerMap_mem_interior {W D r θ : ℝ} (hW : 0 < W) (hD : 0.25 * W < D)
    (hr_lo : 1e-4 * W ≤ r) (hr_hi : r ≤ 0.25 * W)
    (hθ_lo : 0.01 ≤ θ) (hθ_hi : θ ≤ Real.pi / 2 - 0.01) :
    let q := lowerRightCornerMap W D r θ
    0 < q.1 ∧ q.1 < W ∧ 1 - D < q.2 ∧ q.2 < 1 := by
  obtain ⟨hcx, hcxW, hsy, hsyW⟩ := polar_quadrant_bounds hW hr_lo hr_hi hθ_lo hθ_hi
  refine ⟨by simp [lowerRightCornerMap]; linarith, by simp [lowerRightCornerMap]; linarith,
    by simp [lowerRightCornerMap]; linarith, by simp [lowerRightCornerMap]; linarith⟩

/-- Every lower-left corner sample lies outside both upper-corner `0.02 W` exclusion disks
whenever `0.27 W ≤ D`. -/
theorem lowerLeftCornerMap_upperCornerExcluded {W D r θ : ℝ} (hW : 0 < W) (hD : 0.27 * W ≤ D)
    (hr_lo : 1e-4 * W ≤ r) (hr_hi : r ≤ 0.25 * W)
    (hθ_lo : 0.01 ≤ θ) (hθ_hi : θ ≤ Real.pi / 2 - 0.01) :
    let q := lowerLeftCornerMap D r θ
    upperCornerExcluded W (0.02 * W) q.1 q.2 := by
  obtain ⟨_, _, _, hsyW⟩ := polar_quadrant_bounds hW hr_lo hr_hi hθ_lo hθ_hi
  simp only [lowerLeftCornerMap, upperCornerExcluded_iff]
  have h1y : 0.02 * W ≤ 1 - (1 - D + r * Real.sin θ) := by linarith
  have hsq : (0.02 * W) ^ 2 ≤ (1 - (1 - D + r * Real.sin θ)) ^ 2 :=
    sq_le_sq' (by linarith) h1y
  exact ⟨by linarith [sq_nonneg (r * Real.cos θ)],
    by linarith [sq_nonneg (r * Real.cos θ - W)]⟩

/-- Every lower-right corner sample lies outside both upper-corner `0.02 W` exclusion disks
whenever `0.27 W ≤ D`. -/
theorem lowerRightCornerMap_upperCornerExcluded {W D r θ : ℝ} (hW : 0 < W) (hD : 0.27 * W ≤ D)
    (hr_lo : 1e-4 * W ≤ r) (hr_hi : r ≤ 0.25 * W)
    (hθ_lo : 0.01 ≤ θ) (hθ_hi : θ ≤ Real.pi / 2 - 0.01) :
    let q := lowerRightCornerMap W D r θ
    upperCornerExcluded W (0.02 * W) q.1 q.2 := by
  obtain ⟨_, _, _, hsyW⟩ := polar_quadrant_bounds hW hr_lo hr_hi hθ_lo hθ_hi
  simp only [lowerRightCornerMap, upperCornerExcluded_iff]
  have h1y : 0.02 * W ≤ 1 - (1 - D + r * Real.sin θ) := by linarith
  have hsq : (0.02 * W) ^ 2 ≤ (1 - (1 - D + r * Real.sin θ)) ^ 2 :=
    sq_le_sq' (by linarith) h1y
  exact ⟨by linarith [sq_nonneg (W - r * Real.cos θ)],
    by linarith [sq_nonneg (W - r * Real.cos θ - W)]⟩

/-- Log-uniform radial probability density `f(r) = [r log(r_max / r_min)]⁻¹` on `[r_min, r_max]`. -/
@[expose] noncomputable def logUniformDensity (rMin rMax r : ℝ) : ℝ :=
  1 / (r * Real.log (rMax / rMin))

lemma logUniformDensity_def (rMin rMax r : ℝ) :
    logUniformDensity rMin rMax r = 1 / (r * Real.log (rMax / rMin)) := rfl

/-- Log-uniform cumulative distribution function `F(r) = log(r / r_min) / log(r_max / r_min)`. -/
@[expose] noncomputable def logUniformCDF (rMin rMax r : ℝ) : ℝ :=
  Real.log (r / rMin) / Real.log (rMax / rMin)

lemma logUniformCDF_def (rMin rMax r : ℝ) :
    logUniformCDF rMin rMax r = Real.log (r / rMin) / Real.log (rMax / rMin) := rfl

/-- Left endpoint vanishing `F(r_min) = 0` of the log-uniform radial CDF. -/
@[simp]
theorem logUniformCDF_left {rMin rMax : ℝ} (hrMin : 0 < rMin) :
    logUniformCDF rMin rMax rMin = 0 := by
  simp [logUniformCDF, div_self hrMin.ne']

/-- Right endpoint normalization `F(r_max) = 1` of the log-uniform radial CDF for
`0 < r_min < r_max`. -/
@[simp]
theorem logUniformCDF_right {rMin rMax : ℝ} (hlt : rMin < rMax) (hrMin : 0 < rMin) :
    logUniformCDF rMin rMax rMax = 1 := by
  have hlog_pos : 0 < Real.log (rMax / rMin) :=
    Real.log_pos ((one_lt_div hrMin).mpr hlt)
  simp [logUniformCDF, div_self hlog_pos.ne']

/-- Derivative of the log-uniform radial CDF equals `logUniformDensity rMin rMax r`. -/
theorem hasDerivAt_logUniformCDF {rMin rMax r : ℝ} (hrMin : 0 < rMin) (hr : 0 < r) :
    HasDerivAt (logUniformCDF rMin rMax) (logUniformDensity rMin rMax r) r := by
  have hrdiv : r / rMin ≠ 0 := (div_pos hr hrMin).ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / rMin)) (r⁻¹) r := by
    have h1 := ((hasDerivAt_id r).div_const rMin).log hrdiv
    have hval : (1 : ℝ) / rMin / (id r / rMin) = r⁻¹ := by
      simp only [id_eq]
      field_simp
    exact hval ▸ h1
  have hdiv := hlog.div_const (Real.log (rMax / rMin))
  have hval : r⁻¹ / Real.log (rMax / rMin) = logUniformDensity rMin rMax r := by
    rw [logUniformDensity]
    ring
  exact hval ▸ hdiv

/-- Inverse-transform pushforward: drawing `u ∈ [0, 1]` uniformly and setting
`r = r_min (r_max / r_min)^u` yields `logUniformCDF rMin rMax r = u`. -/
theorem logUniformCDF_pushforward {rMin rMax : ℝ} (hrMin : 0 < rMin) (hlt : rMin < rMax) (u : ℝ) :
    logUniformCDF rMin rMax (rMin * (rMax / rMin) ^ u) = u := by
  have hratio_pos : 0 < rMax / rMin := div_pos (hrMin.trans hlt) hrMin
  have hlog_pos : 0 < Real.log (rMax / rMin) := Real.log_pos ((one_lt_div hrMin).mpr hlt)
  rw [logUniformCDF, mul_div_cancel_left₀ _ hrMin.ne', Real.log_rpow hratio_pos,
    mul_div_cancel_right₀ u hlog_pos.ne']

/-! ### Staged SOAP and Self-Scaled Broyden Optimization -/

/-- Hyperparameters of the two-phase SOAP and self-scaled Broyden (SSB) optimization protocol. -/
@[ext]
structure OptimizerSchedule where
  /-- Number of changing-batch SOAP updates (`10000`). -/
  soapSteps : ℕ
  /-- SOAP learning rate (`0.002`). -/
  soapLearningRate : ℝ
  /-- Number of SOAP steps between regional batch redraws (`50`). -/
  soapResamplePeriod : ℕ
  /-- Collocation batch size during the SOAP phase (`131072`). -/
  soapBatchSize : ℕ
  /-- Number of fixed-batch self-scaled Broyden (SSB) updates (`20000`). -/
  ssbSteps : ℕ
  /-- Frozen collocation batch size during the SSB phase (`131072`). -/
  ssbBatchSize : ℕ
  /-- Memory-control evaluation chunk size (`65536`). -/
  chunkSize : ℕ
  /-- Wolfe sufficient-decrease constant `c₁ = 10⁻⁴`. -/
  wolfeC1 : ℝ
  /-- Wolfe curvature constant `c₂ = 0.9`. -/
  wolfeC2 : ℝ
  /-- Training pseudorandom seed (`12345`). -/
  trainSeed : ℕ
  /-- Held-out evaluation pseudorandom seed (`20264`). -/
  evalSeed : ℕ

/-- Canonical optimizer schedule shared by all four detailed `Re = 1000` workflows. -/
@[expose] noncomputable def detailedWorkflowSchedule : OptimizerSchedule where
  soapSteps := 10000
  soapLearningRate := 0.002
  soapResamplePeriod := 50
  soapBatchSize := 131072
  ssbSteps := 20000
  ssbBatchSize := 131072
  chunkSize := 65536
  wolfeC1 := 1e-4
  wolfeC2 := 0.9
  trainSeed := 12345
  evalSeed := 20264

lemma detailedWorkflowSchedule_soapSteps : detailedWorkflowSchedule.soapSteps = 10000 := rfl

lemma detailedWorkflowSchedule_soapLearningRate :
    detailedWorkflowSchedule.soapLearningRate = 0.002 := rfl

lemma detailedWorkflowSchedule_soapResamplePeriod :
    detailedWorkflowSchedule.soapResamplePeriod = 50 := rfl

lemma detailedWorkflowSchedule_soapBatchSize :
    detailedWorkflowSchedule.soapBatchSize = 131072 := rfl

lemma detailedWorkflowSchedule_ssbSteps : detailedWorkflowSchedule.ssbSteps = 20000 := rfl

lemma detailedWorkflowSchedule_ssbBatchSize :
    detailedWorkflowSchedule.ssbBatchSize = 131072 := rfl

lemma detailedWorkflowSchedule_chunkSize : detailedWorkflowSchedule.chunkSize = 65536 := rfl

lemma detailedWorkflowSchedule_wolfeC1 : detailedWorkflowSchedule.wolfeC1 = 1e-4 := rfl

lemma detailedWorkflowSchedule_wolfeC2 : detailedWorkflowSchedule.wolfeC2 = 0.9 := rfl

lemma detailedWorkflowSchedule_trainSeed : detailedWorkflowSchedule.trainSeed = 12345 := rfl

lemma detailedWorkflowSchedule_evalSeed : detailedWorkflowSchedule.evalSeed = 20264 := rfl

/-- Verification that the frozen SSB batch size `131072` equals two evaluation chunks of `65536`. -/
lemma detailedWorkflowSchedule_batch_eq_two_mul_chunk :
    detailedWorkflowSchedule.ssbBatchSize = 2 * detailedWorkflowSchedule.chunkSize := by
  norm_num [detailedWorkflowSchedule]

/-- Verification of strict strong Wolfe parameter ordering `0 < c₁ < c₂ < 1` (`10⁻⁴ < 0.9 < 1`). -/
lemma detailedWorkflowSchedule_wolfe_order :
    0 < detailedWorkflowSchedule.wolfeC1 ∧
    detailedWorkflowSchedule.wolfeC1 < detailedWorkflowSchedule.wolfeC2 ∧
    detailedWorkflowSchedule.wolfeC2 < 1 := by
  norm_num [detailedWorkflowSchedule]

/-- Self-scaled Broyden search direction `d_k = -H_k g_k`. -/
@[expose] def ssbSearchDirection {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (g : Fin d → ℝ) : Fin d → ℝ :=
  -(H.mulVec g)

@[simp, grind =]
lemma ssbSearchDirection_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) :
    ssbSearchDirection H g = -(H.mulVec g) := rfl

/-- Self-scaled Broyden parameter update `θ_{k+1} = θ_k + α_k d_k`. -/
@[expose] def ssbNextIterate {d : ℕ} (θ dVec : Fin d → ℝ) (α : ℝ) : Fin d → ℝ :=
  θ + α • dVec

lemma ssbNextIterate_def {d : ℕ} (θ dVec : Fin d → ℝ) (α : ℝ) :
    ssbNextIterate θ dVec α = θ + α • dVec := rfl

@[simp, grind =]
lemma ssbNextIterate_sub {d : ℕ} (θ dVec : Fin d → ℝ) (α : ℝ) :
    ssbNextIterate θ dVec α - θ = α • dVec := by
  simp [ssbNextIterate]

/-- For any symmetric positive-definite inverse-Hessian approximation `H_k` and nonzero
gradient `g_k ≠ 0`, the search direction `d_k = -H_k g_k` is a strict descent direction
(`⟨g_k, d_k⟩ < 0`). -/
theorem ssbDescentDirection_neg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {g : Fin d → ℝ} (hg : g ≠ 0) :
    dotProduct g (ssbSearchDirection H g) < 0 := by
  rw [ssbSearchDirection_apply, dotProduct_neg, neg_lt_zero]
  have hpos : 0 < dotProduct (star g) (H.mulVec g) := hH.dotProduct_mulVec_pos hg
  simp only [star_trivial] at hpos
  exact hpos

/-- **Strong Wolfe curvature positivity**: if `⟨g_k, d_k⟩ < 0`, `α_k > 0`, and the strong Wolfe
curvature condition `|⟨g_{k+1}, d_k⟩| ≤ c₂ |⟨g_k, d_k⟩|` holds with `c₂ < 1`, then the secant
inner product `⟨s_k, y_k⟩ = ⟨θ_{k+1} - θ_k, g_{k+1} - g_k⟩` is strictly positive. -/
theorem wolfeCurvature_inner_pos {d : ℕ} {gCurr gNext dVec : Fin d → ℝ} {α c2 : ℝ}
    (hα : 0 < α) (hc2 : c2 < 1) (hdesc : dotProduct gCurr dVec < 0)
    (hwolfe : |dotProduct gNext dVec| ≤ c2 * |dotProduct gCurr dVec|) :
    0 < dotProduct (α • dVec) (gNext - gCurr) := by
  have habs : |dotProduct gCurr dVec| = -dotProduct gCurr dVec := abs_of_neg hdesc
  have hle : -dotProduct gNext dVec ≤ |dotProduct gNext dVec| := neg_le_abs _
  have hbound : -dotProduct gNext dVec ≤ c2 * (-dotProduct gCurr dVec) := habs ▸ hle.trans hwolfe
  have hdiff : 0 < dotProduct gNext dVec - dotProduct gCurr dVec := by
    nlinarith
  have hid : dotProduct (α • dVec) (gNext - gCurr) =
      α * (dotProduct gNext dVec - dotProduct gCurr dVec) := by
    rw [smul_dotProduct, dotProduct_sub, dotProduct_comm dVec gNext, dotProduct_comm dVec gCurr,
      smul_eq_mul]
  rw [hid]
  exact mul_pos hα hdiff

attribute [nolint defsWithUnderscore]
  upperCornerMask envelopeScaledLoss softResidualLoss
  RegionalCollocationWeights.wDomain RegionalCollocationWeights.wUpper
  RegionalCollocationWeights.wFloor RegionalCollocationWeights.wCorner
  balancedMixtureWeights refinedPrecursorWeights
  upperCornerExcluded lowerLeftCornerMap lowerRightCornerMap
  logUniformDensity logUniformCDF
  OptimizerSchedule.soapSteps OptimizerSchedule.soapLearningRate
  OptimizerSchedule.soapResamplePeriod OptimizerSchedule.soapBatchSize
  OptimizerSchedule.ssbSteps OptimizerSchedule.ssbBatchSize OptimizerSchedule.chunkSize
  OptimizerSchedule.wolfeC1 OptimizerSchedule.wolfeC2
  OptimizerSchedule.trainSeed OptimizerSchedule.evalSeed
  detailedWorkflowSchedule ssbSearchDirection ssbNextIterate

end Papers.arxiv_2610_38814
