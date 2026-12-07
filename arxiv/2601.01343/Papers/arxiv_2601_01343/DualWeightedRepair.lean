module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01343.DualAscentConvergence
public import Papers.arxiv_2601_01343.GreenSolverAndRegularity

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Erratum 3 (Unequal Stepsizes) and Weighted-Norm Convergence Repair

Documents and resolves the unweighted Euclidean Fejér-monotonicity discrepancy in Theorem 2
(`main.tex:409–518`, `(\ref{decreasing})`) when the two dual stepsizes `θ` and `γ` are unequal:

- **Erratum 3 counterexample (`unequal_stepsize_unweighted_fejer_counterexample`)**:
  Constructs a valid `VariationalBaseline 0 1` (`α ≡ 1`, `β ≡ 1`, `f = 0`, clamped zero BCs,
  `g0 = 0`), a dual optimum `z* = (1, 0) ∈ P.dualOptSet`, an initial point `z₀ = (2, 2) ≥ 0`,
  and admissible unequal stepsizes `0 < γ = 1 / 4 < θ = 1 < 1 / L_G = π⁴` for which a single
  Algorithm 1 update `z₁ = dualAscentStep θ γ z₀` **increases** the unweighted distance:
  `‖z₀ - z*‖ < ‖z₁ - z*‖`.
- **Weighted-norm repair (`weightedInner`, `weightedNormSq`)**:
  Equipping `DualSpace a b` with `‖(λ, μ)‖²_{θ,γ} = θ⁻¹ ‖λ‖² + γ⁻¹ ‖μ‖²` restores the exact
  three-point descent inequality `2 * (G(w) - G(z⁺)) ≤ ‖z - w‖²_{θ,γ} - ‖z⁺ - w‖²_{θ,γ}`
  for all `0 < θ ≤ 1 / L_G` and `0 < γ ≤ 1 / L_G`, yielding weighted Fejér monotonicity, an
  unconditional `O(1 / k)` dual rate, unconditional convergence `G(z_k) → O(g*)`, and weighted
  Opial weak convergence `z_k ⇀ z* ∈ P.dualOptSet` whenever `P.dualOptSet.Nonempty`.

## Main declarations

* `Papers.arxiv_2601_01343.weightedInner`,
  `Papers.arxiv_2601_01343.weightedNormSq`: stepsize-weighted inner product and squared norm.
* `Papers.arxiv_2601_01343.VariationalBaseline.weighted_two_mul_dualFun_sub_step_le`,
  `Papers.arxiv_2601_01343.VariationalBaseline.weighted_isFejerMonotone_dualAscentSeq`,
  `Papers.arxiv_2601_01343.VariationalBaseline.weighted_dualFun_sub_dualAscentSeq_le`,
* `Papers.arxiv_2601_01343.VariationalBaseline.tendsto_dualFun_dualAscentSeq_unequal`,
  `VariationalBaseline.existsUnique_mem_dualOptSet_and_tendsto_weak_unequal`:
  complete weighted-norm convergence theory for unequal stepsizes `0 < θ, γ ≤ 1 / L_G`.
* `Papers.arxiv_2601_01343.unequal_stepsize_unweighted_fejer_counterexample`: Erratum 3
  counterexample showing `‖z₀ - z*‖ < ‖z₁ - z*‖` for `θ = 1, γ = 1 / 4`.

## Source correspondence

* `main.tex` (`arXiv:2601.01343v3`):
  * Eq. `(\ref{iteration})` (lines 295–296) & Theorem 2 (`(\ref{expand_inequality})`–
    `(\ref{decreasing})`, lines 409–518).

## Formalization Notes

Documents and resolves the unequal-stepsize (`θ ≠ γ`) Fejér-monotonicity failure in Theorem 2
(`main.tex:409–518`), where replacing `(θ, γ)` by `η = max θ γ` in the unweighted `L²` norm breaks
`(\ref{decreasing})` (`unequal_stepsize_unweighted_fejer_counterexample`); repaired by the weighted
norm `weightedNormSq θ γ` for all `0 < θ, γ ≤ 1 / L_G`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_01343

/-! ### Stepsize-weighted Hilbert geometry on `DualSpace a b` -/

section WeightedMetric

/-- Stepsize-weighted inner product `θ⁻¹ ⟪λ₁, λ₂⟫ + γ⁻¹ ⟪μ₁, μ₂⟫` on `DualSpace a b`. -/
def weightedInner {a b : ℝ} (θ γ : ℝ) (z w : DualSpace a b) : ℝ :=
  θ⁻¹ * ⟪(WithLp.ofLp z).1, (WithLp.ofLp w).1⟫ +
    γ⁻¹ * ⟪(WithLp.ofLp z).2, (WithLp.ofLp w).2⟫

/-- Defining formula for `weightedInner`. -/
theorem weightedInner_def {a b : ℝ} (θ γ : ℝ) (z w : DualSpace a b) :
    weightedInner θ γ z w =
      θ⁻¹ * ⟪(WithLp.ofLp z).1, (WithLp.ofLp w).1⟫ +
        γ⁻¹ * ⟪(WithLp.ofLp z).2, (WithLp.ofLp w).2⟫ :=
  rfl

/-- Stepsize-weighted squared norm `weightedNormSq θ γ z = θ⁻¹ ‖λ‖² + γ⁻¹ ‖μ‖²`. -/
def weightedNormSq {a b : ℝ} (θ γ : ℝ) (z : DualSpace a b) : ℝ :=
  weightedInner θ γ z z

/-- Componentwise formula for `weightedNormSq`. -/
theorem weightedNormSq_eq {a b : ℝ} (θ γ : ℝ) (z : DualSpace a b) :
    weightedNormSq θ γ z =
      θ⁻¹ * ‖(WithLp.ofLp z).1‖ ^ 2 + γ⁻¹ * ‖(WithLp.ofLp z).2‖ ^ 2 := by
  simp only [weightedNormSq, weightedInner_def, real_inner_self_eq_norm_sq]

/-- Symmetry of `weightedInner`. -/
theorem weightedInner_symm {a b : ℝ} (θ γ : ℝ) (z w : DualSpace a b) :
    weightedInner θ γ z w = weightedInner θ γ w z := by
  simp only [weightedInner_def, real_inner_comm]

/-- Left subtraction in `weightedInner`. -/
theorem weightedInner_sub_left {a b : ℝ} (θ γ : ℝ) (z₁ z₂ w : DualSpace a b) :
    weightedInner θ γ (z₁ - z₂) w = weightedInner θ γ z₁ w - weightedInner θ γ z₂ w := by
  simp only [weightedInner_def, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

/-- Right subtraction in `weightedInner`. -/
theorem weightedInner_sub_right {a b : ℝ} (θ γ : ℝ) (z w₁ w₂ : DualSpace a b) :
    weightedInner θ γ z (w₁ - w₂) = weightedInner θ γ z w₁ - weightedInner θ γ z w₂ := by
  rw [weightedInner_symm, weightedInner_sub_left, weightedInner_symm θ γ w₁ z,
    weightedInner_symm θ γ w₂ z]

/-- Weighted inner product expressed as a standard `DualSpace a b` inner product with the rescaled
vector `(θ⁻¹ • z₁, γ⁻¹ • z₂)`. -/
theorem weightedInner_eq_inner {a b : ℝ} (θ γ : ℝ) (z w : DualSpace a b) :
    weightedInner θ γ z w =
      ⟪dualMk (θ⁻¹ • (WithLp.ofLp z).1) (γ⁻¹ • (WithLp.ofLp z).2), w⟫ := by
  rw [WithLp.prod_inner_apply, ofLp_dualMk, real_inner_smul_left, real_inner_smul_left,
    weightedInner_def]

/-- Lower norm-equivalence `(max θ γ)⁻¹ * ‖z‖² ≤ weightedNormSq θ γ z` for `θ, γ > 0`. -/
theorem inv_max_mul_norm_sq_le_weightedNormSq {a b : ℝ} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (z : DualSpace a b) :
    (max θ γ)⁻¹ * ‖z‖ ^ 2 ≤ weightedNormSq θ γ z := by
  have hi1 : (max θ γ)⁻¹ ≤ θ⁻¹ := inv_anti₀ hθ (le_max_left θ γ)
  have hi2 : (max θ γ)⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ (le_max_right θ γ)
  have hnorm : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  rw [weightedNormSq_eq, hnorm, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hi1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hi2 (sq_nonneg _))

/-- Nonnegativity of `weightedNormSq θ γ z` for `0 < θ, γ`. -/
theorem weightedNormSq_nonneg {a b : ℝ} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (z : DualSpace a b) :
    0 ≤ weightedNormSq θ γ z :=
  le_trans (mul_nonneg (inv_nonneg.2 (lt_max_of_lt_left hθ).le) (sq_nonneg _))
    (inv_max_mul_norm_sq_le_weightedNormSq hθ hγ z)

/-- Definiteness: `weightedNormSq θ γ z = 0 ↔ z = 0` for `0 < θ, γ`. -/
theorem weightedNormSq_eq_zero_iff {a b : ℝ} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {z : DualSpace a b} :
    weightedNormSq θ γ z = 0 ↔ z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0, weightedNormSq_eq]⟩
  have hle := inv_max_mul_norm_sq_le_weightedNormSq hθ hγ z
  rw [h0] at hle
  have hmax : 0 < (max θ γ)⁻¹ := inv_pos.2 (lt_max_of_lt_left hθ)
  have hnsq : ‖z‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hmax
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnsq (sq_nonneg _)))

/-- Three-point cosine identity in `weightedInner θ γ`:
`2 * weightedInner θ γ (z' - z) (w - z') = weightedNormSq θ γ (z - w) - weightedNormSq θ γ (z' - w)
- weightedNormSq θ γ (z' - z)`. -/
theorem two_mul_weightedInner_sub_eq {a b : ℝ} (θ γ : ℝ) (z z' w : DualSpace a b) :
    2 * weightedInner θ γ (z' - z) (w - z') =
      weightedNormSq θ γ (z - w) - weightedNormSq θ γ (z' - w) - weightedNormSq θ γ (z' - z) := by
  simp only [weightedNormSq]
  have hzw : z - w = -((z' - z) + (w - z')) := by abel
  have hzw' : z' - w = -(w - z') := by abel
  rw [hzw, hzw']
  simp only [weightedInner_def, WithLp.ofLp_neg, WithLp.ofLp_add, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_add, Prod.snd_add, inner_neg_left, inner_neg_right, neg_neg, inner_add_left,
    inner_add_right, real_inner_comm (WithLp.ofLp (w - z')).1 (WithLp.ofLp (z' - z)).1,
    real_inner_comm (WithLp.ofLp (w - z')).2 (WithLp.ofLp (z' - z)).2]
  ring

/-- Difference of weighted squared distances to `z₁, z₂`:
`weightedNormSq θ γ (w - z₁) - weightedNormSq θ γ (w - z₂) =
  weightedNormSq θ γ z₁ - weightedNormSq θ γ z₂ - 2 * weightedInner θ γ (z₁ - z₂) w`. -/
theorem weightedNormSq_sub_sub_weightedNormSq_sub {a b : ℝ} (θ γ : ℝ) (w z₁ z₂ : DualSpace a b) :
    weightedNormSq θ γ (w - z₁) - weightedNormSq θ γ (w - z₂) =
      weightedNormSq θ γ z₁ - weightedNormSq θ γ z₂ - 2 * weightedInner θ γ (z₁ - z₂) w := by
  simp only [weightedNormSq, weightedInner_def, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    inner_sub_left, inner_sub_right,
    real_inner_comm (WithLp.ofLp w).1 (WithLp.ofLp z₁).1,
    real_inner_comm (WithLp.ofLp w).1 (WithLp.ofLp z₂).1,
    real_inner_comm (WithLp.ofLp w).2 (WithLp.ofLp z₁).2,
    real_inner_comm (WithLp.ofLp w).2 (WithLp.ofLp z₂).2]
  ring

end WeightedMetric

namespace VariationalBaseline

section WeightedConvergence

variable {a b : ℝ} (P : VariationalBaseline a b)

/-- **Weighted three-point inequality for unequal stepsizes**: for any `0 < θ ≤ 1 / L_G`,
`0 < γ ≤ 1 / L_G`, `z : DualSpace a b`, and `w ∈ nonnegCone a b`,
`2 * (G(w) - G(dualAscentStep θ γ z)) ≤ ‖z - w‖²_{θ,γ} - ‖dualAscentStep θ γ z - w‖²_{θ,γ}`. -/
theorem weighted_two_mul_dualFun_sub_step_le {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z : DualSpace a b) {w : DualSpace a b} (hw : w ∈ nonnegCone a b) :
    2 * (P.dualFun w - P.dualFun (P.dualAscentStep θ γ z)) ≤
      weightedNormSq θ γ (z - w) - weightedNormSq θ γ (P.dualAscentStep θ γ z - w) := by
  set z' := P.dualAscentStep θ γ z
  have hconv : P.dualFun w ≤ P.dualFun z + ⟪P.dualGrad z, w - z⟫ :=
    P.dualFun_le_add_inner_dualGrad z w
  have hid := P.dualFun_sub_sub_inner_dualGrad z z'
  have hcurv := P.curvatureBilin_dualSubproblemSol_sub_le z z'
  rw [norm_sub_rev z z'] at hcurv
  have hgrad_split : ⟪P.dualGrad z, w - z⟫ - ⟪P.dualGrad z, z' - z⟫ = ⟪P.dualGrad z, w - z'⟫ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hgap : P.dualFun w - P.dualFun z' ≤
      ⟪P.dualGrad z, w - z'⟫ + P.dualSmoothnessConst / 2 * ‖z' - z‖ ^ 2 := by
    linarith
  rw [mem_nonnegCone_iff] at hw
  set zPre := P.dualAscentPre θ γ z
  have hproj1 : ⟪(WithLp.ofLp zPre).1 - (WithLp.ofLp z').1,
      (WithLp.ofLp w).1 - (WithLp.ofLp z').1⟫ ≤ 0 :=
    inner_sub_coneProjL2_le_zero (WithLp.ofLp zPre).1 hw.1
  have hproj2 : ⟪(WithLp.ofLp zPre).2 - (WithLp.ofLp z').2,
      (WithLp.ofLp w).2 - (WithLp.ofLp z').2⟫ ≤ 0 :=
    inner_sub_coneProjL2_le_zero (WithLp.ofLp zPre).2 hw.2
  have hp1 : (WithLp.ofLp zPre).1 - (WithLp.ofLp z').1 =
      -((WithLp.ofLp (z' - z)).1) + θ • (WithLp.ofLp (P.dualGrad z)).1 := by
    simp only [zPre, P.dualAscentPre_def, P.dualGrad_def, ofLp_dualMk, WithLp.ofLp_sub,
      WithLp.ofLp_toLp, Prod.fst_sub]
    abel
  have hp2 : (WithLp.ofLp zPre).2 - (WithLp.ofLp z').2 =
      -((WithLp.ofLp (z' - z)).2) + γ • (WithLp.ofLp (P.dualGrad z)).2 := by
    simp only [zPre, P.dualAscentPre_def, P.dualGrad_def, ofLp_dualMk, WithLp.ofLp_sub,
      WithLp.ofLp_toLp, Prod.snd_sub]
    abel
  rw [hp1, inner_add_left, inner_neg_left, real_inner_smul_left] at hproj1
  rw [hp2, inner_add_left, inner_neg_left, real_inner_smul_left] at hproj2
  have hg1 : ⟪(WithLp.ofLp (P.dualGrad z)).1, (WithLp.ofLp (w - z')).1⟫ ≤
      θ⁻¹ * ⟪(WithLp.ofLp (z' - z)).1, (WithLp.ofLp (w - z')).1⟫ := by
    rw [le_inv_mul_iff₀ hθ]
    simpa only [WithLp.ofLp_sub, Prod.fst_sub] using (by linarith :
      θ * ⟪(WithLp.ofLp (P.dualGrad z)).1, (WithLp.ofLp w).1 - (WithLp.ofLp z').1⟫ ≤
        ⟪(WithLp.ofLp (z' - z)).1, (WithLp.ofLp w).1 - (WithLp.ofLp z').1⟫)
  have hg2 : ⟪(WithLp.ofLp (P.dualGrad z)).2, (WithLp.ofLp (w - z')).2⟫ ≤
      γ⁻¹ * ⟪(WithLp.ofLp (z' - z)).2, (WithLp.ofLp (w - z')).2⟫ := by
    rw [le_inv_mul_iff₀ hγ]
    simpa only [WithLp.ofLp_sub, Prod.snd_sub] using (by linarith :
      γ * ⟪(WithLp.ofLp (P.dualGrad z)).2, (WithLp.ofLp w).2 - (WithLp.ofLp z').2⟫ ≤
        ⟪(WithLp.ofLp (z' - z)).2, (WithLp.ofLp w).2 - (WithLp.ofLp z').2⟫)
  have hgrad_le : ⟪P.dualGrad z, w - z'⟫ ≤ weightedInner θ γ (z' - z) (w - z') := by
    rw [WithLp.prod_inner_apply, weightedInner_def]
    exact add_le_add hg1 hg2
  have hcos := two_mul_weightedInner_sub_eq θ γ z z' w
  have hmax : max θ γ ≤ 1 / P.dualSmoothnessConst := max_le hθL hγL
  have hL_le : P.dualSmoothnessConst ≤ (max θ γ)⁻¹ :=
    (le_inv_comm₀ P.dualSmoothnessConst_pos (lt_max_of_lt_left hθ)).2
      (by simpa only [one_div] using hmax)
  have hrem : P.dualSmoothnessConst * ‖z' - z‖ ^ 2 ≤ weightedNormSq θ γ (z' - z) :=
    (mul_le_mul_of_nonneg_right hL_le (sq_nonneg _)).trans
      (inv_max_mul_norm_sq_le_weightedNormSq hθ hγ (z' - z))
  linarith

/-- **Weighted Fejér monotonicity for unequal stepsizes**: for `0 < θ, γ ≤ 1 / L_G` and every
`z* ∈ P.dualOptSet`, `weightedNormSq θ γ (z_{k+1} - z*) ≤ weightedNormSq θ γ (z_k - z*)`. -/
theorem weighted_isFejerMonotone_dualAscentSeq {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) {zStar : DualSpace a b} (hz : zStar ∈ P.dualOptSet) (k : ℕ) :
    weightedNormSq θ γ (P.dualAscentSeq θ γ z₀ (k + 1) - zStar) ≤
      weightedNormSq θ γ (P.dualAscentSeq θ γ z₀ k - zStar) := by
  rw [P.mem_dualOptSet_iff] at hz
  rw [dualAscentSeq_succ]
  have h3 := P.weighted_two_mul_dualFun_sub_step_le hθ hγ hθL hγL
    (P.dualAscentSeq θ γ z₀ k) hz.1
  have hgap : P.dualFun (P.dualAscentStep θ γ (P.dualAscentSeq θ γ z₀ k)) ≤ P.dualFun zStar := by
    rw [hz.2]
    exact P.dualFun_le_primalMinimizer (P.dualAscentStep_mem_nonnegCone θ γ _)
  linarith

/-- **Weighted `O(1 / k)` dual comparison rate for unequal stepsizes**: for `0 < θ, γ ≤ 1 / L_G`,
any `w ∈ nonnegCone a b`, and all `1 ≤ k`,
`P.dualFun w - P.dualFun (P.dualAscentSeq θ γ z₀ k) ≤ weightedNormSq θ γ (z₀ - w) / (2 * k)`. -/
theorem weighted_dualFun_sub_dualAscentSeq_le {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) {w : DualSpace a b} (hw : w ∈ nonnegCone a b) {k : ℕ} (hk : 1 ≤ k) :
    P.dualFun w - P.dualFun (P.dualAscentSeq θ γ z₀ k) ≤
        (weightedNormSq θ γ (z₀ - w) - weightedNormSq θ γ (P.dualAscentSeq θ γ z₀ k - w)) /
          (2 * k) ∧
      P.dualFun w - P.dualFun (P.dualAscentSeq θ γ z₀ k) ≤
        weightedNormSq θ γ (z₀ - w) / (2 * k) := by
  have hstep_lt : max θ γ < 2 / P.dualSmoothnessConst := by
    have h1 : max θ γ ≤ 1 / P.dualSmoothnessConst := max_le hθL hγL
    have h2 : 1 / P.dualSmoothnessConst < 2 / P.dualSmoothnessConst :=
      div_lt_div_of_pos_right one_lt_two P.dualSmoothnessConst_pos
    exact h1.trans_lt h2
  have hmono_inc := (P.dualFun_monotone_and_summable_step_sq hθ hγ hstep_lt z₀).1
  have hmono_iter : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j →
      P.dualFun (P.dualAscentSeq θ γ z₀ i) ≤ P.dualFun (P.dualAscentSeq θ γ z₀ j) := by
    intro i j hi hij
    induction hij with
    | refl => exact le_rfl
    | @step m him ih => exact ih.trans (hmono_inc m (hi.trans him))
  have htel : ∀ n : ℕ,
      (∑ j ∈ Finset.range n,
        2 * (P.dualFun w - P.dualFun (P.dualAscentSeq θ γ z₀ (j + 1)))) ≤
        weightedNormSq θ γ (z₀ - w) - weightedNormSq θ γ (P.dualAscentSeq θ γ z₀ n - w) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, dualAscentSeq_succ]
      linarith [P.weighted_two_mul_dualFun_sub_step_le hθ hγ hθL hγL
        (P.dualAscentSeq θ γ z₀ n) hw]
  have hlow : (k : ℝ) * (2 * (P.dualFun w - P.dualFun (P.dualAscentSeq θ γ z₀ k))) ≤
      ∑ j ∈ Finset.range k,
        2 * (P.dualFun w - P.dualFun (P.dualAscentSeq θ γ z₀ (j + 1))) := by
    have hconst : (∑ _j ∈ Finset.range k,
        2 * (P.dualFun w - P.dualFun (P.dualAscentSeq θ γ z₀ k))) =
        (k : ℝ) * (2 * (P.dualFun w - P.dualFun (P.dualAscentSeq θ γ z₀ k))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hconst]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hle := hmono_iter (Nat.le_add_left 1 j) (Nat.succ_le_of_lt (Finset.mem_range.1 hj))
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have hbound1 : P.dualFun w - P.dualFun (P.dualAscentSeq θ γ z₀ k) ≤
      (weightedNormSq θ γ (z₀ - w) - weightedNormSq θ γ (P.dualAscentSeq θ γ z₀ k - w)) /
        (2 * k) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [htel k]
  have hwnn : 0 ≤ weightedNormSq θ γ (P.dualAscentSeq θ γ z₀ k - w) :=
    weightedNormSq_nonneg hθ hγ _
  have hbound2 : P.dualFun w - P.dualFun (P.dualAscentSeq θ γ z₀ k) ≤
      weightedNormSq θ γ (z₀ - w) / (2 * k) :=
    hbound1.trans (div_le_div_of_nonneg_right (sub_le_self _ hwnn) (by positivity))
  exact ⟨hbound1, hbound2⟩

/-- **Unconditional dual objective convergence for unequal stepsizes**: for `0 < θ, γ ≤ 1 / L_G`
and any `z₀ : DualSpace a b`, `G(z_k) → P.primalObj P.primalMinimizer`. -/
theorem tendsto_dualFun_dualAscentSeq_unequal {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) :
    Tendsto (fun k ↦ P.dualFun (P.dualAscentSeq θ γ z₀ k)) atTop
      (𝓝 (P.primalObj P.primalMinimizer)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨-, hsup⟩ := P.strongDuality_dualFun
  have hne : (P.dualFun '' nonnegCone a b).Nonempty := ⟨_, ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩⟩
  have hlt : P.primalObj P.primalMinimizer - ε / 2 < sSup (P.dualFun '' nonnegCone a b) := by
    rw [hsup]
    linarith
  obtain ⟨_, ⟨w, hw, rfl⟩, hw_gt⟩ := exists_lt_of_lt_csSup hne hlt
  obtain ⟨K, hK⟩ := exists_nat_gt (weightedNormSq θ γ (z₀ - w) / ε)
  refine ⟨max 1 K, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 K).trans hk
  have hkK : (K : ℝ) ≤ k := Nat.cast_le.2 ((le_max_right 1 K).trans hk)
  have hupper := P.dualFun_le_primalMinimizer (P.dualAscentSeq_mem_nonnegCone θ γ z₀ hk1)
  have hrate := (P.weighted_dualFun_sub_dualAscentSeq_le hθ hγ hθL hγL z₀ hw hk1).2
  have hk_pos : (0 : ℝ) < k := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  have hdiv : weightedNormSq θ γ (z₀ - w) / (2 * k) < ε / 2 := by
    have hk_gt : weightedNormSq θ γ (z₀ - w) / ε < k := lt_of_lt_of_le hK hkK
    have hmul : weightedNormSq θ γ (z₀ - w) < k * ε := (div_lt_iff₀ hε).1 hk_gt
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith, by linarith⟩

/-- **Weighted Opial weak convergence for unequal stepsizes**: when `P.dualOptSet.Nonempty` and
`0 < θ, γ ≤ 1 / L_G`, `P.dualAscentSeq θ γ z₀` converges weakly in `DualSpace a b` to a unique
dual optimum `z* ∈ P.dualOptSet`. -/
theorem existsUnique_mem_dualOptSet_and_tendsto_weak_unequal {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (hne : P.dualOptSet.Nonempty) (z₀ : DualSpace a b) :
    ∃! zStar : DualSpace a b, zStar ∈ P.dualOptSet ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (DualSpace a b) (P.dualAscentSeq θ γ z₀ k)) atTop
        (𝓝 (toWeakSpace ℝ (DualSpace a b) zStar)) := by
  let x : ℕ → DualSpace a b := P.dualAscentSeq θ γ z₀
  have hlim_w : ∀ z ∈ P.dualOptSet,
      ∃ l : ℝ, Tendsto (fun k ↦ weightedNormSq θ γ (x k - z)) atTop (𝓝 l) := by
    intro z hz
    have hanti : Antitone (fun k ↦ weightedNormSq θ γ (x k - z)) :=
      antitone_nat_of_succ_le fun k ↦
        P.weighted_isFejerMonotone_dualAscentSeq hθ hγ hθL hγL z₀ hz k
    have hbdd : BddBelow (range fun k ↦ weightedNormSq θ γ (x k - z)) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact weightedNormSq_nonneg hθ hγ _⟩
    exact ⟨⨅ k, weightedNormSq θ γ (x k - z), tendsto_atTop_ciInf hanti hbdd⟩
  obtain ⟨z₀Opt, hz₀Opt⟩ := hne
  have hbdd_range : Bornology.IsBounded (range x) := by
    have hmax_pos : 0 < (max θ γ)⁻¹ := inv_pos.2 (lt_max_of_lt_left hθ)
    have hwnn : 0 ≤ weightedNormSq θ γ (z₀ - z₀Opt) := weightedNormSq_nonneg hθ hγ _
    let R : ℝ := Real.sqrt (weightedNormSq θ γ (z₀ - z₀Opt) * max θ γ) + ‖z₀Opt‖
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hanti_mono : Antitone (fun m : ℕ ↦ weightedNormSq θ γ (x m - z₀Opt)) :=
      antitone_nat_of_succ_le fun j ↦
        P.weighted_isFejerMonotone_dualAscentSeq hθ hγ hθL hγL z₀ hz₀Opt j
    have hanti : ∀ m : ℕ, weightedNormSq θ γ (x m - z₀Opt) ≤ weightedNormSq θ γ (z₀ - z₀Opt) :=
      fun m ↦ (hanti_mono (Nat.zero_le m)).trans_eq rfl
    have hle1 : (max θ γ)⁻¹ * ‖x k - z₀Opt‖ ^ 2 ≤ weightedNormSq θ γ (z₀ - z₀Opt) :=
      (inv_max_mul_norm_sq_le_weightedNormSq hθ hγ _).trans (hanti k)
    have hle2 : ‖x k - z₀Opt‖ ^ 2 ≤ weightedNormSq θ γ (z₀ - z₀Opt) * max θ γ := by
      have hmax_nn : 0 ≤ max θ γ := le_trans hθ.le (le_max_left θ γ)
      have hmul := mul_le_mul_of_nonneg_left hle1 hmax_nn
      have hmax_ne : max θ γ ≠ 0 := (lt_max_of_lt_left hθ).ne'
      calc ‖x k - z₀Opt‖ ^ 2 = max θ γ * ((max θ γ)⁻¹ * ‖x k - z₀Opt‖ ^ 2) := by
            field_simp [hmax_ne]
        _ ≤ max θ γ * weightedNormSq θ γ (z₀ - z₀Opt) := hmul
        _ = weightedNormSq θ γ (z₀ - z₀Opt) * max θ γ := by ring
    have hsqrt := Real.sqrt_le_sqrt hle2
    rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have htri : ‖x k‖ ≤ ‖x k - z₀Opt‖ + ‖z₀Opt‖ := by
      calc ‖x k‖ = ‖(x k - z₀Opt) + z₀Opt‖ := by abel_nf
        _ ≤ ‖x k - z₀Opt‖ + ‖z₀Opt‖ := norm_add_le _ _
    dsimp only [R]
    linarith
  have hcl_sub : Optimization.weakSeqClusterSet x ⊆ P.dualOptSet := by
    intro y hy
    rw [← Optimization.weakSeqClusterSet_shift x 1,
      Optimization.mem_weakSeqClusterSet_iff] at hy
    obtain ⟨φ, hφ, hlim⟩ := hy
    have hy_cone : y ∈ nonnegCone a b := by
      have hwsc : TauCeti.IsWeakSeqClosed (nonnegCone a b) :=
        (isClosed_nonnegCone a b).isWeakSeqClosed_of_convex (convex_nonnegCone a b)
      exact (TauCeti.isWeakSeqClosed_iff.1 hwsc)
        (fun k ↦ P.dualAscentSeq_mem_nonnegCone θ γ z₀ (by omega)) hlim
    have hneg_cont : Continuous (-P.dualFun) := P.hasLipschitzGrad_neg_dualFun.continuous
    have hneg_conv : ConvexOn ℝ univ (-P.dualFun) := by
      refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
      have hc := P.concaveOn_dualFun.2 (mem_univ u) (mem_univ v) hs ht hst
      simp only [Pi.neg_apply, smul_eq_mul] at hc ⊢
      linarith
    have htend_obj : Tendsto (fun k ↦ (-P.dualFun) (x (φ k + 1))) atTop
        (𝓝 (-(P.primalObj P.primalMinimizer))) :=
      ((P.tendsto_dualFun_dualAscentSeq_unequal hθ hγ hθL hγL z₀).comp
        (tendsto_add_atTop_nat 1 |>.comp hφ.tendsto_atTop)).neg
    have hlsc := hneg_conv.le_liminf_of_tendsto_toWeakSpace isClosed_univ
      (hneg_cont.lowerSemicontinuous.lowerSemicontinuousOn univ) (mem_univ y)
      (fun k ↦ mem_univ _) hlim htend_obj.isCoboundedUnder_ge
    rw [htend_obj.liminf_eq] at hlsc
    rw [P.mem_dualOptSet_iff]
    refine ⟨hy_cone, le_antisymm (P.dualFun_le_primalMinimizer hy_cone) ?_⟩
    simp only [Pi.neg_apply] at hlsc
    linarith
  have heq_cl : ∀ {z₁ z₂ : DualSpace a b}, z₁ ∈ P.dualOptSet → z₂ ∈ P.dualOptSet →
      z₁ ∈ Optimization.weakSeqClusterSet x → z₂ ∈ Optimization.weakSeqClusterSet x →
      z₁ = z₂ := by
    intro z₁ z₂ hz₁ hz₂ hcl₁ hcl₂
    obtain ⟨φ, hφ, hlim₁⟩ := hcl₁
    obtain ⟨ψ, hψ, hlim₂⟩ := hcl₂
    obtain ⟨l₁, hl₁⟩ := hlim_w z₁ hz₁
    obtain ⟨l₂, hl₂⟩ := hlim_w z₂ hz₂
    have hdiff : Tendsto (fun k ↦ weightedNormSq θ γ (x k - z₁) - weightedNormSq θ γ (x k - z₂))
        atTop (𝓝 (l₁ - l₂)) := hl₁.sub hl₂
    let u : DualSpace a b := dualMk (θ⁻¹ • (WithLp.ofLp (z₁ - z₂)).1)
      (γ⁻¹ • (WithLp.ofLp (z₁ - z₂)).2)
    have hφ_in : Tendsto (fun k ↦ weightedInner θ γ (z₁ - z₂) (x (φ k))) atTop
        (𝓝 (weightedInner θ γ (z₁ - z₂) z₁)) := by
      simpa only [weightedInner_eq_inner θ γ (z₁ - z₂), Function.comp_def, innerSL_apply_apply]
        using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim₁) (innerSL ℝ u)
    have hψ_in : Tendsto (fun k ↦ weightedInner θ γ (z₁ - z₂) (x (ψ k))) atTop
        (𝓝 (weightedInner θ γ (z₁ - z₂) z₂)) := by
      simpa only [weightedInner_eq_inner θ γ (z₁ - z₂), Function.comp_def, innerSL_apply_apply]
        using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim₂) (innerSL ℝ u)
    have heq1 : l₁ - l₂ = weightedNormSq θ γ z₁ - weightedNormSq θ γ z₂ -
        2 * weightedInner θ γ (z₁ - z₂) z₁ :=
      tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦
          (weightedNormSq_sub_sub_weightedNormSq_sub θ γ (x (φ k)) z₁ z₂).symm)
    have heq2 : l₁ - l₂ = weightedNormSq θ γ z₁ - weightedNormSq θ γ z₂ -
        2 * weightedInner θ γ (z₁ - z₂) z₂ :=
      tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦
          (weightedNormSq_sub_sub_weightedNormSq_sub θ γ (x (ψ k)) z₁ z₂).symm)
    have hzero : weightedNormSq θ γ (z₁ - z₂) = 0 := by
      rw [weightedNormSq, weightedInner_sub_right]
      linarith
    exact sub_eq_zero.1 ((weightedNormSq_eq_zero_iff hθ hγ).1 hzero)
  obtain ⟨zStar, φ₀, hφ₀, hlim₀⟩ :=
    Optimization.weakSeqClusterSet_nonempty_of_isBounded hbdd_range
  have hzStar_cl : zStar ∈ Optimization.weakSeqClusterSet x := ⟨φ₀, hφ₀, hlim₀⟩
  have hzStar_mem : zStar ∈ P.dualOptSet := hcl_sub hzStar_cl
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ (DualSpace a b) (x k)) atTop
      (𝓝 (toWeakSpace ℝ (DualSpace a b) zStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    have hbdd_sub : Bornology.IsBounded (range fun k ↦ x (ν (σ k))) :=
      hbdd_range.subset (range_comp_subset_range (fun k ↦ ν (σ k)) x)
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      Optimization.weakSeqClusterSet_nonempty_of_isBounded hbdd_sub
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_cl : z ∈ Optimization.weakSeqClusterSet x := ⟨fun k ↦ ν (σ (τ k)), hψ, hlim_z⟩
    have hz_eq : z = zStar := heq_cl (hcl_sub hz_cl) hzStar_mem hz_cl hzStar_cl
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨zStar, ⟨hzStar_mem, hfull⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
  exact (toWeakSpace ℝ (DualSpace a b)).injective (tendsto_nhds_unique hy hfull)

end WeightedConvergence

end VariationalBaseline

/-! ### Erratum 3 counterexample: unweighted Fejér monotonicity fails for `θ ≠ γ` -/

section Erratum3Counterexample

/-- Concrete `VariationalBaseline 0 1` with `α ≡ 1`, `β ≡ 1`, `f = 0`, homogeneous clamped
boundary data `bc = ((0, 0), (0, 0))`, and `g0 = 0`, used to witness Erratum 3. -/
def erratum3Baseline : VariationalBaseline 0 1 where
  hab := zero_lt_one
  f := 0
  f_nonneg := le_rfl
  α := fun _ ↦ 1
  α₀ := 1
  α₁ := 1
  hα₀ := zero_lt_one
  hα_meas := aestronglyMeasurable_const
  hα_bound := Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩
  β := MeasureTheory.Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)
  β_pos := by
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)] with x hx
    rw [hx]
    norm_num
  bc := ((0, 0), (0, 0))
  g0 := 0
  g0_trace := by rw [map_zero]; rfl
  g0_nonneg := by rw [map_zero]
  g0_le_f := by rw [map_zero]

private lemma erratum3_primalMinimizer_eq_zero :
    erratum3Baseline.primalMinimizer = 0 := by
  have hmin0 : IsMinOn erratum3Baseline.primalObj erratum3Baseline.feasibleSet 0 := by
    intro g hg
    change erratum3Baseline.primalObj 0 ≤ erratum3Baseline.primalObj g
    have hc0 : erratum3Baseline.curvatureBilin 0 0 = 0 := by
      simpa using erratum3Baseline.curvatureBilin_smul_left 0 0 0
    have h0 : erratum3Baseline.primalObj 0 = 0 := by
      rw [VariationalBaseline.primalObj_def, hc0, map_zero, inner_zero_right, sub_zero]
    have hf0 : erratum3Baseline.f = 0 := rfl
    have hval0 : h2ValL 0 1 g = 0 := le_antisymm (hg.2.2.trans_eq hf0) hg.2.1
    rw [h0, VariationalBaseline.primalObj_def, hval0, inner_zero_right, sub_zero]
    exact erratum3Baseline.curvatureBilin_nonneg g
  exact (erratum3Baseline.existsUnique_primalMinimizer.unique
    ⟨erratum3Baseline.primalMinimizer_mem_feasibleSet, erratum3Baseline.isMinOn_primalMinimizer⟩
    ⟨⟨by rw [mem_clampedSet_iff, map_zero]; rfl, by rw [map_zero],
      by rw [map_zero]; exact le_rfl⟩, hmin0⟩)

private lemma erratum3_dualSubproblemSol_zStar :
    let l1 : L2Interval 0 1 := MeasureTheory.Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)
    erratum3Baseline.dualSubproblemSol (dualMk l1 0) = 0 := by
  intro l1
  have htilt : erratum3Baseline.dualTilt (dualMk l1 0) = 0 := by
    rw [VariationalBaseline.dualTilt_def, ofLp_dualMk]
    have hβ : erratum3Baseline.β = l1 := rfl
    rw [hβ, sub_self, add_zero]
  rw [VariationalBaseline.dualSubproblemSol_def, htilt]
  refine (erratum3Baseline.eq_clampedQuadraticMin_of_euler 0
    (by rw [mem_clampedSet_iff, map_zero]; rfl) fun v _ ↦ ?_).symm
  have hc0 : erratum3Baseline.curvatureBilin 0 v = 0 := by
    simpa using erratum3Baseline.curvatureBilin_smul_left 0 0 v
  rw [hc0, mul_zero, inner_zero_left]

private lemma erratum3_dualSubproblemSol_z0_ae :
    let l2 : L2Interval 0 1 := MeasureTheory.Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (2 : ℝ)
    (h2ValL 0 1 (erratum3Baseline.dualSubproblemSol (dualMk l2 l2)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x ^ 2 * (1 - x) ^ 2 / 48 := by
  intro l2
  have htilt : erratum3Baseline.dualTilt (dualMk l2 l2) =
      MeasureTheory.Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ) := by
    rw [VariationalBaseline.dualTilt_def, ofLp_dualMk, sub_add_cancel]
    rfl
  rw [VariationalBaseline.dualSubproblemSol_def, htilt]
  let g : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2 / 48
  let g1 : ℝ → ℝ := fun x ↦ (4 * x ^ 3 - 6 * x ^ 2 + 2 * x) / 48
  let g2 : ℝ → ℝ := fun x ↦ (12 * x ^ 2 - 12 * x + 2) / 48
  let q1 : ℝ → ℝ := fun x ↦ x - 1 / 2
  have hsol : IsDivergenceEulerPoissonOn 0 1 erratum3Baseline.α (fun _ ↦ 1) erratum3Baseline.bc
      g g1 g2 q1 :=
    { hg0 := fun x _ ↦ by
        have hd0 : HasDerivAt (fun t : ℝ ↦ (t ^ 4 - 2 * t ^ 3 + t ^ 2) / 48) (g1 x) x :=
          (((((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
            (hasDerivAt_pow 2 x)).div_const 48).congr_deriv (by dsimp only [g1]; ring))
        exact (hd0.congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by dsimp only [g]; ring)).hasDerivWithinAt
      hg1 := fun x _ ↦ by
        have hd := ((((hasDerivAt_pow 3 x).const_mul 4).sub
          ((hasDerivAt_pow 2 x).const_mul 6)).add ((hasDerivAt_id x).const_mul 2)).div_const 48
        exact (hd.congr_deriv (by dsimp only [g2]; ring)).hasDerivWithinAt
      hq0 := fun x _ ↦ by
        have hd : HasDerivAt (fun t ↦ 2 * erratum3Baseline.α t * g2 t) (q1 x) x := by
          have hfn : (fun t ↦ 2 * erratum3Baseline.α t * g2 t) =
              fun t ↦ (24 * t ^ 2 - 24 * t + 4) / 48 := by
            ext t; simp [erratum3Baseline, g2]; ring
          rw [hfn]
          have hd0 := ((((hasDerivAt_pow 2 x).const_mul 24).sub
            ((hasDerivAt_id x).const_mul 24)).add (hasDerivAt_const x (4 : ℝ))).div_const 48
          exact hd0.congr_deriv (by dsimp only [q1]; ring)
        exact hd.hasDerivWithinAt
      hq1 := fun x _ ↦ by
        simpa [q1] using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).hasDerivWithinAt
          (s := Icc (0 : ℝ) 1)
      hga := by simp [g, erratum3Baseline]
      hgb := by simp [g, erratum3Baseline]
      hg1a := by norm_num [g1, erratum3Baseline]
      hg1b := by norm_num [g1, erratum3Baseline] }
  obtain ⟨g_sob, heq, hval, -, -, -, -⟩ := weak_euler_of_classical_eulerPoisson erratum3Baseline
    (MeasureTheory.Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ))
    continuousOn_const (fun _ _ ↦ zero_lt_one) continuousOn_const
    (Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)) hsol
  rw [← heq]
  exact hval

/-- **Erratum 3 counterexample (`main.tex:409–518`, `(\ref{decreasing})`)**: for admissible unequal
stepsizes `0 < γ = 1 / 4 < θ = 1 < 1 / L_G = π⁴`, the unweighted `L²` distance from the optimal
dual multiplier `z* = (1, 0)` strictly **increases** after one Algorithm 1 iteration from
`z₀ = (2, 2)`. -/
theorem unequal_stepsize_unweighted_fejer_counterexample :
    let P := erratum3Baseline
    let l1 : L2Interval 0 1 := MeasureTheory.Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)
    let l2 : L2Interval 0 1 := MeasureTheory.Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (2 : ℝ)
    let zStar : DualSpace 0 1 := dualMk l1 0
    let z0 : DualSpace 0 1 := dualMk l2 l2
    let θ : ℝ := 1
    let γ : ℝ := 1 / 4
    0 < γ ∧ γ < θ ∧ θ < 1 / P.dualSmoothnessConst ∧
      zStar ∈ P.dualOptSet ∧ z0 ∈ nonnegCone 0 1 ∧
      ‖z0 - zStar‖ ^ 2 < ‖P.dualAscentStep θ γ z0 - zStar‖ ^ 2 ∧
      dist z0 zStar < dist (P.dualAscentStep θ γ z0) zStar := by
  intro P l1 l2 zStar z0 θ γ
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi4 : (1 : ℝ) < Real.pi ^ 4 := by nlinarith
  have hL : P.dualSmoothnessConst = Real.pi ^ (-4 : ℤ) := by
    rw [VariationalBaseline.dualSmoothnessConst_def]
    have hα0 : P.α₀ = 1 := rfl
    rw [hα0]
    norm_num [zpow_neg]
  have hθ_lt : θ < 1 / P.dualSmoothnessConst := by
    rw [hL, one_div, zpow_neg, inv_inv]
    exact hpi4
  have hzStar_cone : zStar ∈ nonnegCone 0 1 := by
    rw [mem_nonnegCone_iff, ofLp_dualMk]
    refine ⟨?_, le_rfl⟩
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)] with x hx
    rw [hx]
    norm_num
  have hzStar_opt : zStar ∈ P.dualOptSet := by
    rw [VariationalBaseline.mem_dualOptSet_iff]
    refine ⟨hzStar_cone, ?_⟩
    rw [erratum3_primalMinimizer_eq_zero, VariationalBaseline.dualFun_def,
      erratum3_dualSubproblemSol_zStar, VariationalBaseline.lagrangian_def]
    have hf0 : P.f = 0 := rfl
    rw [hf0]
    simp only [map_zero, sub_zero, inner_zero_right, add_zero]
  have hz0_cone : z0 ∈ nonnegCone 0 1 := by
    rw [mem_nonnegCone_iff, ofLp_dualMk]
    have hl2 : 0 ≤ l2 := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (2 : ℝ)] with x hx
      rw [hx]
      norm_num
    exact ⟨hl2, hl2⟩
  set φ : L2Interval 0 1 := h2ValL 0 1 (P.dualSubproblemSol z0)
  have hφ_ae : (φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ x ^ 2 * (1 - x) ^ 2 / 48 :=
    erratum3_dualSubproblemSol_z0_ae
  have hpre1_nn : 0 ≤ l2 + θ • (φ - 0) := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_add l2 (θ • (φ - 0)), Lp.coeFn_smul θ (φ - 0),
      Lp.coeFn_sub φ 0, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (2 : ℝ), hφ_ae,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 h4 h5 hφx hxI
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, Pi.zero_apply,
      h5, Function.const_apply, hφx]
    have hnonneg : 0 ≤ x ^ 2 * (1 - x) ^ 2 / 48 := by positivity
    dsimp only [θ]
    linarith
  have hpre2_nn : 0 ≤ l2 + γ • (-φ) := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_add l2 (γ • (-φ)), Lp.coeFn_smul γ (-φ), Lp.coeFn_neg φ,
      Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (2 : ℝ), hφ_ae,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 h4 hφx hxI
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.neg_apply, h4,
      Function.const_apply, hφx]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hxI.1, hxI.2]
    have h1x2 : (1 - x) ^ 2 ≤ 1 := by nlinarith [hxI.1, hxI.2]
    have hle1 : x ^ 2 * (1 - x) ^ 2 / 48 ≤ 1 := by nlinarith
    simp only [Pi.zero_apply]
    dsimp only [γ]
    linarith
  have hz1_eq : P.dualAscentStep θ γ z0 = dualMk (l2 + φ) (l2 - (1 / 4 : ℝ) • φ) := by
    rw [VariationalBaseline.dualAscentStep_def, VariationalBaseline.dualAscentPre_def,
      ofLp_dualMk, coneProj_def, ofLp_dualMk]
    have hf0 : P.f = 0 := rfl
    rw [hf0]
    have h1 : coneProjL2 (l2 + θ • (φ - 0)) = l2 + φ := by
      rw [coneProjL2_eq_self hpre1_nn, sub_zero, one_smul]
    have h2 : coneProjL2 (l2 + γ • (-φ)) = l2 - (1 / 4 : ℝ) • φ := by
      rw [coneProjL2_eq_self hpre2_nn, smul_neg, ← sub_eq_add_neg]
    rw [h1, h2]
  have hl2_sub_l1 : l2 - l1 = l1 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub l2 l1,
      Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (2 : ℝ),
      Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)] with x hx h2 h1
    rw [hx, Pi.sub_apply, h2, h1]
    norm_num
  have hl2_eq : l2 = (2 : ℝ) • l1 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (2 : ℝ) l1,
      Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (2 : ℝ),
      Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)] with x hx h2 h1
    rw [hx, Pi.smul_apply, smul_eq_mul, h2, h1]
    norm_num
  have hnorm0 : ‖z0 - zStar‖ ^ 2 = ‖l1‖ ^ 2 + ‖l2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [z0, zStar, WithLp.ofLp_sub, ofLp_dualMk, Prod.fst_sub, Prod.snd_sub,
      hl2_sub_l1, sub_zero, real_inner_self_eq_norm_sq]
  have hnorm1 : ‖P.dualAscentStep θ γ z0 - zStar‖ ^ 2 =
      ‖l1 + φ‖ ^ 2 + ‖l2 - (1 / 4 : ℝ) • φ‖ ^ 2 := by
    rw [hz1_eq, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    have hf : l2 + φ - l1 = l1 + φ := by rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
      hl2_sub_l1]
    simp only [zStar, WithLp.ofLp_sub, ofLp_dualMk, Prod.fst_sub, Prod.snd_sub, hf, sub_zero,
      real_inner_self_eq_norm_sq]
  have hdiff_eq : ‖P.dualAscentStep θ γ z0 - zStar‖ ^ 2 - ‖z0 - zStar‖ ^ 2 =
      ⟪l1, φ⟫ + (17 / 16 : ℝ) * ‖φ‖ ^ 2 := by
    rw [hnorm1, hnorm0, norm_add_sq_real, norm_sub_sq_real, hl2_eq, real_inner_smul_left,
      real_inner_smul_right]
    simp only [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
    ring
  have hinner_pos : 0 < ⟪l1, φ⟫ := by
    rw [L2.inner_def]
    have hint_pos : 0 < ∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x) ^ 2 / 48 := by
      have hcont : Continuous (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2 / 48) := by fun_prop
      exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
        (fun t _ ↦ by positivity) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    have heq_int : ∫ x in Ioo (0 : ℝ) 1, ⟪l1 x, φ x⟫ =
        ∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x) ^ 2 / 48 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ), hφ_ae] with
        x hx1 hxφ
      rw [RCLike.inner_apply, conj_trivial, hx1, Function.const_apply, hxφ, mul_one]
    linarith
  have hsq_lt : ‖z0 - zStar‖ ^ 2 < ‖P.dualAscentStep θ γ z0 - zStar‖ ^ 2 := by
    have hnn : 0 ≤ (17 / 16 : ℝ) * ‖φ‖ ^ 2 := by positivity
    linarith
  have hdist_lt : dist z0 zStar < dist (P.dualAscentStep θ γ z0) zStar := by
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (z0 - zStar), norm_nonneg (P.dualAscentStep θ γ z0 - zStar)]
  exact ⟨by norm_num, by norm_num, hθ_lt, hzStar_opt, hz0_cone, hsq_lt, hdist_lt⟩

end Erratum3Counterexample

end Papers.arxiv_2601_01343
