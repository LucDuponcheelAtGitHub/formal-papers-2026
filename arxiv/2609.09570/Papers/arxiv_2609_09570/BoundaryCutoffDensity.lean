/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Piersanti, "On the feasible set of a
   membrane shell under confinement. Smooth inactive admissible displacements are dense",
   arXiv:2609.09570v1, https://arxiv.org/abs/2609.09570v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09570.DomainLayerPoincare
public import Papers.arxiv_2609_09570.ProblemSetup

import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Boundary Cutoff Approximation and Density of Compact-Support Admissible Displacements

Formalizes Part `(v)` of Paolo Piersanti's *On the feasible set of a membrane shell under
confinement. Smooth inactive admissible displacements are dense* (`arXiv:2609.09570v2`), proving
that $\bm{U}_M^{(2)}(\omega)$ is dense in $\bm{U}_M^{(1)}(\omega)$ with respect to the
$H^1(\omega) \times H^1(\omega) \times L^2(\omega)$ norm:

1. **Piecewise affine ramp and boundary layer cutoff**: `cutoffRamp`, `layerCutoff`, Lipschitz
   estimates (`lipschitzWith_cutoffRamp`, `lipschitzWith_layerCutoff`), interior flatness and
   Fermat extrema gradient vanishing (`gradient_layerCutoff_eq_zero_of_notMem_boundaryStrip`), and
   global gradient norm bound (`norm_gradient_layerCutoff_le`).
2. **Lipschitz cutoff multiplication in $H^1_0(\omega)$ and $L^2(\omega)$**: `cutoffSupport`,
   `lipschitzCutoffMulW1p0` (via the Lipschitz Leibniz rule, Rademacher's theorem, and compact
   interior support), `cutoffMulLp`, and the bundled displacement approximation `cutoffApprox`.
3. **Confinement preservation and compact support**: `cutoffApprox_mem_compactSupportAdmissibleSet`.
4. **Dominated convergence and Part `(v)`**: `tendsto_setIntegral_boundaryStrip_zero`, $L^2$ and
   $H^1_0$ norm convergence via the boundary-layer Poincaré inequality, and the density theorems
   `exists_tendsto_compactSupportAdmissibleSet_of_mem_strictlyPositiveSet` and
   `strictlyPositiveSet_subset_closure_compactSupportAdmissibleSet`.

## Main declarations

- `Papers.arxiv_2609_09570.cutoffRamp`, `Papers.arxiv_2609_09570.lipschitzWith_cutoffRamp`.
- `Papers.arxiv_2609_09570.layerCutoff`, `Papers.arxiv_2609_09570.lipschitzWith_layerCutoff`,
  `Papers.arxiv_2609_09570.layerCutoff_eq_one_of_notMem_boundaryStrip`,
  `Papers.arxiv_2609_09570.layerCutoff_eq_zero_of_mem_halfStrip`,
  `Papers.arxiv_2609_09570.gradient_layerCutoff_eq_zero_of_notMem_boundaryStrip`,
  `Papers.arxiv_2609_09570.norm_gradient_layerCutoff_le`.
- `Papers.arxiv_2609_09570.cutoffSupport`, `Papers.arxiv_2609_09570.isCompact_cutoffSupport`,
  `Papers.arxiv_2609_09570.cutoffSupport_subset`.
- `Papers.arxiv_2609_09570.lipschitzCutoffMulW1p0`,
  `Papers.arxiv_2609_09570.value_lipschitzCutoffMulW1p0_ae`,
  `Papers.arxiv_2609_09570.gradient_lipschitzCutoffMulW1p0_ae`,
  `Papers.arxiv_2609_09570.lipschitzCutoffMulW1p0_vanish_ae`.
- `Papers.arxiv_2609_09570.cutoffMulLp`, `Papers.arxiv_2609_09570.cutoffMulLp_ae`,
  `Papers.arxiv_2609_09570.cutoffApprox`, `Papers.arxiv_2609_09570.dispValueLp_cutoffApprox_ae`.
- `Papers.arxiv_2609_09570.cutoffApprox_mem_compactSupportAdmissibleSet`.
- `Papers.arxiv_2609_09570.tendsto_setIntegral_boundaryStrip_zero`,
  `Papers.arxiv_2609_09570.exists_tendsto_compactSupportAdmissibleSet_of_mem_strictlyPositiveSet`,
  `Papers.arxiv_2609_09570.strictlyPositiveSet_subset_closure_compactSupportAdmissibleSet`.

## Source correspondence

Corresponds to Part `(v)`, cutoff properties, membership, and $L^2$ convergence
(lines 216--302 of `paper.tex`, `arXiv:2609.09570v2`).
-/

public section

open Filter MeasureTheory Metric Set TauCeti
open scoped Gradient InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2609_09570

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Piecewise affine ramp and boundary layer cutoff -/

section LayerCutoff

/-- Piecewise affine transition ramp `ψ(t) = min 1 (max 0 (2 * t - 1))`, vanishing for
`t ≤ 1 / 2` and equal to `1` for `t ≥ 1`. -/
@[expose] def cutoffRamp (t : ℝ) : ℝ := min 1 (max 0 (2 * t - 1))

theorem cutoffRamp_def (t : ℝ) : cutoffRamp t = min 1 (max 0 (2 * t - 1)) := rfl

theorem cutoffRamp_nonneg (t : ℝ) : 0 ≤ cutoffRamp t :=
  le_min zero_le_one (le_max_left 0 (2 * t - 1))

theorem cutoffRamp_le_one (t : ℝ) : cutoffRamp t ≤ 1 :=
  min_le_left 1 (max 0 (2 * t - 1))

theorem cutoffRamp_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : cutoffRamp t = 0 := by
  have hmax : max 0 (2 * t - 1) = 0 := max_eq_left (by linarith)
  rw [cutoffRamp_def, hmax, min_eq_right zero_le_one]

theorem cutoffRamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : cutoffRamp t = 1 := by
  have hmax : max 0 (2 * t - 1) = 2 * t - 1 := max_eq_right (by linarith)
  rw [cutoffRamp_def, hmax, min_eq_left (by linarith)]

private lemma min_one_max_zero_sub_le (u v : ℝ) :
    min 1 (max 0 u) - min 1 (max 0 v) ≤ max 0 (u - v) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- The piecewise affine ramp `cutoffRamp` is `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_cutoffRamp : LipschitzWith 2 cutoffRamp := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · calc cutoffRamp x - cutoffRamp y
        ≤ max 0 ((2 * x - 1) - (2 * y - 1)) := min_one_max_zero_sub_le _ _
      _ ≤ 2 * |x - y| := max_le (by positivity) (by linarith [le_abs_self (x - y)])
  · calc cutoffRamp y - cutoffRamp x
        ≤ max 0 ((2 * y - 1) - (2 * x - 1)) := min_one_max_zero_sub_le _ _
      _ ≤ 2 * |x - y| := max_le (by positivity) (by linarith [neg_le_abs (x - y)])

/-- Boundary layer cutoff `ξ_k(y) = cutoffRamp ((k + 1) * dist(y, ∂ω))` for `k : ℕ` on an open
subset `ω ⊆ ℝ²`. -/
@[expose] def layerCutoff (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) (y : ℝ²) : ℝ :=
  cutoffRamp (((k : ℝ) + 1) * Metric.infDist y (frontier (ω : Set ℝ²)))

theorem layerCutoff_def (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) (y : ℝ²) :
    layerCutoff ω k y =
      cutoffRamp (((k : ℝ) + 1) * Metric.infDist y (frontier (ω : Set ℝ²))) := rfl

theorem layerCutoff_nonneg (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) (y : ℝ²) :
    0 ≤ layerCutoff ω k y := cutoffRamp_nonneg _

theorem layerCutoff_le_one (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) (y : ℝ²) :
    layerCutoff ω k y ≤ 1 := cutoffRamp_le_one _

theorem abs_layerCutoff_le_one (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) (y : ℝ²) :
    |layerCutoff ω k y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [layerCutoff_nonneg ω k y], layerCutoff_le_one ω k y⟩

/-- Outside the boundary strip of width `(k + 1)⁻¹`, `layerCutoff ω k` equals `1`. -/
theorem layerCutoff_eq_one_of_notMem_boundaryStrip {ω : TopologicalSpace.Opens ℝ²} {k : ℕ}
    {y : ℝ²} (hy : y ∈ (ω : Set ℝ²))
    (hstrip : y ∉ boundaryStrip ω (((k : ℝ) + 1)⁻¹)) :
    layerCutoff ω k y = 1 := by
  have hd : ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist y (frontier (ω : Set ℝ²)) := by
    by_contra hlt
    exact hstrip ((mem_boundaryStrip ω _ y).mpr ⟨hy, not_le.mp hlt⟩)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul : 1 ≤ ((k : ℝ) + 1) * Metric.infDist y (frontier (ω : Set ℝ²)) := by
    calc (1 : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ := (mul_inv_cancel₀ hk.ne').symm
      _ ≤ ((k : ℝ) + 1) * Metric.infDist y (frontier (ω : Set ℝ²)) :=
        mul_le_mul_of_nonneg_left hd hk.le
  exact cutoffRamp_of_one_le hmul

/-- Within distance `(2 * (k + 1))⁻¹` of `frontier ω`, `layerCutoff ω k` vanishes. -/
theorem layerCutoff_eq_zero_of_mem_halfStrip {ω : TopologicalSpace.Opens ℝ²} {k : ℕ} {y : ℝ²}
    (hdist : Metric.infDist y (frontier (ω : Set ℝ²)) ≤ (2 * ((k : ℝ) + 1))⁻¹) :
    layerCutoff ω k y = 0 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul : ((k : ℝ) + 1) * Metric.infDist y (frontier (ω : Set ℝ²)) ≤ 1 / 2 := by
    calc ((k : ℝ) + 1) * Metric.infDist y (frontier (ω : Set ℝ²))
        ≤ ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1))⁻¹ := mul_le_mul_of_nonneg_left hdist hk.le
      _ = 1 / 2 := by field_simp [hk.ne']
  exact cutoffRamp_of_le_half hmul

/-- `layerCutoff ω k` is globally Lipschitz with Lipschitz constant `2 * (k + 1)`. -/
theorem lipschitzWith_layerCutoff (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) :
    LipschitzWith ⟨2 * ((k : ℝ) + 1), by positivity⟩ (layerCutoff ω k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have h1 := lipschitzWith_cutoffRamp.dist_le_mul
    (((k : ℝ) + 1) * Metric.infDist x (frontier (ω : Set ℝ²)))
    (((k : ℝ) + 1) * Metric.infDist y (frontier (ω : Set ℝ²)))
  have h2 := (Metric.lipschitz_infDist_pt (frontier (ω : Set ℝ²))).dist_le_mul x y
  simp only [NNReal.coe_ofNat, NNReal.coe_one, one_mul] at h1 h2
  calc dist (layerCutoff ω k x) (layerCutoff ω k y)
      ≤ 2 * dist (((k : ℝ) + 1) * Metric.infDist x (frontier (ω : Set ℝ²)))
          (((k : ℝ) + 1) * Metric.infDist y (frontier (ω : Set ℝ²))) := h1
    _ = 2 * (((k : ℝ) + 1) * dist (Metric.infDist x (frontier (ω : Set ℝ²)))
          (Metric.infDist y (frontier (ω : Set ℝ²)))) := by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hk]
    _ ≤ 2 * (((k : ℝ) + 1) * dist x y) := by gcongr
    _ = (⟨2 * ((k : ℝ) + 1), by positivity⟩ : ℝ≥0) * dist x y := by simp; ring

/-- Outside `boundaryStrip ω ((k + 1)⁻¹)`, the gradient of `layerCutoff ω k` vanishes at every
point `y ∈ ω` by Fermat's extremum theorem, since `layerCutoff ω k` attains its global maximum `1`
there. -/
theorem gradient_layerCutoff_eq_zero_of_notMem_boundaryStrip {ω : TopologicalSpace.Opens ℝ²}
    {k : ℕ} {y : ℝ²} (hy : y ∈ (ω : Set ℝ²))
    (hstrip : y ∉ boundaryStrip ω (((k : ℝ) + 1)⁻¹)) :
    _root_.gradient (layerCutoff ω k) y = 0 := by
  have hmax : IsLocalMax (layerCutoff ω k) y := Filter.Eventually.of_forall fun z ↦
    (layerCutoff_le_one ω k z).trans_eq (layerCutoff_eq_one_of_notMem_boundaryStrip hy hstrip).symm
  rw [_root_.gradient, hmax.fderiv_eq_zero, map_zero]

/-- Everywhere on `ℝ²`, `‖∇ (layerCutoff ω k) y‖ ≤ 2 * (k + 1)`. -/
theorem norm_gradient_layerCutoff_le (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) (y : ℝ²) :
    ‖_root_.gradient (layerCutoff ω k) y‖ ≤ 2 * ((k : ℝ) + 1) := by
  rw [_root_.gradient, (InnerProductSpace.toDual ℝ ℝ²).symm.norm_map]
  exact (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_layerCutoff ω k)).trans_eq rfl

private lemma layerCutoff_sub_one_sq_le_one (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) (y : ℝ²) :
    (layerCutoff ω k y - 1) ^ 2 ≤ 1 := by
  have h0 := layerCutoff_nonneg ω k y
  have h1 := layerCutoff_le_one ω k y
  nlinarith

private lemma measurable_gradient_layerCutoff (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) :
    Measurable (_root_.gradient (layerCutoff ω k)) :=
  (InnerProductSpace.toDual ℝ ℝ²).symm.continuous.measurable.comp (measurable_fderiv ℝ _)

end LayerCutoff

/-! ### 2. Compact interior support and Lipschitz cutoff product in `H¹₀(ω) × H¹₀(ω) × L²(ω)` -/

section CutoffProduct

/-- Compact interior support set `K_k := {y ∈ closure ω | (2 * (k + 1))⁻¹ ≤ dist(y, ∂ω)}` on
which `layerCutoff ω k` can be nonzero. -/
@[expose] def cutoffSupport (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) : Set ℝ² :=
  {y ∈ closure (ω : Set ℝ²) | (2 * ((k : ℝ) + 1))⁻¹ ≤ Metric.infDist y (frontier (ω : Set ℝ²))}

theorem cutoffSupport_def (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) :
    cutoffSupport ω k =
      {y ∈ closure (ω : Set ℝ²) |
        (2 * ((k : ℝ) + 1))⁻¹ ≤ Metric.infDist y (frontier (ω : Set ℝ²))} := rfl

/-- For bounded `ω`, `cutoffSupport ω k` is compact. -/
theorem isCompact_cutoffSupport {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (k : ℕ) :
    IsCompact (cutoffSupport ω k) :=
  hω.isCompact_closure.inter_right
    (isClosed_le continuous_const (Metric.continuous_infDist_pt (frontier (ω : Set ℝ²))))

/-- `cutoffSupport ω k` is contained in `ω`. -/
theorem cutoffSupport_subset (ω : TopologicalSpace.Opens ℝ²) (k : ℕ) :
    cutoffSupport ω k ⊆ (ω : Set ℝ²) := by
  intro y ⟨hycl, hdist⟩
  by_contra hyω
  have hyfr : y ∈ frontier (ω : Set ℝ²) := by
    rw [frontier, ω.isOpen.interior_eq]
    exact ⟨hycl, hyω⟩
  have hzero : Metric.infDist y (frontier (ω : Set ℝ²)) = 0 := Metric.infDist_zero_of_mem hyfr
  have hpos : (0 : ℝ) < (2 * ((k : ℝ) + 1))⁻¹ := by positivity
  linarith

private lemma layerCutoff_eq_zero_of_notMem_cutoffSupport {ω : TopologicalSpace.Opens ℝ²} {k : ℕ}
    {y : ℝ²} (hyω : y ∈ (ω : Set ℝ²)) (hyK : y ∉ cutoffSupport ω k) :
    layerCutoff ω k y = 0 := by
  have hd : Metric.infDist y (frontier (ω : Set ℝ²)) ≤ (2 * ((k : ℝ) + 1))⁻¹ := by
    by_contra hlt
    exact hyK ⟨subset_closure hyω, (not_le.mp hlt).le⟩
  exact layerCutoff_eq_zero_of_mem_halfStrip hd

private lemma hasWeakFDerivOn_layerCutoff_mul (ω : TopologicalSpace.Opens ℝ²)
    (u : W1p0 volume ω 2) (k : ℕ) :
    HasWeakFDerivOn volume ω
      (fun y ↦ layerCutoff ω k y * W1p.value (u : W1p volume ω 2) y)
      (fun y ↦ innerSL ℝ (layerCutoff ω k y • W1p.gradient (u : W1p volume ω 2) y +
        W1p.value (u : W1p volume ω 2) y • _root_.gradient (layerCutoff ω k) y)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  have hline := ((W1p.hasWeakFDerivOn (u : W1p volume ω 2)).hasWeakLineDerivOn v).lipschitzWith_smul
    (lipschitzWith_layerCutoff ω k)
  have hrad : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), DifferentiableAt ℝ (layerCutoff ω k) y :=
    ae_restrict_of_ae (lipschitzWith_layerCutoff ω k).ae_differentiableAt
  refine (hline.congr_ae (ae_of_all _ fun y ↦ smul_eq_mul _ _)).congr_ae_deriv ?_
  filter_upwards [hrad] with y hy
  have hfd : lineDeriv ℝ (layerCutoff ω k) y v = ⟪_root_.gradient (layerCutoff ω k) y, v⟫_ℝ := by
    rw [hy.lineDeriv_eq_fderiv, ← toDual_gradient (𝕜 := ℝ)]
    rfl
  simp only [hfd, innerSL_apply_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]
  ring

private lemma memLp_layerCutoff_mul_value (ω : TopologicalSpace.Opens ℝ²) (k : ℕ)
    (v : Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) :
    MemLp (fun y ↦ layerCutoff ω k y * v y) 2 (volume.restrict (ω : Set ℝ²)) := by
  have hm : AEStronglyMeasurable (fun y ↦ layerCutoff ω k y * v y) (volume.restrict (ω : Set ℝ²)) :=
    (lipschitzWith_layerCutoff ω k).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
  refine ((Lp.memLp v).norm.const_mul 1).mono' hm (Eventually.of_forall fun y ↦ ?_)
  calc ‖layerCutoff ω k y * v y‖
      = |layerCutoff ω k y| * ‖v y‖ := by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    _ ≤ 1 * ‖v y‖ := mul_le_mul_of_nonneg_right (abs_layerCutoff_le_one ω k y) (norm_nonneg _)

private lemma memLp_layerCutoff_mul_gradient (ω : TopologicalSpace.Opens ℝ²)
    (u : W1p0 volume ω 2) (k : ℕ) :
    MemLp (fun y ↦ innerSL ℝ (layerCutoff ω k y • W1p.gradient (u : W1p volume ω 2) y +
        W1p.value (u : W1p volume ω 2) y • _root_.gradient (layerCutoff ω k) y))
      2 (volume.restrict (ω : Set ℝ²)) := by
  have hvec : MemLp (fun y ↦ layerCutoff ω k y • W1p.gradient (u : W1p volume ω 2) y +
      W1p.value (u : W1p volume ω 2) y • _root_.gradient (layerCutoff ω k) y)
      2 (volume.restrict (ω : Set ℝ²)) := by
    refine MemLp.add ?_ ?_
    · refine ((Lp.memLp (W1p.gradient (u : W1p volume ω 2))).norm.const_mul 1).mono'
        ((lipschitzWith_layerCutoff ω k).continuous.aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable (W1p.gradient (u : W1p volume ω 2))))
        (Eventually.of_forall fun y ↦ ?_)
      calc ‖layerCutoff ω k y • W1p.gradient (u : W1p volume ω 2) y‖
          = |layerCutoff ω k y| * ‖W1p.gradient (u : W1p volume ω 2) y‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖W1p.gradient (u : W1p volume ω 2) y‖ :=
          mul_le_mul_of_nonneg_right (abs_layerCutoff_le_one ω k y) (norm_nonneg _)
    · refine ((Lp.memLp (W1p.value (u : W1p volume ω 2))).norm.const_mul
          (2 * ((k : ℝ) + 1))).mono'
        ((Lp.aestronglyMeasurable (W1p.value (u : W1p volume ω 2))).smul
          (measurable_gradient_layerCutoff ω k).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      calc ‖W1p.value (u : W1p volume ω 2) y • _root_.gradient (layerCutoff ω k) y‖
          = ‖W1p.value (u : W1p volume ω 2) y‖ * ‖_root_.gradient (layerCutoff ω k) y‖ :=
            norm_smul _ _
        _ ≤ ‖W1p.value (u : W1p volume ω 2) y‖ * (2 * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (norm_gradient_layerCutoff_le ω k y) (norm_nonneg _)
        _ = (2 * ((k : ℝ) + 1)) * ‖W1p.value (u : W1p volume ω 2) y‖ := mul_comm _ _
  have hcont : Continuous (fun v : ℝ² ↦ (innerSL ℝ v : ℝ² →L[ℝ] ℝ)) :=
    (InnerProductSpace.toDual ℝ ℝ²).continuous
  refine hvec.of_le (hcont.comp_aestronglyMeasurable hvec.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  change ‖(InnerProductSpace.toDual ℝ ℝ²) _‖ ≤ _
  rw [(InnerProductSpace.toDual ℝ ℝ²).norm_map]

private lemma exists_lipschitzCutoffMulW1p (ω : TopologicalSpace.Opens ℝ²)
    (u : W1p0 volume ω 2) (k : ℕ) :
    ∃ v : W1p volume ω 2,
      W1p.value v =ᵐ[volume.restrict (ω : Set ℝ²)]
        (fun y ↦ layerCutoff ω k y * W1p.value (u : W1p volume ω 2) y) ∧
      W1p.gradient v =ᵐ[volume.restrict (ω : Set ℝ²)]
        (fun y ↦ layerCutoff ω k y • W1p.gradient (u : W1p volume ω 2) y +
          W1p.value (u : W1p volume ω 2) y • _root_.gradient (layerCutoff ω k) y) := by
  obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (memLp_layerCutoff_mul_value ω k (W1p.value (u : W1p volume ω 2)))
    (memLp_layerCutoff_mul_gradient ω u k)
    (hasWeakFDerivOn_layerCutoff_mul ω u k)
  refine ⟨v, hv, hg.trans (Eventually.of_forall fun y ↦ ?_)⟩
  change (InnerProductSpace.toDual ℝ ℝ²).symm ((InnerProductSpace.toDual ℝ ℝ²) _) = _
  rw [(InnerProductSpace.toDual ℝ ℝ²).symm_apply_apply]

/-- Multiplication of `u ∈ H¹₀(ω)` by the Lipschitz boundary cutoff `layerCutoff ω k`, landing in
`H¹₀(ω)` via compact interior support. -/
def lipschitzCutoffMulW1p0 {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (u : W1p0 volume ω 2) (k : ℕ) :
    W1p0 volume ω 2 :=
  ⟨(exists_lipschitzCutoffMulW1p ω u k).choose, by
    refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num) (isCompact_cutoffSupport hω k)
      (cutoffSupport_subset ω k) ?_
    have hv := (exists_lipschitzCutoffMulW1p ω u k).choose_spec.1
    filter_upwards [hv, ae_restrict_mem ω.isOpen.measurableSet] with y hy hyω hyK
    rw [hy, layerCutoff_eq_zero_of_notMem_cutoffSupport hyω hyK, zero_mul]⟩

/-- The `L²(ω)` value of `lipschitzCutoffMulW1p0 hω u k` agrees a.e. on `ω` with
`layerCutoff ω k * u`. -/
theorem value_lipschitzCutoffMulW1p0_ae {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (u : W1p0 volume ω 2) (k : ℕ) :
    W1p.value (lipschitzCutoffMulW1p0 hω u k : W1p volume ω 2) =ᵐ[volume.restrict (ω : Set ℝ²)]
      fun y ↦ layerCutoff ω k y * W1p.value (u : W1p volume ω 2) y :=
  (exists_lipschitzCutoffMulW1p ω u k).choose_spec.1

/-- The weak gradient of `lipschitzCutoffMulW1p0 hω u k` agrees a.e. on `ω` with
`layerCutoff ω k • ∇u + u • ∇(layerCutoff ω k)`. -/
theorem gradient_lipschitzCutoffMulW1p0_ae {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (u : W1p0 volume ω 2) (k : ℕ) :
    W1p.gradient (lipschitzCutoffMulW1p0 hω u k : W1p volume ω 2) =ᵐ[volume.restrict (ω : Set ℝ²)]
      fun y ↦ layerCutoff ω k y • W1p.gradient (u : W1p volume ω 2) y +
        W1p.value (u : W1p volume ω 2) y • _root_.gradient (layerCutoff ω k) y :=
  (exists_lipschitzCutoffMulW1p ω u k).choose_spec.2

/-- `lipschitzCutoffMulW1p0 hω u k` vanishes a.e. on `ω` outside `cutoffSupport ω k`. -/
theorem lipschitzCutoffMulW1p0_vanish_ae {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (u : W1p0 volume ω 2) (k : ℕ) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), y ∉ cutoffSupport ω k →
      W1p.value (lipschitzCutoffMulW1p0 hω u k : W1p volume ω 2) y = 0 := by
  filter_upwards [value_lipschitzCutoffMulW1p0_ae hω u k,
    ae_restrict_mem ω.isOpen.measurableSet] with y hy hyω hyK
  rw [hy, layerCutoff_eq_zero_of_notMem_cutoffSupport hyω hyK, zero_mul]

/-- Multiplication of an `L²(ω)` function by `layerCutoff ω k`. -/
def cutoffMulLp (ω : TopologicalSpace.Opens ℝ²) (k : ℕ)
    (v : Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) : Lp ℝ 2 (volume.restrict (ω : Set ℝ²)) :=
  (memLp_layerCutoff_mul_value ω k v).toLp _

/-- `cutoffMulLp ω k v` agrees a.e. on `ω` with `y ↦ layerCutoff ω k y * v y`. -/
theorem cutoffMulLp_ae (ω : TopologicalSpace.Opens ℝ²) (k : ℕ)
    (v : Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) :
    (cutoffMulLp ω k v : ℝ² → ℝ) =ᵐ[volume.restrict (ω : Set ℝ²)]
      fun y ↦ layerCutoff ω k y * v y :=
  (memLp_layerCutoff_mul_value ω k v).coeFn_toLp

/-- Cutoff approximation `ξ_k • η` in `MembraneDispSpace ω` for a bounded open set `ω`. -/
@[expose] def cutoffApprox {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (η : MembraneDispSpace ω) (k : ℕ) :
    MembraneDispSpace ω :=
  (lipschitzCutoffMulW1p0 hω η.1 k, lipschitzCutoffMulW1p0 hω η.2.1 k, cutoffMulLp ω k η.2.2)

theorem cutoffApprox_def {ω : TopologicalSpace.Opens ℝ²} (hω : Bornology.IsBounded (ω : Set ℝ²))
    (η : MembraneDispSpace ω) (k : ℕ) :
    cutoffApprox hω η k =
      (lipschitzCutoffMulW1p0 hω η.1 k, lipschitzCutoffMulW1p0 hω η.2.1 k,
        cutoffMulLp ω k η.2.2) := rfl

@[simp] theorem cutoffApprox_fst {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (η : MembraneDispSpace ω) (k : ℕ) :
    (cutoffApprox hω η k).1 = lipschitzCutoffMulW1p0 hω η.1 k := rfl

@[simp] theorem cutoffApprox_snd_fst {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (η : MembraneDispSpace ω) (k : ℕ) :
    (cutoffApprox hω η k).2.1 = lipschitzCutoffMulW1p0 hω η.2.1 k := rfl

@[simp] theorem cutoffApprox_snd_snd {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (η : MembraneDispSpace ω) (k : ℕ) :
    (cutoffApprox hω η k).2.2 = cutoffMulLp ω k η.2.2 := rfl

/-- Each component `dispValueLp (cutoffApprox hω η k) i` agrees a.e. on `ω` with
`y ↦ layerCutoff ω k y * dispValueLp η i y`. -/
theorem dispValueLp_cutoffApprox_ae {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (η : MembraneDispSpace ω) (k : ℕ) (i : Fin 3) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      dispValueLp (cutoffApprox hω η k) i y = layerCutoff ω k y * dispValueLp η i y :=
  match i with
  | 0 => by
    simp only [dispValueLp_zero, W1p0.valueL_apply, cutoffApprox_fst]
    exact value_lipschitzCutoffMulW1p0_ae hω η.1 k
  | 1 => by
    simp only [dispValueLp_one, W1p0.valueL_apply, cutoffApprox_snd_fst]
    exact value_lipschitzCutoffMulW1p0_ae hω η.2.1 k
  | 2 => by
    simp only [dispValueLp_two, cutoffApprox_snd_snd]
    exact cutoffMulLp_ae ω k η.2.2

end CutoffProduct

/-! ### 3. Confinement and compact-support membership -/

section Membership

/-- If `ω` is bounded, `θ` is continuous on `closure ω` with `0 < ⟪θ y, q⟫_ℝ` on `closure ω`,
and `η ∈ strictlyPositiveSet θ ω q`, then `cutoffApprox hω η k ∈ compactSupportAdmissibleSet θ ω q`
for every `k : ℕ`. -/
theorem cutoffApprox_mem_compactSupportAdmissibleSet {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³} (hω : Bornology.IsBounded (ω : Set ℝ²))
    (hθ : ContinuousOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ)
    {η : MembraneDispSpace ω} (hη : η ∈ strictlyPositiveSet θ ω q) (k : ℕ) :
    cutoffApprox hω η k ∈ compactSupportAdmissibleSet θ ω q := by
  obtain ⟨m, hm_pos, hm_le⟩ :=
    exists_pos_le_of_forall_pos_on_closure hω (hθ.inner continuousOn_const) hpos
  obtain ⟨δ, hδ_pos, hη_ae⟩ := mem_strictlyPositiveSet.mp hη
  have hsp : cutoffApprox hω η k ∈ strictlyPositiveSet θ ω q := by
    refine mem_strictlyPositiveSet.mpr ⟨min m δ, lt_min hm_pos hδ_pos, ?_⟩
    filter_upwards [ae_restrict_mem ω.isOpen.measurableSet, hη_ae,
      dispValueLp_cutoffApprox_ae hω η k 0, dispValueLp_cutoffApprox_ae hω η k 1,
      dispValueLp_cutoffApprox_ae hω η k 2] with y hyω hyη h0 h1 h2
    have hpair : confinementPairing θ ω q (cutoffApprox hω η k) y =
        (1 - layerCutoff ω k y) * ⟪θ y, q⟫_ℝ +
          layerCutoff ω k y * confinementPairing θ ω q η y := by
      simp only [confinementPairing_def, Fin.sum_univ_three, h0, h1, h2, inner_add_left,
        real_inner_smul_left]
      ring
    have ht1 : (1 - layerCutoff ω k y) * min m δ ≤ (1 - layerCutoff ω k y) * ⟪θ y, q⟫_ℝ :=
      mul_le_mul_of_nonneg_left ((min_le_left m δ).trans (hm_le y (subset_closure hyω)))
        (sub_nonneg.mpr (layerCutoff_le_one ω k y))
    have ht2 : layerCutoff ω k y * min m δ ≤
        layerCutoff ω k y * confinementPairing θ ω q η y :=
      mul_le_mul_of_nonneg_left ((min_le_right m δ).trans hyη) (layerCutoff_nonneg ω k y)
    rw [hpair]
    linarith
  refine (mem_compactSupportAdmissibleSet_iff_exists_isCompact hω).mpr
    ⟨hsp, cutoffSupport ω k, isCompact_cutoffSupport hω k, cutoffSupport_subset ω k, ?_⟩
  filter_upwards [ae_restrict_mem ω.isOpen.measurableSet,
    dispValueLp_cutoffApprox_ae hω η k 0, dispValueLp_cutoffApprox_ae hω η k 1,
    dispValueLp_cutoffApprox_ae hω η k 2] with y hyω h0 h1 h2 hyK i
  have hzero := layerCutoff_eq_zero_of_notMem_cutoffSupport hyω hyK
  match i with
  | 0 => rw [h0, hzero, zero_mul]
  | 1 => rw [h1, hzero, zero_mul]
  | 2 => rw [h2, hzero, zero_mul]

end Membership

/-! ### 4. Dominated convergence and Part `(v)` -/

section ConvergenceAndPartFive

/-- For any bounded open set `ω ⊆ ℝ²`, `c : ℝ`, and `IntegrableOn f (ω : Set ℝ²) volume`, the
integral of `f` over the shrinking boundary strips `boundaryStrip ω (c / (k + 1))` converges to
`0` as `k → ∞`. -/
theorem tendsto_setIntegral_boundaryStrip_zero {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (c : ℝ) {f : ℝ² → ℝ}
    (hf : IntegrableOn f (ω : Set ℝ²) volume) :
    Tendsto (fun k : ℕ ↦ ∫ y in boundaryStrip ω (c / ((k : ℝ) + 1)), f y) atTop (𝓝 0) := by
  have heq : ∀ k : ℕ, ∫ y in boundaryStrip ω (c / ((k : ℝ) + 1)), f y =
      ∫ y in (ω : Set ℝ²), (boundaryStrip ω (c / ((k : ℝ) + 1))).indicator f y := fun k ↦ by
    rw [setIntegral_indicator (measurableSet_boundaryStrip ω _),
      inter_eq_self_of_subset_right (boundaryStrip_subset ω _)]
  simp_rw [heq]
  have hlim : Tendsto (fun k : ℕ ↦
        ∫ y in (ω : Set ℝ²), (boundaryStrip ω (c / ((k : ℝ) + 1))).indicator f y)
      atTop (𝓝 (∫ _y in (ω : Set ℝ²), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖f y‖) (fun k ↦ ?_) hf.norm
      (fun k ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self f y) ?_
    · exact hf.aestronglyMeasurable.indicator (measurableSet_boundaryStrip ω _)
    · filter_upwards [ae_restrict_mem ω.isOpen.measurableSet] with y hyω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_notMem_boundaryStrip hω c hyω] with k hk
      rw [indicator_of_notMem hk]
  simpa only [integral_zero] using hlim

private lemma integral_norm_sq_eq_norm_sq_l2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω : TopologicalSpace.Opens ℝ²}
    (f : Lp E 2 (volume.restrict (ω : Set ℝ²))) :
    ∫ y in (ω : Set ℝ²), ‖f y‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq (f y)).symm)

private lemma integrableOn_layerCutoff_sub_one_sq_mul {ω : TopologicalSpace.Opens ℝ²}
    {f : ℝ² → ℝ} (hf_int : IntegrableOn f (ω : Set ℝ²) volume)
    (hf_nn : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), 0 ≤ f y) (k : ℕ) :
    IntegrableOn (fun y ↦ (layerCutoff ω k y - 1) ^ 2 * f y) (ω : Set ℝ²) volume := by
  have hm0 : AEStronglyMeasurable (fun y ↦ (layerCutoff ω k y - 1) ^ 2)
      (volume.restrict (ω : Set ℝ²)) :=
    (((lipschitzWith_layerCutoff ω k).continuous.sub continuous_const).pow 2).aestronglyMeasurable
  refine hf_int.norm.mono' (hm0.mul hf_int.aestronglyMeasurable) ?_
  filter_upwards [hf_nn] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg hy]
  exact mul_le_of_le_one_left hy (layerCutoff_sub_one_sq_le_one ω k y)

private lemma setIntegral_layerCutoff_sub_one_sq_mul_le {ω : TopologicalSpace.Opens ℝ²}
    {f : ℝ² → ℝ} (hf_int : IntegrableOn f (ω : Set ℝ²) volume)
    (hf_nn : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), 0 ≤ f y) (k : ℕ) :
    ∫ y in (ω : Set ℝ²), (layerCutoff ω k y - 1) ^ 2 * f y ≤
      ∫ y in boundaryStrip ω (1 / ((k : ℝ) + 1)), f y := by
  have hmono : ∫ y in (ω : Set ℝ²), (layerCutoff ω k y - 1) ^ 2 * f y ≤
      ∫ y in (ω : Set ℝ²), (boundaryStrip ω (1 / ((k : ℝ) + 1))).indicator f y := by
    refine integral_mono_ae (integrableOn_layerCutoff_sub_one_sq_mul hf_int hf_nn k)
      (hf_int.indicator (measurableSet_boundaryStrip ω _)) ?_
    filter_upwards [ae_restrict_mem ω.isOpen.measurableSet, hf_nn] with y hyω hy_nn
    by_cases hmem : y ∈ boundaryStrip ω (1 / ((k : ℝ) + 1))
    · rw [indicator_of_mem hmem]
      exact mul_le_of_le_one_left hy_nn (layerCutoff_sub_one_sq_le_one ω k y)
    · have hnot : y ∉ boundaryStrip ω (((k : ℝ) + 1)⁻¹) := by simpa only [one_div] using hmem
      rw [indicator_of_notMem hmem, layerCutoff_eq_one_of_notMem_boundaryStrip hyω hnot,
        sub_self, zero_pow two_ne_zero, zero_mul]
  rwa [setIntegral_indicator (measurableSet_boundaryStrip ω _),
    inter_eq_self_of_subset_right (boundaryStrip_subset ω _)] at hmono

private lemma tendsto_norm_of_tendsto_norm_sq {α : Type*} [NormedAddCommGroup α]
    {f : ℕ → α} (h : Tendsto (fun k ↦ ‖f k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖f k‖) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun k ↦ √(‖f k‖ ^ 2)) atTop (𝓝 (√0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

private lemma tendsto_norm_cutoff_lp_sub_zero {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²))
    (g : ℕ → Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) (g₀ : Lp ℝ 2 (volume.restrict (ω : Set ℝ²)))
    (hg : ∀ k, (g k : ℝ² → ℝ) =ᵐ[volume.restrict (ω : Set ℝ²)]
      fun y ↦ layerCutoff ω k y * g₀ y) :
    Tendsto (fun k : ℕ ↦ ‖g k - g₀‖) atTop (𝓝 0) := by
  refine tendsto_norm_of_tendsto_norm_sq ?_
  have hg₀_int : IntegrableOn (fun y ↦ (g₀ y) ^ 2) (ω : Set ℝ²) volume :=
    (Lp.memLp g₀).integrable_sq
  have hsq : ∀ k : ℕ, ‖g k - g₀‖ ^ 2 ≤
      ∫ y in boundaryStrip ω (1 / ((k : ℝ) + 1)), (g₀ y) ^ 2 := fun k ↦ by
    rw [← integral_norm_sq_eq_norm_sq_l2]
    calc ∫ y in (ω : Set ℝ²), ‖(g k - g₀) y‖ ^ 2
        = ∫ y in (ω : Set ℝ²), (layerCutoff ω k y - 1) ^ 2 * (g₀ y) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (g k) g₀, hg k] with y hs hc
          rw [hs, Pi.sub_apply, hc, Real.norm_eq_abs, sq_abs]
          ring
      _ ≤ ∫ y in boundaryStrip ω (1 / ((k : ℝ) + 1)), (g₀ y) ^ 2 :=
        setIntegral_layerCutoff_sub_one_sq_mul_le hg₀_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _) k
  exact squeeze_zero (fun _ ↦ sq_nonneg _) hsq
    (tendsto_setIntegral_boundaryStrip_zero hω 1 hg₀_int)

private lemma norm_sub_gradient_sq_le (ξ u : ℝ) (gu gξ : ℝ²) :
    ‖(ξ • gu + u • gξ) - gu‖ ^ 2 ≤ 2 * ((ξ - 1) ^ 2 * ‖gu‖ ^ 2) + 2 * (‖gξ‖ ^ 2 * u ^ 2) := by
  have heq : (ξ • gu + u • gξ) - gu = (ξ - 1) • gu + u • gξ := by
    rw [sub_smul, one_smul]; abel
  let a := (ξ - 1) • gu
  let b := u • gξ
  have hna : ‖a‖ ^ 2 = (ξ - 1) ^ 2 * ‖gu‖ ^ 2 := by
    dsimp [a]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hnb : ‖b‖ ^ 2 = ‖gξ‖ ^ 2 * u ^ 2 := by
    dsimp [b]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  have htri := norm_add_le a b
  have hsq := sq_nonneg (‖a‖ - ‖b‖)
  rw [heq]
  nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

private lemma integrableOn_norm_gradient_cutoff_mul_value_sq {ω : TopologicalSpace.Opens ℝ²}
    (u : W1p0 volume ω 2) (k : ℕ) :
    IntegrableOn (fun y ↦
        ‖_root_.gradient (layerCutoff ω k) y‖ ^ 2 * (W1p.value (u : W1p volume ω 2) y) ^ 2)
      (ω : Set ℝ²) volume := by
  have hu_int : IntegrableOn (fun y ↦ (W1p.value (u : W1p volume ω 2) y) ^ 2)
      (ω : Set ℝ²) volume := (Lp.memLp (W1p.value (u : W1p volume ω 2))).integrable_sq
  have hm : AEStronglyMeasurable (fun y ↦
      ‖_root_.gradient (layerCutoff ω k) y‖ ^ 2 * (W1p.value (u : W1p volume ω 2) y) ^ 2)
      (volume.restrict (ω : Set ℝ²)) :=
    ((measurable_gradient_layerCutoff ω k).norm.pow_const 2).aestronglyMeasurable.mul
      hu_int.aestronglyMeasurable
  refine (hu_int.const_mul ((2 * ((k : ℝ) + 1)) ^ 2)).mono' hm (Eventually.of_forall fun y ↦ ?_)
  have hgn : ‖_root_.gradient (layerCutoff ω k) y‖ ^ 2 ≤ (2 * ((k : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_layerCutoff_le ω k y) 2
  calc ‖‖_root_.gradient (layerCutoff ω k) y‖ ^ 2 * (W1p.value (u : W1p volume ω 2) y) ^ 2‖
      = ‖_root_.gradient (layerCutoff ω k) y‖ ^ 2 * (W1p.value (u : W1p volume ω 2) y) ^ 2 :=
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ (2 * ((k : ℝ) + 1)) ^ 2 * (W1p.value (u : W1p volume ω 2) y) ^ 2 :=
        mul_le_mul_of_nonneg_right hgn (sq_nonneg _)

private lemma setIntegral_norm_gradient_cutoff_mul_value_sq_le
    {ω : TopologicalSpace.Opens ℝ²} (u : W1p0 volume ω 2) (k : ℕ) :
    ∫ y in (ω : Set ℝ²),
        ‖_root_.gradient (layerCutoff ω k) y‖ ^ 2 * (W1p.value (u : W1p volume ω 2) y) ^ 2 ≤
      4 * ((k : ℝ) + 1) ^ 2 * ∫ y in boundaryStrip ω (((k : ℝ) + 1)⁻¹),
        (W1p.value (u : W1p volume ω 2) y) ^ 2 := by
  have hu_int : IntegrableOn (fun y ↦ (W1p.value (u : W1p volume ω 2) y) ^ 2)
      (ω : Set ℝ²) volume := (Lp.memLp (W1p.value (u : W1p volume ω 2))).integrable_sq
  calc ∫ y in (ω : Set ℝ²),
        ‖_root_.gradient (layerCutoff ω k) y‖ ^ 2 * (W1p.value (u : W1p volume ω 2) y) ^ 2
      ≤ ∫ y in (ω : Set ℝ²), (boundaryStrip ω (((k : ℝ) + 1)⁻¹)).indicator
          (fun z ↦ 4 * ((k : ℝ) + 1) ^ 2 * (W1p.value (u : W1p volume ω 2) z) ^ 2) y := by
        refine integral_mono_ae (integrableOn_norm_gradient_cutoff_mul_value_sq u k)
          ((hu_int.const_mul (4 * ((k : ℝ) + 1) ^ 2)).indicator
            (measurableSet_boundaryStrip ω (((k : ℝ) + 1)⁻¹))) ?_
        filter_upwards [ae_restrict_mem ω.isOpen.measurableSet] with y hyω
        by_cases hmem : y ∈ boundaryStrip ω (((k : ℝ) + 1)⁻¹)
        · rw [indicator_of_mem hmem]
          have hgn : ‖_root_.gradient (layerCutoff ω k) y‖ ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
            have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_layerCutoff_le ω k y) 2
            linarith
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hgn (sq_nonneg _)
        · have hg0 : _root_.gradient (layerCutoff ω k) y = 0 :=
            gradient_layerCutoff_eq_zero_of_notMem_boundaryStrip hyω hmem
          simp only [hg0, norm_zero, zero_pow two_ne_zero, zero_mul,
            indicator_of_notMem hmem, le_refl]
    _ = ∫ y in boundaryStrip ω (((k : ℝ) + 1)⁻¹),
          4 * ((k : ℝ) + 1) ^ 2 * (W1p.value (u : W1p volume ω 2) y) ^ 2 := by
        rw [setIntegral_indicator (measurableSet_boundaryStrip ω (((k : ℝ) + 1)⁻¹)),
          inter_eq_self_of_subset_right (boundaryStrip_subset ω (((k : ℝ) + 1)⁻¹))]
    _ = 4 * ((k : ℝ) + 1) ^ 2 * ∫ y in boundaryStrip ω (((k : ℝ) + 1)⁻¹),
          (W1p.value (u : W1p volume ω 2) y) ^ 2 := integral_const_mul _ _

private lemma norm_gradient_cutoff_sub_sq_le {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (u : W1p0 volume ω 2) (k : ℕ) :
    ‖W1p.gradient (lipschitzCutoffMulW1p0 hω u k : W1p volume ω 2) -
        W1p.gradient (u : W1p volume ω 2)‖ ^ 2 ≤
      (2 * ∫ y in boundaryStrip ω (1 / ((k : ℝ) + 1)),
          ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2) +
        8 * ((k : ℝ) + 1) ^ 2 * ∫ y in boundaryStrip ω (((k : ℝ) + 1)⁻¹),
          (W1p.value (u : W1p volume ω 2) y) ^ 2 := by
  have hg_int : IntegrableOn (fun y ↦ ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2)
      (ω : Set ℝ²) volume :=
    (Lp.memLp (W1p.gradient (u : W1p volume ω 2))).norm.integrable_sq
  let t1 : ℝ² → ℝ := fun y ↦
    (layerCutoff ω k y - 1) ^ 2 * ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2
  let t2 : ℝ² → ℝ := fun y ↦
    ‖_root_.gradient (layerCutoff ω k) y‖ ^ 2 * (W1p.value (u : W1p volume ω 2) y) ^ 2
  have ht1_int := integrableOn_layerCutoff_sub_one_sq_mul hg_int
    (Eventually.of_forall fun _ ↦ sq_nonneg _) k
  have ht2_int := integrableOn_norm_gradient_cutoff_mul_value_sq u k
  let hg₁ := W1p.gradient (lipschitzCutoffMulW1p0 hω u k : W1p volume ω 2)
  let hg₂ := W1p.gradient (u : W1p volume ω 2)
  have hsplit : ‖hg₁ - hg₂‖ ^ 2 ≤
      (2 * ∫ y in (ω : Set ℝ²), t1 y) + 2 * ∫ y in (ω : Set ℝ²), t2 y := by
    calc ‖hg₁ - hg₂‖ ^ 2
        = ∫ y in (ω : Set ℝ²), ‖(hg₁ - hg₂) y‖ ^ 2 :=
          (integral_norm_sq_eq_norm_sq_l2 (hg₁ - hg₂)).symm
      _ ≤ ∫ y in (ω : Set ℝ²), (2 * t1 y + 2 * t2 y) := by
          refine integral_mono_ae (Lp.memLp (hg₁ - hg₂)).norm.integrable_sq
            ((ht1_int.const_mul 2).add (ht2_int.const_mul 2)) ?_
          filter_upwards [Lp.coeFn_sub hg₁ hg₂,
            gradient_lipschitzCutoffMulW1p0_ae hω u k] with y hs hg
          rw [hs, Pi.sub_apply, hg]
          exact norm_sub_gradient_sq_le (layerCutoff ω k y) (W1p.value (u : W1p volume ω 2) y)
            (W1p.gradient (u : W1p volume ω 2) y) (_root_.gradient (layerCutoff ω k) y)
      _ = (∫ y in (ω : Set ℝ²), 2 * t1 y) + ∫ y in (ω : Set ℝ²), 2 * t2 y :=
          integral_add (ht1_int.const_mul 2) (ht2_int.const_mul 2)
      _ = (2 * ∫ y in (ω : Set ℝ²), t1 y) + 2 * ∫ y in (ω : Set ℝ²), t2 y := by
          rw [integral_const_mul, integral_const_mul]
  have ht1_le := setIntegral_layerCutoff_sub_one_sq_mul_le hg_int
    (Eventually.of_forall fun _ ↦ sq_nonneg _) k
  have ht2_le := setIntegral_norm_gradient_cutoff_mul_value_sq_le u k
  linarith

private lemma tendsto_norm_gradient_lipschitzCutoffMulW1p0_sub_zero
    {ω : TopologicalSpace.Opens ℝ²} (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (u : W1p0 volume ω 2) :
    Tendsto (fun k : ℕ ↦
        ‖W1p.gradient (lipschitzCutoffMulW1p0 (isBoundedLipschitzDomain_iff.mp hω).1 u k :
            W1p volume ω 2) -
          W1p.gradient (u : W1p volume ω 2)‖) atTop (𝓝 0) := by
  refine tendsto_norm_of_tendsto_norm_sq ?_
  have hbdd := (isBoundedLipschitzDomain_iff.mp hω).1
  have hg_int : IntegrableOn (fun y ↦ ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2)
      (ω : Set ℝ²) volume :=
    (Lp.memLp (W1p.gradient (u : W1p volume ω 2))).norm.integrable_sq
  obtain ⟨δ₀, K, C, hδ₀, _, _, hpoinc⟩ := exists_boundaryLayer_poincare hω
  have hev : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1)⁻¹ ≤ δ₀ := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact (hinv.eventually (gt_mem_nhds hδ₀)).mono fun _ h ↦ h.le
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖W1p.gradient (lipschitzCutoffMulW1p0 hbdd u k : W1p volume ω 2) -
          W1p.gradient (u : W1p volume ω 2)‖ ^ 2 ≤
        (2 * ∫ y in boundaryStrip ω (1 / ((k : ℝ) + 1)),
            ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2) +
          8 * C * ∫ y in boundaryStrip ω (K / ((k : ℝ) + 1)),
            ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2 := by
    filter_upwards [hev] with k hkδ
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkd : K * ((k : ℝ) + 1)⁻¹ = K / ((k : ℝ) + 1) := (div_eq_mul_inv K _).symm
    have hpoinc_k := hpoinc (((k : ℝ) + 1)⁻¹) (inv_pos.mpr hk_pos) hkδ u
    rw [hkd] at hpoinc_k
    have hmul_p := mul_le_mul_of_nonneg_left hpoinc_k
      (by positivity : (0 : ℝ) ≤ 8 * ((k : ℝ) + 1) ^ 2)
    have hinv2 : ((k : ℝ) + 1) ^ 2 * (((k : ℝ) + 1)⁻¹) ^ 2 = 1 := by field_simp [hk_pos.ne']
    let gradInt := ∫ y in boundaryStrip ω (K / ((k : ℝ) + 1)),
      ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2
    have hsimp : 8 * ((k : ℝ) + 1) ^ 2 * (C * (((k : ℝ) + 1)⁻¹) ^ 2 * gradInt) =
        8 * C * gradInt := by
      calc 8 * ((k : ℝ) + 1) ^ 2 * (C * (((k : ℝ) + 1)⁻¹) ^ 2 * gradInt)
          = 8 * C * (((k : ℝ) + 1) ^ 2 * (((k : ℝ) + 1)⁻¹) ^ 2) * gradInt := by ring
        _ = 8 * C * gradInt := by rw [hinv2, mul_one]
    have hbase := norm_gradient_cutoff_sub_sq_le hbdd u k
    linarith [hmul_p.trans_eq hsimp]
  have hrhs_tend : Tendsto (fun k : ℕ ↦
      (2 * ∫ y in boundaryStrip ω (1 / ((k : ℝ) + 1)),
          ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2) +
        8 * C * ∫ y in boundaryStrip ω (K / ((k : ℝ) + 1)),
          ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2) atTop (𝓝 0) := by
    have h1 := (tendsto_setIntegral_boundaryStrip_zero hbdd 1 hg_int).const_mul 2
    have h2 := (tendsto_setIntegral_boundaryStrip_zero hbdd K hg_int).const_mul (8 * C)
    simpa only [mul_zero, add_zero] using h1.add h2
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hbound hrhs_tend

private lemma tendsto_norm_lipschitzCutoffMulW1p0_sub_zero {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²)) (u : W1p0 volume ω 2) :
    Tendsto (fun k : ℕ ↦
        ‖lipschitzCutoffMulW1p0 (isBoundedLipschitzDomain_iff.mp hω).1 u k - u‖)
      atTop (𝓝 0) := by
  have hbdd := (isBoundedLipschitzDomain_iff.mp hω).1
  have hval := tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_norm_cutoff_lp_sub_zero hbdd
    (fun k ↦ W1p.value (lipschitzCutoffMulW1p0 hbdd u k : W1p volume ω 2))
    (W1p.value (u : W1p volume ω 2)) (value_lipschitzCutoffMulW1p0_ae hbdd u))
  have hgrad := tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_norm_gradient_lipschitzCutoffMulW1p0_sub_zero hω u)
  exact tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_subtype_rng.mpr (W1p.tendsto_iff_value_gradient.mpr ⟨hval, hgrad⟩))

/-- **Density of compactly supported strictly positive admissible displacements**: when `ω` is a
bounded Lipschitz domain, `θ` is continuous on `closure ω`, and `0 < ⟪θ y, q⟫_ℝ` on `closure ω`,
every `η ∈ strictlyPositiveSet θ ω q` is the `MembraneDispSpace ω`-limit of the cutoff sequence
`cutoffApprox (isBoundedLipschitzDomain_iff.mp hω).1 η k ∈ compactSupportAdmissibleSet θ ω q`. -/
theorem exists_tendsto_compactSupportAdmissibleSet_of_mem_strictlyPositiveSet
    {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContinuousOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ)
    {η : MembraneDispSpace ω} (hη : η ∈ strictlyPositiveSet θ ω q) :
    ∃ ηSeq : ℕ → MembraneDispSpace ω,
      (∀ k, ηSeq k ∈ compactSupportAdmissibleSet θ ω q) ∧ Tendsto ηSeq atTop (𝓝 η) := by
  have hbdd := (isBoundedLipschitzDomain_iff.mp hω).1
  refine ⟨cutoffApprox hbdd η, fun k ↦
    cutoffApprox_mem_compactSupportAdmissibleSet hbdd hθ hpos hη k, ?_⟩
  exact tendsto_membraneDispSpace_iff_norms.mpr
    ⟨tendsto_norm_lipschitzCutoffMulW1p0_sub_zero hω η.1,
     tendsto_norm_lipschitzCutoffMulW1p0_sub_zero hω η.2.1,
     tendsto_norm_cutoff_lp_sub_zero hbdd (fun k ↦ cutoffMulLp ω k η.2.2) η.2.2
       (fun k ↦ cutoffMulLp_ae ω k η.2.2)⟩

/-- **Topological density corollary**: `strictlyPositiveSet θ ω q` is contained in the closure
of `compactSupportAdmissibleSet θ ω q` in `MembraneDispSpace ω`. -/
theorem strictlyPositiveSet_subset_closure_compactSupportAdmissibleSet
    {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContinuousOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ) :
    strictlyPositiveSet θ ω q ⊆ closure (compactSupportAdmissibleSet θ ω q) := fun _ hη ↦
  let ⟨_, hmem, htend⟩ :=
    exists_tendsto_compactSupportAdmissibleSet_of_mem_strictlyPositiveSet hω hθ hpos hη
  mem_closure_of_tendsto htend (Eventually.of_forall hmem)

end ConvergenceAndPartFive

/-! ### 5. Intended-domain witness check -/

section Witness

/-- On `unitDisc` with `unitDiscTiltMap` and confining direction `e₀`, `strictlyPositiveSet` is
contained in the closure of `compactSupportAdmissibleSet`. -/
theorem witness_unitDiscTiltMap_partFive :
    let ω₀ : TopologicalSpace.Opens ℝ² := ⟨unitDisc, isOpen_ball⟩
    let q₀ : ℝ³ := EuclideanSpace.single 0 1
    strictlyPositiveSet unitDiscTiltMap ω₀ q₀ ⊆
      closure (compactSupportAdmissibleSet unitDiscTiltMap ω₀ q₀) := by
  intro ω₀ q₀
  exact strictlyPositiveSet_subset_closure_compactSupportAdmissibleSet
    isBoundedLipschitzDomain_unitDisc contDiffOn_unitDiscTiltMap.continuousOn fun y hy ↦
      lt_of_lt_of_le zero_lt_one (one_le_inner_unitDiscTiltMap_closure y hy)

end Witness

end Papers.arxiv_2609_09570

end
