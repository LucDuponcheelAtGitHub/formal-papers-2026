module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markjoe O. Uba, "Perturbation-resilient
   inertial Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings",
   arXiv:2606.00528, https://arxiv.org/abs/2606.00528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00528.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import PaperLib.Analysis.NormedSpace.UniformSmoothness

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Convex.Uniform.Modulus
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Power-Type Admissible Bregman Generator on Finite-Dimensional $\ell^r$ Spaces

This module formalizes Section 5.2 of Markjoe O. Uba's *Perturbation-resilient inertial
Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings*
(`arXiv:2606.00528v3`), establishing the Banach-space geometry of $\ell^r_d = (\mathbb{R}^d,
\|\cdot\|_r)$ for $1 < r < \infty$ and proving that the power-type potential
$f_r(x) = \frac{1}{r} \sum_{j=1}^d |x_j|^r$ is an admissible Bregman generator.

## Main declarations

- Geometry and reflexivity of `PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)`:
  - `fact_one_le_ofReal`: `Fact (1 ≤ ENNReal.ofReal r)` from `1 < r`.
  - `piLp_surjective_inclusionInDoubleDual`: reflexivity via `lp` inclusion into double dual.
  - `piLp_norm_rpow_eq_sum`: `‖x‖ ^ r = ∑ j : Fin d, |x j| ^ r`.
  - `uniformConvexSpace_piLp`: uniform convexity via `Measure.count` `Lp` embedding.
  - `isUniformlySmooth_piLp`: uniform smoothness via `lp.dualEquiv` and Lindenstrauss duality.
- Power generator and primal-dual gradients:
  - `powerGenerator`, `powerGenerator_def`, `powerGenerator_eq_norm_rpow_div`.
  - `hasDerivAt_abs_rpow_div`: scalar derivative of `u ↦ |u| ^ r / r` everywhere on `ℝ`.
  - `powerGradCLM`, `powerGradCLM_apply`, `continuous_powerGradCLM`,
    `hasFDerivAt_powerGenerator`, `fderiv_powerGenerator_apply`, `norm_powerGradCLM`.
  - `powerDualGrad`, `powerDualGrad_apply`, `continuous_powerDualGrad`,
    `powerGradCLM_powerDualGrad`, `powerDualGrad_powerGradCLM`.
- Admissibility:
  - `convexOn_powerGenerator`, `strictConvexOn_powerGenerator`, `isLegendreBanach_powerGenerator`,
    `isStronglyCoercive_powerGenerator`, `isBounded_image_powerGenerator`,
    `isUniformlyFDerivOnBounded_powerGenerator`, `isUniformlyConvexOnBounded_powerGenerator`,
    `bregmanDivergence_powerGenerator_ge`, `isBounded_rightSublevel_powerGenerator`,
    `isAdmissibleBregmanGenerator_powerGenerator`.

## Source correspondence

- `Inertial_Bregman-Fejer__Arxiv_v2.tex` (`arXiv:2606.00528v3`),
  Section 5.2.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_00528

/-! ### Geometry, reflexivity, uniform convexity, and uniform smoothness of finite $\ell^r$ -/

section PiLpGeometry

/-- For `1 < r`, `ENNReal.ofReal r` satisfies `Fact (1 ≤ ENNReal.ofReal r)`. -/
theorem fact_one_le_ofReal {r : ℝ} (hr : 1 < r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨ENNReal.one_le_ofReal.mpr hr.le⟩

private lemma one_lt_ofReal_of_one_lt {r : ℝ} (hr : 1 < r) : (1 : ℝ≥0∞) < ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr

private lemma ofReal_toReal_of_one_lt {r : ℝ} (hr : 1 < r) : (ENNReal.ofReal r).toReal = r :=
  ENNReal.toReal_ofReal (by linarith)

private lemma dualExponent_gt_one {r : ℝ} (hr : 1 < r) : 1 < r / (r - 1) := by
  rw [one_lt_div (sub_pos.mpr hr)]; linarith

private lemma real_holderConjugate {r : ℝ} (hr : 1 < r) :
    Real.HolderConjugate r (r / (r - 1)) := by
  refine Real.holderConjugate_iff.mpr ⟨hr, ?_⟩
  field_simp [(sub_pos.mpr hr).ne']; ring

private lemma uniformConvexSpace_of_linearIsometry {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [UniformConvexSpace F] (f : E →ₗᵢ[ℝ] F) : UniformConvexSpace E := by
  rw [TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
  exact fun ε hε ↦ (TauCeti.modulusOfConvexity_pos F hε).trans_le (f.modulusOfConvexity_le ε)

private noncomputable def dualCongrₗᵢ {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ F where
  toFun φ := φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  invFun ψ := ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv φ := by ext; simp
  right_inv ψ := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' φ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y ↦ ?_
      change ‖φ (e.symm y)‖ ≤ ‖φ‖ * ‖y‖
      simpa only [e.symm.norm_map] using φ.le_opNorm (e.symm y)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      simpa [e.norm_map] using
        (φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e x)

/-- For `1 < r`, the finite-dimensional $\ell^r$ space
`PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)` is reflexive. -/
theorem piLp_surjective_inclusionInDoubleDual {r : ℝ} (hr : 1 < r) (d : ℕ)
    [Fact (1 ≤ ENNReal.ofReal r)] :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ
        (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))) := by
  have hp1 : 1 < ENNReal.ofReal r := one_lt_ofReal_of_one_lt hr
  have hp_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← (lpPiLpₗᵢ (fun _ : Fin d ↦ ℝ) ℝ
    (p := ENNReal.ofReal r)).toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff]
  exact lp.surjective_inclusionInDoubleDual hp1 hp_top

/-- For `1 < r` and `x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)`,
`‖x‖ ^ r = ∑ j : Fin d, |x j| ^ r`. -/
theorem piLp_norm_rpow_eq_sum {r : ℝ} (hr : 1 < r) {d : ℕ}
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    ‖x‖ ^ r = ∑ j : Fin d, |x j| ^ r := by
  have hr0 : 0 < r := by linarith
  have hto : (ENNReal.ofReal r).toReal = r := ofReal_toReal_of_one_lt hr
  have hp0 : 0 < (ENNReal.ofReal r).toReal := by rwa [hto]
  rw [PiLp.norm_eq_sum hp0 x, hto]
  have hsum_nn : 0 ≤ ∑ j : Fin d, |x j| ^ r :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  simp only [Real.norm_eq_abs]
  rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]

/-- For `1 < r`, `PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)` is a uniformly convex Banach space,
proved via isometric embedding into `MeasureTheory.Lp ℝ (ENNReal.ofReal r) Measure.count`. -/
theorem uniformConvexSpace_piLp {r : ℝ} (hr : 1 < r) (d : ℕ) [Fact (1 ≤ ENNReal.ofReal r)] :
    UniformConvexSpace (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) := by
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp1 : 1 < p := one_lt_ofReal_of_one_lt hr
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hto : p.toReal = r := ofReal_toReal_of_one_lt hr
  have hr0 : 0 < r := by linarith
  let μ : Measure (Fin d) := Measure.count
  have hmem (x : PiLp p (fun _ : Fin d ↦ ℝ)) : MemLp (fun j : Fin d ↦ x j) p μ :=
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable ‖x‖
      (Filter.Eventually.of_forall fun j ↦ PiLp.norm_apply_le x j)
  let emb : PiLp p (fun _ : Fin d ↦ ℝ) →ₗᵢ[ℝ] Lp ℝ p μ :=
    { toFun := fun x ↦ (hmem x).toLp (fun j ↦ x j)
      map_add' := fun x y ↦ by
        ext1
        filter_upwards [(hmem (x + y)).coeFn_toLp, (hmem x).coeFn_toLp, (hmem y).coeFn_toLp,
          Lp.coeFn_add ((hmem x).toLp _) ((hmem y).toLp _)] with j hj hx hy hadd
        rw [hj, hadd, Pi.add_apply, hx, hy, PiLp.add_apply]
      map_smul' := fun c x ↦ by
        ext1
        filter_upwards [(hmem (c • x)).coeFn_toLp, (hmem x).coeFn_toLp,
          Lp.coeFn_smul c ((hmem x).toLp _)] with j hj hx hsmul
        simp only [RingHom.id_apply] at ⊢
        rw [hj, hsmul, Pi.smul_apply, hx, PiLp.smul_apply]
      norm_map' := fun x ↦ by
        have hlhs : ‖(hmem x).toLp (fun j ↦ x j)‖ ^ p.toReal = ∑ j : Fin d, |x j| ^ r := by
          rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top ((hmem x).toLp _)]
          have hint : ∫ j : Fin d, ‖((hmem x).toLp (fun j ↦ x j)) j‖ ^ p.toReal ∂μ =
              ∫ j : Fin d, |x j| ^ r ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [(hmem x).coeFn_toLp] with j hj
            rw [hj, hto, Real.norm_eq_abs]
          rw [hint, integral_count]
        have heq : ‖(hmem x).toLp (fun j ↦ x j)‖ ^ r = ‖x‖ ^ r := by
          conv_lhs => rw [← hto, hlhs]
          exact (piLp_norm_rpow_eq_sum hr x).symm
        calc
          ‖(hmem x).toLp (fun j ↦ x j)‖ =
              (‖(hmem x).toLp (fun j ↦ x j)‖ ^ r) ^ r⁻¹ :=
            (Real.rpow_rpow_inv (norm_nonneg _) hr0.ne').symm
          _ = (‖x‖ ^ r) ^ r⁻¹ := by rw [heq]
          _ = ‖x‖ := Real.rpow_rpow_inv (norm_nonneg _) hr0.ne' }
  have : UniformConvexSpace (Lp ℝ p μ) := MeasureTheory.Lp.uniformConvexSpace hp1 hp_top
  exact uniformConvexSpace_of_linearIsometry emb

/-- For `1 < r`, `PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)` is uniformly smooth, proved via
`NormedSpace.isUniformlySmooth_iff_uniformConvexSpace_strongDual` and `lp.dualEquiv`. -/
theorem isUniformlySmooth_piLp {r : ℝ} (hr : 1 < r) (d : ℕ) [Fact (1 ≤ ENNReal.ofReal r)] :
    NormedSpace.IsUniformlySmooth (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) := by
  rw [NormedSpace.isUniformlySmooth_iff_uniformConvexSpace_strongDual (𝕜 := ℝ)]
  set s : ℝ := r / (r - 1)
  have hs : 1 < s := dualExponent_gt_one hr
  have hrs : Real.HolderConjugate r s := real_holderConjugate hr
  have hr_nn : 0 ≤ r := by linarith
  have hs_nn : 0 ≤ s := by linarith
  have hconj_nn : NNReal.HolderConjugate r.toNNReal s.toNNReal := by
    rw [NNReal.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal r hr_nn]
      exact hr
    · ext
      simp [Real.coe_toNNReal r hr_nn, Real.coe_toNNReal s hs_nn, hrs.inv_add_inv_eq_one]
  have hconj : (ENNReal.ofReal r).HolderConjugate (ENNReal.ofReal s) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr_nn, ENNReal.ofReal_eq_coe_nnreal hs_nn,
      ← Real.toNNReal_of_nonneg hr_nn, ← Real.toNNReal_of_nonneg hs_nn]
    exact ENNReal.holderConjugate_coe_iff.mpr hconj_nn
  have hconj_symm : (ENNReal.ofReal s).HolderConjugate (ENNReal.ofReal r) := hconj.symm
  have : Fact (1 ≤ ENNReal.ofReal s) := fact_one_le_ofReal hs
  have : UniformConvexSpace (PiLp (ENNReal.ofReal s) (fun _ : Fin d ↦ ℝ)) :=
    uniformConvexSpace_piLp hs d
  let e₁ : StrongDual ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) ≃ₗᵢ[ℝ]
      StrongDual ℝ (lp (fun _ : Fin d ↦ ℝ) (ENNReal.ofReal r)) :=
    dualCongrₗᵢ (lpPiLpₗᵢ (fun _ : Fin d ↦ ℝ) ℝ).symm
  let e₂ : StrongDual ℝ (lp (fun _ : Fin d ↦ ℝ) (ENNReal.ofReal r)) ≃ₗᵢ[ℝ]
      lp (fun _ : Fin d ↦ ℝ) (ENNReal.ofReal s) :=
    (lp.dualEquiv ℝ (Fin d) (ENNReal.ofReal s) (ENNReal.ofReal r) ENNReal.ofReal_ne_top).symm
  let e₃ : lp (fun _ : Fin d ↦ ℝ) (ENNReal.ofReal s) ≃ₗᵢ[ℝ]
      PiLp (ENNReal.ofReal s) (fun _ : Fin d ↦ ℝ) :=
    lpPiLpₗᵢ (fun _ : Fin d ↦ ℝ) ℝ
  exact uniformConvexSpace_of_linearIsometry ((e₁.trans e₂).trans e₃).toLinearIsometry

end PiLpGeometry

/-! ### Power-type generator `powerGenerator` and primal-dual gradients (`eq:power-generator`) -/

section PowerGeneratorAndGrad

/-- The power-type Bregman generator `f_r(x) = (1 / r) * ∑ j, |x j| ^ r` on
`PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)`. -/
noncomputable def powerGenerator (r : ℝ) {d : ℕ}
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) : ℝ :=
  (1 / r) * ∑ j : Fin d, |x j| ^ r

/-- Definitional unfolding of `powerGenerator`. -/
theorem powerGenerator_def (r : ℝ) {d : ℕ}
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    powerGenerator r x = (1 / r) * ∑ j : Fin d, |x j| ^ r := by
  rfl

/-- Norm expression `powerGenerator r x = ‖x‖ ^ r / r` for `1 < r`. -/
theorem powerGenerator_eq_norm_rpow_div {r : ℝ} (hr : 1 < r) {d : ℕ}
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    powerGenerator r x = ‖x‖ ^ r / r := by
  rw [powerGenerator_def, piLp_norm_rpow_eq_sum hr x, one_div_mul_eq_div]

private lemma abs_abs_rpow_sub_two_mul {r : ℝ} (hr : 1 < r) (u : ℝ) :
    |(|u| ^ (r - 2) * u)| = |u| ^ (r - 1) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Real.zero_rpow (sub_ne_zero.mpr hr.ne')]
  · have hpos : 0 < |u| := abs_pos.mpr hu
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    calc
      |u| ^ (r - 2) * |u| = |u| ^ (r - 2) * |u| ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = |u| ^ (r - 2 + 1) := (Real.rpow_add hpos (r - 2) 1).symm
      _ = |u| ^ (r - 1) := by ring_nf

private lemma continuous_abs_rpow_sub_two_mul {r : ℝ} (hr : 1 < r) :
    Continuous (fun u : ℝ ↦ |u| ^ (r - 2) * u) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · rw [ContinuousAt, abs_zero, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun x : ℝ ↦ ‖|x| ^ (r - 2) * x‖) = fun x : ℝ ↦ |x| ^ (r - 1) := by
      ext x
      rw [Real.norm_eq_abs, abs_abs_rpow_sub_two_mul hr x]
    rw [heq]
    have hcont : Continuous (fun x : ℝ ↦ |x| ^ (r - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hr.le)
    simpa [Real.zero_rpow (sub_ne_zero.mpr hr.ne')] using (hcont.tendsto 0)
  · exact ((continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr hu))).mul continuousAt_id)

private lemma abs_rpow_sub_two_mul_of_nonneg {r t : ℝ} (hr : 1 < r) (ht : 0 ≤ t) :
    |t| ^ (r - 2) * t = t ^ (r - 1) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [Real.zero_rpow (sub_ne_zero.mpr hr.ne')]
  · rw [abs_of_pos hpos, show r - 1 = (r - 2) + 1 by ring, Real.rpow_add_one hpos.ne']

private lemma abs_rpow_sub_two_mul_of_neg {r t : ℝ} (ht : t < 0) :
    |t| ^ (r - 2) * t = -((-t) ^ (r - 1)) := by
  have hpos : 0 < -t := neg_pos.mpr ht
  rw [abs_of_neg ht, show r - 1 = (r - 2) + 1 by ring, Real.rpow_add_one hpos.ne']
  ring

private lemma strictMono_abs_rpow_sub_two_mul {r : ℝ} (hr : 1 < r) :
    StrictMono (fun u : ℝ ↦ |u| ^ (r - 2) * u) := by
  have hsm := Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hr)
  intro a b hab
  dsimp only
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [abs_rpow_sub_two_mul_of_nonneg hr ha, abs_rpow_sub_two_mul_of_nonneg hr hb]
    exact hsm ha hb hab
  · linarith
  · rw [abs_rpow_sub_two_mul_of_neg ha, abs_rpow_sub_two_mul_of_nonneg hr hb]
    have hlt : -((-a) ^ (r - 1)) < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr ha) _)
    exact hlt.trans_le (Real.rpow_nonneg hb _)
  · rw [abs_rpow_sub_two_mul_of_neg ha, abs_rpow_sub_two_mul_of_neg hb, neg_lt_neg_iff]
    exact hsm (neg_pos.mpr hb).le (neg_pos.mpr ha).le (neg_lt_neg hab)

private lemma abs_rpow_sub_two_mul_comp {r : ℝ} (hr : 1 < r) (t : ℝ) :
    let s : ℝ := r / (r - 1)
    |(|t| ^ (r - 2) * t)| ^ (s - 2) * (|t| ^ (r - 2) * t) = t := by
  intro s
  have hs : 1 < s := dualExponent_gt_one hr
  have hr1 : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
  have hexp : (r - 1) * (s - 1) = 1 := by dsimp [s]; field_simp [hr1]; ring
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_rpow_sub_two_mul_of_neg ht, abs_rpow_sub_two_mul_of_neg
      (neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr ht) _)),
      neg_neg, ← Real.rpow_mul (neg_pos.mpr ht).le, hexp, Real.rpow_one, neg_neg]
  · simp
  · rw [abs_rpow_sub_two_mul_of_nonneg hr ht.le,
      abs_rpow_sub_two_mul_of_nonneg hs (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, hexp, Real.rpow_one]

/-- Scalar derivative of `u ↦ |u| ^ r / r` at every `t : ℝ` for `1 < r`, including `t = 0`. -/
theorem hasDerivAt_abs_rpow_div (r : ℝ) (hr : 1 < r) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ r / r) (|t| ^ (r - 2) * t) t := by
  have hr0 : r ≠ 0 := by linarith
  have hne : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (fun u : ℝ ↦ |u| ^ r / r) (|x| ^ (r - 2) * x) x := fun x hx ↦ by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hev : (fun u : ℝ ↦ |u| ^ r / r) =ᶠ[𝓝 x] fun u : ℝ ↦ (-u) ^ r / r :=
        Filter.Eventually.mono (Iio_mem_nhds hlt) fun u hu ↦ by dsimp only; rw [abs_of_neg hu]
      have hneg : HasDerivAt (fun u : ℝ ↦ (-u) ^ r / r)
          ((r * (-x) ^ (r - 1) * (-1)) / r) x :=
        ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hlt).ne')).comp x
          (hasDerivAt_neg x)).div_const r
      have hval : (r * (-x) ^ (r - 1) * (-1)) / r = |x| ^ (r - 2) * x := by
        rw [abs_rpow_sub_two_mul_of_neg hlt]; field_simp [hr0]
      exact (hneg.congr_of_eventuallyEq hev).congr_deriv hval
    · have hev : (fun u : ℝ ↦ |u| ^ r / r) =ᶠ[𝓝 x] fun u : ℝ ↦ u ^ r / r :=
        Filter.Eventually.mono (Ioi_mem_nhds hgt) fun u hu ↦ by dsimp only; rw [abs_of_pos hu]
      have hpos : HasDerivAt (fun u : ℝ ↦ u ^ r / r) ((r * x ^ (r - 1)) / r) x :=
        (Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).div_const r
      have hval : (r * x ^ (r - 1)) / r = |x| ^ (r - 2) * x := by
        rw [abs_rpow_sub_two_mul_of_nonneg hr hgt.le, mul_div_cancel_left₀ _ hr0]
      exact (hpos.congr_of_eventuallyEq hev).congr_deriv hval
  rcases eq_or_ne t 0 with rfl | ht
  · have hfcont : ContinuousAt (fun u : ℝ ↦ |u| ^ r / r) 0 :=
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const r).continuousAt
    exact hasDerivAt_of_hasDerivAt_of_ne (g := fun u : ℝ ↦ |u| ^ (r - 2) * u)
      hne hfcont (continuous_abs_rpow_sub_two_mul hr).continuousAt
  · exact hne t ht

/-- The Fréchet gradient of `powerGenerator r` at `x` as a continuous linear functional on
`PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)`. -/
noncomputable def powerGradCLM (r : ℝ) {d : ℕ}
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    StrongDual ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :=
  ∑ j : Fin d, (|x j| ^ (r - 2) * x j) • PiLp.proj (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) j

/-- Coordinate evaluation formula for `powerGradCLM`. -/
@[simp, grind =]
theorem powerGradCLM_apply (r : ℝ) {d : ℕ}
    (x y : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    powerGradCLM r x y = ∑ j : Fin d, (|x j| ^ (r - 2) * x j) * y j := by
  simp [powerGradCLM, smul_eq_mul]

/-- Continuity of `x ↦ powerGradCLM r x` for `1 < r`. -/
theorem continuous_powerGradCLM {r : ℝ} (hr : 1 < r) {d : ℕ} :
    Continuous (powerGradCLM r (d := d)) := by
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact ((continuous_abs_rpow_sub_two_mul hr).comp
    (PiLp.continuous_apply (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) j)).smul continuous_const

/-- Fréchet differentiability of `powerGenerator r` with derivative `powerGradCLM r x`. -/
theorem hasFDerivAt_powerGenerator {r : ℝ} (hr : 1 < r) {d : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    HasFDerivAt (powerGenerator r) (powerGradCLM r x) x := by
  have heq : (fun y : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) ↦
      ∑ j : Fin d, |y j| ^ r / r) = powerGenerator r := by
    ext y
    rw [powerGenerator_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div_mul_eq_div]
  rw [← heq]
  have hterm : ∀ j : Fin d, HasFDerivAt
      (fun y : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) ↦ |y j| ^ r / r)
      ((|x j| ^ (r - 2) * x j) •
        PiLp.proj (ENNReal.ofReal r) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) j) x := by
    intro j
    have hcomp := (hasDerivAt_abs_rpow_div r hr (x j)).comp_hasFDerivAt x
      (PiLp.proj (ENNReal.ofReal r) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) j).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [mul_comm]
  exact HasFDerivAt.fun_sum fun j _ ↦ hterm j

/-- `fderiv` evaluation formula for `powerGenerator r`. -/
theorem fderiv_powerGenerator_apply {r : ℝ} (hr : 1 < r) {d : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    (x y : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    fderiv ℝ (powerGenerator r) x y = ∑ j : Fin d, (|x j| ^ (r - 2) * x j) * y j := by
  rw [(hasFDerivAt_powerGenerator hr x).fderiv, powerGradCLM_apply]

/-- Inverse gradient map `(∇ f_r^*)` for `s = r / (r - 1)`, mapping a dual functional `xStar` to
the vector with coordinates `|xStar (e_j)| ^ (s - 2) * xStar (e_j)`. -/
noncomputable def powerDualGrad (r : ℝ) {d : ℕ}
    (xStar : StrongDual ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))) :
    PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) :=
  let s : ℝ := r / (r - 1)
  WithLp.toLp (ENNReal.ofReal r) fun j : Fin d ↦
    |xStar (PiLp.single (ENNReal.ofReal r) j (1 : ℝ))| ^ (s - 2) *
      xStar (PiLp.single (ENNReal.ofReal r) j (1 : ℝ))

/-- Coordinate evaluation formula for `powerDualGrad`. -/
@[simp, grind =]
theorem powerDualGrad_apply (r : ℝ) {d : ℕ}
    (xStar : StrongDual ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))) (j : Fin d) :
    powerDualGrad r xStar j =
      |xStar (PiLp.single (ENNReal.ofReal r) j (1 : ℝ))| ^ (r / (r - 1) - 2) *
        xStar (PiLp.single (ENNReal.ofReal r) j (1 : ℝ)) := by
  rfl

/-- Continuity of `powerDualGrad r` for `1 < r`. -/
theorem continuous_powerDualGrad {r : ℝ} (hr : 1 < r) {d : ℕ} [Fact (1 ≤ ENNReal.ofReal r)] :
    Continuous (powerDualGrad r (d := d)) := by
  have hs : 1 < r / (r - 1) := dualExponent_gt_one hr
  have hpi : Continuous (fun xStar : StrongDual ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) ↦
      fun j : Fin d ↦ powerDualGrad r xStar j) := by
    refine continuous_pi fun j ↦ ?_
    have hev : Continuous
        (fun xStar : StrongDual ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) ↦
          xStar (PiLp.single (ENNReal.ofReal r) j (1 : ℝ))) :=
      continuous_id.clm_apply continuous_const
    exact (continuous_abs_rpow_sub_two_mul hs).comp hev
  exact (PiLp.continuous_toLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)).comp hpi

private lemma piLp_eq_sum_single {p : ℝ≥0∞} {d : ℕ}
    (y : PiLp p (fun _ : Fin d ↦ ℝ)) :
    y = ∑ j : Fin d, y j • PiLp.single p j (1 : ℝ) := by
  ext i
  simp [WithLp.ofLp_sum, Finset.sum_apply, PiLp.ofLp_single, Pi.single_apply]

/-- Right inverse property: `powerGradCLM r (powerDualGrad r xStar) = xStar`. -/
@[simp]
theorem powerGradCLM_powerDualGrad {r : ℝ} (hr : 1 < r) {d : ℕ}
    (xStar : StrongDual ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))) :
    powerGradCLM r (powerDualGrad r xStar) = xStar := by
  ext y
  rw [powerGradCLM_apply]
  have hy : xStar y = ∑ j : Fin d, xStar (PiLp.single (ENNReal.ofReal r) j (1 : ℝ)) * y j := by
    conv_lhs => rw [piLp_eq_sum_single y]
    simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [hy]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [powerDualGrad_apply]
  have hs : 1 < r / (r - 1) := dualExponent_gt_one hr
  have hinv := abs_rpow_sub_two_mul_comp hs (xStar (PiLp.single (ENNReal.ofReal r) j (1 : ℝ)))
  have hrr : (r / (r - 1)) / (r / (r - 1) - 1) = r := by
    have hr1 : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
    field_simp [hr1]
    ring
  rw [hrr] at hinv
  rw [hinv]

/-- Left inverse property: `powerDualGrad r (powerGradCLM r x) = x`. -/
@[simp]
theorem powerDualGrad_powerGradCLM {r : ℝ} (hr : 1 < r) {d : ℕ}
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    powerDualGrad r (powerGradCLM r x) = x := by
  ext j
  rw [powerDualGrad_apply, powerGradCLM_apply]
  have hsum : ∑ i : Fin d,
      (|x i| ^ (r - 2) * x i) *
        (PiLp.single (ENNReal.ofReal r) j (1 : ℝ) :
          PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) i =
      |x j| ^ (r - 2) * x j := by
    simp
  rw [hsum]
  exact abs_rpow_sub_two_mul_comp hr (x j)

private lemma powerGradCLM_apply_self {r : ℝ} (hr : 1 < r) {d : ℕ}
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    powerGradCLM r x x = ‖x‖ ^ r := by
  rw [powerGradCLM_apply, piLp_norm_rpow_eq_sum hr x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne (x j) 0 with h0 | hne
  · simp [h0, Real.zero_rpow (by linarith : r ≠ 0)]
  · have hpos : 0 < |x j| := abs_pos.mpr hne
    have hsq : x j * x j = |x j| ^ (2 : ℝ) := by rw [← sq, ← sq_abs, Real.rpow_two]
    rw [mul_assoc, hsq, ← Real.rpow_add hpos]; ring_nf

private lemma abs_powerGradCLM_apply_le {r : ℝ} (hr : 1 < r) {d : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    (x y : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    |powerGradCLM r x y| ≤ ‖x‖ ^ (r - 1) * ‖y‖ := by
  set s : ℝ := r / (r - 1)
  have hrs : Real.HolderConjugate s r := (real_holderConjugate hr).symm
  have hs0 : 0 < s := by linarith [dualExponent_gt_one hr]
  have hr0 : 0 < r := by linarith
  have hmul : (r - 1) * s = r := by dsimp [s]; field_simp [(sub_pos.mpr hr).ne']
  have hdiv : r / s = r - 1 := by conv_lhs => rw [← hmul]; exact mul_div_cancel_right₀ _ hs0.ne'
  rw [powerGradCLM_apply]
  calc
    |∑ j : Fin d, (|x j| ^ (r - 2) * x j) * y j|
        ≤ ∑ j : Fin d, |(|x j| ^ (r - 2) * x j) * y j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |x j| ^ (r - 1) * |y j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_abs_rpow_sub_two_mul hr (x j)]
    _ ≤ (∑ j : Fin d, |(|x j| ^ (r - 1))| ^ s) ^ (1 / s) *
          (∑ j : Fin d, |(|y j|)| ^ r) ^ (1 / r) :=
        Real.inner_le_Lp_mul_Lq Finset.univ (fun j ↦ |x j| ^ (r - 1)) (fun j ↦ |y j|) hrs
    _ = ‖x‖ ^ (r - 1) * ‖y‖ := by
        have h1 : (∑ j : Fin d, |(|x j| ^ (r - 1))| ^ s) ^ (1 / s) = ‖x‖ ^ (r - 1) := by
          have hsum : ∑ j : Fin d, |(|x j| ^ (r - 1))| ^ s = ‖x‖ ^ r := by
            rw [piLp_norm_rpow_eq_sum hr x]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
                ← Real.rpow_mul (abs_nonneg _), hmul]
          rw [hsum, ← Real.rpow_mul (norm_nonneg x), mul_one_div, hdiv]
        have h2 : (∑ j : Fin d, |(|y j|)| ^ r) ^ (1 / r) = ‖y‖ := by
          have hsum : ∑ j : Fin d, |(|y j|)| ^ r = ‖y‖ ^ r := by
            rw [piLp_norm_rpow_eq_sum hr y]; simp only [abs_abs]
          rw [hsum, ← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hr0.ne', Real.rpow_one]
        rw [h1, h2]

private lemma rpow_eq_rpow_sub_one_mul {a r : ℝ} (ha : a ≠ 0) : a ^ r = a ^ (r - 1) * a := by
  have h := Real.rpow_add_one ha (r - 1)
  rwa [sub_add_cancel] at h

/-- Operator norm formula `‖powerGradCLM r x‖ = ‖x‖ ^ (r - 1)` for `1 < r`. -/
theorem norm_powerGradCLM {r : ℝ} (hr : 1 < r) {d : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    ‖powerGradCLM r x‖ = ‖x‖ ^ (r - 1) := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (norm_nonneg x) _) fun y ↦ ?_
    simpa only [Real.norm_eq_abs] using abs_powerGradCLM_apply_le hr x y
  · rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · rw [← hx0, Real.zero_rpow (sub_ne_zero.mpr hr.ne')]; exact norm_nonneg _
    · have hle : ‖x‖ ^ r ≤ ‖powerGradCLM r x‖ * ‖x‖ := by
        calc
          ‖x‖ ^ r = powerGradCLM r x x := (powerGradCLM_apply_self hr x).symm
          _ ≤ ‖powerGradCLM r x x‖ := Real.le_norm_self _
          _ ≤ ‖powerGradCLM r x‖ * ‖x‖ := (powerGradCLM r x).le_opNorm x
      rw [rpow_eq_rpow_sub_one_mul hxpos.ne'] at hle
      exact le_of_mul_le_mul_right hle hxpos

end PowerGeneratorAndGrad

/-! ### Admissibility of `powerGenerator` (`lem:power-generator`) -/

section Admissibility

private lemma finiteDimensional_piLp {r : ℝ} (d : ℕ) :
    FiniteDimensional ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :=
  (WithLp.linearEquiv (ENNReal.ofReal r) ℝ (Fin d → ℝ)).symm.finiteDimensional

private lemma grad_term_sub_mul_nonneg {r : ℝ} (hr : 1 < r) (a b : ℝ) :
    0 ≤ (|a| ^ (r - 2) * a - |b| ^ (r - 2) * b) * (a - b) := by
  have hmono := (strictMono_abs_rpow_sub_two_mul hr).monotone
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hab)) (sub_nonpos.mpr hab)
  · exact mul_nonneg (sub_nonneg.mpr (hmono hba)) (sub_nonneg.mpr hba)

private lemma grad_term_sub_mul_pos {r : ℝ} (hr : 1 < r) {a b : ℝ} (hab : a ≠ b) :
    0 < (|a| ^ (r - 2) * a - |b| ^ (r - 2) * b) * (a - b) := by
  have hsm := strictMono_abs_rpow_sub_two_mul hr
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hsm hlt)) (sub_neg.mpr hlt)
  · exact mul_pos (sub_pos.mpr (hsm hgt)) (sub_pos.mpr hgt)

/-- Convexity of `powerGenerator r` on `Set.univ` for `1 < r`. -/
theorem convexOn_powerGenerator {r : ℝ} (hr : 1 < r) (d : ℕ) :
    ConvexOn ℝ Set.univ (powerGenerator r (d := d)) := by
  have : Fact (1 ≤ ENNReal.ofReal r) := fact_one_le_ofReal hr
  rw [convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hasFDerivAt_powerGenerator hr x).hasFDerivWithinAt)]
  intro x _ y _
  rw [sub_apply, powerGradCLM_apply, powerGradCLM_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [show (|x j| ^ (r - 2) * x j) * (x - y) j - (|y j| ^ (r - 2) * y j) * (x - y) j =
      (|x j| ^ (r - 2) * x j - |y j| ^ (r - 2) * y j) * (x j - y j) by
    rw [PiLp.sub_apply]; ring]
  exact grad_term_sub_mul_nonneg hr (x j) (y j)

/-- Strict convexity of `powerGenerator r` on `Set.univ` for `1 < r`. -/
theorem strictConvexOn_powerGenerator {r : ℝ} (hr : 1 < r) (d : ℕ) :
    StrictConvexOn ℝ Set.univ (powerGenerator r (d := d)) := by
  have : Fact (1 ≤ ENNReal.ofReal r) := fact_one_le_ofReal hr
  rw [strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hasFDerivAt_powerGenerator hr x).hasFDerivWithinAt)]
  intro x _ y _ hxy
  rw [sub_apply, powerGradCLM_apply, powerGradCLM_apply, ← Finset.sum_sub_distrib]
  have hdiff : ∃ j₀ : Fin d, x j₀ ≠ y j₀ := by
    by_contra! h
    exact hxy (PiLp.ext h)
  obtain ⟨j₀, hj₀⟩ := hdiff
  have hterm : ∀ j : Fin d, 0 ≤ (|x j| ^ (r - 2) * x j) * (x - y) j -
      (|y j| ^ (r - 2) * y j) * (x - y) j := fun j ↦ by
    rw [show (|x j| ^ (r - 2) * x j) * (x - y) j - (|y j| ^ (r - 2) * y j) * (x - y) j =
        (|x j| ^ (r - 2) * x j - |y j| ^ (r - 2) * y j) * (x j - y j) by
      rw [PiLp.sub_apply]; ring]
    exact grad_term_sub_mul_nonneg hr (x j) (y j)
  have hpos : 0 < (|x j₀| ^ (r - 2) * x j₀) * (x - y) j₀ -
      (|y j₀| ^ (r - 2) * y j₀) * (x - y) j₀ := by
    rw [show (|x j₀| ^ (r - 2) * x j₀) * (x - y) j₀ - (|y j₀| ^ (r - 2) * y j₀) * (x - y) j₀ =
        (|x j₀| ^ (r - 2) * x j₀ - |y j₀| ^ (r - 2) * y j₀) * (x j₀ - y j₀) by
      rw [PiLp.sub_apply]; ring]
    exact grad_term_sub_mul_pos hr hj₀
  exact Finset.sum_pos' (fun j _ ↦ hterm j) ⟨j₀, Finset.mem_univ j₀, hpos⟩

private lemma subdifferential_powerGenerator_eq {r : ℝ} (hr : 1 < r) {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)] (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    TauCeti.subdifferential TauCeti.strongDualPairing
      (fun z : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) ↦ (powerGenerator r z : EReal)) x =
      {powerGradCLM r x} := by
  ext yStar
  rw [Set.mem_singleton_iff, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro hsub
    have hupper : ∀ w : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ),
        yStar w ≤ powerGradCLM r x w := fun w ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x).congr_deriv (one_smul ℝ w)
      have hf : HasFDerivAt (powerGenerator r) (powerGradCLM r x) (x + (0 : ℝ) • w) := by
        rw [zero_smul, add_zero]
        exact hasFDerivAt_powerGenerator hr x
      have htend := (hf.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
      simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul,
        inv_mul_eq_div] at htend
      refine ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall ?_))
      intro t ht
      have hle := hsub (x + t • w)
      simp only [add_sub_cancel_left, map_smul, LinearMap.smul_apply,
        TauCeti.strongDualPairing_apply, smul_eq_mul] at hle
      exact (le_div_iff₀' ht).mpr (by linarith)
    ext v
    have h1 := hupper v
    have h2 := hupper (-v)
    simp only [map_neg] at h2
    linarith
  · rintro rfl x'
    have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun z _ ↦ (hasFDerivAt_powerGenerator hr z).hasFDerivWithinAt)).mp
      (convexOn_powerGenerator hr d) x' (Set.mem_univ x') x (Set.mem_univ x)
    rwa [TauCeti.strongDualPairing_apply]

/-- `powerGenerator r` satisfies the Bauschke–Borwein–Combettes Legendre condition
`IsLegendreBanach` on `PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)`. -/
theorem isLegendreBanach_powerGenerator {r : ℝ} (hr : 1 < r) (d : ℕ)
    [Fact (1 ≤ ENNReal.ofReal r)] :
    IsLegendreBanach (powerGenerator r (d := d)) := by
  rw [isLegendreBanach_iff]
  dsimp only
  have hsub_eq := fun x ↦ subdifferential_powerGenerator_eq hr (d := d) x
  refine ⟨fun x ↦ by rw [hsub_eq x]; exact Set.subsingleton_singleton, ?_, ?_, ?_⟩
  · intro x _
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ _)]
    refine ⟨(‖x‖ + 1) ^ (r - 1), ?_⟩
    rintro yStar hyStar
    simp only [Set.mem_iUnion, exists_prop] at hyStar
    obtain ⟨z, hz_ball, hyStar_mem⟩ := hyStar
    rw [hsub_eq z, Set.mem_singleton_iff] at hyStar_mem
    subst hyStar_mem
    rw [Metric.mem_closedBall, dist_zero_right, norm_powerGradCLM hr]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_ball
    have hz_norm : ‖z‖ ≤ ‖x‖ + 1 := by
      have htri := norm_add_le (z - x) x; rw [sub_add_cancel] at htri; linarith
    exact Real.rpow_le_rpow (norm_nonneg z) hz_norm (sub_pos.mpr hr).le
  · intro xStar _
    refine ⟨Metric.closedBall xStar 1, Metric.closedBall_mem_nhds xStar zero_lt_one, ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall
      (0 : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))]
    refine ⟨(‖xStar‖ + 1) ^ (1 / (r - 1)), fun x hx ↦ ?_⟩
    rcases hx with ⟨yStar, hyStar_ball, hyStar_mem⟩
    rw [hsub_eq x, Set.mem_singleton_iff] at hyStar_mem
    rw [Metric.mem_closedBall, dist_eq_norm] at hyStar_ball
    have hy_norm : ‖powerGradCLM r x‖ ≤ ‖xStar‖ + 1 := by
      rw [← hyStar_mem]
      have htri := norm_add_le (yStar - xStar) xStar; rw [sub_add_cancel] at htri; linarith
    rw [norm_powerGradCLM hr] at hy_norm
    rw [Metric.mem_closedBall, dist_zero_right]
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    calc
      ‖x‖ = (‖x‖ ^ (r - 1)) ^ (1 / (r - 1)) := by
          rw [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hr1.ne', Real.rpow_one]
      _ ≤ (‖xStar‖ + 1) ^ (1 / (r - 1)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg x) _) hy_norm (by positivity)
  · intro C hC _
    exact ⟨hC, fun x _ y _ hxy a b ha hb hab ↦
      (strictConvexOn_powerGenerator hr d).2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab⟩

/-- Strong coercivity of `powerGenerator r` for `1 < r`. -/
theorem isStronglyCoercive_powerGenerator {r : ℝ} (hr : 1 < r) (d : ℕ)
    [Fact (1 ≤ ENNReal.ofReal r)] :
    IsStronglyCoercive (powerGenerator r (d := d)) := by
  rw [isStronglyCoercive_iff]
  intro M
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  refine ⟨max 1 ((r * max M 0) ^ (1 / (r - 1))), fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hpow : r * max M 0 ≤ ‖x‖ ^ (r - 1) := by
    have hle : (r * max M 0) ^ (1 / (r - 1)) ≤ ‖x‖ := (le_max_right _ _).trans hx
    have hnn : 0 ≤ r * max M 0 := mul_nonneg hr0.le (le_max_right _ _)
    calc
      r * max M 0 = ((r * max M 0) ^ (1 / (r - 1))) ^ (r - 1) := by
          rw [← Real.rpow_mul hnn, one_div_mul_cancel hr1.ne', Real.rpow_one]
      _ ≤ ‖x‖ ^ (r - 1) := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hle hr1.le
  have hM : M * r ≤ ‖x‖ ^ (r - 1) := by nlinarith [le_max_left M 0]
  have hmul : M * (r * ‖x‖) ≤ ‖x‖ ^ (r - 1) * ‖x‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hM hx_pos.le]
  have hsplit := (rpow_eq_rpow_sub_one_mul (r := r) hx_pos.ne').symm
  rw [powerGenerator_eq_norm_rpow_div hr x, le_div_iff₀ hr0]
  linarith

/-- Boundedness of `powerGenerator r` on closed balls for `1 < r`. -/
theorem isBounded_image_powerGenerator {r : ℝ} (hr : 1 < r) (d : ℕ)
    [Fact (1 ≤ ENNReal.ofReal r)] (R : ℝ) :
    Bornology.IsBounded (powerGenerator r (d := d) '' Metric.closedBall 0 R) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨(max R 0) ^ r / r, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    powerGenerator_eq_norm_rpow_div hr]
  have hr0 : 0 < r := by linarith
  rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg x) _) hr0.le)]
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg x) (hx.trans (le_max_left R 0)) hr0.le) hr0.le

/-- Uniform Fréchet differentiability of `powerGenerator r` on bounded subsets for `1 < r`. -/
theorem isUniformlyFDerivOnBounded_powerGenerator {r : ℝ} (hr : 1 < r) (d : ℕ)
    [Fact (1 ≤ ENNReal.ofReal r)] :
    IsUniformlyFDerivOnBounded (powerGenerator r (d := d)) := by
  rw [isUniformlyFDerivOnBounded_iff]
  refine ⟨fun x ↦ (hasFDerivAt_powerGenerator hr x).differentiableAt, fun R _ ε hε ↦ ?_⟩
  have : FiniteDimensional ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :=
    finiteDimensional_piLp d
  have hcomp : IsCompact (Metric.closedBall
      (0 : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) (R + 1)) := isCompact_closedBall _ _
  have huc : UniformContinuousOn (powerGradCLM r (d := d)) (Metric.closedBall 0 (R + 1)) :=
    hcomp.uniformContinuousOn_of_continuous (continuous_powerGradCLM hr).continuousOn
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min 1 (δ₁ / 2), lt_min zero_lt_one (half_pos hδ₁), fun x hx h hh ↦ ?_⟩
  set δ : ℝ := min 1 (δ₁ / 2)
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hbound : ∀ z ∈ Metric.closedBall x δ,
      ‖powerGradCLM r z - powerGradCLM r x‖ ≤ ε := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hz_ball : z ∈ Metric.closedBall
        (0 : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri := norm_add_le (z - x) x; rw [sub_add_cancel] at htri
      linarith [min_le_left (1 : ℝ) (δ₁ / 2)]
    have hx_ball : x ∈ Metric.closedBall
        (0 : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hdist : dist z x < δ₁ := by
      rw [dist_eq_norm]
      exact hz.trans_lt ((min_le_right 1 (δ₁ / 2)).trans_lt (half_lt_self hδ₁))
    rw [← dist_eq_norm]; exact (hclose z hz_ball x hx_ball hdist).le
  have hxh_mem : x + h ∈ Metric.closedBall x δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh
  have hmvt := (convex_closedBall x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := powerGenerator r) (f' := powerGradCLM r) (φ := powerGradCLM r x) (C := ε)
    (fun z _ ↦ (hasFDerivAt_powerGenerator hr z).hasFDerivWithinAt) hbound
    (Metric.mem_closedBall_self (lt_min zero_lt_one (half_pos hδ₁)).le) hxh_mem
  rw [(hasFDerivAt_powerGenerator hr x).fderiv]
  rwa [add_sub_cancel_left, Real.norm_eq_abs] at hmvt

/-- Uniform convexity of `powerGenerator r` on bounded subsets for `1 < r`. -/
theorem isUniformlyConvexOnBounded_powerGenerator {r : ℝ} (hr : 1 < r) (d : ℕ)
    [Fact (1 ≤ ENNReal.ofReal r)] :
    IsUniformlyConvexOnBounded (powerGenerator r (d := d)) := by
  rw [isUniformlyConvexOnBounded_iff]
  intro R _ ε hε
  have : FiniteDimensional ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :=
    finiteDimensional_piLp d
  let E := PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)
  let B : Set E := Metric.closedBall 0 R
  let K : Set (E × E) := (B ×ˢ B) ∩ {p : E × E | ε ≤ ‖p.1 - p.2‖}
  have hclosed : IsClosed {p : E × E | ε ≤ ‖p.1 - p.2‖} :=
    isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm
  have hK : IsCompact K := ((isCompact_closedBall (0 : E) R).prod
    (isCompact_closedBall (0 : E) R)).inter_right hclosed
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, one_pos, fun x hx y hy hxy ↦ ?_⟩
    exact (Set.eq_empty_iff_forall_notMem.mp hK_empty (x, y) ⟨⟨hx, hy⟩, hxy⟩).elim
  · let gap : E × E → ℝ := fun p ↦
      (1 / 2 : ℝ) * powerGenerator r p.1 + (1 / 2 : ℝ) * powerGenerator r p.2 -
        powerGenerator r ((1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.2)
    have hf_cont : Continuous (powerGenerator r (d := d)) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (hasFDerivAt_powerGenerator hr x).differentiableAt.continuousAt
    have hgap_cont : Continuous gap :=
      ((continuous_const.mul (hf_cont.comp continuous_fst)).add
        (continuous_const.mul (hf_cont.comp continuous_snd))).sub
        (hf_cont.comp ((continuous_fst.const_smul (1 / 2 : ℝ)).add
          (continuous_snd.const_smul (1 / 2 : ℝ))))
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hK_ne hgap_cont.continuousOn
    have hp₀_ne : p₀.1 ≠ p₀.2 := fun heq ↦ by
      have hsep : ε ≤ ‖p₀.1 - p₀.2‖ := hp₀.2
      rw [heq, sub_self, norm_zero] at hsep; linarith
    have hstrict := (strictConvexOn_powerGenerator hr d).2 (Set.mem_univ p₀.1)
      (Set.mem_univ p₀.2) hp₀_ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict
    refine ⟨gap p₀, sub_pos.mpr hstrict, fun x hx y hy hxy ↦ ?_⟩
    have hle : gap p₀ ≤ gap (x, y) := hmin ⟨⟨hx, hy⟩, hxy⟩
    dsimp [gap] at hle ⊢; linarith

/-- Explicit Hölder lower bound on the Bregman divergence of `powerGenerator r`
(paper Section 5.2, lines 759–763): for `s = r / (r - 1)`,
`(1 / s) * ‖y‖ ^ r - ‖x‖ * ‖y‖ ^ (r - 1) + (1 / r) * ‖x‖ ^ r ≤ bregmanDivergence ...`. -/
theorem bregmanDivergence_powerGenerator_ge {r : ℝ} (hr : 1 < r) {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)] (x y : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    (1 / (r / (r - 1))) * ‖y‖ ^ r - ‖x‖ * ‖y‖ ^ (r - 1) + (1 / r) * ‖x‖ ^ r ≤
      bregmanDivergence (powerGenerator r) x y := by
  have hr0 : r ≠ 0 := by linarith
  have h1s : 1 / (r / (r - 1)) = (r - 1) / r := by field_simp [hr0]
  rw [(hasFDerivAt_powerGenerator hr y).bregmanDivergence_eq x,
    powerGenerator_eq_norm_rpow_div hr x, powerGenerator_eq_norm_rpow_div hr y,
    map_sub, powerGradCLM_apply_self hr y]
  have hhold : powerGradCLM r y x ≤ ‖x‖ * ‖y‖ ^ (r - 1) :=
    (le_abs_self _).trans ((abs_powerGradCLM_apply_le hr y x).trans_eq (mul_comm _ _))
  have hid : ‖x‖ ^ r / r - ‖y‖ ^ r / r - (powerGradCLM r y x - ‖y‖ ^ r) =
      (r - 1) / r * ‖y‖ ^ r - powerGradCLM r y x + (1 / r) * ‖x‖ ^ r := by
    field_simp [hr0]; ring
  rw [hid, h1s]; linarith

/-- Boundedness of right Bregman sublevel sets `{y | D_{f_r}(x, y) ≤ a}` for `1 < r`. -/
theorem isBounded_rightSublevel_powerGenerator {r : ℝ} (hr : 1 < r) {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)] (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))
    {a : ℝ} (ha : 0 < a) :
    Bornology.IsBounded {y : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) |
      bregmanDivergence (powerGenerator r) x y ≤ a} := by
  rw [Metric.isBounded_iff_subset_closedBall
    (0 : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))]
  set s : ℝ := r / (r - 1)
  have hs0 : 0 < s := by linarith [dualExponent_gt_one hr]
  have hr0 : 0 < r := by linarith
  refine ⟨max (2 * s * ‖x‖) ((2 * s * a) ^ (1 / r)), fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hsmall : ‖y‖ ≤ 2 * s * ‖x‖
  · exact hsmall.trans (le_max_left _ _)
  · push Not at hsmall
    have hy_pos : 0 < ‖y‖ := (mul_nonneg (by positivity) (norm_nonneg x)).trans_lt hsmall
    have hlow : (1 / s) * ‖y‖ ^ r - ‖x‖ * ‖y‖ ^ (r - 1) + (1 / r) * ‖x‖ ^ r ≤
        bregmanDivergence (powerGenerator r) x y := bregmanDivergence_powerGenerator_ge hr x y
    have hx_nonneg : 0 ≤ (1 / r) * ‖x‖ ^ r :=
      mul_nonneg (one_div_nonneg.mpr hr0.le) (Real.rpow_nonneg (norm_nonneg x) r)
    have hsub_le : (1 / s) * ‖y‖ ^ r - ‖x‖ * ‖y‖ ^ (r - 1) ≤ a := by
      linarith [show bregmanDivergence (powerGenerator r) x y ≤ a from hy]
    have hx_le : ‖x‖ ≤ ‖y‖ / (2 * s) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hcross : ‖x‖ * ‖y‖ ^ (r - 1) ≤ (1 / (2 * s)) * ‖y‖ ^ r := by
      have hmul := mul_le_mul_of_nonneg_right hx_le (Real.rpow_nonneg hy_pos.le (r - 1))
      rw [div_mul_eq_mul_div, mul_comm ‖y‖ _, ← rpow_eq_rpow_sub_one_mul hy_pos.ne',
        ← one_div_mul_eq_div] at hmul
      exact hmul
    have hhalf : (1 / (2 * s)) * ‖y‖ ^ r ≤ a := by
      linarith [show (1 / s) * ‖y‖ ^ r - (1 / (2 * s)) * ‖y‖ ^ r = (1 / (2 * s)) * ‖y‖ ^ r by
        field_simp [hs0.ne']; ring]
    have hpow_le : ‖y‖ ^ r ≤ 2 * s * a := by
      linarith [mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * s),
        show (2 * s) * ((1 / (2 * s)) * ‖y‖ ^ r) = ‖y‖ ^ r by field_simp [hs0.ne']]
    have h2sa_nn : 0 ≤ 2 * s * a := (mul_pos (mul_pos two_pos hs0) ha).le
    refine le_trans ?_ (le_max_right _ _)
    rw [← Real.rpow_le_rpow_iff hy_pos.le (Real.rpow_nonneg h2sa_nn _) hr0,
      ← Real.rpow_mul h2sa_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]
    exact hpow_le

/-- **Lemma**: for every `1 < r` and `d : ℕ`, the power-type
potential `powerGenerator r (d := d)` on `PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)` is an
admissible Bregman generator (`IsAdmissibleBregmanGenerator`). -/
theorem isAdmissibleBregmanGenerator_powerGenerator {r : ℝ} (hr : 1 < r) (d : ℕ)
    [Fact (1 ≤ ENNReal.ofReal r)] :
    IsAdmissibleBregmanGenerator (powerGenerator r (d := d)) := by
  rw [isAdmissibleBregmanGenerator_iff]
  exact ⟨convexOn_powerGenerator hr d,
    isLegendreBanach_powerGenerator hr d,
    isStronglyCoercive_powerGenerator hr d,
    isBounded_image_powerGenerator hr d,
    isUniformlyFDerivOnBounded_powerGenerator hr d,
    isUniformlyConvexOnBounded_powerGenerator hr d,
    fun x _ hr_pos ↦ isBounded_rightSublevel_powerGenerator hr x hr_pos⟩

end Admissibility

end Papers.arxiv_2606_00528
