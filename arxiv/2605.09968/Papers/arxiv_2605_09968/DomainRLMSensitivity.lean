module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_09968.DomainRLM

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: RLM Gramian Coverage and Sensitivity

This module formalizes the second-moment commutator Gramian coverage and local order-gap
sensitivity analysis for Recursive Language Models from Section 4.9 ("Recursive Language Models")
of Debashis Guha's preprint *"Consolidation-Expansion Operator Mechanics: A Unified Framework for
Adaptive Learning"* (`arXiv:2605.09968v2`), inside `namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **Gramian Coverage**:
   - `pos_integral_commutator_of_atom_coverage`, `exists_gramian_lower_bound_of_pos`, and
     `exists_rlm_gramian_lower_bound_of_atom_coverage`.
2. **Local and Linear Order-Gap Sensitivity**:
   - `abs_orderGap_sub_norm_commutatorJacobian_le_of_affine`,
     `rlm_local_orderGap_sensitivity`, `rlm_local_orderGap_sensitivity_of_atom_coverage`,
     and `rlm_linear_orderGap_sensitivity`.
3. **Concrete Witness**:
   - `rlm_finTwo_linear_witness`: explicit two-dimensional witness on `EuclideanSpace ℝ (Fin 2)`
     demonstrating neutral eigenvalue `1` along `M`, strict contraction along `Mᗮ`, exact
     first-moment commutator cancellation (`𝔼_e[Σ_e] = 0`), positive commutator Gramian
     (`μ₁ = 1 / 2`), and linear order-gap sensitivity on `Mᗮ`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 (`sec:theory_domains`, *Recursive Language Models*, lines 1889--1947) and
    Remark `rem:second_moment` (Section 4.2):
    `pos_integral_commutator_of_atom_coverage`, `exists_gramian_lower_bound_of_pos`,
    `exists_rlm_gramian_lower_bound_of_atom_coverage`,
    `abs_orderGap_sub_norm_commutatorJacobian_le_of_affine`, `rlm_local_orderGap_sensitivity`,
    `rlm_local_orderGap_sensitivity_of_atom_coverage`, `rlm_linear_orderGap_sensitivity`,
    `rlm_finTwo_linear_witness`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_09968

/-! ### Section 4.9: Second-Moment Gramian Coverage and Local Sensitivity -/

section GramianCoverageSensitivity

/-- Positive-probability atom coverage implies strict positivity of the commutator second moment
`0 < ∫ e, ‖β • commutatorJacobian M.starProjection (e_add e) v‖ ^ 2 ∂μE`. -/
theorem pos_integral_commutator_of_atom_coverage {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection]
    [MeasurableSpace E] [MeasurableSingletonClass E] (μE : Measure E) [IsFiniteMeasure μE]
    (e_add : E → (X →L[ℝ] X)) {β : ℝ} (hβ : β ≠ 0) {v : X}
    (hint : Integrable (fun e ↦ ‖β • commutatorJacobian M.starProjection (e_add e) v‖ ^ 2) μE)
    (hcov : ∃ e : E, 0 < μE {e} ∧ commutatorJacobian M.starProjection (e_add e) v ≠ 0) :
    0 < ∫ e, ‖β • commutatorJacobian M.starProjection (e_add e) v‖ ^ 2 ∂μE := by
  obtain ⟨e₀, hμ0, hne⟩ := hcov
  have hval_pos : 0 < ‖β • commutatorJacobian M.starProjection (e_add e₀) v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero hβ hne))
  have hμ_real : 0 < (μE {e₀}).toReal :=
    ENNReal.toReal_pos hμ0.ne' (measure_ne_top μE {e₀})
  let ind : E → ℝ := Set.indicator {e₀}
    (fun _ ↦ ‖β • commutatorJacobian M.starProjection (e_add e₀) v‖ ^ 2)
  have hind_le : ind ≤ᵐ[μE] fun e ↦
      ‖β • commutatorJacobian M.starProjection (e_add e) v‖ ^ 2 :=
    Filter.Eventually.of_forall fun e ↦ by
      by_cases he : e = e₀
      · subst he; simp [ind]
      · simp [ind, he]
  have hind_val : ∫ e, ind e ∂μE =
      (μE {e₀}).toReal * ‖β • commutatorJacobian M.starProjection (e_add e₀) v‖ ^ 2 := by
    rw [MeasureTheory.integral_indicator (measurableSet_singleton e₀), setIntegral_const,
      smul_eq_mul, measureReal_def]
  have hpos_ind : 0 < ∫ e, ind e ∂μE := by rw [hind_val]; positivity
  exact hpos_ind.trans_le
    (integral_mono_ae ((integrable_const _).indicator (measurableSet_singleton e₀)) hint hind_le)

/-- Compactness on the unit sphere of a finite-dimensional subspace `V` turns pointwise positivity
of `⟪v, G v⟫` into a uniform coercive lower bound `μ₁ > 0`. -/
theorem exists_gramian_lower_bound_of_pos {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace E] (comm : E → (X →L[ℝ] X)) (μE : Measure E)
    (h_int : ∀ x, Integrable (fun e ↦ ((comm e).adjoint.comp (comm e)) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x, ‖∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE‖ ≤ C * ‖x‖)
    (V : Submodule ℝ X)
    (hpos : ∀ v ∈ V, v ≠ 0 → 0 < ∫ e, ‖comm e v‖ ^ 2 ∂μE) :
    ∃ μ₁ > 0, ∀ v ∈ V, μ₁ ^ 2 * ‖v‖ ^ 2 ≤ ∫ e, ‖comm e v‖ ^ 2 ∂μE := by
  by_cases hV : V = ⊥
  · refine ⟨1, one_pos, fun v hv ↦ ?_⟩
    rw [hV, Submodule.mem_bot] at hv; subst hv; simp
  · obtain ⟨w, hwV, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let w₀ : V := ⟨‖w‖⁻¹ • w, V.smul_mem _ hwV⟩
    have hS_ne : (Metric.sphere (0 : V) 1).Nonempty := ⟨w₀, by
      rw [Metric.mem_sphere, dist_zero_right]
      change ‖‖w‖⁻¹ • w‖ = 1
      simp [norm_smul, inv_mul_cancel₀ hnw.ne']⟩
    let G := rlmCommutatorGramian comm μE h_int h_bound
    let q : V → ℝ := fun v ↦ ⟪(v : X), G (v : X)⟫_ℝ
    have hq_eq : ∀ v : V, q v = ∫ e, ‖comm e (v : X)‖ ^ 2 ∂μE := fun v ↦
      inner_rlmCommutatorGramian_self_eq comm μE h_int h_bound (v : X)
    have hq_cont : Continuous q :=
      continuous_subtype_val.inner (G.continuous.comp continuous_subtype_val)
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : V) 1).exists_isMinOn hS_ne hq_cont.continuousOn
    have hv₀_norm : ‖(v₀ : X)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
    have hv₀_ne : (v₀ : X) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
    have hm_pos : 0 < q v₀ := (hq_eq v₀).symm ▸ hpos (v₀ : X) v₀.prop hv₀_ne
    refine ⟨Real.sqrt (q v₀), Real.sqrt_pos.mpr hm_pos, fun v hvV ↦ ?_⟩
    rw [Real.sq_sqrt hm_pos.le]
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : V := ⟨‖v‖⁻¹ • v, V.smul_mem _ hvV⟩
      have hu_mem : u ∈ Metric.sphere (0 : V) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]; change ‖‖v‖⁻¹ • v‖ = 1
        simp [norm_smul, inv_mul_cancel₀ hnv.ne']
      have hmin_u : q v₀ ≤ (‖v‖⁻¹) ^ 2 * ∫ e, ‖comm e v‖ ^ 2 ∂μE := by
        calc q v₀ ≤ q u := hv₀_min hu_mem
          _ = (‖v‖⁻¹) ^ 2 * ⟪v, G v⟫_ℝ := by
              dsimp only [q, u]
              rw [inner_smul_left, map_smul, inner_smul_right, RCLike.conj_to_real]; ring
          _ = (‖v‖⁻¹) ^ 2 * ∫ e, ‖comm e v‖ ^ 2 ∂μE := by
              rw [inner_rlmCommutatorGramian_self_eq]
      have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv
      calc q v₀ * ‖v‖ ^ 2 ≤ ((‖v‖⁻¹) ^ 2 * ∫ e, ‖comm e v‖ ^ 2 ∂μE) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin_u hnv2.le
        _ = ∫ e, ‖comm e v‖ ^ 2 ∂μE := by field_simp [hnv.ne']

private lemma aestronglyMeasurable_rlm_comm {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection]
    [MeasurableSpace E] (μE : Measure E) (e_add : E → (X →L[ℝ] X)) (β : ℝ)
    (h_meas : ∀ x, AEStronglyMeasurable (fun e ↦ e_add e x) μE) (x : X) :
    AEStronglyMeasurable (fun e ↦ β • commutatorJacobian M.starProjection (e_add e) x) μE :=
  ((M.starProjection.continuous.comp_aestronglyMeasurable (h_meas x)).sub
    (h_meas (M.starProjection x))).const_smul β

private lemma norm_rlm_comm_op_le {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (e_add : X →L[ℝ] X) (β : ℝ) :
    ‖β • commutatorJacobian M.starProjection e_add‖ ≤ 2 * |β| * ‖e_add‖ := by
  calc ‖β • commutatorJacobian M.starProjection e_add‖
      = |β| * ‖commutatorJacobian M.starProjection e_add‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |β| * (2 * ‖M.starProjection‖ * ‖e_add‖) :=
        mul_le_mul_of_nonneg_left (norm_commutatorJacobian_le _ _) (abs_nonneg _)
    _ ≤ |β| * (2 * 1 * ‖e_add‖) := by gcongr; exact M.starProjection_norm_le
    _ = 2 * |β| * ‖e_add‖ := by ring

private lemma integrable_rlm_comm_sq {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection]
    [MeasurableSpace E] (μE : Measure E) (e_add : E → (X →L[ℝ] X)) (β : ℝ)
    (he_meas : ∀ x, AEStronglyMeasurable (fun e ↦ e_add e x) μE)
    (he_sq : Integrable (fun e ↦ ‖e_add e‖ ^ 2) μE) (x : X) :
    Integrable (fun e ↦ ‖β • commutatorJacobian M.starProjection (e_add e) x‖ ^ 2) μE := by
  refine (he_sq.const_mul ((2 * |β| * ‖x‖) ^ 2)).mono'
    ((aestronglyMeasurable_rlm_comm M μE e_add β he_meas x).norm.pow 2)
    (Filter.Eventually.of_forall fun e ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖β • commutatorJacobian M.starProjection (e_add e) x‖ ≤
      (2 * |β| * ‖x‖) * ‖e_add e‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |β| * ‖commutatorJacobian M.starProjection (e_add e) x‖
        ≤ |β| * (‖commutatorJacobian M.starProjection (e_add e)‖ * ‖x‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ x
      _ ≤ |β| * ((2 * ‖M.starProjection‖ * ‖e_add e‖) * ‖x‖) := by
          gcongr; exact norm_commutatorJacobian_le _ _
      _ ≤ |β| * ((2 * 1 * ‖e_add e‖) * ‖x‖) := by gcongr; exact M.starProjection_norm_le
      _ = (2 * |β| * ‖x‖) * ‖e_add e‖ := by ring
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)

/-- Finite-dimensional second-moment Gramian positivity on `Mᗮ` from atom coverage:
if `∀ v ∈ Mᗮ, v ≠ 0 → ∃ e, 0 < μE {e} ∧ [M.starProjection, e_add e] v ≠ 0`, then `G ≻ 0` on
`Mᗮ`. -/
theorem exists_rlm_gramian_lower_bound_of_atom_coverage {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace E] [MeasurableSingletonClass E] (μE : Measure E) [IsFiniteMeasure μE]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (e_add : E → (X →L[ℝ] X))
    {β : ℝ} (hβ : β ≠ 0)
    (h_meas : ∀ x, AEStronglyMeasurable (fun e ↦ e_add e x) μE)
    (h_sq : Integrable (fun e ↦ ‖e_add e‖ ^ 2) μE)
    (hcov : ∀ v ∈ Mᗮ, v ≠ 0 →
      ∃ e : E, 0 < μE {e} ∧ commutatorJacobian M.starProjection (e_add e) v ≠ 0) :
    ∃ μ₁ > 0, ∀ v ∈ Mᗮ,
      μ₁ ^ 2 * ‖v‖ ^ 2 ≤
        ∫ e, ‖β • commutatorJacobian M.starProjection (e_add e) v‖ ^ 2 ∂μE := by
  let comm : E → (X →L[ℝ] X) := fun e ↦ β • commutatorJacobian M.starProjection (e_add e)
  let Msq : E → ℝ := fun e ↦ (2 * |β|) ^ 2 * ‖e_add e‖ ^ 2
  have hMsq_int : Integrable Msq μE := h_sq.const_mul ((2 * |β|) ^ 2)
  have hcomm_sq_le : ∀ e, ‖comm e‖ ^ 2 ≤ Msq e := fun e ↦
    (pow_le_pow_left₀ (norm_nonneg _) (norm_rlm_comm_op_le M (e_add e) β) 2).trans_eq
      (by dsimp only [Msq]; ring)
  have h_int := integrable_adjoint_comp_comm_of_le μE comm
    (aestronglyMeasurable_rlm_comm M μE e_add β h_meas) hMsq_int hcomm_sq_le
  have h_bound := exists_norm_integral_adjoint_comp_comm_le_of_le μE comm hMsq_int hcomm_sq_le
  refine exists_gramian_lower_bound_of_pos comm μE h_int h_bound Mᗮ fun v _ hv0 ↦ ?_
  exact pos_integral_commutator_of_atom_coverage M μE e_add hβ
    (integrable_rlm_comm_sq M μE e_add β h_meas h_sq v) (hcov v ‹_› hv0)

/-- Two-sided quadratic Taylor remainder bound for affine consolidation
`rlmConsolidation SStar M.starProjection β` paired with a locally `C²` expansion `P_e`. -/
theorem abs_orderGap_sub_norm_commutatorJacobian_le_of_affine {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (SStar : X) (β : ℝ)
    (P_e : X → X) (e_add : X →L[ℝ] X) {δ MP_e : ℝ} (hδ : 0 < δ)
    (hP_fix : P_e SStar = SStar)
    (hP_c2 : ContDiffOn ℝ 2 P_e (Metric.ball SStar δ))
    (hP_hess : ∀ z ∈ Metric.ball SStar δ, ‖fderiv ℝ (fderiv ℝ P_e) z‖ ≤ MP_e)
    (hP_fderiv : fderiv ℝ P_e SStar = ContinuousLinearMap.id ℝ X + e_add)
    {x : X} (hx_ball : ‖x‖ < δ / (2 * (1 + max 1 |1 - β|))) :
    |orderGap (rlmConsolidation SStar M.starProjection β) (fun _ : Unit ↦ P_e) (SStar + x) () -
        ‖β • commutatorJacobian M.starProjection e_add x‖| ≤
      (MP_e * (max 1 |1 - β| + (max 1 |1 - β|) ^ 2) / 2) * ‖x‖ ^ 2 := by
  let Q := rlmConsolidation SStar M.starProjection β
  let A := rlmConsolidationJacobian M.starProjection β
  let ρ : ℝ := max 1 |1 - β|
  have h1ρ : (1 : ℝ) ≤ ρ := le_max_left _ _
  have hpos_denom : 0 < 1 + ρ := by positivity
  have hx_lt : ‖x‖ < δ := hx_ball.trans_le (div_le_self hδ.le (by linarith))
  have hAx_norm : ‖A x‖ ≤ ρ * ‖x‖ := norm_rlmConsolidationJacobian_apply_le M β x
  have hAx_lt : ‖A x‖ < δ := by
    calc ‖A x‖ ≤ ρ * ‖x‖ := hAx_norm
      _ ≤ (1 + ρ) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
      _ < (1 + ρ) * (δ / (2 * (1 + ρ))) := mul_lt_mul_of_pos_left hx_ball hpos_denom
      _ = δ / 2 := by field_simp [hpos_denom.ne']
      _ < δ := half_lt_self hδ
  have h0_mem : SStar ∈ Metric.ball SStar δ := Metric.mem_ball_self hδ
  have hx_mem : SStar + x ∈ Metric.ball SStar δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx_lt
  have hAx_mem : SStar + A x ∈ Metric.ball SStar δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hAx_lt
  have hMP0 : 0 ≤ MP_e := (norm_nonneg _).trans (hP_hess SStar h0_mem)
  have hrem₁ : ‖Convex.taylorRemainder P_e (SStar + x) SStar‖ ≤ (MP_e / 2) * ‖x‖ ^ 2 := by
    simpa [add_sub_cancel_left] using Convex.norm_taylorRemainder_le_of_convex
      Metric.isOpen_ball hP_c2 (convex_ball SStar δ) Set.Subset.rfl hP_hess hx_mem h0_mem
  have hrem₂ : ‖Convex.taylorRemainder P_e (SStar + A x) SStar‖ ≤
      (MP_e * ρ ^ 2 / 2) * ‖x‖ ^ 2 := by
    have hbase := Convex.norm_taylorRemainder_le_of_convex Metric.isOpen_ball hP_c2
      (convex_ball SStar δ) Set.Subset.rfl hP_hess hAx_mem h0_mem
    rw [add_sub_cancel_left] at hbase
    calc ‖Convex.taylorRemainder P_e (SStar + A x) SStar‖
        ≤ (MP_e / 2) * ‖A x‖ ^ 2 := hbase
      _ ≤ (MP_e / 2) * (ρ * ‖x‖) ^ 2 := by gcongr
      _ = (MP_e * ρ ^ 2 / 2) * ‖x‖ ^ 2 := by ring
  let B := ContinuousLinearMap.id ℝ X + e_add
  have hP₁ : P_e (SStar + x) = SStar + B x + Convex.taylorRemainder P_e (SStar + x) SStar := by
    rw [Convex.taylorRemainder_def, hP_fix, hP_fderiv, add_sub_cancel_left]; abel
  have hP₂ : P_e (Q (SStar + x)) =
      SStar + B (A x) + Convex.taylorRemainder P_e (SStar + A x) SStar := by
    have hQ : Q (SStar + x) = SStar + A x := by
      simpa [Q, A] using rlmConsolidation_eq_affine SStar M.starProjection β (SStar + x)
    rw [hQ, Convex.taylorRemainder_def, hP_fix, hP_fderiv, add_sub_cancel_left]; abel
  have hQ₁ : Q (P_e (SStar + x)) =
      SStar + A (B x) + A (Convex.taylorRemainder P_e (SStar + x) SStar) := by
    have h1 : P_e (SStar + x) - SStar =
        B x + Convex.taylorRemainder P_e (SStar + x) SStar := by rw [hP₁]; abel
    rw [show Q (P_e (SStar + x)) = SStar + A (P_e (SStar + x) - SStar) from
      rlmConsolidation_eq_affine SStar M.starProjection β _, h1, map_add]
    abel
  have hdiff : (Q (P_e (SStar + x)) - P_e (Q (SStar + x))) -
      (β • commutatorJacobian M.starProjection e_add x) =
      A (Convex.taylorRemainder P_e (SStar + x) SStar) -
        Convex.taylorRemainder P_e (SStar + A x) SStar := by
    have hcomm : commutatorJacobian A B x = (β • commutatorJacobian M.starProjection e_add) x :=
      congrArg (fun T : X →L[ℝ] X ↦ T x) (commutatorJacobian_rlm M.starProjection e_add β)
    rw [← smul_apply, ← hcomm, commutatorJacobian_apply, hQ₁, hP₂]
    abel
  have herr : ‖(Q (P_e (SStar + x)) - P_e (Q (SStar + x))) -
      (β • commutatorJacobian M.starProjection e_add x)‖ ≤
      (MP_e * (ρ + ρ ^ 2) / 2) * ‖x‖ ^ 2 := by
    rw [hdiff]
    calc ‖A (Convex.taylorRemainder P_e (SStar + x) SStar) -
            Convex.taylorRemainder P_e (SStar + A x) SStar‖
        ≤ ‖A (Convex.taylorRemainder P_e (SStar + x) SStar)‖ +
            ‖Convex.taylorRemainder P_e (SStar + A x) SStar‖ := norm_sub_le _ _
      _ ≤ ρ * ‖Convex.taylorRemainder P_e (SStar + x) SStar‖ +
            ‖Convex.taylorRemainder P_e (SStar + A x) SStar‖ := by
          gcongr; exact norm_rlmConsolidationJacobian_apply_le M β _
      _ ≤ ρ * ((MP_e / 2) * ‖x‖ ^ 2) + (MP_e * ρ ^ 2 / 2) * ‖x‖ ^ 2 := by gcongr
      _ = (MP_e * (ρ + ρ ^ 2) / 2) * ‖x‖ ^ 2 := by ring
  rw [orderGap_eq_norm]
  exact (abs_norm_sub_norm_le _ _).trans herr

/-- Local order-gap sensitivity on `Mᗮ` for RLM consolidation and idempotent `C²` chunk
expansions `P_e` under second-moment Gramian coverage (`μ = μ₁ ^ 2 / (2 * C)` with
`C = 2 * max 1 |1 - β| * L`). -/
theorem rlm_local_orderGap_sensitivity {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (SStar : X) (β : ℝ)
    (P : E → X → X) (e_add : E → (X →L[ℝ] X))
    {L δ μ₁ : ℝ} (hL0 : 0 ≤ L) (hδ : 0 < δ) (hμ₁ : 0 < μ₁)
    (hP_fix : ∀ᵐ e ∂μE, P e SStar = SStar)
    (hP_lip : ∀ e S₁ S₂, ‖P e S₁ - P e S₂‖ ≤ L * ‖S₁ - S₂‖)
    {MP : E → ℝ} (hMP_sq : Integrable (fun e ↦ MP e ^ 2) μE)
    (hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball SStar δ))
    (hP_hess : ∀ᵐ e ∂μE, ∀ z ∈ Metric.ball SStar δ, ‖fderiv ℝ (fderiv ℝ (P e)) z‖ ≤ MP e)
    (hP_fderiv : ∀ᵐ e ∂μE, fderiv ℝ (P e) SStar = ContinuousLinearMap.id ℝ X + e_add e)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE)
    (hcomm_int : ∀ x ∈ Mᗮ,
      Integrable (fun e ↦ ‖β • commutatorJacobian M.starProjection (e_add e) x‖ ^ 2) μE)
    (h_gram : ∀ x ∈ Mᗮ, μ₁ ^ 2 * ‖x‖ ^ 2 ≤
      ∫ e, ‖β • commutatorJacobian M.starProjection (e_add e) x‖ ^ 2 ∂μE) :
    ∃ r > 0, ∀ S : X, S - SStar ∈ Mᗮ → ‖S - SStar‖ ≤ r →
      (μ₁ ^ 2 / (2 * (2 * max 1 |1 - β| * L))) * ‖S - SStar‖ ≤
        ∫ e, orderGap (rlmConsolidation SStar M.starProjection β) P S e ∂μE := by
  let Q := rlmConsolidation SStar M.starProjection β
  let ρ : ℝ := max 1 |1 - β|
  have hρ0 : 0 ≤ ρ := by positivity
  by_cases hMperp : Mᗮ = ⊥
  · refine ⟨1, one_pos, fun S hS _ ↦ ?_⟩
    rw [hMperp, Submodule.mem_bot] at hS
    rw [hS, norm_zero, mul_zero]
    exact integral_nonneg fun _ ↦ orderGap_nonneg _ _ _ _
  · have hL_pos : 0 < L := by
      by_contra! hL_le
      have hL_eq : L = 0 := le_antisymm hL_le hL0
      obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMperp
      have hconst : ∀ e x, P e x = P e SStar := fun e x ↦ by
        have h := hP_lip e x SStar; rw [hL_eq, zero_mul] at h
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
      have hae0 : ∀ᵐ e ∂μE, β • commutatorJacobian M.starProjection (e_add e) v = 0 := by
        filter_upwards [hP_fderiv] with e he
        have hf0 : fderiv ℝ (P e) SStar = 0 := by
          have : P e = fun _ ↦ P e SStar := funext (hconst e); rw [this]; simp
        have he_id : e_add e = -ContinuousLinearMap.id ℝ X :=
          eq_neg_of_add_eq_zero_right (he.symm.trans hf0)
        simp [he_id, commutatorJacobian_apply]
      have hint0 : ∫ e, ‖β • commutatorJacobian M.starProjection (e_add e) v‖ ^ 2 ∂μE = 0 :=
        integral_eq_zero_of_ae (hae0.mono fun e he ↦
          show ‖β • commutatorJacobian M.starProjection (e_add e) v‖ ^ 2 = 0 by
            rw [he, norm_zero, zero_pow two_ne_zero])
      have hpos : 0 < μ₁ ^ 2 * ‖v‖ ^ 2 :=
        mul_pos (sq_pos_of_pos hμ₁) (sq_pos_of_pos (norm_pos_iff.mpr hv0))
      linarith [h_gram v hv_mem]
    let comm : E → X → X := fun e x ↦ β • commutatorJacobian M.starProjection (e_add e) x
    let R : E → ℝ := fun e ↦ MP e * (ρ + ρ ^ 2) / 2
    let r₀ : ℝ := δ / (4 * (1 + ρ))
    have hr₀ : 0 < r₀ := by positivity
    have hQ_cont : Continuous Q := (contDiff_rlmConsolidation SStar M.starProjection β 0).continuous
    have hogap_meas : ∀ x ∈ Mᗮ, ‖x‖ ≤ r₀ →
        AEStronglyMeasurable (fun e ↦ orderGap Q P (SStar + x) e) μE := fun x _ _ ↦ by
      simp_rw [orderGap_eq_norm]
      exact ((hQ_cont.comp_aestronglyMeasurable (hP_meas (SStar + x))).sub
        (hP_meas (Q (SStar + x)))).norm
    have hR_int : Integrable (fun e ↦ R e ^ 2) μE := by
      have heq : (fun e ↦ R e ^ 2) = fun e ↦ ((ρ + ρ ^ 2) / 2) ^ 2 * MP e ^ 2 := by
        ext e; dsimp only [R]; ring
      rw [heq]; exact hMP_sq.const_mul _
    have h_rem : ∀ x ∈ Mᗮ, ‖x‖ ≤ r₀ →
        ∀ᵐ e ∂μE, |orderGap Q P (SStar + x) e - ‖comm e x‖| ≤ R e * ‖x‖ ^ 2 := by
      intro x _ hxr₀
      have hx_ball : ‖x‖ < δ / (2 * (1 + ρ)) := by
        refine hxr₀.trans_lt ?_
        dsimp only [r₀]
        rw [show 4 * (1 + ρ) = 2 * (1 + ρ) * 2 by ring, ← div_div]
        exact half_lt_self (div_pos hδ (by positivity))
      filter_upwards [hP_fix, hP_c2, hP_hess, hP_fderiv] with e he_fix he_c2 he_hess he_fd
      exact abs_orderGap_sub_norm_commutatorJacobian_le_of_affine M SStar β (P e) (e_add e)
        hδ he_fix he_c2 he_hess he_fd hx_ball
    obtain ⟨r, hr, h_sm⟩ := second_moment_of_gramian_local μE Q P SStar comm Mᗮ hμ₁ hr₀
      h_gram hcomm_int hogap_meas hR_int h_rem
    have hQ_fix : Q SStar = SStar := rlmConsolidation_self SStar M.starProjection β
    have hQ_lip : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖ :=
      norm_rlmConsolidation_sub_le SStar M β
    have h_ub : ∀ x ∈ Mᗮ, ‖x‖ ≤ r →
        ∀ᵐ e ∂μE, orderGap Q P (SStar + x) e ≤ (2 * ρ * L) * ‖x‖ := fun x _ _ ↦ by
      filter_upwards [hP_fix] with e he_fix
      have htri := orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ_lip (hP_lip e)
        (SStar + x)
      rw [he_fix, sub_self, norm_zero, mul_zero, add_zero, add_sub_cancel_left] at htri
      linarith
    have h_fm := first_moment_of_second_moment μE Q P SStar Mᗮ (by positivity) h_sm h_ub
    refine ⟨r, hr, fun S hS hSr ↦ ?_⟩
    simpa [add_sub_cancel] using h_fm (S - SStar) hS hSr

/-- Finite-dimensional local order-gap sensitivity on `Mᗮ` directly from qualitative atom
coverage `∀ v ∈ Mᗮ, v ≠ 0 → ∃ e, 0 < μE {e} ∧ [M.starProjection, e_add e] v ≠ 0`. -/
theorem rlm_local_orderGap_sensitivity_of_atom_coverage {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace E] [MeasurableSingletonClass E] (μE : Measure E) [IsProbabilityMeasure μE]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (SStar : X) {β : ℝ} (hβ : β ≠ 0)
    (P : E → X → X) (e_add : E → (X →L[ℝ] X))
    {L δ : ℝ} (hL0 : 0 ≤ L) (hδ : 0 < δ)
    (hP_fix : ∀ᵐ e ∂μE, P e SStar = SStar)
    (hP_lip : ∀ e S₁ S₂, ‖P e S₁ - P e S₂‖ ≤ L * ‖S₁ - S₂‖)
    {MP : E → ℝ} (hMP_sq : Integrable (fun e ↦ MP e ^ 2) μE)
    (hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball SStar δ))
    (hP_hess : ∀ᵐ e ∂μE, ∀ z ∈ Metric.ball SStar δ, ‖fderiv ℝ (fderiv ℝ (P e)) z‖ ≤ MP e)
    (hP_fderiv : ∀ᵐ e ∂μE, fderiv ℝ (P e) SStar = ContinuousLinearMap.id ℝ X + e_add e)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE)
    (he_meas : ∀ x, AEStronglyMeasurable (fun e ↦ e_add e x) μE)
    (he_sq : Integrable (fun e ↦ ‖e_add e‖ ^ 2) μE)
    (hcov : ∀ v ∈ Mᗮ, v ≠ 0 →
      ∃ e : E, 0 < μE {e} ∧ commutatorJacobian M.starProjection (e_add e) v ≠ 0) :
    ∃ μ₁ > 0, ∃ r > 0, ∀ S : X, S - SStar ∈ Mᗮ → ‖S - SStar‖ ≤ r →
      (μ₁ ^ 2 / (2 * (2 * max 1 |1 - β| * L))) * ‖S - SStar‖ ≤
        ∫ e, orderGap (rlmConsolidation SStar M.starProjection β) P S e ∂μE := by
  obtain ⟨μ₁, hμ₁, h_gram⟩ :=
    exists_rlm_gramian_lower_bound_of_atom_coverage μE M e_add hβ he_meas he_sq hcov
  obtain ⟨r, hr, hsens⟩ := rlm_local_orderGap_sensitivity μE M SStar β P e_add hL0 hδ hμ₁
    hP_fix hP_lip hMP_sq hP_c2 hP_hess hP_fderiv hP_meas
    (fun x _ ↦ integrable_rlm_comm_sq M μE e_add β he_meas he_sq x) h_gram
  exact ⟨μ₁, hμ₁, r, hr, hsens⟩

/-- Exact linear RLM sensitivity theorem via `second_moment_of_gramian` (quadratic remainder
`R = 0`) and `first_moment_of_second_moment`, holding globally on `Mᗮ`. -/
theorem rlm_linear_orderGap_sensitivity {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (SStar : X) (β : ℝ)
    (e_add : E → (X →L[ℝ] X)) {K_add μ₁ : ℝ} (hK0 : 0 ≤ K_add) (hμ₁ : 0 < μ₁)
    (he_bound : ∀ e, ‖e_add e‖ ≤ K_add)
    (he_meas : ∀ y, AEStronglyMeasurable (fun e ↦ e_add e y) μE)
    (hcomm_int : ∀ x ∈ Mᗮ,
      Integrable (fun e ↦ ‖β • commutatorJacobian M.starProjection (e_add e) x‖ ^ 2) μE)
    (h_gram : ∀ x ∈ Mᗮ, μ₁ ^ 2 * ‖x‖ ^ 2 ≤
      ∫ e, ‖β • commutatorJacobian M.starProjection (e_add e) x‖ ^ 2 ∂μE) :
    ∀ S : X, S - SStar ∈ Mᗮ →
      (μ₁ ^ 2 / (2 * (2 * max 1 |1 - β| * (1 + K_add)))) * ‖S - SStar‖ ≤
        ∫ e, orderGap (rlmConsolidation SStar M.starProjection β)
          (fun e' ↦ rlmLinearExpansion SStar (e_add e')) S e ∂μE := by
  let Q := rlmConsolidation SStar M.starProjection β
  let P : E → X → X := fun e ↦ rlmLinearExpansion SStar (e_add e)
  let comm : E → X → X := fun e x ↦ β • commutatorJacobian M.starProjection (e_add e) x
  let ρ : ℝ := max 1 |1 - β|
  let L : ℝ := 1 + K_add
  have hρ0 : 0 ≤ ρ := by positivity
  have hL0 : 0 ≤ L := by positivity
  have hQ_fix : Q SStar = SStar := rlmConsolidation_self SStar M.starProjection β
  have hQ_lip : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖ := norm_rlmConsolidation_sub_le SStar M β
  have hP_lip : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := fun e θ₁ θ₂ ↦
    (norm_rlmLinearExpansion_sub_le SStar (e_add e) θ₁ θ₂).trans
      (mul_le_mul_of_nonneg_right (by linarith [he_bound e]) (norm_nonneg _))
  have hogap_meas : ∀ x ∈ Mᗮ, AEStronglyMeasurable (fun e ↦ orderGap Q P (SStar + x) e) μE :=
    fun x _ ↦ by
      have hQ_cont : Continuous Q :=
        (contDiff_rlmConsolidation SStar M.starProjection β 0).continuous
      have hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE := fun y ↦ by
        simp only [P, rlmLinearExpansion_def, add_apply, ContinuousLinearMap.id_apply]
        exact (aestronglyMeasurable_const.add (he_meas (y - SStar))).const_add SStar
      simp_rw [orderGap_eq_norm]
      exact ((hQ_cont.comp_aestronglyMeasurable (hP_meas (SStar + x))).sub
        (hP_meas (Q (SStar + x)))).norm
  have h_rem : ∀ x ∈ Mᗮ, ∀ᵐ e ∂μE,
      |orderGap Q P (SStar + x) e - ‖comm e x‖| ≤ (0 : ℝ) * ‖x‖ ^ 2 := fun x _ ↦
    Filter.Eventually.of_forall fun e ↦ by
      rw [orderGap_rlmLinearExpansion SStar M.starProjection e_add β x e, sub_self, abs_zero,
        zero_mul]
  obtain ⟨r, hr, h_sm⟩ := second_moment_of_gramian μE Q P SStar comm Mᗮ hμ₁ h_gram hcomm_int
    hogap_meas (integrable_const ((0 : ℝ) ^ 2)) h_rem
  have h_ub : ∀ x ∈ Mᗮ, ‖x‖ ≤ r →
      ∀ᵐ e ∂μE, orderGap Q P (SStar + x) e ≤ (2 * ρ * L) * ‖x‖ := fun x _ _ ↦
    Filter.Eventually.of_forall fun e ↦ by
      have htri := orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ_lip (hP_lip e)
        (SStar + x)
      rw [show P e SStar = SStar from rlmLinearExpansion_self SStar (e_add e),
        sub_self, norm_zero, mul_zero, add_zero, add_sub_cancel_left] at htri
      linarith
  have h_fm := first_moment_of_second_moment μE Q P SStar Mᗮ (by positivity) h_sm h_ub
  intro S hS
  by_cases hS0 : S - SStar = 0
  · rw [hS0, norm_zero, mul_zero]; exact integral_nonneg fun _ ↦ orderGap_nonneg _ _ _ _
  · have hnx : 0 < ‖S - SStar‖ := norm_pos_iff.mpr hS0
    let c : ℝ := r / ‖S - SStar‖
    have hc : 0 < c := div_pos hr hnx
    let x : X := c • (S - SStar)
    have hx_norm : ‖x‖ = r := by
      simp only [x, norm_smul, Real.norm_of_nonneg hc.le, c]; exact div_mul_cancel₀ r hnx.ne'
    have h_scaled := h_fm x (Mᗮ.smul_mem c hS) hx_norm.le
    have hogap_scale : ∀ e, orderGap Q P (SStar + x) e = c * orderGap Q P S e := fun e ↦ by
      rw [orderGap_rlmLinearExpansion SStar M.starProjection e_add β x e,
        show S = SStar + (S - SStar) from (add_sub_cancel SStar S).symm,
        orderGap_rlmLinearExpansion SStar M.starProjection e_add β (S - SStar) e]
      simp only [x, map_smul, norm_smul, Real.norm_of_nonneg hc.le]
      ring
    simp_rw [hogap_scale, integral_const_mul, hx_norm] at h_scaled
    have h_div := mul_le_mul_of_nonneg_left h_scaled (inv_nonneg.mpr hc.le)
    rw [show c⁻¹ * ((μ₁ ^ 2 / (2 * (2 * ρ * L))) * r) =
        (μ₁ ^ 2 / (2 * (2 * ρ * L))) * ‖S - SStar‖ by simp only [c]; field_simp [hr.ne', hnx.ne'],
      show c⁻¹ * (c * ∫ e, orderGap Q P S e ∂μE) = ∫ e, orderGap Q P S e ∂μE by
        field_simp [hc.ne']] at h_div
    exact h_div

private noncomputable def boolUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  rw [boolUniformMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_boolUniformMeasure {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (f : Bool → Y) :
    ∫ e, f e ∂boolUniformMeasure = (1 / 2 : ℝ) • (f false + f true) := by
  rw [boolUniformMeasure, integral_smul_measure, integral_count, Fintype.sum_bool,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp only [one_div, smul_add]
  abel

/-- Concrete non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin 2)` exhibiting neutral
eigenvalue `1` on `M`, contraction `1 / 2` on `Mᗮ`, exact first-moment cancellation `𝔼_e[Σ_e] = 0`,
positive Gramian `μ₁ = 1 / 2` on `Mᗮ`, and explicit linear sensitivity on `Mᗮ`. -/
theorem rlm_finTwo_linear_witness :
    ∃ (M : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (P : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (μE : Measure Bool),
      M.HasOrthogonalProjection ∧
      IsProbabilityMeasure μE ∧
      M ≠ ⊥ ∧ Mᗮ ≠ ⊥ ∧
      (∀ v ∈ M, rlmConsolidationJacobian M.starProjection (1 / 2) v = v) ∧
      (∀ v ∈ Mᗮ, ‖rlmConsolidationJacobian M.starProjection (1 / 2) v‖ = (1 / 2) * ‖v‖) ∧
      (∀ x, ∫ e, commutatorJacobian (rlmConsolidationJacobian M.starProjection (1 / 2))
        (fderiv ℝ (P e) 0) x ∂μE = 0) ∧
      (∀ v ∈ Mᗮ, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤
        ∫ e, ‖commutatorJacobian (rlmConsolidationJacobian M.starProjection (1 / 2))
          (fderiv ℝ (P e) 0) v‖ ^ 2 ∂μE) ∧
      (∀ S ∈ Mᗮ, (1 / 32 : ℝ) * ‖S‖ ≤
        ∫ e, orderGap (rlmConsolidation 0 M.starProjection (1 / 2)) P S e ∂μE) := by
  let X₂ := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let M : Submodule ℝ X₂ := Submodule.span ℝ {b 0}
  let T : X₂ →L[ℝ] X₂ := ContinuousLinearMap.smulRight (innerSL ℝ (b 1)) (b 0)
  let e_add : Bool → (X₂ →L[ℝ] X₂) := fun e ↦ if e then T else -T
  let P : Bool → X₂ → X₂ := fun e ↦ rlmLinearExpansion 0 (e_add e)
  have hμ_prob := isProbabilityMeasure_boolUniformMeasure
  have hb0_orth : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hM_ne : M ≠ ⊥ := fun h0 ↦ by
    have hb0 : b 0 ∈ M := Submodule.subset_span (Set.mem_singleton _)
    rw [h0, Submodule.mem_bot] at hb0
    have hn := b.norm_eq_one 0; rw [hb0, norm_zero] at hn; norm_num at hn
  have hb1_orth : b 1 ∈ Mᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu; rw [Submodule.mem_span_singleton] at hu; obtain ⟨c, rfl⟩ := hu
    rw [inner_smul_left, RCLike.conj_to_real, hb0_orth, mul_zero]
  have hMperp_ne : Mᗮ ≠ ⊥ := fun h0 ↦ by
    rw [h0, Submodule.mem_bot] at hb1_orth
    have hn := b.norm_eq_one 1; rw [hb1_orth, norm_zero] at hn; norm_num at hn
  have hfirst_zero : ∀ x, ∫ e, commutatorJacobian
      (rlmConsolidationJacobian M.starProjection (1 / 2)) (fderiv ℝ (P e) 0) x
        ∂boolUniformMeasure = 0 := by
    intro x
    have hf : ∀ e, commutatorJacobian (rlmConsolidationJacobian M.starProjection (1 / 2))
        (fderiv ℝ (P e) 0) x =
        if e then (1 / 2 : ℝ) • commutatorJacobian M.starProjection T x
        else -((1 / 2 : ℝ) • commutatorJacobian M.starProjection T x) := by
      intro e
      simp only [P, fderiv_rlmLinearExpansion, commutatorJacobian_rlm, e_add]
      split_ifs <;> simp [commutatorJacobian_apply, smul_neg]; module
    simp_rw [hf, integral_boolUniformMeasure]; simp
  have hT_norm : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simp only [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs, b.norm_eq_one 0, mul_one, one_mul]
    calc |⟪b 1, x⟫_ℝ| ≤ ‖b 1‖ * ‖x‖ := abs_real_inner_le_norm (b 1) x
      _ = ‖x‖ := by rw [b.norm_eq_one 1, one_mul]
  have hgram : ∀ v ∈ Mᗮ, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤
      ∫ e, ‖commutatorJacobian (rlmConsolidationJacobian M.starProjection (1 / 2))
        (fderiv ℝ (P e) 0) v‖ ^ 2 ∂boolUniformMeasure := by
    intro v hv
    have hv_decomp : v = ⟪b 1, v⟫_ℝ • b 1 := by
      have hrepr := b.sum_repr' v; rw [Fin.sum_univ_two] at hrepr
      have h0 : ⟪b 0, v⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hv (b 0) (Submodule.subset_span (Set.mem_singleton _))
      simpa [h0] using hrepr.symm
    have hv_norm : ‖v‖ = |⟪b 1, v⟫_ℝ| := by
      conv_lhs => rw [hv_decomp]
      rw [norm_smul, Real.norm_eq_abs, b.norm_eq_one 1, mul_one]
    have hTv_mem : T v ∈ M := by
      simp only [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      exact M.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
    have hTv_norm : ‖T v‖ = ‖v‖ := by
      simp only [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
        Real.norm_eq_abs, b.norm_eq_one 0, mul_one, ← hv_norm]
    have hnorm_e : ∀ e, ‖commutatorJacobian (rlmConsolidationJacobian M.starProjection (1 / 2))
        (fderiv ℝ (P e) 0) v‖ ^ 2 = (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
      intro e
      rw [fderiv_rlmLinearExpansion, commutatorJacobian_rlm, smul_apply,
        commutatorJacobian_starProjection_apply_of_mem_orthogonal M (e_add e) hv]
      have hproj : ‖M.starProjection (e_add e v)‖ = ‖v‖ := by
        dsimp only [e_add]; split_ifs
        · rw [M.starProjection_eq_self_iff.mpr hTv_mem, hTv_norm]
        · rw [neg_apply, map_neg, norm_neg, M.starProjection_eq_self_iff.mpr hTv_mem, hTv_norm]
      rw [norm_smul, Real.norm_eq_abs, hproj, mul_pow]; norm_num
    simp_rw [hnorm_e, integral_boolUniformMeasure, smul_eq_mul]; ring_nf; exact le_rfl
  have hgram' : ∀ v ∈ Mᗮ, (1 / 2 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤
      ∫ e, ‖(1 / 2 : ℝ) • commutatorJacobian M.starProjection (e_add e) v‖ ^ 2
        ∂boolUniformMeasure := by
    intro v hv
    have h := hgram v hv
    simpa only [P, fderiv_rlmLinearExpansion, commutatorJacobian_rlm, smul_apply,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using h
  have he_bound : ∀ e, ‖e_add e‖ ≤ 1 := fun e ↦ by
    dsimp only [e_add]; split_ifs <;> [exact hT_norm; simpa using hT_norm]
  have hsens := rlm_linear_orderGap_sensitivity boolUniformMeasure M 0 (1 / 2) e_add
    (K_add := 1) (μ₁ := 1 / 2) zero_le_one (by norm_num) he_bound
    (fun _ ↦ continuous_of_discreteTopology.aestronglyMeasurable)
    (fun _ _ ↦ Integrable.of_finite) hgram'
  have hcoeff : (1 / 2 : ℝ) ^ 2 / (2 * (2 * max 1 |(1 : ℝ) - 1 / 2| * (1 + 1))) = 1 / 32 := by
    have : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [this, max_eq_left (by norm_num)]; norm_num
  refine ⟨M, P, boolUniformMeasure, inferInstance, hμ_prob, hM_ne, hMperp_ne,
    (fun v hv ↦ rlmConsolidationJacobian_apply_of_mem M (1 / 2) hv),
    (fun v hv ↦ by rw [norm_rlmConsolidationJacobian_of_mem_orthogonal M (1 / 2) hv]; norm_num),
    hfirst_zero, hgram, fun S hS ↦ ?_⟩
  have hS' := hsens S (by simpa using hS)
  rwa [sub_zero, hcoeff] at hS'

end GramianCoverageSensitivity

end Papers.arxiv_2605_09968
