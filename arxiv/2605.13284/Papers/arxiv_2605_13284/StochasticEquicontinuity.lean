module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li,
   Yunxiao Chen, Chengchun Shi, "Learning Perturbations to Extrapolate Your LLM",
   arXiv:2605.13284 (v1), https://arxiv.org/abs/2605.13284. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13284.EmpiricalProcessBounds

import PaperLib.Probability.EmpiricalProcess.Basic
import PaperLib.Probability.EmpiricalProcess.L2Bracketing

/-!
# Empirical Process Uniform Tightness and Stochastic Equicontinuity

This module formalizes the uniform `O_P(n^{-1/2})` empirical-process tightness and asymptotic
stochastic equicontinuity theorems over compact Euclidean parameter sets used in the
convergence-rate and over-parameterized normality proofs of Cen et al. (`arXiv:2605.13284v1`):

* `empiricalProcess_sup_tight` (Equation (17), line 1685):
  `sup_{γ ∈ K} ‖Ψ_n(γ) - ∇J(γ)‖ = O_P(n^{-1/2})` for vector-valued `L²`-Lipschitz families.
* `empiricalProcess_equicontinuous_in_prob` (Equation (21), line 1747):
  asymptotic stochastic equicontinuity of `√n (Ψ_n(γ) - ∇J(γ))` on compact Euclidean sets.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2605_13284

section Helpers

private lemma measureReal_biUnion_finset_le'
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (E : ι → Set Ω) :
    P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
  classical
  exact Finset.induction_on s (by simp) fun a s has ih ↦ by
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma norm_euclideanSpace_le_sum_abs {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) :
    ‖v‖ ≤ ∑ j : Fin q, |v j| := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j : Fin q, ‖v j‖ ^ 2
    _ = ∑ j : Fin q, |v j| * |v j| := by simp [Real.norm_eq_abs, sq]
    _ ≤ ∑ j : Fin q, |v j| * (∑ k : Fin q, |v k|) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j)) (abs_nonneg _)
    _ = (∑ j : Fin q, |v j|) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma euclideanSpace_sampleDev_apply
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] {q : ℕ} {P : Measure Ω}
    {Z : ℕ → Ω → 𝓏} {f : 𝓏 → EuclideanSpace ℝ (Fin q)}
    (hf_int : Integrable (fun ω ↦ f (Z 0 ω)) P) (n : ℕ) (ω : Ω) (j : Fin q) :
    ((n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, f (Z i ω)) - ∫ ω', f (Z 0 ω') ∂P) j =
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, f (Z i ω) j) - ∫ ω', f (Z 0 ω') j ∂P := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hf_int
  change ((n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, f (Z i ω))) j -
      (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ ω', f (Z 0 ω') ∂P) =
    (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, f (Z i ω) j) -
      ∫ ω', (EuclideanSpace.proj (𝕜 := ℝ) j) (f (Z 0 ω')) ∂P
  rw [PiLp.smul_apply, smul_eq_mul, ← hproj]; congr 2
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, PiLp.add_apply, ih]

private lemma tendsto_mul_sqrt_log_one_add_div_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (fun δ : ℝ ↦ δ * (√(Real.log (2 * (1 + A / δ)) + 1) + 1))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hlim_poly : Tendsto (fun δ : ℝ ↦
      δ * (√(|Real.log (2 + 2 * A)| + 1) + 1) + √δ) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ δ * (√(|Real.log (2 + 2 * A)| + 1) + 1))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.tendsto (0 : ℝ))).mul_const (√(|Real.log (2 + 2 * A)| + 1) + 1)
    have h2 : Tendsto (fun δ : ℝ ↦ √δ) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_sqrt.tendsto 0)
    have hsum := h1.add h2; rw [zero_add] at hsum; exact hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_poly
    (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by positivity) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have harg_le : 2 * (1 + A / δ) ≤ (2 + 2 * A) / δ := by
    rw [le_div_iff₀ hδ_pos]
    have : 2 * (1 + A / δ) * δ = 2 * δ + 2 * A := by field_simp [hδ_pos.ne']
    linarith [hδ.2]
  have hlog_le : Real.log (2 * (1 + A / δ)) ≤ |Real.log (2 + 2 * A)| + δ⁻¹ := by
    calc Real.log (2 * (1 + A / δ))
      _ ≤ Real.log ((2 + 2 * A) / δ) := Real.log_le_log (by positivity) harg_le
      _ = Real.log (2 + 2 * A) + Real.log δ⁻¹ := by
          rw [div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero hδ_pos.ne')]
      _ ≤ |Real.log (2 + 2 * A)| + (δ⁻¹ - 1) :=
          add_le_add (le_abs_self _) (Real.log_le_sub_one_of_pos (inv_pos.mpr hδ_pos))
      _ ≤ |Real.log (2 + 2 * A)| + δ⁻¹ := by linarith
  have hsqrt_le :
      √(Real.log (2 * (1 + A / δ)) + 1) ≤ √(|Real.log (2 + 2 * A)| + 1) + √(δ⁻¹) := by
    have hsq : (|Real.log (2 + 2 * A)| + 1) + δ⁻¹ ≤
        (√(|Real.log (2 + 2 * A)| + 1) + √(δ⁻¹)) ^ 2 := by
      have h1 : 0 ≤ |Real.log (2 + 2 * A)| + 1 := by positivity
      have h2 : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ_pos.le
      nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2,
        Real.sqrt_nonneg (|Real.log (2 + 2 * A)| + 1), Real.sqrt_nonneg (δ⁻¹)]
    calc √(Real.log (2 * (1 + A / δ)) + 1)
      _ ≤ √((|Real.log (2 + 2 * A)| + 1) + δ⁻¹) := Real.sqrt_le_sqrt (by linarith)
      _ ≤ √((√(|Real.log (2 + 2 * A)| + 1) + √(δ⁻¹)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √(|Real.log (2 + 2 * A)| + 1) + √(δ⁻¹) := Real.sqrt_sq (by positivity)
  have hδ_sqrt : δ * √(δ⁻¹) = √δ := by
    rw [← sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr hδ_pos.le), Real.sq_sqrt hδ_pos.le]
    field_simp [hδ_pos.ne']
  calc δ * (√(Real.log (2 * (1 + A / δ)) + 1) + 1)
    _ ≤ δ * (√(|Real.log (2 + 2 * A)| + 1) + √(δ⁻¹) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    _ = δ * (√(|Real.log (2 + 2 * A)| + 1) + 1) + δ * √(δ⁻¹) := by ring
    _ = δ * (√(|Real.log (2 + 2 * A)| + 1) + 1) + √δ := by rw [hδ_sqrt]

private lemma integrable_of_lipschitz_compact_euclidean
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏] {p q : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin q))] [BorelSpace (EuclideanSpace ℝ (Fin q))]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Set (EuclideanSpace ℝ (Fin p))}
    {Z : ℕ → Ω → 𝓏} (hZ0 : AEMeasurable (Z 0) P)
    {ψ : EuclideanSpace ℝ (Fin p) → 𝓏 → EuclideanSpace ℝ (Fin q)}
    (hψ_meas : ∀ γ ∈ K, Measurable (fun z ↦ ψ γ z))
    {M' : 𝓏 → ℝ} (hM'_nn : ∀ z, 0 ≤ M' z) (hM'_lp : MemLp M' 2 (P.map (Z 0)))
    (hψ_lip' : ∀ γ₁ ∈ K, ∀ γ₂ ∈ K, ∀ z, ‖ψ γ₁ z - ψ γ₂ z‖ ≤ M' z * dist γ₁ γ₂)
    {γ₀ : EuclideanSpace ℝ (Fin p)} (hγ₀ : γ₀ ∈ K)
    (hψ₀_lp : MemLp (fun z ↦ ψ γ₀ z) 2 (P.map (Z 0)))
    {R : ℝ} (hKball : K ⊆ Metric.closedBall γ₀ R) :
    ∀ γ ∈ K, Integrable (fun ω ↦ ψ γ (Z 0 ω)) P := fun γ hγ ↦ by
  let μ₀ : Measure 𝓏 := P.map (Z 0)
  have hdiff : Integrable (fun z ↦ ψ γ z - ψ γ₀ z) μ₀ :=
    ((hM'_lp.integrable one_le_two).const_mul R).mono'
      ((hψ_meas γ hγ).sub (hψ_meas γ₀ hγ₀)).aestronglyMeasurable
      (ae_of_all μ₀ fun z ↦ (hψ_lip' γ hγ γ₀ hγ₀ z).trans
        ((mul_comm (M' z) (dist γ γ₀)).le.trans
          (mul_le_mul_of_nonneg_right (Metric.mem_closedBall.mp (hKball hγ)) (hM'_nn z))))
  have hint_μ₀ : Integrable (fun z ↦ ψ γ z) μ₀ :=
    (hdiff.add (hψ₀_lp.integrable one_le_two)).congr (ae_of_all μ₀ fun z ↦ by simp)
  exact (integrable_map_measure hint_μ₀.aestronglyMeasurable hZ0).mp hint_μ₀

private lemma continuousOn_expect_of_env_bound
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏] {d : ℕ}
    {P : Measure Ω} {K : Set (EuclideanSpace ℝ (Fin d))}
    {Z : ℕ → Ω → 𝓏} (hZ0 : AEMeasurable (Z 0) P)
    {h : EuclideanSpace ℝ (Fin d) → 𝓏 → ℝ}
    (hh_cont : ∀ z, ContinuousOn (fun t ↦ h t z) K)
    (hh_meas : ∀ t ∈ K, Measurable (fun z ↦ h t z))
    {M' : 𝓏 → ℝ} (hM'_int : Integrable M' (P.map (Z 0)))
    {D : ℝ} (hh_env : ∀ t ∈ K, ∀ z, |h t z| ≤ D * M' z) :
    ContinuousOn (fun t ↦ ∫ ω', h t (Z 0 ω') ∂P) K :=
  MeasureTheory.continuousOn_of_dominated
    (fun t ht ↦ ((hh_meas t ht).comp_aemeasurable hZ0).aestronglyMeasurable)
    (fun t ht ↦ ae_of_all P fun ω' ↦ by rw [Real.norm_eq_abs]; exact hh_env t ht (Z 0 ω'))
    (((integrable_map_measure hM'_int.aestronglyMeasurable hZ0).mp hM'_int).const_mul D)
    (ae_of_all P fun ω' ↦ hh_cont (Z 0 ω'))

private lemma bddAbove_empirical_dev_on_compact
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏] {d : ℕ}
    {P : Measure Ω} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {Z : ℕ → Ω → 𝓏} (hZ0 : AEMeasurable (Z 0) P)
    {h : EuclideanSpace ℝ (Fin d) → 𝓏 → ℝ}
    (hh_cont : ∀ z, ContinuousOn (fun t ↦ h t z) K)
    (hh_meas : ∀ t ∈ K, Measurable (fun z ↦ h t z))
    {M' : 𝓏 → ℝ} (hM'_int : Integrable M' (P.map (Z 0)))
    {D : ℝ} (hh_env : ∀ t ∈ K, ∀ z, |h t z| ≤ D * M' z) (n : ℕ) (ω : Ω) :
    BddAbove ((fun t ↦ |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, h t (Z i ω)) -
      ∫ ω', h t (Z 0 ω') ∂P|) '' K) :=
  (hK.image_of_continuousOn (((continuousOn_const.mul
    (continuousOn_finsetSum (Finset.range n) fun i _ ↦ hh_cont (Z i ω))).sub
    (continuousOn_expect_of_env_bound hZ0 hh_cont hh_meas hM'_int hh_env)).abs)).bddAbove

private lemma probReal_sqrt_mul_sampleAvg_sub_ge_le
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → 𝓏} (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {f : 𝓏 → ℝ} (hf_meas : Measurable f) (hf_lp : MemLp f 2 (P.map (Z 0)))
    {B : ℝ} (hB : 0 < B) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | B ≤ √(n : ℝ) * |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, f (Z i ω)) -
      ∫ ω', f (Z 0 ω') ∂P|} ≤ √(Var[f; P.map (Z 0)]) / B := by
  let μ₀ : Measure 𝓏 := P.map (Z 0)
  let πμ₀ : Measure (Fin n → 𝓏) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let Z_fin : Ω → (Fin n → 𝓏) := fun ω (i : Fin n) ↦ Z i.1 ω
  have hZ_fin_meas : AEMeasurable Z_fin P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hident i.1).aemeasurable_fst
  have hmap_eq : P.map Z_fin = πμ₀ := map_fin_sample_eq_pi hindep hident n
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let G_pt : (Fin n → 𝓏) → ℝ := fun x ↦ empiricalProcessOfFintype μ₀ x f
  have hG_lp : MemLp G_pt 2 πμ₀ := memLp_empiricalProcessOfFintype
    (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).map_eq) hf_lp
  have hG_meas : Measurable G_pt := measurable_empiricalProcessOfFintype μ₀ hf_meas
  have hG_sq : ∫ x, (G_pt x) ^ 2 ∂πμ₀ = Var[f; μ₀] := by
    have hvar := integral_sq_empiricalExpectation_sub (μ := πμ₀) (P := μ₀)
      (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).map_eq)
      (fun _ _ hij ↦ (iIndepFun_pi (μ := fun _ : Fin n ↦ μ₀) fun _ ↦ aemeasurable_id).indepFun hij)
      hf_lp
    have hsq_eq : (fun x : Fin n → 𝓏 ↦ (G_pt x) ^ 2) =
        fun x ↦ (n : ℝ) * (empiricalExpectation x f - ∫ z, f z ∂μ₀) ^ 2 := by
      ext x; dsimp only [G_pt, empiricalProcessOfFintype_def]
      rw [Fintype.card_fin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hsq_eq, integral_const_mul, hvar, Fintype.card_fin]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hG_abs_int : ∫ x, |G_pt x| ∂πμ₀ ≤ √(Var[f; μ₀]) :=
    (integral_abs_le_l2Norm hG_lp).trans (by rw [l2Norm_def, hG_sq])
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := πμ₀)
    (ae_of_all πμ₀ fun _ ↦ abs_nonneg _) (hG_lp.abs.integrable one_le_two) B
  have hpull : P.real {ω | B ≤ √(n : ℝ) * |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, f (Z i ω)) -
      ∫ ω', f (Z 0 ω') ∂P|} = πμ₀.real {x | B ≤ |G_pt x|} := by
    have hint_eq : ∫ ω', f (Z 0 ω') ∂P = ∫ z, f z ∂μ₀ :=
      (integral_map (hident 0).aemeasurable_fst hf_meas.aestronglyMeasurable).symm
    have hev_eq : Z_fin ⁻¹' ((fun x ↦ ‖G_pt x‖) ⁻¹' Set.Ici B) = {ω | B ≤ √(n : ℝ) *
        |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, f (Z i ω)) - ∫ ω', f (Z 0 ω') ∂P|} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, Real.norm_eq_abs,
        G_pt, empiricalProcessOfFintype_def, empiricalExpectation_def, Fintype.card_fin,
        hint_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [Z_fin]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (Z i ω)) n]
    have hset_pi : {x : Fin n → 𝓏 | B ≤ |G_pt x|} = (fun x ↦ ‖G_pt x‖) ⁻¹' Set.Ici B := by
      ext x; simp [Real.norm_eq_abs]
    rw [hset_pi, ← hev_eq, Measure.real, Measure.real, ← hmap_eq,
      Measure.map_apply_of_aemeasurable hZ_fin_meas (hG_meas.norm measurableSet_Ici)]
  rw [hpull, le_div_iff₀' hB]; exact hmarkov.trans hG_abs_int

end Helpers

/-! ### 1. Uniform `O_P(n^{-1/2})` Empirical Process Tightness -/

section UniformTightness

/-- **Empirical process `O_P(n^{-1/2})` uniform tightness on compact Euclidean sets**
(Equation (17), line 1685: `sup_{γ ∈ K} ‖Ψ_n(γ) - ∇J(γ)‖ = O_P(n^{-1/2})`). -/
theorem empiricalProcess_sup_tight
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    {p q : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin q))] [BorelSpace (EuclideanSpace ℝ (Fin q))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set (EuclideanSpace ℝ (Fin p))} (hK : IsCompact K)
    {Z : ℕ → Ω → 𝓏}
    (hindep : iIndepFun Z P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {ψ : EuclideanSpace ℝ (Fin p) → 𝓏 → EuclideanSpace ℝ (Fin q)}
    (hψ_cont : ∀ z, ContinuousOn (fun γ ↦ ψ γ z) K)
    (hψ_meas : ∀ γ ∈ K, Measurable (fun z ↦ ψ γ z))
    {M : 𝓏 → ℝ} (hM_lp : MemLp M 2 (P.map (Z 0)))
    (hψ_lip : ∀ γ₁ ∈ K, ∀ γ₂ ∈ K, ∀ z, ‖ψ γ₁ z - ψ γ₂ z‖ ≤ M z * dist γ₁ γ₂)
    {γ₀ : EuclideanSpace ℝ (Fin p)} (hγ₀ : γ₀ ∈ K)
    (hψ₀_lp : MemLp (fun z ↦ ψ γ₀ z) 2 (P.map (Z 0))) :
    ∀ η > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      P.real {ω | C ≤ √(n : ℝ) * sSup ((fun γ ↦
        ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, ψ γ (Z i ω)) -
          ∫ ω', ψ γ (Z 0 ω') ∂P‖) '' K)} < η := by
  intro η hη
  let dev : ℕ → EuclideanSpace ℝ (Fin p) → Ω → EuclideanSpace ℝ (Fin q) := fun n γ ω ↦
    (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, ψ γ (Z i ω)) - ∫ ω', ψ γ (Z 0 ω') ∂P
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
    have hsup0 : ∀ ω : Ω, sSup ((fun γ ↦ ‖dev n γ ω‖) '' K) = 0 := fun ω ↦ by
      have heq : (fun γ ↦ ‖dev n γ ω‖) = fun _ ↦ (0 : ℝ) :=
        funext fun γ ↦ by rw [Subsingleton.elim (dev n γ ω) 0, norm_zero]
      rw [heq]; rcases K.eq_empty_or_nonempty with rfl | _ <;> simp [*]
    have hemp : {ω : Ω | (1 : ℝ) ≤ √(n : ℝ) * sSup ((fun γ ↦ ‖dev n γ ω‖) '' K)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (h : (1 : ℝ) ≤ _) ↦ by
        rw [hsup0 ω, mul_zero] at h; linarith
    rw [hemp, measureReal_empty]; exact hη
  let μ₀ : Measure 𝓏 := P.map (Z 0)
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  let M' : 𝓏 → ℝ := fun z ↦ |M z|
  have hM'_lp : MemLp M' 2 μ₀ := hM_lp.norm
  have hψ_lip' : ∀ γ₁ ∈ K, ∀ γ₂ ∈ K, ∀ z, ‖ψ γ₁ z - ψ γ₂ z‖ ≤ M' z * dist γ₁ γ₂ :=
    fun γ₁ h₁ γ₂ h₂ z ↦ (hψ_lip γ₁ h₁ γ₂ h₂ z).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)
  obtain ⟨R₀, hK_sub⟩ := hK.isBounded.subset_closedBall γ₀
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKball : K ⊆ Metric.closedBall γ₀ R :=
    hK_sub.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let φ : Fin q → EuclideanSpace ℝ (Fin p) → 𝓏 → ℝ := fun j γ z ↦ ψ γ z j
  let g : Fin q → EuclideanSpace ℝ (Fin p) → 𝓏 → ℝ := fun j γ z ↦ φ j γ z - φ j γ₀ z
  have hφ_meas : ∀ j γ, γ ∈ K → Measurable (fun z ↦ φ j γ z) := fun j γ hγ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp (hψ_meas γ hγ)
  have hφ_cont : ∀ j z, ContinuousOn (fun γ ↦ φ j γ z) K := fun j z ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn.comp (hψ_cont z) (mapsTo_image _ _)
  have hφ₀_lp : ∀ j : Fin q, MemLp (φ j γ₀) 2 μ₀ := fun j ↦
    hψ₀_lp.mono (hφ_meas j γ₀ hγ₀).aestronglyMeasurable
      (ae_of_all μ₀ fun z ↦ PiLp.norm_apply_le (ψ γ₀ z) j)
  have hg_lip : ∀ j γ₁, γ₁ ∈ K → ∀ γ₂, γ₂ ∈ K → ∀ z,
      |g j γ₁ z - g j γ₂ z| ≤ 1 * ‖γ₁ - γ₂‖ * M' z := fun j γ₁ h₁ γ₂ h₂ z ↦ by
    have hsub : g j γ₁ z - g j γ₂ z = (ψ γ₁ z - ψ γ₂ z) j := by
      dsimp only [g, φ]; rw [PiLp.sub_apply]; ring
    rw [hsub, one_mul, ← dist_eq_norm, mul_comm]
    exact (PiLp.norm_apply_le (ψ γ₁ z - ψ γ₂ z) j).trans (hψ_lip' γ₁ h₁ γ₂ h₂ z)
  have hg_env : ∀ j γ, γ ∈ K → ∀ z, |g j γ z| ≤ R * M' z := fun j γ hγ z ↦ by
    have h1 := hg_lip j γ hγ γ₀ hγ₀ z
    have hg0 : g j γ₀ z = 0 := by simp [g]
    rw [hg0, sub_zero, one_mul, ← dist_eq_norm] at h1
    exact h1.trans
      (mul_le_mul_of_nonneg_right (Metric.mem_closedBall.mp (hKball hγ)) (abs_nonneg _))
  have hψ_int : ∀ γ ∈ K, Integrable (fun ω ↦ ψ γ (Z 0 ω)) P :=
    integrable_of_lipschitz_compact_euclidean hZ0 hψ_meas (fun _ ↦ abs_nonneg _)
      hM'_lp hψ_lip' hγ₀ hψ₀_lp hKball
  let K_chain : ℝ := 48 * √((p : ℝ) + 1) * R * l2Norm μ₀ M' *
    (√(Real.log (2 * (1 + 4 * 1 * R / R)) + 1) + 1)
  have hKchain_nn : 0 ≤ K_chain := by
    have hpos : 0 ≤ 4 * 1 * R / R := by positivity
    have hlog : 0 ≤ Real.log (2 * (1 + 4 * 1 * R / R)) := Real.log_nonneg (by linarith)
    have hl2 : 0 ≤ l2Norm μ₀ M' := l2Norm_nonneg μ₀ M'
    positivity
  let K_tot : ℝ := (∑ j : Fin q, √(Var[φ j γ₀; μ₀])) + (q : ℝ) * K_chain
  have hKtot_nn : 0 ≤ K_tot :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
      (mul_nonneg (Nat.cast_nonneg q) hKchain_nn)
  let C : ℝ := 3 * (q : ℝ) * (K_tot + 1) / η
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  let B : ℝ := C / (3 * (q : ℝ))
  have hB_pos : 0 < B := by positivity
  let devS : (EuclideanSpace ℝ (Fin p) → 𝓏 → ℝ) → EuclideanSpace ℝ (Fin p) → Ω → ℝ :=
    fun f γ ω ↦ |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, f γ (Z i ω)) - ∫ ω', f γ (Z 0 ω') ∂P|
  have hsub_events :
      {ω | C ≤ √(n : ℝ) * sSup ((fun γ ↦ ‖dev n γ ω‖) '' K)} ⊆
      (⋃ j : Fin q, {ω | B ≤ √(n : ℝ) * devS (φ j) γ₀ ω}) ∪
      (⋃ j : Fin q, {ω | B ≤ √(n : ℝ) * sSup ((fun γ ↦ devS (g j) γ ω) '' K)}) := by
    intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hnot
    have hsup_le : √(n : ℝ) * sSup ((fun γ ↦ ‖dev n γ ω‖) '' K) ≤ (2 / 3) * C := by
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      rw [← le_div_iff₀' hsqrt_pos]
      refine csSup_le ⟨‖dev n γ₀ ω‖, ⟨γ₀, hγ₀, rfl⟩⟩ ?_
      rintro _ ⟨γ, hγK, rfl⟩
      rw [le_div_iff₀' hsqrt_pos]
      have hcoord_sum : √(n : ℝ) * ‖dev n γ ω‖ ≤
          ∑ j : Fin q, (√(n : ℝ) * devS (φ j) γ₀ ω + √(n : ℝ) * devS (g j) γ ω) := by
        calc √(n : ℝ) * ‖dev n γ ω‖
          _ ≤ √(n : ℝ) * ∑ j : Fin q, |dev n γ ω j| :=
              mul_le_mul_of_nonneg_left (norm_euclideanSpace_le_sum_abs _) (Real.sqrt_nonneg _)
          _ = ∑ j : Fin q, √(n : ℝ) * devS (φ j) γ ω := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                dsimp only [dev, devS, φ]; rw [euclideanSpace_sampleDev_apply (hψ_int γ hγK)]
          _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
              rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              have hint_g : ∫ ω', g j γ (Z 0 ω') ∂P =
                  ∫ ω', φ j γ (Z 0 ω') ∂P - ∫ ω', φ j γ₀ (Z 0 ω') ∂P := integral_sub
                ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hψ_int γ hγK))
                ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hψ_int γ₀ hγ₀))
              dsimp only [devS]
              rw [show (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, φ j γ (Z i ω)) -
                  ∫ ω', φ j γ (Z 0 ω') ∂P = ((n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, φ j γ₀ (Z i ω)) -
                  ∫ ω', φ j γ₀ (Z 0 ω') ∂P) + ((n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g j γ (Z i ω)) -
                  ∫ ω', g j γ (Z 0 ω') ∂P) by
                rw [hint_g]; dsimp only [g]; simp only [Finset.sum_sub_distrib, mul_sub]; ring]
              exact abs_add_le _ _
      have hg_sup_le : ∀ j : Fin q,
          √(n : ℝ) * devS (g j) γ ω ≤ √(n : ℝ) * sSup ((fun t ↦ devS (g j) t ω) '' K) :=
        fun j ↦ mul_le_mul_of_nonneg_left (le_csSup (bddAbove_empirical_dev_on_compact hK hZ0
          (fun z ↦ (hφ_cont j z).sub continuousOn_const)
          (fun t ht ↦ (hφ_meas j t ht).sub (hφ_meas j γ₀ hγ₀))
          (hM'_lp.integrable one_le_two) (hg_env j) n ω) ⟨γ, hγK, rfl⟩) (Real.sqrt_nonneg _)
      have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
      have hsum_lt : ∑ j : Fin q,
          (√(n : ℝ) * devS (φ j) γ₀ ω + √(n : ℝ) * devS (g j) γ ω) < (2 / 3) * C :=
        calc _ < ∑ _j : Fin q, (B + B) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
              fun j _ ↦ add_lt_add (hnot.1 j) ((hg_sup_le j).trans_lt (hnot.2 j))
          _ = (q : ℝ) * (B + B) := by simp [nsmul_eq_mul]; ring
          _ = (2 / 3) * C := by dsimp only [B]; field_simp [hq_pos.ne']; ring
      exact (hcoord_sum.trans_lt hsum_lt).le
    linarith
  have hbi1 := measureReal_biUnion_finset_le' (P := P) (Finset.univ : Finset (Fin q))
    (fun j ↦ {ω | B ≤ √(n : ℝ) * devS (φ j) γ₀ ω})
  have hbi2 := measureReal_biUnion_finset_le' (P := P) (Finset.univ : Finset (Fin q))
    (fun j ↦ {ω | B ≤ √(n : ℝ) * sSup ((fun γ ↦ devS (g j) γ ω) '' K)})
  simp only [Finset.mem_univ, Set.iUnion_true] at hbi1 hbi2
  calc P.real {ω | C ≤ √(n : ℝ) * sSup ((fun γ ↦ ‖dev n γ ω‖) '' K)}
    _ ≤ (∑ j : Fin q, P.real {ω | B ≤ √(n : ℝ) * devS (φ j) γ₀ ω}) +
        (∑ j : Fin q, P.real {ω | B ≤ √(n : ℝ) * sSup ((fun γ ↦ devS (g j) γ ω) '' K)}) :=
        (measureReal_mono hsub_events (measure_ne_top P _)).trans
          ((measureReal_union_le _ _).trans (add_le_add hbi1 hbi2))
    _ ≤ (∑ j : Fin q, √(Var[φ j γ₀; μ₀]) / B) + (∑ _j : Fin q, K_chain / B) :=
        add_le_add (Finset.sum_le_sum fun j _ ↦
            probReal_sqrt_mul_sampleAvg_sub_ge_le hindep hident (hφ_meas j γ₀ hγ₀) (hφ₀_lp j)
              hB_pos hn)
          (Finset.sum_le_sum fun j _ ↦ measureReal_sSup_empiricalProcess_ge_le hn hK hγ₀ hR hKball
            hindep hident (funext fun z ↦ sub_self (φ j γ₀ z))
            (fun z ↦ (hφ_cont j z).sub continuousOn_const)
            (fun γ hγ ↦ (hφ_meas j γ hγ).sub (hφ_meas j γ₀ hγ₀))
            zero_le_one hR hM'_lp (hg_lip j) (hg_env j) hB_pos)
    _ = K_tot / B := by
        rw [← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [K_tot]; ring
    _ = (K_tot / (K_tot + 1)) * η := by
        dsimp only [B, C]; field_simp [hq_pos.ne', hη.ne', (by linarith : (0 : ℝ) < K_tot + 1).ne']
    _ < 1 * η := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (lt_add_one _)) hη
    _ = η := one_mul η

end UniformTightness

/-! ### 2. Asymptotic Stochastic Equicontinuity -/

section StochasticEquicontinuity

private def pairEmbed {p : ℕ}
    (u : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin (p + p)) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp u.1) (WithLp.ofLp u.2))

private def pairProj1 {p : ℕ} (w : EuclideanSpace ℝ (Fin (p + p))) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i : Fin p ↦ w (Fin.castAdd p i))

private def pairProj2 {p : ℕ} (w : EuclideanSpace ℝ (Fin (p + p))) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i : Fin p ↦ w (Fin.natAdd p i))

private lemma continuous_pairEmbed (p : ℕ) : Continuous (@pairEmbed p) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (p + p) ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · rw [show (fun u : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        Fin.append u.1.ofLp u.2.ofLp (Fin.castAdd p i)) = fun u ↦ u.1.ofLp i from
      funext fun u ↦ Fin.append_left u.1.ofLp u.2.ofLp i]
    exact (continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).comp continuous_fst)
  · rw [show (fun u : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        Fin.append u.1.ofLp u.2.ofLp (Fin.natAdd p i)) = fun u ↦ u.2.ofLp i from
      funext fun u ↦ Fin.append_right u.1.ofLp u.2.ofLp i]
    exact (continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).comp continuous_snd)

private lemma continuous_pairProj1 (p : ℕ) : Continuous (@pairProj1 p) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_pi fun i ↦
    (continuous_apply (Fin.castAdd p i)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (p + p) ↦ ℝ)))

private lemma continuous_pairProj2 (p : ℕ) : Continuous (@pairProj2 p) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_pi fun i ↦
    (continuous_apply (Fin.natAdd p i)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (p + p) ↦ ℝ)))

private lemma pairProj1_sub_norm_le {p : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (p + p))) :
    ‖pairProj1 w₁ - pairProj1 w₂‖ ≤ ‖w₁ - w₂‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_add]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma pairProj2_sub_norm_le {p : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (p + p))) :
    ‖pairProj2 w₁ - pairProj2 w₂‖ ≤ ‖w₁ - w₂‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_add]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma pairEmbed_sub_norm_le {p : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :
    ‖pairEmbed u₁ - pairEmbed u₂‖ ≤ ‖u₁.1 - u₂.1‖ + ‖u₁.2 - u₂.2‖ := by
  rw [← Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _)), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_; rw [Fin.sum_univ_add]
  have hs1 : ∑ i : Fin p, ‖(pairEmbed u₁ - pairEmbed u₂) (Fin.castAdd p i)‖ ^ 2 =
      ‖u₁.1 - u₂.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ‖Fin.append u₁.1.ofLp u₁.2.ofLp (Fin.castAdd p i) -
        Fin.append u₂.1.ofLp u₂.2.ofLp (Fin.castAdd p i)‖ ^ 2 = ‖u₁.1.ofLp i - u₂.1.ofLp i‖ ^ 2
      rw [Fin.append_left, Fin.append_left]
  have hs2 : ∑ i : Fin p, ‖(pairEmbed u₁ - pairEmbed u₂) (Fin.natAdd p i)‖ ^ 2 =
      ‖u₁.2 - u₂.2‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ‖Fin.append u₁.1.ofLp u₁.2.ofLp (Fin.natAdd p i) -
        Fin.append u₂.1.ofLp u₂.2.ofLp (Fin.natAdd p i)‖ ^ 2 = ‖u₁.2.ofLp i - u₂.2.ofLp i‖ ^ 2
      rw [Fin.append_right, Fin.append_right]
  rw [hs1, hs2]; nlinarith [norm_nonneg (u₁.1 - u₂.1), norm_nonneg (u₁.2 - u₂.2)]

/-- **Asymptotic stochastic equicontinuity of empirical processes on compact Euclidean sets**
(Equation (21), line 1747; van der Vaart & Wellner §2.8.3). -/
theorem empiricalProcess_equicontinuous_in_prob
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    {p q : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin q))] [BorelSpace (EuclideanSpace ℝ (Fin q))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set (EuclideanSpace ℝ (Fin p))} (hK : IsCompact K)
    {Z : ℕ → Ω → 𝓏}
    (hindep : iIndepFun Z P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {ψ : EuclideanSpace ℝ (Fin p) → 𝓏 → EuclideanSpace ℝ (Fin q)}
    (hψ_cont : ∀ z, ContinuousOn (fun γ ↦ ψ γ z) K)
    (hψ_meas : ∀ γ ∈ K, Measurable (fun z ↦ ψ γ z))
    {M : 𝓏 → ℝ} (hM_lp : MemLp M 2 (P.map (Z 0)))
    (hψ_lip : ∀ γ₁ ∈ K, ∀ γ₂ ∈ K, ∀ z, ‖ψ γ₁ z - ψ γ₂ z‖ ≤ M z * dist γ₁ γ₂)
    {γ₀ : EuclideanSpace ℝ (Fin p)} (hγ₀ : γ₀ ∈ K)
    (hψ₀_lp : MemLp (fun z ↦ ψ γ₀ z) 2 (P.map (Z 0))) :
    ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      P.real {ω | ε ≤ sSup {‖(√(n : ℝ) •
        ((n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, ψ γ₁ (Z i ω)) - ∫ ω', ψ γ₁ (Z 0 ω') ∂P)) -
        (√(n : ℝ) •
        ((n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, ψ γ₂ (Z i ω)) - ∫ ω', ψ γ₂ (Z 0 ω') ∂P))‖ |
        (γ₁ ∈ K) (γ₂ ∈ K) (_hdist : dist γ₁ γ₂ ≤ δ)}} < η := by
  intro ε hε η hη
  let empProc : ℕ → EuclideanSpace ℝ (Fin p) → Ω → EuclideanSpace ℝ (Fin q) := fun n γ ω ↦
    √(n : ℝ) • ((n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, ψ γ (Z i ω)) - ∫ ω', ψ γ (Z 0 ω') ∂P)
  let modSet : ℕ → ℝ → Ω → Set ℝ := fun n r ω ↦
    {‖empProc n γ₁ ω - empProc n γ₂ ω‖ | (γ₁ ∈ K) (γ₂ ∈ K) (_hdist : dist γ₁ γ₂ ≤ r)}
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
    have hsup0 : ∀ ω : Ω, sSup (modSet n 1 ω) = 0 := fun ω ↦ by
      have hsub : ∀ x ∈ modSet n 1 ω, x = 0 := by
        rintro _ ⟨γ₁, _, γ₂, _, _, rfl⟩; rw [Subsingleton.elim (_ - _) 0, norm_zero]
      rcases Set.eq_empty_or_nonempty (modSet n 1 ω) with hemp | hne
      · rw [hemp, Real.sSup_empty]
      · exact le_antisymm (csSup_le hne fun x hx ↦ (hsub x hx).le)
          (Real.sSup_nonneg fun x hx ↦ by obtain ⟨γ₁, _, γ₂, _, _, rfl⟩ := hx; exact norm_nonneg _)
    have hemp : {ω : Ω | ε ≤ sSup (modSet n 1 ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (h : ε ≤ _) ↦ by
        rw [hsup0 ω] at h; linarith
    rw [hemp, measureReal_empty]; exact hη
  let μ₀ : Measure 𝓏 := P.map (Z 0)
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  let M' : 𝓏 → ℝ := fun z ↦ |M z|
  have hM'_lp : MemLp M' 2 μ₀ := hM_lp.norm
  have hψ_lip' : ∀ γ₁ ∈ K, ∀ γ₂ ∈ K, ∀ z, ‖ψ γ₁ z - ψ γ₂ z‖ ≤ M' z * dist γ₁ γ₂ :=
    fun γ₁ h₁ γ₂ h₂ z ↦ (hψ_lip γ₁ h₁ γ₂ h₂ z).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)
  obtain ⟨R₀, hK_sub⟩ := hK.isBounded.subset_closedBall γ₀
  let R₀' : ℝ := max R₀ 0
  have hKball₀ : K ⊆ Metric.closedBall γ₀ R₀' :=
    hK_sub.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let R : ℝ := max (4 * R₀') 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hproj1_embed : ∀ u : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
      pairProj1 (pairEmbed u) = u.1 := fun u ↦ by ext i; exact Fin.append_left u.1.ofLp u.2.ofLp i
  have hproj2_embed : ∀ u : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
      pairProj2 (pairEmbed u) = u.2 := fun u ↦ by ext i; exact Fin.append_right u.1.ofLp u.2.ofLp i
  let w₀ : EuclideanSpace ℝ (Fin (p + p)) := pairEmbed (γ₀, γ₀)
  have hψ_int : ∀ γ ∈ K, Integrable (fun ω ↦ ψ γ (Z 0 ω)) P :=
    integrable_of_lipschitz_compact_euclidean hZ0 hψ_meas (fun _ ↦ abs_nonneg _)
      hM'_lp hψ_lip' hγ₀ hψ₀_lp hKball₀
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let B : ℝ := ε / (2 * (q : ℝ))
  have hB_pos : 0 < B := by positivity
  let C_pref : ℝ := (q : ℝ) * (48 * √(((p + p : ℕ) : ℝ) + 1) * l2Norm μ₀ M') / B
  have hlim_δ : Tendsto (fun δ : ℝ ↦
      C_pref * (δ * (√(Real.log (2 * (1 + (4 * 2 * R) / δ)) + 1) + 1)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa using
      (tendsto_mul_sqrt_log_one_add_div_zero (by positivity : 0 < 4 * 2 * R)).const_mul C_pref
  obtain ⟨δ, hδ_small, hδ_pos⟩ :=
    ((tendsto_order.1 hlim_δ).2 η hη).and self_mem_nhdsWithin |>.exists
  refine ⟨δ, hδ_pos, ?_⟩
  let K_emb : Set (EuclideanSpace ℝ (Fin (p + p))) :=
    pairEmbed '' ((K ×ˢ K) ∩ {u | dist u.1 u.2 ≤ δ})
  have hKemb_comp : IsCompact K_emb :=
    ((hK.prod hK).inter_right
      (isClosed_le (continuous_fst.dist continuous_snd) continuous_const)).image
      (continuous_pairEmbed p)
  have hw₀_mem : w₀ ∈ K_emb := ⟨(γ₀, γ₀), ⟨⟨hγ₀, hγ₀⟩, by simp [hδ_pos.le]⟩, rfl⟩
  have hKemb_ball : K_emb ⊆ Metric.closedBall w₀ R := by
    rintro _ ⟨u, ⟨⟨hu1, hu2⟩, _⟩, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖pairEmbed u - pairEmbed (γ₀, γ₀)‖
      _ ≤ ‖u.1 - γ₀‖ + ‖u.2 - γ₀‖ := pairEmbed_sub_norm_le u (γ₀, γ₀)
      _ ≤ R₀' + R₀' := add_le_add
          (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hKball₀ hu1))
          (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hKball₀ hu2))
      _ ≤ 4 * R₀' := by linarith [le_max_right R₀ (0 : ℝ)]
      _ ≤ R := le_max_left _ _
  have hKemb_proj1 : ∀ w ∈ K_emb, pairProj1 w ∈ K := by
    rintro _ ⟨u, ⟨⟨hu1, _⟩, _⟩, rfl⟩; rw [hproj1_embed]; exact hu1
  have hKemb_proj2 : ∀ w ∈ K_emb, pairProj2 w ∈ K := by
    rintro _ ⟨u, ⟨⟨_, hu2⟩, _⟩, rfl⟩; rw [hproj2_embed]; exact hu2
  have hKemb_dist : ∀ w ∈ K_emb, dist (pairProj1 w) (pairProj2 w) ≤ δ := by
    rintro _ ⟨u, ⟨_, hud⟩, rfl⟩; rw [hproj1_embed, hproj2_embed]; exact hud
  let h : Fin q → EuclideanSpace ℝ (Fin (p + p)) → 𝓏 → ℝ :=
    fun j w z ↦ ψ (pairProj1 w) z j - ψ (pairProj2 w) z j
  have hh0 : ∀ j : Fin q, h j w₀ = 0 := fun j ↦ by
    ext z; simp [h, w₀, hproj1_embed, hproj2_embed]
  have hh_cont : ∀ j z, ContinuousOn (fun w ↦ h j w z) K_emb := fun j z ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn.comp
      ((hψ_cont z).comp (continuous_pairProj1 p).continuousOn hKemb_proj1) (mapsTo_image _ _)).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn.comp
      ((hψ_cont z).comp (continuous_pairProj2 p).continuousOn hKemb_proj2) (mapsTo_image _ _))
  have hh_meas : ∀ j w, w ∈ K_emb → Measurable (fun z ↦ h j w z) := fun j w hw ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp
      (hψ_meas (pairProj1 w) (hKemb_proj1 w hw))).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp
        (hψ_meas (pairProj2 w) (hKemb_proj2 w hw)))
  have hh_lip : ∀ j w₁, w₁ ∈ K_emb → ∀ w₂, w₂ ∈ K_emb → ∀ z,
      |h j w₁ z - h j w₂ z| ≤ 2 * ‖w₁ - w₂‖ * M' z := fun j w₁ h₁ w₂ h₂ z ↦ by
    have hrew : h j w₁ z - h j w₂ z =
        (ψ (pairProj1 w₁) z - ψ (pairProj1 w₂) z) j -
          (ψ (pairProj2 w₁) z - ψ (pairProj2 w₂) z) j := by
      dsimp only [h]; simp only [PiLp.sub_apply]; ring
    rw [hrew]
    calc |(ψ (pairProj1 w₁) z - ψ (pairProj1 w₂) z) j -
          (ψ (pairProj2 w₁) z - ψ (pairProj2 w₂) z) j|
      _ ≤ |(ψ (pairProj1 w₁) z - ψ (pairProj1 w₂) z) j| +
            |(ψ (pairProj2 w₁) z - ψ (pairProj2 w₂) z) j| := abs_sub _ _
      _ ≤ ‖ψ (pairProj1 w₁) z - ψ (pairProj1 w₂) z‖ +
            ‖ψ (pairProj2 w₁) z - ψ (pairProj2 w₂) z‖ :=
          add_le_add (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ j)
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ j)
      _ ≤ M' z * dist (pairProj1 w₁) (pairProj1 w₂) +
            M' z * dist (pairProj2 w₁) (pairProj2 w₂) :=
          add_le_add
            (hψ_lip' (pairProj1 w₁) (hKemb_proj1 w₁ h₁) (pairProj1 w₂) (hKemb_proj1 w₂ h₂) z)
            (hψ_lip' (pairProj2 w₁) (hKemb_proj2 w₁ h₁) (pairProj2 w₂) (hKemb_proj2 w₂ h₂) z)
      _ ≤ M' z * ‖w₁ - w₂‖ + M' z * ‖w₁ - w₂‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (pairProj1_sub_norm_le w₁ w₂) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (pairProj2_sub_norm_le w₁ w₂) (abs_nonneg _))
      _ = 2 * ‖w₁ - w₂‖ * M' z := by ring
  have hh_env : ∀ j w, w ∈ K_emb → ∀ z, |h j w z| ≤ δ * M' z := fun j w hw z ↦ by
    have hrew : h j w z = (ψ (pairProj1 w) z - ψ (pairProj2 w) z) j := by
      dsimp only [h]; rw [PiLp.sub_apply]
    rw [hrew, mul_comm]
    exact (PiLp.norm_apply_le _ j).trans
      ((hψ_lip' (pairProj1 w) (hKemb_proj1 w hw) (pairProj2 w) (hKemb_proj2 w hw) z).trans
        (mul_le_mul_of_nonneg_left (hKemb_dist w hw) (abs_nonneg _)))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  let devH : Fin q → EuclideanSpace ℝ (Fin (p + p)) → Ω → ℝ := fun j w ω ↦
    |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, h j w (Z i ω)) - ∫ ω', h j w (Z 0 ω') ∂P|
  have hsub_events :
      {ω | ε ≤ sSup (modSet n δ ω)} ⊆
      ⋃ j : Fin q, {ω | B ≤ √(n : ℝ) * sSup ((fun w ↦ devH j w ω) '' K_emb)} := by
    intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hsup_le : sSup (modSet n δ ω) ≤ ε / 2 := by
      refine csSup_le ⟨0, ⟨γ₀, hγ₀, γ₀, hγ₀, by simp [hδ_pos.le], by simp⟩⟩ ?_
      rintro _ ⟨γ₁, hγ₁K, γ₂, hγ₂K, hdist, rfl⟩
      let w : EuclideanSpace ℝ (Fin (p + p)) := pairEmbed (γ₁, γ₂)
      have hwK : w ∈ K_emb := ⟨(γ₁, γ₂), ⟨⟨hγ₁K, hγ₂K⟩, hdist⟩, rfl⟩
      have hcoord_le : ‖empProc n γ₁ ω - empProc n γ₂ ω‖ ≤
          ∑ j : Fin q, √(n : ℝ) * devH j w ω :=
        (norm_euclideanSpace_le_sum_abs _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [empProc, devH]
          rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            euclideanSpace_sampleDev_apply (hψ_int γ₁ hγ₁K),
            euclideanSpace_sampleDev_apply (hψ_int γ₂ hγ₂K),
            ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          congr 2
          have hint_h : ∫ ω', h j w (Z 0 ω') ∂P =
              ∫ ω', ψ γ₁ (Z 0 ω') j ∂P - ∫ ω', ψ γ₂ (Z 0 ω') j ∂P := by
            simpa [h, w, hproj1_embed, hproj2_embed] using integral_sub
              ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hψ_int γ₁ hγ₁K))
              ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hψ_int γ₂ hγ₂K))
          rw [hint_h]; dsimp only [h, w]
          simp only [hproj1_embed, hproj2_embed, Finset.sum_sub_distrib, mul_sub]; ring)
      have hsup_j : ∀ j : Fin q,
          √(n : ℝ) * devH j w ω ≤ √(n : ℝ) * sSup ((fun u ↦ devH j u ω) '' K_emb) := fun j ↦
        mul_le_mul_of_nonneg_left (le_csSup (bddAbove_empirical_dev_on_compact hKemb_comp hZ0
          (hh_cont j) (hh_meas j) (hM'_lp.integrable one_le_two) (hh_env j) n ω) ⟨w, hwK, rfl⟩)
          (Real.sqrt_nonneg _)
      have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
      have hsum_lt : ∑ j : Fin q, √(n : ℝ) * devH j w ω < ε / 2 :=
        calc _ < ∑ _j : Fin q, B := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
              (hsup_j j).trans_lt (hnot j)
          _ = (q : ℝ) * B := by simp [nsmul_eq_mul]
          _ = ε / 2 := by dsimp only [B]; field_simp [hq_pos.ne']
      exact (hcoord_le.trans_lt hsum_lt).le
    linarith
  have hbi := measureReal_biUnion_finset_le' (P := P) (Finset.univ : Finset (Fin q))
    (fun j ↦ {ω | B ≤ √(n : ℝ) * sSup ((fun w ↦ devH j w ω) '' K_emb)})
  simp only [Finset.mem_univ, Set.iUnion_true] at hbi
  calc P.real {ω | ε ≤ sSup (modSet n δ ω)}
    _ ≤ ∑ j : Fin q, P.real {ω | B ≤ √(n : ℝ) * sSup ((fun u ↦ devH j u ω) '' K_emb)} :=
        (measureReal_mono hsub_events (measure_ne_top P _)).trans hbi
    _ ≤ ∑ _j : Fin q, (48 * √(((p + p : ℕ) : ℝ) + 1) * δ * l2Norm μ₀ M' *
          (√(Real.log (2 * (1 + (4 * 2 * R) / δ)) + 1) + 1)) / B :=
        Finset.sum_le_sum fun j _ ↦ measureReal_sSup_empiricalProcess_ge_le hn hKemb_comp hw₀_mem
          hR hKemb_ball hindep hident (hh0 j) (hh_cont j) (hh_meas j)
          (by norm_num) hδ_pos hM'_lp (hh_lip j) (hh_env j) hB_pos
    _ = C_pref * (δ * (√(Real.log (2 * (1 + (4 * 2 * R) / δ)) + 1) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [C_pref]; ring
    _ < η := hδ_small

end StochasticEquicontinuity

end Papers.arxiv_2605_13284
