module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afrah Al-Harby, Ezzedine Mliki, "Exact
   finite-sample inference for multi-mixed fractional Brownian motion with drift",
   arXiv:2609.16976v1, https://arxiv.org/abs/2609.16976v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.Malliavin.NourdinPeccati
public import Papers.arxiv_2609_16976.MalliavinIsonormal

import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Asymptotic Normality, Second Wiener Chaos Malliavin Proof, and Special Cases

Exact and asymptotic normality of the drift and scale MLEs (Theorem 4.12), joint convergence with
diagonal limiting covariance, Lemma 4.13 (Equation (4.10)) and the second Wiener chaos /
Nourdin–Peccati proof of Equation (4.9) (both on `stdGaussianPi (Fin N)` here and on an arbitrary
ambient real Hilbert space `ℌ` in `MalliavinIsonormal`), special-case Hurst parameter models
(Remark 4.14), and an explicit joint non-vacuity witness (`arXiv:2609.16976v1`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section AsymptoticNormalityDefinitions

/-- Normalized drift estimator `√d_N (θ̂^{(N)} - θ)` (Equation (4.8)). -/
noncomputable def driftAsympStat (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ : ℝ)
    (z : Fin N → ℝ) : ℝ :=
  Real.sqrt (infoScalar h H N) * (thetaHat h H N z - θ)

lemma driftAsympStat_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ : ℝ) :
    driftAsympStat h H N θ = fun z ↦ Real.sqrt (infoScalar h H N) * (thetaHat h H N z - θ) := by
  rfl

@[simp]
lemma driftAsympStat_apply (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ : ℝ) (z : Fin N → ℝ) :
    driftAsympStat h H N θ z = Real.sqrt (infoScalar h H N) * (thetaHat h H N z - θ) := by
  rfl

end AsymptoticNormalityDefinitions

section AsymptoticNormalityElementary

private lemma measurable_driftAsympStat (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ : ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ driftAsympStat h H N θ z.ofLp := by
  simp only [driftAsympStat_def, thetaHat_def, dotProduct, Matrix.mulVec]
  fun_prop

private lemma tendstoInDistribution_gridSample_of_modelLaw
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ}
    (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {φ : (N : ℕ) → (Fin N → ℝ) → ℝ}
    (hφ_meas : ∀ N, Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ φ N z.ofLp)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ}
    (hmod : let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
        fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
      TendstoInDistribution (fun N (z : EuclideanSpace ℝ (Fin N)) ↦ φ N z.ofLp)
        atTop W (fun N ↦ modelLaw h H N θ α) P') :
    have _ : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
    TendstoInDistribution
      (fun N ω ↦ φ N (gridSample h N (driftedMmfbmProcess θ α B) ω))
      atTop W (fun _ ↦ P) P' := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
    fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
  refine ⟨fun N ↦ ((hφ_meas N).comp_aemeasurable
    (hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α).aemeasurable).congr
      (.of_forall fun _ ↦ by simp [gridSampleLp_def]),
    hmod.aemeasurable_limit, hmod.tendsto.congr fun N ↦ ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  have hcomp : HasLaw (fun ω ↦ φ N (gridSample h N (driftedMmfbmProcess θ α B) ω))
      ((modelLaw h H N θ α).map (fun z : EuclideanSpace ℝ (Fin N) ↦ φ N z.ofLp)) P :=
    (HasLaw.comp (⟨(hφ_meas N).aemeasurable, rfl⟩ :
      HasLaw (fun z : EuclideanSpace ℝ (Fin N) ↦ φ N z.ofLp) _ (modelLaw h H N θ α))
      (hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α)).congr
      (.of_forall fun ω ↦ by simp [Function.comp_apply, gridSampleLp_def])
  exact hcomp.map_eq.symm

/-- **Theorem 4.12 (Equation (4.8), canonical law)**: for every `N ≥ 1`,
`√d_N (θ̂^{(N)} - θ) ~ N(0, α²)`. -/
theorem hasLaw_driftAsympStat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin N) ↦ driftAsympStat h H N θ z.ofLp)
      (gaussianReal 0 ⟨α ^ 2, sq_nonneg α⟩) (modelLaw h H N θ α) := by
  have hstd := hasLaw_thetaHat_std_modelLaw hh hm hH hN θ hα
  have hmul := gaussianReal_const_mul hstd α
  have hfn : (fun z : EuclideanSpace ℝ (Fin N) ↦
      α * (Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ) / α)) =
      fun z : EuclideanSpace ℝ (Fin N) ↦ driftAsympStat h H N θ z.ofLp := by
    ext z
    rw [driftAsympStat_apply]
    field_simp [hα.ne']
  rw [hfn, mul_zero] at hmul
  refine ⟨hmul.aemeasurable, ?_⟩
  rw [hmul.map_eq, mul_one]
  congr 1

/-- **Theorem 4.12 (Equation (4.8), process form)**: for every `N ≥ 1`,
`√d_N (θ̂^{(N)} - θ) ~ N(0, α²)` on `(Ω, P)`. -/
theorem hasLaw_driftAsympStat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasLaw (fun ω ↦ driftAsympStat h H N θ (gridSample h N (driftedMmfbmProcess θ α B) ω))
      (gaussianReal 0 ⟨α ^ 2, sq_nonneg α⟩) P := by
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  have hmod := (hasLaw_driftAsympStat_modelLaw hh hm hH hN θ hα).comp hZ
  have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦ driftAsympStat h H N θ z.ofLp) ∘
      gridSampleLp h N (driftedMmfbmProcess θ α B)) =
      fun ω ↦ driftAsympStat h H N θ (gridSample h N (driftedMmfbmProcess θ α B) ω) := by
    ext ω; rw [Function.comp_apply, gridSampleLp_def]
  rwa [hfn] at hmod

/-- **Theorem 4.12 (Equation (4.8), canonical asymptotic convergence)**:
`√d_N (θ̂^{(N)} - θ) →^d N(0, α²)` as `N → ∞`. -/
theorem tendstoInDistribution_driftAsympStat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (θ : ℝ) {α : ℝ} (hα : 0 < α)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 ⟨α ^ 2, sq_nonneg α⟩) P') :
    let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
      fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
    TendstoInDistribution
      (fun N (z : EuclideanSpace ℝ (Fin N)) ↦ driftAsympStat h H N θ z.ofLp)
      atTop W (fun N ↦ modelLaw h H N θ α) P' := by
  let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
    fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
  refine ⟨fun N ↦ (measurable_driftAsympStat h H N θ).aemeasurable, hW.aemeasurable, ?_⟩
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact (hasLaw_driftAsympStat_modelLaw hh hm hH hN θ hα).map_eq.trans hW.map_eq.symm

/-- **Theorem 4.12 (Equation (4.8), process-level convergence)**:
`√d_N (θ̂^{(N)}(Z) - θ) →^d N(0, α²)` on `(Ω, P)` as `N → ∞`. -/
theorem tendstoInDistribution_driftAsympStat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ : ℝ) {α : ℝ} (hα : 0 < α)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 ⟨α ^ 2, sq_nonneg α⟩) P') :
    have _ : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
    TendstoInDistribution
      (fun N ω ↦ driftAsympStat h H N θ (gridSample h N (driftedMmfbmProcess θ α B) ω))
      atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_gridSample_of_modelLaw hm hH hB hh θ α
    (fun N ↦ measurable_driftAsympStat h H N θ)
    (tendstoInDistribution_driftAsympStat_modelLaw hh hm hH θ hα hW)

private lemma memLp_two_id_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    MemLp (id : ℝ → ℝ) 2 (chiSquaredMeasure k) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr <|
    ((integrable_rpow_chiSquaredMeasure_iff hk 2).mpr (by linarith)).congr
      ((ae_nonneg_chiSquaredMeasure k).mono fun x _ ↦ by simp)

private lemma hasLaw_eval_infinitePi_chiSquared (j : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω j) (chiSquaredMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ chiSquaredMeasure 1) := by
  have : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  exact ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

private lemma tendstoInDistribution_chiSquared_std_aux {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) P') :
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ chiSquaredMeasure 1
    have _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure zero_le_one
    have _ : IsProbabilityMeasure P₀ := inferInstance
    TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → ℝ) ↦
        ((∑ j ∈ Finset.range (N - 1), ω j) - ((N : ℝ) - 1)) /
          Real.sqrt (2 * ((N : ℝ) - 1)))
      atTop W (fun _ ↦ P₀) P' := by
  have : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ chiSquaredMeasure 1
  have : IsProbabilityMeasure P₀ := inferInstance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ (ω j - 1) / Real.sqrt 2
  have hlaw0 : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (chiSquaredMeasure 1) P₀ :=
    hasLaw_eval_infinitePi_chiSquared 0
  have h0 : ∫ ω, X 0 ω ∂P₀ = 0 := by
    have hcomp := hlaw0.integral_comp (f := fun x : ℝ ↦ (x - 1) / Real.sqrt 2) (by fun_prop)
    have hint_id : Integrable (fun x : ℝ ↦ x) (chiSquaredMeasure 1) :=
      (memLp_two_id_chiSquaredMeasure zero_lt_one).integrable one_le_two
    dsimp only [X]
    simp_rw [Function.comp_def, div_eq_mul_inv] at hcomp ⊢
    rw [hcomp, integral_mul_const, integral_sub hint_id (integrable_const 1),
      integral_id_chiSquaredMeasure zero_le_one, integral_const, probReal_univ, one_smul,
      sub_self, zero_mul]
  have h1 : ∫ ω, X 0 ω ^ 2 ∂P₀ = 1 := by
    have hcomp := hlaw0.integral_comp (f := fun x : ℝ ↦ ((x - 1) / Real.sqrt 2) ^ 2) (by fun_prop)
    have hrew : (fun x : ℝ ↦ ((x - 1) / Real.sqrt 2) ^ 2) =
        fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2 := by
      ext x; rw [div_pow, Real.sq_sqrt zero_le_two]; ring
    have hvar : Var[id; chiSquaredMeasure 1] =
        ∫ x : ℝ, (x - 1) ^ 2 ∂(chiSquaredMeasure 1) := by
      rw [variance_eq_integral measurable_id.aemeasurable]
      simp only [id_eq]
      rw [integral_id_chiSquaredMeasure zero_le_one]
    rw [show (fun ω ↦ X 0 ω ^ 2) =
        (fun x ↦ ((x - 1) / Real.sqrt 2) ^ 2) ∘ (fun ω ↦ ω 0) from rfl,
      hcomp, hrew, integral_const_mul, ← hvar, variance_id_chiSquaredMeasure zero_le_one]
    norm_num
  have hindep : iIndepFun X P₀ := by
    have hpi : iIndepFun (fun j (ω : ℕ → ℝ) ↦ ω j) P₀ := by
      simpa using iIndepFun_infinitePi (P := fun _ : ℕ ↦ chiSquaredMeasure 1)
        (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
    exact hpi.comp (fun _ x ↦ (x - 1) / Real.sqrt 2) (fun _ ↦ by fun_prop)
  have hident : ∀ j, IdentDistrib (X j) (X 0) P₀ P₀ := fun j ↦ by
    have hm_fn : Measurable (fun x : ℝ ↦ (x - 1) / Real.sqrt 2) := by fun_prop
    have hj : HasLaw (X j) ((chiSquaredMeasure 1).map fun x : ℝ ↦ (x - 1) / Real.sqrt 2) P₀ :=
      ⟨hm_fn.comp_aemeasurable (hasLaw_eval_infinitePi_chiSquared j).aemeasurable, by
        rw [show (X j) = (fun x : ℝ ↦ (x - 1) / Real.sqrt 2) ∘ fun ω ↦ ω j from rfl,
          ← Measure.map_map hm_fn (measurable_pi_apply j),
          (hasLaw_eval_infinitePi_chiSquared j).map_eq]⟩
    have h0' : HasLaw (X 0) ((chiSquaredMeasure 1).map fun x : ℝ ↦ (x - 1) / Real.sqrt 2) P₀ :=
      ⟨hm_fn.comp_aemeasurable hlaw0.aemeasurable, by
        rw [show (X 0) = (fun x : ℝ ↦ (x - 1) / Real.sqrt 2) ∘ fun ω ↦ ω 0 from rfl,
          ← Measure.map_map hm_fn (measurable_pi_apply 0), hlaw0.map_eq]⟩
    exact ⟨hj.aemeasurable, h0'.aemeasurable, hj.map_eq.trans h0'.map_eq.symm⟩
  let k : ℕ → ℕ := fun N ↦ N - 1
  let c : ℕ → ℕ → ℝ := fun N _ ↦ if 2 ≤ N then (Real.sqrt ((N : ℝ) - 1))⁻¹ else 0
  have hc_sq : Tendsto (fun N ↦ ∑ j ∈ Finset.range (k N), c N j ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
    simp only [c, k, ite_eq_left_iff.mpr fun h ↦ absurd hN h, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [inv_pow, Real.sq_sqrt hN1.le]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := Nat.cast_pred (by omega)
    rw [hcast, mul_inv_cancel₀ hN1.ne', NNReal.coe_one]
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ j < k N, |c N j| ≤ ε := by
    intro ε hε
    filter_upwards [eventually_ge_atTop (⌊ε⁻¹ ^ 2⌋₊ + 2)] with N hN j _
    have hN2 : 2 ≤ N := by omega
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN2; linarith
    have hgt : ε⁻¹ ^ 2 < (N : ℝ) - 1 := by
      have hfl : ε⁻¹ ^ 2 < (⌊ε⁻¹ ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : (⌊ε⁻¹ ^ 2⌋₊ : ℝ) + 2 ≤ N := by exact_mod_cast hN
      linarith
    simp only [c, ite_eq_left_iff.mpr fun h ↦ absurd hN2 h, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine ((inv_lt_comm₀ hε (Real.sqrt_pos.mpr hN1)).mp ?_).le
    rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
  have hclt := tendstoInDistribution_sum_mul_of_identDistrib h0 h1 hindep hident hc_sq hc_max hW
  have hmeas_out : ∀ N : ℕ, Measurable fun ω : ℕ → ℝ ↦
      ((∑ j ∈ Finset.range (N - 1), ω j) - ((N : ℝ) - 1)) /
        Real.sqrt (2 * ((N : ℝ) - 1)) := fun N ↦ by
    have hsum : Measurable fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range (N - 1), ω j :=
      Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    fun_prop
  refine ⟨fun N ↦ (hmeas_out N).aemeasurable, hW.aemeasurable, ?_⟩
  refine hclt.tendsto.congr' (eventually_ge_atTop 2 |>.mono fun N hN ↦ ?_)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  congr 1
  ext ω
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := Nat.cast_pred (by omega)
  simp only [k, c, ite_eq_left_iff.mpr fun h ↦ absurd hN h]
  simp only [X, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hcast]
  rw [Real.sqrt_mul zero_le_two, mul_inv, mul_comm (Real.sqrt 2)⁻¹]
  ring

private lemma hasLaw_range_sum_infinitePi_chiSquared {N : ℕ} (hN : 1 ≤ N) :
    HasLaw (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range (N - 1), ω j)
      (chiSquaredMeasure ((N : ℝ) - 1))
      (Measure.infinitePi fun _ : ℕ ↦ chiSquaredMeasure 1) := by
  have : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ chiSquaredMeasure 1
  have hpi : iIndepFun (fun (j : Fin (N - 1)) (ω : ℕ → ℝ) ↦ ω j.1) P₀ := by
    have h0 : iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j) P₀ := by
      simpa using iIndepFun_infinitePi (P := fun _ : ℕ ↦ chiSquaredMeasure 1)
        (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
    exact h0.precomp Fin.val_injective
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hpi
    (k := fun _ : Fin (N - 1) ↦ (1 : ℝ)) (fun j ↦ hasLaw_eval_infinitePi_chiSquared j.1)
  have heq_fn : (fun ω : ℕ → ℝ ↦ ∑ j : Fin (N - 1), ω j.1) =
      fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range (N - 1), ω j := by
    ext ω; exact Fin.sum_univ_eq_sum_range (fun j ↦ ω j) (N - 1)
  have heq_deg : (∑ _ : Fin (N - 1), (1 : ℝ)) = (N : ℝ) - 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pred hN]
  rwa [heq_fn, heq_deg] at hsum

private lemma tendstoInDistribution_chiSquared_scaled_modelLaw
    {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
      fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
    TendstoInDistribution
      (fun (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) ↦
        ((N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 - ((N : ℝ) - 1)) /
          Real.sqrt (2 * ((N : ℝ) - 1)))
      atTop W (fun N ↦ modelLaw h H N θ α) P' := by
  let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
    fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
  have : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hP₀ := tendstoInDistribution_chiSquared_std_aux hW
  have hmeas_X : ∀ N, Measurable fun z : EuclideanSpace ℝ (Fin N) ↦
      ((N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 - ((N : ℝ) - 1)) /
        Real.sqrt (2 * ((N : ℝ) - 1)) := fun N ↦ by
    have hm1 := measurable_alphaSqHat_aux h H N
    fun_prop
  refine ⟨fun N ↦ (hmeas_X N).aemeasurable, hW.aemeasurable, ?_⟩
  refine hP₀.tendsto.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  let g : ℝ → ℝ := fun q ↦ (q - ((N : ℝ) - 1)) / Real.sqrt (2 * ((N : ℝ) - 1))
  have hg : Measurable g := by fun_prop
  have h1 := ((⟨hg.aemeasurable, rfl⟩ : HasLaw g _ _).comp
    (hasLaw_range_sum_infinitePi_chiSquared hN)).map_eq
  have h2 := ((⟨hg.aemeasurable, rfl⟩ : HasLaw g _ _).comp
    (hasLaw_alphaSqHat_scaled_modelLaw hh hm hH hN θ hα)).map_eq
  exact h1.trans h2.symm
where
  measurable_alphaSqHat_aux (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
      Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp := by
    simp only [alphaSqHat_def, dotProduct, Matrix.mulVec]
    fun_prop

/-- **Theorem 4.12 (Equation (4.9), canonical law, elementary CLT + Slutsky proof)**:
`F_N = (1 / α²) √(N / 2) (α̂_N² - α²) →^d N(0, 1)` under `modelLaw h H N θ α`. -/
theorem tendstoInDistribution_scaleAsympStat_modelLaw
    {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
      fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
    TendstoInDistribution
      (fun (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) ↦ scaleAsympStat h H N α z.ofLp)
      atTop W (fun N ↦ modelLaw h H N θ α) P' := by
  let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
    fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
  have hQ := tendstoInDistribution_chiSquared_scaled_modelLaw hh hm hH θ hα hW
  let a : ℕ → ℝ := fun N ↦ Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
  let b : ℕ → ℝ := fun N ↦ -(Real.sqrt (2 * (N : ℝ)))⁻¹
  let ab : (N : ℕ) → EuclideanSpace ℝ (Fin N) → ℝ × ℝ := fun N _ ↦ (a N, b N)
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    have hdiv : Tendsto (fun N : ℕ ↦ 1 - (1 : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hdiv' : Tendsto (fun N : ℕ ↦ ((N : ℝ) - 1) / (N : ℝ)) atTop (𝓝 1) :=
      hdiv.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN0])
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hdiv'
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have h2N : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_two (tendsto_natCast_atTop_atTop (R := ℝ))
    have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h2N)
    simpa [b] using hinv.neg
  have hab_lim : Tendsto (fun N ↦ (a N, b N)) atTop (𝓝 ((1 : ℝ), (0 : ℝ))) :=
    ha_lim.prodMk_nhds hb_lim
  have hab_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ (modelLaw h H N θ α).real {z | ε ≤ dist (ab N z) ((1 : ℝ), (0 : ℝ))})
        atTop (𝓝 0) := fun ε hε ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hab_lim.eventually (Metric.ball_mem_nhds ((1 : ℝ), (0 : ℝ)) hε)] with N hN
    have hempty : {z : EuclideanSpace ℝ (Fin N) | ε ≤ dist (ab N z) ((1 : ℝ), (0 : ℝ))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ not_lt_of_ge hz hN
    rw [hempty, measureReal_empty]
  have hslut := hQ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℝ × ℝ × ℝ ↦ p.2.1 * p.1 + p.2.2) (by fun_prop) (fun _ ↦ aemeasurable_const)
    hab_prob
  have hcomp_id : (fun ω' ↦ (1 : ℝ) * W ω' + (0 : ℝ)) = W := by ext ω'; ring
  rw [hcomp_id] at hslut
  refine ⟨fun N ↦ (measurable_scaleAsympStat h H N α).aemeasurable, hW.aemeasurable, ?_⟩
  refine hslut.tendsto.congr' (eventually_ge_atTop 2 |>.mono fun N hN ↦ ?_)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  congr 1
  ext z
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  dsimp only [ab, a, b]
  rw [scaleAsympStat_apply, Real.sqrt_div hN1.le, Real.sqrt_div hN0.le]
  have hmul_rt : Real.sqrt ((N : ℝ) - 1) / Real.sqrt (N : ℝ) *
      (((N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 - ((N : ℝ) - 1)) /
        Real.sqrt (2 * ((N : ℝ) - 1))) =
      ((N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 - ((N : ℝ) - 1)) / Real.sqrt (2 * (N : ℝ)) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    have hs1 : Real.sqrt ((N : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hN1).ne'
    have hs0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs1, hs0, hs2]
  rw [hmul_rt, Real.sqrt_mul zero_le_two]
  have hs0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hα.ne', hs0, hs2]
  rw [Real.sq_sqrt hN0.le]
  ring

/-- **Theorem 4.12 (Equation (4.9), process-level convergence)**:
`F_N(Z) = (1 / α²) √(N / 2) (α̂_N²(Z) - α²) →^d N(0, 1)` on `(Ω, P)`. -/
theorem tendstoInDistribution_scaleAsympStat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ : ℝ) {α : ℝ} (hα : 0 < α)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    have _ : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
    TendstoInDistribution
      (fun N ω ↦ scaleAsympStat h H N α (gridSample h N (driftedMmfbmProcess θ α B) ω))
      atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_gridSample_of_modelLaw hm hH hB hh θ α
    (fun N ↦ measurable_scaleAsympStat h H N α)
    (tendstoInDistribution_scaleAsympStat_modelLaw hh hm hH θ hα hW)

private lemma tendstoInDistribution_prodMk_of_indepFun
    {E₁ E₂ Ω₁ Ω₂ Ω' : Type*} {Ω : ℕ → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {m₂ : MeasurableSpace Ω₂} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [SecondCountableTopology E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    {X : (i : ℕ) → Ω i → E₁} {Y : (i : ℕ) → Ω i → E₂}
    {Z₁ : Ω₁ → E₁} {Z₂ : Ω₂ → E₂} {W₁ : Ω' → E₁} {W₂ : Ω' → E₂}
    (h_indep : ∀ i, IndepFun (X i) (Y i) (μ i))
    (hX : TendstoInDistribution X atTop Z₁ μ μ₁)
    (hY : TendstoInDistribution Y atTop Z₂ μ μ₂)
    (hW_indep : IndepFun W₁ W₂ ν)
    (hW₁ : IdentDistrib W₁ Z₁ ν μ₁) (hW₂ : IdentDistrib W₂ Z₂ ν μ₂) :
    TendstoInDistribution (fun i ω ↦ (X i ω, Y i ω)) atTop (fun ω ↦ (W₁ ω, W₂ ω)) μ ν := by
  have hX_cf := (tendstoInDistribution_iff_tendsto_charFun
    hX.forall_aemeasurable hW₁.aemeasurable_snd).mp hX
  have hY_cf := (tendstoInDistribution_iff_tendsto_charFun
    hY.forall_aemeasurable hW₂.aemeasurable_snd).mp hY
  let X_lp : (i : ℕ) → Ω i → WithLp 2 (E₁ × E₂) := fun i ω ↦ WithLp.toLp 2 (X i ω, Y i ω)
  let W_lp : Ω' → WithLp 2 (E₁ × E₂) := fun ω ↦ WithLp.toLp 2 (W₁ ω, W₂ ω)
  have hX_lp_meas : ∀ i, AEMeasurable (X_lp i) (μ i) := fun i ↦
    (WithLp.prod_continuous_toLp (p := 2) (α := E₁) (β := E₂)).measurable.comp_aemeasurable
      ((hX.forall_aemeasurable i).prodMk (hY.forall_aemeasurable i))
  have hW_lp_meas : AEMeasurable W_lp ν :=
    (WithLp.prod_continuous_toLp (p := 2) (α := E₁) (β := E₂)).measurable.comp_aemeasurable
      (hW₁.aemeasurable_fst.prodMk hW₂.aemeasurable_fst)
  have h_lp : TendstoInDistribution X_lp atTop W_lp μ ν := by
    rw [tendstoInDistribution_iff_tendsto_charFun hX_lp_meas hW_lp_meas]
    intro t
    have hlhs : ∀ i, charFun ((μ i).map (X_lp i)) t =
        charFun ((μ i).map (X i)) (WithLp.ofLp t).1 *
          charFun ((μ i).map (Y i)) (WithLp.ofLp t).2 := fun i ↦ by
      have hmap : (μ i).map (X_lp i) =
          (((μ i).map (X i)).prod ((μ i).map (Y i))).map (WithLp.toLp 2) := by
        rw [← (h_indep i).map_prod_eq_prod_map_map
            (hX.forall_aemeasurable i) (hY.forall_aemeasurable i),
          AEMeasurable.map_map_of_aemeasurable
            (WithLp.prod_continuous_toLp (p := 2) (α := E₁) (β := E₂)).measurable.aemeasurable
            ((hX.forall_aemeasurable i).prodMk (hY.forall_aemeasurable i))]
        rfl
      rw [hmap, charFun_prod]
    have hrhs : charFun (ν.map W_lp) t =
        charFun (μ₁.map Z₁) (WithLp.ofLp t).1 * charFun (μ₂.map Z₂) (WithLp.ofLp t).2 := by
      have hmap : ν.map W_lp = ((μ₁.map Z₁).prod (μ₂.map Z₂)).map (WithLp.toLp 2) := by
        rw [← hW₁.map_eq, ← hW₂.map_eq,
          ← hW_indep.map_prod_eq_prod_map_map hW₁.aemeasurable_fst hW₂.aemeasurable_fst,
          AEMeasurable.map_map_of_aemeasurable
            (WithLp.prod_continuous_toLp (p := 2) (α := E₁) (β := E₂)).measurable.aemeasurable
            (hW₁.aemeasurable_fst.prodMk hW₂.aemeasurable_fst)]
        rfl
      rw [hmap, charFun_prod]
    simp_rw [hlhs, hrhs]
    exact (hX_cf (WithLp.ofLp t).1).mul (hY_cf (WithLp.ofLp t).2)
  simpa [Function.comp_def, X_lp, W_lp] using
    h_lp.continuous_comp (WithLp.prod_continuous_ofLp (p := 2) (α := E₁) (β := E₂))

/-- Independence of `driftAsympStat` and `scaleAsympStat` for every `N : ℕ` under `modelLaw`. -/
theorem indepFun_driftAsympStat_scaleAsympStat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    IndepFun (fun z : EuclideanSpace ℝ (Fin N) ↦ driftAsympStat h H N θ z.ofLp)
      (fun z : EuclideanSpace ℝ (Fin N) ↦ scaleAsympStat h H N α z.ofLp)
      (modelLaw h H N θ α) := by
  have : IsProbabilityMeasure (modelLaw h H N θ α) := modelLaw_isProbabilityMeasure h H N θ α
  rcases eq_or_ne N 0 with rfl | hN0
  · have hconst : (fun z : EuclideanSpace ℝ (Fin 0) ↦ driftAsympStat h H 0 θ z.ofLp) =
        fun _ ↦ Real.sqrt (infoScalar h H 0) * (0 - θ) := by
      ext z; simp [driftAsympStat_apply, thetaHat_def]
    rw [hconst]
    exact indepFun_const_left _ _
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    have hind := indepFun_thetaHat_alphaSqHat_modelLaw hh hm hH hN1 θ hα
    simpa only [Function.comp_def, driftAsympStat_apply, scaleAsympStat_apply] using hind.comp
      (φ := fun t ↦ Real.sqrt (infoScalar h H N) * (t - θ))
      (ψ := fun s ↦ (1 / α ^ 2) * Real.sqrt ((N : ℝ) / 2) * (s - α ^ 2))
      (by fun_prop) (by fun_prop)

/-- Independence of `driftAsympStat` and `scaleAsympStat` for every `N : ℕ` on `(Ω, P)`. -/
theorem indepFun_driftAsympStat_scaleAsympStat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (N : ℕ) (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    IndepFun (fun ω ↦ driftAsympStat h H N θ (gridSample h N (driftedMmfbmProcess θ α B) ω))
      (fun ω ↦ scaleAsympStat h H N α (gridSample h N (driftedMmfbmProcess θ α B) ω)) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  rcases eq_or_ne N 0 with rfl | hN0
  · have hconst :
        (fun ω ↦ driftAsympStat h H 0 θ (gridSample h 0 (driftedMmfbmProcess θ α B) ω)) =
        fun _ ↦ Real.sqrt (infoScalar h H 0) * (0 - θ) := by
      ext ω; simp [driftAsympStat_apply, thetaHat_def]
    rw [hconst]
    exact indepFun_const_left _ _
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    have hind := indepFun_thetaHat_alphaSqHat hm hH hB hh hN1 θ hα
    simpa only [Function.comp_def, driftAsympStat_apply, scaleAsympStat_apply] using hind.comp
      (φ := fun t ↦ Real.sqrt (infoScalar h H N) * (t - θ))
      (ψ := fun s ↦ (1 / α ^ 2) * Real.sqrt ((N : ℝ) / 2) * (s - α ^ 2))
      (by fun_prop) (by fun_prop)

/-- **Theorem 4.12 (joint convergence with diagonal covariance, canonical law)**:
`(√d_N (θ̂ - θ), F_N) →^d (W₁, W₂)` with `W₁ ~ N(0, α²)`, `W₂ ~ N(0, 1)`, `IndepFun W₁ W₂ ν`,
and diagonal covariance `cov[W₁, W₂; ν] = 0`. -/
theorem tendstoInDistribution_joint_asymptoticNormality_modelLaw
    {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {W₁ W₂ : Ω' → ℝ}
    (hW₁ : HasLaw W₁ (gaussianReal 0 ⟨α ^ 2, sq_nonneg α⟩) ν)
    (hW₂ : HasLaw W₂ (gaussianReal 0 1) ν) (hW_ind : IndepFun W₁ W₂ ν) :
    let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
      fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
    TendstoInDistribution
      (fun (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) ↦
        (driftAsympStat h H N θ z.ofLp, scaleAsympStat h H N α z.ofLp))
      atTop (fun ω ↦ (W₁ ω, W₂ ω)) (fun N ↦ modelLaw h H N θ α) ν ∧
      Var[W₁; ν] = α ^ 2 ∧ Var[W₂; ν] = 1 ∧ cov[W₁, W₂; ν] = 0 := by
  let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
    fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
  have hconv := tendstoInDistribution_prodMk_of_indepFun
    (fun N ↦ indepFun_driftAsympStat_scaleAsympStat_modelLaw hh hm hH N θ hα)
    (tendstoInDistribution_driftAsympStat_modelLaw hh hm hH θ hα hW₁)
    (tendstoInDistribution_scaleAsympStat_modelLaw hh hm hH θ hα hW₂)
    hW_ind (IdentDistrib.refl hW₁.aemeasurable) (IdentDistrib.refl hW₂.aemeasurable)
  have hV₁ : Var[W₁; ν] = α ^ 2 :=
    hW₁.variance_eq.trans (variance_id_gaussianReal (μ := (0 : ℝ)) (v := ⟨α ^ 2, sq_nonneg α⟩))
  have hV₂ : Var[W₂; ν] = 1 :=
    hW₂.variance_eq.trans (by simp)
  have hcov : cov[W₁, W₂; ν] = 0 :=
    hW_ind.covariance_eq_zero (hW₁.memLp (memLp_id_gaussianReal 2))
      (hW₂.memLp (memLp_id_gaussianReal 2))
  exact ⟨hconv, hV₁, hV₂, hcov⟩

/-- **Theorem 4.12 (joint convergence with diagonal covariance, process form)**:
`(√d_N (θ̂(Z) - θ), F_N(Z)) →^d (W₁, W₂)` on `(Ω, P)` with `cov[W₁, W₂; ν] = 0`. -/
theorem tendstoInDistribution_joint_asymptoticNormality
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ}
    (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ : ℝ) {α : ℝ} (hα : 0 < α)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {W₁ W₂ : Ω' → ℝ} (hW₁ : HasLaw W₁ (gaussianReal 0 ⟨α ^ 2, sq_nonneg α⟩) ν)
    (hW₂ : HasLaw W₂ (gaussianReal 0 1) ν) (hW_ind : IndepFun W₁ W₂ ν) :
    have _ : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
    TendstoInDistribution
      (fun (N : ℕ) ω ↦
        (driftAsympStat h H N θ (gridSample h N (driftedMmfbmProcess θ α B) ω),
          scaleAsympStat h H N α (gridSample h N (driftedMmfbmProcess θ α B) ω)))
      atTop (fun ω ↦ (W₁ ω, W₂ ω)) (fun _ ↦ P) ν ∧
      Var[W₁; ν] = α ^ 2 ∧ Var[W₂; ν] = 1 ∧ cov[W₁, W₂; ν] = 0 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hconv := tendstoInDistribution_prodMk_of_indepFun
    (fun N ↦ indepFun_driftAsympStat_scaleAsympStat hm hH hB hh N θ hα)
    (tendstoInDistribution_driftAsympStat hm hH hB hh θ hα hW₁)
    (tendstoInDistribution_scaleAsympStat hm hH hB hh θ hα hW₂)
    hW_ind (IdentDistrib.refl hW₁.aemeasurable) (IdentDistrib.refl hW₂.aemeasurable)
  have hV₁ : Var[W₁; ν] = α ^ 2 :=
    hW₁.variance_eq.trans (variance_id_gaussianReal (μ := (0 : ℝ)) (v := ⟨α ^ 2, sq_nonneg α⟩))
  have hV₂ : Var[W₂; ν] = 1 :=
    hW₂.variance_eq.trans (by simp)
  have hcov : cov[W₁, W₂; ν] = 0 :=
    hW_ind.covariance_eq_zero (hW₁.memLp (memLp_id_gaussianReal 2))
      (hW₂.memLp (memLp_id_gaussianReal 2))
  exact ⟨hconv, hV₁, hV₂, hcov⟩

end AsymptoticNormalityElementary

section MalliavinSecondChaosProof

/-- Canonical finite-coordinate standard Gaussian product measure `γ^ι = ⨂_{i ∈ ι} N(0, 1)`. -/
noncomputable abbrev stdGaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)

private lemma hasLaw_eigenvectorBasis_ofLp_stdGaussianPi {h : ℝ} (hh : 0 < h) {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ : ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin N) ↦
        ((isHermitian_canonProjMatrix h H N).eigenvectorBasis.repr
          (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N))).ofLp)
      (stdGaussianPi (Fin N)) (modelLaw h H N θ α) := by
  let b := (isHermitian_canonProjMatrix h H N).eigenvectorBasis
  have hV := hasLaw_whitenMap_stdGaussian_modelLaw hh hm hH N θ hα
  have hrepr : HasLaw (fun z : EuclideanSpace ℝ (Fin N) ↦
        b.repr (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N)))
      (stdGaussian (EuclideanSpace ℝ (Fin N))) (modelLaw h H N θ α) :=
    HasLaw.comp ⟨b.repr.continuous.measurable.aemeasurable, stdGaussian_map b.repr⟩ hV
  have hofLp_eq : (stdGaussian (EuclideanSpace ℝ (Fin N))).map
      (WithLp.ofLp : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) = stdGaussianPi (Fin N) := by
    rw [← map_pi_eq_stdGaussian,
      Measure.map_map (PiLp.continuous_ofLp (p := 2) (fun _ : Fin N ↦ ℝ)).measurable
        (PiLp.continuous_toLp (p := 2) (fun _ : Fin N ↦ ℝ)).measurable]
    simp [Function.comp_def]
  exact (⟨(PiLp.continuous_ofLp (p := 2) (fun _ : Fin N ↦ ℝ)).measurable.aemeasurable,
    hofLp_eq⟩ : HasLaw (WithLp.ofLp : EuclideanSpace ℝ (Fin N) → Fin N → ℝ)
      (stdGaussianPi (Fin N)) (stdGaussian (EuclideanSpace ℝ (Fin N)))).comp hrepr

/-- Canonical 2nd-Wiener-chaos element `\widetilde{G}_N = (2N)^{-1/2} \sum_i \mu_i (y_i^2 - 1)`
in `L²(stdGaussianPi (Fin N))` (`Lemma 4.13`). -/
noncomputable def malliavinScaleChaos (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Lp ℝ 2 (stdGaussianPi (Fin N)) :=
  ∑ i : Fin N,
    ((Real.sqrt (2 * (N : ℝ)))⁻¹ * (canonProjEigenvalues h H N i * Real.sqrt 2)) •
      TauCeti.gaussianHermitePiBasis ℝ (Fin N) (2 • Pi.single i 1)

lemma malliavinScaleChaos_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    malliavinScaleChaos h H N = ∑ i : Fin N,
      ((Real.sqrt (2 * (N : ℝ)))⁻¹ * (canonProjEigenvalues h H N i * Real.sqrt 2)) •
        TauCeti.gaussianHermitePiBasis ℝ (Fin N) (2 • Pi.single i 1) := by rfl

private lemma two_smul_single_mem_fiber {N : ℕ} (i : Fin N) :
    (2 • Pi.single i (1 : ℕ)) ∈ multiIndexFiber (Fin N) 2 := by
  rw [mem_multiIndexFiber_iff]; simp [← Finset.mul_sum]

private lemma hermitePiFun_single_val {N : ℕ} (i : Fin N) (k : ℕ) (y : Fin N → ℝ) :
    hermitePiFun (Pi.single i k) y =
      Polynomial.aeval (y i) (Polynomial.hermite k) / Real.sqrt (Nat.factorial k) := by
  rw [hermitePiFun_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i,
      Polynomial.aeval (y j) (Polynomial.hermite ((Pi.single i k : Fin N → ℕ) j)) /
        Real.sqrt (Nat.factorial ((Pi.single i k : Fin N → ℕ) j)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), Polynomial.hermite_zero,
        Nat.factorial_zero]
      simp
  rw [Pi.single_eq_same, h1, mul_one]

private lemma hermitePiFun_two_smul_single {N : ℕ} (i : Fin N) (y : Fin N → ℝ) :
    hermitePiFun (2 • Pi.single i 1) y = (y i ^ 2 - 1) / Real.sqrt 2 := by
  have heq : (2 • Pi.single i (1 : ℕ) : Fin N → ℕ) = Pi.single i 2 := by
    ext j; by_cases hj : j = i <;> simp [hj]
  have h2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ 1, Polynomial.hermite_one, Polynomial.derivative_X]; ring
  rw [heq, hermitePiFun_single_val, h2, Nat.factorial_two]; simp

private lemma hermitePiFun_single_one {N : ℕ} (i : Fin N) (y : Fin N → ℝ) :
    hermitePiFun (Pi.single i 1) y = y i := by
  rw [hermitePiFun_single_val, Polynomial.hermite_one, Nat.factorial_one]; simp

private lemma coeFn_finsetSum_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {κ : Type*} (s : Finset κ) (f : κ → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by rw [hx, Pi.zero_apply]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum]

/-- Almost-everywhere quadratic formula for `malliavinScaleChaos h H N`
(`Lemma 4.13`). -/
theorem malliavinScaleChaos_ae_eq (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    (⇑(malliavinScaleChaos h H N) : (Fin N → ℝ) → ℝ) =ᵐ[stdGaussianPi (Fin N)]
      fun y ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹ *
        ∑ i : Fin N, canonProjEigenvalues h H N i * (y i ^ 2 - 1) := by
  have hterm : ∀ i : Fin N,
      (⇑(((Real.sqrt (2 * (N : ℝ)))⁻¹ * (canonProjEigenvalues h H N i * Real.sqrt 2)) •
        TauCeti.gaussianHermitePiBasis ℝ (Fin N) (2 • Pi.single i 1)) : (Fin N → ℝ) → ℝ)
        =ᵐ[stdGaussianPi (Fin N)]
      fun y ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹ * (canonProjEigenvalues h H N i * (y i ^ 2 - 1)) := by
    intro i
    filter_upwards [Lp.coeFn_smul
        ((Real.sqrt (2 * (N : ℝ)))⁻¹ * (canonProjEigenvalues h H N i * Real.sqrt 2))
        (TauCeti.gaussianHermitePiBasis ℝ (Fin N) (2 • Pi.single i 1)),
      coeFn_gaussianHermitePiBasis_eq_hermitePiFun (ι := Fin N) (2 • Pi.single i 1)]
      with y hsmul hb
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hb, hermitePiFun_two_smul_single]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]
  filter_upwards [coeFn_finsetSum_lp (κ := Fin N) Finset.univ _, ae_all_iff.mpr hterm] with
    y hsum hy
  rw [malliavinScaleChaos_def, hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hy i

/-- **Lemma 4.13 (2nd Wiener chaos membership)**:
`\widetilde{G}_N ∈ wienerChaosSubmodule (Fin N) 2`. -/
theorem malliavinScaleChaos_mem_wienerChaosSubmodule (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    malliavinScaleChaos h H N ∈ wienerChaosSubmodule (Fin N) 2 :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (gaussianHermitePiBasis_mem_wienerChaosSubmodule (two_smul_single_mem_fiber i))

/-- **Lemma 4.13 (Second moment)**: `E[\widetilde{G}_N²] = (N - 1) / N` for `1 ≤ N`. -/
theorem integral_malliavinScaleChaos_sq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    ∫ y, (malliavinScaleChaos h H N y) ^ 2 ∂(stdGaussianPi (Fin N)) = ((N : ℝ) - 1) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq : ∫ y, (malliavinScaleChaos h H N y) ^ 2 ∂(stdGaussianPi (Fin N)) =
      ‖malliavinScaleChaos h H N‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [sq])
  rw [hsq, ← real_inner_self_eq_norm_sq, malliavinScaleChaos_def]
  let B := TauCeti.gaussianHermitePiBasis ℝ (Fin N)
  let c : Fin N → ℝ := fun i ↦
    (Real.sqrt (2 * (N : ℝ)))⁻¹ * (canonProjEigenvalues h H N i * Real.sqrt 2)
  have hnorm_sum : ⟪∑ i : Fin N, c i • B (2 • Pi.single i 1),
      ∑ j : Fin N, c j • B (2 • Pi.single j 1)⟫ = ∑ i : Fin N, c i ^ 2 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        B.orthonormal.1 _, one_pow, mul_one, sq]
    · intro j _ hji
      have hne : (2 • Pi.single i (1 : ℕ) : Fin N → ℕ) ≠ 2 • Pi.single j 1 := fun heq ↦ by
        have hi := congrFun heq i; simp [hji.symm] at hi
      rw [real_inner_smul_left, real_inner_smul_right, B.orthonormal.2 hne, mul_zero, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hnorm_sum]
  have hterm : ∀ i : Fin N, c i ^ 2 = canonProjEigenvalues h H N i / N := fun i ↦ by
    dsimp only [c]
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two,
      canonProjEigenvalues_sq hh hm hH hN i]
    field_simp [hNpos.ne']
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div,
    sum_canonProjEigenvalues hh hm hH hN]

private lemma malliavinDeriv_gaussianHermitePiBasis_two_smul_single {N : ℕ} (i₀ j : Fin N) :
    malliavinDeriv (TauCeti.gaussianHermitePiBasis ℝ (Fin N) (2 • Pi.single i₀ 1)) j =
      if j = i₀ then
        Real.sqrt 2 • TauCeti.gaussianHermitePiBasis ℝ (Fin N) (Pi.single i₀ 1)
      else 0 := by
  let B := TauCeti.gaussianHermitePiBasis ℝ (Fin N)
  let e₀ : Fin N → ℕ := 2 • Pi.single i₀ 1
  have hmal := (inMalliavinSobolev_of_mem_wienerChaosSubmodule
    (gaussianHermitePiBasis_mem_wienerChaosSubmodule
      (two_smul_single_mem_fiber i₀))).hasMalliavinDerivative
  apply B.repr.injective; ext b; dsimp only [B]
  rw [hmal.gaussianHermitePiBasis_repr_eq j b,
    (TauCeti.gaussianHermitePiBasis ℝ (Fin N)).repr_self, lp.single_apply]
  by_cases hj : j = i₀
  · subst hj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, (TauCeti.gaussianHermitePiBasis ℝ (Fin N)).repr_self, lp.single_apply]
    have hiff : Function.update b j (b j + 1) = e₀ ↔ b = Pi.single j 1 := by
      refine ⟨fun heq ↦ funext fun k ↦ ?_, fun hb ↦ funext fun k ↦ ?_⟩
      · have hk := congrFun heq k
        by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self, e₀, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, mul_one] at hk ⊢; omega
        · simp only [Function.update_of_ne hkj, e₀, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne hkj, mul_zero] at hk ⊢; exact hk
      · subst hb; by_cases hkj : k = j <;> simp [e₀, hkj]
    by_cases hb : b = Pi.single j 1
    · have h1 := hiff.mpr hb
      rw [h1, Pi.single_eq_same, hb, Pi.single_eq_same]; simp
    · have h1 : Function.update b j (b j + 1) ≠ e₀ := fun h ↦ hb (hiff.mp h)
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hb, mul_zero, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, map_zero, lp.coeFn_zero, Pi.zero_apply]
    have hne : Function.update b j (b j + 1) ≠ e₀ := fun heq ↦ by
      have h1 := congrFun heq j
      simp only [Function.update_self, e₀, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hj, mul_zero] at h1
      exact Nat.succ_ne_zero _ h1
    rw [Pi.single_eq_of_ne hne, mul_zero]

private lemma hasMalliavinDerivative_finsetSum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) {F : κ → Lp ℝ 2 (stdGaussianPi ι)} {G : κ → ι → Lp ℝ 2 (stdGaussianPi ι)}
    (h : ∀ k ∈ s, HasMalliavinDerivative (F k) (G k)) :
    HasMalliavinDerivative (∑ k ∈ s, F k) (∑ k ∈ s, G k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasMalliavinDerivative.zero
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun l hl ↦ h l (Finset.mem_insert_of_mem hl))

/-- **Lemma 4.13 (Equation (4.10), canonical Gaussian coordinate form)**:
`‖D \widetilde{G}_N‖_{\Hi}² = (2 / N) \sum_i \mu_i y_i²` almost everywhere on
`(Fin N → ℝ, stdGaussianPi (Fin N))`. See `isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal`
and `isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal_of_whiten` in `MalliavinIsonormal` for the
pointwise `P`-a.e. identity on an arbitrary real Hilbert space `ℌ`. -/
theorem malliavinDeriv_norm_sq_malliavinScaleChaos {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ y ∂(stdGaussianPi (Fin N)),
      ∑ j : Fin N, (malliavinDeriv (malliavinScaleChaos h H N) j y) ^ 2 =
        (2 / (N : ℝ)) * ∑ j : Fin N, canonProjEigenvalues h H N j * y j ^ 2 := by
  let B := TauCeti.gaussianHermitePiBasis ℝ (Fin N)
  let c : Fin N → ℝ := fun i ↦
    (Real.sqrt (2 * (N : ℝ)))⁻¹ * (canonProjEigenvalues h H N i * Real.sqrt 2)
  have hmal_sum := hasMalliavinDerivative_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    (inMalliavinSobolev_of_mem_wienerChaosSubmodule (gaussianHermitePiBasis_mem_wienerChaosSubmodule
      (two_smul_single_mem_fiber i))).hasMalliavinDerivative.smul (c i)
  have hderiv_eq : malliavinDeriv (malliavinScaleChaos h H N) =
      ∑ i : Fin N, c i • malliavinDeriv (B (2 • Pi.single i 1)) := by
    rw [malliavinScaleChaos_def]; exact hmal_sum.malliavinDeriv_eq
  have hcoord : ∀ j : Fin N, malliavinDeriv (malliavinScaleChaos h H N) j =
      ((Real.sqrt (2 * (N : ℝ)))⁻¹ * (2 * canonProjEigenvalues h H N j)) •
        B (Pi.single j 1) := fun j ↦ by
    rw [hderiv_eq, Finset.sum_apply]
    dsimp only [B]
    simp_rw [Pi.smul_apply, malliavinDeriv_gaussianHermitePiBasis_two_smul_single]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_smul]; congr 1; dsimp only [c]
      rw [mul_assoc, mul_assoc, Real.mul_self_sqrt zero_le_two]; ring
    · intro i _ hij; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij, smul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hae_coord : ∀ᵐ y ∂(stdGaussianPi (Fin N)), ∀ j : Fin N,
      malliavinDeriv (malliavinScaleChaos h H N) j y =
        ((Real.sqrt (2 * (N : ℝ)))⁻¹ * (2 * canonProjEigenvalues h H N j)) * y j :=
    ae_all_iff.mpr fun j ↦ by
      rw [hcoord j]
      filter_upwards [Lp.coeFn_smul
          ((Real.sqrt (2 * (N : ℝ)))⁻¹ * (2 * canonProjEigenvalues h H N j))
          (B (Pi.single j 1)),
        coeFn_gaussianHermitePiBasis_eq_hermitePiFun (ι := Fin N) (Pi.single j 1)]
        with y hsmul hb
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hb, hermitePiFun_single_one]
  filter_upwards [hae_coord] with y hy
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hy j, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), mul_pow,
    canonProjEigenvalues_sq hh hm hH hN j]
  field_simp [hNpos.ne']

private lemma quad_eigenvectorBasis_eq_alphaSqHat {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : α ≠ 0) (z : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, canonProjEigenvalues h H N i *
        ((isHermitian_canonProjMatrix h H N).eigenvectorBasis.repr
          (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N))).ofLp i ^ 2 =
      (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 := by
  let V : EuclideanSpace ℝ (Fin N) := α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N)
  set u : EuclideanSpace ℝ (Fin N) := α⁻¹ • (z - θ • obsTimeLp h N)
  have hzu : z - θ • obsTimeLp h N = α • u := by simp [u, smul_smul, mul_inv_cancel₀ hα]
  have hV_eq : V = whitenMap h H N u := by simp [V, u, map_smul]
  rw [← canonProjMatrix_quadForm_eigenvectorBasis h H N V, hV_eq,
    (canon_alphaSqHat_eq hh hm hH hN hzu).1]
  field_simp [hα]

/-- **Lemma 4.13 (Equation (4.10), distributional law under `modelLaw`)**:
the law of `‖D \widetilde{G}_N‖_{\Hi}²` under `stdGaussianPi (Fin N)` equals the law of
`2 \widehat{\alpha}_N² / \alpha²` under `modelLaw h H N θ α`. -/
theorem hasLaw_malliavinDeriv_norm_sq_eq_two_mul_alphaSqHat_div
    {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasLaw (fun y : Fin N → ℝ ↦ ∑ i : Fin N, (malliavinDeriv (malliavinScaleChaos h H N) i y) ^ 2)
      ((modelLaw h H N θ α).map
        (fun z : EuclideanSpace ℝ (Fin N) ↦ 2 * alphaSqHat h H N z.ofLp / α ^ 2))
      (stdGaussianPi (Fin N)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmeas : AEMeasurable
      (fun y : Fin N → ℝ ↦ ∑ i : Fin N, (malliavinDeriv (malliavinScaleChaos h H N) i y) ^ 2)
      (stdGaussianPi (Fin N)) :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      ((Lp.aestronglyMeasurable _).aemeasurable).pow_const 2
  refine ⟨hmeas, ?_⟩
  let g : (Fin N → ℝ) → ℝ := fun y ↦
    (2 / (N : ℝ)) * ∑ i : Fin N, canonProjEigenvalues h H N i * y i ^ 2
  have hg_meas : Measurable g := measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply i).pow_const 2))
  have hY_law := hasLaw_eigenvectorBasis_ofLp_stdGaussianPi hh hm hH N θ hα.ne'
  rw [Measure.map_congr (malliavinDeriv_norm_sq_malliavinScaleChaos hh hm hH hN),
    show (fun y : Fin N → ℝ ↦ (2 / (N : ℝ)) * ∑ i : Fin N, canonProjEigenvalues h H N i * y i ^ 2) =
      g from rfl,
    ← hY_law.map_eq, AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hY_law.aemeasurable]
  congr 1; ext z; dsimp only [Function.comp_apply, g]
  rw [quad_eigenvectorBasis_eq_alphaSqHat hh hm hH hN θ hα.ne' z]
  field_simp [hN0]

/-- **Lemma 4.13 (Equation (4.10), process-level distributional law)**:
the law of `‖D \widetilde{G}_N‖_{\Hi}²` under `stdGaussianPi (Fin N)` equals the law of
`2 \widehat{\alpha}_N²(Z) / \alpha²` on `(Ω, P)`. -/
theorem hasLaw_malliavinDeriv_norm_sq_eq_two_mul_alphaSqHat_div_process
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ}
    (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasLaw (fun y : Fin N → ℝ ↦ ∑ i : Fin N, (malliavinDeriv (malliavinScaleChaos h H N) i y) ^ 2)
      (P.map (fun ω ↦
        2 * alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) / α ^ 2))
      (stdGaussianPi (Fin N)) := by
  have hmod := hasLaw_malliavinDeriv_norm_sq_eq_two_mul_alphaSqHat_div hh hm hH hN θ hα
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  have hm_alpha : Measurable
      (fun z : EuclideanSpace ℝ (Fin N) ↦ 2 * alphaSqHat h H N z.ofLp / α ^ 2) := by
    simp only [alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop
  refine ⟨hmod.aemeasurable, ?_⟩
  rw [hmod.map_eq, ← hZ.map_eq,
    AEMeasurable.map_map_of_aemeasurable hm_alpha.aemeasurable hZ.aemeasurable]
  congr 1; ext ω; simp [Function.comp_apply, gridSampleLp_def]

private lemma map_malliavinScaleChaos_eq_map_scaleAsympStat_add
    {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    (stdGaussianPi (Fin N)).map (malliavinScaleChaos h H N) =
      (modelLaw h H N θ α).map
        (fun z : EuclideanSpace ℝ (Fin N) ↦
          scaleAsympStat h H N α z.ofLp + (Real.sqrt (2 * (N : ℝ)))⁻¹) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let g : (Fin N → ℝ) → ℝ := fun y ↦
    (Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ i : Fin N, canonProjEigenvalues h H N i * (y i ^ 2 - 1)
  have hg_meas : Measurable g := measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (((measurable_pi_apply i).pow_const 2).sub measurable_const))
  have hY_law := hasLaw_eigenvectorBasis_ofLp_stdGaussianPi hh hm hH N θ hα.ne'
  rw [Measure.map_congr (malliavinScaleChaos_ae_eq h H N),
    show (fun y : Fin N → ℝ ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹ *
      ∑ i : Fin N, canonProjEigenvalues h H N i * (y i ^ 2 - 1)) = g from rfl,
    ← hY_law.map_eq, AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hY_law.aemeasurable]
  congr 1; ext z; dsimp only [Function.comp_apply, g]
  have hsub : ∑ i : Fin N, canonProjEigenvalues h H N i *
      (((isHermitian_canonProjMatrix h H N).eigenvectorBasis.repr
        (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N))).ofLp i ^ 2 - 1) =
      (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 - ((N : ℝ) - 1) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib,
      quad_eigenvectorBasis_eq_alphaSqHat hh hm hH hN θ hα.ne' z,
      sum_canonProjEigenvalues hh hm hH hN]
  rw [hsub, scaleAsympStat_apply, Real.sqrt_div hNpos.le, Real.sqrt_mul zero_le_two]
  have hsN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hα.ne', hsN, hs2]; rw [Real.sq_sqrt hNpos.le]; ring

private lemma integral_abs_malliavinDeriv_norm_sq_sub_le
    {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    {N : ℕ} (hN : 2 ≤ N) :
    ∫ y : Fin N → ℝ,
        |1 - (2 : ℝ)⁻¹ * ∑ i : Fin N, (malliavinDeriv (malliavinScaleChaos h H N) i y) ^ 2|
        ∂(stdGaussianPi (Fin N)) ≤
      Real.sqrt ((2 * (N : ℝ) - 1) / (N : ℝ) ^ 2) := by
  have hN1 : 1 ≤ N := le_trans one_le_two hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNsub1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have hlaw := hasLaw_malliavinDeriv_norm_sq_eq_two_mul_alphaSqHat_div hh hm hH hN1 0 one_pos
  let φ : ℝ → ℝ := fun q ↦ |1 - (2 : ℝ)⁻¹ * q|
  have hm_alpha : AEMeasurable
      (fun z : EuclideanSpace ℝ (Fin N) ↦ 2 * alphaSqHat h H N z.ofLp / (1 : ℝ) ^ 2)
      (modelLaw h H N 0 1) := by
    simp only [alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop
  have hcomp_eq :
      ∫ y : Fin N → ℝ,
          |1 - (2 : ℝ)⁻¹ * ∑ i : Fin N, (malliavinDeriv (malliavinScaleChaos h H N) i y) ^ 2|
          ∂(stdGaussianPi (Fin N)) =
        ∫ z : EuclideanSpace ℝ (Fin N), |alphaSqHat h H N z.ofLp - 1|
          ∂(modelLaw h H N 0 1) := by
    rw [show (fun y : Fin N → ℝ ↦
        |1 - (2 : ℝ)⁻¹ * ∑ i : Fin N, (malliavinDeriv (malliavinScaleChaos h H N) i y) ^ 2|) =
        φ ∘ (fun y ↦ ∑ i : Fin N, (malliavinDeriv (malliavinScaleChaos h H N) i y) ^ 2) from rfl,
      hlaw.integral_comp (by fun_prop : Continuous φ).aestronglyMeasurable,
      integral_map hm_alpha (by fun_prop : Continuous φ).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [φ]
    rw [one_pow, div_one, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul, abs_sub_comm]
  rw [hcomp_eq]
  have hchi := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH hN1 0 one_pos
  have : IsProbabilityMeasure (chiSquaredMeasure ((N : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure hNsub1.le
  have hmem_chi : MemLp (fun q : ℝ ↦ (N : ℝ)⁻¹ * q - 1) 2 (chiSquaredMeasure ((N : ℝ) - 1)) :=
    ((memLp_two_id_chiSquaredMeasure hNsub1).const_mul (N : ℝ)⁻¹).sub (memLp_const 1)
  have hmem_abs : MemLp (fun z : EuclideanSpace ℝ (Fin N) ↦ |alphaSqHat h H N z.ofLp - 1|) 2
      (modelLaw h H N 0 1) := by
    have hcomp_mem : MemLp ((fun q : ℝ ↦ (N : ℝ)⁻¹ * q - 1) ∘
        fun z : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / (1 : ℝ) ^ 2) 2
        (modelLaw h H N 0 1) :=
      (memLp_map_measure_iff
        (by fun_prop : Continuous fun q : ℝ ↦ (N : ℝ)⁻¹ * q - 1).aestronglyMeasurable
        hchi.aemeasurable).mp (by rwa [hchi.map_eq])
    exact (hcomp_mem.ae_eq (ae_of_all _ fun z ↦ by
      dsimp only [Function.comp_apply]; field_simp [hNpos.ne'])).abs
  have : IsProbabilityMeasure (modelLaw h H N 0 1) := modelLaw_isProbabilityMeasure h H N 0 1
  have hvar := variance_nonneg (fun z : EuclideanSpace ℝ (Fin N) ↦ |alphaSqHat h H N z.ofLp - 1|)
    (modelLaw h H N 0 1)
  rw [variance_eq_sub hmem_abs] at hvar
  have hsq_eq : ∫ z : EuclideanSpace ℝ (Fin N),
      ((fun z : EuclideanSpace ℝ (Fin N) ↦ |alphaSqHat h H N z.ofLp - 1|) ^ 2) z
      ∂(modelLaw h H N 0 1) = (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 := by
    have hmse := mse_alphaSqHat_modelLaw hh hm hH hN 0 one_pos
    simp only [one_pow, mul_one] at hmse
    rw [← hmse]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Pi.pow_apply, sq_abs])
  have hsq_le : (∫ z : EuclideanSpace ℝ (Fin N), |alphaSqHat h H N z.ofLp - 1|
      ∂(modelLaw h H N 0 1)) ^ 2 ≤ (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 := by linarith [hvar, hsq_eq]
  have hnn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin N), |alphaSqHat h H N z.ofLp - 1|
      ∂(modelLaw h H N 0 1) := integral_nonneg fun _ ↦ abs_nonneg _
  simpa only [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq_le

/-- **Quantitative Nourdin–Peccati `W₁` bound for `\widetilde{G}_N`** (`Lemma 4.13`):
`W₁(Law(\widetilde{G}_N), N(0, 1)) ≤ √(2 / π) √((2N - 1) / N²)` for `2 ≤ N`. -/
theorem wassersteinEDist_one_map_malliavinScaleChaos_le
    {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    {N : ℕ} (hN : 2 ≤ N) :
    TauCeti.wassersteinEDist 1
        ((stdGaussianPi (Fin N)).map (malliavinScaleChaos h H N)) (gaussianReal 0 1) ≤
      ENNReal.ofReal
        (Real.sqrt (2 / Real.pi) * Real.sqrt ((2 * (N : ℝ) - 1) / (N : ℝ) ^ 2)) := by
  refine (wassersteinEDist_one_map_gaussianReal_le_of_mem_wienerChaosSubmodule
    (by decide : (2 : ℕ) ≠ 0) (malliavinScaleChaos_mem_wienerChaosSubmodule h H N)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (integral_abs_malliavinDeriv_norm_sq_sub_le hh hm hH hN)
    (Real.sqrt_nonneg _)

private lemma norm_charFun_map_sub_gaussianReal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Lp ℝ 2 (stdGaussianPi ι)} (hF : InMalliavinSobolev F)
    (hmean : ∫ x, F x ∂(stdGaussianPi ι) = 0) (t : ℝ) :
    ‖charFun ((stdGaussianPi ι).map F) t - charFun (gaussianReal 0 1) t‖ ≤
      2 * (Real.sqrt (2 / Real.pi) * |t| *
        ∫ x, |1 - malliavinSteinWeight F x| ∂(stdGaussianPi ι)) := by
  have hmul_lip : LipschitzWith ‖t‖₊ (fun x : ℝ ↦ t * x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [coe_nnNorm, Real.norm_eq_abs, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
  have hcos_lip : LipschitzWith ‖t‖₊ (fun x : ℝ ↦ Real.cos (t * x)) := by
    simpa only [one_mul, Function.comp_def] using Real.lipschitzWith_cos.comp hmul_lip
  have hsin_lip : LipschitzWith ‖t‖₊ (fun x : ℝ ↦ Real.sin (t * x)) := by
    simpa only [one_mul, Function.comp_def] using Real.lipschitzWith_sin.comp hmul_lip
  have hint : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ := fun μ _ ↦
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp]; simp)
  have hexp : ∀ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
      ↑(Real.cos (t * x)) + ↑(Real.sin (t * x)) * Complex.I := fun x ↦ by
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre_eq : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      (charFun μ t).re = ∫ x : ℝ, Real.cos (t * x) ∂μ := fun μ _ ↦ by
    rw [charFun_apply_real, ← RCLike.re_eq_complex_re, ← integral_re (hint μ)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [RCLike.re_eq_complex_re, hexp x]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have him_eq : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      (charFun μ t).im = ∫ x : ℝ, Real.sin (t * x) ∂μ := fun μ _ ↦ by
    rw [charFun_apply_real, ← RCLike.im_eq_complex_im, ← integral_im (hint μ)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [RCLike.im_eq_complex_im, hexp x]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hre := abs_integral_map_sub_gaussianReal_le_of_lipschitzWith hF hmean hcos_lip
  have him := abs_integral_map_sub_gaussianReal_le_of_lipschitzWith hF hmean hsin_lip
  have hnorm_z : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := fun z ↦ by
    have h := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
    rwa [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have : IsProbabilityMeasure ((stdGaussianPi ι).map F) :=
    (Measure.isProbabilityMeasure_map_iff
      (Lp.aestronglyMeasurable F).aemeasurable).mpr inferInstance
  rw [← hre_eq ((stdGaussianPi ι).map F), ← hre_eq (gaussianReal 0 1), ← Complex.sub_re] at hre
  rw [← him_eq ((stdGaussianPi ι).map F), ← him_eq (gaussianReal 0 1), ← Complex.sub_im] at him
  simp only [coe_nnNorm, Real.norm_eq_abs] at hre him
  exact (hnorm_z _).trans (by linarith [hre, him])

private lemma tendstoInDistribution_malliavinScaleChaos
    {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun N : ℕ ↦ (⇑(malliavinScaleChaos h H N) : (Fin N → ℝ) → ℝ))
      atTop W (fun N ↦ stdGaussianPi (Fin N)) P' := by
  rw [tendstoInDistribution_iff_tendsto_charFun
    (fun N ↦ (Lp.aestronglyMeasurable _).aemeasurable) hW.aemeasurable]
  intro t; rw [hW.map_eq]; refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      2 * (Real.sqrt (2 / Real.pi) * |t| * Real.sqrt ((2 * (N : ℝ) - 1) / (N : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 2 / (N : ℝ) - 1 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa only [sub_zero, Function.comp_def] using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    have h2 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2) atTop (𝓝 0) :=
      h1.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hN0])
    have h3 : Tendsto (fun N : ℕ ↦ Real.sqrt ((2 * (N : ℝ) - 1) / (N : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2
    simpa only [mul_zero] using (h3.const_mul (Real.sqrt (2 / Real.pi) * |t|)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop 2 |>.mono fun N hN ↦ ?_) hrhs_tend
  have hmem := malliavinScaleChaos_mem_wienerChaosSubmodule h H N
  have hcf := norm_charFun_map_sub_gaussianReal_le
    (inMalliavinSobolev_of_mem_wienerChaosSubmodule hmem)
    (integral_eq_zero_of_mem_wienerChaosSubmodule (by decide : (2 : ℕ) ≠ 0) hmem) t
  have hcongr : (fun y : Fin N → ℝ ↦ |1 - malliavinSteinWeight (malliavinScaleChaos h H N) y|)
      =ᵐ[stdGaussianPi (Fin N)] fun y ↦
      |1 - (2 : ℝ)⁻¹ * ∑ i : Fin N, (malliavinDeriv (malliavinScaleChaos h H N) i y) ^ 2| :=
    (malliavinSteinWeight_ae_eq_of_mem_wienerChaosSubmodule (by decide : (2 : ℕ) ≠ 0) hmem).mono
      fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]; norm_num
  rw [integral_congr_ae hcongr] at hcf
  exact hcf.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (integral_abs_malliavinDeriv_norm_sq_sub_le hh hm hH hN) (by positivity)) zero_le_two)

/-- **Theorem 4.12 (Equation (4.9), Second proof via Malliavin calculus / Nualart–Ortiz-Latorre,
canonical law)**: `F_N →^d N(0, 1)` under `modelLaw h H N θ α`, proved from
`Lemma 4.13` (`malliavinScaleChaos_mem_wienerChaosSubmodule`, Equation (4.10)),
`mse_alphaSqHat_modelLaw`, and `NourdinPeccati` without invoking the exact chi-square CLT. -/
theorem tendstoInDistribution_scaleAsympStat_malliavin_modelLaw
    {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
      fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
    TendstoInDistribution
      (fun (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) ↦ scaleAsympStat h H N α z.ofLp)
      atTop W (fun N ↦ modelLaw h H N θ α) P' := by
  let _ : ∀ N, IsProbabilityMeasure (modelLaw h H N θ α) :=
    fun N ↦ modelLaw_isProbabilityMeasure h H N θ α
  have hG_tend := tendstoInDistribution_malliavinScaleChaos hh hm hH hW
  let G_mod : (N : ℕ) → EuclideanSpace ℝ (Fin N) → ℝ := fun N z ↦
    scaleAsympStat h H N α z.ofLp + (Real.sqrt (2 * (N : ℝ)))⁻¹
  have hG_mod_tend : TendstoInDistribution G_mod atTop W (fun N ↦ modelLaw h H N θ α) P' := by
    refine ⟨fun N ↦ ((measurable_scaleAsympStat h H N α).add measurable_const).aemeasurable,
      hW.aemeasurable, hG_tend.tendsto.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)⟩
    apply ProbabilityMeasure.toMeasure_injective; simp only [ProbabilityMeasure.coe_mk]
    exact map_malliavinScaleChaos_eq_map_scaleAsympStat_add hh hm hH hN θ hα
  have hshift_lim : Tendsto (fun N : ℕ ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop zero_lt_two (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hG_mod_tend
    (fun N ↦ (measurable_scaleAsympStat h H N α).aemeasurable) fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hshift_lim.eventually (gt_mem_nhds hε)] with N hN
  rw [show {z : EuclideanSpace ℝ (Fin N) | ε ≤ dist (scaleAsympStat h H N α z.ofLp) (G_mod N z)} =
      ∅ from Set.eq_empty_of_forall_notMem fun z hz ↦ by
        have hdist : dist (scaleAsympStat h H N α z.ofLp) (G_mod N z) =
            (Real.sqrt (2 * (N : ℝ)))⁻¹ := by
          dsimp only [G_mod]; rw [Real.dist_eq, sub_add_cancel_left, abs_neg,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        rw [Set.mem_ofPred_eq, hdist] at hz; linarith,
    measureReal_empty]

/-- **Theorem 4.12 (Equation (4.9), Second proof via Malliavin calculus / Nualart–Ortiz-Latorre,
process form)**: `F_N(Z) →^d N(0, 1)` on `(Ω, P)`. -/
theorem tendstoInDistribution_scaleAsympStat_malliavin
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ}
    (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ : ℝ) {α : ℝ} (hα : 0 < α)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    have _ : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
    TendstoInDistribution
      (fun N ω ↦ scaleAsympStat h H N α (gridSample h N (driftedMmfbmProcess θ α B) ω))
      atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_gridSample_of_modelLaw hm hH hB hh θ α
    (fun N ↦ measurable_scaleAsympStat h H N α)
    (tendstoInDistribution_scaleAsympStat_malliavin_modelLaw hh hm hH θ hα hW)

end MalliavinSecondChaosProof

section SpecialCasesRemark

/-- **(a)** Standard Brownian motion with drift (`m = 1`, `H_1 = 1/2`,
Remark 4.14). -/
noncomputable def brownianHurstVec : Fin 1 → ℝ := fun _ ↦ 1 / 2

lemma isValidHurstVector_brownianHurstVec : IsValidHurstVector brownianHurstVec := by
  rw [isValidHurstVector_iff]; intro r; fin_cases r; norm_num [brownianHurstVec]

private lemma not_isLongMemoryHurstVector_brownianHurstVec :
    ¬ IsLongMemoryHurstVector brownianHurstVec := by
  rw [isLongMemoryHurstVector_iff]; intro h; have h0 := (h 0).1; norm_num [brownianHurstVec] at h0

/-- **(b)** Drifted single-component fBm (`m = 1`, `H_1 ∈ (1/2, 1)`, Remark 4.14). -/
def singleFbmHurstVec (H₁ : ℝ) : Fin 1 → ℝ := fun _ ↦ H₁

lemma isLongMemoryHurstVector_singleFbmHurstVec {H₁ : ℝ}
    (hH₁ : H₁ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    IsLongMemoryHurstVector (singleFbmHurstVec H₁) := by
  rw [isLongMemoryHurstVector_iff]; intro r; fin_cases r; exact hH₁

lemma isValidHurstVector_singleFbmHurstVec {H₁ : ℝ}
    (hH₁ : H₁ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    IsValidHurstVector (singleFbmHurstVec H₁) :=
  (isLongMemoryHurstVector_singleFbmHurstVec hH₁).isValidHurstVector

/-- **(c)** Mixed fBm (`m = 2`, `H = (1/2, H_2)` with `H_2 ∈ (1/2, 1)`,
Remark 4.14). -/
noncomputable def mixedFbmHurstVec (H₂ : ℝ) : Fin 2 → ℝ := ![1 / 2, H₂]

lemma isValidHurstVector_mixedFbmHurstVec {H₂ : ℝ} (hH₂ : H₂ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    IsValidHurstVector (mixedFbmHurstVec H₂) := by
  rw [isValidHurstVector_iff]; intro r; fin_cases r
  · norm_num [mixedFbmHurstVec]
  · dsimp [mixedFbmHurstVec]; exact ⟨by linarith [hH₂.1], hH₂.2⟩

private lemma not_isLongMemoryHurstVector_mixedFbmHurstVec (H₂ : ℝ) :
    ¬ IsLongMemoryHurstVector (mixedFbmHurstVec H₂) := by
  rw [isLongMemoryHurstVector_iff]; intro h; have h0 := (h 0).1; norm_num [mixedFbmHurstVec] at h0

/-- **(d)** Double-fractional model (`m = 2`, `H = (H_1, H_2)` with `H_1, H_2 ∈ (1/2, 1)`,
Remark 4.14). -/
def doubleFbmHurstVec (H₁ H₂ : ℝ) : Fin 2 → ℝ := ![H₁, H₂]

lemma isLongMemoryHurstVector_doubleFbmHurstVec {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Set.Ioo (1 / 2 : ℝ) 1) (hH₂ : H₂ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    IsLongMemoryHurstVector (doubleFbmHurstVec H₁ H₂) := by
  rw [isLongMemoryHurstVector_iff]; intro r; fin_cases r <;> assumption

lemma isValidHurstVector_doubleFbmHurstVec {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Set.Ioo (1 / 2 : ℝ) 1) (hH₂ : H₂ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    IsValidHurstVector (doubleFbmHurstVec H₁ H₂) :=
  (isLongMemoryHurstVector_doubleFbmHurstVec hH₁ hH₂).isValidHurstVector

/-- **Remark 4.14**: all four benchmark Hurst models (Brownian with drift, single fBm,
mixed fBm, and double fBm) satisfy `IsValidHurstVector`, and `(b)` and `(d)` also satisfy
`IsLongMemoryHurstVector`. -/
theorem remark_special_cases {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Set.Ioo (1 / 2 : ℝ) 1) (hH₂ : H₂ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    IsValidHurstVector brownianHurstVec ∧
      IsValidHurstVector (singleFbmHurstVec H₁) ∧
      IsLongMemoryHurstVector (singleFbmHurstVec H₁) ∧
      IsValidHurstVector (mixedFbmHurstVec H₂) ∧
      IsValidHurstVector (doubleFbmHurstVec H₁ H₂) ∧
      IsLongMemoryHurstVector (doubleFbmHurstVec H₁ H₂) :=
  ⟨isValidHurstVector_brownianHurstVec, isValidHurstVector_singleFbmHurstVec hH₁,
    isLongMemoryHurstVector_singleFbmHurstVec hH₁, isValidHurstVector_mixedFbmHurstVec hH₂,
    isValidHurstVector_doubleFbmHurstVec hH₁ hH₂, isLongMemoryHurstVector_doubleFbmHurstVec hH₁ hH₂⟩

end SpecialCasesRemark

section JointNonVacuityWitness

private lemma exists_measurable_isFractionalBrownianMotion {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (Y : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      (∀ t : ℝ≥0, Measurable (Y t)) ∧ IsFractionalBrownianMotion H Y P := by
  obtain ⟨P, hP, X, hX_fbm, hX_cont, _, _⟩ := exists_continuous_isFractionalBrownianMotion hH0 hH1
  let qVal : ℕ × ℕ → ℝ≥0 := fun q ↦ ⟨(q.2 : ℝ) / ((q.1 : ℝ) + 1), by positivity⟩
  let g : ℕ × ℕ → (ℝ≥0 → ℝ) → ℝ := fun q ↦ (hX_fbm.aemeasurable (qVal q)).mk (X (qVal q))
  have hg_ae : ∀ᵐ ω ∂P, ∀ q : ℕ × ℕ, g q ω = X (qVal q) ω :=
    ae_all_iff.mpr fun q ↦ (hX_fbm.aemeasurable (qVal q)).ae_eq_mk.symm
  let qIdx : ℝ≥0 → ℕ → ℕ × ℕ := fun t n ↦ (n, Nat.floor (((n : ℝ) + 1) * (t : ℝ)))
  have hqSeq_tendsto : ∀ t : ℝ≥0, Tendsto (fun n ↦ qVal (qIdx t n)) atTop (𝓝 t) := fun t ↦ by
    rw [← NNReal.tendsto_coe]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (t : ℝ))
    have hlt := Nat.lt_floor_add_one (((n : ℝ) + 1) * (t : ℝ))
    change ‖(Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) / ((n : ℝ) + 1) - (t : ℝ)‖ ≤
      1 / ((n : ℝ) + 1)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn_pos).mpr
      (by linarith))), sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
    linarith
  let Y : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦
    (⨅ N : ℕ, ⨆ k : ℕ, (g (qIdx t (k + N)) ω : EReal)).toReal
  have hY_meas : ∀ t : ℝ≥0, Measurable (Y t) := fun t ↦ measurable_ereal_toReal.comp <|
    Measurable.iInf fun N ↦ Measurable.iSup fun k ↦
      measurable_coe_real_ereal.comp (hX_fbm.aemeasurable (qVal (qIdx t (k + N)))).measurable_mk
  have hY_indist : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = X t ω := by
    filter_upwards [hg_ae] with ω hω t
    have ht_lim : Tendsto (fun n ↦ (g (qIdx t n) ω : EReal)) atTop (𝓝 (X t ω : EReal)) := by
      rw [show (fun n ↦ (g (qIdx t n) ω : EReal)) = fun n ↦ (X (qVal (qIdx t n)) ω : EReal) from
        funext fun n ↦ by rw [hω]]
      exact (continuous_coe_real_ereal.continuousAt.tendsto).comp
        (((hX_cont ω).continuousAt.tendsto).comp (hqSeq_tendsto t))
    have hls := ht_lim.limsup_eq
    rw [Filter.limsup_eq_iInf_iSup_of_nat'] at hls
    simp only [Y, hls, EReal.toReal_coe]
  exact ⟨P, hP, Y, hY_meas, hX_fbm.congr
    (isModification_iff.mpr fun t ↦ hY_indist.mono fun ω hω ↦ (hω t).symm)
    (hY_indist.mono fun ω hω ↦ by rw [show (Y · ω) = (X · ω) from funext hω]; exact hX_cont ω)⟩

/-- **Joint non-vacuity witness**: for explicit parameters `m = 2`, `H = ![3/4, 4/5]`, `h = 1`,
`θ = 1`, `α = 2`, `N = 2`, there exists a genuine `IsMultiMixedFbmFamily H B P` satisfying
`IsLongMemoryHurstVector H`, `IsValidHurstVector H`, `0 < infoScalar h H N`, exact and asymptotic
normality of `driftAsympStat` and `scaleAsympStat`, and joint independent convergence. -/
theorem exists_joint_asymptoticNormality_witness :
    let h : ℝ := 1
    let m : ℕ := 2
    let H : Fin m → ℝ := ![3 / 4, 4 / 5]
    let θ : ℝ := 1
    let α : ℝ := 2
    let N : ℕ := 2
    0 < h ∧ 0 < m ∧ IsLongMemoryHurstVector H ∧ IsValidHurstVector H ∧ 0 < α ∧ 2 ≤ N ∧
      0 < infoScalar h H N ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (B : Fin m → ℝ≥0 → Ω → ℝ),
        IsMultiMixedFbmFamily H B P ∧
        HasLaw (fun ω ↦ driftAsympStat h H N θ
            (gridSample h N (driftedMmfbmProcess θ α B) ω))
          (gaussianReal 0 ⟨α ^ 2, sq_nonneg α⟩) P ∧
        IndepFun
          (fun ω ↦ driftAsympStat h H N θ (gridSample h N (driftedMmfbmProcess θ α B) ω))
          (fun ω ↦ scaleAsympStat h H N α (gridSample h N (driftedMmfbmProcess θ α B) ω)) P ∧
        have _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) ⟨α ^ 2, sq_nonneg α⟩) :=
          ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
        have _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
          ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
        TendstoInDistribution
          (fun K ω ↦
            (driftAsympStat h H K θ (gridSample h K (driftedMmfbmProcess θ α B) ω),
              scaleAsympStat h H K α (gridSample h K (driftedMmfbmProcess θ α B) ω)))
          atTop id (fun _ ↦ P)
          ((gaussianReal 0 ⟨α ^ 2, sq_nonneg α⟩).prod (gaussianReal 0 1)) := by
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hm : (0 : ℕ) < 2 := zero_lt_two
  have hH_long : IsLongMemoryHurstVector (![(3 / 4 : ℝ), 4 / 5]) :=
    isLongMemoryHurstVector_doubleFbmHurstVec (by norm_num) (by norm_num)
  have hH_val : IsValidHurstVector (![(3 / 4 : ℝ), 4 / 5]) := hH_long.isValidHurstVector
  have hα : (0 : ℝ) < 2 := zero_lt_two
  have hd : 0 < infoScalar 1 (![(3 / 4 : ℝ), 4 / 5]) 2 := infoScalar_pos hh hm hH_val (by omega)
  have h0 : ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (Y : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      (∀ t : ℝ≥0, Measurable (Y t)) ∧ IsFractionalBrownianMotion (3 / 4 : ℝ) Y P :=
    exists_measurable_isFractionalBrownianMotion (by norm_num) (by norm_num)
  have h1 : ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (Y : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      (∀ t : ℝ≥0, Measurable (Y t)) ∧ IsFractionalBrownianMotion (4 / 5 : ℝ) Y P :=
    exists_measurable_isFractionalBrownianMotion (by norm_num) (by norm_num)
  rcases h0 with ⟨P₀, hP₀, Y₀, hY₀_meas, hY₀_fbm⟩
  rcases h1 with ⟨P₁, hP₁, Y₁, hY₁_meas, hY₁_fbm⟩
  let P_comp : Fin 2 → Measure (ℝ≥0 → ℝ) := ![P₀, P₁]
  have : ∀ r : Fin 2, IsProbabilityMeasure (P_comp r) := fun r ↦ by
    fin_cases r <;> assumption
  let Ω := Fin 2 → (ℝ≥0 → ℝ)
  let P : Measure Ω := Measure.pi P_comp
  have : IsProbabilityMeasure P := inferInstance
  let Y_comp : (r : Fin 2) → ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun r ↦ match r with
    | ⟨0, _⟩ => Y₀
    | ⟨1, _⟩ => Y₁
  let B : Fin 2 → ℝ≥0 → Ω → ℝ := fun r t ω ↦ Y_comp r t (ω r)
  have hY_meas : ∀ (r : Fin 2) (t : ℝ≥0), Measurable (Y_comp r t) := fun r t ↦ by
    fin_cases r
    · exact hY₀_meas t
    · exact hY₁_meas t
  have hY_fbm : ∀ r : Fin 2, IsFractionalBrownianMotion ((![(3 / 4 : ℝ), 4 / 5]) r)
      (Y_comp r) (P_comp r) := fun r ↦ by
    fin_cases r
    · exact hY₀_fbm
    · exact hY₁_fbm
  have hB : IsMultiMixedFbmFamily (![(3 / 4 : ℝ), 4 / 5]) B P := by
    refine ⟨fun r t ↦ (hY_meas r t).comp (measurable_pi_apply r), fun r ↦ ?_, ?_⟩
    · have hmp : MeasurePreserving (fun ω : Ω ↦ ω r) P (P_comp r) := measurePreserving_eval P_comp r
      refine
        { isGaussianProcess := ⟨fun I ↦ ?_⟩
          integral_eval := fun t ↦ ?_
          covariance_eval := fun s t ↦ ?_
          ae_continuous := hmp.quasiMeasurePreserving.ae (hY_fbm r).ae_continuous }
      · have hg := (hY_fbm r).isGaussianProcess.hasGaussianLaw I
        let Φ : (ℝ≥0 → ℝ) → (I → ℝ) := fun ω' ↦ I.restrict (fun x ↦ Y_comp r x ω')
        have hΦ : Measurable Φ :=
          (Finset.measurable_restrict I).comp (measurable_pi_iff.mpr fun t ↦ hY_meas r t)
        have hcomp : (fun ω : Ω ↦ I.restrict (fun x ↦ B r x ω)) = Φ ∘ (fun ω : Ω ↦ ω r) := rfl
        have hmap : P.map (fun ω : Ω ↦ I.restrict (fun x ↦ B r x ω)) = (P_comp r).map Φ := by
          rw [hcomp, ← Measure.map_map hΦ (measurable_pi_apply r), hmp.map_eq]
        have hgauss_map : IsGaussian (P.map (fun ω : Ω ↦ I.restrict (fun x ↦ B r x ω))) := by
          rw [hmap]; exact hg.isGaussian_map
        exact ⟨(hΦ.comp (measurable_pi_apply r)).aemeasurable, hgauss_map⟩
      · change ∫ ω, Y_comp r t (ω r) ∂P = 0
        rw [← integral_map hmp.measurable.aemeasurable (hY_meas r t).aestronglyMeasurable,
          hmp.map_eq]
        exact (hY_fbm r).integral_eval t
      · change cov[Y_comp r s ∘ fun ω ↦ ω r, Y_comp r t ∘ fun ω ↦ ω r; P] = _
        rw [← covariance_map (hY_meas r s).aestronglyMeasurable
            (hY_meas r t).aestronglyMeasurable hmp.measurable.aemeasurable, hmp.map_eq]
        exact (hY_fbm r).covariance_eval s t
    · exact ProbabilityTheory.iIndepFun_pi (μ := P_comp)
        (X := fun r (ω' : ℝ≥0 → ℝ) (t : ℝ≥0) ↦ Y_comp r t ω')
        (fun r ↦ (measurable_pi_iff.mpr fun t ↦ hY_meas r t).aemeasurable)
  let ν₁ : Measure ℝ := gaussianReal 0 ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩
  let ν₂ : Measure ℝ := gaussianReal 0 1
  have : IsProbabilityMeasure ν₁ := ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure ν₂ := ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hW₁ : HasLaw (Prod.fst : ℝ × ℝ → ℝ) ν₁ (ν₁.prod ν₂) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hW₂ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) ν₂ (ν₁.prod ν₂) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hW_ind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) (ν₁.prod ν₂) :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hjoint := (tendstoInDistribution_joint_asymptoticNormality hm hH_val hB hh 1 hα hW₁ hW₂
    hW_ind).1
  refine ⟨hh, hm, hH_long, hH_val, hα, le_rfl, hd,
    Ω, inferInstance, P, inferInstance, B, hB,
    hasLaw_driftAsympStat hm hH_val hB hh (by omega) 1 hα,
    indepFun_driftAsympStat_scaleAsympStat hm hH_val hB hh 2 1 hα,
    hjoint⟩

end JointNonVacuityWitness

end Papers.arxiv_2609_16976
