module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SubgaussianTail
public import PaperLib.Statistics.HighDimensional.CenteredSampleCovariance
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_09471.TwoClusterClustering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Sufficient Separation for Consistent Two-Cluster Recovery

Formalizes Proposition 36 (`supp-sec-4.tex:669-832`) from
Supplement Section S.4 of `arXiv:2605.09471v1` under standard Lean axioms, building on
`Papers.arxiv_2605_09471.TwoClusterOracle` and `Papers.arxiv_2605_09471.TwoClusterClustering`:

- `twoClusterSeparationRate`, `twoClusterRecoveryConst`, and their `_def` / positivity API.
- `sampleSplitCluster_exact_recovery_of_scale`: exact two-cluster recovery probability lower bound
  `1 - δ` at general directional sub-Gaussian scale `σ`.
- `sampleSplitCluster_exact_recovery`: specialization to split sample scale `σ = τ / √n_split`.
- `twoClusterRecovery_gaussian_witness`: joint non-vacuity witness on a genuine isotropic
  multivariate Gaussian two-cluster product model in `ℝ²`.

## Source correspondence

- `JMLR-supp/supp-sec-4.tex`:
  - Proposition 36 (lines 669–832): `twoClusterSeparationRate`,
    `twoClusterRecoveryConst`, `sampleSplitCluster_exact_recovery_of_scale`,
    `sampleSplitCluster_exact_recovery`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

section ExactRecovery

/-- Separation rate functional `\Gamma_{m, m_{\min}, d}(\delta)` from
Proposition 36 (`supp-sec-4.tex:680-686`). -/
def twoClusterSeparationRate (m m_min d : ℕ) (δ : ℝ) : ℝ :=
  ((d : ℝ) + Real.log (1 / δ)) / (m_min : ℝ) +
    Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) / (m_min : ℝ) +
    Real.log ((m : ℝ) / δ)

lemma twoClusterSeparationRate_def (m m_min d : ℕ) (δ : ℝ) :
    twoClusterSeparationRate m m_min d δ =
      ((d : ℝ) + Real.log (1 / δ)) / (m_min : ℝ) +
        Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) / (m_min : ℝ) +
        Real.log ((m : ℝ) / δ) := by rfl

/-- Explicit universal-in-`(d, m, n, δ)` separation constant `C(C_τ, c_bal)` for exact two-cluster
recovery. -/
def twoClusterRecoveryConst (Cτ c_bal : ℝ) : ℝ :=
  3 * (384 * Cτ / c_bal + 27000000 * (1 + 2 * Cτ)) + 512 * (1 + max Cτ 1)

lemma twoClusterRecoveryConst_def (Cτ c_bal : ℝ) :
    twoClusterRecoveryConst Cτ c_bal =
      3 * (384 * Cτ / c_bal + 27000000 * (1 + 2 * Cτ)) + 512 * (1 + max Cτ 1) := by rfl

/-- Positivity of `twoClusterRecoveryConst Cτ c_bal` for `0 < Cτ` and `0 < c_bal`. -/
theorem twoClusterRecoveryConst_pos {Cτ c_bal : ℝ} (hCτ : 0 < Cτ) (hc_bal : 0 < c_bal) :
    0 < twoClusterRecoveryConst Cτ c_bal := by
  rw [twoClusterRecoveryConst_def]
  have hmax : 0 ≤ max Cτ 1 := le_trans zero_le_one (le_max_right Cτ 1)
  positivity

private lemma log_six_lt_two : Real.log 6 < 2 := by
  have h1 : (25 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (6 : ℝ) < Real.exp 2 := by
    have hp := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; linarith
  exact (Real.log_lt_log (by norm_num) h2).trans_eq (Real.log_exp 2)

private lemma log_nine_lt_three_local : Real.log 9 < 3 := by
  have h1 : (21 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (9 : ℝ) < Real.exp 3 := by
    have hp := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; linarith
  exact (Real.log_lt_log (by norm_num) h3).trans_eq (Real.log_exp 3)

private lemma log_div_delta_ge_log_two {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) :
    Real.log 2 < Real.log (1 / δ) :=
  Real.log_lt_log zero_lt_two ((lt_div_iff₀ hδ0).mpr (by linarith))

private lemma log_m_div_delta_ge_one {m : ℕ} (hm2 : 2 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) :
    1 < Real.log ((m : ℝ) / δ) := by
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have h4 : (4 : ℝ) < (m : ℝ) / δ := (lt_div_iff₀ hδ0).mpr (by nlinarith)
  exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) (hexp1.trans h4))

private lemma sum_inner_sq_le_card_mul_opNorm {d m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∑ k : Fin m, ⟪u, x k⟫_ℝ ^ 2 ≤
      (m : ℝ) * ‖TauCeti.sampleSecondMoment (fun k ↦ (x k).ofLp)‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    set M := TauCeti.sampleSecondMoment (fun k ↦ (x k).ofLp)
    have hquad : ⟪u, M.toEuclideanLin u⟫_ℝ = (m : ℝ)⁻¹ * ∑ k : Fin m, ⟪u, x k⟫_ℝ ^ 2 := by
      have hip : ⟪u, M.toEuclideanLin u⟫_ℝ =
          ∑ i : Fin d, ∑ j : Fin d, u.ofLp i * u.ofLp j * M i j := by
        simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          RCLike.inner_apply, conj_trivial, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hip]
      have hM : ∀ i j, M i j = (m : ℝ)⁻¹ * ∑ k : Fin m, (x k).ofLp i * (x k).ofLp j :=
        fun i j ↦ by simp [M, TauCeti.finiteMean_eq_inv_smul_sum]
      have h1 : ∀ i j, u.ofLp i * u.ofLp j * M i j =
          (m : ℝ)⁻¹ * ∑ k : Fin m, u.ofLp i * u.ofLp j * ((x k).ofLp i * (x k).ofLp j) :=
        fun i j ↦ by
          rw [hM i j, ← mul_assoc, mul_comm (u.ofLp i * u.ofLp j) (m : ℝ)⁻¹, mul_assoc,
            Finset.mul_sum]
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      calc ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin m,
              u.ofLp i * u.ofLp j * ((x k).ofLp i * (x k).ofLp j)
          = ∑ i : Fin d, ∑ k : Fin m, ∑ j : Fin d,
              u.ofLp i * u.ofLp j * ((x k).ofLp i * (x k).ofLp j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d,
              u.ofLp i * u.ofLp j * ((x k).ofLp i * (x k).ofLp j) := Finset.sum_comm
        _ = ∑ k : Fin m, ⟪u, x k⟫_ℝ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
            have hk : ⟪u, x k⟫_ℝ = ∑ i : Fin d, u.ofLp i * (x k).ofLp i := by
              simp [PiLp.inner_apply, mul_comm]
            rw [hk, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hle : ⟪u, M.toEuclideanLin u⟫_ℝ ≤ ‖M‖ := by
      calc ⟪u, M.toEuclideanLin u⟫_ℝ
          ≤ ‖u‖ * ‖M.toEuclideanLin u‖ := real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖M‖ * ‖u‖) := by
            gcongr; simpa [Matrix.toLpLin_apply] using M.l2_opNorm_mulVec u
        _ = ‖M‖ := by rw [hu]; ring
    rw [hquad, inv_mul_eq_div, div_le_iff₀ hm_pos] at hle
    linarith [show ‖M‖ * (m : ℝ) = (m : ℝ) * ‖M‖ by ring]

private lemma abs_inner_ge_three_quarters_of_min_norm_le {d : ℕ}
    {u uStar : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (huStar : ‖uStar‖ = 1)
    (hmin : min ‖u - uStar‖ ‖-u - uStar‖ ≤ 1 / 4) :
    (3 / 4 : ℝ) ≤ |⟪u, uStar⟫_ℝ| := by
  have h1 : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → ‖v - uStar‖ ≤ 1 / 4 →
      (3 / 4 : ℝ) ≤ ⟪v, uStar⟫_ℝ := fun v hv hle ↦ by
    have hsq : ‖v - uStar‖ ^ 2 = 2 - 2 * ⟪v, uStar⟫_ℝ := by
      rw [norm_sub_sq_real, hv, huStar]; ring
    have hsq_le : ‖v - uStar‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  rcases min_le_iff.mp hmin with h | h
  · exact (h1 u hu h).trans (le_abs_self _)
  · have hneg := h1 (-u) (by rwa [norm_neg]) h
    rw [inner_neg_left] at hneg
    exact hneg.trans (neg_le_abs _)

private lemma split2_bad_event_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d m : ℕ} (hd : 1 ≤ d)
    {θ₁ : Ω → Fin m → EuclideanSpace ℝ (Fin d)} (hθ₁ : Measurable θ₁)
    {η₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (hη₂ : ∀ k, Measurable (η₂ k))
    (hindep12 : IndepFun θ₁ (fun ω k ↦ η₂ k ω) μ)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ)
    (hsubg₂ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, η₂ k ω⟫_ℝ) Cτ σ μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∃ k : Fin m, t < |⟪sampleSplitAxis hd (θ₁ ω), η₂ k ω⟫_ℝ|} ≤
      2 * (m : ℝ) * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  let X₁ : Ω → Fin m → EuclideanSpace ℝ (Fin d) := θ₁
  let X₂ : Ω → Fin m → EuclideanSpace ℝ (Fin d) := fun ω k ↦ η₂ k ω
  have hX₂ : Measurable X₂ := measurable_pi_iff.mpr hη₂
  let E := (Fin m → EuclideanSpace ℝ (Fin d))
  let S : Set (E × E) := {p | ∃ k : Fin m, t < |⟪sampleSplitAxis hd p.1, p.2 k⟫_ℝ|}
  have hS_meas : MeasurableSet S := by
    have hEq : S = ⋃ k : Fin m, {p : E × E | t < |⟪sampleSplitAxis hd p.1, p.2 k⟫_ℝ|} := by
      ext p; simp [S]
    rw [hEq]
    refine MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const ?_
    exact continuous_abs.measurable.comp
      (continuous_inner.measurable.comp
        (((measurable_sampleSplitAxis hd).comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd)))
  have hmap_prod : μ.map (fun ω ↦ (X₁ ω, X₂ ω)) = (μ.map X₁).prod (μ.map X₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hθ₁.aemeasurable hX₂.aemeasurable).mp hindep12
  have hpre : {ω | ∃ k : Fin m, t < |⟪sampleSplitAxis hd (θ₁ ω), η₂ k ω⟫_ℝ|} =
      (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' S := rfl
  have hprob_eq : μ {ω | ∃ k : Fin m, t < |⟪sampleSplitAxis hd (θ₁ ω), η₂ k ω⟫_ℝ|} =
      ((μ.map X₁).prod (μ.map X₂)) S := by
    rw [← hmap_prod, Measure.map_apply (hθ₁.prodMk hX₂) hS_meas, hpre]
  have hprob_μ1 : IsProbabilityMeasure (μ.map X₁) :=
    (Measure.isProbabilityMeasure_map_iff hθ₁.aemeasurable).mpr inferInstance
  have hprob_μ2 : IsProbabilityMeasure (μ.map X₂) :=
    (Measure.isProbabilityMeasure_map_iff hX₂.aemeasurable).mpr inferInstance
  have hslice : ∀ x₁ : E, (μ.map X₂) (Prod.mk x₁ ⁻¹' S) ≤
      ENNReal.ofReal (2 * (m : ℝ) * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := fun x₁ ↦ by
    set u := sampleSplitAxis hd x₁
    have hu : ‖u‖ = 1 := norm_sampleSplitAxis hd x₁
    have hslice_eq : Prod.mk x₁ ⁻¹' S = ⋃ k : Fin m, {x₂ : E | t < |⟪u, x₂ k⟫_ℝ|} := by
      ext x₂; simp [S, u]
    have hslice_meas : ∀ k : Fin m, MeasurableSet {x₂ : E | t < |⟪u, x₂ k⟫_ℝ|} := fun k ↦
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp
          (continuous_inner.measurable.comp
            (measurable_const.prodMk (measurable_pi_apply k))))
    have hreal_bound : (μ.map X₂).real (Prod.mk x₁ ⁻¹' S) ≤
        2 * (m : ℝ) * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
      rw [hslice_eq]
      calc (μ.map X₂).real (⋃ k : Fin m, {x₂ : E | t < |⟪u, x₂ k⟫_ℝ|})
          ≤ ∑ k : Fin m, (μ.map X₂).real {x₂ : E | t < |⟪u, x₂ k⟫_ℝ|} := by
            simpa only [Finset.mem_univ, Set.iUnion_true] using
              measureReal_biUnion_finset_le (μ := μ.map X₂) (Finset.univ : Finset (Fin m))
                (fun k ↦ {x₂ : E | t < |⟪u, x₂ k⟫_ℝ|})
        _ = ∑ k : Fin m, μ.real {ω | t < |⟪u, η₂ k ω⟫_ℝ|} :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [map_measureReal_apply hX₂ (hslice_meas k)]; rfl
        _ ≤ ∑ _k : Fin m, (2 * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :=
            Finset.sum_le_sum fun k _ ↦ (hsubg₂ k u hu).measureReal_abs_gt_le ht
        _ = 2 * (m : ℝ) * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [← ofReal_measureReal (measure_ne_top (μ.map X₂) _)]
    exact ENNReal.ofReal_le_ofReal hreal_bound
  have henn : μ {ω | ∃ k : Fin m, t < |⟪sampleSplitAxis hd (θ₁ ω), η₂ k ω⟫_ℝ|} ≤
      ENNReal.ofReal (2 * (m : ℝ) * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
    rw [hprob_eq, Measure.prod_apply hS_meas]
    calc ∫⁻ x₁, (μ.map X₂) (Prod.mk x₁ ⁻¹' S) ∂(μ.map X₁)
        ≤ ∫⁻ _x₁, ENNReal.ofReal (2 * (m : ℝ) * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
            ∂(μ.map X₁) :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (2 * (m : ℝ) * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

private lemma sampleSplitCluster_exact_on_good_event {d m : ℕ} (hd : 1 ≤ d)
    (G₁ : Finset (Fin m)) (hm_min : 1 ≤ twoClusterMinSize m G₁)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} (hμ_ne : μ₁ ≠ μ₂)
    {θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)}
    (haxis : min ‖sampleSplitAxis hd θ₁ - ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)‖
        ‖-sampleSplitAxis hd θ₁ - ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)‖ ≤ 1 / 4)
    (hsplit1 : 4 * (∑ k : Fin m,
        ⟪sampleSplitAxis hd θ₁, θ₁ k - if k ∈ G₁ then μ₁ else μ₂⟫_ℝ ^ 2) /
      (twoClusterMinSize m G₁ : ℝ) ≤ (‖μ₁ - μ₂‖ / 8) ^ 2)
    (hsplit2 : ∀ k : Fin m,
      |⟪sampleSplitAxis hd θ₁, θ₂ k - if k ∈ G₁ then μ₁ else μ₂⟫_ℝ| ≤ ‖μ₁ - μ₂‖ / 8) :
    sampleSplitClusterPair hd θ₁ θ₂ = {G₁, G₁ᶜ} := by
  set uHat := sampleSplitAxis hd θ₁
  set θbar₁ := sourceSampleMean θ₁
  set cHat := sampleSplitCenters hd θ₁
  set Δ : ℝ := ‖μ₁ - μ₂‖
  have hΔ_pos : 0 < Δ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ_ne)
  set uStar : EuclideanSpace ℝ (Fin d) := Δ⁻¹ • (μ₁ - μ₂)
  have huStar : ‖uStar‖ = 1 := by
    dsimp only [uStar]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hΔ_pos.le, inv_mul_cancel₀ hΔ_pos.ne']
  set ν₁ : ℝ := ⟪uHat, μ₁ - θbar₁⟫_ℝ
  set ν₂ : ℝ := ⟪uHat, μ₂ - θbar₁⟫_ℝ
  have hν_gap : (3 / 4 : ℝ) * Δ ≤ |ν₁ - ν₂| := by
    have hdiff : ν₁ - ν₂ = Δ * ⟪uHat, uStar⟫_ℝ := by
      dsimp only [ν₁, ν₂, uStar]
      rw [← inner_sub_right, sub_sub_sub_cancel_right, inner_smul_right,
        ← mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', one_mul]
    rw [hdiff, abs_mul, abs_of_pos hΔ_pos]
    have hcos :=
      abs_inner_ge_three_quarters_of_min_norm_le (norm_sampleSplitAxis hd θ₁) huStar haxis
    linarith [mul_le_mul_of_nonneg_left hcos hΔ_pos.le]
  have hS_eq : ∑ k : Fin m, (sampleSplitProjFirst hd θ₁ k - if k ∈ G₁ then ν₁ else ν₂) ^ 2 =
      ∑ k : Fin m, ⟪uHat, θ₁ k - if k ∈ G₁ then μ₁ else μ₂⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ G₁ <;>
      simp only [sampleSplitProjFirst_apply, hk, ↓reduceIte, ν₁, ν₂, ← inner_sub_right,
        sub_sub_sub_cancel_right, uHat, θbar₁]
  have happrox := oneDimTwoMeansCenters_approx G₁ hm_min ν₁ ν₂ (sampleSplitProjFirst hd θ₁)
    (by positivity : (0 : ℝ) ≤ Δ / 8) (hS_eq ▸ hsplit1) (by linarith)
  have hν_ne : ν₁ ≠ ν₂ := fun heq ↦ by rw [heq, sub_self, abs_zero] at hν_gap; linarith
  have hproj2_err : ∀ k : Fin m,
      |⟪uHat, θ₂ k - θbar₁⟫_ℝ - if k ∈ G₁ then ν₁ else ν₂| ≤ Δ / 8 := fun k ↦ by
    have heq : ⟪uHat, θ₂ k - θbar₁⟫_ℝ - (if k ∈ G₁ then ν₁ else ν₂) =
        ⟪uHat, θ₂ k - if k ∈ G₁ then μ₁ else μ₂⟫_ℝ := by
      by_cases hk : k ∈ G₁ <;>
        simp only [hk, ↓reduceIte, ν₁, ν₂, ← inner_sub_right, sub_sub_sub_cancel_right]
    rw [heq]; exact hsplit2 k
  rw [sampleSplitClusterPair_eq_iff]
  rcases lt_or_gt_of_ne hν_ne with hlt | hgt
  · left
    obtain ⟨hc1, hc2⟩ := happrox.1 hlt
    rw [← sampleSplitCenters_def] at hc1 hc2
    ext k
    rw [mem_sampleSplitClusterFirst_iff]
    change |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.1| ≤ |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.2| ↔ k ∈ G₁
    have hdiff : ν₂ - ν₁ ≥ (3 / 4 : ℝ) * Δ := by
      rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hν_gap
    by_cases hk : k ∈ G₁
    · simp only [hk, iff_true]
      have he : |⟪uHat, θ₂ k - θbar₁⟫_ℝ - ν₁| ≤ Δ / 8 := by simpa [hk] using hproj2_err k
      have h1 : |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.1| ≤ Δ / 4 := by
        have htri := abs_sub_le (⟪uHat, θ₂ k - θbar₁⟫_ℝ) ν₁ cHat.1
        rw [abs_sub_comm ν₁ cHat.1] at htri; linarith
      have h2 : Δ / 2 ≤ |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.2| := by
        have ha := abs_le.mp he; have hb := abs_le.mp hc2
        have hsub : Δ / 2 ≤ cHat.2 - ⟪uHat, θ₂ k - θbar₁⟫_ℝ := by linarith
        exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      linarith
    · simp only [hk, iff_false, not_le]
      have he : |⟪uHat, θ₂ k - θbar₁⟫_ℝ - ν₂| ≤ Δ / 8 := by simpa [hk] using hproj2_err k
      have h2 : |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.2| ≤ Δ / 4 := by
        have htri := abs_sub_le (⟪uHat, θ₂ k - θbar₁⟫_ℝ) ν₂ cHat.2
        rw [abs_sub_comm ν₂ cHat.2] at htri; linarith
      have h1 : Δ / 2 ≤ |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.1| := by
        have ha := abs_le.mp he; have hb := abs_le.mp hc1
        have hsub : Δ / 2 ≤ ⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.1 := by linarith
        exact hsub.trans (le_abs_self _)
      linarith
  · right
    obtain ⟨hc1, hc2⟩ := happrox.2 hgt
    rw [← sampleSplitCenters_def] at hc1 hc2
    ext k
    rw [mem_sampleSplitClusterFirst_iff, Finset.mem_compl]
    change |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.1| ≤ |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.2| ↔ k ∉ G₁
    have hdiff : ν₁ - ν₂ ≥ (3 / 4 : ℝ) * Δ := by rwa [abs_of_pos (sub_pos.mpr hgt)] at hν_gap
    by_cases hk : k ∈ G₁
    · simp only [hk, not_true_eq_false, iff_false, not_le]
      have he : |⟪uHat, θ₂ k - θbar₁⟫_ℝ - ν₁| ≤ Δ / 8 := by simpa [hk] using hproj2_err k
      have h2 : |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.2| ≤ Δ / 4 := by
        have htri := abs_sub_le (⟪uHat, θ₂ k - θbar₁⟫_ℝ) ν₁ cHat.2
        rw [abs_sub_comm ν₁ cHat.2] at htri; linarith
      have h1 : Δ / 2 ≤ |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.1| := by
        have ha := abs_le.mp he; have hb := abs_le.mp hc1
        have hsub : Δ / 2 ≤ ⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.1 := by linarith
        exact hsub.trans (le_abs_self _)
      linarith
    · simp only [hk, not_false_eq_true, iff_true]
      have he : |⟪uHat, θ₂ k - θbar₁⟫_ℝ - ν₂| ≤ Δ / 8 := by simpa [hk] using hproj2_err k
      have h1 : |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.1| ≤ Δ / 4 := by
        have htri := abs_sub_le (⟪uHat, θ₂ k - θbar₁⟫_ℝ) ν₂ cHat.1
        rw [abs_sub_comm ν₂ cHat.1] at htri; linarith
      have h2 : Δ / 2 ≤ |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.2| := by
        have ha := abs_le.mp he; have hb := abs_le.mp hc2
        have hsub : Δ / 2 ≤ cHat.2 - ⟪uHat, θ₂ k - θbar₁⟫_ℝ := by linarith
        exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      linarith

private lemma sep_implies_axis_sep {m d : ℕ} (hd : 1 ≤ d) (hm2 : 2 ≤ m)
    (G₁ : Finset (Fin m)) (hm_min : 1 ≤ twoClusterMinSize m G₁)
    {c_bal Cτ σ δ Δ : ℝ} (hc_bal : 0 < c_bal) (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hsep : twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *
      twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ ≤ Δ ^ 2) :
    (384 * Cτ / c_bal + 27000000 * (1 + 2 * Cτ)) * σ ^ 2 *
      ((d + Real.log (2 / (δ / 3))) / min (G₁.card : ℝ) ((m - G₁.card : ℕ) : ℝ) +
        Real.sqrt ((m : ℝ) * (d + Real.log (2 / (δ / 3)))) /
          min (G₁.card : ℝ) ((m - G₁.card : ℕ) : ℝ) + 1) ≤ Δ ^ 2 := by
  have hm_min_pos : (0 : ℝ) < twoClusterMinSize m G₁ := Nat.cast_pos.mpr hm_min
  have hmin_eq : min (G₁.card : ℝ) ((m - G₁.card : ℕ) : ℝ) = (twoClusterMinSize m G₁ : ℝ) := by
    rw [twoClusterMinSize_def, Nat.cast_min]
  rw [hmin_eq]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_eq : Real.log (2 / (δ / 3)) = Real.log 6 + Real.log (1 / δ) := by
    rw [show (2 / (δ / 3) : ℝ) = 6 * (1 / δ) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hlog1_pos : 0 < Real.log (1 / δ) :=
    (Real.log_pos one_lt_two).trans (log_div_delta_ge_log_two hδ0 hδ_half)
  have hL_le : (d : ℝ) + Real.log (2 / (δ / 3)) ≤ 3 * ((d : ℝ) + Real.log (1 / δ)) := by
    rw [hlog_eq]
    have h6 : Real.log 6 < 2 := log_six_lt_two
    linarith
  have hrt_le : Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (2 / (δ / 3)))) ≤
      3 * Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) := by
    calc Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (2 / (δ / 3))))
        ≤ Real.sqrt ((m : ℝ) * (3 * ((d : ℝ) + Real.log (1 / δ)))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg m))
      _ = Real.sqrt 3 * Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) := by
          rw [show (m : ℝ) * (3 * ((d : ℝ) + Real.log (1 / δ))) =
            3 * ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) by ring, Real.sqrt_mul (by norm_num)]
      _ ≤ 3 * Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) := by
          have h3 : Real.sqrt 3 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
          exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have hlogm : 1 < Real.log ((m : ℝ) / δ) := log_m_div_delta_ge_one hm2 hδ0 hδ_half
  have hR_le : ((d : ℝ) + Real.log (2 / (δ / 3))) / (twoClusterMinSize m G₁ : ℝ) +
      Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (2 / (δ / 3)))) / (twoClusterMinSize m G₁ : ℝ) +
      1 ≤ 3 * twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by
    rw [twoClusterSeparationRate_def]
    have h1 : ((d : ℝ) + Real.log (2 / (δ / 3))) / (twoClusterMinSize m G₁ : ℝ) ≤
        3 * (((d : ℝ) + Real.log (1 / δ)) / (twoClusterMinSize m G₁ : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hL_le hm_min_pos.le
    have h2 : Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (2 / (δ / 3)))) /
        (twoClusterMinSize m G₁ : ℝ) ≤
        3 * (Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) /
          (twoClusterMinSize m G₁ : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hrt_le hm_min_pos.le
    linarith
  have hK_nn : 0 ≤ (384 * Cτ / c_bal + 27000000 * (1 + 2 * Cτ)) * σ ^ 2 := by positivity
  have hC_le : 3 * (384 * Cτ / c_bal + 27000000 * (1 + 2 * Cτ)) ≤
      twoClusterRecoveryConst Cτ c_bal := by
    rw [twoClusterRecoveryConst_def]
    have : 0 ≤ max Cτ 1 := le_trans zero_le_one (le_max_right Cτ 1)
    linarith
  have hGamma_nn : 0 ≤ twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by
    rw [twoClusterSeparationRate_def]; positivity
  calc (384 * Cτ / c_bal + 27000000 * (1 + 2 * Cτ)) * σ ^ 2 *
        (((d : ℝ) + Real.log (2 / (δ / 3))) / (twoClusterMinSize m G₁ : ℝ) +
          Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (2 / (δ / 3)))) /
            (twoClusterMinSize m G₁ : ℝ) + 1)
      ≤ (384 * Cτ / c_bal + 27000000 * (1 + 2 * Cτ)) * σ ^ 2 *
          (3 * twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ) :=
        mul_le_mul_of_nonneg_left hR_le hK_nn
    _ = 3 * (384 * Cτ / c_bal + 27000000 * (1 + 2 * Cτ)) * σ ^ 2 *
          twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by ring
    _ ≤ twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *
          twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (sq_nonneg σ)) hGamma_nn
    _ ≤ Δ ^ 2 := hsep

private lemma sep_implies_split1_bound {m d : ℕ} (hd : 1 ≤ d) (hm2 : 2 ≤ m)
    (G₁ : Finset (Fin m)) (hm_min : 1 ≤ twoClusterMinSize m G₁)
    {c_bal Cτ σ δ Δ : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    (hCτ : 0 < Cτ) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hsep : twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *
      twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ ≤ Δ ^ 2) :
    4 * ((m : ℝ) * (4 * Cτ * σ ^ 2 +
      48 * (1 + 2 * Cτ) * σ ^ 2 *
        (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
          (d * Real.log 9 + Real.log (2 / (δ / 3))) / m))) /
      (twoClusterMinSize m G₁ : ℝ) ≤ (Δ / 8) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_min_pos : (0 : ℝ) < twoClusterMinSize m G₁ := Nat.cast_pos.mpr hm_min
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog1_pos : 0 < Real.log (1 / δ) :=
    (Real.log_pos one_lt_two).trans (log_div_delta_ge_log_two hδ0 hδ_half)
  have hlogm : 1 < Real.log ((m : ℝ) / δ) := log_m_div_delta_ge_one hm2 hδ0 hδ_half
  have hGamma_ge1 : 1 ≤ twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by
    rw [twoClusterSeparationRate_def]
    linarith [show 0 ≤ ((d : ℝ) + Real.log (1 / δ)) / (twoClusterMinSize m G₁ : ℝ) +
      Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) / (twoClusterMinSize m G₁ : ℝ) by
      positivity]
  have hx_le : (d : ℝ) * Real.log 9 + Real.log (2 / (δ / 3)) ≤
      5 * ((d : ℝ) + Real.log (1 / δ)) := by
    have h9 : (d : ℝ) * Real.log 9 ≤ 3 * (d : ℝ) := by nlinarith [log_nine_lt_three_local]
    have h6 : Real.log (2 / (δ / 3)) = Real.log 6 + Real.log (1 / δ) := by
      rw [show (2 / (δ / 3) : ℝ) = 6 * (1 / δ) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    linarith [log_six_lt_two]
  have hm_sqrt : (m : ℝ) * Real.sqrt ((5 * ((d : ℝ) + Real.log (1 / δ))) / m) ≤
      3 * Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) := by
    have h5 : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
    have hsq : (m : ℝ) * Real.sqrt (((d : ℝ) + Real.log (1 / δ)) / m) =
        Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) := by
      calc (m : ℝ) * Real.sqrt (((d : ℝ) + Real.log (1 / δ)) / m)
          = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt (((d : ℝ) + Real.log (1 / δ)) / m) := by
              rw [Real.sqrt_sq hm_pos.le]
        _ = Real.sqrt ((m : ℝ) ^ 2 * (((d : ℝ) + Real.log (1 / δ)) / m)) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) := by
              congr 1; field_simp [hm_pos.ne']
    rw [show 5 * ((d : ℝ) + Real.log (1 / δ)) / m = 5 * (((d : ℝ) + Real.log (1 / δ)) / m) by ring,
      Real.sqrt_mul (by norm_num), ← mul_assoc, mul_comm (m : ℝ) (Real.sqrt 5), mul_assoc, hsq]
    exact mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
  have hterm1 : 256 * ((m : ℝ) * (4 * Cτ * σ ^ 2)) / (twoClusterMinSize m G₁ : ℝ) ≤
      (1024 * Cτ / c_bal) * σ ^ 2 * twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by
    have hbal_div : (m : ℝ) / (twoClusterMinSize m G₁ : ℝ) ≤ 1 / c_bal := by
      rw [div_le_div_iff₀ hm_min_pos hc_bal]; linarith
    have h1 : 256 * ((m : ℝ) * (4 * Cτ * σ ^ 2)) / (twoClusterMinSize m G₁ : ℝ) =
        1024 * Cτ * σ ^ 2 * ((m : ℝ) / (twoClusterMinSize m G₁ : ℝ)) := by ring
    rw [h1]
    calc 1024 * Cτ * σ ^ 2 * ((m : ℝ) / (twoClusterMinSize m G₁ : ℝ))
        ≤ 1024 * Cτ * σ ^ 2 * (1 / c_bal) :=
          mul_le_mul_of_nonneg_left hbal_div (by positivity)
      _ = (1024 * Cτ / c_bal) * σ ^ 2 * 1 := by ring
      _ ≤ (1024 * Cτ / c_bal) * σ ^ 2 *
            twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ :=
          mul_le_mul_of_nonneg_left hGamma_ge1 (by positivity)
  have hterm2 : 256 * ((m : ℝ) * (48 * (1 + 2 * Cτ) * σ ^ 2 *
      (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
        (d * Real.log 9 + Real.log (2 / (δ / 3))) / m))) / (twoClusterMinSize m G₁ : ℝ) ≤
      (61440 * (1 + 2 * Cτ)) * σ ^ 2 *
        twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by
    have hbrack : (m : ℝ) *
        (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
          (d * Real.log 9 + Real.log (2 / (δ / 3))) / m) / (twoClusterMinSize m G₁ : ℝ) ≤
        5 * twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by
      have hrt : (m : ℝ) * Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) ≤
          3 * Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hx_le hm_pos.le))
          hm_pos.le).trans hm_sqrt
      have hlin : (m : ℝ) * ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) ≤
          5 * ((d : ℝ) + Real.log (1 / δ)) := by
        rw [mul_div_cancel₀ _ hm_pos.ne']; exact hx_le
      rw [mul_add, add_div, twoClusterSeparationRate_def]
      have hd1' : (m : ℝ) * Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) /
          (twoClusterMinSize m G₁ : ℝ) ≤
          5 * (Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) /
            (twoClusterMinSize m G₁ : ℝ)) := by
        rw [← mul_div_assoc (5 : ℝ)]
        refine div_le_div_of_nonneg_right (hrt.trans ?_) hm_min_pos.le
        linarith [Real.sqrt_nonneg ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ)))]
      have hd2' : (m : ℝ) * ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) /
          (twoClusterMinSize m G₁ : ℝ) ≤
          5 * (((d : ℝ) + Real.log (1 / δ)) / (twoClusterMinSize m G₁ : ℝ)) := by
        rw [← mul_div_assoc (5 : ℝ)]
        exact div_le_div_of_nonneg_right hlin hm_min_pos.le
      linarith
    have hrew : 256 * ((m : ℝ) * (48 * (1 + 2 * Cτ) * σ ^ 2 *
        (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
          (d * Real.log 9 + Real.log (2 / (δ / 3))) / m))) / (twoClusterMinSize m G₁ : ℝ) =
        12288 * (1 + 2 * Cτ) * σ ^ 2 *
          ((m : ℝ) * (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
            (d * Real.log 9 + Real.log (2 / (δ / 3))) / m) / (twoClusterMinSize m G₁ : ℝ)) := by
      ring
    rw [hrew]
    calc 12288 * (1 + 2 * Cτ) * σ ^ 2 *
          ((m : ℝ) * (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
            (d * Real.log 9 + Real.log (2 / (δ / 3))) / m) / (twoClusterMinSize m G₁ : ℝ))
        ≤ 12288 * (1 + 2 * Cτ) * σ ^ 2 *
            (5 * twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ) :=
          mul_le_mul_of_nonneg_left hbrack (by positivity)
      _ = 61440 * (1 + 2 * Cτ) * σ ^ 2 *
            twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by ring
  have hconst_le : 1024 * Cτ / c_bal + 61440 * (1 + 2 * Cτ) ≤
      twoClusterRecoveryConst Cτ c_bal := by
    rw [twoClusterRecoveryConst_def]
    have h1 : 0 ≤ Cτ / c_bal := by positivity
    have h2 : 0 ≤ 1 + 2 * Cτ := by positivity
    have h3 : 0 ≤ max Cτ 1 := le_trans zero_le_one (le_max_right Cτ 1)
    linarith [show 3 * (384 * Cτ / c_bal + 27000000 * (1 + 2 * Cτ)) =
      1152 * (Cτ / c_bal) + 81000000 * (1 + 2 * Cτ) by ring,
      show 1024 * Cτ / c_bal = 1024 * (Cτ / c_bal) by ring]
  have h64 : 64 * (4 * ((m : ℝ) * (4 * Cτ * σ ^ 2 +
      48 * (1 + 2 * Cτ) * σ ^ 2 *
        (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
          (d * Real.log 9 + Real.log (2 / (δ / 3))) / m))) /
      (twoClusterMinSize m G₁ : ℝ)) ≤ Δ ^ 2 := by
    have hsplit : 64 * (4 * ((m : ℝ) * (4 * Cτ * σ ^ 2 +
        48 * (1 + 2 * Cτ) * σ ^ 2 *
          (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
            (d * Real.log 9 + Real.log (2 / (δ / 3))) / m))) /
        (twoClusterMinSize m G₁ : ℝ)) =
        256 * ((m : ℝ) * (4 * Cτ * σ ^ 2)) / (twoClusterMinSize m G₁ : ℝ) +
        256 * ((m : ℝ) * (48 * (1 + 2 * Cτ) * σ ^ 2 *
          (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
            (d * Real.log 9 + Real.log (2 / (δ / 3))) / m))) /
          (twoClusterMinSize m G₁ : ℝ) := by ring
    rw [hsplit]
    calc _ ≤ (1024 * Cτ / c_bal) * σ ^ 2 *
              twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ +
            (61440 * (1 + 2 * Cτ)) * σ ^ 2 *
              twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := add_le_add hterm1 hterm2
      _ = (1024 * Cτ / c_bal + 61440 * (1 + 2 * Cτ)) * σ ^ 2 *
            twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by ring
      _ ≤ twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *
            twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le (sq_nonneg σ))
            (by linarith)
      _ ≤ Δ ^ 2 := hsep
  linarith [show (Δ / 8) ^ 2 = Δ ^ 2 / 64 by ring]

private lemma sep_implies_split2_bound {m d : ℕ} (hm2 : 2 ≤ m)
    (G₁ : Finset (Fin m)) (hm_min : 1 ≤ twoClusterMinSize m G₁)
    {c_bal Cτ σ δ Δ : ℝ} (hc_bal : 0 < c_bal) (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) (hΔ_nn : 0 ≤ Δ)
    (hsep : twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *
      twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ ≤ Δ ^ 2) :
    Real.sqrt (2 * Real.log (6 * (m : ℝ) * max Cτ 1 / δ)) * σ ≤ Δ / 8 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_min_pos : (0 : ℝ) < twoClusterMinSize m G₁ := Nat.cast_pos.mpr hm_min
  have hmax_pos : 0 < max Cτ 1 := lt_of_lt_of_le zero_lt_one (le_max_right Cτ 1)
  have hlogm : 1 < Real.log ((m : ℝ) / δ) := log_m_div_delta_ge_one hm2 hδ0 hδ_half
  have hlog1_pos : 0 < Real.log (1 / δ) :=
    (Real.log_pos one_lt_two).trans (log_div_delta_ge_log_two hδ0 hδ_half)
  have hlog_eq : Real.log (6 * (m : ℝ) * max Cτ 1 / δ) =
      Real.log 6 + Real.log (max Cτ 1) + Real.log ((m : ℝ) / δ) := by
    rw [show 6 * (m : ℝ) * max Cτ 1 / δ = (6 * max Cτ 1) * ((m : ℝ) / δ) by ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hmax_pos.ne']
  have hlog_max : Real.log (max Cτ 1) ≤ max Cτ 1 := by
    linarith [Real.log_le_sub_one_of_pos hmax_pos]
  have hlog_bound : Real.log (6 * (m : ℝ) * max Cτ 1 / δ) ≤
      (3 + max Cτ 1) * Real.log ((m : ℝ) / δ) := by
    rw [hlog_eq]
    have h6 : Real.log 6 < 2 := log_six_lt_two
    have hmax_ge1 : 1 ≤ max Cτ 1 := le_max_right Cτ 1
    nlinarith
  have hlog_le_Gamma : Real.log ((m : ℝ) / δ) ≤
      twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by
    rw [twoClusterSeparationRate_def]
    linarith [show 0 ≤ ((d : ℝ) + Real.log (1 / δ)) / (twoClusterMinSize m G₁ : ℝ) +
      Real.sqrt ((m : ℝ) * ((d : ℝ) + Real.log (1 / δ))) / (twoClusterMinSize m G₁ : ℝ) by
      positivity]
  have hlog_pos : 0 < Real.log (6 * (m : ℝ) * max Cτ 1 / δ) := by
    rw [hlog_eq]
    have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
    have hm1 : 0 ≤ Real.log (max Cτ 1) := Real.log_nonneg (le_max_right Cτ 1)
    linarith
  have hsq : (Real.sqrt (2 * Real.log (6 * (m : ℝ) * max Cτ 1 / δ)) * σ) ^ 2 ≤ (Δ / 8) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), show (Δ / 8) ^ 2 = Δ ^ 2 / 64 by ring,
      le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    have hconst : 128 * (3 + max Cτ 1) ≤ twoClusterRecoveryConst Cτ c_bal := by
      rw [twoClusterRecoveryConst_def]
      have h1 : 0 ≤ 384 * Cτ / c_bal + 27000000 * (1 + 2 * Cτ) := by positivity
      have hmax_ge1 : 1 ≤ max Cτ 1 := le_max_right Cτ 1
      linarith
    calc 2 * Real.log (6 * (m : ℝ) * max Cτ 1 / δ) * σ ^ 2 * 64
        = 128 * Real.log (6 * (m : ℝ) * max Cτ 1 / δ) * σ ^ 2 := by ring
      _ ≤ 128 * ((3 + max Cτ 1) * Real.log ((m : ℝ) / δ)) * σ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bound (by norm_num))
            (sq_nonneg σ)
      _ = (128 * (3 + max Cτ 1)) * σ ^ 2 * Real.log ((m : ℝ) / δ) := by ring
      _ ≤ twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *
            twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hconst (sq_nonneg σ)) hlog_le_Gamma
            (by linarith) (mul_nonneg (twoClusterRecoveryConst_pos hCτ hc_bal).le (sq_nonneg σ))
      _ ≤ Δ ^ 2 := hsep
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

/-- **Proposition 36 (general scale `σ` form)**:
if the two-cluster source estimators `θtilde₁, θtilde₂` are independent splits centered at
`θ k = μ₁` (`k ∈ G₁`) and `θ k = μ₂` (`k ∉ G₁`), with balanced clusters
`c_bal * m ≤ twoClusterMinSize m G₁`, mutually independent split-1 errors, directional centered
sub-Gaussian tails `(Cτ, σ)` on both splits, and separation
`‖μ₁ - μ₂‖ ^ 2 ≥ twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *`
`twoClusterSeparationRate m m_min d δ`,
then Algorithm 2 recovers `{G₁, G₁ᶜ}` exactly with probability at least `1 - δ`. -/
theorem sampleSplitCluster_exact_recovery_of_scale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d m : ℕ} (hd : 1 ≤ d)
    (G₁ : Finset (Fin m)) (hm₁ : 1 ≤ G₁.card) (hm₂ : 1 ≤ m - G₁.card)
    {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)}
    {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {θtilde₁ θtilde₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hmeas₁ : ∀ k, Measurable (θtilde₁ k)) (hmeas₂ : ∀ k, Measurable (θtilde₂ k))
    (hindep12 : IndepFun (fun ω k ↦ θtilde₁ k ω) (fun ω k ↦ θtilde₂ k ω) μ)
    (hindep₁ : iIndepFun (fun k ω ↦ θtilde₁ k ω - θ k) μ)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₁ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde₁ k ω - θ k⟫_ℝ) Cτ σ μ)
    (hsubg₂ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde₂ k ω - θ k⟫_ℝ) Cτ σ μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hsep : twoClusterRecoveryConst Cτ c_bal * σ ^ 2 *
      twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ ≤ ‖μ₁ - μ₂‖ ^ 2) :
    1 - δ ≤ μ.real {ω |
      sampleSplitClusterPair hd (fun k ↦ θtilde₁ k ω) (fun k ↦ θtilde₂ k ω) = {G₁, G₁ᶜ}} := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_min : 1 ≤ twoClusterMinSize m G₁ := by rw [twoClusterMinSize_def]; omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_min_pos : (0 : ℝ) < twoClusterMinSize m G₁ := Nat.cast_pos.mpr hm_min
  have hlogm : 1 < Real.log ((m : ℝ) / δ) := log_m_div_delta_ge_one hm2 hδ0 hδ_half
  have hlog1_pos : 0 < Real.log (1 / δ) :=
    (Real.log_pos one_lt_two).trans (log_div_delta_ge_log_two hδ0 hδ_half)
  have hGamma_pos : 0 < twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by
    rw [twoClusterSeparationRate_def]; positivity
  have hΔ_sq_pos : 0 < ‖μ₁ - μ₂‖ ^ 2 :=
    lt_of_lt_of_le (mul_pos (mul_pos (twoClusterRecoveryConst_pos hCτ hc_bal) (sq_pos_of_pos hσ))
      hGamma_pos) hsep
  have hμ_ne : μ₁ ≠ μ₂ := fun heq ↦ by rw [heq, sub_self, norm_zero, sq] at hΔ_sq_pos; linarith
  let η₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ θtilde₁ k ω - θ k
  let η₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ θtilde₂ k ω - θ k
  have hη₁_meas : ∀ k, Measurable (η₁ k) := fun k ↦ (hmeas₁ k).sub measurable_const
  have hη₂_meas : ∀ k, Measurable (η₂ k) := fun k ↦ (hmeas₂ k).sub measurable_const
  have hθ1_eq : ∀ ω, (fun k ↦ θ k + η₁ k ω) = fun k ↦ θtilde₁ k ω := fun ω ↦ by
    ext k; simp [η₁]
  have hθ_ite : ∀ k : Fin m, θ k = if k ∈ G₁ then μ₁ else μ₂ := fun k ↦ by
    by_cases hk : k ∈ G₁
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]; exact hθ₁ k hk
    · rw [ite_eq_right_iff.mpr fun hin ↦ absurd hin hk]; exact hθ₂ k hk
  have hbal_real : c_bal * (m : ℝ) ≤ min (G₁.card : ℝ) ((m - G₁.card : ℕ) : ℝ) := by
    rwa [twoClusterMinSize_def, Nat.cast_min] at hbal
  have hδ3_pos : 0 < δ / 3 := by positivity
  -- Event 1: top unit eigenvector recovery from split 1 (failure prob ≤ δ / 3).
  let E₁ : Set Ω := {ω |
    let uHat := sampleSplitAxis hd (fun k ↦ θtilde₁ k ω)
    let uStar := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
    min ‖uHat - uStar‖ ‖-uHat - uStar‖ ≤ 1 / 4}
  have hE₁_meas : MeasurableSet E₁ := by
    have hu_meas : Measurable (fun ω ↦ sampleSplitAxis hd (fun k ↦ θtilde₁ k ω)) :=
      (measurable_sampleSplitAxis hd).comp (measurable_pi_iff.mpr hmeas₁)
    have hmin_meas : Measurable (fun ω ↦
        min ‖sampleSplitAxis hd (fun k ↦ θtilde₁ k ω) - ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)‖
          ‖-sampleSplitAxis hd (fun k ↦ θtilde₁ k ω) - ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)‖) :=
      (continuous_norm.measurable.comp (hu_meas.sub measurable_const)).min
        (continuous_norm.measurable.comp (hu_meas.neg.sub measurable_const))
    exact measurableSet_le hmin_meas measurable_const
  have hE₁_prob : 1 - δ / 3 ≤ μ.real E₁ := by
    have hrec := ProbabilityTheory.twoCluster_centeredSampleCov_topUnitEigenvector_recovery
      hd G₁ hm₁ hm₂ hc_bal hbal_real hμ_ne hθ₁ hθ₂ hindep₁ hη₁_meas hsubg₁ hδ3_pos
      (sep_implies_axis_sep hd hm2 G₁ hm_min hc_bal hCτ hσ hδ0 hδ_half hsep)
    have hset_eq : {ω |
        let uHat := Matrix.topUnitEigenvector d hd
          (Matrix.centeredSampleCov (fun k ↦ θ k + η₁ k ω))
        let uStar := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
        min ‖uHat - uStar‖ ‖-uHat - uStar‖ ≤ 1 / 4} = E₁ := by
      ext ω; simp only [Set.mem_ofPred_eq, E₁, sampleSplitAxis_def, hθ1_eq ω]
    rwa [hset_eq] at hrec
  -- Event 2: empirical second-moment operator norm concentration on split 1 (failure prob ≤ δ / 3).
  set M_dev : ℝ := 48 * (1 + 2 * Cτ) * σ ^ 2 *
    (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
      (d * Real.log 9 + Real.log (2 / (δ / 3))) / m)
  let E₂ : Set Ω := {ω |
    ‖TauCeti.sampleSecondMoment (fun k ↦ (η₁ k ω).ofLp) -
      ProbabilityTheory.sampleSecondMomentExp μ η₁‖ ≤ M_dev}
  have hE₂_meas : MeasurableSet E₂ := by
    have hM_meas : Measurable (fun ω ↦ TauCeti.sampleSecondMoment (fun k ↦ (η₁ k ω).ofLp) -
        ProbabilityTheory.sampleSecondMomentExp μ η₁) := by
      rw [Matrix.measurable_iff]; intro i j
      simp only [Matrix.sub_apply, TauCeti.sampleSecondMoment_apply, star_trivial,
        TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
      exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply i).comp
            ((PiLp.continuous_ofLp 2 _).measurable.comp (hη₁_meas k))).mul
          ((measurable_pi_apply j).comp
            ((PiLp.continuous_ofLp 2 _).measurable.comp (hη₁_meas k))))).sub measurable_const
    exact measurableSet_le (continuous_norm.measurable.comp hM_meas) measurable_const
  have hE₂_prob : 1 - δ / 3 ≤ μ.real E₂ :=
    ProbabilityTheory.one_sub_le_measureReal_l2_opNorm_sampleSecondMoment_sub_exp
      hd hm1 hδ3_pos hindep₁ hη₁_meas hsubg₁
  -- Event 3: split-2 noise projection bound conditionally on split 1 (failure prob ≤ δ / 3).
  set t_thr : ℝ := Real.sqrt (2 * Real.log (6 * (m : ℝ) * max Cτ 1 / δ)) * σ
  have hmax_ge1 : 1 ≤ max Cτ 1 := le_max_right Cτ 1
  have hlog_thr_pos : 0 < Real.log (6 * (m : ℝ) * max Cτ 1 / δ) := by
    have hgt1 : 1 < 6 * (m : ℝ) * max Cτ 1 / δ := by
      have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      rw [one_lt_div hδ0]; nlinarith
    exact Real.log_pos hgt1
  have ht_thr_pos : 0 < t_thr := by positivity
  let B₃ : Set Ω :=
    {ω | ∃ k : Fin m, t_thr < |⟪sampleSplitAxis hd (fun j ↦ θtilde₁ j ω), η₂ k ω⟫_ℝ|}
  have hB₃_meas : MeasurableSet B₃ := by
    have heq : B₃ = ⋃ k : Fin m,
        {ω | t_thr < |⟪sampleSplitAxis hd (fun j ↦ θtilde₁ j ω), η₂ k ω⟫_ℝ|} := by
      ext ω; simp [B₃]
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const ?_
    exact continuous_abs.measurable.comp
      (continuous_inner.measurable.comp
        (((measurable_sampleSplitAxis hd).comp (measurable_pi_iff.mpr hmeas₁)).prodMk
          (hη₂_meas k)))
  have hindep_η2 : IndepFun (fun ω k ↦ θtilde₁ k ω) (fun ω k ↦ η₂ k ω) μ := by
    have hshift :
        Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ fun k ↦ x k - θ k) :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).sub measurable_const
    exact hindep12.comp measurable_id hshift
  have hB₃_prob : μ.real B₃ ≤ δ / 3 := by
    have htail := split2_bad_event_measureReal_le hd (measurable_pi_iff.mpr hmeas₁)
      hη₂_meas hindep_η2 hCτ hsubg₂ ht_thr_pos
    have hCτ_le : Cτ ≤ max Cτ 1 := le_max_left Cτ 1
    have hexp_eq : Real.exp (-t_thr ^ 2 / (2 * σ ^ 2)) = δ / (6 * (m : ℝ) * max Cτ 1) := by
      have harg : -t_thr ^ 2 / (2 * σ ^ 2) = -Real.log (6 * (m : ℝ) * max Cτ 1 / δ) := by
        dsimp only [t_thr]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hσ.ne']
      rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    refine htail.trans ?_
    rw [hexp_eq]
    have hmax_pos : 0 < max Cτ 1 := lt_of_lt_of_le zero_lt_one hmax_ge1
    calc 2 * (m : ℝ) * Cτ * (δ / (6 * (m : ℝ) * max Cτ 1))
        ≤ 2 * (m : ℝ) * max Cτ 1 * (δ / (6 * (m : ℝ) * max Cτ 1)) := by
          gcongr
      _ = δ / 3 := by field_simp [hm_pos.ne', hmax_pos.ne']; ring
  -- Combine events via union bound on complements.
  have hE1c : μ.real E₁ᶜ ≤ δ / 3 := by rw [probReal_compl_eq_one_sub hE₁_meas]; linarith
  have hE2c : μ.real E₂ᶜ ≤ δ / 3 := by rw [probReal_compl_eq_one_sub hE₂_meas]; linarith
  have hbad_meas : MeasurableSet (E₁ᶜ ∪ E₂ᶜ ∪ B₃) :=
    (hE₁_meas.compl.union hE₂_meas.compl).union hB₃_meas
  have hbad_le : μ.real (E₁ᶜ ∪ E₂ᶜ ∪ B₃) ≤ δ := by
    have h12 : μ.real (E₁ᶜ ∪ E₂ᶜ) ≤ μ.real E₁ᶜ + μ.real E₂ᶜ := measureReal_union_le _ _
    have h123 : μ.real (E₁ᶜ ∪ E₂ᶜ ∪ B₃) ≤ μ.real (E₁ᶜ ∪ E₂ᶜ) + μ.real B₃ :=
      measureReal_union_le _ _
    linarith
  have hgood_prob : 1 - δ ≤ μ.real (E₁ᶜ ∪ E₂ᶜ ∪ B₃)ᶜ := by
    rw [probReal_compl_eq_one_sub hbad_meas]; linarith
  have hExp_norm : ‖ProbabilityTheory.sampleSecondMomentExp μ η₁‖ ≤ 4 * Cτ * σ ^ 2 :=
    ProbabilityTheory.l2_opNorm_sampleSecondMomentExp_le hd hm1 hsubg₁
  have hsplit1_det := sep_implies_split1_bound hd hm2 G₁ hm_min hc_bal hbal hCτ hσ hδ0 hδ_half hsep
  have hsplit2_det := sep_implies_split2_bound hm2 G₁ hm_min hc_bal hCτ hσ hδ0 hδ_half
    (norm_nonneg _) hsep
  have hsub : (E₁ᶜ ∪ E₂ᶜ ∪ B₃)ᶜ ⊆
      {ω | sampleSplitClusterPair hd (fun k ↦ θtilde₁ k ω) (fun k ↦ θtilde₂ k ω) =
        {G₁, G₁ᶜ}} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, not_not] at hω
    obtain ⟨⟨h1, h2⟩, h3⟩ := hω
    have h3' : ∀ k : Fin m, |⟪sampleSplitAxis hd (fun j ↦ θtilde₁ j ω), η₂ k ω⟫_ℝ| ≤ t_thr := by
      intro k; by_contra hgt; push Not at hgt; exact h3 ⟨k, hgt⟩
    have hS_norm : ‖TauCeti.sampleSecondMoment (fun k ↦ (η₁ k ω).ofLp)‖ ≤
        4 * Cτ * σ ^ 2 + M_dev := by
      have htri := norm_le_norm_sub_add (TauCeti.sampleSecondMoment (fun k ↦ (η₁ k ω).ofLp))
        (ProbabilityTheory.sampleSecondMomentExp μ η₁)
      have h2' : ‖TauCeti.sampleSecondMoment (fun k ↦ (η₁ k ω).ofLp) -
          ProbabilityTheory.sampleSecondMomentExp μ η₁‖ ≤ M_dev := h2
      linarith
    have hsum_le : ∑ k : Fin m,
        ⟪sampleSplitAxis hd (fun j ↦ θtilde₁ j ω),
          θtilde₁ k ω - if k ∈ G₁ then μ₁ else μ₂⟫_ℝ ^ 2 ≤
        (m : ℝ) * (4 * Cτ * σ ^ 2 + M_dev) := by
      have hcongr : ∑ k : Fin m,
          ⟪sampleSplitAxis hd (fun j ↦ θtilde₁ j ω),
            θtilde₁ k ω - if k ∈ G₁ then μ₁ else μ₂⟫_ℝ ^ 2 =
          ∑ k : Fin m, ⟪sampleSplitAxis hd (fun j ↦ θtilde₁ j ω), η₁ k ω⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [η₁, hθ_ite k]
      rw [hcongr]
      exact (sum_inner_sq_le_card_mul_opNorm (fun k ↦ η₁ k ω)
        (norm_sampleSplitAxis hd _)).trans (mul_le_mul_of_nonneg_left hS_norm hm_pos.le)
    have hsplit1_ω : 4 * (∑ k : Fin m,
        ⟪sampleSplitAxis hd (fun j ↦ θtilde₁ j ω),
          θtilde₁ k ω - if k ∈ G₁ then μ₁ else μ₂⟫_ℝ ^ 2) /
        (twoClusterMinSize m G₁ : ℝ) ≤ (‖μ₁ - μ₂‖ / 8) ^ 2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
        hm_min_pos.le).trans hsplit1_det
    have hsplit2_ω : ∀ k : Fin m,
        |⟪sampleSplitAxis hd (fun j ↦ θtilde₁ j ω),
          θtilde₂ k ω - if k ∈ G₁ then μ₁ else μ₂⟫_ℝ| ≤ ‖μ₁ - μ₂‖ / 8 := fun k ↦ by
      have heq : θtilde₂ k ω - (if k ∈ G₁ then μ₁ else μ₂) = η₂ k ω := by simp [η₂, hθ_ite k]
      rw [heq]; exact (h3' k).trans hsplit2_det
    exact sampleSplitCluster_exact_on_good_event hd G₁ hm_min hμ_ne h1 hsplit1_ω hsplit2_ω
  exact hgood_prob.trans (measureReal_mono hsub (measure_ne_top μ _))

/-- **Proposition 36 (`supp-sec-4.tex:669-832`)**:
exact-recovery guarantee for Algorithm 2 at scale `σ = τ / √n_split` (`0 < τ`, `1 ≤ n_split`). -/
theorem sampleSplitCluster_exact_recovery {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d m : ℕ} (hd : 1 ≤ d)
    (G₁ : Finset (Fin m)) (hm₁ : 1 ≤ G₁.card) (hm₂ : 1 ≤ m - G₁.card)
    {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)}
    {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {θtilde₁ θtilde₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hmeas₁ : ∀ k, Measurable (θtilde₁ k)) (hmeas₂ : ∀ k, Measurable (θtilde₂ k))
    (hindep12 : IndepFun (fun ω k ↦ θtilde₁ k ω) (fun ω k ↦ θtilde₂ k ω) μ)
    (hindep₁ : iIndepFun (fun k ω ↦ θtilde₁ k ω - θ k) μ)
    {Cτ τ : ℝ} {n_split : ℕ} (hCτ : 0 < Cτ) (hτ : 0 < τ) (hn_split : 1 ≤ n_split)
    (hsubg₁ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde₁ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_split : ℝ)) μ)
    (hsubg₂ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde₂ k ω - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_split : ℝ)) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hsep : twoClusterRecoveryConst Cτ c_bal * (τ ^ 2 / (n_split : ℝ)) *
      twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ ≤ ‖μ₁ - μ₂‖ ^ 2) :
    1 - δ ≤ μ.real {ω |
      sampleSplitClusterPair hd (fun k ↦ θtilde₁ k ω) (fun k ↦ θtilde₂ k ω) = {G₁, G₁ᶜ}} := by
  have hn_pos : (0 : ℝ) < n_split := Nat.cast_pos.mpr hn_split
  have hσ_pos : 0 < τ / Real.sqrt (n_split : ℝ) := div_pos hτ (Real.sqrt_pos.mpr hn_pos)
  have hσ_sq : (τ / Real.sqrt (n_split : ℝ)) ^ 2 = τ ^ 2 / (n_split : ℝ) := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
  exact sampleSplitCluster_exact_recovery_of_scale hd G₁ hm₁ hm₂ hc_bal hbal hθ₁ hθ₂
    hmeas₁ hmeas₂ hindep12 hindep₁ hCτ hσ_pos hsubg₁ hsubg₂ hδ0 hδ_half (hσ_sq.symm ▸ hsep)

/-- Joint non-vacuity witness on a genuine two-cluster isotropic multivariate Gaussian product
model in `ℝ²` (`d = 2`, `m = 2`, `G₁ = {0}`, `G₁ᶜ = {1}`, `c_bal = 1 / 2`, `τ = 1`, `Cτ = 1 / 2`,
`n_split = 1`, `δ = 1 / 4`): all hypotheses of `sampleSplitCluster_exact_recovery` and
`oracleRate_twoClusterBiasVec_equiv` hold simultaneously. -/
theorem twoClusterRecovery_gaussian_witness :
    let d : ℕ := 2
    let m : ℕ := 2
    let G₁ : Finset (Fin m) := {0}
    let δ : ℝ := 1 / 4
    let Δ₀ : ℝ := Real.sqrt (twoClusterRecoveryConst (1 / 2) (1 / 2) *
      twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ)
    let μ₁ : EuclideanSpace ℝ (Fin d) := 0
    let μ₂ : EuclideanSpace ℝ (Fin d) := Δ₀ • EuclideanSpace.single 0 (1 : ℝ)
    let θ : Fin m → EuclideanSpace ℝ (Fin d) := fun k ↦ if k ∈ G₁ then μ₁ else μ₂
    let P_split : Measure (Fin m → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun k ↦ multivariateGaussian (θ k) (1 : Matrix (Fin d) (Fin d) ℝ)
    let Ω := (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))
    let μ : Measure Ω := P_split.prod P_split
    IsProbabilityMeasure μ ∧
      (1 / 2 : ℝ) * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ) ∧
      twoClusterRecoveryConst (1 / 2) (1 / 2) * ((1 : ℝ) ^ 2 / (1 : ℕ)) *
        twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ ≤ ‖μ₁ - μ₂‖ ^ 2 ∧
      1 - δ ≤ μ.real {ω : Ω |
        sampleSplitClusterPair (by norm_num : 1 ≤ d) ω.1 ω.2 = {G₁, G₁ᶜ}} := by
  intro d m G₁ δ Δ₀ μ₁ μ₂ θ P_split Ω μ
  have hd : 1 ≤ d := by norm_num [d]
  have hm₁ : 1 ≤ G₁.card := by simp [G₁]
  have hm₂ : 1 ≤ m - G₁.card := by simp [G₁, m]
  have hmin : twoClusterMinSize m G₁ = 1 := by simp [twoClusterMinSize_def, G₁, m]
  have hbal : (1 / 2 : ℝ) * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ) := by
    rw [hmin]; norm_num [m]
  have hC_pos : 0 < twoClusterRecoveryConst (1 / 2) (1 / 2) :=
    twoClusterRecoveryConst_pos (by norm_num) (by norm_num)
  have hGamma_pos : 0 < twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by
    rw [twoClusterSeparationRate_def, hmin]
    have hlog1 : 0 < Real.log (1 / δ) := Real.log_pos (by norm_num [δ])
    have hlog2 : 0 < Real.log ((m : ℝ) / δ) := Real.log_pos (by norm_num [m, δ])
    positivity
  have hΔ₀_nn : 0 ≤ Δ₀ := Real.sqrt_nonneg _
  have hnorm_sq : ‖μ₁ - μ₂‖ ^ 2 =
      twoClusterRecoveryConst (1 / 2) (1 / 2) *
        twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ := by
    dsimp only [μ₁, μ₂]
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hΔ₀_nn,
      PiLp.norm_single, norm_one, mul_one]
    exact Real.sq_sqrt (mul_pos hC_pos hGamma_pos).le
  have hsep : twoClusterRecoveryConst (1 / 2) (1 / 2) * ((1 : ℝ) ^ 2 / (1 : ℕ)) *
      twoClusterSeparationRate m (twoClusterMinSize m G₁) d δ ≤ ‖μ₁ - μ₂‖ ^ 2 := by
    rw [hnorm_sq]; norm_num
  have hP_prob : IsProbabilityMeasure P_split := inferInstance
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  -- Lift `P_split` into `transferClass` to extract Gaussian directional tails via `Setup.lean`.
  let θ_ext : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.cases 0 θ
  let h_ext : Fin m → ℝ := fun k ↦ ‖θ k‖
  have hθ_ball : θ_ext ∈ biasBall d m h_ext := fun k ↦ by simp [θ_ext, h_ext]
  have hP_ext : Measure.pi (fun k : Fin (m + 1) ↦
      multivariateGaussian (θ_ext k)
        (((1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∈
      transferClass d m h_ext (fun _ ↦ 1) 1 (1 / 2) :=
    multivariateGaussian_pi_mem_transferClass hθ_ball zero_lt_one le_rfl (fun _ ↦ le_rfl)
  have hsingle_tail : ∀ (k : Fin m) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x - θ k⟫_ℝ)
        (1 / 2) (1 / Real.sqrt ((1 : ℕ) : ℝ))
        (multivariateGaussian (θ k) (1 : Matrix (Fin d) (Fin d) ℝ)) := fun k a ha ↦ by
    have htr := hasCenteredSubgaussianTail_inner_of_mem_transferClass hP_ext k.succ ha
    let Q := Measure.pi (fun j : Fin (m + 1) ↦
      multivariateGaussian (θ_ext j)
        (((1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    have hcov_eq : (((1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
      norm_num
    have hmp : MeasurePreserving (Function.eval k.succ) Q
        (multivariateGaussian (θ k) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have hQ_eq :
          Q = Measure.pi fun j : Fin (m + 1) ↦ multivariateGaussian (θ_ext j) 1 := by
        dsimp only [Q]; simp_rw [hcov_eq]
      have hθ_succ : θ_ext k.succ = θ k := rfl
      rw [hQ_eq, ← hθ_succ]
      exact measurePreserving_eval (fun j ↦ multivariateGaussian (θ_ext j) 1) k.succ
    have hmean_k : ∫ ω', ω' k.succ ∂Q = θ k := by
      have heq : (∫ ω', ω' k.succ ∂Q) = ∫ x, x ∂(Q.map (Function.eval k.succ)) :=
        (integral_map (μ := Q) (φ := Function.eval k.succ) (f := id)
          (measurable_pi_apply k.succ).aemeasurable aestronglyMeasurable_id).symm
      rw [heq, hmp.map_eq]; exact integral_id_multivariateGaussian
    rw [hmean_k] at htr
    rw [hasCenteredSubgaussianTail_iff] at htr ⊢
    refine ⟨htr.1, htr.2.1,
      (continuous_const.inner (continuous_id.sub continuous_const)).aestronglyMeasurable,
      ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
    · have heq : (∫ x, ⟪a, x - θ k⟫_ℝ ∂(Q.map (Function.eval k.succ))) =
          ∫ ω', ⟪a, ω' k.succ - θ k⟫_ℝ ∂Q :=
        integral_map (measurable_pi_apply k.succ).aemeasurable
          (continuous_const.inner (continuous_id.sub continuous_const)).aestronglyMeasurable
      rw [← hmp.map_eq, heq]; exact htr.2.2.2.1
    · have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | t < ⟪a, x - θ k⟫_ℝ} :=
        measurableSet_lt measurable_const (by fun_prop)
      rw [← hmp.measureReal_preimage hm.nullMeasurableSet]
      exact (htr.2.2.2.2 t ht).1
    · have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | t < -⟪a, x - θ k⟫_ℝ} :=
        measurableSet_lt measurable_const (by fun_prop)
      rw [← hmp.measureReal_preimage hm.nullMeasurableSet]
      exact (htr.2.2.2.2 t ht).2
  have hpull_tail : ∀ {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (k : Fin m),
      MeasurePreserving f μ (multivariateGaussian (θ k) (1 : Matrix (Fin d) (Fin d) ℝ)) →
      ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
        HasCenteredSubgaussianTail (fun ω ↦ ⟪a, f ω - θ k⟫_ℝ)
          (1 / 2) (1 / Real.sqrt ((1 : ℕ) : ℝ)) μ := fun {f} hf k hmp a ha ↦ by
    have hbase := hsingle_tail k a ha
    rw [hasCenteredSubgaussianTail_iff] at hbase ⊢
    refine ⟨hbase.1, hbase.2.1,
      (continuous_const.inner (continuous_id.sub continuous_const)).comp_aestronglyMeasurable
        hf.aestronglyMeasurable, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
    · have heq : (∫ x, ⟪a, x - θ k⟫_ℝ ∂(μ.map f)) = ∫ ω, ⟪a, f ω - θ k⟫_ℝ ∂μ :=
        integral_map hf.aemeasurable
          (continuous_const.inner (continuous_id.sub continuous_const)).aestronglyMeasurable
      rw [← heq, hmp.map_eq]; exact hbase.2.2.2.1
    · have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | t < ⟪a, x - θ k⟫_ℝ} :=
        measurableSet_lt measurable_const (by fun_prop)
      have hpre := hmp.measureReal_preimage hm.nullMeasurableSet
      exact hpre.symm ▸ (hbase.2.2.2.2 t ht).1
    · have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | t < -⟪a, x - θ k⟫_ℝ} :=
        measurableSet_lt measurable_const (by fun_prop)
      have hpre := hmp.measureReal_preimage hm.nullMeasurableSet
      exact hpre.symm ▸ (hbase.2.2.2.2 t ht).2
  have hmp1 : ∀ k : Fin m, MeasurePreserving (fun ω : Ω ↦ ω.1 k) μ
      (multivariateGaussian (θ k) (1 : Matrix (Fin d) (Fin d) ℝ)) := fun k ↦
    (measurePreserving_eval (fun j ↦ multivariateGaussian (θ j) 1) k).comp measurePreserving_fst
  have hmp2 : ∀ k : Fin m, MeasurePreserving (fun ω : Ω ↦ ω.2 k) μ
      (multivariateGaussian (θ k) (1 : Matrix (Fin d) (Fin d) ℝ)) := fun k ↦
    (measurePreserving_eval (fun j ↦ multivariateGaussian (θ j) 1) k).comp measurePreserving_snd
  have hindep12 : IndepFun (fun ω : Ω ↦ ω.1) (fun ω : Ω ↦ ω.2) μ :=
    indepFun_prod measurable_id measurable_id
  have hindep1 : iIndepFun (fun k (ω : Ω) ↦ ω.1 k - θ k) μ := by
    have hpi : iIndepFun (fun k (x : Fin m → EuclideanSpace ℝ (Fin d)) ↦ x k - θ k) P_split :=
      iIndepFun_pi (X := fun k v ↦ v - θ k) fun k ↦
        (measurable_id.sub measurable_const).aemeasurable
    have hm₁_aem : ∀ k : Fin m, AEMeasurable (fun ω : Ω ↦ ω.1 k - θ k) μ := fun k ↦
      (((measurable_pi_apply k).comp measurable_fst).sub measurable_const).aemeasurable
    have hm₂_aem : ∀ k : Fin m,
        AEMeasurable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ x k - θ k) P_split := fun k ↦
      ((measurable_pi_apply k).sub measurable_const).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hm₁_aem]
    rw [iIndepFun_iff_map_fun_eq_pi_map hm₂_aem] at hpi
    have hcomp_all : μ.map (fun ω : Ω ↦ fun k ↦ ω.1 k - θ k) =
        P_split.map (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ fun k ↦ x k - θ k) := by
      have hm_sub :
          Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ fun k ↦ x k - θ k) :=
        measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).sub measurable_const
      rw [← (measurePreserving_fst (μ := P_split) (ν := P_split)).map_eq,
        Measure.map_map hm_sub measurable_fst]; rfl
    have hcomp_k : ∀ k : Fin m, μ.map (fun ω : Ω ↦ ω.1 k - θ k) =
        P_split.map (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ x k - θ k) := fun k ↦ by
      have hm_sub : Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ x k - θ k) :=
        (measurable_pi_apply k).sub measurable_const
      rw [← (measurePreserving_fst (μ := P_split) (ν := P_split)).map_eq,
        Measure.map_map hm_sub measurable_fst]; rfl
    simpa only [hcomp_all, hcomp_k] using hpi
  refine ⟨hμ_prob, hbal, hsep, ?_⟩
  exact sampleSplitCluster_exact_recovery hd G₁ hm₁ hm₂ (by norm_num) hbal
    (fun k hk ↦ by simp [θ, hk]) (fun k hk ↦ by simp [θ, hk])
    (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
    (fun k ↦ (measurable_pi_apply k).comp measurable_snd)
    hindep12 hindep1 (by norm_num) zero_lt_one le_rfl
    (fun k a ha ↦ hpull_tail ((measurable_pi_apply k).comp measurable_fst) k (hmp1 k) a ha)
    (fun k a ha ↦ hpull_tail ((measurable_pi_apply k).comp measurable_snd) k (hmp2 k) a ha)
    (by norm_num [δ]) (by norm_num [δ]) hsep

end ExactRecovery

end Papers.arxiv_2605_09471

end
