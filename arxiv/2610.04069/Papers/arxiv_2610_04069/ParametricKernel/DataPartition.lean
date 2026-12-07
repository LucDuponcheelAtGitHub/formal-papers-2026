module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_04069.ParametricKernel.VarianceDegeneracy

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Parametric Look-Ahead Estimators: Data Partitioning Regimes (Corollaries 4.6–4.8 and Remark 4.9)

Formalizes Section 4.3 (`subsec:parametric-data-partition`) and Appendix 2
(`appendix2.tex:204-399`) of `arXiv:2610.04069v1`:

* **Corollary 4.6 (`cor:data-partition1`, `sec-theory-parametric-kernel.tex:183-219`)**:
  verbatim inconsistency (`cor_3_1_verbatim_trace_inconsistent`,
  `cor_3_1_verbatim_assumptions_inconsistent`), repaired slow-rate divergence
  (`cor_3_1_data_partition1_repaired`), and 2-state non-vacuity witness
  (`cor_3_1_repaired_nonvacuous_witness`).
* **Corollary 4.7 (`cor:data-partition2`)**: fast-rate parameter estimation achieving the
  known-kernel asymptotic MSE (`cor_3_2_data_partition2`).
* **Corollary 4.8 (`cor:data-partition3`)**: parametric-rate asymptotic MSE formula, optimal split
  fraction `α* = √R_θ / (√R_k + √R_θ)`, and improvement iff `√R_k + √R_θ < 1`
  (`cor_3_3_amse_ratio`, `cor_3_3_data_partition3`).
* **Remark 4.9 (`rem:additional-knowledge-corollary`)**: open improvement interval `(ψ⁻, ψ⁺)`
  (`rem_3_4_splitInterval_iff`, `rem_3_4_additional_knowledge_improv`) and divergence of
  non-proportional splits (`rem_3_4_nonproportional_split_amse_top`).
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Corollary 4.6 (Verbatim Inconsistency and Repaired Slow-Rate Divergence) -/

section Corollary3_1

private lemma abs_tsum_quad_le {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace Ω]
    {G : 𝒳 → EuclideanSpace ℝ (Fin d)} (hG_sum : Summable fun x : 𝒳 ↦ ‖G x‖ ^ 2)
    {Δ : Ω → EuclideanSpace ℝ (Fin d)} {Q : Measure Ω} (hΔ : MemLp Δ 2 Q) :
    |∑' x : 𝒳, (G x).ofLp ⬝ᵥ (paramErrCovMatrix Δ Q *ᵥ (G x).ofLp)| ≤
      (∑' x : 𝒳, ‖G x‖ ^ 2) * ∫ ω, ‖Δ ω‖ ^ 2 ∂Q := by
  have hint2 : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) Q :=
    (memLp_two_iff_integrable_sq hΔ.norm.aestronglyMeasurable).mp hΔ.norm
  have hterm (x : 𝒳) :
      0 ≤ (G x).ofLp ⬝ᵥ (paramErrCovMatrix Δ Q *ᵥ (G x).ofLp) ∧
        (G x).ofLp ⬝ᵥ (paramErrCovMatrix Δ Q *ᵥ (G x).ofLp) ≤
          ‖G x‖ ^ 2 * ∫ ω, ‖Δ ω‖ ^ 2 ∂Q := by
    rw [dotProduct_mulVec_paramErrCovMatrix_eq_integral hΔ]
    simp_rw [← sq]
    have hpt_le (ω : Ω) : ⟪G x, Δ ω⟫_ℝ ^ 2 ≤ ‖G x‖ ^ 2 * ‖Δ ω‖ ^ 2 := by
      rw [← sq_abs ⟪G x, Δ ω⟫_ℝ, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (G x) (Δ ω)) 2
    have hint_x : Integrable (fun ω ↦ ⟪G x, Δ ω⟫_ℝ ^ 2) Q :=
      (hint2.const_mul (‖G x‖ ^ 2)).mono'
        (((continuous_const.inner continuous_id).comp_aestronglyMeasurable
          hΔ.aestronglyMeasurable).pow 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hpt_le ω)
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
    exact (integral_mono hint_x (hint2.const_mul _) hpt_le).trans_eq (integral_const_mul _ _)
  have hsum_maj : Summable fun x : 𝒳 ↦ ‖G x‖ ^ 2 * ∫ ω, ‖Δ ω‖ ^ 2 ∂Q := hG_sum.mul_right _
  have hsum_quad : Summable fun x : 𝒳 ↦
      (G x).ofLp ⬝ᵥ (paramErrCovMatrix Δ Q *ᵥ (G x).ofLp) :=
    Summable.of_nonneg_of_le (fun x ↦ (hterm x).1) (fun x ↦ (hterm x).2) hsum_maj
  rw [abs_of_nonneg (tsum_nonneg fun x ↦ (hterm x).1)]
  exact (hsum_quad.tsum_le_tsum (fun x ↦ (hterm x).2) hsum_maj).trans_eq tsum_mul_right

/-- **Corollary 4.6 (`cor:data-partition1`, trace-form verbatim inconsistency)**: the verbatim
assumptions of Corollary 4.6 in `arXiv:2610.04069v1` (`sec-theory-parametric-kernel.tex:183-219`) —
third-moment bound `E[‖Δ_m‖³] = O(m^{-3/2})`, non-vanishing trace equivalence
`∑_x G(x)ᵀ E[Δ_m Δ_mᵀ] G(x) ~ g(m) ∑_x G(x)ᵀ Σ G(x)`, and slower rate `m⁻¹ = o(g(m))` —
are mutually contradictory (`False`) for any square-summable gradient `G`. -/
theorem cor_3_1_verbatim_trace_inconsistent {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] (G : 𝒳 → EuclideanSpace ℝ (Fin d))
    (hG_sum : Summable fun x : 𝒳 ↦ ‖G x‖ ^ 2)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (g : ℕ → ℝ) (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hL3 : ∀ᶠ m in atTop, MemLp (Δ m) 3 Q)
    (hL3_O : (fun m : ℕ ↦ ∫ ω, ‖Δ m ω‖ ^ 3 ∂Q) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-(3 / 2 : ℝ)))
    (htrace : (fun m : ℕ ↦ ∑' x : 𝒳, (G x).ofLp ⬝ᵥ (paramErrCovMatrix (Δ m) Q *ᵥ (G x).ofLp))
      ~[atTop] fun m : ℕ ↦ g m * ∑' x : 𝒳, (G x).ofLp ⬝ᵥ (Sigma *ᵥ (G x).ofLp))
    (hTr_ne : (∑' x : 𝒳, (G x).ofLp ⬝ᵥ (Sigma *ᵥ (G x).ofLp)) ≠ 0)
    (hg_slow : (fun m : ℕ ↦ (m : ℝ)⁻¹) =o[atTop] g) : False := by
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hL3_O
  have hC0 : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right C 1)
  set K := max C 1
  have hL2_O : (fun m : ℕ ↦ ∫ ω, ‖Δ m ω‖ ^ 2 ∂Q) =O[atTop] fun m : ℕ ↦ (m : ℝ)⁻¹ := by
    refine Asymptotics.isBigO_iff.mpr ⟨K ^ ((2 : ℝ) / 3), ?_⟩
    filter_upwards [hL3, hC_ev, eventually_ge_atTop 1] with m hm hCm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hI2_nn : 0 ≤ ∫ ω, ‖Δ m ω‖ ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
    have hI3_nn : 0 ≤ ∫ ω, ‖Δ m ω‖ ^ 3 ∂Q := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
    rw [Real.norm_eq_abs, abs_of_nonneg hI3_nn, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hm_pos _)] at hCm
    have hI3_le : ∫ ω, ‖Δ m ω‖ ^ 3 ∂Q ≤ K * (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
      hCm.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hm_pos.le _))
    have hpow3 : (∫ ω, ‖Δ m ω‖ ^ 2 ∂Q) ^ 3 ≤ (K ^ ((2 : ℝ) / 3) * (m : ℝ)⁻¹) ^ 3 := by
      have hKpow : (K ^ ((2 : ℝ) / 3)) ^ 3 = K ^ 2 := by
        rw [← Real.rpow_natCast (K ^ _), ← Real.rpow_mul hC0]; norm_num
      have hmpow : ((m : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = ((m : ℝ)⁻¹) ^ 3 := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm_pos.le,
          ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_natCast ((m : ℝ) ^ _),
          ← Real.rpow_mul hm_pos.le]
        norm_num
      refine (sq_integral_norm_cube_le hm).trans ((pow_le_pow_left₀ hI3_nn hI3_le 2).trans_eq ?_)
      rw [mul_pow, mul_pow, hKpow, hmpow]
    have hle : ∫ ω, ‖Δ m ω‖ ^ 2 ∂Q ≤ K ^ ((2 : ℝ) / 3) * (m : ℝ)⁻¹ := by
      by_contra hlt; push Not at hlt
      exact absurd (pow_lt_pow_left₀ hlt (by positivity) (by norm_num) :
        (K ^ ((2 : ℝ) / 3) * (m : ℝ)⁻¹) ^ 3 < (∫ ω, ‖Δ m ω‖ ^ 2 ∂Q) ^ 3) (not_lt.mpr hpow3)
    rw [Real.norm_eq_abs, abs_of_nonneg hI2_nn, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
    exact hle
  have htr_O : (fun m : ℕ ↦
        ∑' x : 𝒳, (G x).ofLp ⬝ᵥ (paramErrCovMatrix (Δ m) Q *ᵥ (G x).ofLp)) =O[atTop]
      fun m : ℕ ↦ ∫ ω, ‖Δ m ω‖ ^ 2 ∂Q := by
    refine Asymptotics.isBigO_iff.mpr ⟨∑' x : 𝒳, ‖G x‖ ^ 2, ?_⟩
    filter_upwards [hL3] with m hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact abs_tsum_quad_le hG_sum (hm.mono_exponent (by norm_num))
  have hg_O : g =O[atTop] fun m : ℕ ↦ (m : ℝ)⁻¹ := by
    have h1 : (fun m : ℕ ↦ g m * ∑' x : 𝒳, (G x).ofLp ⬝ᵥ (Sigma *ᵥ (G x).ofLp)) =O[atTop]
        fun m : ℕ ↦ (m : ℝ)⁻¹ :=
      (htrace.isBigO_symm.trans htr_O).trans hL2_O
    exact (h1.const_mul_left (∑' x : 𝒳, (G x).ofLp ⬝ᵥ (Sigma *ᵥ (G x).ofLp))⁻¹).congr_left
      fun m ↦ by field_simp [hTr_ne]
  have hev := (Asymptotics.isLittleO_iff.mp (hg_slow.trans_isBigO hg_O))
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨m, hm1, hm2⟩ := (eventually_ge_atTop 1 |>.and hev).exists
  have hm_pos : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)] at hm2
  have : 0 < ((m : ℕ) : ℝ)⁻¹ := inv_pos.mpr hm_pos
  linarith

/-- **Corollary 4.6 (`cor:data-partition1`, entrywise-covariance verbatim inconsistency)**:
entrywise `E[Δ_m Δ_mᵀ] = g(m) Σ + o(g(m))` together with `∑_x G(x)ᵀ Σ G(x) ≠ 0`,
`E[‖Δ_m‖³] = O(m^{-3/2})`, and `m⁻¹ = o(g(m))` is inconsistent (`False`) for any square-summable
gradient `G`. -/
theorem cor_3_1_verbatim_assumptions_inconsistent {d : ℕ} {𝒳 Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (G : 𝒳 → EuclideanSpace ℝ (Fin d)) (hG_sum : Summable fun x : 𝒳 ↦ ‖G x‖ ^ 2)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (g : ℕ → ℝ) (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hL3 : ∀ᶠ m in atTop, MemLp (Δ m) 3 Q)
    (hL3_O : (fun m : ℕ ↦ ∫ ω, ‖Δ m ω‖ ^ 3 ∂Q) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-(3 / 2 : ℝ)))
    (hcov : ∀ i j, (fun m ↦ paramErrCovMatrix (Δ m) Q i j - g m * Sigma i j) =o[atTop] g)
    (hTr_ne : (∑' x : 𝒳, (G x).ofLp ⬝ᵥ (Sigma *ᵥ (G x).ofLp)) ≠ 0)
    (hg_slow : (fun m : ℕ ↦ (m : ℝ)⁻¹) =o[atTop] g) : False := by
  have hG_ij (i j : Fin d) : Summable fun x : 𝒳 ↦ (G x).ofLp i * (G x).ofLp j :=
    hG_sum.of_norm_bounded fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (PiLp.norm_apply_le (G x) i) (PiLp.norm_apply_le (G x) j)
        (abs_nonneg _) (norm_nonneg _)
  have hexp (A : Matrix (Fin d) (Fin d) ℝ) :
      (∑' x : 𝒳, (G x).ofLp ⬝ᵥ (A *ᵥ (G x).ofLp)) =
        ∑ i : Fin d, ∑ j : Fin d, (∑' x : 𝒳, (G x).ofLp i * (G x).ofLp j) * A i j := by
    have hpt (x : 𝒳) : (G x).ofLp ⬝ᵥ (A *ᵥ (G x).ofLp) =
        ∑ i : Fin d, ∑ j : Fin d, ((G x).ofLp i * (G x).ofLp j) * A i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [tsum_congr hpt]
    rw [Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ (hG_ij i j).mul_right (A i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Summable.tsum_finsetSum fun j _ ↦ (hG_ij i j).mul_right (A i j)]
    exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_right
  have hdiff_o : (fun m : ℕ ↦
      (∑' x : 𝒳, (G x).ofLp ⬝ᵥ (paramErrCovMatrix (Δ m) Q *ᵥ (G x).ofLp)) -
        g m * ∑' x : 𝒳, (G x).ofLp ⬝ᵥ (Sigma *ᵥ (G x).ofLp)) =o[atTop] g := by
    have heq : (fun m : ℕ ↦
        (∑' x : 𝒳, (G x).ofLp ⬝ᵥ (paramErrCovMatrix (Δ m) Q *ᵥ (G x).ofLp)) -
          g m * ∑' x : 𝒳, (G x).ofLp ⬝ᵥ (Sigma *ᵥ (G x).ofLp)) = fun m ↦
        ∑ i : Fin d, ∑ j : Fin d, (∑' x : 𝒳, (G x).ofLp i * (G x).ofLp j) *
          (paramErrCovMatrix (Δ m) Q i j - g m * Sigma i j) := by
      ext m; rw [hexp, hexp, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact (Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin d))) fun i _ ↦
      Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin d))) fun j _ ↦
        (hcov i j).const_mul_left (∑' x : 𝒳, (G x).ofLp i * (G x).ofLp j)).congr_left
          fun _ ↦ by simp [Finset.sum_apply]
  have htrace : (fun m : ℕ ↦ ∑' x : 𝒳, (G x).ofLp ⬝ᵥ (paramErrCovMatrix (Δ m) Q *ᵥ (G x).ofLp))
      ~[atTop] fun m : ℕ ↦ g m * ∑' x : 𝒳, (G x).ofLp ⬝ᵥ (Sigma *ᵥ (G x).ofLp) :=
    Asymptotics.IsLittleO.isEquivalent (hdiff_o.trans_isBigO
      (Asymptotics.isBigO_iff.mpr ⟨|∑' x : 𝒳, (G x).ofLp ⬝ᵥ (Sigma *ᵥ (G x).ofLp)|⁻¹,
        .of_forall fun m ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm |g m|, ← mul_assoc,
            inv_mul_cancel₀ (abs_ne_zero.mpr hTr_ne), one_mul]⟩))
  exact cor_3_1_verbatim_trace_inconsistent G hG_sum Sigma g Δ hL3 hL3_O htrace hTr_ne hg_slow

/-- **Corollary 4.6 (`cor:data-partition1`, repaired)**: replacing the mutually inconsistent
`E[‖Δ_m‖³] = O(m^{-3/2})` with `E[‖Δ_m‖³] = o(g(m))` and `g(m) → 0`, whenever `m⁻¹ = o(g(m))`
and `m n → ∞` with `0 < m n < n`, the plug-in look-ahead estimator satisfies
`asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q = ⊤` while the empirical estimator has
finite asymptotic MSE. -/
theorem cor_3_1_data_partition1_repaired {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    [IsMarkovKernel (P θ_star)] (hUE : IsUniformlyErgodic (P θ_star) π)
    (hinv : (P θ_star).Invariant π) (hA : ConditionA P Θ θ_star k)
    (hB : ConditionB P π Θ θ_star k) (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    (hTr_ne : gradCovTrace P π k θ_star Sigma ≠ 0)
    (hV_pos : 0 < ∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x)
    {Q : Measure Ω} {X : ℕ → Ω → 𝒳} {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → ℝ} {m : ℕ → ℕ} (hX : IsMarkovScheme X π (P θ_star) Q)
    (hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
      g r * Sigma i j) =o[atTop] g)
    (hg_lim : Tendsto g atTop (𝓝 0))
    (hL3_o : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - θ_star‖ ^ 3 ∂Q) =o[atTop] g)
    (hg_slow : (fun r : ℕ ↦ (r : ℝ)⁻¹) =o[atTop] g)
    (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hmn : ∀ᶠ n in atTop, m n < n) (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)))
    (hL3 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 3 Q) :
    asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q = ⊤ ∧
      asymptoticMSE (lookAheadEst (P θ_star) X 0) π Q < ⊤ := by
  have := hX.isProbabilityMeasure
  refine ⟨?_, ?_⟩
  · set c_tr := gradCovTrace P π k θ_star Sigma
    have hc_tr_pos : 0 < c_tr :=
      lt_of_le_of_ne (gradCovTrace_nonneg_of_posSemidef P π k θ_star hSigma) (Ne.symm hTr_ne)
    have hL2_ev : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 2 Q :=
      hL3.mono fun _ h ↦ h.mono_exponent (by norm_num)
    have hg_ne : ∀ᶠ n in atTop, g (m n) ≠ 0 := by
      filter_upwards [(Asymptotics.isLittleO_iff.mp (hg_slow.comp_tendsto hm_top))
        (by norm_num : (0 : ℝ) < 1), hm_pos] with n hn hmp h0
      have hmp' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmp
      dsimp only [Function.comp_apply] at hn
      rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at hn
      exact absurd hn (inv_pos.mpr hmp').ne'
    have htr_o := (tsum_integral_inner_kernelPiGrad_sq_sub_isLittleO_of_cov k hB hSigma hcov
      hg_ne hm_top hTheta hL2_ev).2
    have hg_pos_m : ∀ᶠ n in atTop, 0 < g (m n) := by
      filter_upwards [(Asymptotics.isLittleO_iff.mp htr_o) (by linarith : (0 : ℝ) < c_tr / 2),
        hg_ne] with n hn hgn
      have hnn : 0 ≤ ∑' x : 𝒳,
          ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q :=
        tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hn
      by_contra hle; push Not at hle
      have hneg : 0 < -g (m n) := neg_pos.mpr (lt_of_le_of_ne hle hgn)
      rw [abs_of_neg (lt_of_le_of_ne hle hgn)] at hn
      have h_up := (abs_sub_le_iff.mp hn).1
      change _ - g (m n) * c_tr ≤ c_tr / 2 * -g (m n) at h_up
      nlinarith
    have hmg_top : Tendsto (fun n : ℕ ↦ (m n : ℝ) * g (m n)) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro B
      set ε : ℝ := (max B 1)⁻¹
      have hε : 0 < ε := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right B 1))
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (((Asymptotics.isLittleO_iff.mp (hg_slow.comp_tendsto hm_top)) hε).and
          (hg_pos_m.and hm_pos))
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨h1, hgp, hmp⟩ := hN n hn
      have hmp' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmp
      dsimp only [Function.comp_apply] at h1
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmp'), Real.norm_eq_abs, abs_of_pos hgp] at h1
      have h2 : max B 1 ≤ (m n : ℝ) * g (m n) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one (le_max_right B 1))
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
        have := mul_le_mul_of_nonneg_left hmul hmp'.le
        rwa [mul_left_comm, mul_inv_cancel₀ hmp'.ne', mul_one] at this
      exact (le_max_left B 1).trans h2
    obtain ⟨c_or, _, hlb_both⟩ := mse_lower_bound_of_cov k hUE hinv hA hB hMarkov hSigma
      hTr_ne hV_pos hX hcov hg_lim hg_pos_m hL3_o hm_top hm_pos hmn hTheta hhat_meas hL3
    have hmul_top : Tendsto (fun n : ℕ ↦
        (n : ℝ) * totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        (hmg_top.const_mul_atTop (by linarith : (0 : ℝ) < c_tr / 4))
      filter_upwards [hlb_both, hmn, hg_pos_m] with n hlb hmn' hgp
      have hnn : 0 ≤ (c_or / 2) * ((n : ℝ) / ((n - m n : ℕ) : ℝ)) := by positivity
      have hle_mg : (m n : ℝ) * g (m n) ≤ (n : ℝ) * g (m n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmn'.le) hgp.le
      calc (c_tr / 4) * ((m n : ℝ) * g (m n))
          ≤ (c_tr / 4) * ((n : ℝ) * g (m n)) := mul_le_mul_of_nonneg_left hle_mg (by positivity)
        _ ≤ (n : ℝ) * totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q := by linarith
    rw [asymptoticMSE_def]; exact (ENNReal.tendsto_ofReal_atTop.comp hmul_top).limsup_eq
  · rw [asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme hUE hinv hX 0]; exact ENNReal.ofReal_lt_top

private def cor31WitnessClamp (t : ℝ) : ℝ :=
  min (7 / 8 : ℝ) (max (1 / 8 : ℝ) ((3 / 4 : ℝ) + t))

private lemma cor31WitnessClamp_eq {t : ℝ} (ht : |t| ≤ 1 / 16) :
    cor31WitnessClamp t = 3 / 4 + t := by
  have h1 := abs_le.mp ht
  simp only [cor31WitnessClamp, max_eq_right (by linarith : (1 / 8 : ℝ) ≤ 3 / 4 + t),
    min_eq_right (by linarith : 3 / 4 + t ≤ 7 / 8)]

private def cor31WitnessKernel (θ : EuclideanSpace ℝ (Fin 1)) : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun y ↦
    if y then ENNReal.ofReal (cor31WitnessClamp (θ 0)) • Measure.dirac true +
        ENNReal.ofReal (1 - cor31WitnessClamp (θ 0)) • Measure.dirac false
      else ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac true +
        ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac false

private def cor31WitnessPi : Measure Bool :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac true + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac false

private lemma isMarkovKernel_cor31WitnessKernel (θ : EuclideanSpace ℝ (Fin 1)) :
    IsMarkovKernel (cor31WitnessKernel θ) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  cases y with
  | true =>
    have hlo : 0 ≤ cor31WitnessClamp (θ 0) :=
      le_trans (by norm_num) (le_min (by norm_num) (le_max_left _ _))
    have hhi : 0 ≤ 1 - cor31WitnessClamp (θ 0) := by
      dsimp only [cor31WitnessClamp]; exact sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
    change (ENNReal.ofReal (cor31WitnessClamp (θ 0)) • Measure.dirac true +
      ENNReal.ofReal (1 - cor31WitnessClamp (θ 0)) • Measure.dirac false) Set.univ = 1
    rw [add_apply]; simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add hlo hhi, add_sub_cancel, ENNReal.ofReal_one]
  | false =>
    change (ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac true +
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac false) Set.univ = 1
    rw [add_apply]; simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num

private lemma cor31WitnessKernel_sing (θ : EuclideanSpace ℝ (Fin 1)) (y x : Bool) :
    cor31WitnessKernel θ y {x} = match y, x with
      | true, true => ENNReal.ofReal (cor31WitnessClamp (θ 0))
      | true, false => ENNReal.ofReal (1 - cor31WitnessClamp (θ 0))
      | false, true => ENNReal.ofReal (1 / 4 : ℝ)
      | false, false => ENNReal.ofReal (3 / 4 : ℝ) := by
  cases y <;> cases x <;>
    simp [cor31WitnessKernel, Kernel.ofFunOfCountable, add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma cor31WitnessKernel_real (θ : EuclideanSpace ℝ (Fin 1)) (y x : Bool) :
    lookAheadContrib (cor31WitnessKernel θ) 1 x y = match y, x with
      | true, true => cor31WitnessClamp (θ 0)
      | true, false => 1 - cor31WitnessClamp (θ 0)
      | false, true => 1 / 4
      | false, false => 3 / 4 := by
  have := isMarkovKernel_cor31WitnessKernel θ
  have hlo : (1 / 8 : ℝ) ≤ cor31WitnessClamp (θ 0) := le_min (by norm_num) (le_max_left _ _)
  have hhi : cor31WitnessClamp (θ 0) ≤ 7 / 8 := min_le_left _ _
  rw [lookAheadContrib_def, pow_one, Measure.real, cor31WitnessKernel_sing]
  cases y <;> cases x
  · exact ENNReal.toReal_ofReal (by norm_num)
  · exact ENNReal.toReal_ofReal (by norm_num)
  · exact ENNReal.toReal_ofReal (by linarith)
  · exact ENNReal.toReal_ofReal (by linarith)

/-- Non-vacuity witness showing that all hypotheses of `cor_3_1_data_partition1_repaired` are
jointly inhabited on a genuine 2-state parametric Markov chain (`𝒳 = Bool`, `d = 1`, `k = 1`,
`g(m) = (m + 1)^{-1/2}`, `m n = n / 2`). -/
theorem cor_3_1_repaired_nonvacuous_witness :
    ∃ (P : EuclideanSpace ℝ (Fin 1) → Kernel Bool Bool) (π : Measure Bool)
      (_ : IsProbabilityMeasure π) (Θ : Set (EuclideanSpace ℝ (Fin 1)))
      (θ_star : EuclideanSpace ℝ (Fin 1)) (_ : IsMarkovKernel (P θ_star))
      (Sigma : Matrix (Fin 1) (Fin 1) ℝ) (Q : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → Bool)
      (thetaHat : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1)) (g : ℕ → ℝ) (m : ℕ → ℕ),
      IsUniformlyErgodic (P θ_star) π ∧ (P θ_star).Invariant π ∧
      ConditionA P Θ θ_star 1 ∧ ConditionB P π Θ θ_star 1 ∧
      (∀ θ ∈ Θ, IsMarkovKernel (P θ)) ∧ Sigma.PosSemidef ∧
      gradCovTrace P π 1 θ_star Sigma ≠ 0 ∧
      0 < ∑' x : Bool, asymptoticVarPt (P θ_star) π 1 x ∧
      IsMarkovScheme X π (P θ_star) Q ∧
      (∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
        g r * Sigma i j) =o[atTop] g) ∧
      Tendsto g atTop (𝓝 0) ∧
      (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - θ_star‖ ^ 3 ∂Q) =o[atTop] g ∧
      (fun r : ℕ ↦ (r : ℝ)⁻¹) =o[atTop] g ∧
      Tendsto m atTop atTop ∧ (∀ᶠ n in atTop, 0 < m n) ∧ (∀ᶠ n in atTop, m n < n) ∧
      (∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ) ∧
      (∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
        (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n))) ∧
      (∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 3 Q) := by
  classical
  let P := cor31WitnessKernel; let π := cor31WitnessPi
  have hpi_prob : IsProbabilityMeasure π := ⟨by
    rw [show π = cor31WitnessPi from rfl, cor31WitnessPi, add_apply]
    simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩
  have hP0 := isMarkovKernel_cor31WitnessKernel 0
  have hpi_real (x : Bool) : π.real {x} = 1 / 2 := by
    cases x <;> simp [π, cor31WitnessPi, Measure.real, add_apply, _root_.smul_apply, smul_eq_mul]
  have hθ0 : cor31WitnessClamp ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 3 / 4 := by
    rw [PiLp.zero_apply]
    exact (cor31WitnessClamp_eq (by norm_num : |(0 : ℝ)| ≤ 1 / 16)).trans (by norm_num)
  have hinv : (P 0).Invariant π := by
    rw [Kernel.Invariant, Measure.ext_iff_singleton]; intro x
    have hr : ((P 0 ^ 1 : Kernel Bool Bool) ∘ₘ π).real {x} = π.real {x} := by
      rw [bind_pow_real_singleton, tsum_fintype, Fintype.sum_bool]
      simp only [hpi_real, P, cor31WitnessKernel_real, hθ0]; cases x <;> norm_num
    rw [pow_one] at hr
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hr
  have hUE : IsUniformlyErgodic (P 0) π := by
    have hD : IsDoeblinMinorized (P 0 ^ 1) (1 / 2 : ℝ) π := by
      refine isDoeblinMinorized_iff.mpr ⟨by norm_num, inferInstance, fun y B hB ↦ ?_⟩
      rw [pow_one]
      have hsum_eq (μ : Measure Bool) [IsFiniteMeasure μ] :
          μ B = ∑ x ∈ Finset.univ, if x ∈ B then μ {x} else 0 := by
        conv_lhs => rw [← Measure.sum_smul_dirac μ]
        rw [Measure.sum_apply _ hB, tsum_fintype]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ B <;> simp [Measure.dirac_apply' _ hB, hx]
      rw [hsum_eq π, hsum_eq (P 0 y), Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x ∈ B
      · simp only [hx, ↓reduceIte]
        have hpx : π {x} = ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top π _)]
          change ENNReal.ofReal (π.real {x}) = _
          rw [hpi_real x]
        dsimp only [P]
        rw [cor31WitnessKernel_sing, hpx, ← ENNReal.ofReal_mul (by norm_num)]
        cases y <;> cases x <;> simp only [hθ0] <;> exact ENNReal.ofReal_le_ofReal (by norm_num)
      · simp [hx]
    exact isUniformlyErgodic_of_isDoeblinMinorized hD (by norm_num) (by norm_num) hinv
  have hAB : ConditionA P (Metric.closedBall 0 (1 / 32 : ℝ)) 0 1 ∧
      ConditionB P π (Metric.closedBall 0 (1 / 32 : ℝ)) 0 1 := by
    have hC2 (y x : Bool) : ContDiffOn ℝ 2 (fun θ ↦ (P θ y).real {x})
        (Metric.ball 0 (1 / 16 : ℝ)) := by
      have hcoord : ContDiffOn ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0)
          (Metric.ball 0 (1 / 16 : ℝ)) :=
        (EuclideanSpace.proj (0 : Fin 1) :
          StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).contDiff.contDiffOn
      have hcongr : Set.EqOn (fun θ ↦ (P θ y).real {x})
          (match y, x with
           | true, true => fun θ ↦ (3 / 4 : ℝ) + θ 0 | true, false => fun θ ↦ (1 / 4 : ℝ) - θ 0
           | false, true => fun _ ↦ (1 / 4 : ℝ) | false, false => fun _ ↦ (3 / 4 : ℝ))
          (Metric.ball 0 (1 / 16 : ℝ)) := fun θ hθ ↦ by
        have := isMarkovKernel_cor31WitnessKernel θ
        have hlt : |θ 0| ≤ 1 / 16 := (PiLp.norm_apply_le θ 0).trans (by
          simpa [Metric.mem_ball, dist_zero_right] using hθ : ‖θ‖ < 1 / 16).le
        have hr : ((P θ) y).real {x} = lookAheadContrib (P θ) 1 x y := by
          rw [lookAheadContrib_def, pow_one]
        dsimp only; rw [hr]; dsimp only [P]
        rw [cor31WitnessKernel_real, cor31WitnessClamp_eq hlt]
        cases y <;> cases x <;> ring
      refine ContDiffOn.congr ?_ hcongr
      cases y <;> cases x <;> first | exact contDiffOn_const | exact contDiffOn_const.sub hcoord |
        exact contDiffOn_const.add hcoord
    exact prop_3_1_regularity_finite (convex_closedBall 0 (1 / 32))
      (isCompact_closedBall 0 (1 / 32))
      (Metric.mem_closedBall_self (by norm_num)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 32 : ℝ) < 1 / 16))
      (fun θ _ ↦ isMarkovKernel_cor31WitnessKernel θ) hC2 1
  have hgrad (x : Bool) : kernelPiGrad P π 1 0 x =
      (if x then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • EuclideanSpace.single (0 : Fin 1) 1 := by
    let c : ℝ := if x then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) (c • EuclideanSpace.single 0 1)
    have hL (θ : EuclideanSpace ℝ (Fin 1)) : L θ = c * θ 0 := by
      simp [L, EuclideanSpace.inner_single_left]
    have hfn : (fun θ ↦ ((P θ ^ 1 : Kernel Bool Bool) ∘ₘ π).real {x}) =ᶠ[𝓝 0]
        fun θ ↦ (1 / 2 : ℝ) + L θ := by
      filter_upwards [Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 16)] with θ hθ
      have := isMarkovKernel_cor31WitnessKernel θ
      have hlt : |θ 0| ≤ 1 / 16 := (PiLp.norm_apply_le θ 0).trans (by
        simpa [Metric.mem_ball, dist_zero_right] using hθ : ‖θ‖ < 1 / 16).le
      rw [bind_pow_real_singleton, tsum_fintype, Fintype.sum_bool]
      simp only [hpi_real, P, cor31WitnessKernel_real, cor31WitnessClamp_eq hlt, hL θ, c]
      cases x <;> simp <;> ring
    have hfd : HasGradientAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) + L θ)
        (c • EuclideanSpace.single (0 : Fin 1) 1) 0 :=
      hasGradientAt_iff_hasFDerivAt.mpr
        (((hasFDerivAt_const (1 / 2 : ℝ) 0).add L.hasFDerivAt).congr_fderiv
          (by rw [zero_add]))
    rw [kernelPiGrad_def]; exact (hfd.congr_of_eventuallyEq hfn).gradient
  let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 32 : ℝ)
  let Sigma : Matrix (Fin 1) (Fin 1) ℝ := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let g : ℕ → ℝ := fun r ↦ ((r + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
  let m : ℕ → ℕ := fun n ↦ n / 2
  have hTr_ne : gradCovTrace P π 1 0 Sigma ≠ 0 := by
    rw [gradCovTrace_eq_trace_of_fintype, Matrix.trace]
    simp only [Matrix.diag_apply, Fintype.sum_bool, Matrix.mul_apply, Matrix.transpose_apply,
      kernelPiGradMatrix_def, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Sigma, Matrix.one_apply_eq, mul_one,
      hgrad, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    norm_num
  have hV_pos : 0 < ∑' x : Bool, asymptoticVarPt (P 0) π 1 x := by
    have hirr : (P 0).IsIrreducible Measure.count := by
      refine ⟨fun A _ hpos y ↦ ?_⟩
      obtain ⟨x, hx⟩ : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hpos
      refine ⟨1, lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hx))⟩
      rw [pow_one]; dsimp only [P]
      rw [cor31WitnessKernel_sing]
      cases y <;> cases x <;> simp only [hθ0] <;> norm_num
    refine lt_of_le_of_ne (tsum_nonneg fun x ↦ asymptoticVarPt_nonneg hUE hinv 1 x) fun h0 ↦ ?_
    have hrow := (rem_3_3_tsum_asymptoticVarPt_eq_zero_iff hUE hinv 1).mp h0.symm
    have h2 : lookAheadContrib (P 0) 1 true true = π.real {true} := by
      rw [lookAheadContrib_def]; exact congrArg (fun μ : Measure Bool ↦ μ.real {true}) (hrow true)
    dsimp only [P] at h2; rw [cor31WitnessKernel_real, hpi_real, hθ0] at h2; norm_num at h2
  let Q : Measure (ℕ → Bool) := markovChainLaw π (P 0)
  let X : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω (i - 1)
  have hX : IsMarkovScheme X π (P 0) Q := by
    rw [isMarkovScheme_iff]
    refine ⟨(Measurable.of_eval fun j ↦ measurable_pi_apply j).aemeasurable, ?_⟩
    have hid : (fun (ω : ℕ → Bool) (j : ℕ) ↦ X (j + 1) ω) = id := by ext ω j; simp [X]
    rw [hid, Measure.map_id]
  let a : ℕ → ℝ := fun r ↦ min (1 / 32 : ℝ) (((r + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))
  let thetaHat : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun r ω ↦
    (a r * (if X 1 ω then (1 : ℝ) else -1)) • EuclideanSpace.single (0 : Fin 1) 1
  have hnorm_hat (r : ℕ) (ω : ℕ → Bool) : ‖thetaHat r ω - 0‖ = a r := by
    have ha_nn : 0 ≤ a r := le_min (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    simp only [thetaHat, sub_zero, norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ha_nn]
    cases X 1 ω <;> simp
  have ht14 : Tendsto (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ha_eq : ∀ᶠ r in atTop, a r = ((r + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
    ((tendsto_order.mp ht14).2 (1 / 32 : ℝ) (by norm_num)).mono fun r hr ↦ min_eq_right hr.le
  have hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - 0) Q i j -
      g r * Sigma i j) =o[atTop] g := by
    intro i j
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ (.of_forall fun _ ↦ rfl)
    filter_upwards [ha_eq] with r hr
    have hpt (ω : ℕ → Bool) : (thetaHat r ω - 0) i * (thetaHat r ω - 0) j = a r ^ 2 := by
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [thetaHat, sub_zero, PiLp.smul_apply, PiLp.single_apply, Fin.isValue, smul_eq_mul]
      by_cases h : X 1 ω <;> simp [h] <;> ring
    rw [paramErrCovMatrix_def, Matrix.of_apply, integral_congr_ae (.of_forall hpt), integral_const,
      probReal_univ, one_smul, hr, Fin.eq_zero i, Fin.eq_zero j]
    simp only [Sigma, Matrix.one_apply_eq, mul_one, g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hg_lim : Tendsto g atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hL3_o : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - 0‖ ^ 3 ∂Q) =o[atTop] g := by
    have h1 : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - 0‖ ^ 3 ∂Q) =ᶠ[atTop]
        fun r : ℕ ↦ g r * ((r + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
      ha_eq.mono fun r hr ↦ by
        simp_rw [hnorm_hat, integral_const, probReal_univ, one_smul, hr, g, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_add (by positivity : (0 : ℝ) < (r + 1 : ℕ))]
        norm_num
    refine ((Asymptotics.isLittleO_iff_tendsto' (.of_forall fun r h ↦ absurd h
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (r + 1 : ℕ)) _).ne')).mpr
      (ht14.congr fun r ↦ by
        dsimp only [g]
        have hgn : ((r + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 :=
          (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (r + 1 : ℕ)) _).ne'
        field_simp [hgn])).congr' h1.symm (.of_forall fun _ ↦ rfl)
  have hg_slow : (fun r : ℕ ↦ (r : ℝ)⁻¹) =o[atTop] g := by
    refine (Asymptotics.isLittleO_iff_tendsto' (.of_forall fun r h ↦ absurd h
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (r + 1 : ℕ)) _).ne')).mpr ?_
    refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun r hr ↦ by positivity)
      (eventually_ge_atTop 1 |>.mono fun r hr ↦ ?_)
      (by simpa only [mul_zero] using hg_lim.const_mul 2)
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hr1 : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      push_cast; linarith
    have hgr_eq : ((r + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = ((r + 1 : ℕ) : ℝ) * g r := by
      dsimp only [g]
      have hmul := Real.rpow_add (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ)) 1 (-(1 / 2 : ℝ))
      rw [Real.rpow_one] at hmul; rw [← hmul]; norm_num
    rw [show (r : ℝ)⁻¹ / g r = (r : ℝ)⁻¹ * ((r + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) by
      dsimp only [g]; rw [Real.rpow_neg (Nat.cast_nonneg _), div_inv_eq_mul], hgr_eq, ← mul_assoc]
    have hle2 : (r : ℝ)⁻¹ * ((r + 1 : ℕ) : ℝ) ≤ 2 := by rw [inv_mul_le_iff₀ hrp]; linarith
    have hnn : 0 ≤ g r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact (mul_le_mul_of_nonneg_right hle2 hnn).trans (by rw [mul_comm])
  have hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    let f : (Fin (m n) → Bool) → EuclideanSpace ℝ (Fin 1) := fun w ↦
      (a (m n) * (if w ⟨0, by dsimp only [m]; omega⟩ then (1 : ℝ) else -1)) •
        EuclideanSpace.single (0 : Fin 1) 1
    rw [show thetaHat (m n) = f ∘ fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω from
      by ext ω j; simp [thetaHat, f]]
    exact (measurable_of_countable f).comp (comap_measurable _)
  have hSigma_psd : Sigma.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨Matrix.isHermitian_one, fun x ↦ by
      simp only [Sigma, Matrix.one_mulVec, dotProduct, star_trivial]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _⟩
  exact ⟨P, π, inferInstance, Θ, 0, inferInstance, Sigma, Q, X, thetaHat, g, m, hUE, hinv,
    hAB.1, hAB.2, fun θ _ ↦ isMarkovKernel_cor31WitnessKernel θ, hSigma_psd, hTr_ne, hV_pos, hX,
    hcov, hg_lim, hL3_o, hg_slow, tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun n hn ↦ by
      dsimp only [m]; omega⟩,
    eventually_ge_atTop 2 |>.mono fun n hn ↦ by dsimp only [m]; omega,
    eventually_ge_atTop 2 |>.mono fun n hn ↦ by dsimp only [m]; omega,
    .of_forall fun n ω ↦ by
      simp only [Θ, Metric.mem_closedBall, dist_zero_right]
      simpa using (hnorm_hat (m n) ω).trans_le (min_le_left _ _),
    hhat_meas,
    .of_forall fun r ↦ MemLp.of_bound
      ((Measurable.aestronglyMeasurable ((measurable_of_countable fun b : Bool ↦
        ((a r * if b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 1))).comp (measurable_pi_apply (0 : ℕ)))).congr
        (.of_forall fun ω ↦ by simp [thetaHat, X]))
      (1 / 32 : ℝ) (.of_forall fun ω ↦ (hnorm_hat r ω).trans_le (min_le_left _ _))⟩

end Corollary3_1

/-! ### 2. Corollary 4.7: Fast-Rate Parameter Estimation (`g(m) = o(m⁻¹)`) -/

section Corollary3_2

/-- **Corollary 4.7 (`cor:data-partition2`)**: when `g(m) = o(m⁻¹)` and the split satisfies
`m = o(n)`, `n = o(g(m)⁻¹)`, and `n = o(m^{3/2})`, the plug-in look-ahead estimator achieves the
exact same asymptotic MSE as the known-kernel look-ahead estimator. -/
theorem cor_3_2_data_partition2 {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    [IsMarkovKernel (P θ_star)] (hUE : IsUniformlyErgodic (P θ_star) π)
    (hinv : (P θ_star).Invariant π) (hA : ConditionA P Θ θ_star k)
    (hB : ConditionB P π Θ θ_star k) (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} {Q : Measure Ω} {X : ℕ → Ω → 𝒳}
    {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {g : ℕ → ℝ} {m : ℕ → ℕ}
    (hX : IsMarkovScheme X π (P θ_star) Q)
    (hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
      g r * Sigma i j) =o[atTop] g)
    (hL3_O : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - θ_star‖ ^ 3 ∂Q) =O[atTop]
      fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ)))
    (hg_fast : g =o[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹)
    (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hmn : ∀ᶠ n in atTop, m n < n)
    (hm_o_n : (fun n : ℕ ↦ (m n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ))
    (hn_o_ginv : (fun n : ℕ ↦ (n : ℝ)) =o[atTop] fun n : ℕ ↦ (g (m n))⁻¹)
    (hn_o_m32 : (fun n : ℕ ↦ (n : ℝ)) =o[atTop] fun n : ℕ ↦ (m n : ℝ) ^ (3 / 2 : ℝ))
    (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)))
    (hL3 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 3 Q) :
    asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q =
        asymptoticMSE (lookAheadEst (P θ_star) X k) π Q ∧
      asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q =
        ENNReal.ofReal (∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x) := by
  have := hX.isProbabilityMeasure
  have hratio_m : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (Asymptotics.isLittleO_iff_tendsto' (eventually_ge_atTop 1 |>.mono fun n hn h0 ↦
      absurd h0 (Nat.cast_ne_zero.mpr (by omega)))).mp hm_o_n
  have hratio_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - m n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv1 : Tendsto (fun n : ℕ ↦ (1 - (m n : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using (by simpa using tendsto_const_nhds.sub hratio_m :
        Tendsto (fun n : ℕ ↦ 1 - (m n : ℝ) / (n : ℝ)) atTop (𝓝 1)).inv₀ one_ne_zero
    refine hinv1.congr' (hmn.and (eventually_ge_atTop 1) |>.mono fun n ⟨hmn', hn1⟩ ↦ ?_)
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    change (1 - (m n : ℝ) / (n : ℝ))⁻¹ = (n : ℝ) / ((n - m n : ℕ) : ℝ)
    rw [Nat.cast_sub hmn'.le]; field_simp [hnp.ne']
  have hsub_top : Tendsto (fun n : ℕ ↦ n - m n) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨N, hN⟩ := eventually_atTop.mp (((tendsto_order.mp hratio_m).2 (1 / 2 : ℝ)
      (by norm_num)).and (eventually_ge_atTop (2 * B + 2)))
    refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨h1, h2⟩ := hN n hn
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hmn_le : (m n : ℝ) ≤ (n : ℝ) / 2 := by have := (div_lt_iff₀ hnp).mp h1; linarith
    have : 2 * m n ≤ n := by exact_mod_cast (by linarith : (2 * m n : ℝ) ≤ n)
    omega
  have hng_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * g (m n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Asymptotics.isLittleO_iff.mp hn_o_ginv) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩; have h1 := hN n hn; rw [Real.dist_eq, sub_zero, abs_mul]
    by_cases hg0 : g (m n) = 0
    · simp [hg0, hε]
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv] at h1
      have hpos : 0 < |g (m n)| := abs_pos.mpr hg0
      linarith [(mul_le_mul_of_nonneg_right h1 hpos.le).trans_eq
        (by rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one])]
  have hg_zero : Tendsto (fun n : ℕ ↦ g (m n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℕ ↦ g r / (r : ℝ)⁻¹ * (r : ℝ)⁻¹) atTop (𝓝 (0 * 0)) :=
      hg_fast.tendsto_div_nhds_zero.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h2
    refine (h2.congr' (eventually_ge_atTop 1 |>.mono fun r (hr : 1 ≤ r) ↦ ?_)).comp hm_top
    exact div_mul_cancel₀ (g r) (inv_pos.mpr (by exact_mod_cast (by omega : 0 < r))).ne'
  have hnm32 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (m n : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) / (m n : ℝ) ^ (3 / 2 : ℝ)‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using ((Asymptotics.isLittleO_iff_tendsto' (hm_pos.mono fun n hmp h0 ↦
        absurd h0 (Real.rpow_pos_of_pos (by exact_mod_cast hmp) _).ne')).mp hn_o_m32).norm
    refine squeeze_zero' (eventually_ge_atTop 1 |>.and hm_pos |>.mono fun n ⟨_, _⟩ ↦ by
      positivity) (eventually_ge_atTop 1 |>.and hm_pos |>.mono fun n ⟨_, hmp⟩ ↦ ?_) hlim
    have hmp' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmp
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_pos (Real.rpow_pos_of_pos hmp' _), Real.rpow_neg hmp'.le]
    exact (div_eq_mul_inv _ _).symm.le
  have horac_lim :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q)
        atTop (𝓝 (∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x)) := by
    have h1 := ((tendsto_mul_totalVariance_of_isMarkovScheme hUE hinv hX k).comp hsub_top).mul
      hratio_sub
    rw [mul_one] at h1
    refine h1.congr' (hmn.mono fun n hmn' ↦ ?_)
    have hN : 0 < n - m n := by omega
    have hNp : (0 : ℝ) < ((n - m n : ℕ) : ℝ) := by exact_mod_cast hN
    dsimp only [Function.comp_apply]
    rw [totalMSE_tailOracleLookAheadEst_eq_lookAheadEst hinv hX,
      totalMSE_lookAheadEst_eq_totalVariance hinv hX k hN]
    field_simp [hNp.ne']
  have hL2 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 2 Q :=
    hL3.mono fun _ h ↦ h.mono_exponent (by norm_num)
  have hL2_O := integral_norm_sq_isBigO_of_cov hL2 hcov
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp (hL2_O.comp_tendsto hm_top)
  have hquad_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q)
      atTop (𝓝 0) := by
    obtain ⟨K_g, hK_g_nn, hK_g⟩ := tsum_integral_inner_kernelPiGrad_sq_le_of_conditionB k hB
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ (K_g * max C₂ 0) * |(n : ℝ) * g (m n)|)
      ?_ (by simpa only [abs_zero, mul_zero] using hng_zero.abs.const_mul (K_g * max C₂ 0))
    filter_upwards [hTheta, hm_top.eventually hL2, hC₂] with n hΘ hl2 hC2n
    obtain ⟨_, htsum_nn, htsum_le⟩ := hK_g hl2 fun ω ↦
      Submodule.subset_span ⟨thetaHat (m n) ω, hΘ ω, rfl⟩
    dsimp only [Function.comp_apply] at hC2n
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hC2n
    have hL2_le : ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q ≤ max C₂ 0 * |g (m n)| :=
      (le_abs_self _).trans (hC2n.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
        (abs_nonneg _)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg htsum_nn,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) * ∑' x : 𝒳,
          ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q
        ≤ (n : ℝ) * (K_g * ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) :=
          mul_le_mul_of_nonneg_left htsum_le (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (K_g * (max C₂ 0 * |g (m n)|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2_le hK_g_nn) (Nat.cast_nonneg n)
      _ = (K_g * max C₂ 0) * ((n : ℝ) * |g (m n)|) := by ring
  have hL3_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q)
      atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hL3_O.comp_tendsto hm_top)
    refine squeeze_zero_norm'
      (a := fun (n : ℕ) ↦ max C 0 * ((n : ℝ) * (m n : ℝ) ^ (-(3 / 2 : ℝ))))
      ?_ (by simpa only [mul_zero] using hnm32.const_mul (max C 0))
    filter_upwards [hC, hm_pos] with n hn hmp
    have hmp' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmp
    have hnn3 : 0 ≤ ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q :=
      integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
    dsimp only [Function.comp_apply] at hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg hnn3]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn3, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hmp' _)] at hn
    calc (n : ℝ) * ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q
        ≤ (n : ℝ) * (max C 0 * (m n : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            (Real.rpow_nonneg hmp'.le _))) (Nat.cast_nonneg n)
      _ = max C 0 * ((n : ℝ) * (m n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
  have hL2_lim : Tendsto (fun n : ℕ ↦ ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ max C₂ 0 * |g (m n)|) ?_
      (by simpa only [abs_zero, mul_zero] using hg_zero.abs.const_mul (max C₂ 0))
    filter_upwards [hC₂] with n hn
    dsimp only [Function.comp_apply] at hn; rw [Real.norm_eq_abs] at hn ⊢
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (abs_nonneg _))
  have hrem_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ((∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q) +
        Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) +
        (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) *
        ((n : ℝ) / ((n - m n : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hL2_lim).mul hratio_sub
    have hsq_lim : Tendsto (fun n : ℕ ↦ (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) *
        ((n : ℝ) / ((n - m n : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using hL2_lim.mul hratio_sub
    have hadd := (hL3_lim.add hsqrt_lim).add hsq_lim
    rw [zero_add, zero_add] at hadd; exact hadd.congr fun (n : ℕ) ↦ by ring
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
    (thm_3_1_mse_expansion k hUE hinv hA hB hMarkov hX hm_pos hmn hTheta hhat_meas
      (hm_top.eventually hL3))
  have hexp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q -
        totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q -
        ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun (n : ℕ) ↦ max C 0 * ((n : ℝ) *
        ((∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q) +
          Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) +
          (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ)))) ?_
      (by simpa only [mul_zero] using hrem_lim.const_mul (max C 0))
    filter_upwards [hC] with n hn
    have hnn : 0 ≤ (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q) +
        Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) +
        (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) := by
      have := integral_nonneg (μ := Q) fun ω ↦
        pow_nonneg (norm_nonneg (thetaHat (m n) ω - θ_star)) 3
      have := integral_nonneg (μ := Q) fun ω ↦ sq_nonneg (‖thetaHat (m n) ω - θ_star‖)
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn] at hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) * |totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q -
          totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q -
          ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q|
        ≤ (n : ℝ) * (max C 0 * _) :=
          mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hnn))
            (Nat.cast_nonneg n)
      _ = max C 0 * ((n : ℝ) * _) := by ring
  have hplug_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q) atTop
      (𝓝 (∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x)) := by
    have hcomb := (hexp_lim.add horac_lim).add hquad_lim
    rw [zero_add, add_zero] at hcomb; exact hcomb.congr fun n ↦ by ring
  have hamse : asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q =
      ENNReal.ofReal (∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x) := by
    rw [asymptoticMSE_def]; exact ((ENNReal.continuous_ofReal.tendsto _).comp hplug_lim).limsup_eq
  exact ⟨hamse.trans (asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme hUE hinv hX k).symm, hamse⟩

end Corollary3_2

/-! ### 3. Corollary 4.8 and Remark 4.9: Parametric Rate (`g(m) ~ m⁻¹`) and Optimal Split -/

section Corollary3_3_And_Remark3_4

/-- Optimal split fraction lies in `(0, 1)` for positive variance ratios. -/
theorem optimalSplitFraction_mem_Ioo {R_k R_θ : ℝ} (hk : 0 < R_k) (hθ : 0 < R_θ) :
    optimalSplitFraction R_k R_θ ∈ Set.Ioo 0 1 := by
  rw [optimalSplitFraction_def, Set.mem_Ioo]
  have hsk := Real.sqrt_pos.mpr hk; have hsθ := Real.sqrt_pos.mpr hθ
  exact ⟨div_pos hsθ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Value of the split objective at the optimal split fraction:
`R_k / (1 - α*) + R_θ / α* = (√R_k + √R_θ)²`. -/
theorem optimalSplitFraction_eval {R_k R_θ : ℝ} (hk : 0 < R_k) (hθ : 0 < R_θ) :
    R_k / (1 - optimalSplitFraction R_k R_θ) + R_θ / optimalSplitFraction R_k R_θ =
      (Real.sqrt R_k + Real.sqrt R_θ) ^ 2 := by
  rw [optimalSplitFraction_def]
  have hsk := Real.sqrt_pos.mpr hk; have hsθ := Real.sqrt_pos.mpr hθ
  have hsum : Real.sqrt R_k + Real.sqrt R_θ ≠ 0 := by linarith
  have h1sub : 1 - Real.sqrt R_θ / (Real.sqrt R_k + Real.sqrt R_θ) =
      Real.sqrt R_k / (Real.sqrt R_k + Real.sqrt R_θ) := by field_simp [hsum]; ring
  have hrk : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hk.le
  have hrθ : Real.sqrt R_θ ^ 2 = R_θ := Real.sq_sqrt hθ.le
  rw [h1sub, div_div_eq_mul_div, div_div_eq_mul_div]; field_simp [hsk.ne', hsθ.ne']; nlinarith

/-- Uniqueness and optimality of `optimalSplitFraction`: for `α ∈ (0, 1)`,
`(√R_k + √R_θ)² ≤ R_k / (1 - α) + R_θ / α`, with equality iff
`α = optimalSplitFraction R_k R_θ`. -/
theorem optimalSplitFraction_unique_min {R_k R_θ α : ℝ} (hk : 0 < R_k) (hθ : 0 < R_θ)
    (hα : α ∈ Set.Ioo 0 1) :
    (Real.sqrt R_k + Real.sqrt R_θ) ^ 2 ≤ R_k / (1 - α) + R_θ / α ∧
      (R_k / (1 - α) + R_θ / α = (Real.sqrt R_k + Real.sqrt R_θ) ^ 2 ↔
        α = optimalSplitFraction R_k R_θ) := by
  have hα0 : 0 < α := hα.1; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hdiff : R_k / (1 - α) + R_θ / α - (Real.sqrt R_k + Real.sqrt R_θ) ^ 2 =
      (α * Real.sqrt R_k - (1 - α) * Real.sqrt R_θ) ^ 2 / (α * (1 - α)) := by
    have hrk : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hk.le
    have hrθ : Real.sqrt R_θ ^ 2 = R_θ := Real.sq_sqrt hθ.le
    field_simp [hα0.ne', h1α.ne']; nlinarith
  have hnn : 0 ≤ (α * Real.sqrt R_k - (1 - α) * Real.sqrt R_θ) ^ 2 / (α * (1 - α)) := by
    positivity
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff]
  have hden : α * (1 - α) ≠ 0 := (mul_pos hα0 h1α).ne'
  simp only [hden, or_false, sq_eq_zero_iff, sub_eq_zero, optimalSplitFraction_def]
  have hsum : Real.sqrt R_k + Real.sqrt R_θ ≠ 0 := by
    have := Real.sqrt_pos.mpr hk; have := Real.sqrt_pos.mpr hθ; linarith
  exact ⟨fun h ↦ by rw [eq_div_iff hsum]; linarith, fun h ↦ by rw [eq_div_iff hsum] at h; linarith⟩

/-- **Remark 4.9 (`rem:additional-knowledge-corollary`, interval characterization)**:
for `0 < R_k`, `0 < R_θ`, and `√R_k + √R_θ < 1`, we have
`0 < ψ⁻ < α* < ψ⁺ < 1` and `R_k / (1 - α) + R_θ / α < 1 ↔ α ∈ (ψ⁻, ψ⁺)`. -/
theorem rem_3_4_splitInterval_iff {R_k R_θ : ℝ} (hk : 0 < R_k) (hθ : 0 < R_θ)
    (hlt : Real.sqrt R_k + Real.sqrt R_θ < 1) :
    0 < splitIntervalLower R_k R_θ ∧
      splitIntervalLower R_k R_θ < optimalSplitFraction R_k R_θ ∧
      optimalSplitFraction R_k R_θ < splitIntervalUpper R_k R_θ ∧
      splitIntervalUpper R_k R_θ < 1 ∧
      ∀ α ∈ Set.Ioo 0 1, R_k / (1 - α) + R_θ / α < 1 ↔
        α ∈ Set.Ioo (splitIntervalLower R_k R_θ) (splitIntervalUpper R_k R_θ) := by
  set b := R_k - R_θ - 1; set Δ := (R_k - R_θ - 1) ^ 2 - 4 * R_θ
  have hsk := Real.sqrt_pos.mpr hk; have hsθ := Real.sqrt_pos.mpr hθ
  have hrk : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hk.le
  have hrθ : Real.sqrt R_θ ^ 2 = R_θ := Real.sq_sqrt hθ.le
  have hsum_sq : (Real.sqrt R_k + Real.sqrt R_θ) ^ 2 < 1 := by nlinarith
  have hΔ_pos : 0 < Δ := by
    have hΔ_eq : Δ = (1 - (Real.sqrt R_k + Real.sqrt R_θ) ^ 2) *
        (1 - (Real.sqrt R_k - Real.sqrt R_θ) ^ 2) := by dsimp only [Δ]; nlinarith
    have hdiff_sq : (Real.sqrt R_k - Real.sqrt R_θ) ^ 2 < 1 := by nlinarith
    rw [hΔ_eq]; exact mul_pos (by linarith) (by linarith)
  have hsΔ_sq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hquad (α : ℝ) : (α - splitIntervalLower R_k R_θ) * (α - splitIntervalUpper R_k R_θ) =
      α ^ 2 + b * α + R_θ := by
    rw [splitIntervalLower_def, splitIntervalUpper_def]
    change (α - (1 - R_k + R_θ - Real.sqrt Δ) / 2) *
      (α - (1 - R_k + R_θ + Real.sqrt Δ) / 2) = _
    rw [show (1 - R_k + R_θ - Real.sqrt Δ) / 2 = (-b - Real.sqrt Δ) / 2 by dsimp only [b]; ring,
      show (1 - R_k + R_θ + Real.sqrt Δ) / 2 = (-b + Real.sqrt Δ) / 2 by dsimp only [b]; ring,
      show (α - (-b - Real.sqrt Δ) / 2) * (α - (-b + Real.sqrt Δ) / 2) =
        α ^ 2 + b * α + (b ^ 2 - Real.sqrt Δ ^ 2) / 4 by ring, hsΔ_sq]
    dsimp only [Δ, b]; ring
  have hprod : splitIntervalLower R_k R_θ * splitIntervalUpper R_k R_θ = R_θ := by
    have := hquad 0; nlinarith
  have hlt_lu : splitIntervalLower R_k R_θ < splitIntervalUpper R_k R_θ := by
    rw [splitIntervalLower_def, splitIntervalUpper_def]
    have := Real.sqrt_pos.mpr hΔ_pos
    change (1 - R_k + R_θ - Real.sqrt Δ) / 2 < (1 - R_k + R_θ + Real.sqrt Δ) / 2; linarith
  have hlo_pos : 0 < splitIntervalLower R_k R_θ := by
    have hnn : 0 ≤ splitIntervalLower R_k R_θ := by
      by_contra hneg; push Not at hneg
      have hsum_lu : 0 < splitIntervalLower R_k R_θ + splitIntervalUpper R_k R_θ := by
        rw [splitIntervalLower_def, splitIntervalUpper_def]; nlinarith
      linarith [mul_neg_of_neg_of_pos hneg (by linarith : 0 < splitIntervalUpper R_k R_θ),
        hprod, hθ]
    exact lt_of_le_of_ne hnn fun h0 ↦ by
      have : splitIntervalLower R_k R_θ * splitIntervalUpper R_k R_θ = 0 := by
        rw [← h0, zero_mul]
      linarith [hprod, hθ]
  have hhi_lt1 : splitIntervalUpper R_k R_θ < 1 := by
    have hprod1 : (1 - splitIntervalLower R_k R_θ) * (1 - splitIntervalUpper R_k R_θ) = R_k := by
      have := hquad 1; dsimp only [b] at this; linarith
    have hRθ_lt1 : R_θ < 1 := by nlinarith
    have hle1 : splitIntervalUpper R_k R_θ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h1lo : 1 - splitIntervalLower R_k R_θ < 0 := by
        by_contra hnn; push Not at hnn
        linarith [mul_nonpos_of_nonneg_of_nonpos hnn (sub_neg.mpr hgt).le]
      have : 1 < splitIntervalLower R_k R_θ * splitIntervalUpper R_k R_θ := by nlinarith
      linarith
    exact lt_of_le_of_ne hle1 fun h1 ↦ by rw [h1, sub_self, mul_zero] at hprod1; linarith [hk]
  have hiff (α : ℝ) (hα : α ∈ Set.Ioo 0 1) :
      R_k / (1 - α) + R_θ / α < 1 ↔
        α ∈ Set.Ioo (splitIntervalLower R_k R_θ) (splitIntervalUpper R_k R_θ) := by
    have hα0 : 0 < α := hα.1; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    have h1 : (R_k / (1 - α) + R_θ / α - 1) * (α * (1 - α)) = α ^ 2 + b * α + R_θ := by
      dsimp only [b]; field_simp [hα0.ne', h1α.ne']; ring
    have hmul : R_k / (1 - α) + R_θ / α < 1 ↔ α ^ 2 + b * α + R_θ < 0 :=
      ⟨fun h ↦ by rw [← h1]; exact mul_neg_of_neg_of_pos (sub_neg.mpr h) (mul_pos hα0 h1α),
        fun h ↦ by
          rw [← h1] at h
          exact sub_neg.mp (lt_of_not_ge fun hge ↦
            not_lt.mpr (mul_nonneg hge (mul_pos hα0 h1α).le) h)⟩
    rw [hmul, ← hquad α, Set.mem_Ioo]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
    rcases mul_neg_iff.mp h with ⟨hgt, hlt'⟩ | ⟨_, _⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  have hopt_in := (hiff _ (optimalSplitFraction_mem_Ioo hk hθ)).mp (by
    rw [optimalSplitFraction_eval hk hθ]; exact hsum_sq)
  exact ⟨hlo_pos, hopt_in.1, hopt_in.2, hhi_lt1, hiff⟩

/-- **Corollary 4.8 (`cor:data-partition3`, proportional-split AMSE formula)**:
when `g(m) ~ m⁻¹` and `m ~ α * n` (`α ∈ (0, 1)`), the plug-in look-ahead estimator satisfies
`asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q =`
`ENNReal.ofReal ((∑' x, σ_k^2(x)) / (1 - α) + gradCovTrace / α)`
and its ratio to `asymptoticMSE (lookAheadEst (P θ_star) X 0) π Q` is
`ENNReal.ofReal (ratioLookAhead / (1 - α) + ratioParam / α)`. -/
theorem cor_3_3_amse_ratio {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    [IsMarkovKernel (P θ_star)] (hUE : IsUniformlyErgodic (P θ_star) π)
    (hinv : (P θ_star).Invariant π) (hA : ConditionA P Θ θ_star k)
    (hB : ConditionB P π Θ θ_star k) (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    (hV0_pos : 0 < ∑' x : 𝒳, asymptoticVarPt (P θ_star) π 0 x)
    {Q : Measure Ω} {X : ℕ → Ω → 𝒳} {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → ℝ} {m : ℕ → ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hX : IsMarkovScheme X π (P θ_star) Q)
    (hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
      g r * Sigma i j) =o[atTop] g)
    (hL3_O : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - θ_star‖ ^ 3 ∂Q) =O[atTop]
      fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ)))
    (hg_param : g ~[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹)
    (hm_equiv : (fun n : ℕ ↦ (m n : ℝ)) ~[atTop] fun n : ℕ ↦ α * (n : ℝ))
    (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)))
    (hL3 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 3 Q) :
    asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q =
        ENNReal.ofReal ((∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x) / (1 - α) +
          gradCovTrace P π k θ_star Sigma / α) ∧
      asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q /
          asymptoticMSE (lookAheadEst (P θ_star) X 0) π Q =
        ENNReal.ofReal (ratioLookAhead (P θ_star) π k / (1 - α) +
          ratioParam P π k θ_star Sigma / α) := by
  have := hX.isProbabilityMeasure
  have hα0 : 0 < α := hα.1; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hm_div : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α) := by
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (eventually_ge_atTop 1 |>.mono fun n hn ↦
      mul_ne_zero hα0.ne' (Nat.cast_ne_zero.mpr (by omega)))).mp hm_equiv
    have h1' : Tendsto (fun n : ℕ ↦ α * ((m n : ℝ) / (α * (n : ℝ)))) atTop (𝓝 α) := by
      simpa only [mul_one, Pi.div_apply] using h1.const_mul α
    refine h1'.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    field_simp [hα0.ne', (by exact_mod_cast hn : (0 : ℝ) < n).ne']
  have hm_pos : ∀ᶠ n in atTop, 0 < m n :=
    ((tendsto_order.mp hm_div).1 (α / 2) (by linarith)).and (eventually_ge_atTop 1) |>.mono
      fun n ⟨h1, hn⟩ ↦ by
        have := (lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h1
        exact_mod_cast (by nlinarith : (0 : ℝ) < (m n : ℝ))
  have hmn : ∀ᶠ n in atTop, m n < n :=
    ((tendsto_order.mp hm_div).2 ((1 + α) / 2) (by linarith)).and (eventually_ge_atTop 1) |>.mono
      fun n ⟨h1, hn⟩ ↦ by
        have := (div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h1
        exact_mod_cast (by nlinarith : (m n : ℝ) < (n : ℝ))
  have h_tendsto_of_div {u : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
      (hdiv : Tendsto (fun n : ℕ ↦ (u n : ℝ) / (n : ℝ)) atTop (𝓝 c)) :
      Tendsto u atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    set N₀ := Nat.ceil (2 * (B : ℝ) / c) + 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (((tendsto_order.mp hdiv).1 (c / 2) (by linarith)).and
      (eventually_ge_atTop N₀))
    refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨h1, h2⟩ := hN n hn
    have hge : 2 * (B : ℝ) ≤ c * (n : ℝ) := (div_le_iff₀ hc).mp ((Nat.le_ceil _).trans
      (by exact_mod_cast (show Nat.ceil (2 * (B : ℝ) / c) ≤ n by dsimp only [N₀] at h2; omega)))
        |>.trans_eq (mul_comm _ _)
    have := (lt_div_iff₀ (by exact_mod_cast (show 0 < n by dsimp only [N₀] at h2; omega) :
      (0 : ℝ) < n)).mp h1
    exact_mod_cast (by linarith : (B : ℝ) ≤ (u n : ℝ))
  have hm_top : Tendsto m atTop atTop := h_tendsto_of_div hα0 hm_div
  have hsub_div : Tendsto (fun n : ℕ ↦ ((n - m n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - α)) := by
    refine (tendsto_const_nhds.sub hm_div).congr'
      (hmn.and (eventually_ge_atTop 1) |>.mono fun n ⟨hmn', hn⟩ ↦ ?_)
    change 1 - (m n : ℝ) / (n : ℝ) = ((n - m n : ℕ) : ℝ) / (n : ℝ)
    rw [Nat.cast_sub hmn'.le]; field_simp [(by exact_mod_cast hn : (0 : ℝ) < n).ne']
  have hsub_top : Tendsto (fun n : ℕ ↦ n - m n) atTop atTop := h_tendsto_of_div h1α hsub_div
  have hratio_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - m n : ℕ) : ℝ)) atTop (𝓝 (1 - α)⁻¹) :=
    (hsub_div.inv₀ h1α.ne').congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ inv_div _ _)
  have hrg_m_one : Tendsto (fun n : ℕ ↦ (m n : ℝ) * g (m n)) atTop (𝓝 1) :=
    (tendsto_nat_mul_eq_one_of_equiv_inv hg_param).comp hm_top
  have hg_ne_m : ∀ᶠ n in atTop, g (m n) ≠ 0 := by
    filter_upwards [(tendsto_order.mp hrg_m_one).1 (1 / 2 : ℝ) (by norm_num)] with n hn h0
    rw [h0, mul_zero] at hn; linarith
  have hng_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * g (m n)) atTop (𝓝 α⁻¹) := by
    have hcomb := hrg_m_one.mul (hm_div.inv₀ hα0.ne')
    rw [one_mul] at hcomb
    refine hcomb.congr' (hm_pos.mono fun n hmp ↦ ?_)
    dsimp only [Function.comp_apply]; rw [inv_div]
    field_simp [(by exact_mod_cast hmp : (0 : ℝ) < m n).ne']
  have hg_zero : Tendsto (fun n : ℕ ↦ g (m n)) atTop (𝓝 0) := by
    have h1 := hng_lim.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    exact h1.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      dsimp only [Function.comp_apply]; field_simp [(by exact_mod_cast hn : (0 : ℝ) < n).ne'])
  have hnm32 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (m n : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    have hprod := (hm_div.inv₀ hα0.ne').mul
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).comp hm_top)
    rw [mul_zero] at hprod
    refine hprod.congr' (hm_pos.mono fun n hmp ↦ ?_)
    have hmp' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmp
    dsimp only [Function.comp_apply]
    rw [inv_div, div_eq_mul_inv, mul_comm (n : ℝ) _, mul_assoc, ← Real.rpow_neg_one (m n : ℝ),
      ← mul_assoc ((m n : ℝ) ^ (-1 : ℝ)) _ _, mul_comm ((m n : ℝ) ^ (-1 : ℝ)) (n : ℝ),
      mul_assoc (n : ℝ) ((m n : ℝ) ^ (-1 : ℝ)) _, ← Real.rpow_add hmp']
    norm_num
  have hamse := amse_plugIn_of_limits k hUE hinv hA hB hMarkov hSigma hX hcov hL3_O hm_top hm_pos
    hmn hsub_top hratio_sub hng_lim hg_zero hg_ne_m hnm32 hTheta hhat_meas hL3
  rw [← div_eq_mul_inv, inv_mul_eq_div] at hamse
  refine ⟨hamse, ?_⟩
  rw [hamse, asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme hUE hinv hX 0,
    ← ENNReal.ofReal_div_of_pos hV0_pos, ratioLookAhead_def, ratioParam_def]
  congr 1; field_simp [hV0_pos.ne', hα0.ne', h1α.ne']

/-- **Corollary 4.8 (`cor:data-partition3`)**: for `g(m) ~ m⁻¹` and optimal split
`m ~ α* * n` where `α* = optimalSplitFraction R_k R_θ`, the plug-in look-ahead estimator
strictly beats `lookAheadEst (P θ_star) X 0` in asymptotic MSE iff `√R_k + √R_θ < 1`. -/
theorem cor_3_3_data_partition3 {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    [IsMarkovKernel (P θ_star)] (hUE : IsUniformlyErgodic (P θ_star) π)
    (hinv : (P θ_star).Invariant π) (hA : ConditionA P Θ θ_star k)
    (hB : ConditionB P π Θ θ_star k) (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    (hTr_ne : gradCovTrace P π k θ_star Sigma ≠ 0)
    (hVk_pos : 0 < ∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x)
    (hV0_pos : 0 < ∑' x : 𝒳, asymptoticVarPt (P θ_star) π 0 x)
    {Q : Measure Ω} {X : ℕ → Ω → 𝒳} {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → ℝ} {m : ℕ → ℕ} (hX : IsMarkovScheme X π (P θ_star) Q)
    (hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
      g r * Sigma i j) =o[atTop] g)
    (hL3_O : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - θ_star‖ ^ 3 ∂Q) =O[atTop]
      fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ)))
    (hg_param : g ~[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹)
    (hm_equiv : (fun n : ℕ ↦ (m n : ℝ)) ~[atTop] fun n : ℕ ↦
      optimalSplitFraction (ratioLookAhead (P θ_star) π k)
        (ratioParam P π k θ_star Sigma) * (n : ℝ))
    (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)))
    (hL3 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 3 Q) :
    asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q <
        asymptoticMSE (lookAheadEst (P θ_star) X 0) π Q ↔
      Real.sqrt (ratioLookAhead (P θ_star) π k) +
        Real.sqrt (ratioParam P π k θ_star Sigma) < 1 := by
  have hRk_pos : 0 < ratioLookAhead (P θ_star) π k := by
    rw [ratioLookAhead_def]; exact div_pos hVk_pos hV0_pos
  have hTr_pos : 0 < gradCovTrace P π k θ_star Sigma :=
    lt_of_le_of_ne (gradCovTrace_nonneg_of_posSemidef P π k θ_star hSigma) (Ne.symm hTr_ne)
  have hRθ_pos : 0 < ratioParam P π k θ_star Sigma := by
    rw [ratioParam_def]; exact div_pos hTr_pos hV0_pos
  have hcor := (cor_3_3_amse_ratio k hUE hinv hA hB hMarkov hSigma hV0_pos
    (optimalSplitFraction_mem_Ioo hRk_pos hRθ_pos) hX hcov hL3_O hg_param hm_equiv hTheta hhat_meas
    hL3).1
  rw [hcor, asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme hUE hinv hX 0,
    ENNReal.ofReal_lt_ofReal_iff hV0_pos]
  have hval : (∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x) /
          (1 - optimalSplitFraction (ratioLookAhead (P θ_star) π k)
            (ratioParam P π k θ_star Sigma)) +
        gradCovTrace P π k θ_star Sigma /
          optimalSplitFraction (ratioLookAhead (P θ_star) π k)
            (ratioParam P π k θ_star Sigma) =
        (Real.sqrt (ratioLookAhead (P θ_star) π k) +
          Real.sqrt (ratioParam P π k θ_star Sigma)) ^ 2 *
          (∑' x : 𝒳, asymptoticVarPt (P θ_star) π 0 x) := by
    rw [← optimalSplitFraction_eval hRk_pos hRθ_pos, ratioLookAhead_def, ratioParam_def]
    field_simp [hV0_pos.ne']
  rw [hval]
  set s := Real.sqrt (ratioLookAhead (P θ_star) π k) + Real.sqrt (ratioParam P π k θ_star Sigma)
  have hs0 : 0 ≤ s := by positivity
  exact ⟨fun h ↦ by have hsq : s ^ 2 < 1 := (mul_lt_iff_lt_one_left hV0_pos).mp h; nlinarith,
    fun h ↦ (mul_lt_iff_lt_one_left hV0_pos).mpr (by nlinarith)⟩

/-- **Remark 4.9 (`rem:additional-knowledge-corollary`, improving split interval)**:
for `g(m) ~ m⁻¹`, `√R_k + √R_θ < 1`, and any proportional split `m ~ α * n` with
`α ∈ (ψ⁻(R_k, R_θ), ψ⁺(R_k, R_θ))`, the plug-in look-ahead estimator strictly improves on the
empirical estimator. -/
theorem rem_3_4_additional_knowledge_improv {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    [IsMarkovKernel (P θ_star)] (hUE : IsUniformlyErgodic (P θ_star) π)
    (hinv : (P θ_star).Invariant π) (hA : ConditionA P Θ θ_star k)
    (hB : ConditionB P π Θ θ_star k) (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    (hTr_ne : gradCovTrace P π k θ_star Sigma ≠ 0)
    (hVk_pos : 0 < ∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x)
    (hV0_pos : 0 < ∑' x : 𝒳, asymptoticVarPt (P θ_star) π 0 x)
    (hlt : Real.sqrt (ratioLookAhead (P θ_star) π k) +
      Real.sqrt (ratioParam P π k θ_star Sigma) < 1)
    {Q : Measure Ω} {X : ℕ → Ω → 𝒳} {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → ℝ} {m : ℕ → ℕ} {α : ℝ}
    (hα_int : α ∈ Set.Ioo
      (splitIntervalLower (ratioLookAhead (P θ_star) π k) (ratioParam P π k θ_star Sigma))
      (splitIntervalUpper (ratioLookAhead (P θ_star) π k) (ratioParam P π k θ_star Sigma)))
    (hX : IsMarkovScheme X π (P θ_star) Q)
    (hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
      g r * Sigma i j) =o[atTop] g)
    (hL3_O : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - θ_star‖ ^ 3 ∂Q) =O[atTop]
      fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ)))
    (hg_param : g ~[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹)
    (hm_equiv : (fun n : ℕ ↦ (m n : ℝ)) ~[atTop] fun n : ℕ ↦ α * (n : ℝ))
    (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)))
    (hL3 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 3 Q) :
    asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q <
      asymptoticMSE (lookAheadEst (P θ_star) X 0) π Q := by
  have hRk_pos : 0 < ratioLookAhead (P θ_star) π k := by
    rw [ratioLookAhead_def]; exact div_pos hVk_pos hV0_pos
  have hTr_pos : 0 < gradCovTrace P π k θ_star Sigma :=
    lt_of_le_of_ne (gradCovTrace_nonneg_of_posSemidef P π k θ_star hSigma) (Ne.symm hTr_ne)
  have hRθ_pos : 0 < ratioParam P π k θ_star Sigma := by
    rw [ratioParam_def]; exact div_pos hTr_pos hV0_pos
  obtain ⟨hlo, _, _, hhi, hiff⟩ := rem_3_4_splitInterval_iff hRk_pos hRθ_pos hlt
  have hα_mem : α ∈ Set.Ioo 0 1 := ⟨hlo.trans hα_int.1, hα_int.2.trans hhi⟩
  have hcor := (cor_3_3_amse_ratio k hUE hinv hA hB hMarkov hSigma hV0_pos hα_mem hX hcov hL3_O
    hg_param hm_equiv hTheta hhat_meas hL3).1
  rw [hcor, asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme hUE hinv hX 0,
    ENNReal.ofReal_lt_ofReal_iff hV0_pos, show (∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x) /
      (1 - α) + gradCovTrace P π k θ_star Sigma / α =
      (ratioLookAhead (P θ_star) π k / (1 - α) + ratioParam P π k θ_star Sigma / α) *
        (∑' x : 𝒳, asymptoticVarPt (P θ_star) π 0 x) by
      rw [ratioLookAhead_def, ratioParam_def]; field_simp [hV0_pos.ne']]
  exact (mul_lt_iff_lt_one_left hV0_pos).mpr ((hiff α hα_mem).mpr hα_int)

/-- **Remark 4.9 (`rem:additional-knowledge-corollary`, converse — non-proportional splits)**:
under `g(m) ~ m⁻¹`, if `m = o(n)` or `n - m = o(n)` (with `m n → ∞` and `0 < m n < n`), then
`asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q = ⊤`. -/
theorem rem_3_4_nonproportional_split_amse_top {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [Countable 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    [IsMarkovKernel (P θ_star)] (hUE : IsUniformlyErgodic (P θ_star) π)
    (hinv : (P θ_star).Invariant π) (hA : ConditionA P Θ θ_star k)
    (hB : ConditionB P π Θ θ_star k) (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    (hTr_ne : gradCovTrace P π k θ_star Sigma ≠ 0)
    (hVk_pos : 0 < ∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x)
    {Q : Measure Ω} {X : ℕ → Ω → 𝒳} {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → ℝ} {m : ℕ → ℕ} (hX : IsMarkovScheme X π (P θ_star) Q)
    (hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
      g r * Sigma i j) =o[atTop] g)
    (hL3_O : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - θ_star‖ ^ 3 ∂Q) =O[atTop]
      fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ)))
    (hg_param : g ~[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹)
    (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hmn : ∀ᶠ n in atTop, m n < n)
    (hnonprop : (fun n : ℕ ↦ (m n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∨
      (fun n : ℕ ↦ ((n - m n : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)))
    (hL3 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 3 Q) :
    asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q = ⊤ := by
  have hrg_one := tendsto_nat_mul_eq_one_of_equiv_inv hg_param
  have hg_pos : ∀ᶠ r in atTop, 0 < g r := by
    filter_upwards [(tendsto_order.mp hrg_one).1 (1 / 2 : ℝ) (by norm_num),
      eventually_ge_atTop 1] with r hr h1
    nlinarith [(by exact_mod_cast h1 : (0 : ℝ) < r)]
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h1 := hrg_one.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [one_mul] at h1
    exact h1.congr' (eventually_ge_atTop 1 |>.mono fun r hr ↦ by
      dsimp only [Function.comp_apply]; field_simp [(by exact_mod_cast hr : (0 : ℝ) < r).ne'])
  have hL3_o : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - θ_star‖ ^ 3 ∂Q) =o[atTop] g := by
    have h1 : (fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ))) =o[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹ := by
      refine (Asymptotics.isLittleO_iff_tendsto' (eventually_ge_atTop 1 |>.mono fun r hr h0 ↦
        absurd h0 (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))))).mpr ?_
      have ht : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      refine ht.congr' (eventually_ge_atTop 1 |>.mono fun r hr ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [div_inv_eq_mul, ← Real.rpow_add_one (by exact_mod_cast hr : (0 : ℝ) < r).ne']; norm_num
    exact (hL3_O.trans_isLittleO h1).trans_isBigO hg_param.isBigO_symm
  obtain ⟨c_or, _, hlb_both⟩ := mse_lower_bound_of_cov k hUE hinv hA hB hMarkov hSigma
    hTr_ne hVk_pos hX hcov hg_lim (hm_top.eventually hg_pos) hL3_o hm_top hm_pos hmn hTheta
    hhat_meas hL3
  have hc_tr_pos : 0 < gradCovTrace P π k θ_star Sigma :=
    lt_of_le_of_ne (gradCovTrace_nonneg_of_posSemidef P π k θ_star hSigma) (Ne.symm hTr_ne)
  have hmul_top : Tendsto (fun n : ℕ ↦
      (n : ℝ) * totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q) atTop atTop := by
    rcases hnonprop with hm_o | hsub_o
    · have hratio_top := tendsto_inv_ratio_of_isLittleO
        (hm_pos.mono fun _ h ↦ by exact_mod_cast h) hm_o
      have hng_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * g (m n)) atTop atTop :=
        (Tendsto.atTop_mul_pos zero_lt_one hratio_top (hrg_one.comp hm_top)).congr'
          (hm_pos.mono fun n hmp ↦ by
            dsimp only [Function.comp_apply]
            field_simp [(by exact_mod_cast hmp : (0 : ℝ) < m n).ne'])
      refine tendsto_atTop_mono' atTop ?_
        (hng_top.const_mul_atTop (by positivity : 0 < gradCovTrace P π k θ_star Sigma / 4))
      filter_upwards [hlb_both] with n hlb
      have hnn : 0 ≤ (c_or / 2) * ((n : ℝ) / ((n - m n : ℕ) : ℝ)) := by positivity
      linarith
    · have hratio_top := tendsto_inv_ratio_of_isLittleO
        (hmn.mono fun n h ↦ by exact_mod_cast (show 0 < n - m n by omega)) hsub_o
      refine tendsto_atTop_mono' atTop ?_
        (hratio_top.const_mul_atTop (by positivity : 0 < c_or / 2))
      filter_upwards [hlb_both, hm_top.eventually hg_pos] with n hlb hgp
      have hnn : 0 ≤ (gradCovTrace P π k θ_star Sigma / 4) * ((n : ℝ) * g (m n)) := by positivity
      linarith
  rw [asymptoticMSE_def]; exact (ENNReal.tendsto_ofReal_atTop.comp hmul_top).limsup_eq

end Corollary3_3_And_Remark3_4

end Papers.arxiv_2610_04069

end
end
