module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00266.TemporalProjected

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Late-Time `T → ∞` Temporal Projected-Ensemble Convergence

Continuation of `TemporalProjected.lean` for `arXiv:2601.00266v3` (`main_v8.tex`, Sec. III.B.2
Proposition 1 l.519–521 and App. D.2 l.2045–2119; see
`TemporalProjectedWitness.lean` for the joint non-vacuity witness):
1. Normalized Lebesgue time-window probability measure `temporalWindowMeasure T` on `(0, T]`, plus
   asymptotic `T → ∞` convergence of finite-time moments of outcome probabilities and
   proxy-variance Hilbert–Schmidt norms to their random-phase values under the `(2k)`-th
   no-resonance condition.
2. Main `T → ∞` `limsup` bounds, eventual trace-distance concentration, and Markov probability
   bounds for `projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k` around
   `generalizedScroogeMoment`.

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): Sec. III.B.2
(Proposition 1, lines 519–521) and App. D.2 (lines 2045–2119).

## Formalization Notes
Repairs App. D.2 (`main_v8.tex` l.2070–2085) by retaining the Hilbert–Schmidt proxy variance
term (see `Errata.lean` and `TemporalProjected.lean`).
-/

public section
noncomputable section

open MeasureTheory Metric Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### 1. Temporal window measure and entrywise moment convergence -/

section TemporalWindow
variable {dA dB : Type*}

/-- Normalized uniform Lebesgue probability measure `(T⁻¹) • volume|_{Ioc 0 T}` on `(0, T]`. -/
def temporalWindowMeasure (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal T)⁻¹ • (volume.restrict (Set.Ioc 0 T))

/-- Definitional expansion of `temporalWindowMeasure`. -/
theorem temporalWindowMeasure_def (T : ℝ) :
    temporalWindowMeasure T = (ENNReal.ofReal T)⁻¹ • (volume.restrict (Set.Ioc 0 T)) := by rfl

/-- For `0 < T`, `temporalWindowMeasure T` is a probability measure. -/
theorem isProbabilityMeasure_temporalWindowMeasure {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (temporalWindowMeasure T) := by
  rw [temporalWindowMeasure_def]
  constructor
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top

/-- Integration against `temporalWindowMeasure T` equals `T⁻¹ • ∫ t in 0..T, f t`. -/
theorem temporalWindowMeasure_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) (f : ℝ → E) :
    ∫ t, f t ∂temporalWindowMeasure T = T⁻¹ • ∫ t in (0 : ℝ)..T, f t := by
  rw [temporalWindowMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hT.le, intervalIntegral.integral_of_le hT.le]

/-- Measure of `A : Set ℝ` under `temporalWindowMeasure T` in terms of `volume (A ∩ Ioc 0 T)`. -/
theorem temporalWindowMeasure_apply_toReal {T : ℝ} (hT : 0 < T) (A : Set ℝ) :
    (temporalWindowMeasure T A).toReal = T⁻¹ * (volume (A ∩ Set.Ioc 0 T)).toReal := by
  rw [temporalWindowMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ioc, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hT.le]

private lemma norm_entry_le_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (K L : n) : ‖X K L‖ ≤ traceNorm X := by
  have htr : (X * Matrix.single L K (1 : ℂ)).trace = X K L := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hop : opNorm (Matrix.single L K (1 : ℂ)) ≤ 1 := by
    refine (opNorm_le_hsNorm _).trans_eq <| (sq_eq_sq₀ (hsNorm_nonneg _) zero_le_one).mp ?_
    rw [hsNorm_sq_eq_sum]
    simp only [Matrix.single_apply, ite_and]
    rw [Finset.sum_eq_single K (fun _ _ h ↦ by simp [h.symm]) (by simp),
      Finset.sum_eq_single L (fun _ _ h ↦ by simp [h.symm]) (by simp)]
    simp
  calc ‖X K L‖ = ‖(X * Matrix.single L K (1 : ℂ)).trace‖ := by rw [htr]
    _ ≤ traceNorm X * opNorm (Matrix.single L K (1 : ℂ)) :=
        norm_trace_mul_le_traceNorm_mul_opNorm X (Matrix.single L K (1 : ℂ))
    _ ≤ traceNorm X * 1 := mul_le_mul_of_nonneg_left hop (traceNorm_nonneg X)
    _ = traceNorm X := mul_one _

private lemma tendsto_unitary_temporal_entry {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) {E : d → ℝ} {l : ℕ} (hNR : HasNoResonanceCondition E l)
    (ψ₀ : d → ℂ) (K L : Fin l → d) :
    Tendsto (fun T : ℝ ↦ ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
        (tensorPower l (pureStateProjector (U.1.mulVec (timeEvolvedVec E ψ₀ t)))) K L)
      atTop
      (𝓝 (ensembleMoment (phaseTorusMeasure d)
        (fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)) l K L)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun T ↦ ?_)
    (tendsto_traceNorm_unitary_temporalMoment_sub_randomPhaseMoment U hNR ψ₀)
  convert norm_entry_le_traceNorm _ K L
  simp only [Matrix.sub_apply, Matrix.of_apply]

/-- Under the `l`-th no-resonance condition, the `T`-window average of `projOutcomeProb (Ψ t) z ^ l`
converges as `T → ∞` to the corresponding random-phase `l`-th moment. -/
theorem tendsto_temporal_projOutcomeProb_pow [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] (U : Matrix.unitaryGroup (dA × dB) ℂ) {E : dA × dB → ℝ} {l : ℕ}
    (hNR : HasNoResonanceCondition E l) (ψ₀ : dA × dB → ℂ) (z : dB) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          projOutcomeProb (U.1.mulVec (timeEvolvedVec E ψ₀ t)) z ^ l)
      atTop
      (𝓝 (∫ θ, projOutcomeProb (U.1.mulVec (randomPhaseVec ψ₀ θ)) z ^ l
        ∂phaseTorusMeasure (dA × dB))) := by
  let μRP := phaseTorusMeasure (dA × dB)
  let Ψt := fun t ↦ U.1.mulVec (timeEvolvedVec E ψ₀ t)
  let Ψθ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
  have hpt (ψ : dA × dB → ℂ) : ((projOutcomeProb ψ z ^ l : ℝ) : ℂ) =
      ∑ I : Fin l → dA,
        (tensorPower l (pureStateProjector ψ)) (fun r ↦ (I r, z)) (fun r ↦ (I r, z)) := by
    rw [Complex.ofReal_pow, projOutcomeProb_def, Complex.ofReal_sum, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [tensorPower_apply]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [pureStateProjector_apply, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
  have hint_t (I : Fin l → dA) (T : ℝ) : IntervalIntegrable (fun t : ℝ ↦
      (tensorPower l (pureStateProjector (Ψt t))) (fun r ↦ (I r, z)) (fun r ↦ (I r, z)))
      volume 0 T := by
    have hcont : Continuous (fun t : ℝ ↦
        (tensorPower l (pureStateProjector (Ψt t))) (fun r ↦ (I r, z)) (fun r ↦ (I r, z))) := by
      simp_rw [tensorPower_apply, pureStateProjector_apply]
      exact continuous_finsetProd _ fun r _ ↦ (timeEvolved_coord_continuous U E ψ₀ (I r, z)).mul
        (continuous_star.comp (timeEvolved_coord_continuous U E ψ₀ (I r, z)))
    exact hcont.intervalIntegrable 0 T
  have hint_θ (I : Fin l → dA) : Integrable (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦
      (tensorPower l (pureStateProjector (Ψθ θ))) (fun r ↦ (I r, z)) (fun r ↦ (I r, z))) μRP := by
    have hcont : Continuous (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦
        (tensorPower l (pureStateProjector (Ψθ θ)))
          (fun r ↦ (I r, z)) (fun r ↦ (I r, z))) := by
      simp_rw [tensorPower_apply, pureStateProjector_apply]
      exact continuous_finsetProd _ fun r _ ↦ (randomPhase_coord_continuous U ψ₀ (I r, z)).mul
        (continuous_star.comp (randomPhase_coord_continuous U ψ₀ (I r, z)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC : Tendsto (fun T : ℝ ↦ ((T⁻¹ * ∫ t in (0 : ℝ)..T, projOutcomeProb (Ψt t) z ^ l : ℝ) :
      ℂ)) atTop (𝓝 (((∫ θ, projOutcomeProb (Ψθ θ) z ^ l ∂μRP : ℝ) : ℂ))) := by
    have hLHS (T : ℝ) : ((T⁻¹ * ∫ t in (0 : ℝ)..T, projOutcomeProb (Ψt t) z ^ l : ℝ) : ℂ) =
        ∑ I : Fin l → dA, ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
          (tensorPower l (pureStateProjector (Ψt t))) (fun r ↦ (I r, z)) (fun r ↦ (I r, z)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv, ← intervalIntegral.integral_ofReal]
      simp_rw [hpt, intervalIntegral.integral_finsetSum fun I _ ↦ hint_t I T, Finset.mul_sum]
    have hRHS : ((∫ θ, projOutcomeProb (Ψθ θ) z ^ l ∂μRP : ℝ) : ℂ) =
        ∑ I : Fin l → dA, ensembleMoment μRP Ψθ l (fun r ↦ (I r, z)) (fun r ↦ (I r, z)) := by
      rw [← integral_complex_ofReal]
      simp_rw [hpt, integral_finsetSum Finset.univ fun I _ ↦ hint_θ I, ensembleMoment_apply]
    simp_rw [hLHS, hRHS]
    exact tendsto_finsetSum Finset.univ fun I _ ↦
      tendsto_unitary_temporal_entry U hNR ψ₀ (fun r ↦ (I r, z)) (fun r ↦ (I r, z))
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.continuousAt.tendsto).comp hC

private lemma hsNorm_sq_sub_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Y S : Matrix n n ℂ} (hY : Y.IsHermitian) (hS : S.IsHermitian) :
    hsNorm (Y - S) ^ 2 = (Y * Y).trace.re - 2 * (Y * S).trace.re + (S * S).trace.re := by
  rw [hsNorm_sq_of_isHermitian (hY.sub hS), Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm S Y,
    Complex.sub_re, Complex.sub_re, Complex.sub_re]
  ring

private lemma trace_unnormalizedProjectedMoment_mul_self [Fintype dA] [Fintype dB]
    (q : dB → ℝ) (ψ : dA × dB → ℂ) (k : ℕ) :
    (unnormalizedProjectedMoment q ψ k * unnormalizedProjectedMoment q ψ k).trace =
      ∑ z : dB, ∑ z' : dB, ∑ I : Fin k → dA, ∑ J : Fin k → dA,
        ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
          (tensorPower (2 * k) (pureStateProjector ψ))
            (fun t ↦ (finSumFinEquiv.trans (finCongr (two_mul k).symm)).symm t |>.elim
              (fun r ↦ (I r, z)) (fun r ↦ (J r, z')))
            (fun t ↦ (finSumFinEquiv.trans (finCongr (two_mul k).symm)).symm t |>.elim
              (fun r ↦ (I r, z')) (fun r ↦ (J r, z))) := by
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) := finSumFinEquiv.trans (finCongr (two_mul k).symm)
  rw [unnormalizedProjectedMoment_def, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ by
    congr 1
    rw [tensorPower_apply, tensorPower_apply, tensorPower_apply, ← Equiv.prod_comp e]
    simp only [e, Equiv.symm_apply_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← Finset.prod_mul_distrib, condBlockProjector_apply, pureStateProjector_apply]
    exact Finset.prod_congr rfl fun r _ ↦ by ring

private lemma trace_unnormalizedProjectedMoment_mul_const [Fintype dA] [Fintype dB]
    (q : dB → ℝ) (ψ : dA × dB → ℂ) (k : ℕ) (S : Matrix (Fin k → dA) (Fin k → dA) ℂ) :
    (unnormalizedProjectedMoment q ψ k * S).trace =
      ∑ z : dB, ∑ I : Fin k → dA, ∑ J : Fin k → dA,
        ((q z : ℂ) ^ (1 - (k : ℤ)) * S J I) *
          (tensorPower k (pureStateProjector ψ)) (fun r ↦ (I r, z)) (fun r ↦ (J r, z)) := by
  rw [unnormalizedProjectedMoment_def, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [tensorPower_apply, tensorPower_apply]
  simp only [condBlockProjector_apply, pureStateProjector_apply]; ring

private lemma cont_tensorPower {X : Type*} [TopologicalSpace X] {l : ℕ}
    (fψ : X → dA × dB → ℂ) (hc : ∀ p, Continuous fun x ↦ fψ x p) (K L : Fin l → dA × dB) :
    Continuous fun x ↦ (tensorPower l (pureStateProjector (fψ x))) K L := by
  simp_rw [tensorPower_apply, pureStateProjector_apply]
  exact continuous_finsetProd _ fun r _ ↦ (hc (K r)).mul (continuous_star.comp (hc (L r)))

/-- Under the `(2k)`-th no-resonance condition, the `T`-window average of the squared proxy
Hilbert–Schmidt distance `hsNorm (unnormalizedProjectedMoment q (Ψ t) k - S) ^ 2` converges as
`T → ∞` to its random-phase expectation. -/
theorem tendsto_temporal_hsNorm_sq_proxy_sub [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] (U : Matrix.unitaryGroup (dA × dB) ℂ) {E : dA × dB → ℝ} {k : ℕ}
    (hNR : HasNoResonanceCondition E (2 * k)) (ψ₀ : dA × dB → ℂ) (q : dB → ℝ)
    {S : Matrix (Fin k → dA) (Fin k → dA) ℂ} (hS : S.IsHermitian) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          hsNorm (unnormalizedProjectedMoment q (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k - S) ^ 2)
      atTop
      (𝓝 (∫ θ,
        hsNorm (unnormalizedProjectedMoment q (U.1.mulVec (randomPhaseVec ψ₀ θ)) k - S) ^ 2
        ∂phaseTorusMeasure (dA × dB))) := by
  let μRP := phaseTorusMeasure (dA × dB)
  let Ψt := fun t ↦ U.1.mulVec (timeEvolvedVec E ψ₀ t)
  let Ψθ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) := finSumFinEquiv.trans (finCongr (two_mul k).symm)
  let K2 (z z' : dB) (I J : Fin k → dA) : Fin (2 * k) → dA × dB :=
    fun t ↦ (e.symm t).elim (fun r ↦ (I r, z)) (fun r ↦ (J r, z'))
  let L2 (z z' : dB) (I J : Fin k → dA) : Fin (2 * k) → dA × dB :=
    fun t ↦ (e.symm t).elim (fun r ↦ (I r, z')) (fun r ↦ (J r, z))
  have hNRk : HasNoResonanceCondition E k := hNR.of_le (by omega)
  have hcont_t (p) := timeEvolved_coord_continuous U E ψ₀ p
  have hcont_θ (p) := randomPhase_coord_continuous U ψ₀ p
  have hct {l : ℕ} := cont_tensorPower (dA := dA) (dB := dB) (l := l) Ψt hcont_t
  have hcθ {l : ℕ} := cont_tensorPower (dA := dA) (dB := dB) (l := l) Ψθ hcont_θ
  have htr_self (ψ : dA × dB → ℂ) :
      (unnormalizedProjectedMoment q ψ k * unnormalizedProjectedMoment q ψ k).trace =
      ∑ z : dB, ∑ z' : dB, ∑ I : Fin k → dA, ∑ J : Fin k → dA,
        ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
          (tensorPower (2 * k) (pureStateProjector ψ)) (K2 z z' I J) (L2 z z' I J) :=
    trace_unnormalizedProjectedMoment_mul_self q ψ k
  have hYY_t (T : ℝ) : ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
      (unnormalizedProjectedMoment q (Ψt t) k * unnormalizedProjectedMoment q (Ψt t) k).trace =
      ∑ z : dB, ∑ z' : dB, ∑ I : Fin k → dA, ∑ J : Fin k → dA,
        ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
          (((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
            (tensorPower (2 * k) (pureStateProjector (Ψt t))) (K2 z z' I J) (L2 z z' I J)) := by
    simp_rw [htr_self]
    have hcz (z : dB) : Continuous fun t : ℝ ↦
        ∑ z' : dB, ∑ I : Fin k → dA, ∑ J : Fin k → dA,
          ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
            (tensorPower (2 * k) (pureStateProjector (Ψt t))) (K2 z z' I J) (L2 z z' I J) :=
      continuous_finsetSum _ fun z' _ ↦ continuous_finsetSum _ fun I _ ↦
        continuous_finsetSum _ fun J _ ↦
          continuous_const.mul (hct (K2 z z' I J) (L2 z z' I J))
    have hcz' (z z' : dB) : Continuous fun t : ℝ ↦
        ∑ I : Fin k → dA, ∑ J : Fin k → dA,
          ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
            (tensorPower (2 * k) (pureStateProjector (Ψt t))) (K2 z z' I J) (L2 z z' I J) :=
      continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
        continuous_const.mul (hct (K2 z z' I J) (L2 z z' I J))
    have hcI (z z' : dB) (I : Fin k → dA) : Continuous fun t : ℝ ↦
        ∑ J : Fin k → dA,
          ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
            (tensorPower (2 * k) (pureStateProjector (Ψt t))) (K2 z z' I J) (L2 z z' I J) :=
      continuous_finsetSum _ fun J _ ↦
        continuous_const.mul (hct (K2 z z' I J) (L2 z z' I J))
    have hcJ (z z' : dB) (I J : Fin k → dA) : Continuous fun t : ℝ ↦
        ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
          (tensorPower (2 * k) (pureStateProjector (Ψt t))) (K2 z z' I J) (L2 z z' I J) :=
      continuous_const.mul (hct (K2 z z' I J) (L2 z z' I J))
    rw [intervalIntegral.integral_finsetSum fun z _ ↦ (hcz z).intervalIntegrable 0 T,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun z' _ ↦ (hcz' z z').intervalIntegrable 0 T,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun I _ ↦ (hcI z z' I).intervalIntegrable 0 T,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun J _ ↦ (hcJ z z' I J).intervalIntegrable 0 T,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  have hYS_t (T : ℝ) : ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
      (unnormalizedProjectedMoment q (Ψt t) k * S).trace =
      ∑ z : dB, ∑ I : Fin k → dA, ∑ J : Fin k → dA,
        ((q z : ℂ) ^ (1 - (k : ℤ)) * S J I) * (((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
          (tensorPower k (pureStateProjector (Ψt t))) (fun r ↦ (I r, z)) (fun r ↦ (J r, z))) := by
    simp_rw [trace_unnormalizedProjectedMoment_mul_const]
    have hcz (z : dB) : Continuous fun t : ℝ ↦
        ∑ I : Fin k → dA, ∑ J : Fin k → dA,
          ((q z : ℂ) ^ (1 - (k : ℤ)) * S J I) *
            (tensorPower k (pureStateProjector (Ψt t))) (fun r ↦ (I r, z)) (fun r ↦ (J r, z)) :=
      continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
        continuous_const.mul (hct _ _)
    have hcI (z : dB) (I : Fin k → dA) : Continuous fun t : ℝ ↦
        ∑ J : Fin k → dA,
          ((q z : ℂ) ^ (1 - (k : ℤ)) * S J I) *
            (tensorPower k (pureStateProjector (Ψt t))) (fun r ↦ (I r, z)) (fun r ↦ (J r, z)) :=
      continuous_finsetSum _ fun J _ ↦ continuous_const.mul (hct _ _)
    have hcJ (z : dB) (I J : Fin k → dA) : Continuous fun t : ℝ ↦
        ((q z : ℂ) ^ (1 - (k : ℤ)) * S J I) *
          (tensorPower k (pureStateProjector (Ψt t))) (fun r ↦ (I r, z)) (fun r ↦ (J r, z)) :=
      continuous_const.mul (hct _ _)
    rw [intervalIntegral.integral_finsetSum fun z _ ↦ (hcz z).intervalIntegrable 0 T,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun I _ ↦ (hcI z I).intervalIntegrable 0 T,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun J _ ↦ (hcJ z I J).intervalIntegrable 0 T,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  have hYY_θ : ∫ θ, (unnormalizedProjectedMoment q (Ψθ θ) k *
        unnormalizedProjectedMoment q (Ψθ θ) k).trace ∂μRP =
      ∑ z : dB, ∑ z' : dB, ∑ I : Fin k → dA, ∑ J : Fin k → dA,
        ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
          ensembleMoment μRP Ψθ (2 * k) (K2 z z' I J) (L2 z z' I J) := by
    simp_rw [htr_self]
    have hi (z z' : dB) (I J : Fin k → dA) : Integrable (fun θ ↦
        ((q z : ℂ) ^ (1 - (k : ℤ)) * (q z' : ℂ) ^ (1 - (k : ℤ))) *
          (tensorPower (2 * k) (pureStateProjector (Ψθ θ))) (K2 z z' I J) (L2 z z' I J)) μRP :=
      (continuous_const.mul (hcθ _ _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum Finset.univ fun z _ ↦
      integrable_finsetSum Finset.univ fun z' _ ↦
        integrable_finsetSum Finset.univ fun I _ ↦
          integrable_finsetSum Finset.univ fun J _ ↦ hi z z' I J]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun z' _ ↦
      integrable_finsetSum Finset.univ fun I _ ↦
        integrable_finsetSum Finset.univ fun J _ ↦ hi z z' I J]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun J _ ↦ hi z z' I J]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun J _ ↦ hi z z' I J]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [integral_const_mul, ensembleMoment_apply]
  have hYS_θ : ∫ θ, (unnormalizedProjectedMoment q (Ψθ θ) k * S).trace ∂μRP =
      ∑ z : dB, ∑ I : Fin k → dA, ∑ J : Fin k → dA,
        ((q z : ℂ) ^ (1 - (k : ℤ)) * S J I) *
          ensembleMoment μRP Ψθ k (fun r ↦ (I r, z)) (fun r ↦ (J r, z)) := by
    simp_rw [trace_unnormalizedProjectedMoment_mul_const]
    have hi (z : dB) (I J : Fin k → dA) : Integrable (fun θ ↦
        ((q z : ℂ) ^ (1 - (k : ℤ)) * S J I) *
          (tensorPower k (pureStateProjector (Ψθ θ))) (fun r ↦ (I r, z)) (fun r ↦ (J r, z)))
        μRP :=
      (continuous_const.mul (hcθ _ _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum Finset.univ fun z _ ↦
      integrable_finsetSum Finset.univ fun I _ ↦
        integrable_finsetSum Finset.univ fun J _ ↦ hi z I J]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun J _ ↦ hi z I J]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun J _ ↦ hi z I J]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [integral_const_mul, ensembleMoment_apply]
  have ht_YY : Tendsto (fun T : ℝ ↦ (((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
      (unnormalizedProjectedMoment q (Ψt t) k * unnormalizedProjectedMoment q (Ψt t) k).trace).re)
      atTop (𝓝 ((∫ θ, (unnormalizedProjectedMoment q (Ψθ θ) k *
        unnormalizedProjectedMoment q (Ψθ θ) k).trace ∂μRP).re)) := by
    simp_rw [hYY_t, hYY_θ]
    refine (Complex.continuous_re.continuousAt.tendsto).comp <|
      tendsto_finsetSum Finset.univ fun z _ ↦ tendsto_finsetSum Finset.univ fun z' _ ↦
        tendsto_finsetSum Finset.univ fun I _ ↦ tendsto_finsetSum Finset.univ fun J _ ↦
          (tendsto_unitary_temporal_entry U hNR ψ₀ (K2 z z' I J) (L2 z z' I J)).const_mul _
  have ht_YS : Tendsto (fun T : ℝ ↦ (((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
      (unnormalizedProjectedMoment q (Ψt t) k * S).trace).re)
      atTop (𝓝 ((∫ θ, (unnormalizedProjectedMoment q (Ψθ θ) k * S).trace ∂μRP).re)) := by
    simp_rw [hYS_t, hYS_θ]
    refine (Complex.continuous_re.continuousAt.tendsto).comp <|
      tendsto_finsetSum Finset.univ fun z _ ↦ tendsto_finsetSum Finset.univ fun I _ ↦
        tendsto_finsetSum Finset.univ fun J _ ↦
          (tendsto_unitary_temporal_entry U hNRk ψ₀
            (fun r ↦ (I r, z)) (fun r ↦ (J r, z))).const_mul _
  have hLHS_fun : ∀ᶠ T : ℝ in atTop,
      T⁻¹ * ∫ t in (0 : ℝ)..T, hsNorm (unnormalizedProjectedMoment q (Ψt t) k - S) ^ 2 =
      (((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
          (unnormalizedProjectedMoment q (Ψt t) k *
            unnormalizedProjectedMoment q (Ψt t) k).trace).re -
        2 * (((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
          (unnormalizedProjectedMoment q (Ψt t) k * S).trace).re +
        (S * S).trace.re := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hc1 : IntervalIntegrable (fun t : ℝ ↦
        (unnormalizedProjectedMoment q (Ψt t) k *
          unnormalizedProjectedMoment q (Ψt t) k).trace.re) volume 0 T := by
      have hm : Continuous fun t ↦ (unnormalizedProjectedMoment q (Ψt t) k *
          unnormalizedProjectedMoment q (Ψt t) k).trace.re := by
        simp_rw [htr_self]
        exact Complex.continuous_re.comp <| continuous_finsetSum _ fun z _ ↦
          continuous_finsetSum _ fun z' _ ↦ continuous_finsetSum _ fun I _ ↦
            continuous_finsetSum _ fun J _ ↦
              continuous_const.mul (hct (K2 z z' I J) (L2 z z' I J))
      exact hm.intervalIntegrable 0 T
    have hc2 : IntervalIntegrable (fun t : ℝ ↦
        (unnormalizedProjectedMoment q (Ψt t) k * S).trace.re) volume 0 T := by
      have hm : Continuous fun t ↦ (unnormalizedProjectedMoment q (Ψt t) k * S).trace.re := by
        simp_rw [trace_unnormalizedProjectedMoment_mul_const]
        exact Complex.continuous_re.comp <| continuous_finsetSum _ fun z _ ↦
          continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
            continuous_const.mul (hct _ _)
      exact hm.intervalIntegrable 0 T
    have hre1 : (((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T, (unnormalizedProjectedMoment q (Ψt t) k *
        unnormalizedProjectedMoment q (Ψt t) k).trace).re =
        T⁻¹ * ∫ t in (0 : ℝ)..T, (unnormalizedProjectedMoment q (Ψt t) k *
          unnormalizedProjectedMoment q (Ψt t) k).trace.re := by
      have hci : IntervalIntegrable (fun t : ℝ ↦ (unnormalizedProjectedMoment q (Ψt t) k *
          unnormalizedProjectedMoment q (Ψt t) k).trace) volume 0 T := by
        simp_rw [htr_self]
        exact (continuous_finsetSum _ fun z _ ↦ continuous_finsetSum _ fun z' _ ↦
          continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
            continuous_const.mul
              (hct (K2 z z' I J) (L2 z z' I J))).intervalIntegrable
          0 T
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hci]
      rfl
    have hre2 : (((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
        (unnormalizedProjectedMoment q (Ψt t) k * S).trace).re =
        T⁻¹ * ∫ t in (0 : ℝ)..T, (unnormalizedProjectedMoment q (Ψt t) k * S).trace.re := by
      have hci : IntervalIntegrable (fun t : ℝ ↦
          (unnormalizedProjectedMoment q (Ψt t) k * S).trace) volume 0 T := by
        simp_rw [trace_unnormalizedProjectedMoment_mul_const]
        exact (continuous_finsetSum _ fun z _ ↦ continuous_finsetSum _ fun I _ ↦
          continuous_finsetSum _ fun J _ ↦
            continuous_const.mul (hct _ _)).intervalIntegrable 0 T
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hci]
      rfl
    simp_rw [hsNorm_sq_sub_of_isHermitian (isHermitian_unnormalizedProjectedMoment q (Ψt _) k) hS]
    rw [intervalIntegral.integral_add (hc1.sub (hc2.const_mul 2)) intervalIntegrable_const,
      intervalIntegral.integral_sub hc1 (hc2.const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add, mul_sub,
      ← mul_assoc (T⁻¹) T, inv_mul_cancel₀ hT.ne', one_mul, hre1, hre2]
    ring
  have hRHS_eq : ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) k - S) ^ 2 ∂μRP =
      (∫ θ, (unnormalizedProjectedMoment q (Ψθ θ) k *
          unnormalizedProjectedMoment q (Ψθ θ) k).trace ∂μRP).re -
        2 * (∫ θ, (unnormalizedProjectedMoment q (Ψθ θ) k * S).trace ∂μRP).re +
        (S * S).trace.re := by
    have hc1 : Integrable (fun θ ↦ (unnormalizedProjectedMoment q (Ψθ θ) k *
        unnormalizedProjectedMoment q (Ψθ θ) k).trace) μRP := by
      simp_rw [htr_self]
      exact (continuous_finsetSum _ fun z _ ↦ continuous_finsetSum _ fun z' _ ↦
        continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
          continuous_const.mul
            (hcθ (K2 z z' I J) (L2 z z' I J))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hc2 : Integrable (fun θ ↦ (unnormalizedProjectedMoment q (Ψθ θ) k * S).trace) μRP := by
      simp_rw [trace_unnormalizedProjectedMoment_mul_const]
      exact (continuous_finsetSum _ fun z _ ↦ continuous_finsetSum _ fun I _ ↦
        continuous_finsetSum _ fun J _ ↦
          continuous_const.mul (hcθ _ _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre1 : (∫ θ, (unnormalizedProjectedMoment q (Ψθ θ) k *
        unnormalizedProjectedMoment q (Ψθ θ) k).trace ∂μRP).re =
        ∫ θ, (unnormalizedProjectedMoment q (Ψθ θ) k *
          unnormalizedProjectedMoment q (Ψθ θ) k).trace.re ∂μRP := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hc1]; rfl
    have hre2 : (∫ θ, (unnormalizedProjectedMoment q (Ψθ θ) k * S).trace ∂μRP).re =
        ∫ θ, (unnormalizedProjectedMoment q (Ψθ θ) k * S).trace.re ∂μRP := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hc2]; rfl
    have hc1_re : Integrable (fun θ ↦ (unnormalizedProjectedMoment q (Ψθ θ) k *
        unnormalizedProjectedMoment q (Ψθ θ) k).trace.re) μRP := by
      simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hc1
    have hc2_re : Integrable (fun θ ↦
        (unnormalizedProjectedMoment q (Ψθ θ) k * S).trace.re) μRP := by
      simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hc2
    simp_rw [hsNorm_sq_sub_of_isHermitian (isHermitian_unnormalizedProjectedMoment q (Ψθ _) k) hS]
    rw [integral_sub_add_real hc1_re (hc2_re.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hre1, hre2]
  rw [hRHS_eq]
  exact Tendsto.congr' (hLHS_fun.mono fun _ h ↦ h.symm)
    (((ht_YY.sub (ht_YS.const_mul 2)).add tendsto_const_nhds))

end TemporalWindow

/-! ### 2. Late-time `T → ∞` convergence to `generalizedScroogeMoment` -/

section TemporalConvergence
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- Repaired App. D.2 random-phase projected-ensemble trace-norm upper bound. -/
def randomPhaseProjectedBound (U : Matrix.unitaryGroup (dA × dB) ℂ) (ψ₀ : dA × dB → ℂ)
    (k : ℕ) : ℝ :=
  let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
  let Ψθ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
  2 * Real.sqrt 2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) +
    Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
      ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) k -
        generalizedScroogeMoment σDiag k) ^ 2 ∂phaseTorusMeasure (dA × dB))

/-- Definitional expansion of `randomPhaseProjectedBound`. -/
theorem randomPhaseProjectedBound_def (U : Matrix.unitaryGroup (dA × dB) ℂ) (ψ₀ : dA × dB → ℂ)
    (k : ℕ) :
    randomPhaseProjectedBound U ψ₀ k =
      let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
      let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
      let Ψθ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
      2 * Real.sqrt 2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) +
        Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
          ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) k -
            generalizedScroogeMoment σDiag k) ^ 2 ∂phaseTorusMeasure (dA × dB)) := by
  rfl

private lemma traceNorm_projectedMoment_timeEvolved_le_one
    (U : Matrix.unitaryGroup (dA × dB) ℂ) (E : dA × dB → ℝ) {ψ₀ : dA × dB → ℂ}
    (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    traceNorm (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k) ≤ 1 := by
  rw [traceNorm_of_posSemidef (posSemidef_projectedMoment _ k), projectedMoment_def,
    Matrix.trace_sum, Complex.re_sum]
  have htm (zB : dB) : ((((projOutcomeProb (U.1.mulVec (timeEvolvedVec E ψ₀ t)) zB : ℂ) ^
      (1 - (k : ℤ))) •
      tensorPower k (condBlockProjector (U.1.mulVec (timeEvolvedVec E ψ₀ t)) zB)).trace).re =
      projOutcomeProb (U.1.mulVec (timeEvolvedVec E ψ₀ t)) zB := by
    rw [Matrix.trace_smul, trace_tensorPower, trace_condBlockProjector, smul_eq_mul,
      ← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rcases eq_or_ne (projOutcomeProb (U.1.mulVec (timeEvolvedVec E ψ₀ t)) zB) 0 with h0 | hne
    · rw [h0, zero_pow (by omega), mul_zero]
    · rw [← zpow_natCast, ← zpow_add₀ hne, show 1 - (k : ℤ) + (k : ℤ) = 1 by omega, zpow_one]
  rw [Finset.sum_congr rfl fun zB _ ↦ htm zB, sum_projOutcomeProb]
  exact (norm_sq_unitary_timeEvolved U E hψ₀ t).le

private lemma temporal_traceNorm_isBoundedUnder
    (U : Matrix.unitaryGroup (dA × dB) ℂ) (E : dA × dB → ℝ) {ψ₀ : dA × dB → ℂ}
    (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k)
    (M : Matrix (Fin k → dA) (Fin k → dA) ℂ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
      traceNorm (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k - M)) := by
  refine Filter.isBoundedUnder_of_eventually_le (a := 1 + traceNorm M) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have : IsProbabilityMeasure (temporalWindowMeasure T) :=
    isProbabilityMeasure_temporalWindowMeasure hT
  have hint := integrable_traceNorm_projected_sub_const (μ := temporalWindowMeasure T) M hk
    (norm_sq_unitary_timeEvolved U E hψ₀)
    fun p ↦ (timeEvolved_coord_continuous U E ψ₀ p).measurable
  have hpt (t : ℝ) : traceNorm (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k - M) ≤
      1 + traceNorm M := by
    have htri := traceNorm_sub_le (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k) 0 M
    simp only [sub_zero, zero_sub, traceNorm_neg] at htri
    linarith [traceNorm_projectedMoment_timeEvolved_le_one U E hψ₀ hk t]
  have hle := integral_mono hint (integrable_const _) hpt
  rw [integral_const, probReal_univ, one_smul, temporalWindowMeasure_integral_eq hT,
    smul_eq_mul] at hle
  exact hle

/-- **Repaired late-time temporal projected-ensemble trace-norm bound (`arXiv:2601.00266v3`,
Sec. III.B.2 `prop:scrooge_from_temporal` and App. D.2).** Under the `(2k)`-th no-resonance
condition, the `limsup_{T → ∞}` of the time-averaged trace norm between `projectedMoment` and
`generalizedScroogeMoment` is bounded by the random-phase App. D.2 bound. -/
theorem temporal_projected_limsup_le (U : Matrix.unitaryGroup (dA × dB) ℂ) {E : dA × dB → ℝ}
    {ψ₀ : dA × dB → ℂ} (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k)
    (hNR : HasNoResonanceCondition E (2 * k))
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 *
      hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) ≤ 1) :
    let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
    let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
    let μRP := phaseTorusMeasure (dA × dB)
    let Ψθ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
    let Ψt := fun t ↦ U.1.mulVec (timeEvolvedVec E ψ₀ t)
    Filter.limsup (fun T : ℝ ↦
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          traceNorm (projectedMoment (Ψt t) k - generalizedScroogeMoment σDiag k))
      atTop ≤
      2 * Real.sqrt 2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) +
      Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
        ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) k -
          generalizedScroogeMoment σDiag k) ^ 2 ∂μRP) := by
  let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
  let μRP := phaseTorusMeasure (dA × dB)
  let Ψθ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
  let Ψt := fun t ↦ U.1.mulVec (timeEvolvedVec E ψ₀ t)
  let S := generalizedScroogeMoment σDiag k
  have hσ_psd : σDiag.PosSemidef := (posSemidef_diagonalEnsemble ψ₀).mul_mul_conjTranspose_same U.1
  have hq_nn (z : dB) : 0 ≤ q z := (partialTraceLeft_diag_nonneg hσ_psd z).1
  have hS : S.IsHermitian := isHermitian_generalizedScroogeMoment hσ_psd k
  let F : ℝ → ℝ := fun T ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, traceNorm (projectedMoment (Ψt t) k - S)
  let G : ℝ → ℝ := fun T ↦
    (∑ zB ∈ Finset.univ.filter (fun z ↦ 0 < q z),
      Real.sqrt (T⁻¹ * ∫ t in (0 : ℝ)..T, projOutcomeProb (Ψt t) zB ^ 2) *
        Real.sqrt (1 - 2 / q zB ^ (k - 1) *
            (T⁻¹ * ∫ t in (0 : ℝ)..T, projOutcomeProb (Ψt t) zB ^ (k - 1)) +
          1 / q zB ^ (2 * k - 2) *
            (T⁻¹ * ∫ t in (0 : ℝ)..T, projOutcomeProb (Ψt t) zB ^ (2 * k - 2)))) +
    Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
      (T⁻¹ * ∫ t in (0 : ℝ)..T, hsNorm (unnormalizedProjectedMoment q (Ψt t) k - S) ^ 2))
  let G_RP : ℝ :=
    (∑ zB ∈ Finset.univ.filter (fun z ↦ 0 < q z),
      Real.sqrt (∫ θ, projOutcomeProb (Ψθ θ) zB ^ 2 ∂μRP) *
        Real.sqrt (1 - 2 / q zB ^ (k - 1) * (∫ θ, projOutcomeProb (Ψθ θ) zB ^ (k - 1) ∂μRP) +
          1 / q zB ^ (2 * k - 2) * (∫ θ, projOutcomeProb (Ψθ θ) zB ^ (2 * k - 2) ∂μRP))) +
    Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
      ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) k - S) ^ 2 ∂μRP)
  have hFG : ∀ᶠ T : ℝ in atTop, F T ≤ G T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have : IsProbabilityMeasure (temporalWindowMeasure T) :=
      isProbabilityMeasure_temporalWindowMeasure hT
    have hzero (z : dB) (hz0 : q z = 0) :
        ∀ᵐ t ∂temporalWindowMeasure T, projOutcomeProb (Ψt t) z = 0 :=
      Filter.Eventually.of_forall fun t ↦
        projOutcomeProb_timeEvolved_eq_zero_of_partialTraceLeft_re_eq_zero U.1 E hz0 t
    have hbd := integral_traceNorm_sub_generalizedScrooge_le (μ := temporalWindowMeasure T)
      σDiag hq_nn hk hzero (norm_sq_unitary_timeEvolved U E hψ₀)
      fun p ↦ (timeEvolved_coord_continuous U E ψ₀ p).measurable
    simpa only [F, G, S, temporalWindowMeasure_integral_eq hT, smul_eq_mul] using hbd
  have hG_tend : Tendsto G atTop (𝓝 G_RP) := by
    have ht2 := fun zB : dB ↦
      tendsto_temporal_projOutcomeProb_pow (l := 2) U (hNR.of_le (by omega)) ψ₀ zB
    have htk1 := fun zB : dB ↦
      tendsto_temporal_projOutcomeProb_pow (l := k - 1) U
        (hNR.of_le (by omega : k - 1 ≤ 2 * k)) ψ₀ zB
    have ht2k2 := fun zB : dB ↦
      tendsto_temporal_projOutcomeProb_pow (l := 2 * k - 2) U
        (hNR.of_le (by omega : 2 * k - 2 ≤ 2 * k)) ψ₀ zB
    have hths := tendsto_temporal_hsNorm_sq_proxy_sub U hNR ψ₀ q hS
    refine Tendsto.add (tendsto_finsetSum (Finset.univ.filter (fun z ↦ 0 < q z)) fun zB _ ↦ ?_) ?_
    · refine ((ht2 zB).sqrt).mul ?_
      refine Tendsto.sqrt ?_
      exact (((tendsto_const_nhds.sub ((htk1 zB).const_mul _)).add
        ((ht2k2 zB).const_mul _)))
    · exact (hths.const_mul _).sqrt
  have hF_cob : Filter.IsCoboundedUnder (· ≤ ·) atTop F :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop <|
      (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
        mul_nonneg (inv_nonneg.mpr hT.le)
          (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ traceNorm_nonneg _)
  have hlim_le : Filter.limsup F atTop ≤ G_RP := by
    calc Filter.limsup F atTop ≤ Filter.limsup G atTop :=
          Filter.limsup_le_limsup hFG hF_cob hG_tend.isBoundedUnder_le
      _ = G_RP := hG_tend.limsup_eq
  exact hlim_le.trans (add_le_add (randomPhase_proxy_moment_sum_le U hψ₀ hk hsmall) le_rfl)

/-- Trace-distance `limsup` corollary of `temporal_projected_limsup_le`. -/
theorem temporal_projected_traceDist_limsup_le (U : Matrix.unitaryGroup (dA × dB) ℂ)
    {E : dA × dB → ℝ} {ψ₀ : dA × dB → ℂ} (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ}
    (hk : 1 ≤ k) (hNR : HasNoResonanceCondition E (2 * k))
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 *
      hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) ≤ 1) :
    Filter.limsup (fun T : ℝ ↦
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          traceDist (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k)
            (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k))
      atTop ≤ (1 / 2 : ℝ) * randomPhaseProjectedBound U ψ₀ k := by
  let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  have hfun (T : ℝ) : T⁻¹ * ∫ t in (0 : ℝ)..T,
      traceDist (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k)
        (generalizedScroogeMoment σDiag k) =
      (1 / 2 : ℝ) * (T⁻¹ * ∫ t in (0 : ℝ)..T,
        traceNorm (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k -
          generalizedScroogeMoment σDiag k)) := by
    simp_rw [traceDist_def, intervalIntegral.integral_const_mul]; ring
  dsimp only [σDiag] at hfun
  simp_rw [hfun]
  have h_bd := temporal_traceNorm_isBoundedUnder U E hψ₀ hk (generalizedScroogeMoment σDiag k)
  have h_cob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
      traceNorm (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k -
        generalizedScroogeMoment σDiag k)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop <|
      (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
        mul_nonneg (inv_nonneg.mpr hT.le)
          (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ traceNorm_nonneg _)
  dsimp only [σDiag] at h_bd h_cob
  have hmap := (Monotone.map_limsup_of_continuousAt (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x)
    (fun _ _ h ↦ by linarith) _ (continuous_const_mul (1 / 2 : ℝ)).continuousAt h_bd h_cob).symm
  rw [randomPhaseProjectedBound_def]
  exact hmap.trans_le (mul_le_mul_of_nonneg_left
    (temporal_projected_limsup_le U hψ₀ hk hNR hsmall) (by positivity))

/-- Eventual average trace-distance concentration for all sufficiently large times `T` under any
positive slack `η > 0`. -/
theorem eventually_temporal_projected_traceDist_le (U : Matrix.unitaryGroup (dA × dB) ℂ)
    {E : dA × dB → ℝ} {ψ₀ : dA × dB → ℂ} (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ}
    (hk : 1 ≤ k) (hNR : HasNoResonanceCondition E (2 * k))
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 *
      hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop,
      T⁻¹ * ∫ t in (0 : ℝ)..T,
        traceDist (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k)
          (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) ≤
        (1 / 2 : ℝ) * randomPhaseProjectedBound U ψ₀ k + η := by
  have hlim := temporal_projected_traceDist_limsup_le U hψ₀ hk hNR hsmall
  have hlt : Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
      traceDist (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k)
        (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)) atTop <
      _ + η := lt_of_le_of_lt hlim (lt_add_of_pos_right _ hη)
  have hbd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
      traceDist (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k)
        (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)) := by
    refine Filter.isBoundedUnder_of_eventually_le
      (a := 1 + traceNorm (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have : IsProbabilityMeasure (temporalWindowMeasure T) :=
      isProbabilityMeasure_temporalWindowMeasure hT
    have hint := integrable_traceNorm_projected_sub_const (μ := temporalWindowMeasure T)
      (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) hk
      (norm_sq_unitary_timeEvolved U E hψ₀)
      fun p ↦ (timeEvolved_coord_continuous U E ψ₀ p).measurable
    have hpt (t : ℝ) : traceDist (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k)
        (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) ≤
        1 + traceNorm (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) := by
      rw [traceDist_def]
      have htri := traceNorm_sub_le (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k) 0
        (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)
      simp only [sub_zero, zero_sub, traceNorm_neg] at htri
      have htn1 := traceNorm_projectedMoment_timeEvolved_le_one U E hψ₀ hk t
      linarith [traceNorm_nonneg (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)]
    have hle := integral_mono ((hint.const_mul (1 / 2)).congr (Filter.Eventually.of_forall
      fun _ ↦ by rw [traceDist_def])) (integrable_const _) hpt
    rw [integral_const, probReal_univ, one_smul, temporalWindowMeasure_integral_eq hT,
      smul_eq_mul] at hle
    exact hle
  exact (Filter.eventually_lt_of_limsup_lt hlt hbd).mono fun _ h ↦ h.le

/-- Eventual Markov concentration bound for the temporal projected ensemble over `(0, T]`. -/
theorem eventually_temporal_projected_prob_bound (U : Matrix.unitaryGroup (dA × dB) ℂ)
    {E : dA × dB → ℝ} {ψ₀ : dA × dB → ℂ} (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ}
    (hk : 1 ≤ k) (hNR : HasNoResonanceCondition E (2 * k))
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 *
      hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) ≤ 1)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop,
      T⁻¹ * (volume ({t : ℝ | δ < traceDist (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k)
          (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)} ∩
            Set.Ioc 0 T)).toReal ≤
        ((1 / 2 : ℝ) * randomPhaseProjectedBound U ψ₀ k + η) / δ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_temporal_projected_traceDist_le U hψ₀ hk hNR hsmall hη] with T hT havg
  have : IsProbabilityMeasure (temporalWindowMeasure T) :=
    isProbabilityMeasure_temporalWindowMeasure hT
  have hint : Integrable (fun t ↦ traceDist
      (projectedMoment (U.1.mulVec (timeEvolvedVec E ψ₀ t)) k)
      (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k))
      (temporalWindowMeasure T) := by
    simp_rw [traceDist_def]
    exact (integrable_traceNorm_projected_sub_const (μ := temporalWindowMeasure T)
      (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) hk
      (norm_sq_unitary_timeEvolved U E hψ₀)
      fun p ↦ (timeEvolved_coord_continuous U E ψ₀ p).measurable).const_mul (1 / 2)
  have hmk := markov_traceDist_bound hint hδ
  rw [temporalWindowMeasure_apply_toReal hT, temporalWindowMeasure_integral_eq hT,
    smul_eq_mul] at hmk
  exact hmk.trans (div_le_div_of_nonneg_right havg hδ.le)

end TemporalConvergence

end Papers.arxiv_2601_00266
