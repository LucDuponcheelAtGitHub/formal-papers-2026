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

public import Papers.arxiv_2601_00266.TemporalProjectedConvergence

import Papers.arxiv_2601_00266.TemporalProjectedWitnessBounds

/-!
# Non-Vacuous Joint Witness for Late-Time Temporal Projected Convergence

Continuation of `TemporalProjectedConvergence.lean` and `TemporalProjectedWitnessBounds.lean`
providing `temporalProjected_witness` on `(Fin 2 × Fin 1000000) × Fin (10 ^ 16)` at `k = 2` for
`arXiv:2601.00266v3` (`main_v8.tex`, Sec. III.B.2 Proposition 1 l.519–521
and App. D.2 l.2045–2119).
-/

public section
noncomputable section

open MeasureTheory Metric Filter Topology
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-- **Non-vacuous joint witness for late-time temporal projected-ensemble deep thermalization
(`arXiv:2601.00266v3`, `main_v8.tex`, Sec. III.B.2 `prop:scrooge_from_temporal` l.519–521 and
App. D.2 l.2045–2119).**
On `dA = Fin 2 × Fin 1000000`, `dB = Fin (10 ^ 16)`, `k = 2`, `U = 1`, geometric Hamiltonian
`E p = 5⁻¹ ^ idx p`, and non-uniform bipartite state `ψ₀`, all standing and analytic hypotheses
of `temporal_projected_limsup_le`, `temporal_projected_traceDist_limsup_le`,
`eventually_temporal_projected_traceDist_le`, and `eventually_temporal_projected_prob_bound` hold
jointly with non-maximally-mixed reduced blocks (`σ̂_{A|z} ≠ I_{D_A} / D_A`) and nontrivial
bounds (`B_RP < 1 / 4`, average trace distance `< 1 / 8`, Markov tail probability `< 1 / 2`). -/
theorem temporalProjected_witness :
    let dA := Fin 2 × Fin 1000000
    let dB := Fin (10 ^ 16)
    let U : Matrix.unitaryGroup (dA × dB) ℂ := 1
    let idx : dA × dB → ℕ := fun p ↦ (finProdFinEquiv ((finProdFinEquiv p.1), p.2)).1
    let E : dA × dB → ℝ := fun p ↦ ((5 : ℝ)⁻¹) ^ idx p
    let w : dA → ℝ := fun a ↦ if a.1 = 0 then (9 / 20000000 : ℝ) else (11 / 20000000 : ℝ)
    let ψ₀ : dA × dB → ℂ := fun p ↦ (Real.sqrt (w p.1 / (10 ^ 16 : ℝ)) : ℂ)
    let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
    let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
    let μRP := phaseTorusMeasure (dA × dB)
    let Ψθ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
    let Ψt := fun t ↦ U.1.mulVec (timeEvolvedVec E ψ₀ t)
    (∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) ∧
    HasNoResonanceCondition E (2 * 2) ∧
    (∀ z : dB, 0 < q z) ∧
    (∀ z : dB, normalizedCondMixedBlock σDiag z ≠
      ((Fintype.card dA : ℂ)⁻¹) • (1 : Matrix dA dA ℂ)) ∧
    (∀ z : dB, 4 * (2 : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σDiag z) ≤ 1) ∧
    2 * Real.sqrt 2 * (2 : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) +
      Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) 2 : ℝ) *
        ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 -
          generalizedScroogeMoment σDiag 2) ^ 2 ∂μRP) < 1 / 4 ∧
    Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
      traceDist (projectedMoment (Ψt t) 2) (generalizedScroogeMoment σDiag 2)) atTop < 1 / 8 ∧
    (∀ᶠ T : ℝ in atTop, T⁻¹ * ∫ t in (0 : ℝ)..T,
      traceDist (projectedMoment (Ψt t) 2) (generalizedScroogeMoment σDiag 2) ≤ 1 / 4) ∧
    (∀ᶠ T : ℝ in atTop, T⁻¹ * (volume ({t : ℝ | (1 / 2 : ℝ) <
      traceDist (projectedMoment (Ψt t) 2) (generalizedScroogeMoment σDiag 2)} ∩
        Set.Ioc 0 T)).toReal ≤ 1 / 2) := by
  let dA := Fin 2 × Fin 1000000
  let dB := Fin (10 ^ 16)
  let U : Matrix.unitaryGroup (dA × dB) ℂ := 1
  let idx : dA × dB → ℕ := fun p ↦ (finProdFinEquiv ((finProdFinEquiv p.1), p.2)).1
  let E : dA × dB → ℝ := fun p ↦ ((5 : ℝ)⁻¹) ^ idx p
  let w : dA → ℝ := fun a ↦ if a.1 = 0 then (9 / 20000000 : ℝ) else (11 / 20000000 : ℝ)
  let ψ₀ : dA × dB → ℂ := fun p ↦ (Real.sqrt (w p.1 / (10 ^ 16 : ℝ)) : ℂ)
  let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
  let μRP := phaseTorusMeasure (dA × dB)
  let Ψθ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
  let Ψt := fun t ↦ U.1.mulVec (timeEvolvedVec E ψ₀ t)
  have hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1 := witness_psi0_norm_sq
  have hidx : Function.Injective idx := fun a b h ↦ by
    have h1 := finProdFinEquiv.injective (Fin.ext h)
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    simp only [Prod.mk.injEq] at h1 ⊢
    exact ⟨finProdFinEquiv.injective h1.1, h1.2⟩
  have hNR : HasNoResonanceCondition E (2 * 2) :=
    hasNoResonanceCondition_pow_of_lt (b := 5) (by norm_num) hidx
  have hσ_eq : σDiag = diagonalEnsemble ψ₀ := by
    simp only [σDiag, U, OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
  have hpt_eq (z : dB) : σDiag.partialTraceLeft z z = ((10 ^ 16 : ℝ)⁻¹ : ℂ) :=
    hσ_eq ▸ witness_partialTraceLeft_eq z
  have hq_eq (z : dB) : q z = (10 ^ 16 : ℝ)⁻¹ := by
    dsimp only [q]; rw [hpt_eq z, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hq : ∀ z : dB, 0 < q z := fun z ↦ by rw [hq_eq z]; positivity
  let σA : Matrix dA dA ℂ := witnessSigmaA
  have hcb_eq (z : dB) : normalizedCondMixedBlock σDiag z = σA :=
    hσ_eq ▸ witness_normalizedCondMixedBlock_eq z
  have hne_mm (z : dB) : normalizedCondMixedBlock σDiag z ≠
      ((Fintype.card dA : ℂ)⁻¹) • (1 : Matrix dA dA ℂ) := by
    rw [hcb_eq z]; intro heq
    have h0 : (Matrix.diagonal fun a ↦ (w a : ℂ)) (0, 0) (0, 0) =
        (((Fintype.card dA : ℂ)⁻¹) • (1 : Matrix dA dA ℂ)) (0, 0) (0, 0) :=
      congrFun (congrFun heq (0, 0)) (0, 0)
    simp only [Matrix.diagonal_apply_eq, w, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, dA, Fintype.card_prod, Fintype.card_fin] at h0
    norm_num at h0
  have hσA_hs_lt : hsNorm σA < 1 / 1000 := witnessSigmaA_hsNorm_lt
  have hsmall : ∀ z : dB, 4 * (2 : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σDiag z) ≤ 1 :=
    fun z ↦ by rw [hcb_eq z]; linarith only [hσA_hs_lt]
  have hgen : generalizedScroogeMoment σDiag 2 = scroogeMoment σA 2 :=
    hσ_eq ▸ witness_generalizedScroogeMoment_eq
  let S := generalizedScroogeMoment σDiag 2
  have hvar_tot : (Matrix.symSubspaceDim (Fintype.card dA) 2 : ℝ) *
      ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - S) ^ 2 ∂μRP < 1 / 25 :=
    witness_proxy_variance_total q hq_eq S hgen
  have hB_lt : 2 * Real.sqrt 2 * (2 : ℝ) *
      ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) +
      Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) 2 : ℝ) *
        ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - S) ^ 2 ∂μRP) < 1 / 4 := by
    have hsum_q : ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) = hsNorm σA := by
      simp_rw [hq_eq, hcb_eq, Finset.sum_const, Finset.card_univ, dB, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have ht1 : 2 * Real.sqrt 2 * (2 : ℝ) *
        ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) < 1 / 20 := by
      rw [hsum_q]; nlinarith only [hsqrt2_lt, hsNorm_nonneg σA, hσA_hs_lt]
    have ht2 : Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) 2 : ℝ) *
        ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - S) ^ 2 ∂μRP) < 1 / 5 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hvar_tot])
    linarith only [ht1, ht2]
  have hB_bnd : randomPhaseProjectedBound U ψ₀ 2 < 1 / 4 :=
    (randomPhaseProjectedBound_def U ψ₀ 2).symm ▸ hB_lt
  have hlim_lt : Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
      traceDist (projectedMoment (Ψt t) 2) S) atTop < 1 / 8 :=
    (temporal_projected_traceDist_limsup_le U hψ₀ (by omega : 1 ≤ 2) hNR hsmall).trans_lt
      (by linarith only [hB_bnd])
  have hev_avg : ∀ᶠ T : ℝ in atTop, T⁻¹ * ∫ t in (0 : ℝ)..T,
      traceDist (projectedMoment (Ψt t) 2) S ≤ 1 / 4 :=
    (eventually_temporal_projected_traceDist_le U hψ₀ (by omega : 1 ≤ 2) hNR hsmall
      (by norm_num : (0 : ℝ) < 1 / 8)).mono fun T hT ↦ hT.trans (by linarith only [hB_bnd])
  have hev_prob : ∀ᶠ T : ℝ in atTop, T⁻¹ * (volume ({t : ℝ | (1 / 2 : ℝ) <
      traceDist (projectedMoment (Ψt t) 2) S} ∩ Set.Ioc 0 T)).toReal ≤ 1 / 2 :=
    (eventually_temporal_projected_prob_bound U hψ₀ (by omega : 1 ≤ 2) hNR hsmall
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 8)).mono fun T hT ↦
        hT.trans (by linarith only [hB_bnd])
  exact ⟨hψ₀, hNR, hq, hne_mm, hsmall, hB_lt, hlim_lt, hev_avg, hev_prob⟩

end Papers.arxiv_2601_00266
