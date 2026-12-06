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

public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import Papers.arxiv_2601_00266.Defs

import Mathlib.Algebra.QuadraticDiscriminant
import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.ProjectedHaarMoments

/-!
# Emergent Haar `k`-Designs from Bipartite Haar `2k`-Design Generators

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, Sec. III.B Corollary 1 and App. D.1):
transfers the exact Haar projected-ensemble variance and probability moment bounds from
`ProjectedHaarMoments` to any approximate Haar `2k`-design generator with relative error `ε`,
establishing the expected trace-norm, trace-distance, exact-Haar specialization, Markov
high-probability bounds, and a concrete non-degenerate `Fin 12 × Fin 64` witness.

## Main declarations
* `projectedHaar_proxy_hsNorm_sq_le`: proxy Hilbert–Schmidt variance bound for `2k`-designs.
* `projectedHaar_norm_sub_proxy_choose_le`, `projectedHaar_norm_sub_proxy_le`: expected trace-norm
  distance between `projectedMoment` and its uniform-weight proxy.
* `projectedHaar_2kdesign_bound`, `projectedHaar_2kdesign_traceDist_bound`: Corollary 1 / App. D.1
  expected trace-norm and trace-distance bounds.
* `projectedHaar_exact_bound`, `projectedHaar_2kdesign_prob_bound`, `projectedHaar_witness`:
  exact-Haar specialization, Markov tail bound, and `Fin 12 × Fin 64` witness.

## Source correspondence
Corresponds to `main_v8.tex` (`arXiv:2601.00266v3`):
Sec. III.B `cor:2ktokdesign` (`eq:avg_td_2kgenerator_haar`, l.494–500) and App. D.1 (l.1946–2043,
Theorem 8).

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### Emergent local Haar `k`-designs from approximate Haar `2k`-designs -/

section ApproxHaar2kDesign

private lemma nontrivial_euclideanSpace_prod' {dA dB : Type*} [Nonempty dA] [Nonempty dB] :
    Nontrivial (EuclideanSpace ℂ (dA × dB)) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty dA›; obtain ⟨b₀⟩ := ‹Nonempty dB›
  exact ⟨⟨EuclideanSpace.single (a₀, b₀) 1, 0, by simp⟩⟩

private lemma inv_card_zpow_one_sub_of_ge_one' {dB : Type*} [Fintype dB] {k : ℕ} (hk : 1 ≤ k) :
    ((Fintype.card dB : ℝ)⁻¹) ^ (1 - (k : ℤ)) = (Fintype.card dB : ℝ) ^ (k - 1) := by
  rw [show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, inv_zpow, inv_inv,
    zpow_natCast]

private lemma exp_le_and_sub_one_le_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 27 / 16 ∧ Real.exp x - 1 ≤ (11 / 8) * x := by
  have hb := Real.exp_bound' hx0 (by linarith : x ≤ 1) (by decide : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hb
  exact ⟨by nlinarith, by nlinarith⟩

private lemma two_mul_choose_two_le_sq (n : ℕ) : 2 * Nat.choose n 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.mul_div_le (n * (n - 1)) 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

private lemma sq_le_choose_two_mul_two {k : ℕ} (hk : 1 ≤ k) : k ^ 2 ≤ Nat.choose (2 * k) 2 := by
  rw [Nat.choose_two_right, show 2 * k * (2 * k - 1) = k * (2 * k - 1) * 2 by ring,
    Nat.mul_div_cancel _ (by decide), sq]
  exact Nat.mul_le_mul_left k (by omega)

private lemma choose_two_mul_sub_two_le_two_mul_sq (k : ℕ) :
    Nat.choose (2 * k - 2) 2 ≤ 2 * k ^ 2 := by
  have h1 := two_mul_choose_two_le_sq (2 * k - 2)
  have h2 : (2 * k - 2) ^ 2 ≤ 4 * k ^ 2 :=
    (Nat.pow_le_pow_left (Nat.sub_le (2 * k) 2) 2).trans_eq (by ring)
  omega

private lemma nonneg_of_isRelativeOperatorApprox_haarStateMoment {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d] {m : ℕ} {A : Matrix (Fin m → d) (Fin m → d) ℂ} {ε : ℝ}
    (h : IsRelativeOperatorApprox A (Matrix.haarStateMoment d m) ε) : 0 ≤ ε := by
  obtain ⟨h1, h2⟩ := (isRelativeOperatorApprox_iff_posSemidef ..).mp h
  have hsum : (((2 * ε : ℝ) : ℂ) • Matrix.haarStateMoment d m).PosSemidef := by
    convert h1.add h2 using 1; ext I J; simp [Matrix.add_apply, Matrix.sub_apply]; ring
  have htr := (Complex.nonneg_iff.mp hsum.trace_nonneg).1
  rw [Matrix.trace_smul, Matrix.trace_haarStateMoment, smul_eq_mul, mul_one,
    Complex.ofReal_re] at htr
  linarith

private lemma ensembleMoment_uniformSphereMeasure {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (m : ℕ) :
    ensembleMoment (uniformSphereMeasure (EuclideanSpace ℂ d))
      (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ φ.val.ofLp) m = Matrix.haarStateMoment d m := by
  ext I J; rw [ensembleMoment_apply]; exact integral_sphere_tensorPower_apply m I J

private lemma continuous_hsNorm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (hsNorm : Matrix n n ℂ → ℝ) := by
  have heq : (hsNorm : Matrix n n ℂ → ℝ) =
      fun A ↦ Real.sqrt (∑ i : n, ∑ j : n, (star (A j i) * A j i).re) := by
    funext A; rw [← Real.sqrt_sq (hsNorm_nonneg A), hsNorm_sq]
    congr 1; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rw [heq]
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ Complex.continuous_re.comp ?_)
  have hij : Continuous (fun A : Matrix n n ℂ ↦ A j i) :=
    (continuous_apply i).comp (continuous_apply j)
  exact (continuous_star.comp hij).mul hij

private lemma continuous_traceNorm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (traceNorm : Matrix n n ℂ → ℝ) := by
  refine continuous_iff_continuousAt.mpr fun B ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun A ↦ Real.sqrt (Fintype.card n) * hsNorm (A - B)) (fun A ↦ ?_) ?_
  · have h1 := traceNorm_add_le (A - B) B; rw [sub_add_cancel] at h1
    have h2 := traceNorm_add_le (B - A) A; rw [sub_add_cancel, traceNorm_sub_comm] at h2
    rw [Real.norm_eq_abs]
    exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans
      (traceNorm_le_sqrt_card_mul_hsNorm (A - B))
  · have hc : Continuous (fun A : Matrix n n ℂ ↦ Real.sqrt (Fintype.card n) * hsNorm (A - B)) :=
      continuous_const.mul (continuous_hsNorm.comp (continuous_id.sub continuous_const))
    simpa only [sub_self, hsNorm_zero, mul_zero] using hc.tendsto B

private lemma aestronglyMeasurable_matrix_of_entries {Ω n : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Finite n] {F : Ω → Matrix n n ℂ}
    (hF : ∀ I J : n, Measurable (fun ω ↦ F ω I J)) : AEStronglyMeasurable F μ := by
  classical
  let _ := Fintype.ofFinite n
  have heq : F = fun ω ↦ ∑ I : n, ∑ J : n, F ω I J • Matrix.single I J (1 : ℂ) := by
    funext ω; ext I J; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun I _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun J _ ↦
      (hF I J).aestronglyMeasurable.smul_const (Matrix.single I J (1 : ℂ))

private lemma integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    ∫ ω, g ω ∂μ ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hdisc := discrim_le_zero (a := (1 : ℝ)) (b := -(2 * ∫ ω, g ω ∂μ))
    (c := ∫ ω, g ω ^ 2 ∂μ) fun t ↦ by
      have h := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (t - g ω)
      have ht1 : Integrable (fun _ : Ω ↦ t ^ 2) μ := integrable_const _
      have ht2 : Integrable (fun ω ↦ (2 * t) * g ω) μ := hg.const_mul (2 * t)
      have heq : ∫ ω, (t - g ω) ^ 2 ∂μ =
          (∫ _ : Ω, t ^ 2 ∂μ) - (∫ ω, (2 * t) * g ω ∂μ) + ∫ ω, g ω ^ 2 ∂μ := by
        have hsub : ∫ ω, (t ^ 2 - (2 * t) * g ω) ∂μ =
            (∫ _ : Ω, t ^ 2 ∂μ) - (∫ ω, (2 * t) * g ω ∂μ) := integral_sub ht1 ht2
        have hadd : ∫ ω, ((t ^ 2 - (2 * t) * g ω) + g ω ^ 2) ∂μ =
            (∫ ω, (t ^ 2 - (2 * t) * g ω) ∂μ) + ∫ ω, g ω ^ 2 ∂μ :=
          integral_add (ht1.sub ht2) hg2
        rw [← hsub, ← hadd]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
      rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at h
      linarith
  have hsq : (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by unfold discrim at hdisc; linarith
  exact (le_abs_self _).trans <| by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

private lemma symSubspaceProj_mul_unnormalizedProjectedMoment {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] (q : dB → ℝ) (ψ : dA × dB → ℂ) (k : ℕ) :
    Matrix.symSubspaceProj dA k * unnormalizedProjectedMoment q ψ k =
      unnormalizedProjectedMoment q ψ k := by
  rw [unnormalizedProjectedMoment_def, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun zB _ ↦ by
    rw [Matrix.mul_smul, condBlockProjector_def, symSubspaceProj_mul_tensorPower_pureState]

private lemma norm_entry_le_one_of_unit {d : Type*} [Fintype d] {ψ : d → ℂ}
    (hnorm : ∑ p : d, ‖ψ p‖ ^ 2 = 1) (p : d) : ‖ψ p‖ ≤ 1 :=
  (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow, ← hnorm]
    exact Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖ψ q‖) (Finset.mem_univ p)

private lemma integrable_tensorPower_of_unit {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype d] {Ψ : Ω → d → ℂ}
    (hΨ_norm : ∀ ω, ∑ p : d, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : d, Measurable (fun ω ↦ Ψ ω p)) (m : ℕ) (I J : Fin m → d) :
    Integrable (fun ω ↦ (tensorPower m (pureStateProjector (Ψ ω))) I J) μ := by
  have hm : Measurable (fun ω ↦ (tensorPower m (pureStateProjector (Ψ ω))) I J) := by
    simp_rw [tensorPower_apply, pureStateProjector_apply]
    exact Finset.measurable_prod Finset.univ fun r _ ↦
      (hΨ_meas (I r)).mul (continuous_star.measurable.comp (hΨ_meas (J r)))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [tensorPower_apply, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
  rw [pureStateProjector_apply, norm_mul, norm_star]
  simpa using mul_le_mul (norm_entry_le_one_of_unit (hΨ_norm ω) (I r))
    (norm_entry_le_one_of_unit (hΨ_norm ω) (J r)) (norm_nonneg _) zero_le_one

private lemma integrable_projOutcomeProb_pow_of_unit {Ω dA dB : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [Fintype dB] {Ψ : Ω → dA × dB → ℂ}
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p)) (l : ℕ) (zB : dB) :
    Integrable (fun ω ↦ projOutcomeProb (Ψ ω) zB ^ l) μ := by
  have hp_meas : Measurable (fun ω ↦ projOutcomeProb (Ψ ω) zB) := by
    simp_rw [projOutcomeProb_def]
    exact Finset.measurable_sum Finset.univ fun iA _ ↦ ((hΨ_meas (iA, zB)).norm).pow_const 2
  refine Integrable.of_bound (hp_meas.pow_const l).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hp_le : projOutcomeProb (Ψ ω) zB ≤ 1 := by
    rw [← hΨ_norm ω, ← sum_projOutcomeProb]
    exact Finset.single_le_sum (fun b _ ↦ projOutcomeProb_nonneg (Ψ ω) b) (Finset.mem_univ zB)
  rw [Real.norm_of_nonneg (pow_nonneg (projOutcomeProb_nonneg (Ψ ω) zB) l)]
  exact pow_le_one₀ (projOutcomeProb_nonneg (Ψ ω) zB) hp_le

private lemma measurable_unnormalizedProjectedMoment_entry {Ω dA dB : Type*} [MeasurableSpace Ω]
    [Fintype dB] (q : dB → ℝ) {Ψ : Ω → dA × dB → ℂ}
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p)) (k : ℕ) (I J : Fin k → dA) :
    Measurable (fun ω ↦ unnormalizedProjectedMoment q (Ψ ω) k I J) := by
  simp_rw [unnormalizedProjectedMoment_apply, tensorPower_apply, condBlockProjector_apply]
  exact Finset.measurable_sum Finset.univ fun zB _ ↦ measurable_const.mul <|
    Finset.measurable_prod Finset.univ fun r _ ↦
      (hΨ_meas (I r, zB)).mul (continuous_star.measurable.comp (hΨ_meas (J r, zB)))

private lemma measurable_projectedMoment_entry {Ω dA dB : Type*} [MeasurableSpace Ω] [Fintype dA]
    [Fintype dB] {Ψ : Ω → dA × dB → ℂ} (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    {k : ℕ} (hk : 1 ≤ k) (I J : Fin k → dA) :
    Measurable (fun ω ↦ projectedMoment (Ψ ω) k I J) := by
  have hzpow (r : ℝ) : ((r : ℂ) ^ (1 - (k : ℤ))) = (((r ^ (k - 1))⁻¹ : ℝ) : ℂ) := by
    rw [show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, ← Complex.ofReal_zpow,
      zpow_neg, zpow_natCast]
  simp_rw [projectedMoment_apply, hzpow, tensorPower_apply, condBlockProjector_apply]
  refine Finset.measurable_sum Finset.univ fun zB _ ↦ ?_
  have hp_meas : Measurable (fun ω ↦ projOutcomeProb (Ψ ω) zB) := by
    simp_rw [projOutcomeProb_def]
    exact Finset.measurable_sum Finset.univ fun iA _ ↦ ((hΨ_meas (iA, zB)).norm).pow_const 2
  exact (Complex.continuous_ofReal.measurable.comp ((hp_meas.pow_const (k - 1)).inv)).mul <|
    Finset.measurable_prod Finset.univ fun r _ ↦
      (hΨ_meas (I r, zB)).mul (continuous_star.measurable.comp (hΨ_meas (J r, zB)))

private lemma traceNorm_projectedMoment_le_one {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] {ψ : dA × dB → ℂ} (hnorm : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) : traceNorm (projectedMoment ψ k) ≤ 1 := by
  rw [traceNorm_of_posSemidef (posSemidef_projectedMoment ψ k), projectedMoment_def,
    Matrix.trace_sum, Complex.re_sum]
  have hterm (zB : dB) : ((((projOutcomeProb ψ zB : ℂ) ^ (1 - (k : ℤ))) •
      tensorPower k (condBlockProjector ψ zB)).trace).re = projOutcomeProb ψ zB := by
    rw [Matrix.trace_smul, trace_tensorPower, trace_condBlockProjector, smul_eq_mul,
      ← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rcases eq_or_ne (projOutcomeProb ψ zB) 0 with h0 | hne
    · rw [h0, zero_pow (by omega), mul_zero]
    · rw [← zpow_natCast, ← zpow_add₀ hne, show 1 - (k : ℤ) + (k : ℤ) = 1 by omega, zpow_one]
  simp_rw [hterm]; rw [sum_projOutcomeProb, hnorm]

private lemma integrable_traceNorm_projected_sub_haar {Ω dA dB : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB] {Ψ : Ω → dA × dB → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p)) :
    Integrable (fun ω ↦ traceNorm (projectedMoment (Ψ ω) k - Matrix.haarStateMoment dA k)) μ := by
  have hm : AEStronglyMeasurable
      (fun ω ↦ traceNorm (projectedMoment (Ψ ω) k - Matrix.haarStateMoment dA k)) μ :=
    continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries
      fun I J ↦ (measurable_projectedMoment_entry hΨ_meas hk I J).sub measurable_const)
  refine Integrable.of_bound hm 2 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
  have hM_tr : traceNorm (Matrix.haarStateMoment dA k) = 1 := by
    rw [traceNorm_of_posSemidef (Matrix.posSemidef_haarStateMoment k),
      Matrix.trace_haarStateMoment, Complex.one_re]
  have htri := traceNorm_sub_le (projectedMoment (Ψ ω) k) 0 (Matrix.haarStateMoment dA k)
  simp only [sub_zero, zero_sub, traceNorm_neg, hM_tr] at htri
  linarith [traceNorm_projectedMoment_le_one (hΨ_norm ω) hk]

private lemma integrable_hsNorm_sq_proxy_sub {Ω dA dB : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Fintype dB] {k : ℕ} (q : dB → ℝ)
    (M : Matrix (Fin k → dA) (Fin k → dA) ℂ) {Ψ : Ω → dA × dB → ℂ}
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p)) :
    Integrable (fun ω ↦ hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ^ 2) μ ∧
      Integrable (fun ω ↦ hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M)) μ := by
  set F : Ω → Matrix (Fin k → dA) (Fin k → dA) ℂ :=
    fun ω ↦ unnormalizedProjectedMoment q (Ψ ω) k - M
  have hhs_meas : AEStronglyMeasurable (fun ω ↦ hsNorm (F ω)) μ :=
    continuous_hsNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries fun I J ↦
      (measurable_unnormalizedProjectedMoment_entry q hΨ_meas k I J).sub measurable_const)
  set B : ℝ := ∑ zB : dB, ‖(q zB : ℂ) ^ (1 - (k : ℤ))‖ + 1
  have hF_ent (ω : Ω) (I J : Fin k → dA) : ‖F ω I J‖ ≤ B + ‖M I J‖ := by
    have h1 : ‖unnormalizedProjectedMoment q (Ψ ω) k I J‖ ≤ B := by
      rw [unnormalizedProjectedMoment_apply]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun zB _ ↦ ?_).trans (by dsimp [B]; linarith))
      rw [norm_mul, tensorPower_apply, norm_prod]
      refine mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_)
      rw [condBlockProjector_apply, norm_mul, norm_star]
      simpa using mul_le_mul (norm_entry_le_one_of_unit (hΨ_norm ω) (I r, zB))
        (norm_entry_le_one_of_unit (hΨ_norm ω) (J r, zB)) (norm_nonneg _) zero_le_one
    exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
  set C2 : ℝ := ∑ I : Fin k → dA, ∑ J : Fin k → dA, (B + ‖M J I‖) ^ 2
  have hsq_le (ω : Ω) : hsNorm (F ω) ^ 2 ≤ C2 := by
    rw [hsNorm_sq]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun J _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact pow_le_pow_left₀ (norm_nonneg _) (hF_ent ω J I) 2
  refine ⟨Integrable.of_bound ((continuous_pow 2).comp_aestronglyMeasurable hhs_meas) C2
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le ω),
    Integrable.of_bound hhs_meas (Real.sqrt C2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hsNorm_nonneg _), ← Real.sqrt_sq (hsNorm_nonneg _)]
      exact Real.sqrt_le_sqrt (hsq_le ω))⟩

/-- Proxy Hilbert–Schmidt variance bound for approximate Haar `2k`-designs
(App. D.1 Eqs. (1945)–(1989)). -/
theorem projectedHaar_proxy_hsNorm_sq_le {Ω dA dB : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB]
    [DecidableEq dB] [Nonempty dB] {Ψ : Ω → dA × dB → ℂ} {k : ℕ} {ε : ℝ} (hk : 1 ≤ k)
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k))
      (Matrix.haarStateMoment (dA × dB) (2 * k)) ε) :
    ∫ ω, hsNorm (unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹) (Ψ ω) k -
        Matrix.haarStateMoment dA k) ^ 2 ∂μ ≤
      (Fintype.card dB : ℝ)⁻¹ * Real.exp ((Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dA : ℝ)) +
      (Real.exp ((Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ)) - 1) ^ 2 /
        (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) +
      ε * (2 * Real.exp ((Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ)) /
          (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) +
        Real.exp ((Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dA : ℝ))) := by
  have : Nontrivial (EuclideanSpace ℂ (dA × dB)) := nontrivial_euclideanSpace_prod'
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  set Ψ₁ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 → dA × dB → ℂ := fun φ ↦ φ.val.ofLp
  set q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  set M := Matrix.haarStateMoment dA k
  have hε_nn : 0 ≤ ε := nonneg_of_isRelativeOperatorApprox_haarStateMoment h2k
  have h2k' : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k))
      (ensembleMoment μS Ψ₁ (2 * k)) ε := by rwa [ensembleMoment_uniformSphereMeasure (2 * k)]
  have hdiff := (abs_sub_le_iff.mp (projens_relerrorgens_bound_of_unit (q := q) (M := M)
    (μ₁ := μS) (μ₂ := μ) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ) (fun _ ↦ by positivity)
    (Matrix.posSemidef_haarStateMoment k) sphere_norm_sq_sum hΨ_norm h2k'
    (integrable_sphere_tensorPower (2 * k))
    (integrable_tensorPower_of_unit hΨ_norm hΨ_meas (2 * k)))).2
  have hhaar_var := integral_haar_hsNorm_sq_unnormalizedProjectedMoment_sub_haar_le
    (dA := dA) (dB := dB) hk
  have htr_le : ∫ φ, (unnormalizedProjectedMoment q (Ψ₁ φ) k * M).trace.re ∂μS ≤
      Real.exp ((Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ)) /
        (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) := by
    rw [integral_haar_trace_unnormalizedProjectedMoment_mul_haar k]
    have hDAk : (0 : ℝ) < (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) :=
      Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)
    have hDk : (0 : ℝ) < (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ) :=
      Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)
    rw [show (Fintype.card dB : ℝ) ^ k / (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ) =
        ((Fintype.card dB : ℝ) ^ k * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ)) /
          (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) by field_simp [hDAk.ne', hDk.ne']]
    refine div_le_div_of_nonneg_right ?_ hDAk.le
    simpa only [Fintype.card_prod] using
      card_pow_mul_symSubspaceDim_div_le_exp (Fintype.card_pos (α := dA))
        (Fintype.card_pos (α := dB)) k
  have hsum_le : ∫ φ, (∑ zB : dB, q zB ^ (1 - (k : ℤ)) * projOutcomeProb (Ψ₁ φ) zB ^ k) ^ 2 ∂μS ≤
      Real.exp ((Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dA : ℝ)) := by
    have hrew : (fun φ ↦ (∑ zB : dB, q zB ^ (1 - (k : ℤ)) * projOutcomeProb (Ψ₁ φ) zB ^ k) ^ 2) =
        fun φ ↦ (Fintype.card dB : ℝ) ^ (2 * k - 2) *
          (∑ zB : dB, projOutcomeProb (Ψ₁ φ) zB ^ k) ^ 2 := by
      funext φ; simp only [q, inv_card_zpow_one_sub_of_ge_one' hk, ← Finset.mul_sum, mul_pow,
        ← pow_mul, show (k - 1) * 2 = 2 * k - 2 by omega]
    rw [hrew, integral_const_mul]
    exact (integral_haar_sum_projOutcomeProb_pow_sq_le hk).trans (by
      simpa only [Fintype.card_prod] using card_pow_mul_symSubspaceDim_div_le_exp
        (Fintype.card_pos (α := dA)) (Fintype.card_pos (α := dB)) (2 * k))
  have htr_le2 : 2 * (∫ φ, (unnormalizedProjectedMoment q (Ψ₁ φ) k * M).trace.re ∂μS) ≤
      2 * Real.exp ((Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ)) /
        (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) := by
    rw [mul_div_assoc]; linarith
  have herr_le := mul_le_mul_of_nonneg_left (add_le_add htr_le2 hsum_le) hε_nn
  linarith

/-- Sharp binomial-exponent expected trace-norm bound between `projectedMoment` and its
uniform-weight proxy (App. D.1 Eqs. (1927)–(1940)). -/
theorem projectedHaar_norm_sub_proxy_choose_le {Ω dA dB : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB] [DecidableEq dB] [Nonempty dB] {Ψ : Ω → dA × dB → ℂ} {k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hDA : 2 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dA : ℝ))
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k))
      (Matrix.haarStateMoment (dA × dB) (2 * k)) ε) :
    ∫ ω, traceNorm (projectedMoment (Ψ ω) k -
        unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹) (Ψ ω) k) ∂μ ≤
      Real.sqrt ((1 + ε) * ((9 / 4) * ((Nat.choose (2 * k - 2) 2 : ℝ) / (Fintype.card dA : ℝ)) +
        6 * ε)) := by
  have : Nontrivial (EuclideanSpace ℂ (dA × dB)) := nontrivial_euclideanSpace_prod'
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  set Ψ₁ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 → dA × dB → ℂ := fun φ ↦ φ.val.ofLp
  set DA : ℝ := (Fintype.card dA : ℝ); set DB : ℝ := (Fintype.card dB : ℝ)
  set q : dB → ℝ := fun _ ↦ DB⁻¹
  have hε_nn : 0 ≤ ε := nonneg_of_isRelativeOperatorApprox_haarStateMoment h2k
  have hDA_ge2 : 2 ≤ DA := by
    have hch : (1 : ℝ) ≤ (Nat.choose (2 * k) 2 : ℝ) := by
      exact_mod_cast (show 1 = Nat.choose 2 2 by decide) ▸
        Nat.choose_le_choose 2 (show 2 ≤ 2 * k by omega)
    linarith
  have hDA_pos : 0 < DA := by linarith
  have hDB_pos : 0 < DB := Nat.cast_pos.mpr Fintype.card_pos
  have hmeas_diff : AEStronglyMeasurable (fun ω ↦
      traceNorm (projectedMoment (Ψ ω) k - unnormalizedProjectedMoment q (Ψ ω) k)) μ :=
    continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries fun I J ↦
      (measurable_projectedMoment_entry hΨ_meas hk I J).sub
        (measurable_unnormalizedProjectedMoment_entry q hΨ_meas k I J))
  have hgen := integral_traceNorm_projectedMoment_sub_unnormalized_le (q := q)
    (fun _ ↦ inv_pos.mpr hDB_pos) hk hmeas_diff
    (integrable_projOutcomeProb_pow_of_unit hΨ_norm hΨ_meas 2)
    (integrable_projOutcomeProb_pow_of_unit hΨ_norm hΨ_meas (2 * k - 2))
  have hmom_rel : ∀ {l : ℕ}, l ≤ 2 * k → ∀ zB : dB,
      (1 - ε) * ((Matrix.symSubspaceDim (Fintype.card dA) l : ℝ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) l : ℝ)) ≤
        ∫ ω, projOutcomeProb (Ψ ω) zB ^ l ∂μ ∧
      ∫ ω, projOutcomeProb (Ψ ω) zB ^ l ∂μ ≤
        (1 + ε) * ((Matrix.symSubspaceDim (Fintype.card dA) l : ℝ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) l : ℝ)) := fun {l} hl zB ↦ by
    have h2k' : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k))
        (ensembleMoment μS Ψ₁ (2 * k)) ε := by rwa [ensembleMoment_uniformSphereMeasure (2 * k)]
    have hl_rel := isRelativeOperatorApprox_ensembleMoment_of_le hl sphere_norm_sq_sum hΨ_norm h2k'
      (integrable_sphere_tensorPower (2 * k))
      (integrable_tensorPower_of_unit hΨ_norm hΨ_meas (2 * k))
    have hprob := isRelativeOperatorApprox_projOutcomeProb_pow hl_rel
      (fun I ↦ integrable_sphere_tensorPower l I I)
      (fun I ↦ integrable_tensorPower_of_unit hΨ_norm hΨ_meas l I I) zB
    dsimp only [μS, Ψ₁] at hprob
    rwa [integral_haar_projOutcomeProb_pow zB l] at hprob
  have hc2_two : DB ^ 2 * (Matrix.symSubspaceDim (Fintype.card dA) 2 : ℝ) /
      (Matrix.symSubspaceDim (Fintype.card (dA × dB)) 2 : ℝ) ≤ 3 / 2 := by
    have hprod := card_pow_mul_symSubspaceDim_div_eq_prod
      (Fintype.card_pos (α := dA)) (Fintype.card_pos (α := dB)) 2
    simp only [Fintype.card_prod] at *; rw [hprod]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero,
      Nat.cast_one]
    have h1 : DB * DA / (DA * DB) = 1 := by field_simp [hDA_pos.ne', hDB_pos.ne']
    rw [h1, one_mul, div_le_iff₀ (by positivity)]; nlinarith
  have hterm_le (zB : dB) :
      Real.sqrt (∫ ω, projOutcomeProb (Ψ ω) zB ^ 2 ∂μ) *
        Real.sqrt (1 - 2 / q zB ^ (k - 1) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (k - 1) ∂μ) +
          1 / q zB ^ (2 * k - 2) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (2 * k - 2) ∂μ)) ≤
      DB⁻¹ * Real.sqrt ((1 + ε) * ((9 / 4) * ((Nat.choose (2 * k - 2) 2 : ℝ) / DA) + 6 * ε)) := by
    have hp2_ub : ∫ ω, projOutcomeProb (Ψ ω) zB ^ 2 ∂μ ≤ DB⁻¹ ^ 2 * ((1 + ε) * (3 / 2)) := by
      have hub := (hmom_rel (by omega : 2 ≤ 2 * k) zB).2
      have hrew : (1 + ε) * ((Matrix.symSubspaceDim (Fintype.card dA) 2 : ℝ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) 2 : ℝ)) =
          DB⁻¹ ^ 2 * ((1 + ε) * (DB ^ 2 * (Matrix.symSubspaceDim (Fintype.card dA) 2 : ℝ) /
            (Matrix.symSubspaceDim (Fintype.card (dA × dB)) 2 : ℝ))) := by field_simp [hDB_pos.ne']
      exact hub.trans (hrew ▸ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hc2_two (by linarith)) (sq_nonneg _))
    have hsqrt1 : Real.sqrt (∫ ω, projOutcomeProb (Ψ ω) zB ^ 2 ∂μ) ≤
        DB⁻¹ * Real.sqrt ((1 + ε) * (3 / 2)) :=
      (Real.sqrt_le_sqrt hp2_ub).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hDB_pos.le)])
    have hq_inv (m : ℕ) : 1 / q zB ^ m = DB ^ m := by simp [q, inv_pow]
    have hmid_lb : -2 * DB ^ (k - 1) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (k - 1) ∂μ) ≤
        -2 + 2 * ε := by
      rcases le_or_gt ε 1 with hε1 | hε1
      · have hc1 : 1 ≤ DB ^ (k - 1) * ((Matrix.symSubspaceDim (Fintype.card dA) (k - 1) : ℝ) /
            (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (k - 1) : ℝ)) := by
          rw [← mul_div_assoc]; simpa only [DB, Fintype.card_prod] using
            card_pow_mul_symSubspaceDim_div_ge_one (Fintype.card_pos (α := dA))
              (Fintype.card_pos (α := dB)) (k - 1)
        have hlb := mul_le_mul_of_nonneg_left (hmom_rel (by omega : k - 1 ≤ 2 * k) zB).1
          (pow_nonneg hDB_pos.le (k - 1))
        have := mul_le_mul_of_nonneg_left hc1 (by linarith : 0 ≤ 1 - ε); linarith
      · have : 0 ≤ DB ^ (k - 1) * ∫ ω, projOutcomeProb (Ψ ω) zB ^ (k - 1) ∂μ := mul_nonneg
          (pow_nonneg hDB_pos.le _) (integral_nonneg fun ω ↦ pow_nonneg
            (projOutcomeProb_nonneg (Ψ ω) zB) _)
        linarith
    set x₃ : ℝ := (Nat.choose (2 * k - 2) 2 : ℝ) / DA
    have hx₃_le : x₃ ≤ 1 / 2 := by
      have hch : (Nat.choose (2 * k - 2) 2 : ℝ) ≤ (Nat.choose (2 * k) 2 : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le (2 * k) 2)
      rw [div_le_iff₀ hDA_pos]; linarith
    have hexp₃ := exp_le_and_sub_one_le_of_le_half (show 0 ≤ x₃ by positivity) hx₃_le
    set c₂ : ℝ := DB ^ (2 * k - 2) * ((Matrix.symSubspaceDim (Fintype.card dA) (2 * k - 2) : ℝ) /
      (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k - 2) : ℝ))
    have hc₂_exp : c₂ ≤ Real.exp x₃ := by
      rw [show c₂ = DB ^ (2 * k - 2) * (Matrix.symSubspaceDim (Fintype.card dA) (2 * k - 2) : ℝ) /
          (Matrix.symSubspaceDim (Fintype.card (dA × dB)) (2 * k - 2) : ℝ) by dsimp [c₂]; ring]
      simpa only [DB, DA, x₃, Fintype.card_prod] using card_pow_mul_symSubspaceDim_div_le_exp
        (Fintype.card_pos (α := dA)) (Fintype.card_pos (α := dB)) (2 * k - 2)
    have hhi_ub : DB ^ (2 * k - 2) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (2 * k - 2) ∂μ) ≤
        (1 + ε) * c₂ := by
      have hub2 := mul_le_mul_of_nonneg_left (hmom_rel (by omega : 2 * k - 2 ≤ 2 * k) zB).2
        (pow_nonneg hDB_pos.le (2 * k - 2))
      dsimp only [c₂]; linarith
    have hrad2 : 1 - 2 / q zB ^ (k - 1) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (k - 1) ∂μ) +
        1 / q zB ^ (2 * k - 2) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (2 * k - 2) ∂μ) ≤
        (3 / 2) * x₃ + 4 * ε := by
      rw [div_eq_mul_one_div 2, hq_inv (k - 1), hq_inv (2 * k - 2)]
      have hc₂_2 : c₂ ≤ 27 / 16 := hc₂_exp.trans hexp₃.1
      have hx₃_nn : 0 ≤ x₃ := by positivity
      nlinarith [hexp₃.2]
    calc Real.sqrt (∫ ω, projOutcomeProb (Ψ ω) zB ^ 2 ∂μ) *
            Real.sqrt (1 - 2 / q zB ^ (k - 1) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (k - 1) ∂μ) +
              1 / q zB ^ (2 * k - 2) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (2 * k - 2) ∂μ))
        ≤ (DB⁻¹ * Real.sqrt ((1 + ε) * (3 / 2))) * Real.sqrt ((3 / 2) * x₃ + 4 * ε) :=
          mul_le_mul hsqrt1 (Real.sqrt_le_sqrt hrad2) (Real.sqrt_nonneg _) (by positivity)
      _ = DB⁻¹ * Real.sqrt ((1 + ε) * ((9 / 4) * x₃ + 6 * ε)) := by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity)]; congr 2; ring
  refine hgen.trans ((Finset.sum_le_sum fun zB _ ↦ hterm_le zB).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hDB_pos.ne', one_mul]

/-- Explicit `O(√(ε + k² / D_A))` expected trace-norm bound between `projectedMoment` and its
uniform-weight proxy (App. D.1 Eq. (1940)). -/
theorem projectedHaar_norm_sub_proxy_le {Ω dA dB : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB]
    [DecidableEq dB] [Nonempty dB] {Ψ : Ω → dA × dB → ℂ} {k : ℕ} {ε : ℝ} (hk : 1 ≤ k)
    (hDA : 2 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dA : ℝ))
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k))
      (Matrix.haarStateMoment (dA × dB) (2 * k)) ε) :
    ∫ ω, traceNorm (projectedMoment (Ψ ω) k -
        unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹) (Ψ ω) k) ∂μ ≤
      Real.sqrt ((1 + ε) * ((9 / 2) * ((k : ℝ) ^ 2 / (Fintype.card dA : ℝ)) + 6 * ε)) := by
  have hε_nn : 0 ≤ ε := nonneg_of_isRelativeOperatorApprox_haarStateMoment h2k
  have hDA_pos : (0 : ℝ) < (Fintype.card dA : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hch : (Nat.choose (2 * k - 2) 2 : ℝ) / (Fintype.card dA : ℝ) ≤
      2 * ((k : ℝ) ^ 2 / (Fintype.card dA : ℝ)) := by
    rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hDA_pos.le
    exact_mod_cast choose_two_mul_sub_two_le_two_mul_sq k
  exact (projectedHaar_norm_sub_proxy_choose_le hk hDA hΨ_norm hΨ_meas h2k).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))

/-- Emergent local Haar `k`-design from an approximate Haar `2k`-design
(Sec. III.B Corollary 1 / App. D.1 Theorem, Eq. (1908)). -/
theorem projectedHaar_2kdesign_bound {Ω dA dB : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB]
    [DecidableEq dB] [Nonempty dB] {Ψ : Ω → dA × dB → ℂ} {k : ℕ} {ε : ℝ} (hk : 1 ≤ k)
    (hDA : 2 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dA : ℝ))
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k))
      (Matrix.haarStateMoment (dA × dB) (2 * k)) ε) :
    ∫ ω, traceNorm (projectedMoment (Ψ ω) k - Matrix.haarStateMoment dA k) ∂μ ≤
      Real.sqrt ((27 / 16) * ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
          (Fintype.card dB : ℝ)) + (1 / 4) * ((k : ℝ) ^ 2 / (Fintype.card dA : ℝ)) +
        6 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε) +
      Real.sqrt ((1 + ε) * ((9 / 4) * ((Nat.choose (2 * k - 2) 2 : ℝ) / (Fintype.card dA : ℝ)) +
        6 * ε)) := by
  set DA : ℝ := (Fintype.card dA : ℝ); set DB : ℝ := (Fintype.card dB : ℝ)
  set DAk : ℝ := (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)
  set q : dB → ℝ := fun _ ↦ DB⁻¹; set M := Matrix.haarStateMoment dA k
  have hε_nn : 0 ≤ ε := nonneg_of_isRelativeOperatorApprox_haarStateMoment h2k
  have hDA_pos : 0 < DA := Nat.cast_pos.mpr Fintype.card_pos
  have hDB_pos : 0 < DB := Nat.cast_pos.mpr Fintype.card_pos
  have hDAk_ge1 : 1 ≤ DAk := by
    change (1 : ℝ) ≤ (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Matrix.symSubspaceDim_pos (Fintype.card_pos (α := dA)) k)
  have hDAk_pos : 0 < DAk := by linarith
  have hint_hs := integrable_hsNorm_sq_proxy_sub (μ := μ) q M hΨ_norm hΨ_meas
  have hint_tr_proj := integrable_traceNorm_projected_sub_haar (μ := μ) hk hΨ_norm hΨ_meas
  have hsym_proxy (ω : Ω) : Matrix.symSubspaceProj dA k *
      (unnormalizedProjectedMoment q (Ψ ω) k - M) = unnormalizedProjectedMoment q (Ψ ω) k - M := by
    dsimp only [M]
    rw [Matrix.mul_sub, symSubspaceProj_mul_unnormalizedProjectedMoment, Matrix.haarStateMoment_def,
      Matrix.mul_smul, Matrix.symSubspaceProj_mul_self]
  have hint_tr_proxy : Integrable
      (fun ω ↦ traceNorm (unnormalizedProjectedMoment q (Ψ ω) k - M)) μ :=
    Integrable.mono' (hint_hs.2.const_mul (Real.sqrt DAk))
      (continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries
        fun I J ↦ (measurable_unnormalizedProjectedMoment_entry q hΨ_meas k I J).sub
          measurable_const))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
        exact traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm (hsym_proxy ω))
  have hint_tr_diff : Integrable (fun ω ↦
      traceNorm (projectedMoment (Ψ ω) k - unnormalizedProjectedMoment q (Ψ ω) k)) μ :=
    Integrable.mono' (hint_tr_proj.add hint_tr_proxy)
      (continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries
        fun I J ↦ (measurable_projectedMoment_entry hΨ_meas hk I J).sub
          (measurable_unnormalizedProjectedMoment_entry q hΨ_meas k I J)))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
        have htri := traceNorm_sub_le (projectedMoment (Ψ ω) k) M
          (unnormalizedProjectedMoment q (Ψ ω) k)
        rwa [traceNorm_sub_comm M] at htri)
  have htri_int : ∫ ω, traceNorm (projectedMoment (Ψ ω) k - M) ∂μ ≤
      (∫ ω, traceNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ∂μ) +
        ∫ ω, traceNorm (projectedMoment (Ψ ω) k - unnormalizedProjectedMoment q (Ψ ω) k) ∂μ := by
    rw [← integral_add hint_tr_proxy hint_tr_diff]
    exact integral_mono hint_tr_proj (hint_tr_proxy.add hint_tr_diff) fun ω ↦ by
      simpa only [add_comm] using traceNorm_sub_le (projectedMoment (Ψ ω) k)
        (unnormalizedProjectedMoment q (Ψ ω) k) M
  have hproxy_tr : ∫ ω, traceNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ∂μ ≤
      Real.sqrt (DAk * ∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ^ 2 ∂μ) := by
    refine (show ∫ ω, traceNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ∂μ ≤
        Real.sqrt DAk * ∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ∂μ by
      rw [← integral_const_mul]
      exact integral_mono hint_tr_proxy (hint_hs.2.const_mul _) fun ω ↦
        traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm (hsym_proxy ω)).trans ?_
    rw [Real.sqrt_mul hDAk_pos.le]
    exact mul_le_mul_of_nonneg_left (integral_le_sqrt_integral_sq hint_hs.2 hint_hs.1)
      (Real.sqrt_nonneg _)
  have hproxy_sq : DAk * ∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ^ 2 ∂μ ≤
      (27 / 16) * (DAk / DB) + (1 / 4) * ((k : ℝ) ^ 2 / DA) + 6 * DAk * ε := by
    have hvar := projectedHaar_proxy_hsNorm_sq_le hk hΨ_norm hΨ_meas h2k
    set x₁ : ℝ := (Nat.choose k 2 : ℝ) / DA; set x₂ : ℝ := (Nat.choose (2 * k) 2 : ℝ) / DA
    have hx₂_le : x₂ ≤ 1 / 2 := by rw [div_le_iff₀ hDA_pos]; linarith
    have hx₁_le_ksq : x₁ ≤ (1 / 2) * ((k : ℝ) ^ 2 / DA) := by
      have hch : 2 * (Nat.choose k 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
        exact_mod_cast two_mul_choose_two_le_sq k
      dsimp only [x₁]; rw [div_le_iff₀ hDA_pos]
      have : (1 / 2) * ((k : ℝ) ^ 2 / DA) * DA = (1 / 2) * (k : ℝ) ^ 2 := by
        field_simp [hDA_pos.ne']
      linarith
    have hksq_le : (k : ℝ) ^ 2 / DA ≤ 1 / 2 := by
      have hsq : (k : ℝ) ^ 2 ≤ (Nat.choose (2 * k) 2 : ℝ) := by
        exact_mod_cast sq_le_choose_two_mul_two hk
      rw [div_le_iff₀ hDA_pos]; linarith
    have hx₁_nn : 0 ≤ x₁ := by positivity
    have hx₁_le : x₁ ≤ 1 / 2 := by linarith
    have hexp₁ := exp_le_and_sub_one_le_of_le_half hx₁_nn hx₁_le
    have hexp₂ := exp_le_and_sub_one_le_of_le_half (show 0 ≤ x₂ by positivity) hx₂_le
    have hsq_term : (Real.exp x₁ - 1) ^ 2 ≤ (1 / 4) * ((k : ℝ) ^ 2 / DA) := by
      have h2 := pow_le_pow_left₀ (by linarith [Real.add_one_le_exp x₁] : 0 ≤ Real.exp x₁ - 1)
        (by linarith [hexp₁.2] : Real.exp x₁ - 1 ≤ (11 / 16) * ((k : ℝ) ^ 2 / DA)) 2
      have hksq_nn : 0 ≤ (k : ℝ) ^ 2 / DA := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hvar hDAk_pos.le
    rw [show DAk * (DB⁻¹ * Real.exp x₂ + (Real.exp x₁ - 1) ^ 2 / DAk +
        ε * (2 * Real.exp x₁ / DAk + Real.exp x₂)) =
        (DAk / DB) * Real.exp x₂ + (Real.exp x₁ - 1) ^ 2 +
          ε * (2 * Real.exp x₁ + DAk * Real.exp x₂) by
      field_simp [hDAk_pos.ne', hDB_pos.ne']] at hmul
    have h1 : (DAk / DB) * Real.exp x₂ ≤ (27 / 16) * (DAk / DB) := by
      have : 0 ≤ DAk / DB := by positivity
      nlinarith [hexp₂.1]
    have h2 : ε * (2 * Real.exp x₁ + DAk * Real.exp x₂) ≤ 6 * DAk * ε := by
      have : 2 * Real.exp x₁ + DAk * Real.exp x₂ ≤ 6 * DAk := by nlinarith [hexp₁.1, hexp₂.1]
      nlinarith
    linarith
  exact htri_int.trans (add_le_add (hproxy_tr.trans (Real.sqrt_le_sqrt hproxy_sq))
    (projectedHaar_norm_sub_proxy_choose_le hk hDA hΨ_norm hΨ_meas h2k))

/-- Trace-distance corollary of `projectedHaar_2kdesign_bound`. -/
theorem projectedHaar_2kdesign_traceDist_bound {Ω dA dB : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB] [DecidableEq dB] [Nonempty dB] {Ψ : Ω → dA × dB → ℂ} {k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hDA : 2 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dA : ℝ))
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k))
      (Matrix.haarStateMoment (dA × dB) (2 * k)) ε) :
    ∫ ω, traceDist (projectedMoment (Ψ ω) k) (Matrix.haarStateMoment dA k) ∂μ ≤
      (1 / 2) * (Real.sqrt ((27 / 16) * ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
          (Fintype.card dB : ℝ)) + (1 / 4) * ((k : ℝ) ^ 2 / (Fintype.card dA : ℝ)) +
        6 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε) +
      Real.sqrt ((1 + ε) * ((9 / 4) * ((Nat.choose (2 * k - 2) 2 : ℝ) / (Fintype.card dA : ℝ)) +
        6 * ε))) := by
  simp_rw [traceDist_def, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (projectedHaar_2kdesign_bound hk hDA hΨ_norm hΨ_meas h2k)
    (by positivity)

/-- Exact-Haar (`ε = 0`) specialization of `projectedHaar_2kdesign_bound`. -/
theorem projectedHaar_exact_bound {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB] [Nonempty dB] {k : ℕ} (hk : 1 ≤ k)
    (hDA : 2 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dA : ℝ)) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        traceNorm (projectedMoment φ.val.ofLp k - Matrix.haarStateMoment dA k)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      Real.sqrt ((27 / 16) * ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
          (Fintype.card dB : ℝ)) + (1 / 4) * ((k : ℝ) ^ 2 / (Fintype.card dA : ℝ))) +
      Real.sqrt ((9 / 4) * ((Nat.choose (2 * k - 2) 2 : ℝ) / (Fintype.card dA : ℝ))) := by
  classical
  have : Nontrivial (EuclideanSpace ℂ (dA × dB)) := nontrivial_euclideanSpace_prod'
  have h2k : IsRelativeOperatorApprox
      (ensembleMoment (uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)))
        (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦ φ.val.ofLp) (2 * k))
      (Matrix.haarStateMoment (dA × dB) (2 * k)) 0 := by
    rw [ensembleMoment_uniformSphereMeasure (2 * k)]
    exact isRelativeOperatorApprox_self (Matrix.posSemidef_haarStateMoment (2 * k)) le_rfl
  have hmeas (p : dA × dB) :
      Measurable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦ φ.val.ofLp p) :=
    ((EuclideanSpace.proj p).continuous.comp continuous_subtype_val).measurable
  simpa using projectedHaar_2kdesign_bound hk hDA sphere_norm_sq_sum hmeas h2k

/-- High-probability Markov concentration bound for projected Haar `k`-designs
(App. A.4 Eq. (1072)). -/
theorem projectedHaar_2kdesign_prob_bound {Ω dA dB : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB]
    [DecidableEq dB] [Nonempty dB] {Ψ : Ω → dA × dB → ℂ} {k : ℕ} {ε δ : ℝ} (hk : 1 ≤ k)
    (hDA : 2 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dA : ℝ))
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k))
      (Matrix.haarStateMoment (dA × dB) (2 * k)) ε) (hδ : 0 < δ) :
    (μ {ω | δ < traceDist (projectedMoment (Ψ ω) k) (Matrix.haarStateMoment dA k)}).toReal ≤
      ((1 / 2) * (Real.sqrt ((27 / 16) * ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
          (Fintype.card dB : ℝ)) + (1 / 4) * ((k : ℝ) ^ 2 / (Fintype.card dA : ℝ)) +
        6 * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ε) +
      Real.sqrt ((1 + ε) * ((9 / 4) * ((Nat.choose (2 * k - 2) 2 : ℝ) / (Fintype.card dA : ℝ)) +
        6 * ε)))) / δ := by
  have hint : Integrable (fun ω ↦ traceDist (projectedMoment (Ψ ω) k)
      (Matrix.haarStateMoment dA k)) μ := by
    simp_rw [traceDist_def]
    exact (integrable_traceNorm_projected_sub_haar (μ := μ) hk hΨ_norm hΨ_meas).const_mul _
  exact (markov_traceDist_bound hint hδ).trans (div_le_div_of_nonneg_right
    (projectedHaar_2kdesign_traceDist_bound hk hDA hΨ_norm hΨ_meas h2k) hδ.le)

/-- Concrete non-degenerate intended-domain witness on `Fin 12 × Fin 64` at `k = 2` with
positive relative error `ε = 1 / 10000` and strict `< 1` trace-distance and Markov tail bounds. -/
theorem projectedHaar_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Ψ : Ω → Fin 12 × Fin 64 → ℂ),
      (2 : ℝ) * (Nat.choose (2 * 2) 2 : ℝ) ≤ (Fintype.card (Fin 12) : ℝ) ∧
      (∀ ω, ∑ p : Fin 12 × Fin 64, ‖Ψ ω p‖ ^ 2 = 1) ∧
      (∀ p : Fin 12 × Fin 64, Measurable (fun ω ↦ Ψ ω p)) ∧
      IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * 2))
        (Matrix.haarStateMoment (Fin 12 × Fin 64) (2 * 2)) (1 / 10000) ∧
      ∫ ω, traceDist (projectedMoment (Ψ ω) 2) (Matrix.haarStateMoment (Fin 12) 2) ∂μ < 1 ∧
      (μ {ω | (99 / 100 : ℝ) <
        traceDist (projectedMoment (Ψ ω) 2) (Matrix.haarStateMoment (Fin 12) 2)}).toReal < 1 := by
  have : Nontrivial (EuclideanSpace ℂ (Fin 12 × Fin 64)) := nontrivial_euclideanSpace_prod'
  let Ω := sphere (0 : EuclideanSpace ℂ (Fin 12 × Fin 64)) 1
  let μ := uniformSphereMeasure (EuclideanSpace ℂ (Fin 12 × Fin 64))
  let Ψ : Ω → Fin 12 × Fin 64 → ℂ := fun φ ↦ φ.val.ofLp
  have hDA : (2 : ℝ) * (Nat.choose (2 * 2) 2 : ℝ) ≤ (Fintype.card (Fin 12) : ℝ) := by
    rw [Fintype.card_fin, show Nat.choose (2 * 2) 2 = 6 by decide]; norm_num
  have hΨ_meas : ∀ p : Fin 12 × Fin 64, Measurable (fun ω : Ω ↦ Ψ ω p) := fun p ↦
    ((EuclideanSpace.proj p).continuous.comp continuous_subtype_val).measurable
  have h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * 2))
      (Matrix.haarStateMoment (Fin 12 × Fin 64) (2 * 2)) (1 / 10000) := by
    rw [ensembleMoment_uniformSphereMeasure (2 * 2)]
    exact isRelativeOperatorApprox_self (Matrix.posSemidef_haarStateMoment (2 * 2)) (by norm_num)
  have hdim : Matrix.symSubspaceDim (Fintype.card (Fin 12)) 2 = 78 := by
    rw [Fintype.card_fin, Matrix.symSubspaceDim_def]; decide
  have hch2 : Nat.choose (2 * 2 - 2) 2 = 1 := by decide
  have hs1 : Real.sqrt ((27 / 16) * ((Matrix.symSubspaceDim (Fintype.card (Fin 12)) 2 : ℝ) /
        (Fintype.card (Fin 64) : ℝ)) +
      (1 / 4) * (((2 : ℕ) : ℝ) ^ 2 / (Fintype.card (Fin 12) : ℝ)) +
      6 * (Matrix.symSubspaceDim (Fintype.card (Fin 12)) 2 : ℝ) * (1 / 10000)) < 37 / 25 := by
    rw [hdim, Fintype.card_fin, Fintype.card_fin]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs2 : Real.sqrt ((1 + (1 / 10000 : ℝ)) *
      ((9 / 4) * ((Nat.choose (2 * 2 - 2) 2 : ℝ) / (Fintype.card (Fin 12) : ℝ)) +
        6 * (1 / 10000))) < 11 / 25 := by
    rw [hch2, Fintype.card_fin]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have htd := projectedHaar_2kdesign_traceDist_bound (dA := Fin 12) (dB := Fin 64)
    (by decide : 1 ≤ 2) hDA sphere_norm_sq_sum hΨ_meas h2k
  have hpr := projectedHaar_2kdesign_prob_bound (dA := Fin 12) (dB := Fin 64)
    (by decide : 1 ≤ 2) hDA sphere_norm_sq_sum hΨ_meas h2k (by norm_num : (0 : ℝ) < 99 / 100)
  exact ⟨Ω, inferInstance, μ, inferInstance, Ψ, hDA, sphere_norm_sq_sum, hΨ_meas, h2k,
    by linarith, hpr.trans_lt (by linarith)⟩

end ApproxHaar2kDesign

end Papers.arxiv_2601_00266
