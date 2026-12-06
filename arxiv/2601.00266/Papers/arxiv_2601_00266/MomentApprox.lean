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

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Moment Approximations, Relative-Error Generator Control, and Haar Overlap Moments

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, App. A.7 and App. B): deterministic and
expected trace-norm bounds comparing normalized `k`-th moments against unnormalized proxies
(`lemma:general_approx`), relative-error transfer across generator ensembles for Hilbert–Schmidt
distances (`lemma:projens_relerrorgens`), Haar overlap moments and low-purity permutation trace
bounds (`lemma:mom_bound`), exact second moment/variance of the Scrooge weight (Eqs. (1354),
(1358)), and rising-factorial ratio bounds.

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

private lemma traceNorm_sum_le {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (g : ι → Matrix n n ℂ) :
    traceNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, traceNorm (g i) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma integral_sub_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    ∫ ω, (a ω - b ω + c ω) ∂μ = (∫ ω, a ω ∂μ) - (∫ ω, b ω ∂μ) + ∫ ω, c ω ∂μ := by
  have hab : Integrable (fun ω ↦ a ω - b ω) μ := ha.sub hb
  rw [integral_add hab hc, integral_sub ha hb]

private lemma integral_sum_sum {Ω α β E : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {f : α → β → Ω → E}
    (hf : ∀ i j, Integrable (f i j) μ) :
    (∫ ω, ∑ i : α, ∑ j : β, f i j ω ∂μ) = (∑ i : α, ∑ j : β, ∫ ω, f i j ω ∂μ) ∧
    Integrable (fun ω ↦ ∑ i : α, ∑ j : β, f i j ω) μ := by
  have hi (i) : Integrable (fun ω ↦ ∑ j : β, f i j ω) μ := integrable_finsetSum _ fun j _ ↦ hf i j
  refine ⟨?_, integrable_finsetSum _ fun i _ ↦ hi i⟩
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hf i j

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hdisc := discrim_le_zero (a := ∫ ω, f ω ^ 2 ∂μ) (b := -(2 * ∫ ω, f ω * g ω ∂μ))
    (c := ∫ ω, g ω ^ 2 ∂μ) fun t ↦ by
      have h := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (t * f ω - g ω)
      rw [show (fun ω ↦ (t * f ω - g ω) ^ 2) = fun ω ↦
          t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2 from funext fun _ ↦ by ring,
        integral_sub_add (hf2.const_mul _) (hfg.const_mul _) hg2,
        integral_const_mul, integral_const_mul] at h; linarith
  have hB2 : (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
    unfold discrim at hdisc; linarith
  rw [← Real.sqrt_mul hA]; exact (le_abs_self _).trans <| by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hB2

/-! ### 1. General `k`-th moment approximation (`lemma:general_approx`) -/

section GeneralMomentApprox
variable {ι d : Type*} [Fintype ι]

/-- Unnormalized proxy `k`-th moment with deterministic weights `q`. -/
def unnormalizedProxyMoment (q : ι → ℝ) (ψ' : ι → d → ℂ) (k : ℕ) :
    Matrix (Fin k → d) (Fin k → d) ℂ :=
  ∑ j : ι, ((q j : ℂ) ^ (1 - (k : ℤ))) • tensorPower k (pureStateProjector (ψ' j))
/-- Definitional expansion of `unnormalizedProxyMoment`. -/
theorem unnormalizedProxyMoment_def (q : ι → ℝ) (ψ' : ι → d → ℂ) (k : ℕ) :
    unnormalizedProxyMoment q ψ' k =
      ∑ j : ι, ((q j : ℂ) ^ (1 - (k : ℤ))) • tensorPower k (pureStateProjector (ψ' j)) := by rfl
/-- Entrywise evaluation of `unnormalizedProxyMoment`. -/
@[simp, grind =] theorem unnormalizedProxyMoment_apply (q : ι → ℝ) (ψ' : ι → d → ℂ) (k : ℕ)
    (I J : Fin k → d) : unnormalizedProxyMoment q ψ' k I J =
      ∑ j : ι, ((q j : ℂ) ^ (1 - (k : ℤ))) * (tensorPower k (pureStateProjector (ψ' j))) I J := by
  simp [unnormalizedProxyMoment_def, Matrix.sum_apply]

/-- Normalized ensemble `k`-th moment with weights `p_j = \sum_a \|\psi'_j(a)\|^2`. -/
def normalizedEnsembleMoment [Fintype d] (ψ' : ι → d → ℂ) (k : ℕ) :
    Matrix (Fin k → d) (Fin k → d) ℂ :=
  unnormalizedProxyMoment (fun j ↦ ∑ a : d, ‖ψ' j a‖ ^ 2) ψ' k
/-- Definitional expansion of `normalizedEnsembleMoment`. -/
theorem normalizedEnsembleMoment_def [Fintype d] (ψ' : ι → d → ℂ) (k : ℕ) :
    normalizedEnsembleMoment ψ' k =
      unnormalizedProxyMoment (fun j ↦ ∑ a : d, ‖ψ' j a‖ ^ 2) ψ' k := by rfl
/-- Entrywise evaluation of `normalizedEnsembleMoment`. -/
@[simp, grind =] theorem normalizedEnsembleMoment_apply [Fintype d] (ψ' : ι → d → ℂ) (k : ℕ)
    (I J : Fin k → d) : normalizedEnsembleMoment ψ' k I J =
      ∑ j : ι, (((∑ a : d, ‖ψ' j a‖ ^ 2 : ℝ) : ℂ) ^ (1 - (k : ℤ))) *
        (tensorPower k (pureStateProjector (ψ' j))) I J := by simp [normalizedEnsembleMoment_def]

/-- On `condStateVec ψ`, `unnormalizedProxyMoment` equals `unnormalizedProjectedMoment`. -/
theorem unnormalizedProxyMoment_condStateVec {dA dB : Type*} [Fintype dB]
    (q : dB → ℝ) (ψ : dA × dB → ℂ) (k : ℕ) :
    unnormalizedProxyMoment q (condStateVec ψ) k = unnormalizedProjectedMoment q ψ k := by
  rw [unnormalizedProxyMoment_def, unnormalizedProjectedMoment_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [condBlockProjector_def]

/-- On `condStateVec ψ`, `normalizedEnsembleMoment` equals `projectedMoment`. -/
theorem normalizedEnsembleMoment_condStateVec {dA dB : Type*} [Fintype dA] [Fintype dB]
    (ψ : dA × dB → ℂ) (k : ℕ) :
    normalizedEnsembleMoment (condStateVec ψ) k = projectedMoment ψ k := by
  rw [normalizedEnsembleMoment_def, unnormalizedProxyMoment_def, projectedMoment_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [condBlockProjector_def, projOutcomeProb_def]; simp [condStateVec_apply]

/-- Pointwise trace-norm bound between `normalizedEnsembleMoment` and `unnormalizedProxyMoment`. -/
theorem traceNorm_normalizedEnsembleMoment_sub_proxy_le [Fintype d] [DecidableEq d]
    (q : ι → ℝ) (ψ' : ι → d → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    traceNorm (normalizedEnsembleMoment ψ' k - unnormalizedProxyMoment q ψ' k) ≤
      ∑ j : ι, (∑ a : d, ‖ψ' j a‖ ^ 2) *
        |1 - (∑ a : d, ‖ψ' j a‖ ^ 2) ^ (k - 1) / (q j) ^ (k - 1)| := by
  rw [show normalizedEnsembleMoment ψ' k - unnormalizedProxyMoment q ψ' k =
      ∑ j : ι, ((((∑ a : d, ‖ψ' j a‖ ^ 2 : ℝ) : ℂ) ^ (1 - (k : ℤ)) -
          ((q j : ℂ) ^ (1 - (k : ℤ))))) • tensorPower k (pureStateProjector (ψ' j)) by
    rw [normalizedEnsembleMoment_def, unnormalizedProxyMoment_def, unnormalizedProxyMoment_def,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (sub_smul _ _ _).symm]
  refine (traceNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [traceNorm_smul, traceNorm_tensorPower_pureStateProjector]
  set p : ℝ := ∑ a : d, ‖ψ' j a‖ ^ 2
  have hp_nn : 0 ≤ p := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · rw [← hp0, zero_pow (by omega), mul_zero, zero_mul]
  · have hpk1 : 0 < p ^ (k - 1) := pow_pos hp_pos (k - 1)
    rw [show ‖(p : ℂ) ^ (1 - (k : ℤ)) - (q j : ℂ) ^ (1 - (k : ℤ))‖ =
        |(p ^ (k - 1))⁻¹ - (q j ^ (k - 1))⁻¹| by
      rw [show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, ← Complex.ofReal_zpow,
        ← Complex.ofReal_zpow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        zpow_neg, zpow_natCast, zpow_neg, zpow_natCast],
      show p ^ k = p * p ^ (k - 1) by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one],
      show |(p ^ (k - 1))⁻¹ - (q j ^ (k - 1))⁻¹| * (p * p ^ (k - 1)) =
        p * (|(p ^ (k - 1))⁻¹ - (q j ^ (k - 1))⁻¹| * |p ^ (k - 1)|) by
        rw [abs_of_pos hpk1]; ring,
      ← abs_mul, sub_mul, inv_mul_cancel₀ hpk1.ne', inv_mul_eq_div]

/-- Per-index expected trace-norm bound (`lemma:general_approx`) for `k ≥ 1`. -/
theorem integral_traceNorm_general_approx_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype d] [DecidableEq d]
    {q : ι → ℝ} (hq : ∀ j, 0 < q j) {ψ' : Ω → ι → d → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hmeas : AEStronglyMeasurable (fun ω ↦
      traceNorm (normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k)) μ)
    (hp2 : ∀ j, Integrable (fun ω ↦ (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ 2) μ)
    (hp2k2 : ∀ j, Integrable (fun ω ↦ (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ (2 * k - 2)) μ) :
    ∫ ω, traceNorm (normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k) ∂μ ≤
      ∑ j : ι, Real.sqrt (∫ ω, (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ 2 ∂μ) *
        Real.sqrt (1 - 2 / q j ^ (k - 1) * (∫ ω, (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ (k - 1) ∂μ) +
          1 / q j ^ (2 * k - 2) * (∫ ω, (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ (2 * k - 2) ∂μ)) := by
  let p (ω : Ω) (j : ι) : ℝ := ∑ a : d, ‖ψ' ω j a‖ ^ 2
  let g (j : ι) (ω : Ω) : ℝ := |1 - p ω j ^ (k - 1) / q j ^ (k - 1)|
  have hp_nn (ω j) : 0 ≤ p ω j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp_m (j) : AEStronglyMeasurable (fun ω ↦ p ω j) μ := by
    rw [show (fun ω ↦ p ω j) = fun ω ↦ Real.sqrt (p ω j ^ 2) from
      funext fun ω ↦ (Real.sqrt_sq (hp_nn ω j)).symm]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable (hp2 j).aestronglyMeasurable
  have hpk1 (j) : Integrable (fun ω ↦ p ω j ^ (k - 1)) μ :=
    Integrable.mono' ((integrable_const (1 : ℝ)).add (hp2k2 j))
      ((continuous_pow (k - 1)).comp_aestronglyMeasurable (hp_m j))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hp_nn ω j) _)]
        change p ω j ^ (k - 1) ≤ 1 + p ω j ^ (2 * k - 2)
        rw [show 2 * k - 2 = (k - 1) * 2 by omega, pow_mul]
        nlinarith [sq_nonneg (p ω j ^ (k - 1) - 1)])
  have hg2_eq (j ω) : g j ω ^ 2 =
      1 - 2 / q j ^ (k - 1) * p ω j ^ (k - 1) + 1 / q j ^ (2 * k - 2) * p ω j ^ (2 * k - 2) := by
    simp only [g, sq_abs]; rw [show 2 * k - 2 = (k - 1) * 2 by omega, pow_mul, pow_mul]
    field_simp [(pow_pos (hq j) (k - 1)).ne']; ring
  have hg2 (j) : Integrable (fun ω ↦ g j ω ^ 2) μ := by
    simp_rw [hg2_eq j]
    exact ((integrable_const (1 : ℝ)).sub ((hpk1 j).const_mul _)).add ((hp2k2 j).const_mul _)
  have hfg (j) : Integrable (fun ω ↦ p ω j * g j ω) μ :=
    Integrable.mono' (((hp2 j).add (hg2 j)).div_const 2)
      ((hp_m j).mul ((continuous_abs.comp (continuous_const.sub
        ((continuous_pow (k - 1)).div_const _))).comp_aestronglyMeasurable (hp_m j)))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hp_nn ω j) (abs_nonneg _))]
        change p ω j * g j ω ≤ (p ω j ^ 2 + g j ω ^ 2) / 2; nlinarith [sq_nonneg (p ω j - g j ω)])
  have hsum := integrable_finsetSum Finset.univ fun j _ ↦ hfg j
  have hnorm := Integrable.mono' hsum hmeas (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
    exact traceNorm_normalizedEnsembleMoment_sub_proxy_le q (ψ' ω) hk)
  calc ∫ ω, traceNorm (normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k) ∂μ
      ≤ ∫ ω, ∑ j : ι, p ω j * g j ω ∂μ :=
        integral_mono hnorm hsum fun ω ↦ traceNorm_normalizedEnsembleMoment_sub_proxy_le q (ψ' ω) hk
    _ = ∑ j : ι, ∫ ω, p ω j * g j ω ∂μ := integral_finsetSum Finset.univ fun j _ ↦ hfg j
    _ ≤ ∑ j : ι, Real.sqrt (∫ ω, p ω j ^ 2 ∂μ) * Real.sqrt (∫ ω, g j ω ^ 2 ∂μ) :=
        Finset.sum_le_sum fun j _ ↦ integral_mul_le_sqrt_mul_sqrt (hp2 j) (hg2 j) (hfg j)
    _ = _ := Finset.sum_congr rfl fun j _ ↦ congrArg (Real.sqrt _ * Real.sqrt ·) <| by
        simp_rw [hg2_eq j]
        rw [integral_sub_add (integrable_const _) ((hpk1 j).const_mul _) ((hp2k2 j).const_mul _),
          integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
          integral_const_mul]

/-- Identical-marginal specialization of `integral_traceNorm_general_approx_le`. -/
theorem integral_traceNorm_general_approx_ident_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype d] [DecidableEq d] {q : ι → ℝ} {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hq : ∀ j, q j = q₀) {ψ' : Ω → ι → d → ℂ} {k : ℕ} (hk : 1 ≤ k) {M2 Mk1 M2k2 : ℝ}
    (hmeas : AEStronglyMeasurable (fun ω ↦
      traceNorm (normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k)) μ)
    (hp2 : ∀ j, Integrable (fun ω ↦ (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ 2) μ)
    (hp2k2 : ∀ j, Integrable (fun ω ↦ (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ (2 * k - 2)) μ)
    (hM2 : ∀ j, ∫ ω, (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ 2 ∂μ = M2)
    (hMk1 : ∀ j, ∫ ω, (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ (k - 1) ∂μ = Mk1)
    (hM2k2 : ∀ j, ∫ ω, (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ (2 * k - 2) ∂μ = M2k2) :
    ∫ ω, traceNorm (normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k) ∂μ ≤
      (Fintype.card ι : ℝ) * Real.sqrt M2 *
        Real.sqrt (1 - 2 / q₀ ^ (k - 1) * Mk1 + 1 / q₀ ^ (2 * k - 2) * M2k2) := by
  refine (integral_traceNorm_general_approx_le (fun j ↦ by rw [hq j]; exact hq₀) hk
    hmeas hp2 hp2k2).trans_eq ?_
  simp_rw [hq, hM2, hMk1, hM2k2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Specialization of `integral_traceNorm_general_approx_le` to bipartite projected ensembles. -/
theorem integral_traceNorm_projectedMoment_sub_unnormalized_le {Ω dA dB : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA]
    [Fintype dB] {q : dB → ℝ} (hq : ∀ zB, 0 < q zB) {Ψ : Ω → dA × dB → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hmeas : AEStronglyMeasurable (fun ω ↦
      traceNorm (projectedMoment (Ψ ω) k - unnormalizedProjectedMoment q (Ψ ω) k)) μ)
    (hp2 : ∀ zB, Integrable (fun ω ↦ projOutcomeProb (Ψ ω) zB ^ 2) μ)
    (hp2k2 : ∀ zB, Integrable (fun ω ↦ projOutcomeProb (Ψ ω) zB ^ (2 * k - 2)) μ) :
    ∫ ω, traceNorm (projectedMoment (Ψ ω) k - unnormalizedProjectedMoment q (Ψ ω) k) ∂μ ≤
      ∑ zB : dB, Real.sqrt (∫ ω, projOutcomeProb (Ψ ω) zB ^ 2 ∂μ) *
        Real.sqrt (1 - 2 / q zB ^ (k - 1) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (k - 1) ∂μ) +
          1 / q zB ^ (2 * k - 2) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (2 * k - 2) ∂μ)) := by
  have heq (ω zB) : projOutcomeProb (Ψ ω) zB = ∑ a : dA, ‖condStateVec (Ψ ω) zB a‖ ^ 2 := by
    rw [projOutcomeProb_def]; simp [condStateVec_apply]
  simp_rw [← normalizedEnsembleMoment_condStateVec, ← unnormalizedProxyMoment_condStateVec, heq]
  exact integral_traceNorm_general_approx_le (ψ' := fun ω ↦ condStateVec (Ψ ω)) hq hk
    (by simpa only [normalizedEnsembleMoment_condStateVec,
      unnormalizedProxyMoment_condStateVec] using hmeas)
    (fun zB ↦ by simpa only [heq] using hp2 zB) (fun zB ↦ by simpa only [heq] using hp2k2 zB)

/-- Filtered version of `integral_traceNorm_general_approx_le` for nonnegative weights `q`
where zero-weight outcomes have `0` probability a.e. -/
theorem integral_traceNorm_general_approx_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype d] [DecidableEq d]
    {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) {ψ' : Ω → ι → d → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hzero : ∀ j, q j = 0 → ∀ᵐ ω ∂μ, ∑ a : d, ‖ψ' ω j a‖ ^ 2 = 0)
    (hmeas : AEStronglyMeasurable (fun ω ↦
      traceNorm (normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k)) μ)
    (hp2 : ∀ j, Integrable (fun ω ↦ (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ 2) μ)
    (hp2k2 : ∀ j, Integrable (fun ω ↦ (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ (2 * k - 2)) μ) :
    ∫ ω, traceNorm (normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k) ∂μ ≤
      ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < q j),
        Real.sqrt (∫ ω, (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ 2 ∂μ) *
          Real.sqrt (1 - 2 / q j ^ (k - 1) * (∫ ω, (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ (k - 1) ∂μ) +
            1 / q j ^ (2 * k - 2) * (∫ ω, (∑ a : d, ‖ψ' ω j a‖ ^ 2) ^ (2 * k - 2) ∂μ)) := by
  classical
  let s : Finset ι := Finset.univ.filter (fun j ↦ 0 < q j)
  let p (ω : Ω) (j : ι) : ℝ := ∑ a : d, ‖ψ' ω j a‖ ^ 2
  let g (j : ι) (ω : Ω) : ℝ := |1 - p ω j ^ (k - 1) / q j ^ (k - 1)|
  have hp_nn (ω j) : 0 ≤ p ω j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp_m (j) : AEStronglyMeasurable (fun ω ↦ p ω j) μ := by
    rw [show (fun ω ↦ p ω j) = fun ω ↦ Real.sqrt (p ω j ^ 2) from
      funext fun ω ↦ (Real.sqrt_sq (hp_nn ω j)).symm]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable (hp2 j).aestronglyMeasurable
  have hpk1 (j) : Integrable (fun ω ↦ p ω j ^ (k - 1)) μ :=
    Integrable.mono' ((integrable_const (1 : ℝ)).add (hp2k2 j))
      ((continuous_pow (k - 1)).comp_aestronglyMeasurable (hp_m j))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hp_nn ω j) _)]
        change p ω j ^ (k - 1) ≤ 1 + p ω j ^ (2 * k - 2)
        rw [show 2 * k - 2 = (k - 1) * 2 by omega, pow_mul]
        nlinarith [sq_nonneg (p ω j ^ (k - 1) - 1)])
  have hg2_eq (j : ι) (hj : j ∈ s) (ω : Ω) : g j ω ^ 2 =
      1 - 2 / q j ^ (k - 1) * p ω j ^ (k - 1) + 1 / q j ^ (2 * k - 2) * p ω j ^ (2 * k - 2) := by
    have hqj : 0 < q j := (Finset.mem_filter.mp hj).2
    simp only [g, sq_abs]; rw [show 2 * k - 2 = (k - 1) * 2 by omega, pow_mul, pow_mul]
    field_simp [(pow_pos hqj (k - 1)).ne']; ring
  have hg2 (j : ι) (hj : j ∈ s) : Integrable (fun ω ↦ g j ω ^ 2) μ := by
    simp_rw [hg2_eq j hj]
    exact ((integrable_const (1 : ℝ)).sub ((hpk1 j).const_mul _)).add ((hp2k2 j).const_mul _)
  have hfg (j : ι) (hj : j ∈ s) : Integrable (fun ω ↦ p ω j * g j ω) μ :=
    Integrable.mono' (((hp2 j).add (hg2 j hj)).div_const 2)
      ((hp_m j).mul ((continuous_abs.comp (continuous_const.sub
        ((continuous_pow (k - 1)).div_const _))).comp_aestronglyMeasurable (hp_m j)))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hp_nn ω j) (abs_nonneg _))]
        change p ω j * g j ω ≤ (p ω j ^ 2 + g j ω ^ 2) / 2; nlinarith [sq_nonneg (p ω j - g j ω)])
  have hae_zero : ∀ᵐ ω ∂μ, ∀ j : ι, j ∉ s → p ω j = 0 := by
    rw [ae_all_iff]
    intro j
    by_cases hjs : j ∈ s
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hjs h
    · have hq0 : q j = 0 := le_antisymm (not_lt.mp (fun h ↦ hjs (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, h⟩))) (hq j)
      filter_upwards [hzero j hq0] with ω hω _
      exact hω
  have hpt_ae : ∀ᵐ ω ∂μ,
      traceNorm (normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k) ≤
        ∑ j ∈ s, p ω j * g j ω := by
    filter_upwards [hae_zero] with ω hω
    rw [show normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k =
        ∑ j : ι, ((((p ω j : ℝ) : ℂ) ^ (1 - (k : ℤ)) - ((q j : ℂ) ^ (1 - (k : ℤ))))) •
          tensorPower k (pureStateProjector (ψ' ω j)) by
      rw [normalizedEnsembleMoment_def, unnormalizedProxyMoment_def, unnormalizedProxyMoment_def,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (sub_smul _ _ _).symm]
    refine (traceNorm_sum_le Finset.univ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < q j)]
    have hrest : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < q j),
        traceNorm (((((p ω j : ℝ) : ℂ) ^ (1 - (k : ℤ)) - ((q j : ℂ) ^ (1 - (k : ℤ))))) •
          tensorPower k (pureStateProjector (ψ' ω j))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjs : j ∉ s := fun h ↦ (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp h).2
      have hp0 : p ω j = 0 := hω j hjs
      have hvec0 : ∀ a : d, ψ' ω j a = 0 := fun a ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hp0 a (Finset.mem_univ a)
      have htp0 : tensorPower k (pureStateProjector (ψ' ω j)) = 0 := by
        ext I J
        have hk0 : (⟨0, hk⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
        rw [tensorPower_apply, Finset.prod_eq_zero hk0]
        · simp
        · simp [pureStateProjector_apply, hvec0]
      rw [htp0, smul_zero, traceNorm_zero]
    rw [hrest, add_zero]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [traceNorm_smul, traceNorm_tensorPower_pureStateProjector]
    rcases (hp_nn ω j).eq_or_lt with hp0 | hp_pos
    · change ‖(p ω j : ℂ) ^ (1 - (k : ℤ)) - (q j : ℂ) ^ (1 - (k : ℤ))‖ * p ω j ^ k ≤
        p ω j * g j ω
      rw [← hp0, zero_pow (Nat.ne_of_gt hk), mul_zero, zero_mul]
    · have hpk1_pos : 0 < p ω j ^ (k - 1) := pow_pos hp_pos (k - 1)
      rw [show ‖(p ω j : ℂ) ^ (1 - (k : ℤ)) - (q j : ℂ) ^ (1 - (k : ℤ))‖ =
          |(p ω j ^ (k - 1))⁻¹ - (q j ^ (k - 1))⁻¹| by
        rw [show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, ← Complex.ofReal_zpow,
          ← Complex.ofReal_zpow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          zpow_neg, zpow_natCast, zpow_neg, zpow_natCast],
        show p ω j ^ k = p ω j * p ω j ^ (k - 1) by
          conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one],
        show |(p ω j ^ (k - 1))⁻¹ - (q j ^ (k - 1))⁻¹| * (p ω j * p ω j ^ (k - 1)) =
          p ω j * (|(p ω j ^ (k - 1))⁻¹ - (q j ^ (k - 1))⁻¹| * |p ω j ^ (k - 1)|) by
          rw [abs_of_pos hpk1_pos]; ring,
        ← abs_mul, sub_mul, inv_mul_cancel₀ hpk1_pos.ne', inv_mul_eq_div]
  have hsum := integrable_finsetSum s fun j hj ↦ hfg j hj
  have hnorm : Integrable (fun ω ↦
      traceNorm (normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k)) μ :=
    Integrable.mono' hsum hmeas (by
      filter_upwards [hpt_ae] with ω hω
      rw [Real.norm_of_nonneg (traceNorm_nonneg _)]; exact hω)
  calc ∫ ω, traceNorm (normalizedEnsembleMoment (ψ' ω) k - unnormalizedProxyMoment q (ψ' ω) k) ∂μ
      ≤ ∫ ω, ∑ j ∈ s, p ω j * g j ω ∂μ := integral_mono_ae hnorm hsum hpt_ae
    _ = ∑ j ∈ s, ∫ ω, p ω j * g j ω ∂μ := integral_finsetSum s fun j hj ↦ hfg j hj
    _ ≤ ∑ j ∈ s, Real.sqrt (∫ ω, p ω j ^ 2 ∂μ) * Real.sqrt (∫ ω, g j ω ^ 2 ∂μ) :=
        Finset.sum_le_sum fun j hj ↦ integral_mul_le_sqrt_mul_sqrt (hp2 j) (hg2 j hj) (hfg j hj)
    _ = _ := Finset.sum_congr rfl fun j hj ↦ congrArg (Real.sqrt _ * Real.sqrt ·) <| by
        simp_rw [hg2_eq j hj]
        rw [integral_sub_add (integrable_const _) ((hpk1 j).const_mul _) ((hp2k2 j).const_mul _),
          integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
          integral_const_mul]

/-- Filtered bipartite specialization of `integral_traceNorm_general_approx_le_of_nonneg`. -/
theorem integral_traceNorm_projectedMoment_sub_unnormalized_le_of_nonneg {Ω dA dB : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA]
    [Fintype dB] {q : dB → ℝ} (hq : ∀ zB, 0 ≤ q zB) {Ψ : Ω → dA × dB → ℂ}
    {k : ℕ} (hk : 1 ≤ k) (hzero : ∀ zB, q zB = 0 → ∀ᵐ ω ∂μ, projOutcomeProb (Ψ ω) zB = 0)
    (hmeas : AEStronglyMeasurable (fun ω ↦
      traceNorm (projectedMoment (Ψ ω) k - unnormalizedProjectedMoment q (Ψ ω) k)) μ)
    (hp2 : ∀ zB, Integrable (fun ω ↦ projOutcomeProb (Ψ ω) zB ^ 2) μ)
    (hp2k2 : ∀ zB, Integrable (fun ω ↦ projOutcomeProb (Ψ ω) zB ^ (2 * k - 2)) μ) :
    ∫ ω, traceNorm (projectedMoment (Ψ ω) k - unnormalizedProjectedMoment q (Ψ ω) k) ∂μ ≤
      ∑ zB ∈ Finset.univ.filter (fun z ↦ 0 < q z),
        Real.sqrt (∫ ω, projOutcomeProb (Ψ ω) zB ^ 2 ∂μ) *
          Real.sqrt (1 - 2 / q zB ^ (k - 1) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (k - 1) ∂μ) +
            1 / q zB ^ (2 * k - 2) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (2 * k - 2) ∂μ)) := by
  have heq (ω zB) : projOutcomeProb (Ψ ω) zB = ∑ a : dA, ‖condStateVec (Ψ ω) zB a‖ ^ 2 := by
    rw [projOutcomeProb_def]; simp [condStateVec_apply]
  simp_rw [← normalizedEnsembleMoment_condStateVec, ← unnormalizedProxyMoment_condStateVec, heq]
  exact integral_traceNorm_general_approx_le_of_nonneg (ψ' := fun ω ↦ condStateVec (Ψ ω)) hq hk
    (fun zB hz ↦ by simpa only [heq] using hzero zB hz)
    (by simpa only [normalizedEnsembleMoment_condStateVec,
      unnormalizedProxyMoment_condStateVec] using hmeas)
    (fun zB ↦ by simpa only [heq] using hp2 zB) (fun zB ↦ by simpa only [heq] using hp2k2 zB)
end GeneralMomentApprox

/-! ### 2. Relative-error generator control (`lemma:projens_relerrorgens`) -/

section RelativeErrorGenerators

private def krausSum {ι m n : Type*} [Fintype ι] [Fintype m]
    (c : ι → ℝ) (V : ι → Matrix n m ℂ) (X : Matrix m m ℂ) : Matrix n n ℂ :=
  ∑ a : ι, (c a : ℂ) • (V a * X * (V a)ᴴ)

private lemma krausSum_posSemidef {ι m n : Type*} [Fintype ι] [Fintype m]
    {c : ι → ℝ} (hc : ∀ a, 0 ≤ c a) (V : ι → Matrix n m ℂ) {X : Matrix m m ℂ}
    (hX : X.PosSemidef) : (krausSum c V X).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun a _ ↦
    (hX.mul_mul_conjTranspose_same (V a)).smul (Complex.nonneg_iff.mpr ⟨hc a, rfl⟩)

private lemma krausSum_isRelativeOperatorApprox {ι m n : Type*} [Fintype ι] [Fintype m]
    {c : ι → ℝ} (hc : ∀ a, 0 ≤ c a) (V : ι → Matrix n m ℂ) {A B : Matrix m m ℂ} {ε : ℝ}
    (h : IsRelativeOperatorApprox A B ε) :
    IsRelativeOperatorApprox (krausSum c V A) (krausSum c V B) ε := by
  rw [isRelativeOperatorApprox_iff_posSemidef]
  have h1 (a) := (isRelativeOperatorApprox_iff_posSemidef ..).mp (h.conj (V a))
  refine ⟨?_, ?_⟩ <;> simp only [krausSum, Finset.smul_sum, ← Finset.sum_sub_distrib] <;>
    refine Matrix.posSemidef_sum Finset.univ fun a _ ↦ ?_
  · rw [smul_comm ((1 - ε : ℝ) : ℂ), ← smul_sub]
    exact (h1 a).1.smul (Complex.nonneg_iff.mpr ⟨hc a, rfl⟩)
  · rw [smul_comm ((1 + ε : ℝ) : ℂ), ← smul_sub]
    exact (h1 a).2.smul (Complex.nonneg_iff.mpr ⟨hc a, rfl⟩)

private lemma krausSum_ensembleMoment_entry {Ω ι d n : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype d] {μ : Measure Ω} {Ψ : Ω → d → ℂ} {r : ℕ} (c : ι → ℝ)
    (V : ι → Matrix n (Fin r → d) ℂ)
    (hint : ∀ K L, Integrable (fun ω ↦ (tensorPower r (pureStateProjector (Ψ ω))) K L) μ)
    (I J : n) :
    krausSum c V (ensembleMoment μ Ψ r) I J =
      ∫ ω, krausSum c V (tensorPower r (pureStateProjector (Ψ ω))) I J ∂μ ∧
    Integrable (fun ω ↦ krausSum c V (tensorPower r (pureStateProjector (Ψ ω))) I J) μ := by
  have hpt (X : Matrix (Fin r → d) (Fin r → d) ℂ) : krausSum c V X I J =
      ∑ a, ∑ p : (Fin r → d) × (Fin r → d),
        (c a : ℂ) * V a I p.1 * star (V a J p.2) * X p.1 p.2 := by
    rw [krausSum, Matrix.sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS := integral_sum_sum (μ := μ) (f := fun (a : ι) (p : (Fin r → d) × (Fin r → d)) ω ↦
      (c a : ℂ) * V a I p.1 * star (V a J p.2) * (tensorPower r (pureStateProjector (Ψ ω))) p.1 p.2)
    fun _ p ↦ (hint p.1 p.2).const_mul _
  simp_rw [hpt]; refine ⟨?_, hS.2⟩; rw [hS.1]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [ensembleMoment_apply, integral_const_mul]

private lemma krausSum_ensembleMoment_trace_mul {Ω ι d n : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype d] [Fintype n] {μ : Measure Ω} {Ψ : Ω → d → ℂ} {r : ℕ}
    (c : ι → ℝ) (V : ι → Matrix n (Fin r → d) ℂ) (B : Matrix n n ℂ)
    (hint : ∀ K L, Integrable (fun ω ↦ (tensorPower r (pureStateProjector (Ψ ω))) K L) μ) :
    (krausSum c V (ensembleMoment μ Ψ r) * B).trace.re =
      ∫ ω, (krausSum c V (tensorPower r (pureStateProjector (Ψ ω))) * B).trace.re ∂μ ∧
    Integrable (fun ω ↦
      (krausSum c V (tensorPower r (pureStateProjector (Ψ ω))) * B).trace.re) μ := by
  have hS := integral_sum_sum (μ := μ)
    (f := fun (I J : n) ω ↦ krausSum c V (tensorPower r (pureStateProjector (Ψ ω))) I J * B J I)
    fun I J ↦ (krausSum_ensembleMoment_entry c V hint I J).2.mul_const _
  have hintC : Integrable (fun ω ↦
      (krausSum c V (tensorPower r (pureStateProjector (Ψ ω))) * B).trace) μ := by
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using hS.2
  have hC : (krausSum c V (ensembleMoment μ Ψ r) * B).trace =
      ∫ ω, (krausSum c V (tensorPower r (pureStateProjector (Ψ ω))) * B).trace ∂μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [hS.1]
    exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ by
      rw [(krausSum_ensembleMoment_entry c V hint I J).1, integral_mul_const]
  exact ⟨by rw [hC]; exact (Complex.reCLM.integral_comp_comm hintC).symm,
    Complex.reCLM.integrable_comp hintC⟩

/-- Every entrywise-integrable `ensembleMoment μ ψ k` is positive semidefinite. -/
theorem posSemidef_ensembleMoment {Ω d : Type*} [MeasurableSpace Ω] [Finite d]
    {μ : Measure Ω} {ψ : Ω → d → ℂ} {k : ℕ}
    (hint : ∀ I J : Fin k → d,
      Integrable (fun ω ↦ (tensorPower k (pureStateProjector (ψ ω))) I J) μ) :
    (ensembleMoment μ ψ k).PosSemidef := by
  let _ := Fintype.ofFinite d; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_ensembleMoment μ ψ k, fun x ↦ ?_⟩
  let qf (ω : Ω) : ℂ := star x ⬝ᵥ (tensorPower k (pureStateProjector (ψ ω))).mulVec x
  have hS := integral_sum_sum (μ := μ) (f := fun (I J : Fin k → d) ω ↦
      star (x I) * ((tensorPower k (pureStateProjector (ψ ω))) I J * x J))
    fun I J ↦ ((hint I J).mul_const (x J)).const_mul (star (x I))
  have hint_q : Integrable qf μ := by
    simpa only [qf, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum] using hS.2
  have hquad : star x ⬝ᵥ (ensembleMoment μ ψ k).mulVec x = ∫ ω, qf ω ∂μ := by
    simp only [qf, dotProduct, Matrix.mulVec, ensembleMoment_apply, Pi.star_apply, Finset.mul_sum]
    rw [hS.1]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [integral_const_mul, integral_mul_const]
  have hpt (ω) := Complex.nonneg_iff.mp
    ((posSemidef_tensorPower k (posSemidef_pureStateProjector (ψ ω))).dotProduct_mulVec_nonneg x)
  rw [hquad, Complex.nonneg_iff]
  exact ⟨by rw [show (∫ ω, qf ω ∂μ).re = ∫ ω, (qf ω).re ∂μ from
              (Complex.reCLM.integral_comp_comm hint_q).symm]
            exact integral_nonneg fun ω ↦ (hpt ω).1,
         by rw [show (∫ ω, qf ω ∂μ).im = ∫ ω, (qf ω).im ∂μ from
              (Complex.imCLM.integral_comp_comm hint_q).symm]
            exact (integral_eq_zero_of_ae (Filter.Eventually.of_forall
              fun ω ↦ (hpt ω).2.symm)).symm⟩

private def tailComb {d : Type*} {l m : ℕ} (hlm : l ≤ m) (I : Fin l → d)
    (K : Fin (m - l) → d) : Fin m → d :=
  fun t ↦ Sum.elim I K (((finSumFinEquiv (m := l) (n := m - l)).trans
    (finCongr (Nat.add_sub_of_le hlm))).symm t)

private lemma krausSum_tail_ensembleMoment {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {μ : Measure Ω} {Ψ : Ω → d → ℂ} {l m : ℕ} (hlm : l ≤ m)
    (hnorm : ∀ ω, ∑ a : d, ‖Ψ ω a‖ ^ 2 = 1)
    (hint : ∀ I J, Integrable (fun ω ↦ (tensorPower m (pureStateProjector (Ψ ω))) I J) μ) :
    krausSum (fun _ ↦ (1 : ℝ)) (fun K : Fin (m - l) → d ↦
      Matrix.of fun (I : Fin l → d) (J : Fin m → d) ↦ if J = tailComb hlm I K then (1 : ℂ) else 0)
      (ensembleMoment μ Ψ m) = ensembleMoment μ Ψ l ∧
    ∀ I₁ I₂ : Fin l → d,
      Integrable (fun ω ↦ (tensorPower l (pureStateProjector (Ψ ω))) I₁ I₂) μ := by
  let V : (Fin (m - l) → d) → Matrix (Fin l → d) (Fin m → d) ℂ :=
    fun K ↦ Matrix.of fun I J ↦ if J = tailComb hlm I K then 1 else 0
  let e := (finSumFinEquiv (m := l) (n := m - l)).trans (finCongr (Nat.add_sub_of_le hlm))
  have hpt (ω : Ω) (I₁ I₂ : Fin l → d) :
      krausSum (fun _ ↦ (1 : ℝ)) V (tensorPower m (pureStateProjector (Ψ ω))) I₁ I₂ =
        (tensorPower l (pureStateProjector (Ψ ω))) I₁ I₂ := by
    have htr : ∑ a : d, pureStateProjector (Ψ ω) a a = 1 := by
      change (pureStateProjector (Ψ ω)).trace = 1; rw [trace_pureStateProjector]
      simp_rw [← Complex.ofReal_pow]; rw [← Complex.ofReal_sum, hnorm ω, Complex.ofReal_one]
    have hsp (K) : (tensorPower m (pureStateProjector (Ψ ω)))
        (tailComb hlm I₁ K) (tailComb hlm I₂ K) =
        (tensorPower l (pureStateProjector (Ψ ω))) I₁ I₂ *
          ∏ j, pureStateProjector (Ψ ω) (K j) (K j) := by
      rw [tensorPower_apply, ← Equiv.prod_comp e, Fintype.prod_sum_type, tensorPower_apply]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ by simp [tailComb, e])
        (Finset.prod_congr rfl fun _ _ ↦ by simp [tailComb, e])
    rw [krausSum, show (∑ K : Fin (m - l) → d,
        ((1 : ℝ) : ℂ) • (V K * tensorPower m (pureStateProjector (Ψ ω)) * (V K)ᴴ)) I₁ I₂ =
        ∑ K, (tensorPower m (pureStateProjector (Ψ ω))) (tailComb hlm I₁ K) (tailComb hlm I₂ K) by
      rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [V, Matrix.mul_apply]]
    simp_rw [hsp]; rw [← Finset.mul_sum, show (∑ K : Fin (m - l) → d,
        ∏ j, pureStateProjector (Ψ ω) (K j) (K j)) = 1 by
      rw [← Fintype.prod_sum (fun (_ : Fin (m - l)) a ↦ pureStateProjector (Ψ ω) a a)]
      simp_rw [htr]; exact Finset.prod_const_one, mul_one]
  refine ⟨?_, fun I₁ I₂ ↦ by
      rw [show (fun ω ↦ (tensorPower l (pureStateProjector (Ψ ω))) I₁ I₂) = _ from
        funext fun ω ↦ (hpt ω I₁ I₂).symm]
      exact (krausSum_ensembleMoment_entry (fun _ ↦ 1) V hint I₁ I₂).2⟩
  ext I₁ I₂
  rw [(krausSum_ensembleMoment_entry (fun _ ↦ 1) V hint I₁ I₂).1, ensembleMoment_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ hpt ω I₁ I₂)

/-- Partial tracing trailing tensor copies preserves relative operator approximation for `l ≤ m`. -/
theorem isRelativeOperatorApprox_ensembleMoment_of_le {Ω₁ Ω₂ d : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype d]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {Ψ₁ : Ω₁ → d → ℂ} {Ψ₂ : Ω₂ → d → ℂ}
    {l m : ℕ} (hlm : l ≤ m) {ε : ℝ}
    (hnorm1 : ∀ ω, ∑ a : d, ‖Ψ₁ ω a‖ ^ 2 = 1) (hnorm2 : ∀ ω, ∑ a : d, ‖Ψ₂ ω a‖ ^ 2 = 1)
    (hm : IsRelativeOperatorApprox (ensembleMoment μ₂ Ψ₂ m) (ensembleMoment μ₁ Ψ₁ m) ε)
    (hint1 : ∀ I J : Fin m → d,
      Integrable (fun ω ↦ (tensorPower m (pureStateProjector (Ψ₁ ω))) I J) μ₁)
    (hint2 : ∀ I J : Fin m → d,
      Integrable (fun ω ↦ (tensorPower m (pureStateProjector (Ψ₂ ω))) I J) μ₂) :
    IsRelativeOperatorApprox (ensembleMoment μ₂ Ψ₂ l) (ensembleMoment μ₁ Ψ₁ l) ε := by
  classical
  rw [← (krausSum_tail_ensembleMoment hlm hnorm1 hint1).1,
    ← (krausSum_tail_ensembleMoment hlm hnorm2 hint2).1]
  exact krausSum_isRelativeOperatorApprox (fun _ ↦ zero_le_one) _ hm

private def projSelector (dA : Type*) {dB : Type*} [DecidableEq dA] [DecidableEq dB] {k : ℕ}
    (z : Fin k → dB) : Matrix (Fin k → dA) (Fin k → dA × dB) ℂ :=
  Matrix.of fun I J ↦ if J = (fun r ↦ (I r, z r)) then 1 else 0

private lemma projSelector_conj_apply {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {k : ℕ} (z : Fin k → dB)
    (X : Matrix (Fin k → dA × dB) (Fin k → dA × dB) ℂ) (I₁ I₂ : Fin k → dA) :
    (projSelector dA z * X * (projSelector dA z)ᴴ) I₁ I₂ =
      X (fun r ↦ (I₁ r, z r)) (fun r ↦ (I₂ r, z r)) := by simp [projSelector, Matrix.mul_apply]

private lemma trace_projSelector_const_ensembleMoment {Ω dA dB : Type*} [MeasurableSpace Ω]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] {μ : Measure Ω}
    {Ψ : Ω → dA × dB → ℂ} {l : ℕ} (zB : dB)
    (hint : ∀ I, Integrable (fun ω ↦ (tensorPower l (pureStateProjector (Ψ ω))) I I) μ) :
    (projSelector dA (fun _ : Fin l ↦ zB) * ensembleMoment μ Ψ l *
        (projSelector dA (fun _ : Fin l ↦ zB))ᴴ).trace.re =
      ∫ ω, projOutcomeProb (Ψ ω) zB ^ l ∂μ := by
  have hC : (projSelector dA (fun _ : Fin l ↦ zB) * ensembleMoment μ Ψ l *
      (projSelector dA (fun _ : Fin l ↦ zB))ᴴ).trace =
      ∫ ω, ((projOutcomeProb (Ψ ω) zB ^ l : ℝ) : ℂ) ∂μ := by
    simp only [Matrix.trace, Matrix.diag_apply, projSelector_conj_apply, ensembleMoment_apply]
    rw [← integral_finsetSum Finset.univ fun I _ ↦ hint (fun r ↦ (I r, zB))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only
    rw [show (∑ I : Fin l → dA, (tensorPower l (pureStateProjector (Ψ ω)))
        (fun r ↦ (I r, zB)) (fun r ↦ (I r, zB))) =
        (tensorPower l (condBlockProjector (Ψ ω) zB)).trace by
          simp [Matrix.trace, tensorPower_apply],
      trace_tensorPower, trace_condBlockProjector, Complex.ofReal_pow]
  rw [hC, integral_complex_ofReal, Complex.ofReal_re]

/-- Relative operator approximation of `l`-th moments gives `(1 ± ε)` control on `E[p(z_B)^l]`. -/
theorem isRelativeOperatorApprox_projOutcomeProb_pow {Ω₁ Ω₂ dA dB : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype dA] [Finite dB]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {Ψ₁ : Ω₁ → dA × dB → ℂ} {Ψ₂ : Ω₂ → dA × dB → ℂ}
    {l : ℕ} {ε : ℝ}
    (hl : IsRelativeOperatorApprox (ensembleMoment μ₂ Ψ₂ l) (ensembleMoment μ₁ Ψ₁ l) ε)
    (hint1 : ∀ I : Fin l → dA × dB,
      Integrable (fun ω ↦ (tensorPower l (pureStateProjector (Ψ₁ ω))) I I) μ₁)
    (hint2 : ∀ I : Fin l → dA × dB,
      Integrable (fun ω ↦ (tensorPower l (pureStateProjector (Ψ₂ ω))) I I) μ₂) (zB : dB) :
    (1 - ε) * (∫ ω, projOutcomeProb (Ψ₁ ω) zB ^ l ∂μ₁) ≤
        ∫ ω, projOutcomeProb (Ψ₂ ω) zB ^ l ∂μ₂ ∧
      ∫ ω, projOutcomeProb (Ψ₂ ω) zB ^ l ∂μ₂ ≤
        (1 + ε) * (∫ ω, projOutcomeProb (Ψ₁ ω) zB ^ l ∂μ₁) := by
  classical
  let _ := Fintype.ofFinite dB
  have hrel := (isRelativeOperatorApprox_iff_posSemidef ..).mp
    (hl.conj (projSelector dA (fun _ : Fin l ↦ zB)))
  have h1 := (Complex.nonneg_iff.mp hrel.1.trace_nonneg).1
  have h2 := (Complex.nonneg_iff.mp hrel.2.trace_nonneg).1
  simp only [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.re_ofReal_mul,
    smul_eq_mul, trace_projSelector_const_ensembleMoment zB hint1,
    trace_projSelector_const_ensembleMoment zB hint2] at h1 h2
  exact ⟨by linarith, by linarith⟩

private def twoBlockEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  (finSumFinEquiv (m := k) (n := k)).trans (finCongr (two_mul k).symm)
private def blockSwap (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  (twoBlockEquiv k).symm.trans ((Equiv.sumComm (Fin k) (Fin k)).trans (twoBlockEquiv k))
private def twoBlockCoeff {dB : Type*} (q : dB → ℝ) (k : ℕ) (p : dB × dB) : ℝ :=
  q p.1 ^ (1 - (k : ℤ)) * q p.2 ^ (1 - (k : ℤ))
private def twoBlockProj (dA : Type*) {dB : Type*} [DecidableEq dA] [DecidableEq dB] (k : ℕ)
    (p : dB × dB) : Matrix (Fin (2 * k) → dA) (Fin (2 * k) → dA × dB) ℂ :=
  projSelector dA fun r ↦ Sum.elim (fun _ ↦ p.1) (fun _ ↦ p.2) ((twoBlockEquiv k).symm r)

private lemma trace_twoBlock_identities {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (q : dB → ℝ) (k : ℕ) (ψ : dA × dB → ℂ) :
    (krausSum (twoBlockCoeff q k) (twoBlockProj dA k)
        (tensorPower (2 * k) (pureStateProjector ψ)) *
        Matrix.replicaPerm (d := dA) (blockSwap k)).trace =
      (unnormalizedProjectedMoment q ψ k * unnormalizedProjectedMoment q ψ k).trace ∧
    (krausSum (twoBlockCoeff q k) (twoBlockProj dA k)
        (tensorPower (2 * k) (pureStateProjector ψ))).trace.re =
      (∑ zB : dB, q zB ^ (1 - (k : ℤ)) * projOutcomeProb ψ zB ^ k) ^ 2 := by
  let P (z₁ z₂ : dB) := twoBlockProj dA k (z₁, z₂) *
    tensorPower (2 * k) (pureStateProjector ψ) * (twoBlockProj dA k (z₁, z₂))ᴴ
  let eFun : (Fin k → dA) × (Fin k → dA) ≃ (Fin (2 * k) → dA) :=
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) dA).symm.trans
      (Equiv.arrowCongr (twoBlockEquiv k) (Equiv.refl dA))
  have hinv (r) : blockSwap k (blockSwap k r) = r := by simp [blockSwap]
  have hentry (z₁ z₂ I J) : P z₁ z₂ I J =
      (tensorPower k (condBlockProjector ψ z₁)) (fun i ↦ I (twoBlockEquiv k (Sum.inl i)))
          (fun i ↦ J (twoBlockEquiv k (Sum.inl i))) *
        (tensorPower k (condBlockProjector ψ z₂)) (fun i ↦ I (twoBlockEquiv k (Sum.inr i)))
          (fun i ↦ J (twoBlockEquiv k (Sum.inr i))) := by
    rw [show P z₁ z₂ I J = _ from projSelector_conj_apply _ _ I J, tensorPower_apply,
      ← Equiv.prod_comp (twoBlockEquiv k), Fintype.prod_sum_type,
      tensorPower_apply, tensorPower_apply]; simp
  have hswap (z₁ z₂) : (P z₁ z₂ * Matrix.replicaPerm (d := dA) (blockSwap k)).trace =
      (tensorPower k (condBlockProjector ψ z₁) *
        tensorPower k (condBlockProjector ψ z₂)).trace := by
    rw [show (P z₁ z₂ * Matrix.replicaPerm (d := dA) (blockSwap k)).trace =
        ∑ I, P z₁ z₂ I (fun r ↦ I (blockSwap k r)) by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.replicaPerm_apply,
        mul_ite, mul_one, mul_zero]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hiff (J : Fin (2 * k) → dA) :
          ((fun r ↦ J (blockSwap k r)) = I) ↔ J = (fun r ↦ I (blockSwap k r)) :=
        ⟨fun h ↦ funext fun r ↦ by simpa [hinv] using congrFun h (blockSwap k r),
          fun h ↦ funext fun r ↦ by rw [h]; exact congrArg I (hinv r)⟩
      simp [hiff], ← Equiv.sum_comp eFun, Fintype.sum_prod_type]
    conv_rhs => rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun I₁ _ ↦ Finset.sum_congr rfl fun I₂ _ ↦ ?_
    rw [hentry]; simp [eFun, blockSwap]
  have htr (z₁ z₂) : (P z₁ z₂).trace =
      ((projOutcomeProb ψ z₁ : ℂ) ^ k) * ((projOutcomeProb ψ z₂ : ℂ) ^ k) := by
    rw [Matrix.trace, ← Equiv.sum_comp eFun, Fintype.sum_prod_type]
    simp_rw [Matrix.diag_apply, hentry, show ∀ I₁ I₂,
        (fun i ↦ eFun (I₁, I₂) (twoBlockEquiv k (Sum.inl i))) = I₁ from
        fun _ _ ↦ funext fun _ ↦ by simp [eFun],
      show ∀ I₁ I₂, (fun i ↦ eFun (I₁, I₂) (twoBlockEquiv k (Sum.inr i))) = I₂ from
        fun _ _ ↦ funext fun _ ↦ by simp [eFun], ← Finset.mul_sum, ← Finset.sum_mul]
    change (tensorPower k (condBlockProjector ψ z₁)).trace *
        (tensorPower k (condBlockProjector ψ z₂)).trace = _
    rw [trace_tensorPower, trace_tensorPower, trace_condBlockProjector, trace_condBlockProjector]
  refine ⟨?_, ?_⟩
  · simp only [krausSum, Fintype.sum_prod_type, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, unnormalizedProjectedMoment_def, Finset.mul_sum,
      Matrix.mul_smul, twoBlockCoeff]
    refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ ?_
    change ((q z₁ ^ (1 - (k : ℤ)) * q z₂ ^ (1 - (k : ℤ)) : ℝ) : ℂ) *
        (P z₁ z₂ * Matrix.replicaPerm (d := dA) (blockSwap k)).trace = _
    rw [hswap, Matrix.trace_mul_comm (tensorPower k (condBlockProjector ψ z₂))]; push_cast; ring
  · rw [show (krausSum (twoBlockCoeff q k) (twoBlockProj dA k)
        (tensorPower (2 * k) (pureStateProjector ψ))).trace =
        (((∑ zB : dB, q zB ^ (1 - (k : ℤ)) * projOutcomeProb ψ zB ^ k) ^ 2 : ℝ) : ℂ) by
      simp only [krausSum, Fintype.sum_prod_type, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        sq, Finset.sum_mul, Finset.mul_sum, twoBlockCoeff, Complex.ofReal_mul, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ ?_
      change (((q z₁ ^ (1 - (k : ℤ)) : ℝ) : ℂ) * ((q z₂ ^ (1 - (k : ℤ)) : ℝ) : ℂ)) *
          (P z₁ z₂).trace = _
      rw [htr]; push_cast; ring, Complex.ofReal_re]

private lemma phi_kraus_eq {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] (q : dB → ℝ) (k : ℕ) (ψ : dA × dB → ℂ) :
    krausSum (fun zB ↦ q zB ^ (1 - (k : ℤ))) (fun zB ↦ projSelector dA (fun _ : Fin k ↦ zB))
      (tensorPower k (pureStateProjector ψ)) = unnormalizedProjectedMoment q ψ k := by
  ext I J; simp [krausSum, Matrix.sum_apply, projSelector_conj_apply, tensorPower_apply,
    Complex.ofReal_zpow]

private lemma integral_hsNorm_sub_sq_expand {Ω dA dB : Type*} [MeasurableSpace Ω]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Ψ : Ω → dA × dB → ℂ} (q : dB → ℝ) (k : ℕ)
    {M : Matrix (Fin k → dA) (Fin k → dA) ℂ} (hM : M.IsHermitian)
    (hintk : ∀ I J, Integrable (fun ω ↦ (tensorPower k (pureStateProjector (Ψ ω))) I J) μ)
    (hint2k : ∀ I J, Integrable (fun ω ↦ (tensorPower (2 * k) (pureStateProjector (Ψ ω))) I J) μ) :
    ∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ^ 2 ∂μ =
      (krausSum (twoBlockCoeff q k) (twoBlockProj dA k) (ensembleMoment μ Ψ (2 * k)) *
        Matrix.replicaPerm (d := dA) (blockSwap k)).trace.re -
        2 * (krausSum (fun zB ↦ q zB ^ (1 - (k : ℤ)))
          (fun zB ↦ projSelector dA (fun _ : Fin k ↦ zB))
          (ensembleMoment μ Ψ k) * M).trace.re + (M * M).trace.re := by
  have hlin := krausSum_ensembleMoment_trace_mul (fun zB ↦ q zB ^ (1 - (k : ℤ)))
    (fun zB ↦ projSelector dA (fun _ : Fin k ↦ zB)) M hintk
  have hqd := krausSum_ensembleMoment_trace_mul (twoBlockCoeff q k) (twoBlockProj dA k)
    (Matrix.replicaPerm (d := dA) (blockSwap k)) hint2k
  simp_rw [phi_kraus_eq] at hlin; simp_rw [fun ω ↦ (trace_twoBlock_identities q k (Ψ ω)).1] at hqd
  have hpt (ω) : hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ^ 2 =
      (unnormalizedProjectedMoment q (Ψ ω) k * unnormalizedProjectedMoment q (Ψ ω) k).trace.re -
        2 * (unnormalizedProjectedMoment q (Ψ ω) k * M).trace.re + (M * M).trace.re := by
    rw [hsNorm_sq_of_isHermitian ((isHermitian_unnormalizedProjectedMoment q (Ψ ω) k).sub hM)]
    set A := unnormalizedProjectedMoment q (Ψ ω) k
    rw [show ((A - M) * (A - M)).trace =
        (A * A).trace - (2 : ℂ) * (A * M).trace + (M * M).trace by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_mul_comm M A]; ring]; simp [two_mul]
  simp_rw [hpt]
  rw [integral_sub_add hqd.2 (hlin.2.const_mul 2) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hlin.1, hqd.1]

section ProjEnsRelError
variable {Ω₁ Ω₂ dA dB : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
  [Fintype dA] [DecidableEq dA] [Fintype dB] {Ψ₁ : Ω₁ → dA × dB → ℂ} {Ψ₂ : Ω₂ → dA × dB → ℂ}
  {q : dB → ℝ} {k : ℕ} {M : Matrix (Fin k → dA) (Fin k → dA) ℂ} {ε : ℝ}

/-- Relative-error control for unnormalized projected ensembles (`lemma:projens_relerrorgens`). -/
theorem projens_relerrorgens_bound (hq : ∀ zB, 0 ≤ q zB) (hM : M.PosSemidef)
    (hk : IsRelativeOperatorApprox (ensembleMoment μ₂ Ψ₂ k) (ensembleMoment μ₁ Ψ₁ k) ε)
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ₂ Ψ₂ (2 * k))
      (ensembleMoment μ₁ Ψ₁ (2 * k)) ε)
    (hint1_k : ∀ I J : Fin k → dA × dB,
      Integrable (fun ω ↦ (tensorPower k (pureStateProjector (Ψ₁ ω))) I J) μ₁)
    (hint2_k : ∀ I J : Fin k → dA × dB,
      Integrable (fun ω ↦ (tensorPower k (pureStateProjector (Ψ₂ ω))) I J) μ₂)
    (hint1_2k : ∀ I J : Fin (2 * k) → dA × dB,
      Integrable (fun ω ↦ (tensorPower (2 * k) (pureStateProjector (Ψ₁ ω))) I J) μ₁)
    (hint2_2k : ∀ I J : Fin (2 * k) → dA × dB,
      Integrable (fun ω ↦ (tensorPower (2 * k) (pureStateProjector (Ψ₂ ω))) I J) μ₂) :
    |(∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ₁ ω) k - M) ^ 2 ∂μ₁) -
      (∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ₂ ω) k - M) ^ 2 ∂μ₂)| ≤
      ε * (2 * (∫ ω, (unnormalizedProjectedMoment q (Ψ₁ ω) k * M).trace.re ∂μ₁) +
        ∫ ω, (∑ zB : dB, q zB ^ (1 - (k : ℤ)) * projOutcomeProb (Ψ₁ ω) zB ^ k) ^ 2 ∂μ₁) := by
  classical
  let cΦ (zB : dB) : ℝ := q zB ^ (1 - (k : ℤ))
  let VΦ (zB : dB) := projSelector dA (fun _ : Fin k ↦ zB)
  let cN := twoBlockCoeff q k; let VN := twoBlockProj dA (dB := dB) k
  let τ := Matrix.replicaPerm (d := dA) (blockSwap k)
  set Φ₁ := krausSum cΦ VΦ (ensembleMoment μ₁ Ψ₁ k)
  set Φ₂ := krausSum cΦ VΦ (ensembleMoment μ₂ Ψ₂ k)
  set N₁ := krausSum cN VN (ensembleMoment μ₁ Ψ₁ (2 * k))
  set N₂ := krausSum cN VN (ensembleMoment μ₂ Ψ₂ (2 * k))
  have hcΦ : ∀ zB, 0 ≤ cΦ zB := fun zB ↦ zpow_nonneg (hq zB) _
  have hcN : ∀ p, 0 ≤ cN p := fun p ↦ mul_nonneg (zpow_nonneg (hq p.1) _) (zpow_nonneg (hq p.2) _)
  have hΦ_rel := (isRelativeOperatorApprox_iff_posSemidef ..).mp
    (krausSum_isRelativeOperatorApprox hcΦ VΦ hk)
  have hlin : |(Φ₁ * M).trace.re - (Φ₂ * M).trace.re| ≤ ε * (Φ₁ * M).trace.re := by
    have hmul_nn {X : Matrix (Fin k → dA) (Fin k → dA) ℂ} (hX : X.PosSemidef) :
        0 ≤ (X * M).trace.re := by
      rw [show (X * M).trace = (sqrtDensity M * X * (sqrtDensity M)ᴴ).trace by
        rw [conjTranspose_sqrtDensity, Matrix.trace_mul_cycle, sqrtDensity_mul_self hM,
          Matrix.trace_mul_comm]]
      exact (Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same (sqrtDensity M)).trace_nonneg).1
    have h1 := hmul_nn hΦ_rel.1; have h2 := hmul_nn hΦ_rel.2
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, Complex.re_ofReal_mul, smul_eq_mul] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hτ_op : opNorm τ ≤ 1 := by
    rw [opNorm_def, Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [one_mul] using le_of_eq (ContinuousLinearMap.norm_map_of_mem_unitary
        (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin (2 * k) → dA) (𝕜 := ℂ))
          (Matrix.replicaPerm_mem_unitaryGroup (d := dA) (blockSwap k))) x)
  have hqd : |(N₁ * τ).trace.re - (N₂ * τ).trace.re| ≤ ε * N₁.trace.re :=
    calc _ = |(((N₁ - N₂) * τ).trace).re| := by
          rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      _ ≤ ‖((N₁ - N₂) * τ).trace‖ := Complex.abs_re_le_norm _
      _ ≤ traceNorm (N₁ - N₂) * opNorm τ := norm_trace_mul_le_traceNorm_mul_opNorm _ _
      _ ≤ traceNorm (N₁ - N₂) * 1 := mul_le_mul_of_nonneg_left hτ_op (traceNorm_nonneg _)
      _ = traceNorm (N₂ - N₁) := by rw [mul_one, traceNorm_sub_comm]
      _ ≤ ε * N₁.trace.re := traceNorm_sub_le_of_isRelativeOperatorApprox
          (krausSum_isRelativeOperatorApprox hcN VN h2k)
          (krausSum_posSemidef hcN VN (posSemidef_ensembleMoment hint1_2k))
  have hΦ1_eq := (krausSum_ensembleMoment_trace_mul cΦ VΦ M hint1_k).1
  simp_rw [cΦ, VΦ, phi_kraus_eq] at hΦ1_eq
  have hN1_tr := (krausSum_ensembleMoment_trace_mul cN VN 1 hint1_2k).1
  simp_rw [Matrix.mul_one, cN, VN, fun ω ↦ (trace_twoBlock_identities q k (Ψ₁ ω)).2] at hN1_tr
  rw [integral_hsNorm_sub_sq_expand q k hM.isHermitian hint1_k hint1_2k,
    integral_hsNorm_sub_sq_expand q k hM.isHermitian hint2_k hint2_2k, ← hΦ1_eq, ← hN1_tr]
  change |((N₁ * τ).trace.re - 2 * (Φ₁ * M).trace.re + (M * M).trace.re) -
      ((N₂ * τ).trace.re - 2 * (Φ₂ * M).trace.re + (M * M).trace.re)| ≤
    ε * (2 * (Φ₁ * M).trace.re + N₁.trace.re)
  have htri : |((N₁ * τ).trace.re - (N₂ * τ).trace.re) +
      (-2) * ((Φ₁ * M).trace.re - (Φ₂ * M).trace.re)| ≤
      |(N₁ * τ).trace.re - (N₂ * τ).trace.re| + 2 * |(Φ₁ * M).trace.re - (Φ₂ * M).trace.re| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul]; norm_num)
  rw [show ((N₁ * τ).trace.re - 2 * (Φ₁ * M).trace.re + (M * M).trace.re) -
      ((N₂ * τ).trace.re - 2 * (Φ₂ * M).trace.re + (M * M).trace.re) =
      ((N₁ * τ).trace.re - (N₂ * τ).trace.re) +
        (-2) * ((Φ₁ * M).trace.re - (Φ₂ * M).trace.re) by ring]
  linarith

/-- Normalized-state specialization of `projens_relerrorgens_bound` from `2k`-moment closeness. -/
theorem projens_relerrorgens_bound_of_unit (hq : ∀ zB, 0 ≤ q zB) (hM : M.PosSemidef)
    (hnorm1 : ∀ ω, ∑ p : dA × dB, ‖Ψ₁ ω p‖ ^ 2 = 1)
    (hnorm2 : ∀ ω, ∑ p : dA × dB, ‖Ψ₂ ω p‖ ^ 2 = 1)
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ₂ Ψ₂ (2 * k))
      (ensembleMoment μ₁ Ψ₁ (2 * k)) ε)
    (hint1_2k : ∀ I J : Fin (2 * k) → dA × dB,
      Integrable (fun ω ↦ (tensorPower (2 * k) (pureStateProjector (Ψ₁ ω))) I J) μ₁)
    (hint2_2k : ∀ I J : Fin (2 * k) → dA × dB,
      Integrable (fun ω ↦ (tensorPower (2 * k) (pureStateProjector (Ψ₂ ω))) I J) μ₂) :
    |(∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ₁ ω) k - M) ^ 2 ∂μ₁) -
      (∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ₂ ω) k - M) ^ 2 ∂μ₂)| ≤
      ε * (2 * (∫ ω, (unnormalizedProjectedMoment q (Ψ₁ ω) k * M).trace.re ∂μ₁) +
        ∫ ω, (∑ zB : dB, q zB ^ (1 - (k : ℤ)) * projOutcomeProb (Ψ₁ ω) zB ^ k) ^ 2 ∂μ₁) := by
  classical
  exact projens_relerrorgens_bound hq hM
    (isRelativeOperatorApprox_ensembleMoment_of_le (by omega) hnorm1 hnorm2 h2k hint1_2k hint2_2k)
    h2k (krausSum_tail_ensembleMoment (by omega) hnorm1 hint1_2k).2
    (krausSum_tail_ensembleMoment (by omega) hnorm2 hint2_2k).2 hint1_2k hint2_2k
end ProjEnsRelError
end RelativeErrorGenerators

/-! ### 3. Haar overlap moments, permutation trace bounds, and `lemma:mom_bound` -/

section HaarOverlapMoments
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Exact `k`-th Haar overlap moment `\mathbb{E}_{\phi}[p_\sigma(\phi)^k]`. -/
theorem integral_scroogeOverlap_pow [Nonempty d] {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) (k : ℕ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, scroogeOverlap σ φ.val.ofLp ^ k
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) =
      ((tensorPower k σ * Matrix.haarStateMoment d k).trace).re := by
  set S := tensorPower k σ; set μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  have hint_tp (K L) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (tensorPower k (pureStateProjector φ.val.ofLp)) K L) μS :=
    (show Continuous _ by
      simp_rw [tensorPower_apply, pureStateProjector_apply]
      exact continuous_finsetProd _ fun r _ ↦
        ((EuclideanSpace.proj (K r)).continuous.comp continuous_subtype_val).mul
          (continuous_star.comp ((EuclideanSpace.proj (L r)).continuous.comp
            continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhaar (K L) : ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
      (tensorPower k (pureStateProjector φ.val.ofLp)) K L ∂μS = Matrix.haarStateMoment d k K L := by
    simpa only [Matrix.of_apply, tensorPower_apply, pureStateProjector_apply] using congrFun
      (congrFun (Matrix.integral_uniformSphereMeasure_tensorPower_pureState (d := d) k) K) L
  have hov (ψ : d → ℂ) : (scroogeOverlap σ ψ : ℂ) = (σ * pureStateProjector ψ).trace := by
    have hstar : star (σ * pureStateProjector ψ).trace = (σ * pureStateProjector ψ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hσ.eq,
        (isHermitian_pureStateProjector ψ).eq, Matrix.trace_mul_comm]
    rw [scroogeOverlap_eq_re_trace_mul]; exact Complex.ext rfl (by
      have him := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him; simp only [Complex.ofReal_im]; linarith)
  have hpt (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
      ((scroogeOverlap σ φ.val.ofLp ^ k : ℝ) : ℂ) =
        ∑ I, ∑ J, S I J * (tensorPower k (pureStateProjector φ.val.ofLp)) J I := by
    rw [Complex.ofReal_pow, hov, ← trace_tensorPower, ← tensorPower_mul]
    simp [S, Matrix.trace, Matrix.mul_apply]
  have hS := integral_sum_sum (μ := μS) (f := fun (I J : Fin k → d)
      (φ : sphere (0 : EuclideanSpace ℂ d) 1) ↦
    S I J * (tensorPower k (pureStateProjector φ.val.ofLp)) J I) fun I J ↦ (hint_tp J I).const_mul _
  have hC : ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
      ((scroogeOverlap σ φ.val.ofLp ^ k : ℝ) : ℂ) ∂μS = (S * Matrix.haarStateMoment d k).trace := by
    simp_rw [hpt]; rw [hS.1]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ by
      rw [integral_const_mul, hhaar J I]
  rw [integral_complex_ofReal] at hC; simpa [S] using congrArg Complex.re hC

/-- Permutation-sum representation of `k! D_k \mathbb{E}[p_\sigma(\phi)^k]`. -/
theorem factorial_mul_symSubspaceDim_mul_integral_scroogeOverlap_pow [Nonempty d]
    {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) (k : ℕ) :
    (k.factorial * Matrix.symSubspaceDim (Fintype.card d) k : ℝ) *
        (∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, scroogeOverlap σ φ.val.ofLp ^ k
          ∂uniformSphereMeasure (EuclideanSpace ℂ d)) =
      ∑ π : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := d) π * tensorPower k σ).trace).re := by
  rw [integral_scroogeOverlap_pow hσ k, Matrix.haarStateMoment_def, Matrix.symSubspaceProj_def,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, smul_eq_mul]
  rw [show ((Matrix.symSubspaceDim (Fintype.card d) k : ℂ)⁻¹ *
      ((k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k),
        (tensorPower k σ * Matrix.replicaPerm (d := d) π).trace)).re =
      (k.factorial * Matrix.symSubspaceDim (Fintype.card d) k : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin k),
          ((Matrix.replicaPerm (d := d) π * tensorPower k σ).trace).re by
    rw [← mul_assoc, ← mul_inv, mul_comm (Matrix.symSubspaceDim (Fintype.card d) k : ℂ),
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.trace_mul_comm]),
    mul_inv_cancel_left₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k).ne'))]

private lemma re_trace_pow_eq_sum_eigenvalues {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) (m : ℕ) :
    (σ ^ m).trace.re = ∑ i : d, hσ.eigenvalues i ^ m := by
  rw [show σ ^ m = cfc (fun x : ℝ ↦ x ^ m) σ from
      (cfc_pow_id (R := ℝ) σ m (Matrix.isHermitian_iff_isSelfAdjoint.mp hσ)).symm,
    hσ.trace_cfc, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _

/-- Schatten monotonicity for `l ≥ 2` and PSD `σ`: `Tr(σ^l).re ≤ hsNorm σ ^ l`. -/
theorem re_trace_pow_le_hsNorm_pow {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) {l : ℕ} (hl : 2 ≤ l) :
    (σ ^ l).trace.re ≤ hsNorm σ ^ l := by
  have hH := hσ.isHermitian
  have hhs2 : hsNorm σ ^ 2 = ∑ i : d, hH.eigenvalues i ^ 2 := by
    rw [hsNorm_sq_of_isHermitian hH, ← sq, re_trace_pow_eq_sum_eigenvalues hH 2]
  have hle (i : d) : hH.eigenvalues i ≤ hsNorm σ :=
    (sq_le_sq₀ (hσ.eigenvalues_nonneg i) (hsNorm_nonneg σ)).mp <| hhs2.symm ▸
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (hH.eigenvalues j)) (Finset.mem_univ i)
  rw [re_trace_pow_eq_sum_eigenvalues hH l]
  calc ∑ i : d, hH.eigenvalues i ^ l
      = ∑ i : d, hH.eigenvalues i ^ 2 * hH.eigenvalues i ^ (l - 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_add, Nat.add_sub_of_le hl]
    _ ≤ ∑ i : d, hH.eigenvalues i ^ 2 * hsNorm σ ^ (l - 2) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hσ.eigenvalues_nonneg i) (hle i) _)
          (sq_nonneg _)
    _ = hsNorm σ ^ l := by rw [← Finset.sum_mul, ← hhs2, ← pow_add, Nat.add_sub_of_le hl]

private lemma re_trace_replicaPerm_eq_prod_cycleType {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {k : ℕ} (π : Equiv.Perm (Fin k)) :
    ((Matrix.replicaPerm (d := d) π * tensorPower k σ).trace).re =
      (π.cycleType.map fun c ↦ (σ ^ c).trace.re).prod := by
  have hpsd := (Matrix.isDensityMatrix_iff.mp hσ).1
  have hre : ∀ s : Multiset ℕ,
      ((s.map fun c ↦ (σ ^ c).trace).prod).re = (s.map fun c ↦ (σ ^ c).trace.re).prod ∧
      ((s.map fun c ↦ (σ ^ c).trace).prod).im = 0 := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := (Complex.nonneg_iff.mp (hpsd.pow a).trace_nonneg).2.symm
      simp [Multiset.map_cons, Multiset.prod_cons, Complex.mul_re, Complex.mul_im, ha, ih.1, ih.2]
  rw [tensorPower_def, Matrix.trace_replicaPerm_mul_piKronecker_const, (hre _).1,
    Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.prod_replicate, pow_one, (Matrix.isDensityMatrix_iff.mp hσ).2,
    Complex.one_re, one_pow, mul_one]

private lemma two_mul_card_le_sum (s : Multiset ℕ) (hs : ∀ c ∈ s, 2 ≤ c) : 2 * s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := hs a (Multiset.mem_cons_self a s)
    have := ih fun c hc ↦ hs c (Multiset.mem_cons_of_mem hc); simp; omega

private lemma cayleyDist_eq_sum_sub_card {k : ℕ} (π : Equiv.Perm (Fin k)) :
    k - TauCeti.orbitCount π = π.cycleType.sum - π.cycleType.card := by
  rw [Equiv.Perm.orbitCount_eq_card_parts_partition, Equiv.Perm.card_parts_partition,
    Fintype.card_fin, Equiv.Perm.sum_cycleType]
  have hsupp : π.support.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ π.support
  have h2 := two_mul_card_le_sum π.cycleType fun c hc ↦ Equiv.Perm.two_le_of_mem_cycleType hc
  rw [Equiv.Perm.sum_cycleType] at h2; omega

/-- Permutation trace contraction bound for Cayley distance `l = k - orbitCount π ≥ 1`. -/
theorem re_trace_replicaPerm_mul_tensorPower_le {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix)
    {k : ℕ} (π : Equiv.Perm (Fin k)) (hl : 1 ≤ k - TauCeti.orbitCount π) :
    ((Matrix.replicaPerm (d := d) π * tensorPower k σ).trace).re ≤
      hsNorm σ ^ (k - TauCeti.orbitCount π + 1) := by
  have hpsd := (Matrix.isDensityMatrix_iff.mp hσ).1
  have hhs_le1 : hsNorm σ ≤ 1 := (hsNorm_le_traceNorm σ).trans_eq (by
    rw [traceNorm_of_posSemidef hpsd, (Matrix.isDensityMatrix_iff.mp hσ).2, Complex.one_re])
  have hmul : ∀ s : Multiset ℕ, (∀ c ∈ s, 2 ≤ c) →
      (s.map fun c ↦ (σ ^ c).trace.re).prod ≤ hsNorm σ ^ s.sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs; simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add]
      have hs_nn : 0 ≤ (s.map fun c ↦ (σ ^ c).trace.re).prod := Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hx
        exact (Complex.nonneg_iff.mp (hpsd.pow c).trace_nonneg).1
      exact mul_le_mul (re_trace_pow_le_hsNorm_pow hpsd (hs a (Multiset.mem_cons_self a s)))
        (ih fun c hc ↦ hs c (Multiset.mem_cons_of_mem hc)) hs_nn (pow_nonneg (hsNorm_nonneg σ) _)
  have hcd := cayleyDist_eq_sum_sub_card π
  have h2 := two_mul_card_le_sum π.cycleType fun c hc ↦ Equiv.Perm.two_le_of_mem_cycleType hc
  have hpos : 1 ≤ π.cycleType.card := by
    by_contra h0
    have hemp : π.cycleType = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hemp] at hcd; simp at hcd; omega
  rw [re_trace_replicaPerm_eq_prod_cycleType hσ π]
  exact (hmul π.cycleType fun c hc ↦ Equiv.Perm.two_le_of_mem_cycleType hc).trans
    (pow_le_pow_of_le_one (hsNorm_nonneg σ) hhs_le1 (by omega))

/-- Lower bound on the permutation trace sum: `1 + \binom{k}{2} \|\sigma\|_2^2 \le \sum_\pi`. -/
theorem sum_re_trace_replicaPerm_mul_tensorPower_ge {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix)
    (k : ℕ) :
    1 + (Nat.choose k 2 : ℝ) * hsNorm σ ^ 2 ≤
      ∑ π : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := d) π * tensorPower k σ).trace).re := by
  let f (π : Equiv.Perm (Fin k)) := ((Matrix.replicaPerm (d := d) π * tensorPower k σ).trace).re
  have hpsd := (Matrix.isDensityMatrix_iff.mp hσ).1
  have hnn (π) : 0 ≤ f π := by
    simp only [f, tensorPower_def]
    exact (Matrix.trace_replicaPerm_mul_piKronecker_const_nonneg_of_posSemidef π hpsd).1
  have hone : f 1 = 1 := by simp [f, re_trace_replicaPerm_eq_prod_cycleType hσ 1]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · rw [Nat.choose_eq_zero_of_lt hk2, Nat.cast_zero, zero_mul, add_zero, ← hone]
    exact Finset.single_le_sum (fun π _ ↦ hnn π) (Finset.mem_univ (1 : Equiv.Perm (Fin k)))
  · let S1 : Finset (Equiv.Perm (Fin k)) := Finset.univ.filter fun π ↦ k - TauCeti.orbitCount π = 1
    have hst : ∀ n : ℕ, 1 ≤ n → Nat.stirlingFirst n (n - 1) = Nat.choose n 2 := fun n ↦ by
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _; rcases n with _ | n
        · simp
        · have ih' : Nat.stirlingFirst (n + 1) n = Nat.choose (n + 1) 2 := by
            simpa using ih (by omega)
          rw [Nat.add_sub_cancel, Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_self, ih',
            Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]; ring
    have hS1_card : S1.card = Nat.choose k 2 := by
      rw [show S1 = Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦
          TauCeti.orbitCount π = k - 1 by
        ext π; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        have : TauCeti.orbitCount π ≤ k := by
          simpa [Nat.card_eq_fintype_card] using π.orbitCount_le_card
        omega, Matrix.card_perm_orbitCount_eq_stirlingFirst, hst k (by omega)]
    have hS1_val (π : Equiv.Perm (Fin k)) (hπ : π ∈ S1) : f π = hsNorm σ ^ 2 := by
      have hcd : π.cycleType.sum - π.cycleType.card = 1 := by
        rw [← cayleyDist_eq_sum_sub_card]; exact (Finset.mem_filter.mp hπ).2
      have h2 := two_mul_card_le_sum π.cycleType fun c hc ↦ Equiv.Perm.two_le_of_mem_cycleType hc
      have hcard1 : π.cycleType.card = 1 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h0 | hgt
        · have hemp : π.cycleType = 0 := Multiset.card_eq_zero.mp (by omega)
          rw [hemp] at hcd; simp at hcd
        · omega
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard1
      have ha2 : a = 2 := by rw [ha, Multiset.sum_singleton, Multiset.card_singleton] at hcd; omega
      rw [show f π = (π.cycleType.map fun c ↦ (σ ^ c).trace.re).prod from
          re_trace_replicaPerm_eq_prod_cycleType hσ π, ha, ha2, Multiset.map_singleton,
        Multiset.prod_singleton, sq, ← hsNorm_sq_of_isHermitian hpsd.isHermitian]
    calc 1 + (Nat.choose k 2 : ℝ) * hsNorm σ ^ 2
        = f 1 + ∑ π ∈ S1, f π := by
          rw [hone, Finset.sum_congr rfl hS1_val, Finset.sum_const, nsmul_eq_mul, hS1_card]
      _ = ∑ π ∈ insert (1 : Equiv.Perm (Fin k)) S1, f π := (Finset.sum_insert (by simp [S1])).symm
      _ ≤ ∑ π : Equiv.Perm (Fin k), f π :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun π _ _ ↦ hnn π

/-- Upper bound on the permutation trace sum when `\binom{k}{2}\|\sigma\|_2 < 1`. -/
theorem sum_re_trace_replicaPerm_mul_tensorPower_le {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix)
    (k : ℕ) (hsmall : (Nat.choose k 2 : ℝ) * hsNorm σ < 1) :
    ∑ π : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := d) π * tensorPower k σ).trace).re ≤
      1 + (Nat.choose k 2 : ℝ) * hsNorm σ ^ 2 / (1 - (Nat.choose k 2 : ℝ) * hsNorm σ) := by
  let f (π : Equiv.Perm (Fin k)) := ((Matrix.replicaPerm (d := d) π * tensorPower k σ).trace).re
  let F (l : ℕ) : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun π ↦ k - TauCeti.orbitCount π = l
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun π : Equiv.Perm (Fin k) ↦ k - TauCeti.orbitCount π)
    (t := Finset.range (k + 1)) (fun _ _ ↦ Finset.mem_range.mpr (by omega)),
    Finset.sum_range_succ']
  have h0 : ∑ π ∈ F 0, f π = 1 := by
    rw [show F 0 = {1} by
      ext π; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        cayleyDist_eq_sum_sub_card]
      refine ⟨fun h ↦ Equiv.Perm.cycleType_eq_zero.mp (Multiset.card_eq_zero.mp (by
        have := two_mul_card_le_sum π.cycleType fun c hc ↦ Equiv.Perm.two_le_of_mem_cycleType hc
        omega)), fun h ↦ by simp [h]⟩, Finset.sum_singleton]
    simp [f, re_trace_replicaPerm_eq_prod_cycleType hσ 1]
  set r : ℝ := (Nat.choose k 2 : ℝ) * hsNorm σ
  have hstep (j : ℕ) : ∑ π ∈ F (j + 1), f π ≤ hsNorm σ * r ^ (j + 1) :=
    calc ∑ π ∈ F (j + 1), f π
        ≤ ∑ _π ∈ F (j + 1), hsNorm σ ^ (j + 2) := Finset.sum_le_sum fun π hπ ↦ by
          have hcd : k - TauCeti.orbitCount π = j + 1 := (Finset.mem_filter.mp hπ).2
          simpa [f, hcd] using re_trace_replicaPerm_mul_tensorPower_le hσ π (by omega)
      _ = ((F (j + 1)).card : ℝ) * hsNorm σ ^ (j + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Nat.choose k 2) ^ (j + 1) : ℕ) : ℝ) * hsNorm σ ^ (j + 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Matrix.card_perm_cayleyDist_le k (j + 1)))
            (pow_nonneg (hsNorm_nonneg σ) _)
      _ = hsNorm σ * r ^ (j + 1) := by push_cast [r]; rw [mul_pow, pow_succ']; ring
  have hgeom : ∑ j ∈ Finset.range k, r ^ (j + 1) ≤ r / (1 - r) := by
    have hr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (hsNorm_nonneg σ)
    rw [show ∑ j ∈ Finset.range k, r ^ (j + 1) = r * ∑ j ∈ Finset.range k, r ^ j by
        simp_rw [pow_succ', ← Finset.mul_sum], geom_sum_eq (ne_of_lt hsmall),
      show (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) by rw [← neg_div_neg_eq]; ring_nf,
      mul_div_assoc', div_le_div_iff_of_pos_right (sub_pos.mpr hsmall)]
    nlinarith [pow_nonneg hr k]
  calc ∑ j ∈ Finset.range k, ∑ π ∈ F (j + 1), f π + ∑ π ∈ F 0, f π
      = 1 + ∑ j ∈ Finset.range k, ∑ π ∈ F (j + 1), f π := by rw [h0, add_comm]
    _ ≤ 1 + ∑ j ∈ Finset.range k, hsNorm σ * r ^ (j + 1) :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hstep j)
    _ = 1 + hsNorm σ * ∑ j ∈ Finset.range k, r ^ (j + 1) := by rw [← Finset.mul_sum]
    _ ≤ 1 + hsNorm σ * (r / (1 - r)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom (hsNorm_nonneg σ))
    _ = 1 + (Nat.choose k 2 : ℝ) * hsNorm σ ^ 2 / (1 - (Nat.choose k 2 : ℝ) * hsNorm σ) := by
        simp only [r]; ring

/-- **Haar overlap moment lower bound (`lemma:mom_bound`).** -/
theorem scroogeOverlap_moment_lower_bound [Nonempty d] {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix)
    (k : ℕ) :
    1 + (Nat.choose k 2 : ℝ) * hsNorm σ ^ 2 ≤
      (k.factorial * Matrix.symSubspaceDim (Fintype.card d) k : ℝ) *
        ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, scroogeOverlap σ φ.val.ofLp ^ k
          ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by
  rw [factorial_mul_symSubspaceDim_mul_integral_scroogeOverlap_pow
    (Matrix.isDensityMatrix_iff.mp hσ).1.isHermitian k]
  exact sum_re_trace_replicaPerm_mul_tensorPower_ge hσ k

/-- **Haar overlap moment upper bound (`lemma:mom_bound`).** -/
theorem scroogeOverlap_moment_upper_bound [Nonempty d] {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix)
    (k : ℕ) (hsmall : (Nat.choose k 2 : ℝ) * hsNorm σ < 1) :
    (k.factorial * Matrix.symSubspaceDim (Fintype.card d) k : ℝ) *
        ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, scroogeOverlap σ φ.val.ofLp ^ k
          ∂uniformSphereMeasure (EuclideanSpace ℂ d) ≤
      1 + (Nat.choose k 2 : ℝ) * hsNorm σ ^ 2 / (1 - (Nat.choose k 2 : ℝ) * hsNorm σ) := by
  rw [factorial_mul_symSubspaceDim_mul_integral_scroogeOverlap_pow
    (Matrix.isDensityMatrix_iff.mp hσ).1.isHermitian k]
  exact sum_re_trace_replicaPerm_mul_tensorPower_le hσ k hsmall

/-- Exact second moment `\mathbb{E}[X^2] = \frac{D}{D + 1} (1 + \|\sigma\|_2^2)` of `X`. -/
theorem integral_scroogeWeight_sq [Nonempty d] {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, scroogeWeight σ φ.val.ofLp ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) =
      (Fintype.card d : ℝ) / ((Fintype.card d : ℝ) + 1) * (1 + hsNorm σ ^ 2) := by
  have hpsd := (Matrix.isDensityMatrix_iff.mp hσ).1
  have hmom := factorial_mul_symSubspaceDim_mul_integral_scroogeOverlap_pow hpsd.isHermitian 2
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦ by
    have := congrArg (fun e ↦ e 0) h; simp at this
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} :=
    (Finset.eq_univ_of_card ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) <| by
      rw [Finset.card_pair hne, Fintype.card_perm, Fintype.card_fin]; rfl).symm
  have hsum2 : ∑ π : Equiv.Perm (Fin 2),
      ((Matrix.replicaPerm (d := d) π * tensorPower 2 σ).trace).re = 1 + hsNorm σ ^ 2 := by
    rw [huniv, Finset.sum_pair hne, re_trace_replicaPerm_eq_prod_cycleType hσ 1,
      re_trace_replicaPerm_eq_prod_cycleType hσ (Equiv.swap 0 1), Equiv.Perm.cycleType_one,
      Multiset.map_zero, Multiset.prod_zero,
      Equiv.Perm.isSwap_iff_cycleType.mp ⟨0, 1, by decide, rfl⟩, Multiset.map_singleton,
      Multiset.prod_singleton, sq, ← hsNorm_sq_of_isHermitian hpsd.isHermitian]
  have hdim : (Nat.factorial 2 * Matrix.symSubspaceDim (Fintype.card d) 2 : ℝ) =
      (Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1) := by
    have hnat := Matrix.factorial_mul_symSubspaceDim (Fintype.card d) 2
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero] at hnat
    exact_mod_cast hnat
  rw [hdim, hsum2] at hmom
  have hDpos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeWeight σ φ.val.ofLp ^ 2) =
      fun φ ↦ (Fintype.card d : ℝ) ^ 2 * scroogeOverlap σ φ.val.ofLp ^ 2 from
      funext fun φ ↦ by rw [scroogeWeight_def, mul_pow], integral_const_mul]
  field_simp [hDpos.ne', show ((Fintype.card d : ℝ) + 1) ≠ 0 by linarith]; nlinarith

/-- Exact variance `\mathbb{E}[(1 - X)^2] = \frac{D\|\sigma\|_2^2 - 1}{D + 1}` of `X`. -/
theorem integral_one_sub_scroogeWeight_sq [Nonempty d] {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, (1 - scroogeWeight σ φ.val.ofLp) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) =
      ((Fintype.card d : ℝ) * hsNorm σ ^ 2 - 1) / ((Fintype.card d : ℝ) + 1) := by
  set μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  have hcont : Continuous
      (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeWeight σ φ.val.ofLp) := by
    rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeWeight σ φ.val.ofLp) =
        fun φ ↦ (Fintype.card d : ℝ) * (∑ i : d, star (φ.val i) * ∑ j : d, σ i j * φ.val j).re from
      funext fun φ ↦ by simp [scroogeWeight_def, scroogeOverlap_def, dotProduct, Matrix.mulVec]]
    exact continuous_const.mul (Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
      (continuous_star.comp ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)).mul
        (continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)))
  have hint1 : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      scroogeWeight σ φ.val.ofLp) μS :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      scroogeWeight σ φ.val.ofLp ^ 2) μS :=
    (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, scroogeWeight σ φ.val.ofLp ∂μS = 1 := by
    have hC := integral_scroogeWeight_eq_trace (Matrix.isDensityMatrix_iff.mp hσ).1
    rw [integral_complex_ofReal, (Matrix.isDensityMatrix_iff.mp hσ).2] at hC
    simpa [μS] using congrArg Complex.re hC
  rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ (1 - scroogeWeight σ φ.val.ofLp) ^ 2) =
      fun φ ↦ 1 - 2 * scroogeWeight σ φ.val.ofLp + scroogeWeight σ φ.val.ofLp ^ 2 from
      funext fun φ ↦ by ring,
    integral_sub_add (integrable_const _) (hint1.const_mul 2) hint2, integral_const, probReal_univ,
    smul_eq_mul, mul_one, integral_const_mul, hmean, integral_scroogeWeight_sq hσ]
  have hD1 : ((Fintype.card d : ℝ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos; linarith
  field_simp [hD1]; ring

/-- Cauchy–Schwarz lower bound on purity: `1 \le D \|\sigma\|_2^2` for any density matrix `σ`. -/
theorem one_le_card_mul_hsNorm_sq {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) :
    1 ≤ (Fintype.card d : ℝ) * hsNorm σ ^ 2 := by
  have hH := (Matrix.isDensityMatrix_iff.mp hσ).1.isHermitian
  have htr : ∑ i : d, hH.eigenvalues i = 1 := by
    have h1 := re_trace_pow_eq_sum_eigenvalues hH 1
    rw [pow_one, (Matrix.isDensityMatrix_iff.mp hσ).2, Complex.one_re] at h1; simpa using h1.symm
  have hhs2 : hsNorm σ ^ 2 = ∑ i : d, hH.eigenvalues i ^ 2 := by
    rw [hsNorm_sq_of_isHermitian hH, ← sq, re_trace_pow_eq_sum_eigenvalues hH 2]
  simpa [htr, hhs2] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset d))
    (f := hH.eigenvalues)

/-- Upper bound on `k`-th moments of `X = D p_\sigma(\phi)` for `\binom{k}{2}\|\sigma\|_2 < 1`. -/
theorem integral_scroogeWeight_pow_le [Nonempty d] {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix)
    (k : ℕ) (hsmall : (Nat.choose k 2 : ℝ) * hsNorm σ < 1) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, scroogeWeight σ φ.val.ofLp ^ k
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) ≤
      1 + (Nat.choose k 2 : ℝ) * hsNorm σ ^ 2 / (1 - (Nat.choose k 2 : ℝ) * hsNorm σ) := by
  rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeWeight σ φ.val.ofLp ^ k) =
      fun φ ↦ (Fintype.card d : ℝ) ^ k * scroogeOverlap σ φ.val.ofLp ^ k from
      funext fun φ ↦ by rw [scroogeWeight_def, mul_pow], integral_const_mul]
  exact (mul_le_mul_of_nonneg_right (by
      exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim (Fintype.card d) k)
    (integral_nonneg fun φ ↦ pow_nonneg (scroogeOverlap_nonneg
      (Matrix.isDensityMatrix_iff.mp hσ).1 _) k)).trans
    (scroogeOverlap_moment_upper_bound hσ k hsmall)
end HaarOverlapMoments

/-! ### 4. Rising-factorial ratio estimates -/

section RisingFactorialRatios

/-- Rising-factorial ratio lower bound `1 \le k! D_k / D^k` for `D > 0`. -/
theorem factorial_mul_symSubspaceDim_div_pow_ge_one {D : ℕ} (hD : 0 < D) (k : ℕ) :
    1 ≤ (k.factorial * Matrix.symSubspaceDim D k : ℝ) / (D : ℝ) ^ k := by
  rw [one_le_div (pow_pos (Nat.cast_pos.mpr hD) k)]
  exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim D k

/-- Exponential upper bound `k! D_k / D^k \le \exp(\binom{k}{2} / D)` for `D > 0`. -/
theorem factorial_mul_symSubspaceDim_div_pow_le_exp {D : ℕ} (hD : 0 < D) (k : ℕ) :
    (k.factorial * Matrix.symSubspaceDim D k : ℝ) / (D : ℝ) ^ k ≤
      Real.exp ((Nat.choose k 2 : ℝ) / (D : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [show (k.factorial * Matrix.symSubspaceDim D k : ℝ) =
      ∏ j ∈ Finset.range k, ((D : ℝ) + (j : ℝ)) by
    rw [show (k.factorial * Matrix.symSubspaceDim D k : ℝ) =
        ((k.factorial * Matrix.symSubspaceDim D k : ℕ) : ℝ) by push_cast; rfl,
      Matrix.factorial_mul_symSubspaceDim D k, Nat.cast_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl,
    show (D : ℝ) ^ k = ∏ _j ∈ Finset.range k, (D : ℝ) by simp, ← Finset.prod_div_distrib]
  simp_rw [show ∀ j : ℕ, ((D : ℝ) + (j : ℝ)) / (D : ℝ) = (j : ℝ) / (D : ℝ) + 1 from
    fun j ↦ by field_simp [hDpos.ne']; ring]
  calc ∏ j ∈ Finset.range k, ((j : ℝ) / (D : ℝ) + 1)
      ≤ ∏ j ∈ Finset.range k, Real.exp ((j : ℝ) / (D : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun _ _ ↦ Real.add_one_le_exp _)
    _ = Real.exp (∑ j ∈ Finset.range k, (j : ℝ) / (D : ℝ)) := (Real.exp_sum _ _).symm
    _ = Real.exp ((Nat.choose k 2 : ℝ) / (D : ℝ)) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]

/-- Lower bound `1 - \binom{k}{2} / D \le D^k / (k! D_k)` for `D > 0`. -/
theorem pow_div_factorial_mul_symSubspaceDim_ge {D : ℕ} (hD : 0 < D) (k : ℕ) :
    1 - (Nat.choose k 2 : ℝ) / (D : ℝ) ≤
      (D : ℝ) ^ k / (k.factorial * Matrix.symSubspaceDim D k : ℝ) :=
  calc 1 - (Nat.choose k 2 : ℝ) / (D : ℝ)
      = -((Nat.choose k 2 : ℝ) / (D : ℝ)) + 1 := by ring
    _ ≤ Real.exp (-((Nat.choose k 2 : ℝ) / (D : ℝ))) := Real.add_one_le_exp _
    _ = (Real.exp ((Nat.choose k 2 : ℝ) / (D : ℝ)))⁻¹ := Real.exp_neg _
    _ ≤ ((k.factorial * Matrix.symSubspaceDim D k : ℝ) / (D : ℝ) ^ k)⁻¹ :=
        inv_anti₀ (div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
          (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos hD k)))
          (pow_pos (Nat.cast_pos.mpr hD) k))
          (factorial_mul_symSubspaceDim_div_pow_le_exp hD k)
    _ = (D : ℝ) ^ k / (k.factorial * Matrix.symSubspaceDim D k : ℝ) := inv_div _ _

end RisingFactorialRatios

end Papers.arxiv_2601_00266
