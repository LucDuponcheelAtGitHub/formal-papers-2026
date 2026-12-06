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
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import Papers.arxiv_2601_00266.Defs
public import Papers.arxiv_2601_00266.ScrambledOverlap
public import Papers.arxiv_2601_00266.ScrambledUnitaryDesign

import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.ScroogeApprox
import Papers.arxiv_2601_00266.ScroogeMomentProperties
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Proxy Hilbert–Schmidt Error Bounds under Haar and `2k`-Design Scrambling

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, App. E l.2228–2286): proxy
Hilbert–Schmidt variance bounds comparing the uniform-weight unnormalized projected `k`-th moment
under Haar or relative-error unitary `2k`-design scrambling on subsystem `B` against the
unnormalized Scrooge `k`-th moment `unnormalizedScroogeMoment σA k`.

## Main declarations
* `inv_effDim4_eq`, `nonneg_of_isRelativeOperatorApprox_unit`, `two_mul_choose_two_le_sq`,
  `factorial_mul_symSubspaceDim_le_two_mul_pow_of_low`, `one_add_choose_ratio_le_two`: shared
  combinatorial, effective-dimension, and relative-error nonnegativity helpers.
* `scrambled_haar_proxy_hsNorm_sq_le`: Haar-scrambled proxy Hilbert–Schmidt variance bound
  (`App. E l.2261–2280`).
* `scrambled_2kdesign_proxy_hsNorm_sq_le`: transfer to any relative-error unitary `2k`-design
  (`App. E l.2228–2260, l.2284`).

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): App. E l.2228–2286.

## Formalization Notes
Transferring from exact Haar to a relative-error unitary `2k`-design via
`projens_relerrorgens_bound_of_unit` and `main_v8.tex:2245` contributes the `2 * ε` variance
term alongside `O(k! ‖σA‖_2^{2k} ε)`, matching the `O(D_{A,k} ε)` bound in `main_v8.tex:2204`.
-/

public section
noncomputable section

open MeasureTheory Metric ProbabilityTheory TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace Papers.arxiv_2601_00266

/-! ### 1. Combinatorial, effective-dimension, and relative-error helpers -/

/-- Reciprocal fourth-moment effective dimension `(effDim4 σA)⁻¹ = ‖σA‖₄⁴ / ‖σA‖₂⁴`. -/
theorem inv_effDim4_eq {dA : Type*} [Fintype dA] [DecidableEq dA] (σA : Matrix dA dA ℂ) :
    (effDim4 σA)⁻¹ = Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4 := by
  rw [effDim4_def, div_pow, inv_div]

/-- Relative operator approximation between `m`-th moments of unit-norm ensembles implies `0 ≤ ε`.
-/
theorem nonneg_of_isRelativeOperatorApprox_unit {Ω₁ Ω₂ d : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype d]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Ψ₁ : Ω₁ → d → ℂ} {Ψ₂ : Ω₂ → d → ℂ} {m : ℕ} {ε : ℝ}
    (hnorm1 : ∀ ω, ∑ a : d, ‖Ψ₁ ω a‖ ^ 2 = 1) (hnorm2 : ∀ ω, ∑ a : d, ‖Ψ₂ ω a‖ ^ 2 = 1)
    (hm : IsRelativeOperatorApprox (ensembleMoment μ₂ Ψ₂ m) (ensembleMoment μ₁ Ψ₁ m) ε)
    (hint1 : ∀ I : Fin m → d,
      Integrable (fun ω ↦ (tensorPower m (pureStateProjector (Ψ₁ ω))) I I) μ₁)
    (hint2 : ∀ I : Fin m → d,
      Integrable (fun ω ↦ (tensorPower m (pureStateProjector (Ψ₂ ω))) I I) μ₂) :
    0 ≤ ε := by
  have htr1 : (ensembleMoment μ₁ Ψ₁ m).trace = 1 := by
    rw [trace_ensembleMoment μ₁ Ψ₁ m hint1]
    have hpt (ω : Ω₁) : (pureStateProjector (Ψ₁ ω)).trace ^ m = 1 := by
      rw [(isDensityMatrix_pureStateProjector (hnorm1 ω)).trace, one_pow]
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
  have htr2 : (ensembleMoment μ₂ Ψ₂ m).trace = 1 := by
    rw [trace_ensembleMoment μ₂ Ψ₂ m hint2]
    have hpt (ω : Ω₂) : (pureStateProjector (Ψ₂ ω)).trace ^ m = 1 := by
      rw [(isDensityMatrix_pureStateProjector (hnorm2 ω)).trace, one_pow]
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
  have hpsd := ((isRelativeOperatorApprox_iff_posSemidef _ _ _).mp hm).1
  have hnn := (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_smul, htr1, htr2, smul_eq_mul, mul_one,
    Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hnn
  linarith

private lemma pow_div_symSubspaceDim_mono {D₁ D₂ : ℕ} (hD₁ : 0 < D₁) (h12 : D₁ ≤ D₂) (k : ℕ) :
    (D₁ : ℝ) ^ k / (Matrix.symSubspaceDim D₁ k : ℝ) ≤
      (D₂ : ℝ) ^ k / (Matrix.symSubspaceDim D₂ k : ℝ) := by
  have hD₂ : 0 < D₂ := lt_of_lt_of_le hD₁ h12
  have hnat : D₁ ^ k * (k.factorial * Matrix.symSubspaceDim D₂ k) ≤
      D₂ ^ k * (k.factorial * Matrix.symSubspaceDim D₁ k) := by
    rw [Matrix.factorial_mul_symSubspaceDim, Matrix.factorial_mul_symSubspaceDim,
      show D₁ ^ k = ∏ _j ∈ Finset.range k, D₁ by simp,
      show D₂ ^ k = ∏ _j ∈ Finset.range k, D₂ by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun j _ ↦ by nlinarith
  have hnat' : D₁ ^ k * Matrix.symSubspaceDim D₂ k ≤ D₂ ^ k * Matrix.symSubspaceDim D₁ k :=
    Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_left_comm] using hnat) (Nat.factorial_pos k)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos hD₁ k))
    (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos hD₂ k))]
  exact_mod_cast hnat'

/-- Elementary bound `2 * choose n 2 ≤ n ^ 2`. -/
theorem two_mul_choose_two_le_sq (n : ℕ) : 2 * Nat.choose n 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.mul_div_le (n * (n - 1)) 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

/-- Low-purity rising-factorial bound `k! * D_{A,k} ≤ 2 * |dA|^k` when
`2 * choose k 2 * (‖σA‖_4^2 / ‖σA‖_2^2) ≤ 1`. -/
theorem factorial_mul_symSubspaceDim_le_two_mul_pow_of_low {dA : Type*}
    [Fintype dA] [DecidableEq dA] {σA : Matrix dA dA ℂ} (hσ : σA.IsDensityMatrix) (k : ℕ)
    (hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) ≤ 1) :
    (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) ≤
      2 * (Fintype.card dA : ℝ) ^ k := by
  have : Nonempty dA := hσ.nonempty
  have hDpos : 0 < Fintype.card dA := Fintype.card_pos
  have hsq : (Nat.choose k 2 : ℝ) ^ 2 * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) ≤
      1 / 4 := by
    have h1 : (2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2)) ^ 2 ≤
        1 ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
    rw [mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul] at h1
    linarith
  have hch_le_sq : (Nat.choose k 2 : ℝ) ≤ (Nat.choose k 2 : ℝ) ^ 2 := by
    exact_mod_cast show Nat.choose k 2 ≤ Nat.choose k 2 ^ 2 by
      rcases Nat.eq_zero_or_pos (Nat.choose k 2) with h0 | hp
      · simp [h0]
      · rw [sq]; exact Nat.le_mul_of_pos_right _ hp
  have hch_div : (Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ) ≤ 1 / 4 :=
    calc (Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ)
        ≤ (Nat.choose k 2 : ℝ) ^ 2 * (Fintype.card dA : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hch_le_sq (by positivity)
      _ ≤ (Nat.choose k 2 : ℝ) ^ 2 * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) :=
          mul_le_mul_of_nonneg_left
            (inv_card_le_schattenNorm_four_pow_four_div_hsNorm_pow_four hσ) (sq_nonneg _)
      _ ≤ 1 / 4 := hsq
  have hexp_le : Real.exp ((Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ)) ≤ 2 := by
    have h2 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    refine (Real.exp_le_exp.mpr hch_div).trans ?_
    rw [← neg_neg (1 / 4 : ℝ), Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
  have hdiv := (factorial_mul_symSubspaceDim_div_pow_le_exp hDpos k).trans hexp_le
  rwa [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hDpos) k)] at hdiv

/-- Rational moment-ratio bound `1 + choose m 2 * ‖σA‖₂² / (1 - choose m 2 * ‖σA‖₂) ≤ 2`
when `2 * choose m 2 * ‖σA‖₂ ≤ 1`. -/
theorem one_add_choose_ratio_le_two {dA : Type*} [Fintype dA] [DecidableEq dA]
    {σA : Matrix dA dA ℂ} (hσA : σA.IsDensityMatrix) {m : ℕ}
    (hm : 2 * (Nat.choose m 2 : ℝ) * hsNorm σA ≤ 1) :
    1 + (Nat.choose m 2 : ℝ) * hsNorm σA ^ 2 / (1 - (Nat.choose m 2 : ℝ) * hsNorm σA) ≤ 2 := by
  have hden : (1 : ℝ) / 2 ≤ 1 - (Nat.choose m 2 : ℝ) * hsNorm σA := by linarith
  have hhs1 := hsNorm_le_one_of_isDensityMatrix hσA
  have hnum : (Nat.choose m 2 : ℝ) * hsNorm σA ^ 2 ≤ 1 / 2 := by
    rw [sq, ← mul_assoc]
    nlinarith [mul_nonneg (Nat.cast_nonneg (Nat.choose m 2)) (hsNorm_nonneg σA)]
  have hdiv : (Nat.choose m 2 : ℝ) * hsNorm σA ^ 2 /
      (1 - (Nat.choose m 2 : ℝ) * hsNorm σA) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

private lemma one_add_lowpurity_ratio_le_two {dA : Type*} [Fintype dA] [DecidableEq dA]
    {σA : Matrix dA dA ℂ} (hσA : σA.IsDensityMatrix) {k : ℕ}
    (hlow : 2 * (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) ≤ 1) :
    1 + (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) /
        (1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2)) ≤ 2 := by
  have hden : (1 : ℝ) / 2 ≤
      1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) := by linarith
  have hnum : (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) ≤ 1 / 2 := by
    rw [show Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4 =
      (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) *
        (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) by ring, ← mul_assoc]
    have h1 := schattenNorm_four_div_hsNorm_le_one hσA
    have hnn : 0 ≤ (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) := by
      positivity
    nlinarith
  have hdiv : (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) /
      (1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

/-! ### 2. Haar and `2k`-design proxy Hilbert–Schmidt variance bounds -/

private lemma re_trace_sq_haarStateMoment_nonneg {dA : Type*} [Fintype dA] [DecidableEq dA]
    [Nonempty dA] {σA : Matrix dA dA ℂ} (hσ : σA.IsDensityMatrix) (k : ℕ) :
    0 ≤ (tensorPower k (σA * σA) * Matrix.haarStateMoment dA k).trace.re := by
  have hne : σA ≠ 0 := fun h0 ↦ (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h0] using hσ.trace)
  have hlb := re_trace_tensorPower_sq_mul_haarStateMoment_ge hσ.posSemidef hne k
  have hpos : (0 : ℝ) < (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
      (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k))
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (pow_nonneg (hsNorm_nonneg σA) _) (add_nonneg zero_le_one (by positivity))).trans
      hlb) hpos

private lemma hsNorm_unnormalizedScroogeMoment_lb {dA : Type*}
    [Fintype dA] [DecidableEq dA] [Nonempty dA] {σA : Matrix dA dA ℂ} (hσ : σA.IsDensityMatrix)
    (k : ℕ) :
    (k.factorial : ℝ) * hsNorm σA ^ (2 * k) *
        (1 - 2 * ((Nat.choose k 2 : ℝ) * (effDim4 σA)⁻¹)) ≤
      hsNorm (unnormalizedScroogeMoment σA k) ^ 2 := by
  set DA : ℝ := (Fintype.card dA : ℝ)
  set Tsq : ℝ := (tensorPower k (σA * σA) * Matrix.haarStateMoment dA k).trace.re
  have hne : σA ≠ 0 := fun h0 ↦ (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h0] using hσ.trace)
  have hDAk_pos : (0 : ℝ) < (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) :=
    Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)
  have hfk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hTsq_nn : 0 ≤ Tsq := re_trace_sq_haarStateMoment_nonneg hσ k
  rw [hsNorm_unnormalizedScroogeMoment_sq hσ.posSemidef k]
  have hratio := pow_div_factorial_mul_symSubspaceDim_ge (Fintype.card_pos (α := dA)) k
  set rA := DA ^ k / (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)
  have hrA_sq : 1 - 2 * ((Nat.choose k 2 : ℝ) / DA) ≤ rA ^ 2 := by
    rcases le_or_gt 0 (1 - (Nat.choose k 2 : ℝ) / DA) with hnn | _
    · have hsq := pow_le_pow_left₀ hnn hratio 2; nlinarith [sq_nonneg ((Nat.choose k 2 : ℝ) / DA)]
    · nlinarith [sq_nonneg rA]
  have hinv_le : (Nat.choose k 2 : ℝ) / DA ≤ (Nat.choose k 2 : ℝ) * (effDim4 σA)⁻¹ := by
    rw [div_eq_mul_inv, inv_effDim4_eq]
    exact mul_le_mul_of_nonneg_left
      (inv_card_le_schattenNorm_four_pow_four_div_hsNorm_pow_four hσ) (Nat.cast_nonneg _)
  have hrA_eff : 1 - 2 * ((Nat.choose k 2 : ℝ) * (effDim4 σA)⁻¹) ≤ rA ^ 2 := by linarith
  have hT_simple : hsNorm σA ^ (2 * k) ≤
      (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * Tsq :=
    (le_mul_of_one_le_right (pow_nonneg (hsNorm_nonneg σA) _) (by
      have : 0 ≤ (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) := by
        positivity
      linarith)).trans (re_trace_tensorPower_sq_mul_haarStateMoment_ge hσ.posSemidef hne k)
  have halg : (DA ^ (2 * k) / (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)) * Tsq =
      (k.factorial : ℝ) * rA ^ 2 *
        ((k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * Tsq) := by
    dsimp only [rA, DA]; rw [pow_mul']; field_simp [hfk_pos.ne', hDAk_pos.ne']
  rw [halg]
  rcases le_or_gt 0 (1 - 2 * ((Nat.choose k 2 : ℝ) * (effDim4 σA)⁻¹)) with hpos_c | hneg_c
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left hrA_eff (Nat.cast_nonneg _)) hT_simple
      (pow_nonneg (hsNorm_nonneg σA) _) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg rA))).trans_eq'
      (by ring)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hsNorm_nonneg σA) _)) hneg_c.le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg rA))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hDAk_pos.le) hTsq_nn))

private lemma hsNorm_unnormalizedScroogeMoment_le_cross {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (hAB : Fintype.card dA ≤ Fintype.card dB)
    (k : ℕ) :
    hsNorm (unnormalizedScroogeMoment ((pureStateProjector ψ).partialTraceRight) k) ^ 2 ≤
      ∫ V : Matrix.unitaryGroup dB ℂ,
        (unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹)
          (scrambledBipartiteState V.1 ψ) k *
          unnormalizedScroogeMoment ((pureStateProjector ψ).partialTraceRight) k).trace.re
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) := by
  have hσA_dm := isDensityMatrix_partialTraceRight_pureStateProjector hψ
  rw [hsNorm_unnormalizedScroogeMoment_sq hσA_dm.posSemidef k,
    integral_haar_trace_scrambled_unnormalizedProjectedMoment_mul_scrooge ψ k]
  refine mul_le_mul_of_nonneg_right ?_ (re_trace_sq_haarStateMoment_nonneg hσA_dm k)
  have hmul := mul_le_mul_of_nonneg_right
    (pow_div_symSubspaceDim_mono Fintype.card_pos hAB k)
    (pow_nonneg (Nat.cast_nonneg (Fintype.card dA)) k)
  simpa only [div_mul_eq_mul_div, ← pow_add, ← two_mul] using hmul

private lemma integral_haar_scrambled_hsNorm_sq_proxy_ub {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) *
      hsNorm ((pureStateProjector ψ).partialTraceRight) ≤ 1)
    (hlow : 2 * (Nat.choose k 2 : ℝ) *
      (Matrix.schattenNorm 4 ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ≤ 1) :
    ∫ V : Matrix.unitaryGroup dB ℂ,
        hsNorm (unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹)
          (scrambledBipartiteState V.1 ψ) k) ^ 2
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) ≤
      2 / (Fintype.card dB : ℝ) +
      (k.factorial : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ (2 * k) *
        (1 + 8 * ((Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ)) ^ 2) *
        (1 + (Nat.choose k 2 : ℝ) *
          (Matrix.schattenNorm 4 ((pureStateProjector ψ).partialTraceRight) ^ 4 /
            hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 4) /
          (1 - (Nat.choose k 2 : ℝ) *
            (Matrix.schattenNorm 4 ((pureStateProjector ψ).partialTraceRight) ^ 2 /
              hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2))) +
      (k.factorial : ℝ) ^ 2 * (4 * (Nat.choose (2 * k) 2 : ℝ)) / (Fintype.card dB : ℝ) := by
  let σA := (pureStateProjector ψ).partialTraceRight
  let q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  let μH := TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)
  let DB : ℝ := (Fintype.card dB : ℝ)
  let ov (V : Matrix.unitaryGroup dB ℂ) (z z' : dB) : ℝ :=
    ‖dotProduct (star (condStateVec (scrambledBipartiteState V.1 ψ) z))
      (condStateVec (scrambledBipartiteState V.1 ψ) z')‖
  have hDB_pos : 0 < DB := Nat.cast_pos.mpr Fintype.card_pos
  have hσA_dm : σA.IsDensityMatrix := isDensityMatrix_partialTraceRight_pureStateProjector hψ
  have hsmall2k_lt : (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA < 1 := by
    linarith [mul_nonneg (Nat.cast_nonneg (Nat.choose (2 * k) 2)) (hsNorm_nonneg σA)]
  have hlow_lt : (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) < 1 := by
    linarith [mul_nonneg (Nat.cast_nonneg (Nat.choose k 2))
      (div_nonneg (sq_nonneg (Matrix.schattenNorm 4 σA)) (sq_nonneg (hsNorm σA)))]
  have hq_pair (z z' : dB) : q z ^ (1 - (k : ℤ)) * q z' ^ (1 - (k : ℤ)) = DB ^ (2 * k - 2) := by
    simp only [q, DB, inv_zpow', neg_sub]
    rw [← zpow_add₀ hDB_pos.ne',
      show ((k : ℤ) - 1) + ((k : ℤ) - 1) = ((2 * k - 2 : ℕ) : ℤ) by omega, zpow_natCast]
  have hint_pair (z z' : dB) : Integrable (fun V ↦ DB ^ (2 * k - 2) * ov V z z' ^ (2 * k)) μH := by
    have hcont : Continuous (fun V ↦ DB ^ (2 * k - 2) * ov V z z' ^ (2 * k)) := by
      simp_rw [ov, dotProduct, Pi.star_apply, condStateVec_apply, scrambledBipartiteState_apply]
      exact continuous_const.mul <| (continuous_norm.comp <| continuous_finsetSum _ fun a _ ↦
        (continuous_star.comp (continuous_finsetSum _ fun b _ ↦
          (continuous_unitary_entry z b).mul continuous_const)).mul
          (continuous_finsetSum _ fun b _ ↦
            (continuous_unitary_entry z' b).mul continuous_const)).pow (2 * k)
    exact TauCeti.integrable_continuousMap (Matrix.unitaryGroup dB ℂ) ⟨_, hcont⟩
  have hdiag_z (z : dB) : ∫ V, DB ^ (2 * k - 2) * ov V z z ^ (2 * k) ∂μH ≤ 2 / DB ^ 2 := by
    simp_rw [ov, norm_dotProduct_condStateVec_self]; rw [integral_const_mul]
    have hpow_le : DB ^ (2 * k) ≤
        ((2 * k).factorial * Matrix.symSubspaceDim (Fintype.card dB) (2 * k) : ℝ) := by
      dsimp only [DB]
      exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim (Fintype.card dB) (2 * k)
    have hmom := (mul_le_mul_of_nonneg_right hpow_le
      (integral_nonneg fun V ↦ pow_nonneg (projOutcomeProb_nonneg _ z) _)).trans
      (integral_haar_scrambled_projOutcomeProb_pow_le hψ z (2 * k) hsmall2k_lt)
    rw [le_div_iff₀ (pow_pos hDB_pos 2), mul_right_comm, ← pow_add,
      show 2 * k - 2 + 2 = 2 * k by omega]
    exact hmom.trans (one_add_choose_ratio_le_two hσA_dm hsmall2k)
  let B_eff : ℝ := (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) /
    (1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2))
  let A_DB : ℝ := 8 * ((Nat.choose (2 * k) 2 : ℝ) / DB) ^ 2
  let Koff := (k.factorial : ℝ) * hsNorm σA ^ (2 * k) * (1 + A_DB) * (1 + B_eff) +
    (k.factorial : ℝ) ^ 2 * (4 * (Nat.choose (2 * k) 2 : ℝ)) / DB
  have hoff_z (z z' : dB) (hzz' : z' ∈ Finset.univ.erase z) :
      ∫ V, DB ^ (2 * k - 2) * ov V z z' ^ (2 * k) ∂μH ≤ Koff / DB ^ 2 := by
    rw [integral_const_mul, le_div_iff₀ (pow_pos hDB_pos 2), mul_right_comm,
      ← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
    have hwg := mul_le_mul_of_nonneg_left
      (integral_haar_scrambled_overlap_pow_le hψ (Finset.mem_erase.mp hzz').1.symm k hDB hlow_lt)
      (pow_nonneg hDB_pos.le (2 * k))
    refine hwg.trans_eq ?_
    dsimp only [Koff, A_DB, B_eff, DB, σA]
    have hDB2k_ne : (Fintype.card dB : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hDB_pos.ne'
    rw [pow_succ (Fintype.card dB : ℝ) (2 * k)]; field_simp [hDB_pos.ne', hDB2k_ne]
  have hsum_eq : ∫ V : Matrix.unitaryGroup dB ℂ,
      hsNorm (unnormalizedProjectedMoment q (scrambledBipartiteState V.1 ψ) k) ^ 2 ∂μH =
      ∑ z : dB, ((∫ V, DB ^ (2 * k - 2) * ov V z z ^ (2 * k) ∂μH) +
        ∑ z' ∈ Finset.univ.erase z, ∫ V, DB ^ (2 * k - 2) * ov V z z' ^ (2 * k) ∂μH) := by
    simp_rw [hsNorm_unnormalizedProjectedMoment_sq, hq_pair]
    rw [integral_finsetSum _ fun z _ ↦ integrable_finsetSum _ fun z' _ ↦ hint_pair z z']
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_finsetSum _ fun z' _ ↦ hint_pair z z',
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
  rw [hsum_eq, Finset.sum_add_distrib]
  have h1 : (∑ z : dB, ∫ V, DB ^ (2 * k - 2) * ov V z z ^ (2 * k) ∂μH) ≤ 2 / DB := by
    refine (Finset.sum_le_sum fun z _ ↦ hdiag_z z).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [DB]
    field_simp [hDB_pos.ne']
  have hK_nn : 0 ≤ Koff := by
    have hden_pos :
        0 < 1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) :=
      sub_pos.mpr hlow_lt
    have hBeff_nn : 0 ≤ B_eff := div_nonneg
      (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (pow_nonneg (Matrix.schattenNorm_nonneg 4 σA) _)
          (pow_nonneg (hsNorm_nonneg σA) _)))
      hden_pos.le
    have hADB_nn : 0 ≤ A_DB := mul_nonneg (by norm_num) (sq_nonneg _)
    have hpre_nn : 0 ≤ (k.factorial : ℝ) * hsNorm σA ^ (2 * k) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hsNorm_nonneg σA) _)
    dsimp only [Koff]
    exact add_nonneg (mul_nonneg (mul_nonneg hpre_nn (by linarith)) (by linarith))
      (div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
        hDB_pos.le)
  have h2 : (∑ z : dB, ∑ z' ∈ Finset.univ.erase z,
      ∫ V, DB ^ (2 * k - 2) * ov V z z' ^ (2 * k) ∂μH) ≤ Koff := by
    calc _ ≤ ∑ z : dB, ∑ _z' ∈ Finset.univ.erase z, Koff / DB ^ 2 :=
          Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun z' hz' ↦ hoff_z z z' hz'
      _ = (DB * ((Fintype.card dB - 1 : ℕ) : ℝ)) * (Koff / DB ^ 2) := by
          simp [Finset.sum_const, Finset.card_erase_of_mem, nsmul_eq_mul, DB, mul_assoc]
      _ ≤ DB ^ 2 * (Koff / DB ^ 2) := mul_le_mul_of_nonneg_right (by
          rw [sq]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ 1)) hDB_pos.le)
          (div_nonneg hK_nn (sq_nonneg _))
      _ = Koff := mul_div_cancel₀ Koff (pow_ne_zero 2 hDB_pos.ne')
  linarith

/-- **Haar-scrambled proxy Hilbert–Schmidt variance bound (`arXiv:2601.00266v3`, App. E
l.2261–2280).** Under `|dA| ≤ |dB|`, `4 \binom{2k}{2} ≤ |dB|`,
`2 \binom{2k}{2} ‖σ_A‖_2 ≤ 1`, and `2 \binom{k}{2} (‖σ_A‖_4^2 / ‖σ_A‖_2^2) ≤ 1`, the Haar average
of `‖\tilde{ρ}_{\mathcal{E}}^{(k)} - \tilde{ρ}_{\mathrm{Scrooge}}^{(k)}(σ_A)‖_2^2` is bounded by
`2 k! ‖σ_A‖_2^{2k} k^2 D_{A,\mathrm{eff}}⁻¹ + 18 (k!)^2 k^2 / |dB|`. -/
theorem scrambled_haar_proxy_hsNorm_sq_le {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k)
    (hAB : Fintype.card dA ≤ Fintype.card dB)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) *
      hsNorm ((pureStateProjector ψ).partialTraceRight) ≤ 1)
    (hlow : 2 * (Nat.choose k 2 : ℝ) *
      (Matrix.schattenNorm 4 ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ≤ 1) :
    ∫ V : Matrix.unitaryGroup dB ℂ,
        hsNorm (unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹)
          (scrambledBipartiteState V.1 ψ) k -
          unnormalizedScroogeMoment ((pureStateProjector ψ).partialTraceRight) k) ^ 2
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) ≤
      2 * (k.factorial : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ (2 * k) *
        (k : ℝ) ^ 2 * (effDim4 ((pureStateProjector ψ).partialTraceRight))⁻¹ +
      18 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / (Fintype.card dB : ℝ) := by
  obtain ⟨_, _⟩ := nonempty_of_unit_bipartite hψ
  let σA := (pureStateProjector ψ).partialTraceRight
  let q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  let M := unnormalizedScroogeMoment σA k
  let μH := TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)
  let DB : ℝ := (Fintype.card dB : ℝ)
  let M_q (V : Matrix.unitaryGroup dB ℂ) :=
    unnormalizedProjectedMoment q (scrambledBipartiteState V.1 ψ) k
  have hDB_pos : 0 < DB := Nat.cast_pos.mpr Fintype.card_pos
  have hσA_dm : σA.IsDensityMatrix := isDensityMatrix_partialTraceRight_pureStateProjector hψ
  have hcont_mat (I J : Fin k → dA) : Continuous (fun V ↦ M_q V I J) := by
    simp_rw [M_q, unnormalizedProjectedMoment_apply, tensorPower_apply, condBlockProjector_apply,
      scrambledBipartiteState_apply]
    exact continuous_finsetSum _ fun z _ ↦ continuous_const.mul <|
      continuous_finsetProd _ fun _ _ ↦
        (continuous_finsetSum _ fun b _ ↦
          (continuous_unitary_entry z b).mul continuous_const).mul
          (continuous_star.comp (continuous_finsetSum _ fun b _ ↦
            (continuous_unitary_entry z b).mul continuous_const))
  have hint_sq : Integrable (fun V ↦ hsNorm (M_q V) ^ 2) μH := by
    have heq : (fun V ↦ hsNorm (M_q V) ^ 2) = fun V ↦ ∑ I, ∑ J, (M_q V I J * M_q V J I).re :=
      funext fun V ↦ by
        rw [hsNorm_sq_of_isHermitian (isHermitian_unnormalizedProjectedMoment q _ k)]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        rfl
    rw [heq]
    exact TauCeti.integrable_continuousMap (Matrix.unitaryGroup dB ℂ) ⟨_,
      continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
        Complex.continuous_re.comp ((hcont_mat I J).mul (hcont_mat J I))⟩
  have hint_cross : Integrable (fun V ↦ (M_q V * M).trace.re) μH :=
    TauCeti.integrable_continuousMap (Matrix.unitaryGroup dB ℂ) ⟨_, by
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Complex.continuous_re.comp <| continuous_finsetSum _ fun I _ ↦
        continuous_finsetSum _ fun J _ ↦ (hcont_mat I J).mul continuous_const⟩
  have hexpand : ∫ V, hsNorm (M_q V - M) ^ 2 ∂μH =
      (∫ V, hsNorm (M_q V) ^ 2 ∂μH) - 2 * (∫ V, (M_q V * M).trace.re ∂μH) + hsNorm M ^ 2 := by
    have hpt (V) : hsNorm (M_q V - M) ^ 2 =
        hsNorm (M_q V) ^ 2 - 2 * (M_q V * M).trace.re + hsNorm M ^ 2 := by
      have hAH := isHermitian_unnormalizedProjectedMoment q (scrambledBipartiteState V.1 ψ) k
      have hMH := isHermitian_unnormalizedScroogeMoment σA k
      rw [hsNorm_sq_of_isHermitian (hAH.sub hMH), hsNorm_sq_of_isHermitian hAH,
        hsNorm_sq_of_isHermitian hMH, show ((M_q V - M) * (M_q V - M)).trace =
          (M_q V * M_q V).trace - (2 : ℂ) * (M_q V * M).trace + (M * M).trace by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_sub, Matrix.trace_mul_comm M (M_q V)]; ring]
      simp [two_mul]; rfl
    simp_rw [hpt]
    rw [integral_sub_add_real hint_sq (hint_cross.const_mul 2) (integrable_const (hsNorm M ^ 2)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hM_le_cross : hsNorm M ^ 2 ≤ ∫ V, (M_q V * M).trace.re ∂μH :=
    hsNorm_unnormalizedScroogeMoment_le_cross hψ hAB k
  have hM_lb : (k.factorial : ℝ) * hsNorm σA ^ (2 * k) *
      (1 - 2 * ((Nat.choose k 2 : ℝ) * (effDim4 σA)⁻¹)) ≤ hsNorm M ^ 2 :=
    hsNorm_unnormalizedScroogeMoment_lb hσA_dm k
  let B_eff : ℝ := (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) /
    (1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2))
  let A_DB : ℝ := 8 * ((Nat.choose (2 * k) 2 : ℝ) / DB) ^ 2
  have hsq_ub := integral_haar_scrambled_hsNorm_sq_proxy_ub hψ hk hDB hsmall2k hlow
  have hlow_den_pos :
      0 < 1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) := by
    linarith [mul_nonneg (Nat.cast_nonneg (Nat.choose k 2))
      (div_nonneg (sq_nonneg (Matrix.schattenNorm 4 σA)) (sq_nonneg (hsNorm σA)))]
  have hB_eff_le : B_eff ≤ (k : ℝ) ^ 2 * (effDim4 σA)⁻¹ := by
    have hden : (1 : ℝ) / 2 ≤
        1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) := by linarith
    have hch : 2 * (Nat.choose k 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast two_mul_choose_two_le_sq k
    rw [inv_effDim4_eq]; dsimp only [B_eff]; rw [div_le_iff₀ hlow_den_pos]
    have hnn : 0 ≤ Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hch hnn,
      mul_le_mul_of_nonneg_left hden (mul_nonneg (sq_nonneg (k : ℝ)) hnn)]
  have hB_eff_le_one : B_eff ≤ 1 := by linarith [one_add_lowpurity_ratio_le_two hσA_dm hlow]
  have hADB_le : A_DB ≤ 2 * (Nat.choose (2 * k) 2 : ℝ) / DB := by
    have h4 : (Nat.choose (2 * k) 2 : ℝ) / DB ≤ 1 / 4 := by rw [div_le_iff₀ hDB_pos]; linarith
    dsimp only [A_DB]; rw [sq, ← mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hch2k : (Nat.choose (2 * k) 2 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
    have hr : 2 * (Nat.choose (2 * k) 2 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
      exact_mod_cast (two_mul_choose_two_le_sq (2 * k)).trans_eq (by ring)
    linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 k hk
  have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
  have hfac_le_sq : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by nlinarith
  have hhs2k_le1 : hsNorm σA ^ (2 * k) ≤ 1 :=
    pow_le_one₀ (hsNorm_nonneg σA) (hsNorm_le_one_of_isDensityMatrix hσA_dm)
  have hcross_DB : (k.factorial : ℝ) * hsNorm σA ^ (2 * k) * A_DB * (1 + B_eff) ≤
      8 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / DB := by
    calc (k.factorial : ℝ) * hsNorm σA ^ (2 * k) * A_DB * (1 + B_eff)
        ≤ (k.factorial : ℝ) * 1 * (2 * (Nat.choose (2 * k) 2 : ℝ) / DB) * 2 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hhs2k_le1 (Nat.cast_nonneg _))
            hADB_le (by dsimp only [A_DB]; positivity) (by positivity))
            (by linarith) (by dsimp only [B_eff]; positivity) (by positivity)
      _ = 4 * (k.factorial : ℝ) * (Nat.choose (2 * k) 2 : ℝ) / DB := by ring
      _ ≤ 4 * (k.factorial : ℝ) ^ 2 * (2 * (k : ℝ) ^ 2) / DB := div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hfac_le_sq (by norm_num)) hch2k
            (Nat.cast_nonneg _) (by positivity)) hDB_pos.le
      _ = 8 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / DB := by ring
  have hrem_DB : 2 / DB + (k.factorial : ℝ) ^ 2 * (4 * (Nat.choose (2 * k) 2 : ℝ)) / DB ≤
      10 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / DB := by
    have hfac2_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by nlinarith
    have h1 : (2 : ℝ) ≤ 2 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
      nlinarith [mul_le_mul hfac2_ge1 hk_ge1 zero_le_one (sq_nonneg (k.factorial : ℝ))]
    have h2 : (k.factorial : ℝ) ^ 2 * (4 * (Nat.choose (2 * k) 2 : ℝ)) ≤
        8 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hch2k (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (k.factorial : ℝ))
      linarith
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hDB_pos.le
  have hch_k : 2 * ((Nat.choose k 2 : ℝ) * (effDim4 σA)⁻¹) ≤ (k : ℝ) ^ 2 * (effDim4 σA)⁻¹ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast two_mul_choose_two_le_sq k)
      (inv_nonneg.mpr (effDim4_nonneg σA))
  have heff_part : (k.factorial : ℝ) * hsNorm σA ^ (2 * k) * B_eff +
      (k.factorial : ℝ) * hsNorm σA ^ (2 * k) *
        (2 * ((Nat.choose k 2 : ℝ) * (effDim4 σA)⁻¹)) ≤
      2 * (k.factorial : ℝ) * hsNorm σA ^ (2 * k) * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹ := by
    have hpre : 0 ≤ (k.factorial : ℝ) * hsNorm σA ^ (2 * k) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hsNorm_nonneg σA) _)
    linarith [mul_le_mul_of_nonneg_left hB_eff_le hpre, mul_le_mul_of_nonneg_left hch_k hpre]
  rw [hexpand]
  calc (∫ V, hsNorm (M_q V) ^ 2 ∂μH) - 2 * (∫ V, (M_q V * M).trace.re ∂μH) + hsNorm M ^ 2
      ≤ (∫ V, hsNorm (M_q V) ^ 2 ∂μH) - hsNorm M ^ 2 := by linarith [hM_le_cross]
    _ ≤ (2 / DB + (k.factorial : ℝ) * hsNorm σA ^ (2 * k) * (1 + A_DB) * (1 + B_eff) +
          (k.factorial : ℝ) ^ 2 * (4 * (Nat.choose (2 * k) 2 : ℝ)) / DB) -
          ((k.factorial : ℝ) * hsNorm σA ^ (2 * k) *
            (1 - 2 * ((Nat.choose k 2 : ℝ) * (effDim4 σA)⁻¹))) := sub_le_sub hsq_ub hM_lb
    _ = ((k.factorial : ℝ) * hsNorm σA ^ (2 * k) * B_eff +
          (k.factorial : ℝ) * hsNorm σA ^ (2 * k) *
            (2 * ((Nat.choose k 2 : ℝ) * (effDim4 σA)⁻¹))) +
          (k.factorial : ℝ) * hsNorm σA ^ (2 * k) * A_DB * (1 + B_eff) +
          (2 / DB + (k.factorial : ℝ) ^ 2 * (4 * (Nat.choose (2 * k) 2 : ℝ)) / DB) := by ring
    _ ≤ 2 * (k.factorial : ℝ) * hsNorm σA ^ (2 * k) * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹ +
          8 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / DB +
          10 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / DB :=
        add_le_add (add_le_add heff_part hcross_DB) hrem_DB
    _ = 2 * (k.factorial : ℝ) * hsNorm σA ^ (2 * k) * (k : ℝ) ^ 2 * (effDim4 σA)⁻¹ +
          18 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / DB := by ring

/-- **Relative `2k`-design proxy Hilbert–Schmidt bound (`arXiv:2601.00266v3`, App. E
l.2228–2260 & l.2284).** Transfers `scrambled_haar_proxy_hsNorm_sq_le` to any probability
measure `μ` and measurable `U : Ω → Matrix.unitaryGroup dB ℂ` forming a relative-error unitary
`2k`-design with error `ε`. -/
theorem scrambled_2kdesign_proxy_hsNorm_sq_le {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hdes : IsRelativeUnitaryDesign μ U (2 * k) ε)
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1)
    (hAB : Fintype.card dA ≤ Fintype.card dB)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hsmall2k : 2 * (Nat.choose (2 * k) 2 : ℝ) *
      hsNorm ((pureStateProjector ψ).partialTraceRight) ≤ 1)
    (hlow : 2 * (Nat.choose k 2 : ℝ) *
      (Matrix.schattenNorm 4 ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) ≤ 1) :
    ∫ ω : Ω,
        hsNorm (unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹)
          (scrambledBipartiteState (U ω).1 ψ) k -
          unnormalizedScroogeMoment ((pureStateProjector ψ).partialTraceRight) k) ^ 2 ∂μ ≤
      (k.factorial : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ (2 * k) *
        (4 * ε + 2 * (k : ℝ) ^ 2 * (effDim4 ((pureStateProjector ψ).partialTraceRight))⁻¹) +
      2 * ε +
      18 * (k.factorial : ℝ) ^ 2 * (k : ℝ) ^ 2 / (Fintype.card dB : ℝ) := by
  obtain ⟨_, _⟩ := nonempty_of_unit_bipartite hψ
  let σA := (pureStateProjector ψ).partialTraceRight
  let q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  let M := unnormalizedScroogeMoment σA k
  let μH := TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)
  have hσA_dm : σA.IsDensityMatrix := isDensityMatrix_partialTraceRight_pureStateProjector hψ
  have hσA_ne : σA ≠ 0 := fun h0 ↦ (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h0] using hσA_dm.trace)
  have hnormH (V : Matrix.unitaryGroup dB ℂ) :
      ∑ p : dA × dB, ‖scrambledBipartiteState V.1 ψ p‖ ^ 2 = 1 := by
    rw [norm_sq_scrambledBipartiteState, hψ]
  have hnormU (ω : Ω) :
      ∑ p : dA × dB, ‖scrambledBipartiteState (U ω).1 ψ p‖ ^ 2 = 1 := by
    rw [norm_sq_scrambledBipartiteState, hψ]
  have h2k_rel := isRelativeOperatorApprox_scrambledBipartiteState hU hdes ψ
  have hintH :=
    integrable_tensorPower_scrambledBipartiteState aestronglyMeasurable_haar_id ψ (2 * k)
  have hintU := integrable_tensorPower_scrambledBipartiteState hU ψ (2 * k)
  have hε_nn : 0 ≤ ε := nonneg_of_isRelativeOperatorApprox_unit hnormH hnormU h2k_rel
    (fun I ↦ hintH I I) (fun I ↦ hintU I I)
  have hdiff := projens_relerrorgens_bound_of_unit (q := q) (M := M)
    (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (posSemidef_unnormalizedScroogeMoment σA k)
    hnormH hnormU h2k_rel hintH hintU
  have hlow_lt : (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) < 1 := by
    linarith [mul_nonneg (Nat.cast_nonneg (Nat.choose k 2))
      (div_nonneg (sq_nonneg (Matrix.schattenNorm 4 σA)) (sq_nonneg (hsNorm σA)))]
  have hcross_ub : ∫ V : Matrix.unitaryGroup dB ℂ,
      (unnormalizedProjectedMoment q (scrambledBipartiteState V.1 ψ) k * M).trace.re ∂μH ≤
      2 * (k.factorial : ℝ) * hsNorm σA ^ (2 * k) := by
    rw [integral_haar_trace_scrambled_unnormalizedProjectedMoment_mul_scrooge ψ k]
    let Tsq : ℝ := (tensorPower k (σA * σA) * Matrix.haarStateMoment dA k).trace.re
    have hDAk_pos : (0 : ℝ) < (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) :=
      Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)
    have hDBk_pos : (0 : ℝ) < (Matrix.symSubspaceDim (Fintype.card dB) k : ℝ) :=
      Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)
    have hfk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hrA_le1 : (Fintype.card dA : ℝ) ^ k /
        (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) ≤ 1 := by
      rw [div_le_one (mul_pos hfk_pos hDAk_pos)]
      exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim (Fintype.card dA) k
    have hrB_le1 : (Fintype.card dB : ℝ) ^ k /
        (k.factorial * Matrix.symSubspaceDim (Fintype.card dB) k : ℝ) ≤ 1 := by
      rw [div_le_one (mul_pos hfk_pos hDBk_pos)]
      exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim (Fintype.card dB) k
    have hT_ub :=
      re_trace_tensorPower_sq_mul_haarStateMoment_le hσA_dm.posSemidef hσA_ne k hlow_lt
    have hB_le2 := one_add_lowpurity_ratio_le_two hσA_dm hlow
    have halg : ((Fintype.card dB : ℝ) ^ k * (Fintype.card dA : ℝ) ^ k /
        (Matrix.symSubspaceDim (Fintype.card dB) k : ℝ)) * Tsq =
        ((k.factorial : ℝ) * ((Fintype.card dB : ℝ) ^ k /
          (k.factorial * Matrix.symSubspaceDim (Fintype.card dB) k : ℝ)) *
          ((Fintype.card dA : ℝ) ^ k /
            (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ))) *
          ((k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * Tsq) := by
      field_simp [hfk_pos.ne', hDAk_pos.ne', hDBk_pos.ne']
    rw [halg]
    have hTsq_nn : 0 ≤ Tsq := re_trace_sq_haarStateMoment_nonneg hσA_dm k
    have hT_nn : 0 ≤ (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * Tsq :=
      mul_nonneg (mul_nonneg hfk_pos.le hDAk_pos.le) hTsq_nn
    calc _ ≤ ((k.factorial : ℝ) * 1 * 1) * (hsNorm σA ^ (2 * k) * 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrB_le1 hfk_pos.le) hrA_le1
            (by positivity) (by positivity))
            (hT_ub.trans (mul_le_mul_of_nonneg_left hB_le2 (pow_nonneg (hsNorm_nonneg σA) _)))
            hT_nn (by positivity)
      _ = 2 * (k.factorial : ℝ) * hsNorm σA ^ (2 * k) := by ring
  have hsum_prob_ub : ∫ V : Matrix.unitaryGroup dB ℂ,
      (∑ zB : dB, q zB ^ (1 - (k : ℤ)) *
        projOutcomeProb (scrambledBipartiteState V.1 ψ) zB ^ k) ^ 2 ∂μH ≤ 2 := by
    have hq_pow (V : Matrix.unitaryGroup dB ℂ) :
        (∑ zB : dB, q zB ^ (1 - (k : ℤ)) *
          projOutcomeProb (scrambledBipartiteState V.1 ψ) zB ^ k) ^ 2 =
        (Fintype.card dB : ℝ) ^ (2 * k - 2) *
          (∑ zB : dB, projOutcomeProb (scrambledBipartiteState V.1 ψ) zB ^ k) ^ 2 := by
      have hqz (zB : dB) : q zB ^ (1 - (k : ℤ)) = (Fintype.card dB : ℝ) ^ (k - 1) := by
        simp only [q, inv_zpow', neg_sub]
        rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      simp_rw [hqz, ← Finset.mul_sum, mul_pow, ← pow_mul, show (k - 1) * 2 = 2 * k - 2 by omega]
    simp_rw [hq_pow]; rw [integral_const_mul]
    have hsmall2k_lt : (Nat.choose (2 * k) 2 : ℝ) * hsNorm σA < 1 := by
      linarith [mul_nonneg (Nat.cast_nonneg (Nat.choose (2 * k) 2)) (hsNorm_nonneg σA)]
    exact (integral_haar_scrambled_sq_sum_projOutcomeProb_pow_le hψ hk hsmall2k_lt).trans
      (one_add_choose_ratio_le_two hσA_dm hsmall2k)
  have hhaar := scrambled_haar_proxy_hsNorm_sq_le hψ hk hAB hDB hsmall2k hlow
  have habs := (abs_sub_le_iff.mp hdiff).2
  have hshift : ε * (2 * (∫ V : Matrix.unitaryGroup dB ℂ,
        (unnormalizedProjectedMoment q (scrambledBipartiteState V.1 ψ) k * M).trace.re ∂μH) +
      ∫ V : Matrix.unitaryGroup dB ℂ,
        (∑ zB : dB, q zB ^ (1 - (k : ℤ)) *
          projOutcomeProb (scrambledBipartiteState V.1 ψ) zB ^ k) ^ 2 ∂μH) ≤
      ε * (4 * (k.factorial : ℝ) * hsNorm σA ^ (2 * k) + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hε_nn
  linarith

end Papers.arxiv_2601_00266
