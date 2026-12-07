module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_24675.ChannelModel
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Midpoint Representation and Exact Block Moments

This module formalizes the midpoint representation of the pulse-position modulation (PPM)
variational distance and the exact moments and Hoeffding tail of the centered block likelihood
ratio average `B_m`.

## Main declarations

* `bhattacharyyaBlock`, `bhattacharyyaBlock_pos`, `bhattacharyyaBlock_le_one`,
  `midpointBlockPMF`, `llrBlock`, `llrSum`, `tvPMF_ppmBlockProdPMF_midpoint`:
  the one-block Bhattacharyya coefficient `ρ_m`, geometric midpoint law `H_m`, block
  log-likelihood ratio `llrBlock`, block-sum `L_{m,l}`, and the exact midpoint overlap identity
  (Lemma 1).
* `singleLetterA`, `blockRatioMean`, `toReal_ppmBlockPMF_eq_mul_one_add`,
  `aMin`, `aMax`, `aMin_lt_aMax`, `blockRatioMean_abs_gt_half_le`,
  `integral_blockRatioMean_eq_zero`, `integral_blockRatioMean_sq`,
  `integral_blockRatioMean_cube`, `integral_blockRatioMean_pow_four`,
  `integral_abs_blockRatioMean_cube_le`:
  single-letter variable `A(z)`, block average `B_m`, exact first through fourth moments under
  `Q₀^{⊗ m}`, third-moment bound, and two-sided Hoeffding tail on `{|B_m| > 1 / 2}`.

## Source correspondence

`latex_0920.tex` (`arXiv:2609.24675v2`):
* Section III.A and Appendix A: midpoint representation and Lemma 1.
* Section III.B and Appendix B.1: `A(z)`, `B_m`, exact moments, and
  Hoeffding tail.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2609_24675

section MidpointRepresentation

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (C : BinaryCovertDMC Y Z)

/-- One-block Bhattacharyya coefficient
`ρ_m = ∑ z : Fin m → Z, √((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal)`.
-/
noncomputable def bhattacharyyaBlock (m : ℕ) (hm : 0 < m) : ℝ :=
  ∑ z : Fin m → Z,
    Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal)

/-- Definitional unfolding of `bhattacharyyaBlock`. -/
theorem bhattacharyyaBlock_def (m : ℕ) (hm : 0 < m) :
    bhattacharyyaBlock C m hm = ∑ z : Fin m → Z,
      Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal) :=
  rfl

/-- Every term in the Bhattacharyya sum is nonnegative. -/
theorem bhattacharyyaBlock_nonneg (m : ℕ) (hm : 0 < m) :
    0 ≤ bhattacharyyaBlock C m hm :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

private lemma exists_pos_Q₁_Q₀ :
    ∃ z₁ : Z, 0 < (C.Q₁ z₁).toReal ∧ 0 < (C.Q₀ z₁).toReal := by
  have hsum : ∑ z : Z, (C.Q₁ z).toReal = 1 := C.Q₁.sum_toReal_eq_one
  have hne_zero : ∃ z₁ : Z, (C.Q₁ z₁).toReal ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ z : Z, (C.Q₁ z).toReal = 0 := Finset.sum_eq_zero fun z _ ↦ h z
    linarith
  obtain ⟨z₁, hz₁_ne⟩ := hne_zero
  have hz₁_pos : 0 < (C.Q₁ z₁).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz₁_ne)
  have hQ₁_ne : C.Q₁ z₁ ≠ 0 := by
    intro h0
    simp [h0] at hz₁_ne
  have hQ₀_ne : C.Q₀ z₁ ≠ 0 := fun h0 ↦ hQ₁_ne (C.warden_ac z₁ h0)
  have hz₀_pos : 0 < (C.Q₀ z₁).toReal := ENNReal.toReal_pos hQ₀_ne (C.Q₀.apply_ne_top z₁)
  exact ⟨z₁, hz₁_pos, hz₀_pos⟩

/-- For every `m ≥ 1`, `0 < bhattacharyyaBlock C m hm`. -/
theorem bhattacharyyaBlock_pos (m : ℕ) (hm : 0 < m) :
    0 < bhattacharyyaBlock C m hm := by
  obtain ⟨z₁, hz₁, hz₀⟩ := exists_pos_Q₁_Q₀ C
  let zvec : Fin m → Z := fun _ ↦ z₁
  have hj₀ : Fin m := ⟨0, hm⟩
  have hppm_pos : 0 < (ppmBlockPMF C.Q₀ C.Q₁ m hm zvec).toReal := by
    rw [toReal_ppmBlockPMF_apply]
    refine mul_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hm)) ?_
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) ?_
    refine ⟨hj₀, Finset.mem_univ _, mul_pos hz₁ (Finset.prod_pos fun _ _ ↦ hz₀)⟩
  have hq_pos : 0 < (constProdPMF C.Q₀ m zvec).toReal := by
    rw [constProdPMF_def, toReal_prodPMF_apply]
    exact Finset.prod_pos fun _ _ ↦ hz₀
  have hterm_pos :
      0 < Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm zvec).toReal *
        (constProdPMF C.Q₀ m zvec).toReal) :=
    Real.sqrt_pos.mpr (mul_pos hppm_pos hq_pos)
  have hsum :
      Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm zvec).toReal *
          (constProdPMF C.Q₀ m zvec).toReal) ≤ bhattacharyyaBlock C m hm := by
    rw [bhattacharyyaBlock_def]
    exact Finset.single_le_sum
      (f := fun z ↦ Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal *
        (constProdPMF C.Q₀ m z).toReal))
      (fun z _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ zvec)
  exact lt_of_lt_of_le hterm_pos hsum

/-- Upper bound `bhattacharyyaBlock C m hm ≤ 1` via `√(ab) ≤ (a + b) / 2`. -/
theorem bhattacharyyaBlock_le_one (m : ℕ) (hm : 0 < m) :
    bhattacharyyaBlock C m hm ≤ 1 := by
  rw [bhattacharyyaBlock_def]
  have hpt : ∀ z : Fin m → Z,
      Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal) ≤
        ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal + (constProdPMF C.Q₀ m z).toReal) / 2 := by
    intro z
    have hp : 0 ≤ (ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal := ENNReal.toReal_nonneg
    have hq : 0 ≤ (constProdPMF C.Q₀ m z).toReal := ENNReal.toReal_nonneg
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal -
      (constProdPMF C.Q₀ m z).toReal)]
  calc
    ∑ z : Fin m → Z,
        Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal)
        ≤ ∑ z : Fin m → Z,
            ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal + (constProdPMF C.Q₀ m z).toReal) / 2 :=
          Finset.sum_le_sum fun z _ ↦ hpt z
    _ = ((∑ z, (ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal) +
          (∑ z, (constProdPMF C.Q₀ m z).toReal)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 1 := by
          rw [(ppmBlockPMF C.Q₀ C.Q₁ m hm).sum_toReal_eq_one,
            (constProdPMF C.Q₀ m).sum_toReal_eq_one]
          norm_num

/-- Geometric midpoint probability mass function `H_m` on `Fin m → Z` defined by
`H_m(z) = √(P_m(z) * Q₀^{⊗ m}(z)) / ρ_m`. -/
noncomputable def midpointBlockPMF (m : ℕ) (hm : 0 < m) : PMF (Fin m → Z) :=
  PMF.ofFintype
    (fun z ↦ ENNReal.ofReal
      (Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal) /
        bhattacharyyaBlock C m hm))
    (by
      have hρ_pos : 0 < bhattacharyyaBlock C m hm := bhattacharyyaBlock_pos C m hm
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦
        div_nonneg (Real.sqrt_nonneg _) hρ_pos.le]
      rw [← Finset.sum_div, ← bhattacharyyaBlock_def, div_self hρ_pos.ne', ENNReal.ofReal_one])

/-- Definitional pointwise evaluation of `midpointBlockPMF`. -/
@[simp, grind =]
theorem midpointBlockPMF_apply (m : ℕ) (hm : 0 < m) (z : Fin m → Z) :
    midpointBlockPMF C m hm z = ENNReal.ofReal
      (Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal) /
        bhattacharyyaBlock C m hm) :=
  rfl

/-- Real-valued pointwise evaluation of `midpointBlockPMF`. -/
theorem toReal_midpointBlockPMF_apply (m : ℕ) (hm : 0 < m) (z : Fin m → Z) :
    (midpointBlockPMF C m hm z).toReal =
      Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal) /
        bhattacharyyaBlock C m hm := by
  rw [midpointBlockPMF_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (Real.sqrt_nonneg _) (bhattacharyyaBlock_nonneg C m hm)

/-- Characterization of when `midpointBlockPMF C m hm z = 0`. -/
theorem midpointBlockPMF_eq_zero_iff (m : ℕ) (hm : 0 < m) (z : Fin m → Z) :
    midpointBlockPMF C m hm z = 0 ↔
      ppmBlockPMF C.Q₀ C.Q₁ m hm z = 0 ∨ constProdPMF C.Q₀ m z = 0 := by
  have hρ_pos : 0 < bhattacharyyaBlock C m hm := bhattacharyyaBlock_pos C m hm
  rw [midpointBlockPMF_apply, ENNReal.ofReal_eq_zero, div_nonpos_iff]
  have hsq_nn :
      0 ≤ Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal) :=
    Real.sqrt_nonneg _
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
    · exfalso; linarith
    · have hsq0 :
          Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal *
            (constProdPMF C.Q₀ m z).toReal) = 0 :=
        le_antisymm h1 hsq_nn
      rw [Real.sqrt_eq_zero (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        mul_eq_zero] at hsq0
      rw [ENNReal.toReal_eq_zero_iff, ENNReal.toReal_eq_zero_iff] at hsq0
      rcases hsq0 with (hP | hP_top) | (hQ | hQ_top)
      · exact Or.inl hP
      · exact absurd hP_top ((ppmBlockPMF C.Q₀ C.Q₁ m hm).apply_ne_top z)
      · exact Or.inr hQ
      · exact absurd hQ_top ((constProdPMF C.Q₀ m).apply_ne_top z)
  · rintro (hP | hQ)
    · right; refine ⟨by simp [hP], hρ_pos.le⟩
    · right; refine ⟨by simp [hQ], hρ_pos.le⟩

/-- Upper bound `H_m(z) ≤ (√(P_m(z) / Q₀^{⊗ m}(z)) / ρ_m) * Q₀^{⊗ m}(z)` (with equality when
`Q₀^{⊗ m}(z) > 0`). -/
theorem toReal_midpointBlockPMF_le (m : ℕ) (hm : 0 < m) (z : Fin m → Z) :
    (midpointBlockPMF C m hm z).toReal ≤
      (Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal / (constProdPMF C.Q₀ m z).toReal) /
        bhattacharyyaBlock C m hm) * (constProdPMF C.Q₀ m z).toReal := by
  rw [toReal_midpointBlockPMF_apply]
  by_cases hQ : constProdPMF C.Q₀ m z = 0
  · simp [hQ]
  · have hQ_pos : 0 < (constProdPMF C.Q₀ m z).toReal :=
      ENNReal.toReal_pos hQ ((constProdPMF C.Q₀ m).apply_ne_top z)
    have hP_nn : 0 ≤ (ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal := ENNReal.toReal_nonneg
    have hsqrt :
        Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal) =
          Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal / (constProdPMF C.Q₀ m z).toReal) *
            (constProdPMF C.Q₀ m z).toReal := by
      have hid : (ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal =
          ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal / (constProdPMF C.Q₀ m z).toReal) *
            (constProdPMF C.Q₀ m z).toReal ^ 2 := by
        field_simp [hQ_pos.ne']
      rw [hid, Real.sqrt_mul (div_nonneg hP_nn hQ_pos.le), Real.sqrt_sq hQ_pos.le]
    rw [hsqrt, div_mul_eq_mul_div, mul_div_right_comm]

/-- Equality version of `toReal_midpointBlockPMF_le` for all `z`. -/
theorem toReal_midpointBlockPMF_eq (m : ℕ) (hm : 0 < m) (z : Fin m → Z) :
    (midpointBlockPMF C m hm z).toReal =
      (Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal / (constProdPMF C.Q₀ m z).toReal) /
        bhattacharyyaBlock C m hm) * (constProdPMF C.Q₀ m z).toReal := by
  by_cases hQ : constProdPMF C.Q₀ m z = 0
  · rw [toReal_midpointBlockPMF_apply]; simp [hQ]
  · have hQ_pos : 0 < (constProdPMF C.Q₀ m z).toReal :=
      ENNReal.toReal_pos hQ ((constProdPMF C.Q₀ m).apply_ne_top z)
    have hP_nn : 0 ≤ (ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal := ENNReal.toReal_nonneg
    rw [toReal_midpointBlockPMF_apply]
    have hsqrt :
        Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal) =
          Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal / (constProdPMF C.Q₀ m z).toReal) *
            (constProdPMF C.Q₀ m z).toReal := by
      have hid : (ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal =
          ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal / (constProdPMF C.Q₀ m z).toReal) *
            (constProdPMF C.Q₀ m z).toReal ^ 2 := by
        field_simp [hQ_pos.ne']
      rw [hid, Real.sqrt_mul (div_nonneg hP_nn hQ_pos.le), Real.sqrt_sq hQ_pos.le]
    rw [hsqrt, div_mul_eq_mul_div, mul_div_right_comm]

/-- One-block log-likelihood ratio `C_m(z) = log(P_m(z) / Q₀^{⊗ m}(z))`. -/
noncomputable def llrBlock (m : ℕ) (hm : 0 < m) (z : Fin m → Z) : ℝ :=
  Real.log ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal / (constProdPMF C.Q₀ m z).toReal)

/-- Definitional unfolding of `llrBlock`. -/
theorem llrBlock_def (m : ℕ) (hm : 0 < m) (z : Fin m → Z) :
    llrBlock C m hm z =
      Real.log ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal / (constProdPMF C.Q₀ m z).toReal) :=
  rfl

/-- `l`-block sum of log-likelihood ratios `L_{m,l}(z) = ∑ i : Fin l, C_m(z i)`. -/
noncomputable def llrSum (m l : ℕ) (hm : 0 < m) (z : Fin l → Fin m → Z) : ℝ :=
  ∑ i : Fin l, llrBlock C m hm (z i)

/-- Definitional unfolding of `llrSum`. -/
theorem llrSum_def (m l : ℕ) (hm : 0 < m) (z : Fin l → Fin m → Z) :
    llrSum C m l hm z = ∑ i : Fin l, llrBlock C m hm (z i) := rfl

private lemma min_eq_sqrt_mul_exp_neg_abs_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b = Real.sqrt (a * b) * Real.exp (-|Real.log (a / b)| / 2) := by
  have hexp_sqrt : ∀ {u : ℝ}, 0 < u → Real.exp (Real.log u / 2) = Real.sqrt u := fun {u} hu ↦ by
    rw [← Real.log_sqrt hu.le, Real.exp_log (Real.sqrt_pos.mpr hu)]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    have hdiv : a / b ≤ 1 := (div_le_one hb).mpr hab
    have hlog : Real.log (a / b) ≤ 0 := Real.log_nonpos (div_pos ha hb).le hdiv
    rw [abs_of_nonpos hlog, neg_neg, hexp_sqrt (div_pos ha hb), Real.sqrt_mul ha.le,
      Real.sqrt_div ha.le, mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hb).ne',
      Real.mul_self_sqrt ha.le]
  · rw [min_eq_right hba]
    have hdiv : 1 ≤ a / b := (one_le_div hb).mpr hba
    have hlog : 0 ≤ Real.log (a / b) := Real.log_nonneg hdiv
    rw [abs_of_nonneg hlog, neg_div, Real.exp_neg, hexp_sqrt (div_pos ha hb),
      Real.sqrt_mul ha.le, Real.sqrt_div ha.le, inv_div, mul_div_assoc', mul_assoc,
      Real.mul_self_sqrt hb.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ha).ne']

/-- **Lemma 1 (Midpoint representation of variational distance overlap)**:
`1 - tvPMF (P_m^{⊗ l}) ((Q₀^{⊗ m})^{⊗ l}) = ρ_m^l * E_{H_m^{⊗ l}}[exp(-|L_{m,l}| / 2)]`. -/
theorem tvPMF_ppmBlockProdPMF_midpoint (m l : ℕ) (hm : 0 < m) :
    1 - tvPMF (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm) (constProdPMF (constProdPMF C.Q₀ m) l) =
      (bhattacharyyaBlock C m hm) ^ l * ∑ z : Fin l → Fin m → Z,
        (constProdPMF (midpointBlockPMF C m hm) l z).toReal *
          Real.exp (-|llrSum C m l hm z| / 2) := by
  rw [tvPMF_eq_one_sub_sum_min, sub_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hP_eq : (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm z).toReal =
      ∏ i : Fin l, (ppmBlockPMF C.Q₀ C.Q₁ m hm (z i)).toReal := by
    rw [ppmBlockProdPMF_def, constProdPMF_def, toReal_prodPMF_apply]
  have hQ_eq : (constProdPMF (constProdPMF C.Q₀ m) l z).toReal =
      ∏ i : Fin l, (constProdPMF C.Q₀ m (z i)).toReal := by
    rw [constProdPMF_def, toReal_prodPMF_apply]
  have hH_eq : (constProdPMF (midpointBlockPMF C m hm) l z).toReal =
      ∏ i : Fin l, (midpointBlockPMF C m hm (z i)).toReal := by
    rw [constProdPMF_def, toReal_prodPMF_apply]
  by_cases hzero : ∃ i : Fin l,
      ppmBlockPMF C.Q₀ C.Q₁ m hm (z i) = 0 ∨ constProdPMF C.Q₀ m (z i) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hH0 : midpointBlockPMF C m hm (z i₀) = 0 :=
      (midpointBlockPMF_eq_zero_iff C m hm (z i₀)).mpr hi₀
    have hHprod0 : (constProdPMF (midpointBlockPMF C m hm) l z).toReal = 0 := by
      rw [hH_eq]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hH0])
    have hmin0 : min (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm z).toReal
        (constProdPMF (constProdPMF C.Q₀ m) l z).toReal = 0 := by
      rcases hi₀ with hP0 | hQ0
      · have hPp0 : (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm z).toReal = 0 := by
          rw [hP_eq]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hP0])
        rw [hPp0]
        exact min_eq_left ENNReal.toReal_nonneg
      · have hQp0 : (constProdPMF (constProdPMF C.Q₀ m) l z).toReal = 0 := by
          rw [hQ_eq]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hQ0])
        rw [hQp0]
        exact min_eq_right ENNReal.toReal_nonneg
    rw [hmin0, hHprod0, zero_mul, mul_zero]
  · push Not at hzero
    have hPi_pos : ∀ i : Fin l, 0 < (ppmBlockPMF C.Q₀ C.Q₁ m hm (z i)).toReal := fun i ↦
      ENNReal.toReal_pos (hzero i).1 ((ppmBlockPMF C.Q₀ C.Q₁ m hm).apply_ne_top (z i))
    have hQi_pos : ∀ i : Fin l, 0 < (constProdPMF C.Q₀ m (z i)).toReal := fun i ↦
      ENNReal.toReal_pos (hzero i).2 ((constProdPMF C.Q₀ m).apply_ne_top (z i))
    have hP_pos : 0 < (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm z).toReal := by
      rw [hP_eq]
      exact Finset.prod_pos fun i _ ↦ hPi_pos i
    have hQ_pos : 0 < (constProdPMF (constProdPMF C.Q₀ m) l z).toReal := by
      rw [hQ_eq]
      exact Finset.prod_pos fun i _ ↦ hQi_pos i
    rw [min_eq_sqrt_mul_exp_neg_abs_log hP_pos hQ_pos]
    have hsqrt_prod :
        Real.sqrt ((ppmBlockProdPMF C.Q₀ C.Q₁ m l hm z).toReal *
            (constProdPMF (constProdPMF C.Q₀ m) l z).toReal) =
          (bhattacharyyaBlock C m hm) ^ l *
            (constProdPMF (midpointBlockPMF C m hm) l z).toReal := by
      have hρ_pos : 0 < bhattacharyyaBlock C m hm := bhattacharyyaBlock_pos C m hm
      rw [hP_eq, hQ_eq, hH_eq, ← Finset.prod_mul_distrib,
        Real.sqrt_prod Finset.univ fun i _ ↦ mul_nonneg (hPi_pos i).le (hQi_pos i).le]
      have hterm : ∀ i : Fin l,
          Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm (z i)).toReal *
              (constProdPMF C.Q₀ m (z i)).toReal) =
            bhattacharyyaBlock C m hm * (midpointBlockPMF C m hm (z i)).toReal := by
        intro i
        rw [toReal_midpointBlockPMF_apply, mul_div_cancel₀ _ hρ_pos.ne']
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hlog_eq :
        Real.log ((ppmBlockProdPMF C.Q₀ C.Q₁ m l hm z).toReal /
            (constProdPMF (constProdPMF C.Q₀ m) l z).toReal) =
          llrSum C m l hm z := by
      rw [hP_eq, hQ_eq, ← Finset.prod_div_distrib,
        Real.log_prod fun i _ ↦ div_ne_zero (hPi_pos i).ne' (hQi_pos i).ne']
      rfl
    rw [hsqrt_prod, hlog_eq, mul_assoc]

end MidpointRepresentation

section RatioAndMoments

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (C : BinaryCovertDMC Y Z)

/-- Single-letter centered likelihood ratio `A(z) = Q₁(z) / Q₀(z) - 1` (totalized to `0` when
`Q₀(z) = 0`, where `Q₀` assigns zero mass). -/
noncomputable def singleLetterA (z : Z) : ℝ :=
  if C.Q₀ z = 0 then 0 else (C.Q₁ z).toReal / (C.Q₀ z).toReal - 1

/-- Definitional unfolding of `singleLetterA`. -/
theorem singleLetterA_def (z : Z) :
    singleLetterA C z = if C.Q₀ z = 0 then 0 else (C.Q₁ z).toReal / (C.Q₀ z).toReal - 1 := rfl

/-- On `supp(Q₀)`, `singleLetterA C z = (Q₁ z).toReal / (Q₀ z).toReal - 1`. -/
theorem singleLetterA_of_ne_zero {z : Z} (hz : C.Q₀ z ≠ 0) :
    singleLetterA C z = (C.Q₁ z).toReal / (C.Q₀ z).toReal - 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hz

/-- At `Q₀ z = 0`, `singleLetterA C z = 0`. -/
theorem singleLetterA_of_eq_zero {z : Z} (hz : C.Q₀ z = 0) :
    singleLetterA C z = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

/-- Everywhere `0 ≤ 1 + singleLetterA C z`, and `1 + singleLetterA C z = Q₁ z / Q₀ z` when
`Q₀ z ≠ 0`. -/
theorem one_add_singleLetterA_nonneg (z : Z) : 0 ≤ 1 + singleLetterA C z := by
  by_cases hz : C.Q₀ z = 0
  · rw [singleLetterA_of_eq_zero C hz]; norm_num
  · rw [singleLetterA_of_ne_zero C hz, add_sub_cancel]
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Block average `B_m(z) = (1 / m) * ∑ j : Fin m, A(z j)`. -/
noncomputable def blockRatioMean (m : ℕ) (z : Fin m → Z) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, singleLetterA C (z j)

/-- Definitional unfolding of `blockRatioMean`. -/
theorem blockRatioMean_def (m : ℕ) (z : Fin m → Z) :
    blockRatioMean C m z = (1 / (m : ℝ)) * ∑ j : Fin m, singleLetterA C (z j) := rfl

/-- Everywhere `0 ≤ 1 + blockRatioMean C m z`. -/
theorem one_add_blockRatioMean_nonneg (m : ℕ) (z : Fin m → Z) :
    0 ≤ 1 + blockRatioMean C m z := by
  rw [blockRatioMean_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    calc
      0 ≤ (1 / (m : ℝ)) * ∑ j : Fin m, (1 + singleLetterA C (z j)) := by
            refine mul_nonneg (div_nonneg zero_le_one hm_pos.le) ?_
            exact Finset.sum_nonneg fun j _ ↦ one_add_singleLetterA_nonneg C (z j)
      _ = 1 + (1 / (m : ℝ)) * ∑ j : Fin m, singleLetterA C (z j) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, mul_add, one_div_mul_cancel hm_pos.ne']

/-- For `constProdPMF C.Q₀ m z ≠ 0`, `P_m(z) = Q₀^{⊗ m}(z) * (1 + B_m(z))`. -/
theorem toReal_ppmBlockPMF_eq_mul_one_add {m : ℕ} (hm : 0 < m) {z : Fin m → Z}
    (hz : constProdPMF C.Q₀ m z ≠ 0) :
    (ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal =
      (constProdPMF C.Q₀ m z).toReal * (1 + blockRatioMean C m z) := by
  have hz_coord : ∀ j : Fin m, C.Q₀ (z j) ≠ 0 := by
    intro j hj
    apply hz
    rw [constProdPMF_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  have hQ_pos : ∀ j : Fin m, 0 < (C.Q₀ (z j)).toReal := fun j ↦
    ENNReal.toReal_pos (hz_coord j) (C.Q₀.apply_ne_top (z j))
  have hQprod_eq : (constProdPMF C.Q₀ m z).toReal = ∏ k : Fin m, (C.Q₀ (z k)).toReal := by
    rw [constProdPMF_def, toReal_prodPMF_apply]
  have hterm : ∀ j : Fin m,
      (C.Q₁ (z j)).toReal * ∏ k ∈ Finset.univ.erase j, (C.Q₀ (z k)).toReal =
        (constProdPMF C.Q₀ m z).toReal * (1 + singleLetterA C (z j)) := by
    intro j
    rw [hQprod_eq, singleLetterA_of_ne_zero C (hz_coord j), add_sub_cancel,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ (C.Q₀ (z k)).toReal) (Finset.mem_univ j)]
    have hj_ne : (C.Q₀ (z j)).toReal ≠ 0 := (hQ_pos j).ne'
    field_simp [hj_ne]
  rw [toReal_ppmBlockPMF_apply]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [blockRatioMean_def]
  field_simp [hm_ne]

/-- Pointwise identity `(ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal / (constProdPMF C.Q₀ m z).toReal =
1 + blockRatioMean C m z` whenever `constProdPMF C.Q₀ m z ≠ 0`. -/
theorem toReal_ppmBlockPMF_div_constProdPMF {m : ℕ} (hm : 0 < m) {z : Fin m → Z}
    (hz : constProdPMF C.Q₀ m z ≠ 0) :
    (ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal / (constProdPMF C.Q₀ m z).toReal =
      1 + blockRatioMean C m z := by
  have hQ_pos : 0 < (constProdPMF C.Q₀ m z).toReal :=
    ENNReal.toReal_pos hz ((constProdPMF C.Q₀ m).apply_ne_top z)
  rw [toReal_ppmBlockPMF_eq_mul_one_add C hm hz, mul_div_cancel_left₀ _ hQ_pos.ne']

/-- Under `Q₀`, the expectation of `A(Z)` is `0`. -/
theorem sum_toReal_Q₀_mul_singleLetterA :
    ∑ z : Z, (C.Q₀ z).toReal * singleLetterA C z = 0 := by
  have hpt : ∀ z : Z, (C.Q₀ z).toReal * singleLetterA C z = (C.Q₁ z).toReal - (C.Q₀ z).toReal := by
    intro z
    by_cases hz : C.Q₀ z = 0
    · have hQ₁ : C.Q₁ z = 0 := C.warden_ac z hz
      simp [singleLetterA_of_eq_zero C hz, hz, hQ₁]
    · have hQ₀_pos : 0 < (C.Q₀ z).toReal := ENNReal.toReal_pos hz (C.Q₀.apply_ne_top z)
      rw [singleLetterA_of_ne_zero C hz, mul_sub, mul_one, mul_div_cancel₀ _ hQ₀_pos.ne']
  simp_rw [hpt, Finset.sum_sub_distrib, C.Q₁.sum_toReal_eq_one, C.Q₀.sum_toReal_eq_one, sub_self]

/-- Under `Q₀`, the second moment of `A(Z)` equals `C.chiSqWarden`. -/
theorem sum_toReal_Q₀_mul_singleLetterA_sq :
    ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 2 = C.chiSqWarden := by
  rw [BinaryCovertDMC.chiSqWarden_def, chiSqPMF_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : C.Q₀ z = 0
  · have hQ₁ : C.Q₁ z = 0 := C.warden_ac z hz
    simp [singleLetterA_of_eq_zero C hz, hz, hQ₁]
  · have hQ₀_pos : 0 < (C.Q₀ z).toReal := ENNReal.toReal_pos hz (C.Q₀.apply_ne_top z)
    rw [singleLetterA_of_ne_zero C hz]
    field_simp [hQ₀_pos.ne']

lemma support_Q₀_nonempty : (Finset.univ.filter fun z : Z ↦ C.Q₀ z ≠ 0).Nonempty := by
  obtain ⟨z₁, _, hz₀⟩ := exists_pos_Q₁_Q₀ C
  refine ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩⟩
  simp [h] at hz₀

/-- Lower bound `a_min = min_{z : Q₀(z) > 0} A(z)` of `singleLetterA` on `supp(Q₀)`. -/
noncomputable def aMin : ℝ :=
  (Finset.univ.filter fun z : Z ↦ C.Q₀ z ≠ 0).image (singleLetterA C) |>.min'
    (Finset.Nonempty.image (support_Q₀_nonempty C) _)

/-- Upper bound `a_max = max_{z : Q₀(z) > 0} A(z)` of `singleLetterA` on `supp(Q₀)`. -/
noncomputable def aMax : ℝ :=
  (Finset.univ.filter fun z : Z ↦ C.Q₀ z ≠ 0).image (singleLetterA C) |>.max'
    (Finset.Nonempty.image (support_Q₀_nonempty C) _)

/-- Every `z` with `C.Q₀ z ≠ 0` satisfies `aMin C ≤ singleLetterA C z` and
`singleLetterA C z ≤ aMax C`. -/
theorem singleLetterA_mem_Icc_of_ne_zero {z : Z} (hz : C.Q₀ z ≠ 0) :
    singleLetterA C z ∈ Set.Icc (aMin C) (aMax C) := by
  have hmem : singleLetterA C z ∈
      (Finset.univ.filter fun w : Z ↦ C.Q₀ w ≠ 0).image (singleLetterA C) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩

/-- `-1 ≤ aMin C`. -/
theorem neg_one_le_aMin : -1 ≤ aMin C := by
  have hmem := Finset.min'_mem
    ((Finset.univ.filter fun z : Z ↦ C.Q₀ z ≠ 0).image (singleLetterA C))
    (Finset.Nonempty.image (support_Q₀_nonempty C) _)
  rcases Finset.mem_image.mp hmem with ⟨z, _, hz_eq⟩
  change -1 ≤ ((Finset.univ.filter fun w : Z ↦ C.Q₀ w ≠ 0).image (singleLetterA C)).min' _
  rw [← hz_eq]
  linarith [one_add_singleLetterA_nonneg C z]

/-- Since `C.chiSqWarden > 0`, `aMin C < 0 < aMax C`, and in particular `aMin C < aMax C`. -/
theorem aMin_lt_zero_and_zero_lt_aMax : aMin C < 0 ∧ 0 < aMax C := by
  have hchi : 0 < ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 2 := by
    rw [sum_toReal_Q₀_mul_singleLetterA_sq]
    exact C.chiSqWarden_pos
  have hne0 : ∃ z₀ : Z, C.Q₀ z₀ ≠ 0 ∧ singleLetterA C z₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : C.Q₀ z = 0
      · simp [hz]
      · simp [h z hz]
    linarith
  obtain ⟨z₀, hz₀_ne, hAz₀_ne⟩ := hne0
  have hIcc := singleLetterA_mem_Icc_of_ne_zero C hz₀_ne
  have hmin_le0 : aMin C ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have hpos : ∀ z : Z, C.Q₀ z ≠ 0 → 0 < (C.Q₀ z).toReal * singleLetterA C z := fun z hz ↦
      mul_pos (ENNReal.toReal_pos hz (C.Q₀.apply_ne_top z))
        (lt_of_lt_of_le hlt (singleLetterA_mem_Icc_of_ne_zero C hz).1)
    have hsum_pos : 0 < ∑ z : Z, (C.Q₀ z).toReal * singleLetterA C z := by
      refine Finset.sum_pos' (fun z _ ↦ by
        by_cases hz : C.Q₀ z = 0
        · simp [hz]
        · exact (hpos z hz).le) ⟨z₀, Finset.mem_univ _, hpos z₀ hz₀_ne⟩
    linarith [sum_toReal_Q₀_mul_singleLetterA C]
  have h0_le_max : 0 ≤ aMax C := by
    by_contra hlt
    push Not at hlt
    have hneg : ∀ z : Z, C.Q₀ z ≠ 0 → (C.Q₀ z).toReal * singleLetterA C z < 0 := fun z hz ↦
      mul_neg_of_pos_of_neg (ENNReal.toReal_pos hz (C.Q₀.apply_ne_top z))
        (lt_of_le_of_lt (singleLetterA_mem_Icc_of_ne_zero C hz).2 hlt)
    have hsum_neg : ∑ z : Z, (C.Q₀ z).toReal * singleLetterA C z < 0 := by
      rw [← neg_pos, ← Finset.sum_neg_distrib]
      refine Finset.sum_pos' (fun z _ ↦ by
        by_cases hz : C.Q₀ z = 0
        · simp [hz]
        · exact neg_nonneg.mpr (hneg z hz).le) ⟨z₀, Finset.mem_univ _, neg_pos.mpr (hneg z₀ hz₀_ne)⟩
    linarith [sum_toReal_Q₀_mul_singleLetterA C]
  rcases lt_or_gt_of_ne hAz₀_ne with hneg | hpos
  · have hmin_lt : aMin C < 0 := lt_of_le_of_lt hIcc.1 hneg
    have hmax_pos : 0 < aMax C := by
      by_contra hmax0
      have hmax_eq : aMax C = 0 := le_antisymm (not_lt.mp hmax0) h0_le_max
      have hnonpos : ∀ z : Z, C.Q₀ z ≠ 0 → singleLetterA C z ≤ 0 := fun z hz ↦
        (singleLetterA_mem_Icc_of_ne_zero C hz).2.trans_eq hmax_eq
      have hsum_pos : 0 < ∑ z : Z, -((C.Q₀ z).toReal * singleLetterA C z) := by
        refine Finset.sum_pos' (fun z _ ↦ by
          by_cases hz : C.Q₀ z = 0
          · simp [hz]
          · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
              (hnonpos z hz))) ⟨z₀, Finset.mem_univ _, neg_pos.mpr
            (mul_neg_of_pos_of_neg (ENNReal.toReal_pos hz₀_ne (C.Q₀.apply_ne_top z₀)) hneg)⟩
      rw [Finset.sum_neg_distrib, sum_toReal_Q₀_mul_singleLetterA, neg_zero] at hsum_pos
      exact lt_irrefl 0 hsum_pos
    exact ⟨hmin_lt, hmax_pos⟩
  · have hmax_pos : 0 < aMax C := lt_of_lt_of_le hpos hIcc.2
    have hmin_lt : aMin C < 0 := by
      by_contra hmin0
      have hmin_eq : aMin C = 0 := le_antisymm hmin_le0 (not_lt.mp hmin0)
      have hnonneg : ∀ z : Z, C.Q₀ z ≠ 0 → 0 ≤ singleLetterA C z := fun z hz ↦
        hmin_eq.symm.le.trans (singleLetterA_mem_Icc_of_ne_zero C hz).1
      have hsum_pos : 0 < ∑ z : Z, (C.Q₀ z).toReal * singleLetterA C z := by
        refine Finset.sum_pos' (fun z _ ↦ by
          by_cases hz : C.Q₀ z = 0
          · simp [hz]
          · exact mul_nonneg ENNReal.toReal_nonneg (hnonneg z hz))
          ⟨z₀, Finset.mem_univ _,
            mul_pos (ENNReal.toReal_pos hz₀_ne (C.Q₀.apply_ne_top z₀)) hpos⟩
      linarith [sum_toReal_Q₀_mul_singleLetterA C]
    exact ⟨hmin_lt, hmax_pos⟩

/-- Strict positivity `aMin C < aMax C`, hence `0 < aMax C - aMin C`. -/
theorem aMin_lt_aMax : aMin C < aMax C :=
  (aMin_lt_zero_and_zero_lt_aMax C).1.trans (aMin_lt_zero_and_zero_lt_aMax C).2

/-- `a_min ≤ B_m(z) ≤ a_max` for every `z` with `constProdPMF C.Q₀ m z ≠ 0`. -/
theorem blockRatioMean_mem_Icc_of_ne_zero {m : ℕ} (hm : 0 < m) {z : Fin m → Z}
    (hz : constProdPMF C.Q₀ m z ≠ 0) :
    blockRatioMean C m z ∈ Set.Icc (aMin C) (aMax C) := by
  have hz_coord : ∀ j : Fin m, C.Q₀ (z j) ≠ 0 := by
    intro j hj
    apply hz
    rw [constProdPMF_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [blockRatioMean_def]
  constructor
  · rw [one_div_mul_eq_div, le_div_iff₀ hm_pos]
    calc
      aMin C * (m : ℝ) = ∑ _j : Fin m, aMin C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j : Fin m, singleLetterA C (z j) :=
        Finset.sum_le_sum fun j _ ↦ (singleLetterA_mem_Icc_of_ne_zero C (hz_coord j)).1
  · rw [one_div_mul_eq_div, div_le_iff₀ hm_pos]
    calc
      ∑ j : Fin m, singleLetterA C (z j) ≤ ∑ _j : Fin m, aMax C :=
        Finset.sum_le_sum fun j _ ↦ (singleLetterA_mem_Icc_of_ne_zero C (hz_coord j)).2
      _ = aMax C * (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Uniform bound constant `aBound C = max |aMin C| |aMax C|`. -/
noncomputable def aBound : ℝ := max |aMin C| |aMax C|

/-- `|singleLetterA C z| ≤ aBound C` for all `z` with `C.Q₀ z ≠ 0`. -/
theorem abs_singleLetterA_le_aBound {z : Z} (hz : C.Q₀ z ≠ 0) :
    |singleLetterA C z| ≤ aBound C := by
  have hIcc := singleLetterA_mem_Icc_of_ne_zero C hz
  have h1 : -(aBound C) ≤ aMin C := by
    have := neg_abs_le (aMin C)
    have := le_max_left |aMin C| |aMax C|
    change -(max |aMin C| |aMax C|) ≤ aMin C; linarith
  have h2 : aMax C ≤ aBound C := by
    have := le_abs_self (aMax C)
    have := le_max_right |aMin C| |aMax C|
    change aMax C ≤ max |aMin C| |aMax C|; linarith
  exact abs_le.mpr ⟨h1.trans hIcc.1, hIcc.2.trans h2⟩

/-- `|blockRatioMean C m z| ≤ aBound C` for all `z` with `constProdPMF C.Q₀ m z ≠ 0`. -/
theorem abs_blockRatioMean_le_aBound {m : ℕ} (hm : 0 < m) {z : Fin m → Z}
    (hz : constProdPMF C.Q₀ m z ≠ 0) :
    |blockRatioMean C m z| ≤ aBound C := by
  have hIcc := blockRatioMean_mem_Icc_of_ne_zero C hm hz
  have h1 : -(aBound C) ≤ aMin C := by
    have := neg_abs_le (aMin C)
    have := le_max_left |aMin C| |aMax C|
    change -(max |aMin C| |aMax C|) ≤ aMin C; linarith
  have h2 : aMax C ≤ aBound C := by
    have := le_abs_self (aMax C)
    have := le_max_right |aMin C| |aMax C|
    change aMax C ≤ max |aMin C| |aMax C|; linarith
  exact abs_le.mpr ⟨h1.trans hIcc.1, hIcc.2.trans h2⟩

private lemma integral_constProdPMF_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (q : PMF α) (f : α → ℝ) :
    ∫ x : α, f x ∂q.toMeasure = ∑ x : α, (q x).toReal * f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)]

private lemma integral_constProdPMF_block {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (q : PMF α) (m : ℕ) (f : (Fin m → α) → ℝ) :
    ∫ z : Fin m → α, f z ∂(constProdPMF q m).toMeasure =
      ∑ z : Fin m → α, (constProdPMF q m z).toReal * f z :=
  integral_constProdPMF_fintype (constProdPMF q m) f

private lemma sum_constProdPMF_prod {α : Type*} [Fintype α] (q : PMF α) (m : ℕ)
    (g : Fin m → α → ℝ) :
    ∑ z : Fin m → α, (constProdPMF q m z).toReal * ∏ j : Fin m, g j (z j) =
      ∏ j : Fin m, ∑ a : α, (q a).toReal * g j a := by
  have hpt : ∀ z : Fin m → α,
      (constProdPMF q m z).toReal * ∏ j : Fin m, g j (z j) =
        ∏ j : Fin m, (q (z j)).toReal * g j (z j) := by
    intro z
    rw [constProdPMF_def, toReal_prodPMF_apply, Finset.prod_mul_distrib]
  simp_rw [hpt, ← Fintype.prod_sum (fun j a ↦ (q a).toReal * g j a)]

private lemma sum_constProdPMF_single {α : Type*} [Fintype α] (q : PMF α) (m : ℕ)
    (j : Fin m) (f : α → ℝ) :
    ∑ z : Fin m → α, (constProdPMF q m z).toReal * f (z j) = ∑ a : α, (q a).toReal * f a := by
  classical
  let g : Fin m → α → ℝ := fun k a ↦ if k = j then f a else 1
  have hprod : ∀ z : Fin m → α, ∏ k : Fin m, g k (z k) = f (z j) := fun z ↦ by
    rw [Finset.prod_eq_single j]
    · simp [g]
    · intro k _ hkj; simp [g, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  calc
    ∑ z : Fin m → α, (constProdPMF q m z).toReal * f (z j)
        = ∑ z : Fin m → α, (constProdPMF q m z).toReal * ∏ k : Fin m, g k (z k) :=
          Finset.sum_congr rfl fun z _ ↦ by rw [hprod z]
    _ = ∏ k : Fin m, ∑ a : α, (q a).toReal * g k a := sum_constProdPMF_prod q m g
    _ = ∑ a : α, (q a).toReal * f a := by
          rw [Finset.prod_eq_single j]
          · simp [g]
          · intro k _ hkj; simp [g, hkj, q.sum_toReal_eq_one]
          · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma sum_constProdPMF_pair {α : Type*} [Fintype α] (q : PMF α) (m : ℕ)
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) (f₁ f₂ : α → ℝ) :
    ∑ z : Fin m → α, (constProdPMF q m z).toReal * (f₁ (z j₁) * f₂ (z j₂)) =
      (∑ a : α, (q a).toReal * f₁ a) * (∑ a : α, (q a).toReal * f₂ a) := by
  classical
  let g : Fin m → α → ℝ := fun k a ↦ if k = j₁ then f₁ a else if k = j₂ then f₂ a else 1
  have hprod : ∀ z : Fin m → α, ∏ k : Fin m, g k (z k) = f₁ (z j₁) * f₂ (z j₂) := fun z ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
    have hg₁ : g j₁ (z j₁) = f₁ (z j₁) := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hg₂ : g j₂ (z j₂) = f₂ (z j₂) := by simp [g, hne.symm]
    have hrest : ∏ k ∈ (Finset.univ.erase j₁).erase j₂, g k (z k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hk₂ : k ≠ j₂ := (Finset.mem_erase.mp hk).1
      have hk₁ : k ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [g, hk₁, hk₂]
    rw [hg₁, hg₂, hrest, mul_one]
  calc
    ∑ z : Fin m → α, (constProdPMF q m z).toReal * (f₁ (z j₁) * f₂ (z j₂))
        = ∑ z : Fin m → α, (constProdPMF q m z).toReal * ∏ k : Fin m, g k (z k) :=
          Finset.sum_congr rfl fun z _ ↦ by rw [hprod z]
    _ = ∏ k : Fin m, ∑ a : α, (q a).toReal * g k a := sum_constProdPMF_prod q m g
    _ = (∑ a : α, (q a).toReal * f₁ a) * (∑ a : α, (q a).toReal * f₂ a) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
            ← Finset.mul_prod_erase (Finset.univ.erase j₁) _
              (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
          have h1 : (∑ a : α, (q a).toReal * g j₁ a) = ∑ a : α, (q a).toReal * f₁ a := by
            simp [g]
          have h2 : (∑ a : α, (q a).toReal * g j₂ a) = ∑ a : α, (q a).toReal * f₂ a := by
            simp [g, hne.symm]
          have hrest :
              ∏ k ∈ (Finset.univ.erase j₁).erase j₂, ∑ a : α, (q a).toReal * g k a = 1 := by
            refine Finset.prod_eq_one fun k hk ↦ ?_
            have hk₂ : k ≠ j₂ := (Finset.mem_erase.mp hk).1
            have hk₁ : k ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [g, hk₁, hk₂, q.sum_toReal_eq_one]
          rw [h1, h2, hrest, mul_one]

private lemma sum_constProdPMF_triple_zero {α : Type*} [Fintype α] (q : PMF α) (m : ℕ)
    {f : α → ℝ} (hf : ∑ a : α, (q a).toReal * f a = 0) (j₁ j₂ j₃ : Fin m)
    (hdiff : j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃) :
    ∑ z : Fin m → α, (constProdPMF q m z).toReal * (f (z j₁) * f (z j₂) * f (z j₃)) = 0 := by
  classical
  let g : Fin m → α → ℝ :=
    fun k a ↦ if k = j₁ ∨ k = j₂ ∨ k = j₃ then f a else 1
  have hprod : ∀ z : Fin m → α, ∏ k : Fin m, g k (z k) = f (z j₁) * f (z j₂) * f (z j₃) := by
    intro z
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) _
        (Finset.mem_erase.mpr ⟨hdiff.1.symm, Finset.mem_univ j₂⟩),
      ← Finset.mul_prod_erase ((Finset.univ.erase j₁).erase j₂) _
        (Finset.mem_erase.mpr ⟨hdiff.2.2.symm,
          Finset.mem_erase.mpr ⟨hdiff.2.1.symm, Finset.mem_univ j₃⟩⟩)]
    have hrest : ∏ k ∈ ((Finset.univ.erase j₁).erase j₂).erase j₃, g k (z k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hk₃ : k ≠ j₃ := (Finset.mem_erase.mp hk).1
      have hk₂ : k ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk₁ : k ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp hk).2).2).1
      simp [g, hk₁, hk₂, hk₃]
    simp [g, hrest, mul_assoc]
  calc
    ∑ z : Fin m → α, (constProdPMF q m z).toReal * (f (z j₁) * f (z j₂) * f (z j₃))
        = ∑ z : Fin m → α, (constProdPMF q m z).toReal * ∏ k : Fin m, g k (z k) :=
          Finset.sum_congr rfl fun z _ ↦ by rw [hprod z]
    _ = ∏ k : Fin m, ∑ a : α, (q a).toReal * g k a := sum_constProdPMF_prod q m g
    _ = 0 := Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [g, hf])

private lemma sum_constProdPMF_quad_zero {α : Type*} [Fintype α] (q : PMF α) (m : ℕ)
    {f : α → ℝ} (hf : ∑ a : α, (q a).toReal * f a = 0)
    (j₁ j₂ j₃ j₄ : Fin m)
    (hisol : (j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₁ ≠ j₄) ∨ (j₂ ≠ j₁ ∧ j₂ ≠ j₃ ∧ j₂ ≠ j₄) ∨
      (j₃ ≠ j₁ ∧ j₃ ≠ j₂ ∧ j₃ ≠ j₄) ∨ (j₄ ≠ j₁ ∧ j₄ ≠ j₂ ∧ j₄ ≠ j₃)) :
    ∑ z : Fin m → α,
        (constProdPMF q m z).toReal * (f (z j₁) * f (z j₂) * f (z j₃) * f (z j₄)) = 0 := by
  classical
  have aux : ∀ j₀ r₁ r₂ r₃ : Fin m, j₀ ≠ r₁ → j₀ ≠ r₂ → j₀ ≠ r₃ →
      ∑ z : Fin m → α,
          (constProdPMF q m z).toReal * (f (z j₀) * (f (z r₁) * f (z r₂) * f (z r₃))) = 0 := by
    intro j₀ r₁ r₂ r₃ h1 h2 h3
    let g : Fin m → α → ℝ := fun k a ↦
      if k = j₀ then f a else
        (if k = r₁ then f a else 1) * (if k = r₂ then f a else 1) *
          (if k = r₃ then f a else 1)
    have hsplit : ∀ (z : Fin m → α) (r : Fin m), j₀ ≠ r →
        ∏ k ∈ Finset.univ.erase j₀, (if k = r then f (z k) else 1) = f (z r) := by
      intro z r hr
      rw [Finset.prod_eq_single r
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
        (fun hn ↦ absurd (Finset.mem_erase.mpr ⟨hr.symm, Finset.mem_univ r⟩) hn)]
      simp
    have hprod : ∀ z : Fin m → α,
        ∏ k : Fin m, g k (z k) = f (z j₀) * (f (z r₁) * f (z r₂) * f (z r₃)) := by
      intro z
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hg₀ : g j₀ (z j₀) = f (z j₀) := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hrest : ∏ k ∈ Finset.univ.erase j₀, g k (z k) =
          f (z r₁) * f (z r₂) * f (z r₃) := by
        have hcongr : ∏ k ∈ Finset.univ.erase j₀, g k (z k) =
            ∏ k ∈ Finset.univ.erase j₀,
              ((if k = r₁ then f (z k) else 1) * (if k = r₂ then f (z k) else 1) *
                (if k = r₃ then f (z k) else 1)) := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          simp [g, Finset.ne_of_mem_erase hk]
        rw [hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          hsplit z r₁ h1, hsplit z r₂ h2, hsplit z r₃ h3]
      rw [hg₀, hrest]
    calc
      ∑ z : Fin m → α, (constProdPMF q m z).toReal * (f (z j₀) * (f (z r₁) * f (z r₂) * f (z r₃)))
          = ∑ z : Fin m → α, (constProdPMF q m z).toReal * ∏ k : Fin m, g k (z k) :=
            Finset.sum_congr rfl fun z _ ↦ by rw [hprod z]
      _ = ∏ k : Fin m, ∑ a : α, (q a).toReal * g k a := sum_constProdPMF_prod q m g
      _ = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g, hf])
  rcases hisol with ⟨h12, h13, h14⟩ | ⟨h21, h23, h24⟩ | ⟨h31, h32, h34⟩ | ⟨h41, h42, h43⟩
  · simpa only [mul_assoc] using aux j₁ j₂ j₃ j₄ h12 h13 h14
  · simpa only [mul_assoc, mul_left_comm] using aux j₂ j₁ j₃ j₄ h21 h23 h24
  · have hperm : ∀ z : Fin m → α, f (z j₁) * f (z j₂) * f (z j₃) * f (z j₄) =
        f (z j₃) * (f (z j₁) * f (z j₂) * f (z j₄)) := fun z ↦ by ring
    simp_rw [hperm]; exact aux j₃ j₁ j₂ j₄ h31 h32 h34
  · have hperm : ∀ z : Fin m → α, f (z j₁) * f (z j₂) * f (z j₃) * f (z j₄) =
        f (z j₄) * (f (z j₁) * f (z j₂) * f (z j₃)) := fun z ↦ by ring
    simp_rw [hperm]; exact aux j₄ j₁ j₂ j₃ h41 h42 h43

/-- First moment `E_{Q₀^{⊗ m}}[B_m] = 0`. -/
theorem sum_constProdPMF_blockRatioMean (m : ℕ) :
    ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * blockRatioMean C m z = 0 := by
  have hpt : ∀ z : Fin m → Z,
      (constProdPMF C.Q₀ m z).toReal * blockRatioMean C m z =
        (1 / (m : ℝ)) * ∑ j : Fin m, (constProdPMF C.Q₀ m z).toReal * singleLetterA C (z j) := by
    intro z
    rw [blockRatioMean_def, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  have hsum : ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * blockRatioMean C m z =
      (1 / (m : ℝ)) * ∑ z : Fin m → Z, ∑ j : Fin m,
        (constProdPMF C.Q₀ m z).toReal * singleLetterA C (z j) := by
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hsum, Finset.sum_comm]
  simp_rw [sum_constProdPMF_single C.Q₀ m _ (singleLetterA C), sum_toReal_Q₀_mul_singleLetterA,
    Finset.sum_const_zero, mul_zero]

/-- Integral form of the first moment `E_{Q₀^{⊗ m}}[B_m] = 0`. -/
theorem integral_blockRatioMean_eq_zero [MeasurableSpace Z] [MeasurableSingletonClass Z] (m : ℕ) :
    ∫ z : Fin m → Z, blockRatioMean C m z ∂(constProdPMF C.Q₀ m).toMeasure = 0 := by
  rw [integral_constProdPMF_block]
  exact sum_constProdPMF_blockRatioMean C m

/-- Second moment `E_{Q₀^{⊗ m}}[B_m^2] = χ₂(Q₁ ‖ Q₀) / m` for `m ≥ 1`. -/
theorem sum_constProdPMF_blockRatioMean_sq {m : ℕ} (hm : 0 < m) :
    ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 2 =
      C.chiSqWarden / (m : ℝ) := by
  classical
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set A := singleLetterA C
  set q := C.Q₀
  have hmean : ∑ z : Z, (q z).toReal * A z = 0 := sum_toReal_Q₀_mul_singleLetterA C
  have hvar : ∑ z : Z, (q z).toReal * (A z) ^ 2 = C.chiSqWarden :=
    sum_toReal_Q₀_mul_singleLetterA_sq C
  have hpt : ∀ z : Fin m → Z,
      (constProdPMF q m z).toReal * (blockRatioMean C m z) ^ 2 =
        (1 / (m : ℝ) ^ 2) * ∑ j₁ : Fin m, ∑ j₂ : Fin m,
          (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂)) := by
    intro z
    have hsum_sq : (∑ j : Fin m, A (z j)) ^ 2 =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, A (z j₁) * A (z j₂) := by
      rw [sq, Finset.sum_mul_sum]
    rw [blockRatioMean_def, mul_pow, one_div_pow, hsum_sq]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
  have hterm : ∀ j₁ j₂ : Fin m,
      ∑ z : Fin m → Z, (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂)) =
        if j₁ = j₂ then C.chiSqWarden else 0 := by
    intro j₁ j₂
    by_cases h : j₁ = j₂
    · subst h
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
      have hsq : ∀ z : Fin m → Z, A (z j₁) * A (z j₁) = (A (z j₁)) ^ 2 := fun z ↦ (sq _).symm
      simp_rw [hsq]
      rw [sum_constProdPMF_single q m j₁ (fun a ↦ (A a) ^ 2), hvar]
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h, sum_constProdPMF_pair q m h A A, hmean,
        mul_zero]
  have hsum_eq : ∑ z : Fin m → Z, (constProdPMF q m z).toReal * (blockRatioMean C m z) ^ 2 =
      (1 / (m : ℝ) ^ 2) * ∑ z : Fin m → Z, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂)) := by
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hsum_eq, Finset.sum_comm]
  have hreord :
      ∑ j₁ : Fin m, ∑ z : Fin m → Z, ∑ j₂ : Fin m,
          (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂)) =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ z : Fin m → Z,
          (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hreord]
  simp_rw [hterm]
  have hdiag : ∑ j₁ : Fin m, ∑ j₂ : Fin m, (if j₁ = j₂ then C.chiSqWarden else 0) =
      (m : ℝ) * C.chiSqWarden := by
    have hi : ∀ j₁ : Fin m, ∑ j₂ : Fin m, (if j₁ = j₂ then C.chiSqWarden else 0) =
        C.chiSqWarden := fun j₁ ↦ by
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j₂ _ hj₂; simp [Ne.symm hj₂]
      · intro hj; exact absurd (Finset.mem_univ j₁) hj
    simp [hi]
  rw [hdiag]
  field_simp [hm_ne]

/-- Integral form of the second moment `E_{Q₀^{⊗ m}}[B_m^2] = χ₂(Q₁ ‖ Q₀) / m`. -/
theorem integral_blockRatioMean_sq [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {m : ℕ} (hm : 0 < m) :
    ∫ z : Fin m → Z, (blockRatioMean C m z) ^ 2 ∂(constProdPMF C.Q₀ m).toMeasure =
      C.chiSqWarden / (m : ℝ) := by
  rw [integral_constProdPMF_block]
  exact sum_constProdPMF_blockRatioMean_sq C hm

/-- Third moment `E_{Q₀^{⊗ m}}[B_m^3] = (∑ z, Q₀(z) A(z)^3) / m^2` for `m ≥ 1`. -/
theorem sum_constProdPMF_blockRatioMean_cube {m : ℕ} (hm : 0 < m) :
    ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 3 =
      (∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 3) / (m : ℝ) ^ 2 := by
  classical
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set A := singleLetterA C
  set q := C.Q₀
  set μ₃ : ℝ := ∑ z : Z, (q z).toReal * (A z) ^ 3
  have hmean : ∑ z : Z, (q z).toReal * A z = 0 := sum_toReal_Q₀_mul_singleLetterA C
  have hpt : ∀ z : Fin m → Z,
      (constProdPMF q m z).toReal * (blockRatioMean C m z) ^ 3 =
        (1 / (m : ℝ) ^ 3) * ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m,
          (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂) * A (z j₃)) := by
    intro z
    have hsum_cb : (∑ j : Fin m, A (z j)) ^ 3 =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, A (z j₁) * A (z j₂) * A (z j₃) := by
      rw [pow_succ, sq, Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [blockRatioMean_def, mul_pow, one_div_pow, hsum_cb]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ by ring
  have hterm : ∀ j₁ j₂ j₃ : Fin m,
      ∑ z : Fin m → Z, (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂) * A (z j₃)) =
        if j₁ = j₂ ∧ j₁ = j₃ then μ₃ else 0 := by
    intro j₁ j₂ j₃
    by_cases h12 : j₁ = j₂
    · by_cases h13 : j₁ = j₃
      · subst h12 h13
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]
        have hp3 : ∀ z : Fin m → Z, A (z j₁) * A (z j₁) * A (z j₁) = A (z j₁) ^ 3 :=
          fun z ↦ by ring
        simp_rw [hp3]
        exact sum_constProdPMF_single q m j₁ (fun a ↦ A a ^ 3)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 h13]
        subst h12
        have hp21 : ∀ z : Fin m → Z, A (z j₁) * A (z j₁) * A (z j₃) = A (z j₁) ^ 2 * A (z j₃) :=
          fun z ↦ by ring
        simp_rw [hp21]
        rw [sum_constProdPMF_pair q m h13 (fun a ↦ A a ^ 2) A, hmean, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 h12]
      by_cases h13 : j₁ = j₃
      · subst h13
        have hp21 : ∀ z : Fin m → Z, A (z j₁) * A (z j₂) * A (z j₁) = A (z j₁) ^ 2 * A (z j₂) :=
          fun z ↦ by ring
        simp_rw [hp21]
        rw [sum_constProdPMF_pair q m h12 (fun a ↦ A a ^ 2) A, hmean, mul_zero]
      · by_cases h23 : j₂ = j₃
        · subst h23
          have hp12 : ∀ z : Fin m → Z, A (z j₁) * A (z j₂) * A (z j₂) = A (z j₁) * A (z j₂) ^ 2 :=
            fun z ↦ by ring
          simp_rw [hp12]
          rw [sum_constProdPMF_pair q m h12 A (fun a ↦ A a ^ 2), hmean, zero_mul]
        · exact sum_constProdPMF_triple_zero q m hmean j₁ j₂ j₃ ⟨h12, h13, h23⟩
  have hsum_eq : ∑ z : Fin m → Z, (constProdPMF q m z).toReal * (blockRatioMean C m z) ^ 3 =
      (1 / (m : ℝ) ^ 3) * ∑ z : Fin m → Z, ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m,
        (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂) * A (z j₃)) := by
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hsum_eq, Finset.sum_comm]
  have hreord :
      ∑ j₁ : Fin m, ∑ z : Fin m → Z, ∑ j₂ : Fin m, ∑ j₃ : Fin m,
          (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂) * A (z j₃)) =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ z : Fin m → Z,
          (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂) * A (z j₃)) := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hreord]
  simp_rw [hterm]
  have hdiag : ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m,
      (if j₁ = j₂ ∧ j₁ = j₃ then μ₃ else 0) = (m : ℝ) * μ₃ := by
    have hi : ∀ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m,
        (if j₁ = j₂ ∧ j₁ = j₃ then μ₃ else 0) = μ₃ := by
      intro j₁
      rw [Finset.sum_eq_single j₁]
      · rw [Finset.sum_eq_single j₁]
        · simp
        · intro j₃ _ hj₃; simp [Ne.symm hj₃]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      · intro j₂ _ hj₂
        exact Finset.sum_eq_zero fun j₃ _ ↦ by simp [Ne.symm hj₂]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    simp [hi]
  rw [hdiag]
  field_simp [hm_ne]

/-- Integral form of the third moment `E_{Q₀^{⊗ m}}[B_m^3]`. -/
theorem integral_blockRatioMean_cube [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {m : ℕ} (hm : 0 < m) :
    ∫ z : Fin m → Z, (blockRatioMean C m z) ^ 3 ∂(constProdPMF C.Q₀ m).toMeasure =
      (∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 3) / (m : ℝ) ^ 2 := by
  rw [integral_constProdPMF_block]
  exact sum_constProdPMF_blockRatioMean_cube C hm

private lemma quad_isolated_of_not_all_eq_and_not_paired {α : Type*}
    {j₁ j₂ j₃ j₄ : α}
    (h_all : ¬(j₁ = j₂ ∧ j₁ = j₃ ∧ j₁ = j₄))
    (h1234 : ¬(j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃))
    (h1324 : ¬(j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂))
    (h1423 : ¬(j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂)) :
    (j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₁ ≠ j₄) ∨ (j₂ ≠ j₁ ∧ j₂ ≠ j₃ ∧ j₂ ≠ j₄) ∨
      (j₃ ≠ j₁ ∧ j₃ ≠ j₂ ∧ j₃ ≠ j₄) ∨ (j₄ ≠ j₁ ∧ j₄ ≠ j₂ ∧ j₄ ≠ j₃) := by
  classical
  by_cases h12 : j₁ = j₂
  · subst h12
    by_cases h13 : j₁ = j₃
    · subst h13
      have h14 : j₁ ≠ j₄ := fun h ↦ h_all ⟨rfl, rfl, h⟩
      exact Or.inr (Or.inr (Or.inr ⟨h14.symm, h14.symm, h14.symm⟩))
    · by_cases h14 : j₁ = j₄
      · subst h14
        exact Or.inr (Or.inr (Or.inl ⟨Ne.symm h13, Ne.symm h13, Ne.symm h13⟩))
      · by_cases h34 : j₃ = j₄
        · exact absurd ⟨rfl, h34, h13⟩ h1234
        · exact Or.inr (Or.inr (Or.inl ⟨Ne.symm h13, Ne.symm h13, h34⟩))
  · by_cases h13 : j₁ = j₃
    · subst h13
      by_cases h14 : j₁ = j₄
      · subst h14
        exact Or.inr (Or.inl ⟨Ne.symm h12, Ne.symm h12, Ne.symm h12⟩)
      · by_cases h24 : j₂ = j₄
        · exact absurd ⟨rfl, h24, h12⟩ h1324
        · exact Or.inr (Or.inl ⟨Ne.symm h12, Ne.symm h12, h24⟩)
    · by_cases h14 : j₁ = j₄
      · subst h14
        by_cases h23 : j₂ = j₃
        · exact absurd ⟨rfl, h23, h12⟩ h1423
        · exact Or.inr (Or.inl ⟨Ne.symm h12, h23, Ne.symm h12⟩)
      · exact Or.inl ⟨h12, h13, h14⟩

/-- Fourth moment `E_{Q₀^{⊗ m}}[B_m^4]` for `m ≥ 1`. -/
theorem sum_constProdPMF_blockRatioMean_pow_four {m : ℕ} (hm : 0 < m) :
    ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 4 =
      3 * C.chiSqWarden ^ 2 / (m : ℝ) ^ 2 +
        (∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2) /
          (m : ℝ) ^ 3 := by
  classical
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set A := singleLetterA C
  set q := C.Q₀
  set μ₄ : ℝ := ∑ z : Z, (q z).toReal * (A z) ^ 4
  have hmean : ∑ z : Z, (q z).toReal * A z = 0 := sum_toReal_Q₀_mul_singleLetterA C
  have hvar : ∑ z : Z, (q z).toReal * (A z) ^ 2 = C.chiSqWarden :=
    sum_toReal_Q₀_mul_singleLetterA_sq C
  have hpt : ∀ z : Fin m → Z,
      (constProdPMF q m z).toReal * (blockRatioMean C m z) ^ 4 =
        (1 / (m : ℝ) ^ 4) * ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
          (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂) * A (z j₃) * A (z j₄)) := by
    intro z
    have hsum_4 : (∑ j : Fin m, A (z j)) ^ 4 =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
          A (z j₁) * A (z j₂) * A (z j₃) * A (z j₄) := by
      have h3 : (∑ j : Fin m, A (z j)) ^ 3 =
          ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, A (z j₁) * A (z j₂) * A (z j₃) := by
        rw [pow_succ, sq, Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, pow_one, h3]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [blockRatioMean_def, mul_pow, one_div_pow, hsum_4]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by ring
  have hterm : ∀ j₁ j₂ j₃ j₄ : Fin m,
      ∑ z : Fin m → Z,
          (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂) * A (z j₃) * A (z j₄)) =
        if j₁ = j₂ ∧ j₁ = j₃ ∧ j₁ = j₄ then μ₄
        else if (j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃) ∨ (j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂) ∨
            (j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂) then C.chiSqWarden ^ 2
        else 0 := by
    intro j₁ j₂ j₃ j₄
    by_cases h_all : j₁ = j₂ ∧ j₁ = j₃ ∧ j₁ = j₄
    · rcases h_all with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, rfl⟩ h]
      have hp4 : ∀ z : Fin m → Z, A (z j₁) * A (z j₁) * A (z j₁) * A (z j₁) = A (z j₁) ^ 4 :=
        fun z ↦ by ring
      simp_rw [hp4]
      exact sum_constProdPMF_single q m j₁ (fun a ↦ A a ^ 4)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h_all]
      by_cases h1234 : j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃
      · rcases h1234 with ⟨rfl, rfl, hne⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨rfl, rfl, hne⟩) h]
        have hp22 : ∀ z : Fin m → Z, A (z j₁) * A (z j₁) * A (z j₃) * A (z j₃) =
            A (z j₁) ^ 2 * A (z j₃) ^ 2 := fun z ↦ by ring
        simp_rw [hp22]
        rw [sum_constProdPMF_pair q m hne (fun a ↦ A a ^ 2) (fun a ↦ A a ^ 2), hvar, sq]
      · by_cases h1324 : j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂
        · rcases h1324 with ⟨rfl, rfl, hne⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inl ⟨rfl, rfl, hne⟩)) h]
          have hp22 : ∀ z : Fin m → Z, A (z j₁) * A (z j₂) * A (z j₁) * A (z j₂) =
              A (z j₁) ^ 2 * A (z j₂) ^ 2 := fun z ↦ by ring
          simp_rw [hp22]
          rw [sum_constProdPMF_pair q m hne (fun a ↦ A a ^ 2) (fun a ↦ A a ^ 2), hvar, sq]
        · by_cases h1423 : j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂
          · rcases h1423 with ⟨rfl, rfl, hne⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr ⟨rfl, rfl, hne⟩)) h]
            have hp22 : ∀ z : Fin m → Z, A (z j₁) * A (z j₂) * A (z j₂) * A (z j₁) =
                A (z j₁) ^ 2 * A (z j₂) ^ 2 := fun z ↦ by ring
            simp_rw [hp22]
            rw [sum_constProdPMF_pair q m hne (fun a ↦ A a ^ 2) (fun a ↦ A a ^ 2), hvar, sq]
          · have hnot : ¬((j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃) ∨ (j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂) ∨
                (j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂)) := by tauto
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
            exact sum_constProdPMF_quad_zero q m hmean j₁ j₂ j₃ j₄
              (quad_isolated_of_not_all_eq_and_not_paired h_all h1234 h1324 h1423)
  have hsum4 : ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
      (if j₁ = j₂ ∧ j₁ = j₃ ∧ j₁ = j₄ then μ₄
        else if (j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃) ∨ (j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂) ∨
            (j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂) then C.chiSqWarden ^ 2
        else 0) = (m : ℝ) * μ₄ + 3 * (m : ℝ) * ((m : ℝ) - 1) * C.chiSqWarden ^ 2 := by
    have hsplit : ∀ j₁ j₂ j₃ j₄ : Fin m,
        (if j₁ = j₂ ∧ j₁ = j₃ ∧ j₁ = j₄ then μ₄
          else if (j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃) ∨ (j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂) ∨
              (j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂) then C.chiSqWarden ^ 2
          else 0) =
        (if j₁ = j₂ ∧ j₁ = j₃ ∧ j₁ = j₄ then μ₄ else 0) +
        (if j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃ then C.chiSqWarden ^ 2 else 0) +
        (if j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) +
        (if j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) := by
      intro j₁ j₂ j₃ j₄
      by_cases h_all : j₁ = j₂ ∧ j₁ = j₃ ∧ j₁ = j₄
      · rcases h_all with ⟨rfl, rfl, rfl⟩; simp
      · by_cases h1 : j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃
        · rcases h1 with ⟨rfl, rfl, hne⟩; simp [hne]
        · by_cases h2 : j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂
          · rcases h2 with ⟨rfl, rfl, hne⟩; simp [hne, hne.symm]
          · by_cases h3 : j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂
            · rcases h3 with ⟨rfl, rfl, hne⟩; simp [hne, hne.symm]
            · simp [h_all, h1, h2, h3]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
        (if j₁ = j₂ ∧ j₁ = j₃ ∧ j₁ = j₄ then μ₄ else 0) = (m : ℝ) * μ₄ := by
      have hi1 : ∀ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
          (if j₁ = j₂ ∧ j₁ = j₃ ∧ j₁ = j₄ then μ₄ else 0) = μ₄ := by
        intro j₁
        rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single j₁]
          · rw [Finset.sum_eq_single j₁]
            · simp
            · intro j₄ _ hj₄; simp [Ne.symm hj₄]
            · intro h; exact absurd (Finset.mem_univ j₁) h
          · intro j₃ _ hj₃
            exact Finset.sum_eq_zero fun j₄ _ ↦ by simp [Ne.symm hj₃]
          · intro h; exact absurd (Finset.mem_univ j₁) h
        · intro j₂ _ hj₂
          exact Finset.sum_eq_zero fun j₃ _ ↦ Finset.sum_eq_zero fun j₄ _ ↦ by simp [Ne.symm hj₂]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      simp [hi1]
    have hpair_count : ∑ j₁ : Fin m, ∑ j₂ : Fin m, (if j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) =
        (m : ℝ) * ((m : ℝ) - 1) * C.chiSqWarden ^ 2 := by
      have hi : ∀ j₁ : Fin m, ∑ j₂ : Fin m, (if j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) =
          ((m : ℝ) - 1) * C.chiSqWarden ^ 2 := by
        intro j₁
        have hsub : ∑ j₂ : Fin m, (if j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) =
            ∑ j₂ : Fin m, C.chiSqWarden ^ 2 - C.chiSqWarden ^ 2 := by
          rw [← Finset.sum_erase_add Finset.univ (fun _ ↦ C.chiSqWarden ^ 2) (Finset.mem_univ j₁),
            add_sub_cancel_right]
          rw [← Finset.sum_erase_add Finset.univ
            (fun j₂ ↦ if j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) (Finset.mem_univ j₁)]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
          exact ite_eq_left_iff.mpr fun hne ↦ absurd (Finset.ne_of_mem_erase hj₂).symm hne
        rw [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hs2 : ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
        (if j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃ then C.chiSqWarden ^ 2 else 0) =
        (m : ℝ) * ((m : ℝ) - 1) * C.chiSqWarden ^ 2 := by
      have hi2 : ∀ j₁ j₃ : Fin m, ∑ j₂ : Fin m, ∑ j₄ : Fin m,
          (if j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃ then C.chiSqWarden ^ 2 else 0) =
          if j₁ ≠ j₃ then C.chiSqWarden ^ 2 else 0 := by
        intro j₁ j₃
        rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single j₃]
          · simp
          · intro j₄ _ hj₄; simp [Ne.symm hj₄]
          · intro h; exact absurd (Finset.mem_univ j₃) h
        · intro j₂ _ hj₂
          exact Finset.sum_eq_zero fun j₄ _ ↦ by simp [Ne.symm hj₂]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      calc
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
            (if j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃ then C.chiSqWarden ^ 2 else 0)
            = ∑ j₁ : Fin m, ∑ j₃ : Fin m, ∑ j₂ : Fin m, ∑ j₄ : Fin m,
                (if j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃ then C.chiSqWarden ^ 2 else 0) :=
              Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
        _ = ∑ j₁ : Fin m, ∑ j₃ : Fin m, (if j₁ ≠ j₃ then C.chiSqWarden ^ 2 else 0) :=
              Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦ hi2 j₁ j₃
        _ = (m : ℝ) * ((m : ℝ) - 1) * C.chiSqWarden ^ 2 := hpair_count
    have hs3 : ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
        (if j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) =
        (m : ℝ) * ((m : ℝ) - 1) * C.chiSqWarden ^ 2 := by
      calc
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
            (if j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0)
            = ∑ j₁ : Fin m, ∑ j₃ : Fin m, ∑ j₂ : Fin m, ∑ j₄ : Fin m,
                (if j₁ = j₃ ∧ j₂ = j₄ ∧ j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) :=
              Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
        _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
                (if j₁ = j₂ ∧ j₃ = j₄ ∧ j₁ ≠ j₃ then C.chiSqWarden ^ 2 else 0) := rfl
        _ = (m : ℝ) * ((m : ℝ) - 1) * C.chiSqWarden ^ 2 := hs2
    have hs4 : ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
        (if j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) =
        (m : ℝ) * ((m : ℝ) - 1) * C.chiSqWarden ^ 2 := by
      have hi4 : ∀ j₁ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
          (if j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) =
          if j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0 := by
        intro j₁ j₂
        rw [Finset.sum_eq_single j₂]
        · rw [Finset.sum_eq_single j₁]
          · simp
          · intro j₄ _ hj₄; simp [Ne.symm hj₄]
          · intro h; exact absurd (Finset.mem_univ j₁) h
        · intro j₃ _ hj₃
          exact Finset.sum_eq_zero fun j₄ _ ↦ by simp [Ne.symm hj₃]
        · intro h; exact absurd (Finset.mem_univ j₂) h
      calc
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
            (if j₁ = j₄ ∧ j₂ = j₃ ∧ j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0)
            = ∑ j₁ : Fin m, ∑ j₂ : Fin m, (if j₁ ≠ j₂ then C.chiSqWarden ^ 2 else 0) :=
              Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ hi4 j₁ j₂
        _ = (m : ℝ) * ((m : ℝ) - 1) * C.chiSqWarden ^ 2 := hpair_count
    rw [hs1, hs2, hs3, hs4]
    ring
  have hsum4_eq : ∑ z : Fin m → Z, (constProdPMF q m z).toReal * (blockRatioMean C m z) ^ 4 =
      (1 / (m : ℝ) ^ 4) * ∑ z : Fin m → Z, ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m,
        ∑ j₄ : Fin m,
          (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂) * A (z j₃) * A (z j₄)) := by
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hsum4_eq]
  have hreord : ∑ z : Fin m → Z, ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m,
        (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂) * A (z j₃) * A (z j₄)) =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m, ∑ j₄ : Fin m, ∑ z : Fin m → Z,
        (constProdPMF q m z).toReal * (A (z j₁) * A (z j₂) * A (z j₃) * A (z j₄)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_comm
  rw [hreord]
  simp_rw [hterm, hsum4]
  field_simp [hm_ne]
  ring

/-- Integral form of the fourth moment `E_{Q₀^{⊗ m}}[B_m^4]`. -/
theorem integral_blockRatioMean_pow_four [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {m : ℕ} (hm : 0 < m) :
    ∫ z : Fin m → Z, (blockRatioMean C m z) ^ 4 ∂(constProdPMF C.Q₀ m).toMeasure =
      3 * C.chiSqWarden ^ 2 / (m : ℝ) ^ 2 +
        (∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2) /
          (m : ℝ) ^ 3 := by
  rw [integral_constProdPMF_block]
  exact sum_constProdPMF_blockRatioMean_pow_four C hm

/-- Third absolute moment bound `E_{Q₀^{⊗ m}}[|B_m|^3] ≤ √(E[B_m^2] * E[B_m^4])` via
Cauchy–Schwarz. -/
theorem sum_constProdPMF_abs_blockRatioMean_cube_le {m : ℕ} (_hm : 0 < m) :
    ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| ^ 3 ≤
      Real.sqrt
        ((∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 2) *
          (∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 4)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Z))
    (fun z ↦ Real.sqrt ((constProdPMF C.Q₀ m z).toReal) * |blockRatioMean C m z|)
    (fun z ↦ Real.sqrt ((constProdPMF C.Q₀ m z).toReal) * (blockRatioMean C m z) ^ 2)
  have hlhs : ∑ z : Fin m → Z,
      (Real.sqrt ((constProdPMF C.Q₀ m z).toReal) * |blockRatioMean C m z|) *
        (Real.sqrt ((constProdPMF C.Q₀ m z).toReal) * (blockRatioMean C m z) ^ 2) =
      ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| ^ 3 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    calc
      (Real.sqrt ((constProdPMF C.Q₀ m z).toReal) * |blockRatioMean C m z|) *
          (Real.sqrt ((constProdPMF C.Q₀ m z).toReal) * (blockRatioMean C m z) ^ 2)
          = (Real.sqrt ((constProdPMF C.Q₀ m z).toReal) *
              Real.sqrt ((constProdPMF C.Q₀ m z).toReal)) *
              (|blockRatioMean C m z| * (blockRatioMean C m z) ^ 2) := by ring
      _ = (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| ^ 3 := by
            rw [Real.mul_self_sqrt ENNReal.toReal_nonneg, ← sq_abs (blockRatioMean C m z)]
            ring
  have hrhs1 : ∑ z : Fin m → Z,
      (Real.sqrt ((constProdPMF C.Q₀ m z).toReal) * |blockRatioMean C m z|) ^ 2 =
      ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 2 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
  have hrhs2 : ∑ z : Fin m → Z,
      (Real.sqrt ((constProdPMF C.Q₀ m z).toReal) * (blockRatioMean C m z) ^ 2) ^ 2 =
      ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 4 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, ← pow_mul]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsum_nn : 0 ≤ ∑ z : Fin m → Z,
      (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| ^ 3 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (abs_nonneg _) 3)
  calc
    ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| ^ 3
        = Real.sqrt
            ((∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| ^ 3) ^ 2) :=
          (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt
          ((∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 2) *
            (∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 4)) :=
          Real.sqrt_le_sqrt hcs

/-- Explicit `C₃ / (m * √m)` upper bound on `E_{Q₀^{⊗ m}}[|B_m|^3]` for all `m ≥ 1`. -/
theorem sum_constProdPMF_abs_blockRatioMean_cube_le_const {m : ℕ} (hm : 0 < m) :
    ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| ^ 3 ≤
      Real.sqrt (C.chiSqWarden *
        (3 * C.chiSqWarden ^ 2 +
          |∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2|)) /
        ((m : ℝ) * Real.sqrt m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set K : ℝ := |∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2|
  have h4_le : ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 4 ≤
      (3 * C.chiSqWarden ^ 2 + K) / (m : ℝ) ^ 2 := by
    rw [sum_constProdPMF_blockRatioMean_pow_four C hm]
    have hK : (∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2) /
        (m : ℝ) ^ 3 ≤ K / (m : ℝ) ^ 2 := by
      have hm3 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
        calc (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (m : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hm_ge1
          _ = (m : ℝ) ^ 3 := by ring
      calc
        (∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2) / (m : ℝ) ^ 3
            ≤ K / (m : ℝ) ^ 3 := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ K / (m : ℝ) ^ 2 := by
              rcases eq_or_lt_of_le (abs_nonneg
                (∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2)) with
                hK0 | hKpos
              · rw [show K = 0 from hK0.symm]; simp
              · exact div_le_div_of_nonneg_left hKpos.le (by positivity) hm3
    linarith [show 3 * C.chiSqWarden ^ 2 / (m : ℝ) ^ 2 + K / (m : ℝ) ^ 2 =
      (3 * C.chiSqWarden ^ 2 + K) / (m : ℝ) ^ 2 by ring]
  have h2_eq := sum_constProdPMF_blockRatioMean_sq C hm
  have h2_nn : 0 ≤ C.chiSqWarden / (m : ℝ) := div_nonneg C.chiSqWarden_pos.le hm_pos.le
  calc
    ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| ^ 3
        ≤ Real.sqrt
            ((C.chiSqWarden / (m : ℝ)) *
              (∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 4)) := by
          simpa only [h2_eq] using sum_constProdPMF_abs_blockRatioMean_cube_le C hm
    _ ≤ Real.sqrt ((C.chiSqWarden / (m : ℝ)) * ((3 * C.chiSqWarden ^ 2 + K) / (m : ℝ) ^ 2)) := by
          refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h4_le h2_nn)
    _ = Real.sqrt (C.chiSqWarden * (3 * C.chiSqWarden ^ 2 + K)) / ((m : ℝ) * Real.sqrt m) := by
          rw [div_mul_div_comm, Real.sqrt_div (mul_nonneg C.chiSqWarden_pos.le (by positivity)),
            show (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 * (m : ℝ) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm_pos.le]

/-- Integral form of the third absolute moment bound `E_{Q₀^{⊗ m}}[|B_m|^3]`. -/
theorem integral_abs_blockRatioMean_cube_le [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {m : ℕ} (hm : 0 < m) :
    ∫ z : Fin m → Z, |blockRatioMean C m z| ^ 3 ∂(constProdPMF C.Q₀ m).toMeasure ≤
      Real.sqrt (C.chiSqWarden *
        (3 * C.chiSqWarden ^ 2 +
          |∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2|)) /
        ((m : ℝ) * Real.sqrt m) := by
  rw [integral_constProdPMF_block]
  exact sum_constProdPMF_abs_blockRatioMean_cube_le_const C hm

/-- **Hoeffding tail bound for `B_m`**: under `Q₀^{⊗ m}`,
`Q₀^{⊗ m}(|B_m| > 1/2) ≤ 2 * exp(-m / (2 * (aMax - aMin)^2))`. -/
theorem blockRatioMean_abs_gt_half_le [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {m : ℕ} (hm : 0 < m) :
    (constProdPMF C.Q₀ m).toMeasure.real {z : Fin m → Z | 1 / 2 < |blockRatioMean C m z|} ≤
      2 * Real.exp (-(m : ℝ) / (2 * (aMax C - aMin C) ^ 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hwidth : 0 < aMax C - aMin C := sub_pos.mpr (aMin_lt_aMax C)
  let μ := (constProdPMF C.Q₀ m).toMeasure
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hQ₀_prob : IsProbabilityMeasure C.Q₀.toMeasure := inferInstance
  have hμ_pi : μ = Measure.pi (fun _ : Fin m ↦ C.Q₀.toMeasure) := by
    simp only [μ, constProdPMF_toMeasure]
  let X : Fin m → (Fin m → Z) → ℝ := fun j z ↦ singleLetterA C (z j)
  have hX_meas : ∀ j : Fin m, Measurable (X j) := fun j ↦
    measurable_of_countable (singleLetterA C) |>.comp (measurable_pi_apply j)
  have hX_indep : iIndepFun X μ := by
    rw [hμ_pi]
    exact iIndepFun_pi fun j ↦ measurable_of_countable (singleLetterA C) |>.aemeasurable
  have hX_ae_Icc : ∀ j : Fin m, ∀ᵐ z ∂μ, X j z ∈ Set.Icc (aMin C) (aMax C) := by
    intro j
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet,
      Set.disjoint_left]
    intro z hz_supp hz_nmem
    change X j z ∈ Set.Icc (aMin C) (aMax C) → False at hz_nmem
    by_contra hnot
    exact hz_nmem (singleLetterA_mem_Icc_of_ne_zero C (by
      intro h0
      apply (PMF.mem_support_iff _ z).mp hz_supp
      rw [constProdPMF_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0))
  have hX_int : ∀ j : Fin m, ∫ z : Fin m → Z, X j z ∂μ = 0 := by
    intro j
    change ∫ z : Fin m → Z, singleLetterA C (z j) ∂(constProdPMF C.Q₀ m).toMeasure = 0
    rw [integral_constProdPMF_block, sum_constProdPMF_single C.Q₀ m j (singleLetterA C),
      sum_toReal_Q₀_mul_singleLetterA]
  let c : ℝ≥0 := (‖aMax C - aMin C‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = ((aMax C - aMin C) / 2) ^ 2 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_of_nonneg hwidth.le]
  have hX_subG : ∀ j ∈ (Finset.univ : Finset (Fin m)), HasSubgaussianMGF (X j) c μ := fun j _ ↦
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hX_meas j).aemeasurable (hX_ae_Icc j)
      (hX_int j)
  have hX_neg_subG : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (fun z ↦ -X j z) c μ := fun j hj ↦ (hX_subG j hj).neg
  have hX_neg_indep : iIndepFun (fun j z ↦ -X j z) μ := by
    have : (fun j z ↦ -X j z) = (fun j ↦ (- ·) ∘ X j) := rfl
    rw [this]
    exact hX_indep.comp (fun _ ↦ (- ·)) fun _ ↦ measurable_neg
  have hright : μ.real {z : Fin m → Z | (m : ℝ) / 2 ≤ ∑ j : Fin m, X j z} ≤
      Real.exp (-(m : ℝ) / (2 * (aMax C - aMin C) ^ 2)) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep hX_subG
      (ε := (m : ℝ) / 2) (by positivity)
    refine h.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, hc_val]
    field_simp [hm_pos.ne', hwidth.ne']
  have hleft : μ.real {z : Fin m → Z | (m : ℝ) / 2 ≤ ∑ j : Fin m, -X j z} ≤
      Real.exp (-(m : ℝ) / (2 * (aMax C - aMin C) ^ 2)) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_neg_indep hX_neg_subG
      (ε := (m : ℝ) / 2) (by positivity)
    refine h.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, hc_val]
    field_simp [hm_pos.ne', hwidth.ne']
  have hsubset :
      {z : Fin m → Z | 1 / 2 < |blockRatioMean C m z|} ⊆
        {z : Fin m → Z | (m : ℝ) / 2 ≤ ∑ j : Fin m, X j z} ∪
          {z : Fin m → Z | (m : ℝ) / 2 ≤ ∑ j : Fin m, -X j z} := by
    intro z hz
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
    rw [blockRatioMean_def, abs_mul, abs_of_pos (div_pos zero_lt_one hm_pos),
      one_div_mul_eq_div, lt_div_iff₀ hm_pos] at hz
    rcases le_or_gt 0 (∑ j : Fin m, X j z) with hge | hlt
    · left
      rw [abs_of_nonneg hge] at hz
      linarith
    · right
      rw [abs_of_neg hlt] at hz
      rw [Finset.sum_neg_distrib]
      linarith
  calc
    μ.real {z : Fin m → Z | 1 / 2 < |blockRatioMean C m z|}
        ≤ μ.real ({z : Fin m → Z | (m : ℝ) / 2 ≤ ∑ j : Fin m, X j z} ∪
            {z : Fin m → Z | (m : ℝ) / 2 ≤ ∑ j : Fin m, -X j z}) :=
          measureReal_mono hsubset
    _ ≤ μ.real {z : Fin m → Z | (m : ℝ) / 2 ≤ ∑ j : Fin m, X j z} +
          μ.real {z : Fin m → Z | (m : ℝ) / 2 ≤ ∑ j : Fin m, -X j z} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-(m : ℝ) / (2 * (aMax C - aMin C) ^ 2)) +
          Real.exp (-(m : ℝ) / (2 * (aMax C - aMin C) ^ 2)) :=
          add_le_add hright hleft
    _ = 2 * Real.exp (-(m : ℝ) / (2 * (aMax C - aMin C) ^ 2)) := by ring

end RatioAndMoments

end Papers.arxiv_2609_24675

end
