module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17232.Adjoint
public import Papers.arxiv_2605_17232.IpmInstances

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Genuine-Carrier Counterexamples for Table 2 Normalization Notes

Genuine-carrier counterexamples on product sequence spaces `Fin d → S` documenting the factor-of-2
TV normalization discrepancy in `arXiv:2605.17232v5` (`main.tex`, `Table 2` Rows 1–3,
lines 315–317) recorded in
`README.md` (`## Formalization Notes`), proved under standard Lean axioms:

* **Factor-of-2 TV constant (Table 2 Rows 1–3)**: Pairing `Ψ = {ψ | ‖ψ‖_∞ ≤ 1}` (as well as
  per-position TV `perPosTestClass` / `perPosUnionTestClass` and `k`-gram TV `kGramTestClass`)
  with `C_Ψ = 1 / 2` in `2 C_Ψ B` drops a factor of `2` since `γ_{{‖ψ‖_∞ ≤ 1}}(p, q) = 2 TV(p, q)`,
  failing even under exact scores `sTil = s` where `L_WSM = 0`.

## Main definitions

* `Papers.arxiv_2605_17232.Table2UnitBallFailsHalf`: concrete uniform diffusion counterexample
  predicate on `Fin 1 → Fin 3`.

## Main results

* `Papers.arxiv_2605_17232.adjointBackwardSol_exact_score_eq`: exact-score conditional
  expectation identity for the adjoint backward equation.
* `Papers.arxiv_2605_17232.counterexample_table2_tv_unit_ball_constant`,
  `Papers.arxiv_2605_17232.counterexample_table2_per_pos_tv_unit_ball_constant`,
  `Papers.arxiv_2605_17232.counterexample_table2_kgram_tv_unit_ball_constant`: genuine-carrier
  counterexamples for Table 2 Rows 1–3 with `C_Ψ = 1 / 2`.

## References

* `main.tex` (`arXiv:2605.17232v5`, lines 307–325).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

/-! ### Exact-score adjoint formula and TV IPM constant mismatch -/

section Table2TVCounterexample

private lemma forwardMarginal_pos_of_pos {S : Type*} [Fintype S] [DecidableEq S]
    {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀_pos : ∀ x, 0 < p₀ x) {t : ℝ} (ht : 0 ≤ t) (z : Fin d → S) :
    0 < forwardMarginal Q₀ d β T p₀ t z := by
  have hge := Matrix.markovFlow_coord_ge_exp
    (isLocallyIntegrableGenerator_forwardProdGen hQ₀ d hT hint)
    (η₀ := WithLp.toLp 2 p₀) (fun k ↦ (hp₀_pos k).le) ht z
  rw [PiLp.toLp_apply] at hge; rw [forwardMarginal_apply]
  exact lt_of_lt_of_le (mul_pos (hp₀_pos z) (Real.exp_pos _)) hge

private lemma integrableOn_approxRevGen_exact_score {S : Type*} [Fintype S] [DecidableEq S]
    {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀_pos : ∀ x, 0 < p₀ x) {x z : Fin d → S} (hxz : x ≠ z) :
    IntegrableOn (fun u ↦ approxRevGen (scaledProdGen Q₀ d β)
      (fun r ↦ discreteScore (forwardMarginal Q₀ d β T p₀ r)) u x z) (Icc 0 T) := by
  have hs_cont : ContinuousOn
      (fun u ↦ discreteScore (forwardMarginal Q₀ d β T p₀ u) x z) (Icc 0 T) := by
    simp_rw [discreteScore_apply]
    exact (continuousOn_forwardMarginal hQ₀ d hT hint p₀ z).div
      (continuousOn_forwardMarginal hQ₀ d hT hint p₀ x)
      fun u hu ↦ (forwardMarginal_pos_of_pos hQ₀ d hT hint hp₀_pos hu.1 x).ne'
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hs_cont.norm
  have hQ_int : IntegrableOn (fun u ↦ scaledProdGen Q₀ d β u z x) (Icc 0 T) := by
    simp_rw [scaledProdGen_apply]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint).mul_const _
  have hmeas_rev : AEStronglyMeasurable
      (fun u ↦ approxRevGen (scaledProdGen Q₀ d β)
        (fun r ↦ discreteScore (forwardMarginal Q₀ d β T p₀ r)) u x z)
      (volume.restrict (Icc 0 T)) :=
    ((hs_cont.aestronglyMeasurable measurableSet_Icc).mul hQ_int.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun u ↦
        (approxRevGen_of_ne (scaledProdGen Q₀ d β)
          (fun r ↦ discreteScore (forwardMarginal Q₀ d β T p₀ r)) u hxz).symm)
  refine (hQ_int.norm.const_mul (max C 0)).mono' hmeas_rev ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [approxRevGen_of_ne _ _ u hxz, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((hC (mem_image_of_mem _ hu)).trans (le_max_left _ _)) (norm_nonneg _)

/-- Exact-score conditional-expectation identity for the Kolmogorov backward equation: when `p₀` is
strictly positive everywhere on `Fin d → S` and `sTil t = discreteScore (forwardMarginal ... t)`,
the adjoint solution on `[0, T]` equals
`forwardMarginal Q₀ d β T (fun x₀ ↦ p₀ x₀ * ψ x₀) t y / forwardMarginal Q₀ d β T p₀ t y`. -/
theorem adjointBackwardSol_exact_score_eq {S : Type*} [Fintype S] [DecidableEq S]
    {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀_pos : ∀ x, 0 < p₀ x) (ψ : (Fin d → S) → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (y : Fin d → S) :
    adjointBackwardSol (scaledProdGen Q₀ d β)
        (fun u ↦ discreteScore (forwardMarginal Q₀ d β T p₀ u)) T ψ t y =
      forwardMarginal Q₀ d β T (fun x₀ ↦ p₀ x₀ * ψ x₀) t y /
        forwardMarginal Q₀ d β T p₀ t y := by
  let Q := scaledProdGen Q₀ d β
  let den := forwardMarginal Q₀ d β T p₀
  let num := forwardMarginal Q₀ d β T (fun x₀ ↦ p₀ x₀ * ψ x₀)
  let sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ := fun u ↦ discreteScore (den u)
  let φ : ℝ → (Fin d → S) → ℝ := fun u z ↦ num u z / den u z
  have hden_pos : ∀ u ∈ Icc 0 T, ∀ z, 0 < den u z :=
    fun u hu z ↦ forwardMarginal_pos_of_pos hQ₀ d hT hint hp₀_pos hu.1 z
  have hprod := isMarkovGenerator_productTokGenerator hQ₀ d
  have hQ_nn : ∀ u ∈ Icc 0 T, ∀ x z, x ≠ z → 0 ≤ Q u z x := fun u hu _ _ hxz ↦ by
    dsimp only [Q]; rw [scaledProdGen_apply]; exact mul_nonneg (hnn u hu) (hprod.offDiag hxz.symm)
  have hsTil_nn : ∀ u ∈ Icc 0 T, ∀ x z, x ≠ z → 0 ≤ sTil u x z := fun u hu x z _ ↦ by
    dsimp only [sTil]; rw [discreteScore_apply]
    exact div_nonneg (hden_pos u hu z).le (hden_pos u hu x).le
  have hint_rev : ∀ x z, x ≠ z → IntegrableOn (fun u ↦ approxRevGen Q sTil u x z) (Icc 0 T) :=
    fun _ _ hxz ↦ integrableOn_approxRevGen_exact_score hQ₀ d hT hint hp₀_pos hxz
  have hφ_ac (z : Fin d → S) : AbsolutelyContinuousOnInterval (fun u ↦ φ u z) 0 T :=
    (absolutelyContinuousOnInterval_forwardMarginal hQ₀ d hT hint _ z).div
      (absolutelyContinuousOnInterval_forwardMarginal hQ₀ d hT hint p₀ z)
      fun u hu ↦ (hden_pos u (uIcc_of_le hT ▸ hu) z).ne'
  have hφ0 : φ 0 = ψ := by
    ext z; dsimp only [φ, num, den]
    rw [forwardMarginal_zero, forwardMarginal_zero, mul_div_cancel_left₀ _ (hp₀_pos z).ne']
  have hφ_deriv : ∀ᵐ u ∂volume.restrict (Icc 0 T), ∀ z,
      HasDerivAt (fun r ↦ φ r z) ((approxRevGen Q sTil u *ᵥ φ u) z) u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_all_iff.mpr fun z ↦ ae_hasDerivAt_forwardMarginal hQ₀ d hT hnn hint
        (fun x₀ ↦ p₀ x₀ * ψ x₀) z,
      ae_all_iff.mpr fun z ↦ ae_hasDerivAt_forwardMarginal hQ₀ d hT hnn hint p₀ z]
      with u hu hdnum hdden z
    have hdy_ne : den u z ≠ 0 := (hden_pos u hu z).ne'
    refine ((hdnum z).div (hdden z) hdy_ne).congr_deriv ?_
    have hlhs : ((∑ w : Fin d → S, num u w * (β u * productTokGenerator Q₀ d w z)) * den u z -
        num u z * ∑ w : Fin d → S, den u w * (β u * productTokGenerator Q₀ d w z)) /
        den u z ^ 2 = ∑ w ∈ Finset.univ.erase z, (den u w / den u z) * Q u w z *
          (φ u w - φ u z) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ z),
        show (num u z * (β u * productTokGenerator Q₀ d z z) * den u z -
          num u z * (den u z * (β u * productTokGenerator Q₀ d z z))) / den u z ^ 2 = 0 by ring,
        add_zero]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hdw_ne : den u w ≠ 0 := (hden_pos u hu w).ne'
      dsimp only [Q, φ]; rw [scaledProdGen_apply]; field_simp [hdy_ne, hdw_ne]
    have hrhs : (approxRevGen Q sTil u *ᵥ φ u) z =
        ∑ w ∈ Finset.univ.erase z, (den u w / den u z) * Q u w z * (φ u w - φ u z) := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ z),
        approxRevGen_diag, neg_mul, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [approxRevGen_of_ne Q sTil u (Finset.ne_of_mem_erase hw).symm]
      dsimp only [sTil]; rw [discreteScore_apply]; ring
    rw [hlhs, hrhs]
  exact (congrFun (eqOn_adjointBackwardSol_of_ac hT hQ_nn hsTil_nn hint_rev hφ_ac hφ0 hφ_deriv ht)
    y).symm

/-- Concrete uniform diffusion model on `Fin 1 → Fin 3` (`β ≡ 1 / 100`,
`p₀ = (9 / 10, 1 / 20, 1 / 20)`, exact score `sTil = s`) falsifying the `C_Ψ = 1 / 2` bound
for test class `Psi` under all standing convergence hypotheses. -/
abbrev Table2UnitBallFailsHalf (Psi : Set ((Fin 1 → Fin 3) → ℝ)) : Prop :=
  let β : ℝ → ℝ := fun _ ↦ 1 / 100
  let p₀ : (Fin 1 → Fin 3) → ℝ := fun x ↦
    match x 0 with | 0 => 9 / 10 | 1 => 1 / 20 | 2 => 1 / 20
  let p : ℝ → (Fin 1 → Fin 3) → ℝ := forwardMarginal (uniformTokGenerator (Fin 3)) 1 β 1 p₀
  let s : ℝ → (Fin 1 → Fin 3) → (Fin 1 → Fin 3) → ℝ := fun t ↦ discreteScore (p t)
  let sTil : ℝ → (Fin 1 → Fin 3) → (Fin 1 → Fin 3) → ℝ := s
  let pTil : ℝ → (Fin 1 → Fin 3) → ℝ :=
    approxReverseMarginal (uniformRateMatrix (Fin 3) 1 β) sTil 1 (uniformBaseDist (Fin 3) 1)
  let C_Psi : ℝ := 1 / 2
  (0 : ℝ) < 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < β t) ∧ IntervalIntegrable β volume 0 1 ∧
    IsIntegrableRateMatrix (uniformRateMatrix (Fin 3) 1 β) 1 ∧
    IsIntegrableRateMatrix (approxRevGen (uniformRateMatrix (Fin 3) 1 β) sTil) 1 ∧
    ProbabilityTheory.IsProbDist p₀ ∧
    wsmLoss (uniformRateMatrix (Fin 3) 1 β) p s sTil 1 = 0 ∧
    2 * C_Psi * ((1 : ℝ) * Real.exp (-∫ t in (0 : ℝ)..1, β t) +
        Real.sqrt (2 * 1) * Real.sqrt (∫ t in (0 : ℝ)..1, β t) *
          Real.sqrt (wsmLoss (uniformRateMatrix (Fin 3) 1 β) p s sTil 1)) <
      ipmDist Psi p₀ (pTil 0)

private lemma table2_uniform_witness_of_mem (Psi : Set ((Fin 1 → Fin 3) → ℝ))
    (hPsi_bd : ∀ φ ∈ Psi, ∀ x, |φ x| ≤ 1)
    (hψ_mem : (fun x : Fin 1 → Fin 3 ↦ if x 0 = 0 then (1 : ℝ) else -1) ∈ Psi) :
    Table2UnitBallFailsHalf Psi := by
  delta Table2UnitBallFailsHalf
  intro β p₀ p s sTil pTil C_Psi
  let ψ : (Fin 1 → Fin 3) → ℝ := fun x ↦ if x 0 = 0 then 1 else -1
  have hT : (0 : ℝ) ≤ 1 := zero_le_one
  have hβ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < β t := fun _ _ ↦ by norm_num [β]
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t := fun t ht ↦ (hβ_pos t ht).le
  have hint : IntervalIntegrable β volume 0 1 := intervalIntegrable_const
  have hsum_fin1 (f : (Fin 1 → Fin 3) → ℝ) :
      (∑ x : Fin 1 → Fin 3, f x) = f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2) := by
    rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp, Fin.sum_univ_three]; rfl
  have hp₀_pos : ∀ x : Fin 1 → Fin 3, 0 < p₀ x := fun x ↦ by
    dsimp only [p₀]; obtain ⟨a, ha⟩ : ∃ a : Fin 3, x 0 = a := ⟨x 0, rfl⟩
    rw [ha]; fin_cases a <;> norm_num
  have hp₀ : ProbabilityTheory.IsProbDist p₀ := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ (hp₀_pos x).le, ?_⟩; rw [hsum_fin1]; norm_num [p₀]
  have hQ_int : IsIntegrableRateMatrix (uniformRateMatrix (Fin 3) 1 β) 1 := by
    rw [isIntegrableRateMatrix_iff]; intro x y; simp_rw [uniformRateMatrix_apply]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint).mul_const _
  have hp_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 0 < p t z :=
    fun t ht z ↦ forwardMarginal_pos_of_pos isMarkovGenerator_uniformTokGenerator 1 hT hint
      hp₀_pos ht.1 z
  have hsTil_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, x ≠ y → 0 ≤ sTil t x y := fun t ht x y _ ↦ by
    dsimp only [sTil, s]; rw [discreteScore_apply]
    exact div_nonneg (hp_pos t ht y).le (hp_pos t ht x).le
  have hrev_off_int : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix (Fin 3) 1 β) sTil t x y) (Icc 0 1) := by
    intro x y hxy; rw [uniformRateMatrix_def]
    exact integrableOn_approxRevGen_exact_score isMarkovGenerator_uniformTokGenerator 1 hT hint
      hp₀_pos hxy
  have hrev_int : IsIntegrableRateMatrix
      (approxRevGen (uniformRateMatrix (Fin 3) 1 β) sTil) 1 := by
    rw [isIntegrableRateMatrix_iff]; intro x y; by_cases hxy : x = y
    · subst hxy; simp_rw [approxRevGen_diag]
      exact (integrable_finsetSum _ fun z hz ↦ by
        simpa [approxRevGen_of_ne _ _ _ (Finset.ne_of_mem_erase hz).symm] using
          (hrev_off_int x z (Finset.ne_of_mem_erase hz).symm).integrable).neg
    · exact hrev_off_int x y hxy
  have hwsm_zero : wsmLoss (uniformRateMatrix (Fin 3) 1 β) p s sTil 1 = 0 := by
    rw [wsmLoss_def]; simp [sTil]
  have hpTil₀ : ProbabilityTheory.IsProbDist (pTil 0) :=
    isProbDist_approxReverseMarginal (isProbDist_uniformBaseDist (Fin 3) 1) hrev_off_int hT
  have hduality := expectation_sub_approxReverseMarginal_uniform 1 hT hnn hint hp₀
    (uniformBaseDist (Fin 3) 1) ψ sTil hsTil_nn hrev_off_int
  have hint_zero : ∫ t in (0 : ℝ)..1, ∑ x : Fin 1 → Fin 3, ∑ y ∈ Finset.univ.erase x,
      p t x * (adjointBackwardSol (uniformRateMatrix (Fin 3) 1 β) sTil 1 ψ t y -
          adjointBackwardSol (uniformRateMatrix (Fin 3) 1 β) sTil 1 ψ t x) *
        uniformRateMatrix (Fin 3) 1 β t y x * (s t x y - sTil t x y) = 0 := by simp [sTil]
  let r : ℝ := Real.exp (-1 / 100)
  have hr_lo : (99 / 100 : ℝ) ≤ r := by dsimp only [r]; linarith [Real.add_one_le_exp (-1 / 100)]
  have hr_hi : r ≤ 1 := by dsimp only [r]; exact Real.exp_le_one_iff.mpr (by norm_num)
  have hint_β1 : ∫ u in (0 : ℝ)..1, β u = 1 / 100 := by simp [β]
  have hfm_eval (q₀ : (Fin 1 → Fin 3) → ℝ) (z : Fin 1 → Fin 3) :
      forwardMarginal (uniformTokGenerator (Fin 3)) 1 β 1 q₀ 1 z =
        r * q₀ z + (1 - r) / 3 * ∑ x₀ : Fin 1 → Fin 3, q₀ x₀ := by
    rw [forwardMarginal_eq_sum_prod isMarkovGenerator_uniformTokGenerator
      uniformTokGenerator_mul_self 1 hT hnn hint hT le_rfl q₀ z, hint_β1,
      show -(1 / 100 : ℝ) = -1 / 100 by ring]
    simp_rw [show Real.exp (-1 / 100) = r from rfl, Fin.prod_univ_one,
      one_add_smul_uniformTokGenerator_apply, Fintype.card_fin]
    rw [hsum_fin1, hsum_fin1]
    obtain ⟨a, ha⟩ : ∃ a : Fin 3, z = fun _ ↦ a := ⟨z 0, by ext i; fin_cases i; rfl⟩
    rw [ha]; fin_cases a <;> norm_num <;> ring
  let num := forwardMarginal (uniformTokGenerator (Fin 3)) 1 β 1 (fun x₀ ↦ p₀ x₀ * ψ x₀) 1
  have hadj_eq (z : Fin 1 → Fin 3) :
      adjointBackwardSol (uniformRateMatrix (Fin 3) 1 β) sTil 1 ψ 1 z = num z / p 1 z := by
    rw [uniformRateMatrix_def]
    exact adjointBackwardSol_exact_score_eq isMarkovGenerator_uniformTokGenerator 1 hT hnn hint
      hp₀_pos ψ ⟨hT, le_rfl⟩ z
  have hsum_p₀ψ : ∑ x₀ : Fin 1 → Fin 3, p₀ x₀ * ψ x₀ = 4 / 5 := by rw [hsum_fin1]; norm_num [p₀, ψ]
  have hp1_eq (z : Fin 1 → Fin 3) : p 1 z = r * p₀ z + (1 - r) / 3 := by
    dsimp only [p]; rw [hfm_eval p₀ z, hp₀.sum_eq_one, mul_one]
  have hnum_eq (z : Fin 1 → Fin 3) : num z = r * (p₀ z * ψ z) + 4 * (1 - r) / 15 := by
    dsimp only [num]; rw [hfm_eval _ z, hsum_p₀ψ]; ring
  have hgt_one : 1 < (∑ x : Fin 1 → Fin 3, p₀ x * ψ x) -
      ∑ x : Fin 1 → Fin 3, pTil 0 x * ψ x := by
    dsimp only [pTil]; rw [hduality, hint_zero, add_zero]
    change 1 < ∑ x : Fin 1 → Fin 3, (p 1 x - uniformBaseDist (Fin 3) 1 x) *
      adjointBackwardSol (uniformRateMatrix (Fin 3) 1 β) sTil 1 ψ 1 x
    simp_rw [hadj_eq, uniformBaseDist_apply, Fintype.card_fin, Nat.cast_ofNat, pow_one, hp1_eq,
      hnum_eq]
    rw [hsum_fin1]; norm_num [p₀, ψ]
    have hq0 : (2681 / 2700 : ℝ) ≤ (r * (9 / 10) + 4 * (1 - r) / 15) /
        (r * (9 / 10) + (1 - r) / 3) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hq1 : (281 / 317 : ℝ) ≤ (r * (1 / 20) - 4 * (1 - r) / 15) /
        (r * (1 / 20) + (1 - r) / 3) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hrew : (r * (1 / 20) + (1 - r) / 3 - 1 / 3) *
        ((-(r * (1 / 20)) + 4 * (1 - r) / 15) / (r * (1 / 20) + (1 - r) / 3)) =
        ((17 / 60 : ℝ) * r) * ((r * (1 / 20) - 4 * (1 - r) / 15) /
          (r * (1 / 20) + (1 - r) / 3)) := by ring
    rw [hrew]; nlinarith
  have hlhs_le : 2 * C_Psi * ((1 : ℝ) * Real.exp (-∫ t in (0 : ℝ)..1, β t) +
      Real.sqrt (2 * 1) * Real.sqrt (∫ t in (0 : ℝ)..1, β t) *
        Real.sqrt (wsmLoss (uniformRateMatrix (Fin 3) 1 β) p s sTil 1)) ≤ 1 := by
    rw [hwsm_zero, Real.sqrt_zero, mul_zero, add_zero, hint_β1,
      show -(1 / 100 : ℝ) = -1 / 100 by ring, show Real.exp (-1 / 100) = r from rfl]
    dsimp only [C_Psi]; linarith
  have hipm_gt : 1 < ipmDist Psi p₀ (pTil 0) :=
    lt_of_lt_of_le (lt_of_lt_of_le hgt_one (le_abs_self _))
      (abs_expectation_sub_le_ipmDist (Psi := Psi) (C := 1) hp₀ hpTil₀ hPsi_bd hψ_mem)
  exact ⟨zero_lt_one, hβ_pos, hint, hQ_int, hrev_int, hp₀, hwsm_zero,
    lt_of_le_of_lt hlhs_le hipm_gt⟩

/-- Genuine-carrier counterexample to pairing `Ψ = {ψ | ‖ψ‖_∞ ≤ 1}` with `C_Ψ = 1 / 2` in the IPM
bound `2 C_Ψ B` under uniform diffusion (Table 2 Row 1): on `S = Fin 3`, `d = 1`, `T = 1`,
`β = 1 / 100`, strictly positive initial law `p₀ = (9 / 10, 1 / 20, 1 / 20)`, and exact score
`sTil = s` (`L_WSM = 0`), all convergence hypotheses hold yet `2 C_Ψ B < ipmDist Ψ p₀ pTil_0`. -/
theorem counterexample_table2_tv_unit_ball_constant :
    Table2UnitBallFailsHalf {ψ | ∀ x, |ψ x| ≤ 1} :=
  table2_uniform_witness_of_mem {ψ | ∀ x, |ψ x| ≤ 1} (fun _ hφ x ↦ hφ x)
    fun x ↦ by dsimp only; split_ifs <;> norm_num

/-- Genuine-carrier counterexample to pairing `perPosTestClass 1 (Fin 3) 0 1` or
`perPosUnionTestClass 1 (Fin 3) 1` with `C_Ψ = 1 / 2` in Table 2 Row 2 under uniform diffusion. -/
theorem counterexample_table2_per_pos_tv_unit_ball_constant :
    Table2UnitBallFailsHalf (perPosTestClass 1 (Fin 3) 0 1) ∧
      Table2UnitBallFailsHalf (perPosUnionTestClass 1 (Fin 3) 1) := by
  let ψ : (Fin 1 → Fin 3) → ℝ := fun x ↦ if x 0 = 0 then 1 else -1
  have hψ_mem : ψ ∈ perPosTestClass 1 (Fin 3) 0 1 :=
    mem_perPosTestClass_iff.mpr
      ⟨fun v ↦ if v = 0 then 1 else -1, fun v ↦ by dsimp only; split_ifs <;> norm_num, fun _ ↦ rfl⟩
  refine ⟨table2_uniform_witness_of_mem (perPosTestClass 1 (Fin 3) 0 1) (fun _ hφ x ↦ by
        obtain ⟨_, hf, hφ⟩ := mem_perPosTestClass_iff.mp hφ
        rw [hφ x]; exact hf (x 0)) hψ_mem,
    table2_uniform_witness_of_mem (perPosUnionTestClass 1 (Fin 3) 1) (fun _ hφ x ↦ by
        obtain ⟨i, hφi⟩ := mem_perPosUnionTestClass_iff.mp hφ
        obtain ⟨_, hf, hφ⟩ := mem_perPosTestClass_iff.mp hφi
        rw [hφ x]; exact hf (x i)) (mem_perPosUnionTestClass_iff.mpr ⟨0, hψ_mem⟩)⟩

/-- Genuine-carrier counterexample to pairing `kGramTestClass 1 1 (Fin 3) 1` with `C_Ψ = 1 / 2` in
Table 2 Row 3 under uniform diffusion. -/
theorem counterexample_table2_kgram_tv_unit_ball_constant :
    Table2UnitBallFailsHalf (kGramTestClass 1 1 (Fin 3) 1) :=
  table2_uniform_witness_of_mem (kGramTestClass 1 1 (Fin 3) 1) (fun _ hφ x ↦ by
      obtain ⟨_, _, hφK⟩ := mem_kGramTestClass_iff.mp hφ
      obtain ⟨_, hf, hφ⟩ := mem_blockTestClass_iff.mp hφK
      rw [hφ x]; exact hf _)
    (mem_kGramTestClass_iff.mpr ⟨Finset.univ, by simp, mem_blockTestClass_iff.mpr
      ⟨fun u ↦ if u ⟨0, by simp⟩ = 0 then 1 else -1,
        fun u ↦ by dsimp only; split_ifs <;> norm_num, fun _ ↦ rfl⟩⟩)

end Table2TVCounterexample

end Papers.arxiv_2605_17232
