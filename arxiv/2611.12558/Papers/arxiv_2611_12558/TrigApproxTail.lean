module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2611_12558.HarmonicAnalysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Tail Norms and Cubic Best Trigonometric Approximation (`thm:E_M`)

This file formalizes weighted Wiener tail `eLpNorm` estimates, the extremal trigonometric
polynomial `foolingFn`, and Theorem `thm:E_M` (`eBestTrigApprox_wiener_cube_asymp`) from
arXiv:2611.12558v1.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

/-! ### 3. Section 4 Theorems (`thm:E_M`, `thm:E_M_hyp`) & Proposition `prop:E_M/L_q` -/

theorem eLpNorm_count_eq_iSup_finset {α : Type*} [DecidableEq α] [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (u : α → ℝ) (_hu : ∀ a, 0 ≤ u a)
    {p : ℝ≥0∞} (hp : 0 < p) :
    eLpNorm u p Measure.count =
      ⨆ F : Finset α, eLpNorm (fun a ↦ if a ∈ F then u a else 0) p Measure.count := by
  refine le_antisymm ?_
    (iSup_le fun F ↦ eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable
    fun a ↦ by split_ifs <;> [exact le_rfl; exact by rw [norm_zero]; exact norm_nonneg _])
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [eLpNorm_exponent_top, eLpNormEssSup_count]
    · refine iSup_le fun a ↦ le_iSup_of_le {a} ?_
      rw [eLpNorm_exponent_top, eLpNormEssSup_count]
      · exact le_iSup_of_le a (by simp)
      · exact (measurable_of_countable _).aestronglyMeasurable
    · exact (measurable_of_countable _).aestronglyMeasurable
  · have hpt : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hptop
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hptop
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count, tsum_eq_iSup_sum]
    refine (ENNReal.rpow_le_rpow (iSup_le fun F ↦ ?_) (by positivity)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hpt.ne', ENNReal.rpow_one])
    have hle : (∑ a ∈ F, ‖u a‖ₑ ^ p.toReal) ≤
        (eLpNorm (fun a ↦ if a ∈ F then u a else 0) p Measure.count) ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hptop
        (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
        ← ENNReal.rpow_mul, one_div_mul_cancel hpt.ne', ENNReal.rpow_one,
        tsum_eq_sum (s := F) fun a ha ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), eNorm_zero, ENNReal.zero_rpow_of_pos hpt]]
      exact le_of_eq (Finset.sum_congr rfl fun a ha ↦
        by rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h)])
    exact hle.trans (ENNReal.rpow_le_rpow (le_iSup (fun G : Finset α ↦
      eLpNorm (fun a ↦ if a ∈ G then u a else 0) p Measure.count) F) hpt.le)

private theorem finset_sum_single_apply {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (S : Finset α) (g : α → M) (k : α) :
    (∑ m ∈ S, Finsupp.single m (g m)) k = if k ∈ S then g k else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finsupp.single_apply]
    rcases eq_or_ne a k with rfl | hne
    · simp [ha]
    · simp [Finset.mem_insert, hne, hne.symm]

private theorem toLpOne_sub_eq {d : ℕ} {r : ℝ} {θ : ℝ≥0∞}
    (a b : WeightedWienerSpace d r θ) :
    (a - b).toLpOne = a.toLpOne - b.toLpOne := by
  rw [sub_eq_add_neg, WeightedWienerSpace.toLpOne_add, ← neg_one_smul ℂ b,
    WeightedWienerSpace.toLpOne_smul, neg_one_smul, ← sub_eq_add_neg]

theorem eLpNorm_wiener_tail_eq {d : ℕ} {r s : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η (r - s))
    (Q : Finset (Fin d → ℤ)) :
    eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη) (Q : Set (Fin d → ℤ)) =
      ⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
        eLpNorm (fun k : Fin d → ℤ ↦
          if k ∈ Q then 0 else omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖)
          η Measure.count := by
  rw [eBestTrigApprox_def]
  refine iSup_congr fun f ↦ le_antisymm ?_ ?_
  · let c0 : (Fin d → ℤ) →₀ ℂ :=
      ∑ k ∈ Q, Finsupp.single k (UnitAddTorus.mFourierCoeff f.1.toLpOne k)
    have hc0_supp : (c0.support : Set (Fin d → ℤ)) ⊆ (Q : Set (Fin d → ℤ)) := by
      intro k hk; rw [Finset.mem_coe] at hk ⊢
      by_contra hnot
      exact Finsupp.mem_support_iff.mp hk
        (by rw [finset_sum_single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)])
    refine iInf_le_of_le ⟨c0, hc0_supp⟩ ?_
    rw [WeightedWienerSpace.ofReal_norm_eq, WeightedWienerSpace.wienerWeightedENorm_congr_ae
      (by rw [toLpOne_sub_eq]), wienerWeightedENorm_def]
    refine le_of_eq (congrArg (fun g ↦ eLpNorm g η Measure.count) (funext fun k ↦ ?_))
    have hcoeff : UnitAddTorus.mFourierCoeff
        (((embedSpace d hθ hη hEmb f.1).toLpOne - (trigToWiener d s hη c0).toLpOne :
          Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) k =
        if k ∈ Q then 0 else UnitAddTorus.mFourierCoeff f.1.toLpOne k := by
      rw [WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_sub _ _),
        mFourierCoeff_sub_eq ((Lp.memLp _).integrable le_rfl)
        ((Lp.memLp _).integrable le_rfl), embedSpace_apply, trigToWiener_toLpOne,
        WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
        mFourierCoeff_trigToCont, finset_sum_single_apply]
      split_ifs <;> simp
    change omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff
      (((embedSpace d hθ hη hEmb f.1).toLpOne - (trigToWiener d s hη c0).toLpOne :
        Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) k‖ = _
    rw [hcoeff]; split_ifs <;> simp
  · refine le_iInf fun c ↦ ?_
    rw [WeightedWienerSpace.ofReal_norm_eq, WeightedWienerSpace.wienerWeightedENorm_congr_ae
      (by rw [toLpOne_sub_eq]), wienerWeightedENorm_def]
    refine eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun k ↦ ?_
    have hcoeff : UnitAddTorus.mFourierCoeff
        (((embedSpace d hθ hη hEmb f.1).toLpOne - (trigToWiener d s hη c.1).toLpOne :
          Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) k =
        UnitAddTorus.mFourierCoeff f.1.toLpOne k - c.1 k := by
      rw [WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_sub _ _),
        mFourierCoeff_sub_eq ((Lp.memLp _).integrable le_rfl)
        ((Lp.memLp _).integrable le_rfl), embedSpace_apply, trigToWiener_toLpOne,
        WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
        mFourierCoeff_trigToCont]
    change _ ≤ ‖omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff
      (((embedSpace d hθ hη hEmb f.1).toLpOne - (trigToWiener d s hη c.1).toLpOne :
        Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) k‖‖
    rw [hcoeff]
    split_ifs with hk
    · rw [Real.norm_of_nonneg le_rfl]; exact norm_nonneg _
    · have hck : c.1 k = 0 := by_contra fun hne ↦ hk (c.2 (Finsupp.mem_support_iff.mpr hne))
      rw [hck, sub_zero]

private theorem tail_shift_le {d : ℕ} (r₁ r₂ s₁ s₂ : ℝ) {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hs : r₁ - s₁ = r₂ - s₂) (Q : Finset (Fin d → ℤ)) :
    (⨆ f : {f : WeightedWienerSpace d r₁ θ // ‖f‖ ≤ 1},
      eLpNorm (fun k : Fin d → ℤ ↦
        if k ∈ Q then 0 else omegaWeight k ^ s₁ * ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖)
        η Measure.count) ≤
      ⨆ g : {g : WeightedWienerSpace d r₂ θ // ‖g‖ ≤ 1},
        eLpNorm (fun k : Fin d → ℤ ↦
          if k ∈ Q then 0 else omegaWeight k ^ s₂ * ‖UnitAddTorus.mFourierCoeff g.1.toLpOne k‖)
          η Measure.count := by
  refine iSup_le fun f ↦ ?_
  rw [eLpNorm_count_eq_iSup_finset _ (fun _ ↦ by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _) (norm_nonneg _)) hη]
  refine iSup_le fun F ↦ ?_
  let cF : (Fin d → ℤ) →₀ ℂ := ∑ k ∈ F.filter (· ∉ Q), Finsupp.single k
    (((omegaWeight k ^ (s₁ - s₂) : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff f.1.toLpOne k)
  let gF : WeightedWienerSpace d r₂ θ := trigToWiener d r₂ hθ cF
  have hgF_coeff (k : Fin d → ℤ) : UnitAddTorus.mFourierCoeff gF.toLpOne k = cF k := by
    rw [trigToWiener_toLpOne,
      WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
      mFourierCoeff_trigToCont]
  have hgF_le : ‖gF‖ ≤ 1 := by
    refine le_trans ?_ f.2
    rw [WeightedWienerSpace.norm_def, WeightedWienerSpace.norm_def]
    refine ENNReal.toReal_mono f.1.finite ?_
    rw [wienerWeightedENorm_def, wienerWeightedENorm_def]
    refine eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun k ↦ ?_
    rw [hgF_coeff k, finset_sum_single_apply,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _))]
    by_cases hmem : k ∈ F.filter (· ∉ Q)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)
        (norm_nonneg _)), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _), ← mul_assoc,
        ← Real.rpow_add (omegaWeight_pos k), show r₂ + (s₁ - s₂) = r₁ by linarith]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), norm_zero, mul_zero]
      exact norm_nonneg _
  refine le_iSup_of_le ⟨gF, hgF_le⟩ (le_of_eq <| congrArg (fun u ↦ eLpNorm u η Measure.count) ?_)
  ext k; rw [hgF_coeff k, finset_sum_single_apply]
  by_cases hkF : k ∈ F <;> by_cases hkQ : k ∈ Q
  · simp [hkF, hkQ]
  · have hkmem : k ∈ F.filter (· ∉ Q) := Finset.mem_filter.mpr ⟨hkF, hkQ⟩
    simp only [hkF, hkQ, hkmem, ↓reduceIte, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
    rw [← mul_assoc, ← Real.rpow_add (omegaWeight_pos k), show s₂ + (s₁ - s₂) = s₁ by ring]
  · simp [hkF, hkQ]
  · have hnot : k ∉ F.filter (· ∉ Q) := fun h ↦ hkF (Finset.mem_filter.mp h).1
    simp [hkF, hkQ, hnot]

/-- Shift invariance of cubic/hyperbolic-cross trigonometric approximation errors:
`E_Q(A^{r+s}_θ)_{A^s_η} = E_Q(A^r_θ)_{A_η}` for any finite frequency set `Q`. -/
theorem eBestTrigApprox_wiener_shift_eq {d : ℕ} {r s : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η ((r + s) - s))
    (hEmb0 : HasWeightedEmbedding θ η (r - 0)) (Q : Finset (Fin d → ℤ)) :
    eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη) (Q : Set (Fin d → ℤ)) =
      eBestTrigApprox (embedSpace d hθ hη hEmb0) (trigToWiener d 0 hη) (Q : Set (Fin d → ℤ)) := by
  rw [eLpNorm_wiener_tail_eq hθ hη hEmb Q, eLpNorm_wiener_tail_eq hθ hη hEmb0 Q]
  exact le_antisymm (tail_shift_le (r + s) r s 0 hθ hη (by ring) Q)
    (tail_shift_le r (r + s) 0 s hθ hη (by ring) Q)

theorem eLpNorm_tail_le_of_le {d : ℕ} {r : ℝ} {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η)
    (hθη : θ ≤ η) (Q : Finset (Fin d → ℤ)) (f : WeightedWienerSpace d r θ) (hf : ‖f‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hQ : ∀ k : Fin d → ℤ, k ∉ Q → omegaWeight k ^ (-r) ≤ B) :
    eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ Q then 0 else ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖)
      η Measure.count ≤ ENNReal.ofReal B := by
  let u : (Fin d → ℤ) → ℝ := fun k ↦ if k ∈ Q then 0 else ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by dsimp [u]; split_ifs <;> positivity
  have hle_θ : eLpNorm u θ Measure.count ≤ ENNReal.ofReal B := by
    have hpt : ∀ k : Fin d → ℤ,
        ‖u k‖ ≤ ‖B * (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖)‖ := fun k ↦ by
      dsimp [u]; split_ifs with hk
      · rw [abs_zero]; exact abs_nonneg _
      · rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg
          (mul_nonneg hB (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)))]
        calc ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖
            = omegaWeight k ^ (-r) *
                (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) := by
              rw [← mul_assoc, ← Real.rpow_add (omegaWeight_pos k), neg_add_cancel,
                Real.rpow_zero, one_mul]
          _ ≤ B * _ := mul_le_mul_of_nonneg_right (hQ k hk)
                (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _))
    refine (eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable hpt).trans ?_
    have hmul := eLpNorm_const_smul B (fun k : Fin d → ℤ ↦
      omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) θ Measure.count
    simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hB] at hmul
    change eLpNorm (B • fun k : Fin d → ℤ ↦
        omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) θ Measure.count ≤
        ENNReal.ofReal B
    rw [hmul, ← wienerWeightedENorm_def,
      ← WeightedWienerSpace.ofReal_norm_eq, ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hB hf)
  rcases eq_or_ne θ ⊤ with rfl | hθtop
  · rcases top_le_iff.mp hθη with rfl; exact hle_θ
  · have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
    have hpt_le : ∀ k : Fin d → ℤ, ‖u k‖ₑ ≤ ENNReal.ofReal B := fun k ↦ by
      have h1 : ‖u k‖ₑ ≤ eLpNorm u θ Measure.count := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hθ.ne' hθtop
          (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
        refine le_trans ?_ (ENNReal.rpow_le_rpow (le_tsum _ k) (one_div_nonneg.mpr hθt.le))
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hθt.ne', ENNReal.rpow_one]
      exact h1.trans hle_θ
    rcases eq_or_ne η ⊤ with rfl | hηtop
    · rw [eLpNorm_exponent_top, eLpNormEssSup_count]
      · exact iSup_le hpt_le
      · exact (measurable_of_countable _).aestronglyMeasurable
    · rcases eq_or_lt_of_le hB with rfl | hBpos
      · rw [ENNReal.ofReal_zero] at hpt_le ⊢
        have hu0 : u = 0 := funext fun k ↦ by
          have hle0 := le_antisymm (hpt_le k) bot_le
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_nn k), ENNReal.ofReal_eq_zero] at hle0
          exact le_antisymm hle0 (hu_nn k)
        change eLpNorm u η Measure.count ≤ 0
        rw [hu0, eLpNorm_zero]
      · have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
        have hθn : θ.toReal ≤ η.toReal := ENNReal.toReal_mono hηtop hθη
        have huk_le : ∀ k, u k ≤ B := fun k ↦ by
          have := hpt_le k
          rwa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_nn k),
            ENNReal.ofReal_le_ofReal_iff hBpos.le] at this
        have hsum_θ : Summable (fun k ↦ (u k / B) ^ θ.toReal) := by
          have hlt := hle_θ.trans_lt ENNReal.ofReal_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hθ.ne' hθtop
            (measurable_of_countable _).aestronglyMeasurable, lintegral_count] at hlt
          have hne : (∑' k, ‖u k‖ₑ ^ θ.toReal) ≠ ⊤ := fun htop ↦ by
            rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hθt)] at hlt; exact lt_irrefl _ hlt
          have hs := (ENNReal.summable_toReal hne).congr fun k ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_nn k),
              ENNReal.ofReal_rpow_of_nonneg (hu_nn k) hθt.le, ENNReal.toReal_ofReal (by positivity)]
          exact (hs.mul_right (B⁻¹ ^ θ.toReal)).congr fun k ↦ by
            rw [div_eq_mul_inv, Real.mul_rpow (hu_nn k) (inv_nonneg.mpr hBpos.le)]
        have hts_θ : ∑' k, (u k / B) ^ θ.toReal ≤ 1 := by
          have h1 : eLpNorm (B⁻¹ • u) θ Measure.count ≤ 1 := by
            have hmul := eLpNorm_const_smul B⁻¹ u θ Measure.count
            rw [hmul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hBpos.le)]
            calc ENNReal.ofReal B⁻¹ * eLpNorm u θ Measure.count
                ≤ ENNReal.ofReal B⁻¹ * ENNReal.ofReal B :=
                  mul_le_mul_of_nonneg_left hle_θ (zero_le : (0 : ℝ≥0∞) ≤ _)
              _ = 1 := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hBpos.le),
                  inv_mul_cancel₀ hBpos.ne', ENNReal.ofReal_one]
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hθ.ne' hθtop
            (measurable_of_countable _).aestronglyMeasurable, lintegral_count] at h1
          have hr1 : ∑' k, ‖B⁻¹ * u k‖ₑ ^ θ.toReal ≤ 1 := by
            have := ENNReal.rpow_le_rpow h1 hθt.le
            rwa [← ENNReal.rpow_mul, one_div_mul_cancel hθt.ne', ENNReal.rpow_one,
              ENNReal.one_rpow] at this
          rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_θ]
          refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hr1
          rw [div_eq_mul_inv, mul_comm, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hBpos.le) (hu_nn k)),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hθt.le]
        have hpt_pow : ∀ k, (u k / B) ^ η.toReal ≤ (u k / B) ^ θ.toReal := fun k ↦ by
          rcases eq_or_lt_of_le (hu_nn k) with hk0 | hkpos
          · simp [← hk0, Real.zero_rpow hηt.ne', Real.zero_rpow hθt.ne']
          · exact Real.rpow_le_rpow_of_exponent_ge (div_pos hkpos hBpos)
              ((div_le_one hBpos).mpr (huk_le k)) hθn
        have hsum_η : Summable (fun k ↦ (u k / B) ^ η.toReal) :=
          hsum_θ.of_nonneg_of_le (fun _ ↦ by positivity) hpt_pow
        have hts_η : ∑' k, (u k / B) ^ η.toReal ≤ 1 :=
          (hsum_η.tsum_le_tsum hpt_pow hsum_θ).trans hts_θ
        have hdiv : eLpNorm (fun k ↦ B⁻¹ * u k) η Measure.count ≤ 1 := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hη.ne' hηtop
            (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
          have hle1 : ∑' k, ‖B⁻¹ * u k‖ₑ ^ η.toReal ≤ 1 := by
            have hts1 : ENNReal.ofReal (∑' k, (u k / B) ^ η.toReal) ≤ 1 :=
              (ENNReal.ofReal_le_ofReal hts_η).trans_eq ENNReal.ofReal_one
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_η] at hts1
            refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hts1
            rw [Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hBpos.le) (hu_nn k)),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hηt.le,
              mul_comm B⁻¹, ← div_eq_mul_inv]
          exact (ENNReal.rpow_le_rpow hle1 (one_div_nonneg.mpr hηt.le)).trans_eq
            (ENNReal.one_rpow _)
        have hmul := eLpNorm_const_smul B (fun k ↦ B⁻¹ * u k) η Measure.count
        have hu_eq : u = B • (fun k ↦ B⁻¹ * u k) := funext fun k ↦ by
          simp [smul_eq_mul, mul_inv_cancel_left₀ hBpos.ne']
        change eLpNorm u η Measure.count ≤ ENNReal.ofReal B
        rw [hu_eq, hmul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hBpos.le]
        exact (mul_le_mul_of_nonneg_left hdiv (zero_le : (0 : ℝ≥0∞) ≤ _)).trans_eq (mul_one _)

theorem eLpNorm_tail_holder_finset {d : ℕ} {r : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hηθ : η < θ) (hr : 0 < r)
    (f : WeightedWienerSpace d r θ) (hf : ‖f‖ ≤ 1) (F : Finset (Fin d → ℤ)) :
    let α : ℝ := 1 / η.toReal - PaperLib.NormedSpace.invExponent θ
    eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ F then ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ else 0)
      η Measure.count ≤ ENNReal.ofReal ((∑ k ∈ F, omegaWeight k ^ (-r / α)) ^ α) := by
  have hηtop : η ≠ ⊤ := hηθ.ne_top
  have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
  set α : ℝ := 1 / η.toReal - PaperLib.NormedSpace.invExponent θ
  have hα : 0 < α := by
    rw [sub_pos]
    rcases eq_or_ne θ ⊤ with rfl | hθtop
    · rw [PaperLib.NormedSpace.invExponent_top]; positivity
    · rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]
      exact one_div_lt_one_div_of_lt hηt (ENNReal.toReal_strict_mono hθtop hηθ)
  have hsum_eq :
      (eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ F then ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ else 0)
        η Measure.count) =
      ENNReal.ofReal ((∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal) ^
        (1 / η.toReal)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hη.ne' hηtop
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
      tsum_eq_sum (s := F) fun k hk ↦ by simp [hk, ENNReal.zero_rpow_of_pos hηt]]
    have hfin : ∑ k ∈ F, ‖if k ∈ F then ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ else 0‖ₑ ^
        η.toReal =
        ENNReal.ofReal (∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (norm_nonneg _), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hηt.le]
    rw [hfin, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
  rw [hsum_eq]; refine ENNReal.ofReal_le_ofReal ?_
  have hterm : ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal ≤
      (∑ k ∈ F, omegaWeight k ^ (-r / α)) ^ (η.toReal * α) := by
    rcases eq_or_ne θ ⊤ with rfl | hθtop
    · have hα_eq : α = 1 / η.toReal := by simp [α, PaperLib.NormedSpace.invExponent_top]
      rw [show η.toReal * α = 1 by rw [hα_eq, mul_one_div_cancel hηt.ne'], Real.rpow_one]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hle1 : omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ≤ 1 := by
        have hnn : 0 ≤ omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ :=
          mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)
        calc omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖
            = (ENNReal.ofReal (omegaWeight k ^ r *
                ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖)).toReal :=
              (ENNReal.toReal_ofReal hnn).symm
          _ ≤ (wienerWeightedENorm r ∞ f.toLpOne).toReal :=
              ENNReal.toReal_mono f.finite (by
                rw [wienerWeightedENorm_top]
                exact le_iSup (fun m : Fin d → ℤ ↦ ENNReal.ofReal
                  (omegaWeight m ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne m‖)) k)
          _ = ‖f‖ := (WeightedWienerSpace.norm_def f).symm
          _ ≤ 1 := hf
      have hle_om : ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ≤ omegaWeight k ^ (-r) := by
        calc ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖
            = omegaWeight k ^ (-r) * (omegaWeight k ^ r *
                ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) := by
              rw [← mul_assoc, ← Real.rpow_add (omegaWeight_pos k), neg_add_cancel,
                Real.rpow_zero, one_mul]
          _ ≤ omegaWeight k ^ (-r) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg (omegaWeight_nonneg k) _)
          _ = omegaWeight k ^ (-r) := mul_one _
      calc ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal
          ≤ (omegaWeight k ^ (-r)) ^ η.toReal := Real.rpow_le_rpow (norm_nonneg _) hle_om hηt.le
        _ = omegaWeight k ^ (-r / α) := by
            rw [← Real.rpow_mul (omegaWeight_nonneg k), hα_eq]
            congr 1; field_simp [hηt.ne']
    · have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
      have hηθt : η.toReal < θ.toReal := ENNReal.toReal_strict_mono hθtop hηθ
      set p₁ : ℝ := θ.toReal / (θ.toReal - η.toReal)
      set p₂ : ℝ := θ.toReal / η.toReal
      have hp_conj : p₁.HolderConjugate p₂ :=
        Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div (sub_pos.mpr hηθt)]; linarith,
          by simp only [p₁, p₂]; field_simp; ring⟩
      have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg F
        (f := fun k ↦ omegaWeight k ^ (-r * η.toReal))
        (g := fun k ↦ (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ η.toReal)
        hp_conj
        (fun k _ ↦ Real.rpow_nonneg (omegaWeight_nonneg k) _)
        (fun k _ ↦ Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)
          (norm_nonneg (UnitAddTorus.mFourierCoeff f.toLpOne k))) η.toReal)
      have h_lhs : ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal =
          ∑ k ∈ F, omegaWeight k ^ (-r * η.toReal) *
            (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ η.toReal :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Real.mul_rpow (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _),
            ← mul_assoc, ← Real.rpow_mul (omegaWeight_nonneg k),
            ← Real.rpow_add (omegaWeight_pos k)]
          simp
      have h_rhs1 : (∑ k ∈ F, (omegaWeight k ^ (-r * η.toReal)) ^ p₁) ^ (1 / p₁) =
          (∑ k ∈ F, omegaWeight k ^ (-r / α)) ^ (η.toReal * α) := by
        have hηα : 1 / p₁ = η.toReal * α := by
          simp only [p₁, α, PaperLib.NormedSpace.invExponent_of_ne_top hθtop]; field_simp
        have hexp : ∀ k : Fin d → ℤ, (omegaWeight k ^ (-r * η.toReal)) ^ p₁ =
            omegaWeight k ^ (-r / α) := fun k ↦ by
          rw [← Real.rpow_mul (omegaWeight_nonneg k)]
          congr 1; simp only [p₁, α, PaperLib.NormedSpace.invExponent_of_ne_top hθtop]; field_simp
        simp_rw [hexp, hηα]
      have h_rhs2 : (∑ k ∈ F, ((omegaWeight k ^ r *
          ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ η.toReal) ^ p₂) ^ (1 / p₂) ≤ 1 := by
        have hterm_nn : ∀ k : Fin d → ℤ,
            0 ≤ omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ := fun k ↦
          mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)
        have hexp : ∀ k : Fin d → ℤ,
            ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ η.toReal) ^ p₂ =
              (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ θ.toReal :=
            fun k ↦ by
          rw [← Real.rpow_mul (hterm_nn k), show η.toReal * p₂ = θ.toReal by
            simp only [p₂]; field_simp]
        simp_rw [hexp]
        have hsum_f : Summable (fun k : Fin d → ℤ ↦
            (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ θ.toReal) := by
          have hfin := f.finite
          rw [wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop] at hfin
          have hne_top : ∑' k : Fin d → ℤ, ENNReal.ofReal
              ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ θ.toReal) ≠ ⊤ :=
            fun htop ↦ hfin (by rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hθt)])
          exact (ENNReal.summable_toReal hne_top).congr fun k ↦
            ENNReal.toReal_ofReal (Real.rpow_nonneg (hterm_nn k) _)
        have hts_nn : 0 ≤ ∑' k : Fin d → ℤ,
            (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ θ.toReal :=
          tsum_nonneg fun k ↦ Real.rpow_nonneg (hterm_nn k) _
        have hsum_le : ∑ k ∈ F, (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^
            θ.toReal ≤ ‖f‖ ^ θ.toReal := by
          rw [WeightedWienerSpace.norm_def, wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop,
            ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (hterm_nn k) _) hsum_f,
            ENNReal.ofReal_rpow_of_nonneg hts_nn (one_div_nonneg.mpr hθt.le),
            ENNReal.toReal_ofReal (Real.rpow_nonneg hts_nn _), ← Real.rpow_mul hts_nn,
            one_div_mul_cancel hθt.ne', Real.rpow_one]
          exact hsum_f.sum_le_tsum F (fun k _ ↦ Real.rpow_nonneg (hterm_nn k) _)
        have hf_nn : 0 ≤ ‖f‖ := by rw [WeightedWienerSpace.norm_def]; exact ENNReal.toReal_nonneg
        calc (∑ k ∈ F, (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^
              θ.toReal) ^ (1 / p₂)
            ≤ (‖f‖ ^ θ.toReal) ^ (1 / p₂) := Real.rpow_le_rpow
                (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hterm_nn k) _) hsum_le
                (one_div_nonneg.mpr (div_pos hθt hηt).le)
          _ = ‖f‖ ^ η.toReal := by
              rw [← Real.rpow_mul hf_nn, show θ.toReal * (1 / p₂) = η.toReal by
                simp only [p₂]; field_simp]
          _ ≤ 1 ^ η.toReal := Real.rpow_le_rpow hf_nn hf hηt.le
          _ = 1 := Real.one_rpow _
      rw [h_lhs]
      exact (hhold.trans (mul_le_of_le_one_right (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦
        Real.rpow_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) _) _)
        h_rhs2)).trans_eq h_rhs1
  have hF_nn : 0 ≤ ∑ k ∈ F, omegaWeight k ^ (-r / α) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (omegaWeight_nonneg _) _
  calc (∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal) ^ (1 / η.toReal)
      ≤ ((∑ k ∈ F, omegaWeight k ^ (-r / α)) ^ (η.toReal * α)) ^ (1 / η.toReal) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hterm (by positivity)
    _ = (∑ k ∈ F, omegaWeight k ^ (-r / α)) ^ α := by
        rw [← Real.rpow_mul hF_nn, show η.toReal * α * (1 / η.toReal) = α by field_simp]

/-- Canonical normalized unit-ball fooling trigonometric polynomial supported on `S ⊂ ℤ^d`. -/
def foolingFn (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ) (S : Finset (Fin d → ℤ)) :
    WeightedWienerSpace d r θ :=
  trigToWiener d r hθ (∑ k ∈ S, Finsupp.single k
    (((omegaWeight k ^ (-r) * (S.card : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ) : ℝ) : ℂ)))

theorem foolingFn_coeff {d : ℕ} (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (foolingFn d r hθ S).toLpOne k =
      if k ∈ S then ((omegaWeight k ^ (-r) *
        (S.card : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ) : ℝ) : ℂ) else 0 := by
  rw [foolingFn, trigToWiener_toLpOne,
    WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
    mFourierCoeff_trigToCont, finset_sum_single_apply]

theorem norm_foolingFn_le {d : ℕ} (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    {S : Finset (Fin d → ℤ)} (hS : S.Nonempty) : ‖foolingFn d r hθ S‖ ≤ 1 := by
  rw [WeightedWienerSpace.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [wienerWeightedENorm_def, ENNReal.ofReal_one]
  have hfun : (fun k : Fin d → ℤ ↦
      omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff (foolingFn d r hθ S).toLpOne k‖) =
      fun k ↦ if k ∈ S then (S.card : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ) else 0 :=
        funext fun k ↦ by
    rw [foolingFn_coeff]
    split_ifs with hk
    · rw [Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)), ← mul_assoc, ← Real.rpow_add (omegaWeight_pos k),
        add_neg_cancel, Real.rpow_zero, one_mul]
    · simp
  rw [hfun]
  rcases eq_or_ne θ ⊤ with rfl | hθtop
  · rw [eLpNorm_exponent_top, eLpNormEssSup_count]
    · exact iSup_le fun k ↦ by split_ifs <;> simp [PaperLib.NormedSpace.invExponent_top]
    · exact (measurable_of_countable _).aestronglyMeasurable
  · have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
    have hScard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hθ.ne' hθtop
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
      tsum_eq_sum (s := S) fun k hk ↦ by simp [hk, ENNReal.zero_rpow_of_pos hθt]]
    have hsum1 : ∑ k ∈ S,
      ‖if k ∈ S then (S.card : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ) else 0‖ₑ ^
        θ.toReal = 1 := by
      have hterm : ∀ k ∈ S,
        ‖if k ∈ S then (S.card : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ) else 0‖ₑ ^
          θ.toReal = ENNReal.ofReal ((S.card : ℝ) ^ (-1 : ℝ)) := fun k hk ↦ by
        simp only [hk, ↓reduceIte, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hθt.le,
          ← Real.rpow_mul (Nat.cast_nonneg _), PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
          neg_mul, one_div_mul_cancel hθt.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        Real.rpow_neg_one, mul_inv_cancel₀ hScard.ne', ENNReal.ofReal_one]
    rw [hsum1, ENNReal.one_rpow]

theorem eLpNorm_foolingFn_ge {d : ℕ} {r : ℝ} (hr : 0 ≤ r) {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hηtop : η ≠ ⊤) {S Q : Finset (Fin d → ℤ)} (hS : S.Nonempty)
    (hdisj : Disjoint S Q) {B : ℝ} (hB : 0 < B) (hω : ∀ k ∈ S, omegaWeight k ≤ B) :
    ENNReal.ofReal (B ^ (-r) * (S.card : ℝ) ^ (1 / η.toReal - PaperLib.NormedSpace.invExponent θ)) ≤
      eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ Q then 0 else
        omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff (foolingFn d r hθ S).toLpOne k‖)
        η Measure.count := by
  have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
  have hScard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hterm : ∀ k ∈ S,
      (B ^ (-r) * (S.card : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ)) ^ η.toReal ≤
        ‖if k ∈ Q then 0 else omegaWeight k ^ (0 : ℝ) *
          ‖UnitAddTorus.mFourierCoeff (foolingFn d r hθ S).toLpOne k‖‖ ^ η.toReal := fun k hk ↦ by
    have hkQ : k ∉ Q := Finset.disjoint_left.mp hdisj hk
    simp only [hkQ, ↓reduceIte, Real.rpow_zero, one_mul, foolingFn_coeff, hk, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (omegaWeight_pos k) (hω k hk) (by linarith))
        (by positivity)) hηt.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hη.ne' hηtop
    (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
  have hS_sum :
      (S.card : ℝ) * (B ^ (-r) * (S.card : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ)) ^ η.toReal ≤
      ∑ k ∈ S, ‖if k ∈ Q then 0 else omegaWeight k ^ (0 : ℝ) *
        ‖UnitAddTorus.mFourierCoeff (foolingFn d r hθ S).toLpOne k‖‖ ^ η.toReal :=
    (by rw [Finset.sum_const, nsmul_eq_mul] : (S.card : ℝ) * _ = ∑ _k ∈ S, _).trans_le
      (Finset.sum_le_sum hterm)
  have hle_sum : ENNReal.ofReal ((S.card : ℝ) *
      (B ^ (-r) * (S.card : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ)) ^ η.toReal) ≤
      ∑' k : Fin d → ℤ, ‖if k ∈ Q then 0 else omegaWeight k ^ (0 : ℝ) *
        ‖UnitAddTorus.mFourierCoeff (foolingFn d r hθ S).toLpOne k‖‖ₑ ^ η.toReal := by
    refine (ENNReal.ofReal_le_ofReal hS_sum).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    exact (Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity), Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (by split_ifs <;> positivity),
        ENNReal.ofReal_rpow_of_nonneg (by split_ifs <;> positivity) hηt.le]).le.trans
      (CompleteLattice.summable.sum_le_tsum S (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)))
  have hrpow := ENNReal.rpow_le_rpow hle_sum (one_div_nonneg.mpr hηt.le)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hrpow
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hrpow
  rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hηt.ne', Real.rpow_one, mul_left_comm,
    ← Real.rpow_add hScard, sub_eq_add_neg]

private theorem sum_nat_rpow_neg_le {p : ℝ} (hp : 1 < p) (M : ℕ) (hM : 1 ≤ M) :
    Summable (fun n : ℕ ↦ ((n + M + 1 : ℕ) : ℝ) ^ (-p)) ∧
      ∑' n : ℕ, ((n + M + 1 : ℕ) : ℝ) ^ (-p) ≤ (M : ℝ) ^ (1 - p) / (p - 1) := by
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hp1 : 1 - p ≠ 0 := sub_ne_zero.mpr (by linarith)
  have hstep : ∀ n : ℕ, ((n + M + 1 : ℕ) : ℝ) ^ (-p) ≤
      (((n + M : ℕ) : ℝ) ^ (1 - p) - ((n + 1 + M : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
    intro n
    set a : ℝ := ((n + M : ℕ) : ℝ)
    have ha : 1 ≤ a := Nat.one_le_cast.mpr (by omega)
    have ha1 : a + 1 = ((n + 1 + M : ℕ) : ℝ) := by dsimp [a]; push_cast; ring
    have hdiff : ∀ x ∈ Set.Icc a (a + 1),
        HasDerivAt (fun t : ℝ ↦ t ^ (1 - p) / (1 - p)) (x ^ (-p)) x := fun x hx ↦ by
      have hx0 : x ≠ 0 := (lt_of_lt_of_le (by linarith) hx.1).ne'
      convert (Real.hasDerivAt_rpow_const (Or.inl hx0) (p := 1 - p)).div_const (1 - p) using 1
      rw [show (1 - p) - 1 = -p by ring, mul_div_cancel_left₀ _ hp1]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - p) / (1 - p))
      (fun t ↦ t ^ (-p)) (by linarith : a < a + 1)
      (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
    have hc_le : (a + 1) ^ (-p) ≤ c ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by dsimp [a] at hc; linarith [hc.1]) hc.2.le (by linarith)
    have heq : (a ^ (1 - p) - (a + 1) ^ (1 - p)) / (p - 1) =
        ((a + 1) ^ (1 - p) / (1 - p) - a ^ (1 - p) / (1 - p)) / ((a + 1) - a) := by
      have hp_eq : 1 - p = -(p - 1) := by ring
      rw [add_sub_cancel_left, div_one, hp_eq]; field_simp [hp0]; ring
    rw [show n + M + 1 = n + 1 + M by omega, ← ha1, heq]; exact hc_le.trans hslope.le
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + M + 1 : ℕ) : ℝ) ^ (-p) ≤
      (M : ℝ) ^ (1 - p) / (p - 1) := fun N ↦ by
    calc ∑ n ∈ Finset.range N, ((n + M + 1 : ℕ) : ℝ) ^ (-p)
        ≤ ∑ n ∈ Finset.range N,
            ((((n + M : ℕ) : ℝ) ^ (1 - p) - ((n + 1 + M : ℕ) : ℝ) ^ (1 - p)) / (p - 1)) :=
          Finset.sum_le_sum fun n _ ↦ hstep n
      _ = (((M : ℝ) ^ (1 - p) - ((N + M : ℕ) : ℝ) ^ (1 - p)) / (p - 1)) := by
          rw [← Finset.sum_div, Finset.sum_range_sub' (fun k ↦ ((k + M : ℕ) : ℝ) ^ (1 - p)) N]
          simp
      _ ≤ (M : ℝ) ^ (1 - p) / (p - 1) :=
          div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (sub_pos.mpr hp).le
  exact ⟨summable_of_sum_range_le (fun _ ↦ by positivity) hpart,
    Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hpart⟩

private theorem sum_omegaWeight_cube_compl_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (F : Finset (Fin d → ℤ)),
      Disjoint F (PaperLib.UnitAddTorus.cubeFinset d M) →
      ∑ k ∈ F, omegaWeight k ^ (-p) ≤ C * (M : ℝ) ^ (1 - p) := by
  have hsum_all : Summable (fun k : Fin d → ℤ ↦ omegaWeight k ^ (-p)) :=
    summable_omegaWeight_rpow_neg hp
  have hsum_d1 : Summable (fun k : Fin (d - 1) → ℤ ↦ omegaWeight k ^ (-p)) :=
    summable_omegaWeight_rpow_neg hp
  set C : ℝ := 2 * (d : ℝ) * (∑' k' : Fin (d - 1) → ℤ, omegaWeight k' ^ (-p)) / (p - 1)
  have hC : 0 < C := by
    have htsum_pos : 0 < ∑' k' : Fin (d - 1) → ℤ, omegaWeight k' ^ (-p) :=
      lt_of_lt_of_le (by simp [omegaWeight_zero])
        (hsum_d1.le_tsum 0 (fun _ _ ↦ Real.rpow_nonneg (omegaWeight_nonneg _) _))
    positivity
  refine ⟨C, hC, fun M hM F hF ↦ ?_⟩
  have hF_le : ∑ k ∈ F, omegaWeight k ^ (-p) ≤
      ∑ i : Fin d, ∑ k ∈ F.filter (fun k ↦ M + 1 ≤ (k i).natAbs), omegaWeight k ^ (-p) := by
    calc ∑ k ∈ F, omegaWeight k ^ (-p)
        ≤ ∑ k ∈ F, ∑ i : Fin d, (if M + 1 ≤ (k i).natAbs then omegaWeight k ^ (-p) else 0) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hnot := Finset.disjoint_left.mp hF hk
          rw [PaperLib.UnitAddTorus.mem_cubeFinset, not_forall] at hnot
          obtain ⟨i, hi⟩ := hnot
          exact le_trans (by rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)])
            (Finset.single_le_sum (fun j _ ↦ by
              split_ifs <;> [exact Real.rpow_nonneg (omegaWeight_nonneg _) _; exact le_rfl])
              (Finset.mem_univ i))
      _ = _ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
  refine hF_le.trans ?_
  have hcoord : ∀ i : Fin d,
      ∑ k ∈ F.filter (fun k ↦ M + 1 ≤ (k i).natAbs), omegaWeight k ^ (-p) ≤
        (2 * (M : ℝ) ^ (1 - p) / (p - 1)) * ∑' k' : Fin (d - 1) → ℤ, omegaWeight k' ^ (-p) := by
    intro i
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' hd
    subst hd'
    have heq_f : ∀ k : Fin (d' + 1) → ℤ, omegaWeight k ^ (-p) =
        (|(k i : ℝ)| + 1) ^ (-p) * omegaWeight (Fin.removeNth i k) ^ (-p) := fun k ↦ by
      rw [omegaWeight_def, Fin.prod_univ_succAbove (fun j ↦ |(k j : ℝ)| + 1) i,
        Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity),
        omegaWeight_def]
      rfl
    let e : (Fin (d' + 1) → ℤ) ≃ ℤ × (Fin d' → ℤ) :=
      (Fin.insertNthEquiv (fun _ : Fin (d' + 1) ↦ ℤ) i).symm
    have hpos_summ : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) := by
      rw [← summable_nat_add_iff (k := 1)]
      exact (sum_nat_rpow_neg_le hp 1 le_rfl).1.congr fun n ↦ by
        congr 1; push_cast; ring
    have hs_nat := sum_nat_rpow_neg_le hp M hM
    have htail_eq : ∀ K : ℕ, (∑' n : ℕ, if K ≤ n then ((n : ℝ) + 1) ^ (-p) else 0) =
        ∑' n : ℕ, ((n + K + 1 : ℕ) : ℝ) ^ (-p) := fun K ↦ by
      let g : ℕ → ℝ := fun n ↦ if K ≤ n then ((n : ℝ) + 1) ^ (-p) else 0
      have hg_s : Summable g :=
        hpos_summ.of_nonneg_of_le (fun _ ↦ by dsimp [g]; split_ifs <;> positivity)
        (fun n ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; positivity])
      have hadd := hg_s.sum_add_tsum_nat_add K
      have h0 : ∑ n ∈ Finset.range K, g n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          dsimp [g]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [Finset.mem_range] at hn; omega)
      rw [h0, zero_add] at hadd
      rw [← hadd]; exact tsum_congr fun n ↦ by
        dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; congr 1; push_cast; ring
    have hs1 : Summable (fun l : ℤ ↦ if M + 1 ≤ l.natAbs then (|(l : ℝ)| + 1) ^ (-p) else 0) :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨hpos_summ.of_nonneg_of_le (fun _ ↦ by
            split_ifs <;> [exact Real.rpow_nonneg (by positivity) _; exact le_rfl]) fun n ↦ by
            split_ifs
            · exact le_of_eq (by congr 1; push_cast; rw [abs_of_nonneg (Nat.cast_nonneg n)])
            · exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) _,
          hpos_summ.of_nonneg_of_le (fun _ ↦ by
              split_ifs <;> [exact Real.rpow_nonneg (by positivity) _; exact le_rfl]) fun n ↦ by
              split_ifs
              · exact le_of_eq (by
                  rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)])
              · exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) _⟩
    have hsumm_prod : Summable (fun x : ℤ × (Fin d' → ℤ) ↦
        (if M + 1 ≤ x.1.natAbs then (|(x.1 : ℝ)| + 1) ^ (-p) else 0) *
          omegaWeight x.2 ^ (-p)) :=
      (hsum_all.comp_injective e.symm.injective).of_nonneg_of_le
        (fun _ ↦ mul_nonneg (by
          split_ifs <;> [exact Real.rpow_nonneg (by positivity) _; exact le_rfl])
          (Real.rpow_nonneg (omegaWeight_nonneg _) _)) fun x ↦ by
          have hwx : omegaWeight (e.symm x) ^ (-p) =
              (|(x.1 : ℝ)| + 1) ^ (-p) * omegaWeight x.2 ^ (-p) := by
            have h1 := heq_f (e.symm x)
            simpa [e, Fin.insertNthEquiv] using h1
          rw [Function.comp_apply, hwx]
          split_ifs
          · exact le_rfl
          · rw [zero_mul]
            exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg (omegaWeight_nonneg _) _)
    have hpi : ∑ k ∈ F.filter (fun k ↦ M + 1 ≤ (k i).natAbs), omegaWeight k ^ (-p) ≤
        (∑' l : ℤ, if M + 1 ≤ l.natAbs then (|(l : ℝ)| + 1) ^ (-p) else 0) *
          (∑' k' : Fin d' → ℤ, omegaWeight k' ^ (-p)) := by
      have hle_fin : ∑ k ∈ F.filter (fun k ↦ M + 1 ≤ (k i).natAbs), omegaWeight k ^ (-p) =
          ∑ k ∈ F.filter (fun k ↦ M + 1 ≤ (k i).natAbs),
            (if M + 1 ≤ (e k).1.natAbs then (|((e k).1 : ℝ)| + 1) ^ (-p) else 0) *
              omegaWeight (e k).2 ^ (-p) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hki := (Finset.mem_filter.mp hk).2
          have hki' : M + 1 ≤ (e k).1.natAbs := by simpa [e, Fin.insertNthEquiv] using hki
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hki' h]
          simpa [e, Fin.insertNthEquiv] using heq_f k
      rw [hle_fin, ← Finset.sum_image (f := fun x : ℤ × (Fin d' → ℤ) ↦
        (if M + 1 ≤ x.1.natAbs then (|(x.1 : ℝ)| + 1) ^ (-p) else 0) * omegaWeight x.2 ^ (-p))
        (fun a _ b _ hab ↦ e.injective hab)]
      exact (hsumm_prod.sum_le_tsum _ (fun _ _ ↦ mul_nonneg (by
          split_ifs <;> [exact Real.rpow_nonneg (by positivity) _; exact le_rfl])
          (Real.rpow_nonneg (omegaWeight_nonneg _) _))).trans_eq
        (hs1.tsum_mul_tsum hsum_d1 hsumm_prod).symm
    have h1d : ∑' l : ℤ, (if M + 1 ≤ l.natAbs then (|(l : ℝ)| + 1) ^ (-p) else 0) ≤
        2 * (M : ℝ) ^ (1 - p) / (p - 1) := by
      let f1d : ℤ → ℝ := fun l ↦ if M + 1 ≤ l.natAbs then (|(l : ℝ)| + 1) ^ (-p) else 0
      have hf1d_even : f1d.Even := fun l ↦ by
        simp [f1d, Int.natAbs_neg, Int.cast_neg, abs_neg]
      have h0 : f1d 0 = 0 := by simp [f1d]
      change ∑' l : ℤ, f1d l ≤ _
      rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hf1d_even hs1, h0, zero_add,
        two_nsmul, ← two_mul, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f1d (n : ℤ))]
      have hp_le : (∑' n : ℕ, f1d ((n + 1 : ℕ) : ℤ)) ≤ (M : ℝ) ^ (1 - p) / (p - 1) := by
        have heq_p : (fun n : ℕ ↦ f1d ((n + 1 : ℕ) : ℤ)) =
            fun n ↦ if M ≤ n then ((n : ℝ) + 1 + 1) ^ (-p) else 0 := funext fun n ↦ by
          dsimp [f1d]
          simp only [Int.cast_natCast, Int.cast_add, Int.cast_one]
          have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
          rw [abs_of_nonneg hnn]
          split_ifs with h1 h2
          · ring_nf
          · omega
          · omega
          · rfl
        rw [heq_p]
        refine (Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_).trans ((htail_eq M).symm ▸ hs_nat.2)
        · split_ifs
          · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
          · rfl
        · exact (hpos_summ.comp_injective Nat.succ_injective).of_nonneg_of_le
            (fun _ ↦ by split_ifs <;> [exact Real.rpow_nonneg (by positivity) _; exact le_rfl])
            fun n ↦ by
              split_ifs
              · dsimp [Function.comp]; push_cast; exact le_rfl
              · exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((Nat.succ n : ℕ) : ℝ) + 1) _
        · exact hpos_summ.of_nonneg_of_le
            (fun _ ↦ by split_ifs <;> [exact Real.rpow_nonneg (by positivity) _; exact le_rfl])
            fun n ↦ by
              split_ifs
              · exact le_rfl
              · exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) _
      calc 2 * ∑' n : ℕ, f1d ↑(n + 1) ≤ 2 * ((M : ℝ) ^ (1 - p) / (p - 1)) :=
            mul_le_mul_of_nonneg_left hp_le zero_le_two
        _ = 2 * (M : ℝ) ^ (1 - p) / (p - 1) := by ring
    exact hpi.trans (mul_le_mul_of_nonneg_right h1d
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (omegaWeight_nonneg _) _))
  calc ∑ i : Fin d, ∑ k ∈ F.filter (fun k ↦ M + 1 ≤ (k i).natAbs), omegaWeight k ^ (-p)
      ≤ ∑ _i : Fin d, (2 * (M : ℝ) ^ (1 - p) / (p - 1)) *
          ∑' k' : Fin (d - 1) → ℤ, omegaWeight k' ^ (-p) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = C * (M : ℝ) ^ (1 - p) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; simp only [C]; ring

/-- **Theorem `thm:E_M`**: cubic trigonometric error `E_{[-M, M]^d}(A^{r+s}_θ)_{A^s_η}`
for `d ≥ 1`, `s ≥ 0`, and `r > (1/η - 1/θ)_+`. -/
theorem eBestTrigApprox_wiener_cube_asymp {d : ℕ} (hd : 1 ≤ d) {r s : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (_hs : 0 ≤ s)
    (hr : max 0 (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) < r) :
    let hEmb : HasWeightedEmbedding θ η ((r + s) - s) := by
      rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
      by_cases hle : θ ≤ η
      · exact Or.inl ⟨hle, le_trans (le_max_left _ _) hr.le⟩
      · exact Or.inr ⟨lt_of_not_ge hle, lt_of_le_of_lt (le_max_right _ _) hr⟩
    AsympEq
      (fun M ↦ (eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
        (PaperLib.UnitAddTorus.cubeFinset d M : Set (Fin d → ℤ))).toReal)
      (fun M ↦ if θ ≤ η then (M : ℝ) ^ (-r)
        else (M : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent η +
          PaperLib.NormedSpace.invExponent θ))) := by
  intro hEmb
  have hEmb0 : HasWeightedEmbedding θ η (r - 0) := by
    convert hEmb using 1; ring
  simp_rw [eBestTrigApprox_wiener_shift_eq hθ hη hEmb hEmb0, eLpNorm_wiener_tail_eq hθ hη hEmb0]
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  by_cases hθη : θ ≤ η
  · simp only [hθη, ↓reduceIte]
    rw [asympEq_iff]
    refine ⟨(asympLe_iff _ _).mpr ⟨1, one_pos, 1, fun M hM ↦ ?_⟩,
      (asympLe_iff _ _).mpr ⟨(3 : ℝ) ^ r, by positivity, 1, fun M hM ↦ ?_⟩⟩
    · rw [one_mul]; refine ENNReal.toReal_le_of_le_ofReal (by positivity) (iSup_le fun f ↦ ?_)
      simp_rw [Real.rpow_zero, one_mul]
      refine eLpNorm_tail_le_of_le hθ hη hθη (PaperLib.UnitAddTorus.cubeFinset d M) f.1 f.2
        (by positivity) fun k hk ↦ ?_
      rw [PaperLib.UnitAddTorus.mem_cubeFinset, not_forall] at hk; obtain ⟨i, hi⟩ := hk
      have hwk : (M : ℝ) ≤ omegaWeight k := by
        rw [omegaWeight_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hki : (M : ℝ) ≤ |(k i : ℝ)| + 1 := by
          have hz : (M + 1 : ℤ) ≤ |k i| := by
            rcases abs_cases (k i) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          have hr1 : (M + 1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast hz
          linarith
        have hprod1 : 1 ≤ ∏ j ∈ Finset.univ.erase i, (|(k j : ℝ)| + 1) :=
          Finset.prod_induction (fun j ↦ |(k j : ℝ)| + 1) (fun x : ℝ ↦ 1 ≤ x)
            (fun _ _ ha hb ↦ by nlinarith) le_rfl
            fun j _ ↦ by linarith [abs_nonneg (k j : ℝ)]
        exact le_trans hki (le_mul_of_one_le_right (by positivity) hprod1)
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hM) hwk (by linarith)
    · let k0 : Fin d → ℤ := fun i ↦ if i.1 = 0 then (M + 1 : ℤ) else 0
      have hk0_not : k0 ∉ PaperLib.UnitAddTorus.cubeFinset d M := fun h ↦ by
        have := (PaperLib.UnitAddTorus.mem_cubeFinset.mp h) ⟨0, hd⟩; simp [k0] at this
      have hwk0 : omegaWeight k0 = (M : ℝ) + 2 := by
        rw [omegaWeight_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d)),
          Finset.prod_eq_one (fun j hj ↦ by
            have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
            simp [k0, hj0]), mul_one]
        simp [k0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ M + 1)]; ring
      have hsup_ge : ENNReal.ofReal (omegaWeight k0 ^ (-r)) ≤
          ⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
            eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ PaperLib.UnitAddTorus.cubeFinset d M then 0 else
              omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖)
              η Measure.count := by
        let f0 : WeightedWienerSpace d r θ :=
          ((omegaWeight k0 ^ (-r) : ℝ) : ℂ) • trigToWiener d r hθ (Finsupp.single k0 1)
        have hf0_coeff (k : Fin d → ℤ) : UnitAddTorus.mFourierCoeff f0.toLpOne k =
            if k = k0 then ((omegaWeight k0 ^ (-r) : ℝ) : ℂ) else 0 := by
          dsimp only [f0]
          rw [WeightedWienerSpace.toLpOne_smul,
            WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_smul _ _),
            UnitAddTorus.mFourierCoeff_smul,
            trigToWiener_toLpOne,
            WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
            mFourierCoeff_trigToCont, Finsupp.single_apply]
          by_cases hk : k = k0
          · subst hk; simp
          · simp [hk, Ne.symm hk]
        have hf0_norm : ‖f0‖ ≤ 1 := by
          rw [WeightedWienerSpace.norm_def, wienerWeightedENorm_def]
          have hfun : (fun k : Fin d → ℤ ↦
              omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f0.toLpOne k‖) =
              fun k ↦ if k = k0 then (1 : ℝ) else 0 := funext fun k ↦ by
            rw [hf0_coeff k]; split_ifs with hk
            · subst hk
              rw [Complex.norm_real, Real.norm_of_nonneg
                (Real.rpow_nonneg (omegaWeight_nonneg k0) _),
                ← Real.rpow_add (omegaWeight_pos k0), add_neg_cancel, Real.rpow_zero]
            · simp
          rw [hfun]; refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_; rw [ENNReal.ofReal_one]
          rcases eq_or_ne θ ⊤ with rfl | hθtop
          · rw [eLpNorm_exponent_top, eLpNormEssSup_count]
            · exact iSup_le fun k ↦ by split_ifs <;> simp
            · exact (measurable_of_countable _).aestronglyMeasurable
          · have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hθ.ne' hθtop
              (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
              tsum_eq_single k0 fun k hk ↦ by simp [hk, ENNReal.zero_rpow_of_pos hθt]]
            simp [ENNReal.one_rpow]
        refine le_iSup_of_le ⟨f0, hf0_norm⟩ ?_
        have hle_pt : ∀ k : Fin d → ℤ,
            ‖if k = k0 then omegaWeight k0 ^ (-r) else 0‖ ≤
              ‖if k ∈ PaperLib.UnitAddTorus.cubeFinset d M then 0 else
                omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff f0.toLpOne k‖‖ := fun k ↦ by
          by_cases hk : k = k0
          · subst hk
            simp [hk0_not, hf0_coeff k0,
              Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k0) _)]
          · simp [hk]
        refine le_trans ?_ (eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable hle_pt)
        rcases eq_or_ne η ⊤ with rfl | hηtop
        · rw [eLpNorm_exponent_top, eLpNormEssSup_count]
          · exact le_iSup_of_le k0 (by
              simp [Real.eNorm_eq_ofReal_abs,
                abs_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k0) _)])
          · exact (measurable_of_countable _).aestronglyMeasurable
        · have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hη.ne' hηtop
            (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
            tsum_eq_single k0 fun k hk ↦ by simp [hk, ENNReal.zero_rpow_of_pos hηt]]
          simp only [↓reduceIte, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k0) _)]
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hηt.ne', ENNReal.rpow_one]
      have hne_top : (⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
          eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ PaperLib.UnitAddTorus.cubeFinset d M then 0 else
            omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖)
            η Measure.count) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun f ↦ by
        simp_rw [Real.rpow_zero, one_mul]
        exact eLpNorm_tail_le_of_le hθ hη hθη
          (PaperLib.UnitAddTorus.cubeFinset d M) f.1 f.2 zero_le_one
          fun k _ ↦ (Real.rpow_le_rpow_of_nonpos
            zero_lt_one (one_le_omegaWeight k) (by linarith)).trans_eq
            (Real.one_rpow _))
      have hpow_ge : (3 : ℝ) ^ (-r) * (M : ℝ) ^ (-r) ≤ omegaWeight k0 ^ (-r) := by
        rw [hwk0, ← Real.mul_rpow (by positivity) (by positivity)]
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hto : omegaWeight k0 ^ (-r) ≤ _ :=
        (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
          (by rwa [ENNReal.ofReal_toReal hne_top])
      calc (M : ℝ) ^ (-r) = (3 : ℝ) ^ r * ((3 : ℝ) ^ (-r) * (M : ℝ) ^ (-r)) := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_ge.trans hto) (by positivity)
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hθη)]
    have hηθ : η < θ := lt_of_not_ge hθη
    have hηtop : η ≠ ⊤ := hηθ.ne_top
    have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
    set α : ℝ := 1 / η.toReal - PaperLib.NormedSpace.invExponent θ
    have hα : 0 < α := by
      rw [sub_pos]; rcases eq_or_ne θ ⊤ with rfl | hθtop
      · rw [PaperLib.NormedSpace.invExponent_top]; positivity
      · rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]
        exact one_div_lt_one_div_of_lt hηt (ENNReal.toReal_strict_mono hθtop hηθ)
    have hrα : α < r := by
      have hr2 := lt_of_le_of_lt (le_max_right _ _) hr
      rwa [PaperLib.NormedSpace.invExponent_of_ne_top hηtop] at hr2
    set p : ℝ := r / α
    have hp : 1 < p := (one_lt_div hα).mpr hrα
    obtain ⟨C_tail, hC_tail, hcube_ub⟩ := sum_omegaWeight_cube_compl_le hd hp
    have hsum_all := summable_omegaWeight_rpow_neg (d := d) hp
    rw [asympEq_iff]
    refine ⟨(asympLe_iff _ _).mpr ⟨C_tail ^ α, by positivity, 1, fun M hM ↦ ?_⟩,
      (asympLe_iff _ _).mpr ⟨(3 : ℝ) ^ r, by positivity, 1, fun M hM ↦ ?_⟩⟩
    · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (iSup_le fun f ↦ ?_)
      simp_rw [Real.rpow_zero, one_mul]
      rw [eLpNorm_count_eq_iSup_finset _ (fun _ ↦ by split_ifs <;> positivity) hη]
      refine iSup_le fun F ↦ ?_
      refine (le_of_eq (congrArg (fun u ↦ eLpNorm u η Measure.count) (funext fun k ↦ ?_))).trans
        ((eLpNorm_tail_holder_finset hθ hη hηθ hr_pos f.1 f.2
          (F.filter (· ∉ PaperLib.UnitAddTorus.cubeFinset d M))).trans
          (ENNReal.ofReal_le_ofReal ?_))
      · by_cases hkF : k ∈ F <;> by_cases hkQ : k ∈ PaperLib.UnitAddTorus.cubeFinset d M <;>
          simp only [Finset.mem_filter, hkF, hkQ, not_true_eq_false, not_false_eq_true,
            and_self, and_false, false_and, ↓reduceIte]
      · have hdisj : Disjoint (F.filter (· ∉ PaperLib.UnitAddTorus.cubeFinset d M))
            (PaperLib.UnitAddTorus.cubeFinset d M) := Finset.disjoint_left.mpr fun k hk ↦
          (Finset.mem_filter.mp hk).2
        have hp_eq : -r / α = -p := by simp only [p]; ring
        have hα_mul : (1 - p) * α =
            -(r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ) := by
          have h1 : α * p = r := mul_div_cancel₀ r hα.ne'
          calc (1 - p) * α = α - α * p := by ring
            _ = α - r := by rw [h1]
            _ = -(r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ) := by
                simp only [α, PaperLib.NormedSpace.invExponent_of_ne_top hηtop]; ring
        calc (∑ k ∈ F.filter (· ∉ PaperLib.UnitAddTorus.cubeFinset d M),
          omegaWeight k ^ (-r / α)) ^ α
            ≤ (C_tail * (M : ℝ) ^ (1 - p)) ^ α := by
              rw [hp_eq]
              exact Real.rpow_le_rpow
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (omegaWeight_nonneg _) _)
                (hcube_ub M hM _ hdisj) hα.le
          _ = C_tail ^ α *
              (M : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent η +
                PaperLib.NormedSpace.invExponent θ)) := by
              rw [Real.mul_rpow hC_tail.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg M),
                hα_mul]
    · let S_M : Finset (Fin d → ℤ) :=
        (Finset.Icc (M + 1 : ℤ) (2 * M)).image
          (fun l : ℤ ↦ fun i : Fin d ↦ if i.1 = 0 then l else 0)
      have hS_card : S_M.card = M := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦ by simpa using congrFun hab ⟨0, hd⟩),
          Int.card_Icc]; omega
      have hS_ne : S_M.Nonempty := Finset.card_pos.mp (hS_card ▸ hM)
      have hS_disj : Disjoint S_M (PaperLib.UnitAddTorus.cubeFinset d M) := by
        rw [Finset.disjoint_left]; intro k hkS hkQ
        rcases Finset.mem_image.mp hkS with ⟨l, hl, rfl⟩
        rw [Finset.mem_Icc] at hl
        have := (PaperLib.UnitAddTorus.mem_cubeFinset.mp hkQ) ⟨0, hd⟩
        simp only [↓reduceIte] at this; omega
      have hwk_le : ∀ k ∈ S_M, omegaWeight k ≤ 3 * (M : ℝ) := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨l, hl, rfl⟩
        rw [Finset.mem_Icc] at hl
        rw [omegaWeight_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d)),
          Finset.prod_eq_one (fun j hj ↦ by
            have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
            simp [hj0]), mul_one]
        have hl_pos : (0 : ℝ) ≤ l := by exact_mod_cast (by omega : 0 ≤ l)
        have hl_le : (l : ℝ) ≤ 2 * M := by exact_mod_cast hl.2
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        simp [abs_of_nonneg hl_pos]; linarith
      have hsup_ge : ENNReal.ofReal ((3 : ℝ) ^ (-r) *
          (M : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent η +
            PaperLib.NormedSpace.invExponent θ))) ≤
          ⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
            eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ PaperLib.UnitAddTorus.cubeFinset d M then 0 else
              omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖)
              η Measure.count := by
        refine le_iSup_of_le ⟨foolingFn d r hθ S_M, norm_foolingFn_le r hθ hS_ne⟩ ?_
        have hge := eLpNorm_foolingFn_ge hr_pos.le hθ hη hηtop hS_ne hS_disj
          (by positivity : 0 < 3 * (M : ℝ)) hwk_le
        refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hge
        rw [hS_card, Real.mul_rpow (by norm_num) (Nat.cast_nonneg M), mul_assoc,
          ← Real.rpow_add (by exact_mod_cast hM)]
        congr 2; rw [PaperLib.NormedSpace.invExponent_of_ne_top hηtop]; simp only [one_div]; ring
      have hne_top : (⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
          eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ PaperLib.UnitAddTorus.cubeFinset d M then 0 else
            omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖)
            η Measure.count) ≠ ⊤ :=
        ne_top_of_le_ne_top
          (ENNReal.ofReal_ne_top (r := (∑' k : Fin d → ℤ, omegaWeight k ^ (-p)) ^ α))
          (iSup_le fun f ↦ by
            simp_rw [Real.rpow_zero, one_mul]
            rw [eLpNorm_count_eq_iSup_finset _ (fun _ ↦ by split_ifs <;> positivity) hη]
            refine iSup_le fun F ↦ ?_
            refine (le_of_eq (congrArg
              (fun u ↦ eLpNorm u η Measure.count) (funext fun k ↦ ?_))).trans
              ((eLpNorm_tail_holder_finset hθ hη hηθ hr_pos f.1 f.2
                (F.filter (· ∉ PaperLib.UnitAddTorus.cubeFinset d M))).trans
                (ENNReal.ofReal_le_ofReal ?_))
            · by_cases hkF : k ∈ F <;> by_cases hkQ : k ∈ PaperLib.UnitAddTorus.cubeFinset d M <;>
                simp only [Finset.mem_filter, hkF, hkQ, not_true_eq_false, not_false_eq_true,
                  and_self, and_false, false_and, ↓reduceIte]
            · rw [show (-r / α : ℝ) = -p by simp only [p]; ring]
              exact Real.rpow_le_rpow
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (omegaWeight_nonneg _) _)
                (hsum_all.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (omegaWeight_nonneg _) _) hα.le)
      have hto : (3 : ℝ) ^ (-r) *
          (M : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent η +
            PaperLib.NormedSpace.invExponent θ)) ≤ _ :=
        (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
          (by rwa [ENNReal.ofReal_toReal hne_top])
      calc (M : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent η +
        PaperLib.NormedSpace.invExponent θ))
          = (3 : ℝ) ^ r * ((3 : ℝ) ^ (-r) *
              (M : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent η +
                PaperLib.NormedSpace.invExponent θ))) := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hto (by positivity)


end Papers.arxiv_2611_12558
