module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07235.CapacityAchievability
public import Papers.arxiv_2602_07235.CapacityConverse

/-!
# Multi-Bit Watermarking Capacity Theorem (Theorem 4.1)

Assembles Theorem 4.1 (`mydraft.tex:368-376`) from
`CapacityAchievability` and `CapacityConverse` of `arXiv:2602.07235v2`, establishing equality
between operational multi-bit watermarking capacity and the single-letter mutual information
capacity, together with the least-upper-bound characterization for both binary-exponent rates and
general-alphabet message-count rates.

## Main declarations

- `watermarking_capacity_eq`: `watermarkOperationalCapacity P_Q Q = singleLetterCapacity P_Q Q`.
- `watermarking_capacity_nonneg`, `watermarking_capacity_le_logb_card`: capacity bounds
  `0 ≤ R_cap ≤ log₂ |X|`.
- `isAchievableWatermarkRate_of_lt_singleLetterCapacity`: every rate `0 ≤ R < R_cap` is
  operationally achievable.
- `isAchievableGeneralWatermarkRate_le_singleLetterCapacity`,
  `sSup_isAchievableGeneralWatermarkRate_eq`, `isLUB_isAchievableWatermarkRate`,
  `isLUB_isAchievableGeneralWatermarkRate`: equivalence with general message counts `M n`.

## Source correspondence

- Section 4 (`mydraft.tex:368-376`): all results.

## Formalization Notes

See `README.md#formalization-notes` for Appendix C Fano inequality (`mydraft.tex:701-703`) note;
Theorem 4.1 itself holds unconditionally as stated.
-/

public section

namespace Papers.arxiv_2602_07235

open MeasureTheory

universe u v

/-- **Theorem 4.1**: the operational multi-bit
watermarking capacity equals the single-letter mutual information supremum
`sup_{P_W, x(w, q)} I(W; X)` (in bits/token) over all feasible distortion-free channel rules. -/
theorem watermarking_capacity_eq {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    watermarkOperationalCapacity P_Q Q = singleLetterCapacity P_Q Q := by
  have : DiscreteMeasurableSpace X := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  exact le_antisymm
    (watermarkOperationalCapacity_le_singleLetterCapacity P_Q Q)
    (singleLetterCapacity_le_watermarkOperationalCapacity P_Q Q)

/-- Operational watermarking capacity is nonnegative. -/
theorem watermarking_capacity_nonneg {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    0 ≤ watermarkOperationalCapacity P_Q Q := by
  rw [watermarking_capacity_eq P_Q Q]
  exact singleLetterCapacity_nonneg P_Q Q

/-- Operational watermarking capacity is at most `Real.logb 2 (Fintype.card X)`. -/
theorem watermarking_capacity_le_logb_card {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    watermarkOperationalCapacity P_Q Q ≤ Real.logb 2 (Fintype.card X) := by
  rw [watermarkOperationalCapacity_def]
  by_cases hne : {R : ℝ | IsAchievableWatermarkRate P_Q Q R}.Nonempty
  · exact csSup_le hne fun _ hR ↦ isAchievableWatermarkRate_le_logb_card hR
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := X))

/-- Every nonnegative rate strictly below `singleLetterCapacity P_Q Q` is operationally achievable.
-/
theorem isAchievableWatermarkRate_of_lt_singleLetterCapacity {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] {P_Q : Measure Ω_Q} [IsProbabilityMeasure P_Q] {Q : Ω_Q → PMF X}
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < singleLetterCapacity P_Q Q) :
    IsAchievableWatermarkRate P_Q Q R := by
  have hne : {r : ℝ | ∃ (W : Type u) (mW : MeasurableSpace W) (P_W : @Measure W mW)
      (x_rule : W → PMF X → X), @IsValidChannelRule X W Ω_Q _ mW _ P_W Q x_rule ∧
        r = @singleLetterMI X W Ω_Q _ mW _ P_W P_Q Q x_rule}.Nonempty := by
    by_contra hemp
    rw [singleLetterCapacity_def, Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hR
    linarith
  rw [singleLetterCapacity_def] at hR
  obtain ⟨r, ⟨W, mW, P_W, x_rule, hvalid, rfl⟩, hRr⟩ := exists_lt_of_lt_csSup hne hR
  exact @isAchievableWatermarkRate_of_lt_singleLetterMI X Ω_Q _ _ _ _ _ W mW P_W P_Q _ Q x_rule
    hvalid R hR0 hRr

/-- Every general achievable rate (allowing arbitrary message counts `M n`) is bounded above by
`singleLetterCapacity P_Q Q`. -/
theorem isAchievableGeneralWatermarkRate_le_singleLetterCapacity {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] {P_Q : Measure Ω_Q} [IsProbabilityMeasure P_Q]
    {Q : Ω_Q → PMF X} {R : ℝ} (hR : IsAchievableGeneralWatermarkRate P_Q Q R) :
    R ≤ singleLetterCapacity P_Q Q := by
  have : DiscreteMeasurableSpace X := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  rw [isAchievableGeneralWatermarkRate_def] at hR
  obtain ⟨hR0, S, mS, P_S, hPS, M, hM, scheme, hrate, hdf, hm, herr⟩ := hR
  exact le_singleLetterCapacity_of_scheme_family P_Q Q hR0 S mS P_S hPS M hM scheme hrate
    hdf hm herr

/-- The supremum of general achievable watermarking rates equals `singleLetterCapacity P_Q Q`. -/
theorem sSup_isAchievableGeneralWatermarkRate_eq {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    sSup {R : ℝ | IsAchievableGeneralWatermarkRate P_Q Q R} = singleLetterCapacity P_Q Q := by
  have hbdd : BddAbove {R : ℝ | IsAchievableGeneralWatermarkRate P_Q Q R} :=
    ⟨singleLetterCapacity P_Q Q,
      fun _ hR ↦ isAchievableGeneralWatermarkRate_le_singleLetterCapacity hR⟩
  refine le_antisymm ?_ ?_
  · by_cases hne : {R : ℝ | IsAchievableGeneralWatermarkRate P_Q Q R}.Nonempty
    · exact csSup_le hne fun _ hR ↦ isAchievableGeneralWatermarkRate_le_singleLetterCapacity hR
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact singleLetterCapacity_nonneg P_Q Q
  · rw [← watermarking_capacity_eq P_Q Q, watermarkOperationalCapacity_def]
    by_cases hne : {R : ℝ | IsAchievableWatermarkRate P_Q Q R}.Nonempty
    · exact csSup_le_csSup hbdd hne
        fun _ hR ↦ IsAchievableWatermarkRate.isAchievableGeneralWatermarkRate hR
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      by_cases hneG : {R : ℝ | IsAchievableGeneralWatermarkRate P_Q Q R}.Nonempty
      · obtain ⟨R₀, hR₀⟩ := hneG
        have hR₀' : IsAchievableGeneralWatermarkRate P_Q Q R₀ := hR₀
        rw [isAchievableGeneralWatermarkRate_def] at hR₀'
        exact hR₀'.1.trans (le_csSup hbdd hR₀)
      · rw [Set.not_nonempty_iff_eq_empty.mp hneG, Real.sSup_empty]

/-- Least-upper-bound characterization of the achievable watermarking rate set for measurable base
token distributions `Q`. -/
theorem isLUB_isAchievableWatermarkRate {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q]
    {Q : Ω_Q → PMF X} (hQ : IsMeasurableTokenDist Q) :
    IsLUB {R : ℝ | IsAchievableWatermarkRate P_Q Q R} (singleLetterCapacity P_Q Q) := by
  have hne : {R : ℝ | IsAchievableWatermarkRate P_Q Q R}.Nonempty :=
    ⟨0, isAchievableWatermarkRate_zero P_Q hQ⟩
  rw [← watermarking_capacity_eq P_Q Q, watermarkOperationalCapacity_def]
  exact isLUB_csSup hne (bddAbove_isAchievableWatermarkRate P_Q Q)

/-- Least-upper-bound characterization of the general achievable watermarking rate set for
measurable base token distributions `Q`. -/
theorem isLUB_isAchievableGeneralWatermarkRate {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q]
    {Q : Ω_Q → PMF X} (hQ : IsMeasurableTokenDist Q) :
    IsLUB {R : ℝ | IsAchievableGeneralWatermarkRate P_Q Q R} (singleLetterCapacity P_Q Q) := by
  have hne : {R : ℝ | IsAchievableGeneralWatermarkRate P_Q Q R}.Nonempty :=
    ⟨0, (isAchievableWatermarkRate_zero P_Q hQ).isAchievableGeneralWatermarkRate⟩
  have hbdd : BddAbove {R : ℝ | IsAchievableGeneralWatermarkRate P_Q Q R} :=
    ⟨singleLetterCapacity P_Q Q,
      fun _ hR ↦ isAchievableGeneralWatermarkRate_le_singleLetterCapacity hR⟩
  rw [← sSup_isAchievableGeneralWatermarkRate_eq P_Q Q]
  exact isLUB_csSup hne hbdd

end Papers.arxiv_2602_07235
