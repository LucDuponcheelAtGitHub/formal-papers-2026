module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stangl, Christina Frederick, "The
   frameset of the second-order B-Spline along $ab=1/q$", arXiv:2609.00481,
   https://arxiv.org/abs/2609.00481v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00481.KernelsBoundary

/-!
# Complete Zero-Set Characterization of $Z_{1/b} Q_2$

Formalization of Section 2.3 (`sec:charall`) and Theorem `thm:zerosZak` of `arXiv:2609.00481`,
giving a complete characterization of the zero set of `(Z_{1/b} Q_2)(x, γ)` on `[0, 1)²` for
`b ≥ 3 / 2`.

## Main declarations

- Zero-frequency and integer-frequency nonvanishing (`Papers.arxiv_2609_00481`):
  `zakParam_cardinalBSplineTwo_zero_im`, `zakParam_cardinalBSplineTwo_zero_re_pos`,
  `zakParam_cardinalBSplineTwo_zero_ne_zero`, `zakParam_cardinalBSplineTwo_int_ne_zero`.
- Boundary elimination (`main.tex:448-487`):
  `zakParam_cardinalBSplineTwo_ne_zero_of_mem_leftBoundary`,
  `eq_one_sub_abs_of_zakParam_cardinalBSplineTwo_eq_zero_on_rightBoundary`,
  `mem_Icc_of_zakParam_cardinalBSplineTwo_eq_zero`.
- Cotangent root equation Eq. (6) (`main.tex:426-446, 489-513`):
  `IsZakCotangentRoot`, `isZakCotangentRoot_def`, `isZakCotangentRoot_iff`,
  `zakDenom_center_eq`, `zakDenom_center_ne_zero_of_sin_ne_zero`,
  `zakAffineRoot_center_eq`, `zakParam_cardinalBSplineTwo_eq_zero_on_center_iff_of_sin_ne_zero`,
  `isZakCotangentRoot_iff_of_signedFract_eq_neg_half`.
- Theorem `thm:zerosZak` (`main.tex:101-115`):
  `not_exists_div_roundInt_and_isZakCotangentRoot`,
  `zakParam_cardinalBSplineTwo_eq_zero_iff`,
  `zakParam_cardinalBSplineTwo_eq_zero_iff_of_div_roundInt`,
  `zakParam_cardinalBSplineTwo_eq_zero_iff_of_isZakCotangentRoot`,
  `existsUnique_mem_Ico_zakParam_cardinalBSplineTwo_eq_zero_of_isZakCotangentRoot`, and concrete
  witnesses `isZakCotangentRoot_five_halves_half`, `isZakCotangentRoot_eleven_fourths_half`,
  `zakParam_cardinalBSplineTwo_eleven_fourths_half_half`, `isZakCotangentRoot_three_half`,
  `isZakCotangentRoot_seven_halves_one_third`.

## Source correspondence

From `arXiv:2609.00481`:
- `main.tex:416`: `zakParam_cardinalBSplineTwo_zero_re_pos`,
  `zakParam_cardinalBSplineTwo_int_ne_zero`.
- `main.tex:448-487`: `zakParam_cardinalBSplineTwo_ne_zero_of_mem_leftBoundary`,
  `eq_one_sub_abs_of_zakParam_cardinalBSplineTwo_eq_zero_on_rightBoundary`,
  `mem_Icc_of_zakParam_cardinalBSplineTwo_eq_zero`.
- `main.tex:426-446, 489-513`: `IsZakCotangentRoot`, `zakDenom_center_ne_zero_of_sin_ne_zero`,
  `zakAffineRoot_center_eq`, `zakParam_cardinalBSplineTwo_eq_zero_on_center_iff_of_sin_ne_zero`,
  `isZakCotangentRoot_iff_of_signedFract_eq_neg_half`.
- `main.tex:101-115`:
  `zakParam_cardinalBSplineTwo_eq_zero_iff`,
  `zakParam_cardinalBSplineTwo_eq_zero_iff_of_div_roundInt`,
  `zakParam_cardinalBSplineTwo_eq_zero_iff_of_isZakCotangentRoot`,
  `existsUnique_mem_Ico_zakParam_cardinalBSplineTwo_eq_zero_of_isZakCotangentRoot`.

## Formalization Notes

None for the items formalized in this module. All results are proved under standard Lean axioms.
-/

public section
noncomputable section

open Complex PaperLib

namespace Papers.arxiv_2609_00481

/-! ### 1. Nonvanishing at integer frequencies $\gamma \in \mathbb{Z}$ (`main.tex:416`) -/

private lemma zakTransform_cardinalBSplineC_two_div_zero_im {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (Gabor.zakTransform (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) x 0).im = 0 := by
  have hmem : Gabor.MemWienerShiftSpace (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) :=
    (Gabor.memWienerShiftSpace_centeredBSpline 2).comp_div hb.ne'
  have hsum : Summable (fun m : ℤ ↦ Gabor.centeredBSpline 2 ((x - m) / b)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Gabor.centeredBSpline_nonneg 2 _) (fun m ↦ ?_)
      (hmem.summable_norm_shift x)
    rw [Complex.norm_real, Real.norm_of_nonneg (Gabor.centeredBSpline_nonneg 2 _)]
  have hzak : Gabor.zakTransform (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) x 0 =
      ((∑' m : ℤ, Gabor.centeredBSpline 2 ((x - m) / b) : ℝ) : ℂ) := by
    rw [Gabor.zakTransform_def]
    simp_rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact (Complex.ofReal_tsum _).symm
  rw [hzak, Complex.ofReal_im]

/-- At zero frequency, `(Z_{1/b} Q_2)(x, 0)` is real for `b > 0`. -/
theorem zakParam_cardinalBSplineTwo_zero_im {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (zakParamCardinalBSplineTwo b x 0).im = 0 := by
  rw [zakParam_cardinalBSplineTwo_eq_mul_zakTransform]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [zakTransform_cardinalBSplineC_two_div_zero_im hb x, mul_zero]

/-- Strict positivity `0 < Re (Z_{1/b} Q_2)(x, 0)` for `1 / 2 < b`. -/
theorem zakParam_cardinalBSplineTwo_zero_re_pos {b : ℝ} (hb : 1 / 2 < b) (x : ℝ) :
    0 < (zakParamCardinalBSplineTwo b x 0).re := by
  have hb_pos : 0 < b := lt_trans (by norm_num) hb
  have hsqrt : 0 < Real.sqrt (1 / b) := Real.sqrt_pos.mpr (one_div_pos.mpr hb_pos)
  have hre : 0 <
      (Gabor.zakTransform (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) x 0).re :=
    Gabor.zakTransform_centeredBSpline_div_zero_pos (n := 2) (by norm_num)
      (by norm_num; exact hb) x
  rw [zakParam_cardinalBSplineTwo_eq_mul_zakTransform]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos hsqrt hre

/-- Nonvanishing `(Z_{1/b} Q_2)(x, 0) ≠ 0` for `1 / 2 < b`. -/
theorem zakParam_cardinalBSplineTwo_zero_ne_zero {b : ℝ} (hb : 1 / 2 < b) (x : ℝ) :
    zakParamCardinalBSplineTwo b x 0 ≠ 0 := by
  intro h0
  have hpos := zakParam_cardinalBSplineTwo_zero_re_pos hb x
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Nonvanishing `(Z_{1/b} Q_2)(x, m) ≠ 0` for all `m : ℤ` and `1 / 2 < b`. -/
theorem zakParam_cardinalBSplineTwo_int_ne_zero {b : ℝ} (hb : 1 / 2 < b) (x : ℝ) (m : ℤ) :
    zakParamCardinalBSplineTwo b x (m : ℝ) ≠ 0 := by
  have hper : zakParamCardinalBSplineTwo b x (m : ℝ) = zakParamCardinalBSplineTwo b x 0 := by
    rw [zakParam_cardinalBSplineTwo_apply, show (m : ℝ) = 0 + (m : ℝ) by ring,
      zakParam_add_int_right, ← zakParam_cardinalBSplineTwo_apply]
  rw [hper]
  exact zakParam_cardinalBSplineTwo_zero_ne_zero hb x

/-! ### 2. Elimination of roots outside $[|\epsilon|, 1 - |\epsilon|]$ (`main.tex:448-487`) -/

private lemma floor_eq_roundInt_of_nonneg {b : ℝ} (hε : 0 ≤ Gabor.signedFract b) :
    ⌊b⌋ = Gabor.roundInt b := by
  have hlt : Gabor.signedFract b < 1 / 2 := (Gabor.mem_Ico_signedFract b).2
  have hb : b = (Gabor.roundInt b : ℝ) + Gabor.signedFract b :=
    (Gabor.roundInt_add_signedFract b).symm
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma floor_eq_roundInt_sub_one_of_neg {b : ℝ} (hε : Gabor.signedFract b < 0) :
    ⌊b⌋ = Gabor.roundInt b - 1 := by
  have hge : -(1 / 2 : ℝ) ≤ Gabor.signedFract b := (Gabor.mem_Ico_signedFract b).1
  have hb : b = (Gabor.roundInt b : ℝ) + Gabor.signedFract b :=
    (Gabor.roundInt_add_signedFract b).symm
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma signedFract_eq_neg_half_of_abs_eq {b : ℝ}
    (hhalf : |Gabor.signedFract b| = 1 / 2) :
    Gabor.signedFract b = -(1 / 2 : ℝ) := by
  have hmem := Gabor.mem_Ico_signedFract b
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hhalf with hpos | hneg
  · exfalso; linarith [hmem.2]
  · exact hneg

/-- No zeros of `Z_{1/b} Q_2` lie in `I_ε^- = [0, |ε|)` for `b > 1` and `γ ∈ [0, 1)`. -/
theorem zakParam_cardinalBSplineTwo_ne_zero_of_mem_leftBoundary {b x gamma : ℝ} (hb : 1 < b)
    (hx : x ∈ leftBoundaryRegion b) (hgamma : gamma ∈ Set.Ico (0 : ℝ) 1) :
    zakParamCardinalBSplineTwo b x gamma ≠ 0 := by
  rcases eq_or_lt_of_le hgamma.1 with rfl | hγ0
  · exact zakParam_cardinalBSplineTwo_zero_ne_zero (by linarith) x
  · intro h0
    have hIoo : gamma ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ0, hgamma.2⟩
    have hroots := (zakParam_cardinalBSplineTwo_eq_zero_on_leftBoundary_iff hb hx hIoo).mp h0
    rw [mem_leftBoundaryRegion_iff] at hx
    have hle : |Gabor.signedFract b| ≤ 1 / 2 := Gabor.abs_signedFract_le b
    have hb_eq : b = (Gabor.roundInt b : ℝ) + Gabor.signedFract b :=
      (Gabor.roundInt_add_signedFract b).symm
    rcases le_or_gt 0 (Gabor.signedFract b) with hε | hε
    · have hfl : (⌊b⌋ : ℝ) = (Gabor.roundInt b : ℝ) := by
        exact_mod_cast floor_eq_roundInt_of_nonneg hε
      rw [abs_of_nonneg hε] at hx hle
      rcases hroots with ⟨_, hxeq⟩ | ⟨_, hxeq⟩ <;> linarith [hx.2, hle, hb_eq, hfl, hxeq]
    · have hfl : (⌊b⌋ : ℝ) = (Gabor.roundInt b : ℝ) - 1 := by
        exact_mod_cast floor_eq_roundInt_sub_one_of_neg hε
      rw [abs_of_neg hε] at hx hle
      rcases hroots with ⟨_, hxeq⟩ | ⟨_, hxeq⟩ <;> linarith [hx.2, hle, hb_eq, hfl, hxeq]

/-- On `I_ε^+ = [1 - |ε|, 1)` with `|ε| < 1 / 2`, any zero `(Z_{1/b} Q_2)(x, γ) = 0` (`b > 1`,
`γ ∈ [0, 1)`) forces `x = 1 - |ε|` and `ω(γ)^{R(b)} = 1`. -/
theorem eq_one_sub_abs_of_zakParam_cardinalBSplineTwo_eq_zero_on_rightBoundary {b x gamma : ℝ}
    (hb : 1 < b) (hε : |Gabor.signedFract b| < 1 / 2) (hx : x ∈ rightBoundaryRegion b)
    (hgamma : gamma ∈ Set.Ico (0 : ℝ) 1) (h0 : zakParamCardinalBSplineTwo b x gamma = 0) :
    x = 1 - |Gabor.signedFract b| ∧ zakOmega gamma ^ Gabor.roundInt b = 1 := by
  rcases eq_or_lt_of_le hgamma.1 with rfl | hγ0
  · exact absurd h0 (zakParam_cardinalBSplineTwo_zero_ne_zero (by linarith) x)
  · have hIoo : gamma ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ0, hgamma.2⟩
    have hroots := (zakParam_cardinalBSplineTwo_eq_zero_on_rightBoundary_iff hb hx hIoo).mp h0
    rw [mem_rightBoundaryRegion_iff] at hx
    have hb_eq : b = (Gabor.roundInt b : ℝ) + Gabor.signedFract b :=
      (Gabor.roundInt_add_signedFract b).symm
    rcases le_or_gt 0 (Gabor.signedFract b) with hε_nn | hε_neg
    · have hfl : ⌊b⌋ = Gabor.roundInt b := floor_eq_roundInt_of_nonneg hε_nn
      have hflR : (⌊b⌋ : ℝ) = (Gabor.roundInt b : ℝ) := by exact_mod_cast hfl
      rw [abs_of_nonneg hε_nn] at hx hε ⊢
      rcases hroots with ⟨hω, hxeq⟩ | ⟨_, hxeq⟩
      · refine ⟨by linarith, ?_⟩
        rwa [hfl] at hω
      · exfalso; linarith [hx.1, hε, hb_eq, hflR, hxeq]
    · have hfl : ⌊b⌋ = Gabor.roundInt b - 1 := floor_eq_roundInt_sub_one_of_neg hε_neg
      have hflR : (⌊b⌋ : ℝ) = (Gabor.roundInt b : ℝ) - 1 := by exact_mod_cast hfl
      rw [abs_of_neg hε_neg] at hx hε ⊢
      rcases hroots with ⟨_, hxeq⟩ | ⟨hω, hxeq⟩
      · exfalso; linarith [hx.1, hε, hb_eq, hflR, hxeq]
      · refine ⟨by linarith, ?_⟩
        rwa [hfl, sub_add_cancel] at hω

/-- Any zero of `(Z_{1/b} Q_2)(x, γ)` on `[0, 1)²` for `b > 1` satisfies
`x ∈ [|ε|, 1 - |ε|]`. -/
theorem mem_Icc_of_zakParam_cardinalBSplineTwo_eq_zero_of_one_lt {b x gamma : ℝ} (hb : 1 < b)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hgamma : gamma ∈ Set.Ico (0 : ℝ) 1)
    (h0 : zakParamCardinalBSplineTwo b x gamma = 0) :
    x ∈ Set.Icc |Gabor.signedFract b| (1 - |Gabor.signedFract b|) := by
  have hx_part : x ∈ leftBoundaryRegion b ∪ centerRegion b ∪ rightBoundaryRegion b := by
    rwa [epsRegions_partition]
  rcases hx_part with (hxL | hxC) | hxR
  · exact absurd h0 (zakParam_cardinalBSplineTwo_ne_zero_of_mem_leftBoundary hb hxL hgamma)
  · rw [mem_centerRegion_iff] at hxC
    exact ⟨hxC.1, hxC.2.le⟩
  · have hle : |Gabor.signedFract b| ≤ 1 / 2 := Gabor.abs_signedFract_le b
    rcases eq_or_lt_of_le hle with hhalf | hlt
    · rcases eq_or_lt_of_le hgamma.1 with rfl | hγ0
      · exact absurd h0 (zakParam_cardinalBSplineTwo_zero_ne_zero (by linarith) x)
      · have hIoo : gamma ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ0, hgamma.2⟩
        have hε_neg := signedFract_eq_neg_half_of_abs_eq hhalf
        have hb_eq : b = (Gabor.roundInt b : ℝ) + Gabor.signedFract b :=
          (Gabor.roundInt_add_signedFract b).symm
        have hfl : (⌊b⌋ : ℝ) = (Gabor.roundInt b : ℝ) - 1 := by
          exact_mod_cast floor_eq_roundInt_sub_one_of_neg (by linarith)
        have hfrac : b - (⌊b⌋ : ℝ) = 1 / 2 := by linarith
        have hroots := (zakParam_cardinalBSplineTwo_eq_zero_on_rightBoundary_iff hb hxR hIoo).mp h0
        have hx_half : x = 1 / 2 := by
          rcases hroots with ⟨_, hxeq⟩ | ⟨_, hxeq⟩ <;> linarith
        rw [hhalf, hx_half]
        exact ⟨le_rfl, by norm_num⟩
    · obtain ⟨hx_eq, _⟩ :=
        eq_one_sub_abs_of_zakParam_cardinalBSplineTwo_eq_zero_on_rightBoundary hb hlt hxR hgamma h0
      rw [hx_eq]
      exact ⟨by linarith, le_rfl⟩

/-- For `b ≥ 3 / 2` and `(x, γ) ∈ [0, 1)²`, `(Z_{1/b} Q_2)(x, γ) = 0` implies
`x ∈ [|ε|, 1 - |ε|]`. -/
theorem mem_Icc_of_zakParam_cardinalBSplineTwo_eq_zero {b x gamma : ℝ} (hb : 3 / 2 ≤ b)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hgamma : gamma ∈ Set.Ico (0 : ℝ) 1)
    (h0 : zakParamCardinalBSplineTwo b x gamma = 0) :
    x ∈ Set.Icc |Gabor.signedFract b| (1 - |Gabor.signedFract b|) :=
  mem_Icc_of_zakParam_cardinalBSplineTwo_eq_zero_of_one_lt (by linarith) hx hgamma h0

/-! ### 3. Cotangent equation Eq. (6) and center-region roots (`main.tex:489-513`) -/

/-- Cotangent root condition `(1 / 2) cot(π γ) + (b - N) cot(N π γ) = 0` governing the isolated
zero of `(Z_{1/b} Q_2)(x, γ)` at `x = 1 / 2`, explicitly excluding the poles `sin(π γ) = 0` and
`sin(N π γ) = 0` where `N = Gabor.roundInt b`. -/
def IsZakCotangentRoot (b gamma : ℝ) : Prop :=
  Real.sin (Real.pi * gamma) ≠ 0 ∧
    Real.sin ((Gabor.roundInt b : ℝ) * Real.pi * gamma) ≠ 0 ∧
    (1 / 2 : ℝ) * Real.cot (Real.pi * gamma) +
      (b - (Gabor.roundInt b : ℝ)) * Real.cot ((Gabor.roundInt b : ℝ) * Real.pi * gamma) = 0

/-- Definitional equation for `IsZakCotangentRoot`. -/
theorem isZakCotangentRoot_def (b gamma : ℝ) :
    IsZakCotangentRoot b gamma =
      (Real.sin (Real.pi * gamma) ≠ 0 ∧
        Real.sin ((Gabor.roundInt b : ℝ) * Real.pi * gamma) ≠ 0 ∧
        (1 / 2 : ℝ) * Real.cot (Real.pi * gamma) +
          (b - (Gabor.roundInt b : ℝ)) *
            Real.cot ((Gabor.roundInt b : ℝ) * Real.pi * gamma) = 0) := by rfl

/-- Characterization of `IsZakCotangentRoot`. -/
@[simp, grind =] theorem isZakCotangentRoot_iff (b gamma : ℝ) :
    IsZakCotangentRoot b gamma ↔
      Real.sin (Real.pi * gamma) ≠ 0 ∧
        Real.sin ((Gabor.roundInt b : ℝ) * Real.pi * gamma) ≠ 0 ∧
        (1 / 2 : ℝ) * Real.cot (Real.pi * gamma) +
          (b - (Gabor.roundInt b : ℝ)) *
            Real.cot ((Gabor.roundInt b : ℝ) * Real.pi * gamma) = 0 := Iff.rfl

private lemma sin_pi_mul_ne_zero_of_mem_Ioo {gamma : ℝ} (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sin (Real.pi * gamma) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hgamma.1)
    (mul_lt_of_lt_one_right Real.pi_pos hgamma.2)).ne'

private lemma sin_int_mul_pi_mul_eq_zero_iff {N : ℤ} (hN : N ≠ 0) (gamma : ℝ) :
    Real.sin ((N : ℝ) * Real.pi * gamma) = 0 ↔ ∃ k : ℤ, gamma = (k : ℝ) / (N : ℝ) := by
  have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    field_simp [hNR]
    apply mul_right_cancel₀ Real.pi_ne_zero
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    field_simp [hNR]

private lemma sin_int_mul_pi_mul_eq_zero_iff_not_dvd_of_mem_Ioo {N : ℤ} (hN : N ≠ 0)
    {gamma : ℝ} (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sin ((N : ℝ) * Real.pi * gamma) = 0 ↔
      ∃ k : ℤ, ¬ (N ∣ k) ∧ gamma = (k : ℝ) / (N : ℝ) := by
  rw [sin_int_mul_pi_mul_eq_zero_iff hN]
  constructor
  · rintro ⟨k, hγ⟩
    refine ⟨k, ?_, hγ⟩
    intro ⟨q, hq⟩
    have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
    have hγq : gamma = (q : ℝ) := by
      have hqR : (k : ℝ) = (N : ℝ) * (q : ℝ) := by exact_mod_cast hq
      rw [hγ, hqR, mul_div_cancel_left₀ _ hNR]
    have hq0 : 0 < q := by exact_mod_cast (hγq ▸ hgamma.1)
    have hq1 : q < 1 := by exact_mod_cast (hγq ▸ hgamma.2)
    omega
  · rintro ⟨k, _, hγ⟩
    exact ⟨k, hγ⟩

private lemma zakOmega_zpow_eq_cos_sub_sin (gamma : ℝ) (N : ℤ) :
    zakOmega gamma ^ N =
      ((Real.cos (2 * ((N : ℝ) * Real.pi * gamma)) : ℝ) : ℂ) -
        Complex.I * ((Real.sin (2 * ((N : ℝ) * Real.pi * gamma)) : ℝ) : ℂ) := by
  have hexp :
      -(2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (gamma : ℂ)) =
        ((-(2 * ((N : ℝ) * Real.pi * gamma)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [zakOmega_zpow, hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma zakOmega_zpow_neg_eq_cos_add_sin (gamma : ℝ) (N : ℤ) :
    zakOmega gamma ^ (-N) =
      ((Real.cos (2 * ((N : ℝ) * Real.pi * gamma)) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (2 * ((N : ℝ) * Real.pi * gamma)) : ℝ) : ℂ) := by
  rw [zakOmega_zpow_eq_cos_sub_sin, Int.cast_neg,
    show 2 * (-(N : ℝ) * Real.pi * gamma) = -(2 * ((N : ℝ) * Real.pi * gamma)) by ring,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Explicit sine-squared formula `ω^{-N} - 2 + ω^N = -4 sin²(N π γ)` on the center region. -/
theorem zakDenom_center_eq (N : ℤ) (gamma : ℝ) :
    zakDenom (-N) N (zakOmega gamma) =
      (((-4 * Real.sin ((N : ℝ) * Real.pi * gamma) ^ 2 : ℝ)) : ℂ) := by
  set φ : ℝ := (N : ℝ) * Real.pi * gamma
  have htrig : 2 * Real.cos (2 * φ) - 2 = -4 * Real.sin φ ^ 2 := by
    have hsq := Real.sin_sq_add_cos_sq φ
    rw [Real.cos_two_mul]
    linarith
  rw [zakDenom_apply, zakOmega_zpow_neg_eq_cos_add_sin, zakOmega_zpow_eq_cos_sub_sin]
  have hre :
      ((Real.cos (2 * φ) : ℝ) : ℂ) + Complex.I * ((Real.sin (2 * φ) : ℝ) : ℂ) - 2 +
          (((Real.cos (2 * φ) : ℝ) : ℂ) - Complex.I * ((Real.sin (2 * φ) : ℝ) : ℂ)) =
        ((2 * Real.cos (2 * φ) - 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hre, htrig]

/-- Nonvanishing of `zakDenom (-N) N (zakOmega γ)` whenever `sin(N π γ) ≠ 0`. -/
theorem zakDenom_center_ne_zero_of_sin_ne_zero {N : ℤ} {gamma : ℝ}
    (hsin : Real.sin ((N : ℝ) * Real.pi * gamma) ≠ 0) :
    zakDenom (-N) N (zakOmega gamma) ≠ 0 := by
  rw [zakDenom_center_eq, ne_eq, Complex.ofReal_eq_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin)

private lemma neg_zakOmega_div_one_sub_eq {gamma : ℝ} (hsin : Real.sin (Real.pi * gamma) ≠ 0) :
    -(zakOmega gamma / (1 - zakOmega gamma)) =
      (1 / 2 : ℂ) + Complex.I * (((1 / 2 : ℝ) * Real.cot (Real.pi * gamma) : ℝ) : ℂ) := by
  set φ : ℝ := Real.pi * gamma
  have hω : zakOmega gamma =
      ((1 - 2 * Real.sin φ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((2 * Real.sin φ * Real.cos φ : ℝ) : ℂ) := by
    have h1 := zakOmega_zpow_eq_cos_sub_sin gamma 1
    simp only [zpow_one, Int.cast_one, one_mul] at h1
    have hcos : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
      have hsq := Real.sin_sq_add_cos_sq φ
      rw [Real.cos_two_mul]; linarith
    rw [h1, hcos, Real.sin_two_mul]
  have h1ω_ne : 1 - zakOmega gamma ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [hω] at hre
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre
    linarith [sq_pos_of_ne_zero hsin]
  have hsqC : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  have hsC : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [← neg_div, div_eq_iff h1ω_ne, Real.cot_eq_cos_div_sin, hω]
  generalize Real.sin φ = s, Real.cos φ = c at hsC hsqC ⊢
  push_cast
  field_simp
  linear_combination 2 * (s : ℂ) * hsqC - 2 * (s : ℂ) * (c : ℂ) ^ 2 * Complex.I_sq

private lemma zakOmega_zpow_neg_sub_zpow_eq (N : ℤ) (gamma : ℝ) :
    zakOmega gamma ^ (-N) - zakOmega gamma ^ N =
      Complex.I *
        ((4 * Real.sin ((N : ℝ) * Real.pi * gamma) *
          Real.cos ((N : ℝ) * Real.pi * gamma) : ℝ) : ℂ) := by
  rw [zakOmega_zpow_neg_eq_cos_add_sin, zakOmega_zpow_eq_cos_sub_sin, Real.sin_two_mul]
  push_cast
  ring

/-- Closed-form cotangent identity on the center region: when `sin(π γ) ≠ 0` and
`sin(N π γ) ≠ 0` (`N = Gabor.roundInt b`),
`zakAffineRoot b (-N) N γ = 1 / 2 + i (1 / 2 cot(π γ) + (b - N) cot(N π γ))`. -/
theorem zakAffineRoot_center_eq (b : ℝ) {gamma : ℝ}
    (hsin1 : Real.sin (Real.pi * gamma) ≠ 0)
    (hsinN : Real.sin ((Gabor.roundInt b : ℝ) * Real.pi * gamma) ≠ 0) :
    zakAffineRoot b (-Gabor.roundInt b) (Gabor.roundInt b) gamma =
      (1 / 2 : ℂ) + Complex.I *
        (((1 / 2 : ℝ) * Real.cot (Real.pi * gamma) +
          (b - (Gabor.roundInt b : ℝ)) *
            Real.cot ((Gabor.roundInt b : ℝ) * Real.pi * gamma) : ℝ) : ℂ) := by
  set N : ℤ := Gabor.roundInt b
  have hsinC : ((Real.sin ((N : ℝ) * Real.pi * gamma) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsinN
  have hnum :
      ((b + (-N : ℤ) : ℝ) : ℂ) * zakOmega gamma ^ (-N) -
          ((b - (N : ℤ) : ℝ) : ℂ) * zakOmega gamma ^ N =
        ((b - (N : ℝ) : ℝ) : ℂ) * (zakOmega gamma ^ (-N) - zakOmega gamma ^ N) := by
    push_cast; ring
  have hsec :
      (((b + (-N : ℤ) : ℝ) : ℂ) * zakOmega gamma ^ (-N) -
          ((b - (N : ℤ) : ℝ) : ℂ) * zakOmega gamma ^ N) /
          zakDenom (-N) N (zakOmega gamma) =
        -(Complex.I * (((b - (N : ℝ)) * Real.cot ((N : ℝ) * Real.pi * gamma) : ℝ) : ℂ)) := by
    rw [hnum, zakOmega_zpow_neg_sub_zpow_eq, zakDenom_center_eq, Real.cot_eq_cos_div_sin]
    generalize Real.sin ((N : ℝ) * Real.pi * gamma) = s at hsinC ⊢
    push_cast at hsinC ⊢
    field_simp
  rw [zakAffineRoot_apply, neg_zakOmega_div_one_sub_eq hsin1, hsec]
  push_cast
  ring

/-- Nondegenerate center-region zero characterization: for `b > 1`, `x ∈ centerRegion b`,
`γ ∈ (0, 1)`, and `sin(N π γ) ≠ 0`, `(Z_{1/b} Q_2)(x, γ) = 0` if and only if `x = 1 / 2` and
`IsZakCotangentRoot b γ`. -/
theorem zakParam_cardinalBSplineTwo_eq_zero_on_center_iff_of_sin_ne_zero {b x gamma : ℝ}
    (hb : 1 < b) (hx : x ∈ centerRegion b) (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1)
    (hsinN : Real.sin ((Gabor.roundInt b : ℝ) * Real.pi * gamma) ≠ 0) :
    zakParamCardinalBSplineTwo b x gamma = 0 ↔
      x = 1 / 2 ∧ IsZakCotangentRoot b gamma := by
  obtain ⟨hl, hn⟩ := ellIdx_nIdx_eq_on_centerRegion hx
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [mem_centerRegion_iff] at hx
    exact ⟨(abs_nonneg _).trans hx.1,
      hx.2.trans_le (by linarith [abs_nonneg (Gabor.signedFract b)])⟩
  have hden : zakDenom (ellIdx b x) (nIdx b x) (zakOmega gamma) ≠ 0 := by
    rw [hl, hn]
    exact zakDenom_center_ne_zero_of_sin_ne_zero hsinN
  have hsin1 : Real.sin (Real.pi * gamma) ≠ 0 := sin_pi_mul_ne_zero_of_mem_Ioo hgamma
  rw [zakParam_cardinalBSplineTwo_eq_zero_iff_eq_zakAffineRoot hb hxIco hgamma hden, hl, hn,
    zakAffineRoot_center_eq b hsin1 hsinN, Complex.ext_iff, isZakCotangentRoot_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by linarith, hsin1, hsinN, by linarith⟩
  · rintro ⟨rfl, _, _, hcot⟩
    exact ⟨by norm_num, by linarith⟩

/-! ### 4. Half-integer reduction of Eq. (6) (`main.tex:426-446`) -/

private lemma roundInt_ge_two_of_three_halves_le {b : ℝ} (hb : 3 / 2 ≤ b) :
    2 ≤ Gabor.roundInt b := by
  rw [Gabor.roundInt_apply, Int.le_floor]
  push_cast; linarith

/-- Half-integer reduction of the cotangent root condition: when `b ≥ 3 / 2`,
`Gabor.signedFract b = -1 / 2`, and `γ ∈ (0, 1)`, `IsZakCotangentRoot b γ` holds if and only if
`γ = k / (N - 1)` for some `k : ℤ` with `N - 1 ∤ k`, where `N = Gabor.roundInt b`. -/
theorem isZakCotangentRoot_iff_of_signedFract_eq_neg_half {b gamma : ℝ} (hb : 3 / 2 ≤ b)
    (hε : Gabor.signedFract b = -(1 / 2 : ℝ)) (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    IsZakCotangentRoot b gamma ↔
      ∃ k : ℤ, ¬ ((Gabor.roundInt b - 1) ∣ k) ∧
        gamma = (k : ℝ) / ((Gabor.roundInt b : ℝ) - 1) := by
  set N : ℤ := Gabor.roundInt b
  have hN_ge : 2 ≤ N := roundInt_ge_two_of_three_halves_le hb
  have hN_ne : N ≠ 0 := by omega
  have hN1_ne : N - 1 ≠ 0 := by omega
  have hsin1 : Real.sin (Real.pi * gamma) ≠ 0 := sin_pi_mul_ne_zero_of_mem_Ioo hgamma
  have hbN : b - (N : ℝ) = -(1 / 2 : ℝ) := by
    have h := (Gabor.roundInt_add_signedFract b).symm
    linarith
  have hcot_sub : ∀ (hsN : Real.sin ((N : ℝ) * Real.pi * gamma) ≠ 0),
      (1 / 2 : ℝ) * Real.cot (Real.pi * gamma) +
          (b - (N : ℝ)) * Real.cot ((N : ℝ) * Real.pi * gamma) =
        Real.sin (((N - 1 : ℤ) : ℝ) * Real.pi * gamma) /
          (2 * Real.sin (Real.pi * gamma) * Real.sin ((N : ℝ) * Real.pi * gamma)) := by
    intro hsN
    have hsub_arg :
        ((N - 1 : ℤ) : ℝ) * Real.pi * gamma =
          (N : ℝ) * Real.pi * gamma - Real.pi * gamma := by
      push_cast; ring
    rw [hbN, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, hsub_arg, Real.sin_sub]
    generalize Real.sin (Real.pi * gamma) = s1,
      Real.sin ((N : ℝ) * Real.pi * gamma) = sN at hsin1 hsN ⊢
    field_simp
    ring
  rw [isZakCotangentRoot_iff]
  constructor
  · rintro ⟨_, hsinN, heq⟩
    rw [hcot_sub hsinN, div_eq_zero_iff] at heq
    have hden_ne : 2 * Real.sin (Real.pi * gamma) * Real.sin ((N : ℝ) * Real.pi * gamma) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hsin1) hsinN
    have hsinN1 : Real.sin (((N - 1 : ℤ) : ℝ) * Real.pi * gamma) = 0 :=
      heq.resolve_right hden_ne
    obtain ⟨k, hk_ndvd, hγ⟩ :=
      (sin_int_mul_pi_mul_eq_zero_iff_not_dvd_of_mem_Ioo hN1_ne hgamma).mp hsinN1
    exact ⟨k, hk_ndvd, by simpa only [Int.cast_sub, Int.cast_one] using hγ⟩
  · rintro ⟨k, hk_ndvd, hγ⟩
    have hγ' : gamma = (k : ℝ) / ((N - 1 : ℤ) : ℝ) := by
      simpa only [Int.cast_sub, Int.cast_one] using hγ
    have hsinN : Real.sin ((N : ℝ) * Real.pi * gamma) ≠ 0 := by
      intro h0
      obtain ⟨j, hj⟩ := (sin_int_mul_pi_mul_eq_zero_iff hN_ne gamma).mp h0
      have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN_ne
      have hN1R : ((N - 1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN1_ne
      have hcrossR : (k : ℝ) * (N : ℝ) = (j : ℝ) * ((N - 1 : ℤ) : ℝ) := by
        have heq_div : (k : ℝ) / ((N - 1 : ℤ) : ℝ) = (j : ℝ) / (N : ℝ) := hγ'.symm.trans hj
        exact (div_eq_div_iff hN1R hNR).mp heq_div
      have hcross : k * N = j * (N - 1) := by exact_mod_cast hcrossR
      exact hk_ndvd ⟨j - k, by linear_combination hcross⟩
    have hsinN1 : Real.sin (((N - 1 : ℤ) : ℝ) * Real.pi * gamma) = 0 :=
      (sin_int_mul_pi_mul_eq_zero_iff_not_dvd_of_mem_Ioo hN1_ne hgamma).mpr ⟨k, hk_ndvd, hγ'⟩
    refine ⟨hsin1, hsinN, ?_⟩
    rw [hcot_sub hsinN, hsinN1, zero_div]

/-! ### 5. Complete zero-set characterization on $[0, 1)^2$ (`thm:zerosZak`, `main.tex:101-115`) -/

/-- Mutual exclusivity of the rational-frequency and cotangent-root zero families: at any
rational multiple `γ = k / N` (`N = Gabor.roundInt b`, `b ≥ 3 / 2`), `sin(N π γ) = 0`, so
`¬ IsZakCotangentRoot b γ`. -/
theorem not_exists_div_roundInt_and_isZakCotangentRoot {b gamma : ℝ} (hb : 3 / 2 ≤ b)
    (hdiv : ∃ k : ℤ, gamma = (k : ℝ) / (Gabor.roundInt b : ℝ)) :
    ¬ IsZakCotangentRoot b gamma := by
  have hN_ne : Gabor.roundInt b ≠ 0 := by
    have := roundInt_ge_two_of_three_halves_le hb
    omega
  intro hcot
  exact hcot.2.1 ((sin_int_mul_pi_mul_eq_zero_iff hN_ne gamma).mpr hdiv)

private lemma zakOmega_roundInt_eq_one_imp_exists_not_dvd {b gamma : ℝ} (hb : 3 / 2 ≤ b)
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) (hω : zakOmega gamma ^ Gabor.roundInt b = 1) :
    ∃ k : ℤ, ¬ (Gabor.roundInt b ∣ k) ∧ gamma = (k : ℝ) / (Gabor.roundInt b : ℝ) := by
  have hN_ne : Gabor.roundInt b ≠ 0 := by
    have := roundInt_ge_two_of_three_halves_le hb
    omega
  obtain ⟨k, hγ⟩ := (zakOmega_zpow_eq_one_iff hN_ne).mp hω
  exact (sin_int_mul_pi_mul_eq_zero_iff_not_dvd_of_mem_Ioo hN_ne hgamma).mp
    ((sin_int_mul_pi_mul_eq_zero_iff hN_ne gamma).mpr ⟨k, hγ⟩)

/-- Complete characterization of the zero set of `(Z_{1/b} Q_2)(x, γ)` on `[0, 1)²` for
`b ≥ 3 / 2`, `N = Gabor.roundInt b`, and `ε = Gabor.signedFract b`. -/
theorem zakParam_cardinalBSplineTwo_eq_zero_iff {b x gamma : ℝ} (hb : 3 / 2 ≤ b)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hgamma : gamma ∈ Set.Ico (0 : ℝ) 1) :
    zakParamCardinalBSplineTwo b x gamma = 0 ↔
      (x ∈ Set.Icc |Gabor.signedFract b| (1 - |Gabor.signedFract b|) ∧
          ∃ k : ℤ, ¬ (Gabor.roundInt b ∣ k) ∧
            gamma = (k : ℝ) / (Gabor.roundInt b : ℝ)) ∨
        (x = 1 / 2 ∧ IsZakCotangentRoot b gamma) := by
  have hb_gt1 : 1 < b := by linarith
  have hN_ne : Gabor.roundInt b ≠ 0 := by
    have := roundInt_ge_two_of_three_halves_le hb
    omega
  have hε_le : |Gabor.signedFract b| ≤ 1 / 2 := Gabor.abs_signedFract_le b
  constructor
  · intro h0
    rcases eq_or_lt_of_le hgamma.1 with rfl | hγ0
    · exact absurd h0 (zakParam_cardinalBSplineTwo_zero_ne_zero (by linarith) x)
    · have hIoo : gamma ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ0, hgamma.2⟩
      have hx_Icc : x ∈ Set.Icc |Gabor.signedFract b| (1 - |Gabor.signedFract b|) :=
        mem_Icc_of_zakParam_cardinalBSplineTwo_eq_zero hb hx hgamma h0
      rcases eq_or_lt_of_le hε_le with hhalf | hlt
      · have hε_neg := signedFract_eq_neg_half_of_abs_eq hhalf
        have hx_half : x = 1 / 2 := by
          have h1 := hx_Icc.1; have h2 := hx_Icc.2
          rw [hhalf] at h1 h2; linarith
        subst hx_half
        rcases (zakParam_cardinalBSplineTwo_half_eq_zero_iff hb hε_neg hIoo).mp h0 with hN1 | hN
        · exact Or.inr ⟨rfl,
            (isZakCotangentRoot_iff_of_signedFract_eq_neg_half hb hε_neg hIoo).mpr hN1⟩
        · exact Or.inl ⟨hx_Icc, hN⟩
      · rcases lt_or_eq_of_le hx_Icc.2 with hx_lt | hx_eq
        · have hxC : x ∈ centerRegion b := mem_centerRegion_iff.mpr ⟨hx_Icc.1, hx_lt⟩
          by_cases hsinN : Real.sin ((Gabor.roundInt b : ℝ) * Real.pi * gamma) = 0
          · exact Or.inl ⟨hx_Icc,
              (sin_int_mul_pi_mul_eq_zero_iff_not_dvd_of_mem_Ioo hN_ne hIoo).mp hsinN⟩
          · exact Or.inr
              ((zakParam_cardinalBSplineTwo_eq_zero_on_center_iff_of_sin_ne_zero
                hb_gt1 hxC hIoo hsinN).mp h0)
        · have hxR : x ∈ rightBoundaryRegion b :=
            mem_rightBoundaryRegion_iff.mpr ⟨hx_eq.ge, hx.2⟩
          obtain ⟨_, hω⟩ :=
            eq_one_sub_abs_of_zakParam_cardinalBSplineTwo_eq_zero_on_rightBoundary
              hb_gt1 hlt hxR hgamma h0
          exact Or.inl ⟨hx_Icc, zakOmega_roundInt_eq_one_imp_exists_not_dvd hb hIoo hω⟩
  · rintro (⟨hx_Icc, k, hk, rfl⟩ | ⟨rfl, hcot⟩)
    · exact zakParam_cardinalBSplineTwo_eq_zero_of_mem_Icc hb hk hx_Icc
    · have hγ0 : 0 < gamma := by
        rcases eq_or_lt_of_le hgamma.1 with rfl | hpos
        · exact absurd (by simp : Real.sin (Real.pi * 0) = 0) hcot.1
        · exact hpos
      have hIoo : gamma ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ0, hgamma.2⟩
      rcases eq_or_lt_of_le hε_le with hhalf | hlt
      · have hε_neg := signedFract_eq_neg_half_of_abs_eq hhalf
        exact (zakParam_cardinalBSplineTwo_half_eq_zero_iff hb hε_neg hIoo).mpr
          (Or.inl ((isZakCotangentRoot_iff_of_signedFract_eq_neg_half hb hε_neg hIoo).mp hcot))
      · have hhalf_C : (1 / 2 : ℝ) ∈ centerRegion b :=
          mem_centerRegion_iff.mpr ⟨hlt.le, by linarith⟩
        exact (zakParam_cardinalBSplineTwo_eq_zero_on_center_iff_of_sin_ne_zero
          hb_gt1 hhalf_C hIoo hcot.2.1).mpr ⟨rfl, hcot⟩

/-- Exact interval-zero characterization at rational frequencies `γ = k / N`: for `b ≥ 3 / 2`,
`x ∈ [0, 1)`, and `N ∤ k` (`N = Gabor.roundInt b`),
`(Z_{1/b} Q_2)(x, k / N) = 0 ↔ x ∈ [|ε|, 1 - |ε|]`. -/
theorem zakParam_cardinalBSplineTwo_eq_zero_iff_of_div_roundInt {b x : ℝ} {k : ℤ}
    (hb : 3 / 2 ≤ b) (hx : x ∈ Set.Ico (0 : ℝ) 1) (hk : ¬ (Gabor.roundInt b ∣ k)) :
    zakParamCardinalBSplineTwo b x ((k : ℝ) / (Gabor.roundInt b : ℝ)) = 0 ↔
      x ∈ Set.Icc |Gabor.signedFract b| (1 - |Gabor.signedFract b|) := by
  constructor
  · intro h0
    set N : ℤ := Gabor.roundInt b
    have hN_ge : 2 ≤ N := roundInt_ge_two_of_three_halves_le hb
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    let q : ℤ := k / N
    let r : ℤ := k % N
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
    have hrN : r < N := Int.emod_lt_of_pos k (by omega)
    have hγ_eq : (k : ℝ) / (N : ℝ) = (r : ℝ) / (N : ℝ) + (q : ℝ) := by
      have hk_eq : k = N * q + r := by dsimp only [q, r]; rw [Int.mul_ediv_add_emod]
      have hk_eqR : (k : ℝ) = (N : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hk_eq
      field_simp [hN_ne]; linarith
    have hshift :
        zakParamCardinalBSplineTwo b x ((k : ℝ) / (N : ℝ)) =
          zakParamCardinalBSplineTwo b x ((r : ℝ) / (N : ℝ)) := by
      rw [hγ_eq, zakParam_cardinalBSplineTwo_apply, zakParam_add_int_right,
        ← zakParam_cardinalBSplineTwo_apply]
    have hr_Ico : (r : ℝ) / (N : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (by exact_mod_cast hr0) (by exact_mod_cast (by omega : 0 ≤ N)),
        (div_lt_one (by exact_mod_cast (by omega : 0 < N))).mpr (by exact_mod_cast hrN)⟩
    exact mem_Icc_of_zakParam_cardinalBSplineTwo_eq_zero hb hx hr_Ico (hshift ▸ h0)
  · exact zakParam_cardinalBSplineTwo_eq_zero_of_mem_Icc hb hk

/-- Isolated-zero characterization: when `IsZakCotangentRoot b γ` holds for `b ≥ 3 / 2` and
`(x, γ) ∈ [0, 1)²`, `(Z_{1/b} Q_2)(x, γ) = 0 ↔ x = 1 / 2`. -/
theorem zakParam_cardinalBSplineTwo_eq_zero_iff_of_isZakCotangentRoot {b x gamma : ℝ}
    (hb : 3 / 2 ≤ b) (hx : x ∈ Set.Ico (0 : ℝ) 1) (hgamma : gamma ∈ Set.Ico (0 : ℝ) 1)
    (hcot : IsZakCotangentRoot b gamma) :
    zakParamCardinalBSplineTwo b x gamma = 0 ↔ x = 1 / 2 := by
  rw [zakParam_cardinalBSplineTwo_eq_zero_iff hb hx hgamma]
  constructor
  · rintro (⟨_, k, _, hγ⟩ | ⟨hx_eq, _⟩)
    · exact absurd hcot (not_exists_div_roundInt_and_isZakCotangentRoot hb ⟨k, hγ⟩)
    · exact hx_eq
  · rintro rfl
    exact Or.inr ⟨rfl, hcot⟩

/-- Uniqueness of the isolated zero `x = 1 / 2` in `[0, 1)` when `IsZakCotangentRoot b γ` holds
for `b ≥ 3 / 2` and `γ ∈ [0, 1)`. -/
theorem existsUnique_mem_Ico_zakParam_cardinalBSplineTwo_eq_zero_of_isZakCotangentRoot
    {b gamma : ℝ} (hb : 3 / 2 ≤ b) (hgamma : gamma ∈ Set.Ico (0 : ℝ) 1)
    (hcot : IsZakCotangentRoot b gamma) :
    ∃! x : ℝ, x ∈ Set.Ico (0 : ℝ) 1 ∧ zakParamCardinalBSplineTwo b x gamma = 0 := by
  refine ⟨1 / 2, ⟨by norm_num, ?_⟩, fun y ⟨hy, h0⟩ ↦ ?_⟩
  · exact (zakParam_cardinalBSplineTwo_eq_zero_iff_of_isZakCotangentRoot
      hb (by norm_num) hgamma hcot).mpr rfl
  · exact (zakParam_cardinalBSplineTwo_eq_zero_iff_of_isZakCotangentRoot hb hy hgamma hcot).mp h0

/-! ### 6. Concrete witnesses across `ε = -1 / 2`, `0 < |ε| < 1 / 2`, and `ε = 0` -/

private lemma isZakCotangentRoot_half_of_roundInt_eq_three {b : ℝ} (hN : Gabor.roundInt b = 3) :
    IsZakCotangentRoot b (1 / 2) := by
  have h1 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  have h3 : (3 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
  rw [isZakCotangentRoot_iff, hN]
  push_cast
  rw [h1, h3, Real.sin_add_pi, Real.sin_pi_div_two, Real.cot_eq_cos_div_sin,
    Real.cot_eq_cos_div_sin, Real.cos_add_pi, Real.cos_pi_div_two]
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num

/-- Concrete cotangent-root witness at half-integer dilation (`b = 5 / 2`, `ε = -1 / 2`, `N = 3`):
`IsZakCotangentRoot (5 / 2) (1 / 2)`. -/
theorem isZakCotangentRoot_five_halves_half : IsZakCotangentRoot (5 / 2) (1 / 2) := by
  apply isZakCotangentRoot_half_of_roundInt_eq_three
  rw [Gabor.roundInt_apply, Int.floor_eq_iff]
  norm_num

/-- Concrete cotangent-root witness with `0 < |ε| < 1 / 2` (`b = 11 / 4`, `|ε| = 1 / 4`, `N = 3`):
`IsZakCotangentRoot (11 / 4) (1 / 2)`. -/
theorem isZakCotangentRoot_eleven_fourths_half : IsZakCotangentRoot (11 / 4) (1 / 2) := by
  apply isZakCotangentRoot_half_of_roundInt_eq_three
  rw [Gabor.roundInt_apply, Int.floor_eq_iff]
  norm_num

/-- Concrete isolated-zero evaluation `(Z_{4/11} Q_2)(1/2, 1/2) = 0` at `b = 11 / 4`. -/
theorem zakParam_cardinalBSplineTwo_eleven_fourths_half_half :
    zakParamCardinalBSplineTwo (11 / 4) (1 / 2) (1 / 2) = 0 :=
  (zakParam_cardinalBSplineTwo_eq_zero_iff_of_isZakCotangentRoot
    (by norm_num) (by norm_num) (by norm_num) isZakCotangentRoot_eleven_fourths_half).mpr rfl

/-- Concrete cotangent-root witness at integer dilation (`b = 3`, `ε = 0`, `N = 3`):
`IsZakCotangentRoot 3 (1 / 2)`. -/
theorem isZakCotangentRoot_three_half : IsZakCotangentRoot 3 (1 / 2) := by
  apply isZakCotangentRoot_half_of_roundInt_eq_three
  rw [Gabor.roundInt_apply, Int.floor_eq_iff]
  norm_num

/-- Concrete cotangent-root witness with nonvanishing cotangent summands (`b = 7 / 2`, `N = 4`,
`γ = 1 / 3`, where `cot(π / 3) = cot(4π / 3) = 1 / √3 ≠ 0`). -/
theorem isZakCotangentRoot_seven_halves_one_third : IsZakCotangentRoot (7 / 2) (1 / 3) := by
  have hN : Gabor.roundInt (7 / 2 : ℝ) = 4 := by
    rw [Gabor.roundInt_apply, Int.floor_eq_iff]
    norm_num
  have hε : Gabor.signedFract (7 / 2 : ℝ) = -(1 / 2 : ℝ) := by
    rw [Gabor.signedFract_apply, hN]
    norm_num
  rw [isZakCotangentRoot_iff_of_signedFract_eq_neg_half (by norm_num) hε (by norm_num)]
  refine ⟨1, ?_, ?_⟩
  · rw [hN]; omega
  · rw [hN]; norm_num

end Papers.arxiv_2609_00481
