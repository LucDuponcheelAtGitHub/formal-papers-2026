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

public import PaperLib.Analysis.Gabor.CardinalBSpline

/-!
# Closed-Form Zak Transform and Region Decomposition of $Q_2$

Formalization of the parameterized Zak transform $Z_\lambda f$, the closed-form formula for
$(Z_{1/b} Q_2)(x, \gamma)$ on $[0, 1) \times (0, 1)$, the region partition of $[0, 1)$ into
$I_\epsilon$, $I_\epsilon^-$, and $I_\epsilon^+$, the existence of whole-interval roots at
$\gamma = k / R(b)$ ($k \not\equiv 0 \pmod{R(b)}$), and the affine root formula.

## Main declarations

- Parameterized Zak transform (`Papers.arxiv_2609_00481`): `zakParam`, `zakParam_def`,
  `zakParam_apply`, `zakParam_add_int_left`, `zakParam_add_int_right`, `zakParam_comp_neg`,
  `zakParam_neg_left_of_even`, `continuous_zakParam`, `zakParamCardinalBSplineTwo`,
  `zakParam_cardinalBSplineTwo_def`, `zakParam_cardinalBSplineTwo_apply`,
  `zakParam_cardinalBSplineTwo_eq_mul_zakTransform`.
- Closed-form indices, phase, and formula: `ellIdx`, `ellIdx_def`, `ellIdx_apply`, `nIdx`,
  `nIdx_def`, `nIdx_apply`, `zakOmega`, `zakOmega_def`, `zakOmega_apply`, `zakOmega_ne_zero`,
  `norm_zakOmega`, `zakOmega_eq_one_iff`, `zakOmega_ne_one_of_mem_Ioo`,
  `zakOmega_zpow_nat_eq_one_iff`, `zakParam_cardinalBSplineTwo_eq` (`lem:zakexpr`).
- Region decomposition: `centerRegion`, `centerRegion_def`, `leftBoundaryRegion`,
  `leftBoundaryRegion_def`, `rightBoundaryRegion`, `rightBoundaryRegion_def`,
  `epsRegions_partition`, `epsRegions_pairwiseDisjoint`, `ellIdx_nIdx_eq_on_centerRegion`,
  `ellIdx_nIdx_eq_on_leftBoundaryRegion`, `ellIdx_nIdx_eq_on_rightBoundaryRegion`.
- Degeneracy, interval zeros, and affine root: `zakDenom`, `zakDenom_def`, `zakDenom_apply`,
  `zakDenom_eq_zero_iff`, `zakDenom_ne_zero_of_coprime`,
  `zakParam_cardinalBSplineTwo_eq_zero_of_mem_Icc`,
  `zakParam_cardinalBSplineTwo_eq_zero_of_mem_center` (`lem:zerosZak1`), `zakAffineRoot`,
  `zakAffineRoot_def`, `zakAffineRoot_apply`,
  `zakParam_cardinalBSplineTwo_eq_zero_iff_eq_zakAffineRoot`.

## Source correspondence

From `arXiv:2609.00481`:
- `main.tex:139-149` (Definition, Zak transform $Z_\lambda f$): `zakParam`,
  `zakParam_add_int_left`, `zakParam_add_int_right`.
- `main.tex:192-202`: `ellIdx`, `nIdx`, `zakOmega`,
  `zakParam_cardinalBSplineTwo_eq`.
- `main.tex:231-237` and `epsregions.tex:2-74`:
  `centerRegion`, `leftBoundaryRegion`, `rightBoundaryRegion`, `epsRegions_partition`,
  `ellIdx_nIdx_eq_on_*`, `zakDenom_eq_zero_iff`, `zakDenom_ne_zero_of_coprime`.
- `main.tex:243-245`: `zakParam_cardinalBSplineTwo_eq_zero_of_mem_center`,
  `zakParam_cardinalBSplineTwo_eq_zero_of_mem_Icc`.
- `main.tex:262-265`: `zakAffineRoot`,
  `zakParam_cardinalBSplineTwo_eq_zero_iff_eq_zakAffineRoot`.

## Formalization Notes

None for the items formalized in this module.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology PaperLib

namespace Papers.arxiv_2609_00481

/-! ### 1. Parameterized Zak transform $Z_\lambda$ -/

/-- Parameterized Zak transform `(Z_λ f)(x, γ) = √λ ∑_{k ∈ ℤ} f(λ(x - k)) e^{2π i k γ}`
expressed in terms of `Gabor.zakTransform`. -/
def zakParam (lam : ℝ) (f : ℝ → ℂ) (x gamma : ℝ) : ℂ :=
  ((Real.sqrt lam : ℝ) : ℂ) * Gabor.zakTransform (fun s ↦ f (lam * s)) x gamma

/-- Definitional equation for `zakParam`. -/
theorem zakParam_def (lam : ℝ) (f : ℝ → ℂ) (x gamma : ℝ) :
    zakParam lam f x gamma =
      ((Real.sqrt lam : ℝ) : ℂ) * Gabor.zakTransform (fun s ↦ f (lam * s)) x gamma := by rfl

/-- Evaluation formula for `zakParam`. -/
@[simp, grind =] theorem zakParam_apply (lam : ℝ) (f : ℝ → ℂ) (x gamma : ℝ) :
    zakParam lam f x gamma =
      ((Real.sqrt lam : ℝ) : ℂ) * Gabor.zakTransform (fun s ↦ f (lam * s)) x gamma := by rfl

/-- Quasi-periodicity of `zakParam` under integer shifts in `x`:
`Z_λ f (x + m, γ) = e^{2π i m γ} Z_λ f (x, γ)`. -/
theorem zakParam_add_int_left (lam : ℝ) (f : ℝ → ℂ) (x gamma : ℝ) (m : ℤ) :
    zakParam lam f (x + m) gamma =
      Complex.exp (2 * Real.pi * Complex.I * m * gamma) * zakParam lam f x gamma := by
  simp only [zakParam_apply, Gabor.zakTransform_add_int_left]; ring

/-- Unit-shift quasi-periodicity `Z_λ f (x + 1, γ) = e^{2π i γ} Z_λ f (x, γ)`. -/
theorem zakParam_add_one_left (lam : ℝ) (f : ℝ → ℂ) (x gamma : ℝ) :
    zakParam lam f (x + 1) gamma =
      Complex.exp (2 * Real.pi * Complex.I * gamma) * zakParam lam f x gamma := by
  simpa using zakParam_add_int_left lam f x gamma 1

/-- Periodicity of `zakParam` under integer shifts in `γ`:
`Z_λ f (x, γ + n) = Z_λ f (x, γ)`. -/
theorem zakParam_add_int_right (lam : ℝ) (f : ℝ → ℂ) (x gamma : ℝ) (n : ℤ) :
    zakParam lam f x (gamma + n) = zakParam lam f x gamma := by
  simp only [zakParam_apply, Gabor.zakTransform_add_int_right]

/-- Reflection identity `(Z_λ (f ∘ (-·)))(x, γ) = (Z_λ f)(-x, -γ)`. -/
theorem zakParam_comp_neg (lam : ℝ) (f : ℝ → ℂ) (x gamma : ℝ) :
    zakParam lam (fun s ↦ f (-s)) x gamma = zakParam lam f (-x) (-gamma) := by
  simp only [zakParam_apply]; congr 1
  simpa only [mul_neg] using Gabor.zakTransform_comp_neg (fun s ↦ f (lam * s)) x gamma

/-- Parity of `zakParam` for even windows: `(Z_λ f)(-x, γ) = (Z_λ f)(x, -γ)`. -/
theorem zakParam_neg_left_of_even {lam : ℝ} {f : ℝ → ℂ} (heven : ∀ s : ℝ, f (-s) = f s)
    (x gamma : ℝ) : zakParam lam f (-x) gamma = zakParam lam f x (-gamma) := by
  simp only [zakParam_apply]; congr 1
  exact Gabor.zakTransform_neg_left_of_even (fun s ↦ by simpa [mul_neg] using heven (lam * s))
    x gamma

/-- Joint continuity of `(x, γ) ↦ (Z_λ f)(x, γ)` for continuous `f ∈ W(L∞, ℓ¹)` and `λ > 0`. -/
theorem continuous_zakParam {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℂ}
    (hcont : Continuous f) (hf : Gabor.MemWienerShiftSpace f) :
    Continuous (fun p : ℝ × ℝ ↦ zakParam lam f p.1 p.2) := by
  have hmem : Gabor.MemWienerShiftSpace (fun s ↦ f (lam * s)) := by
    simpa only [div_inv_eq_mul, mul_comm _ lam] using hf.comp_div (inv_pos.mpr hlam).ne'
  exact continuous_const.mul
    (hmem.continuous_zakTransform (hcont.comp (continuous_const.mul continuous_id)))

/-- Normalized Zak transform `(Z_{1/b} Q_2)(x, γ)` of the second-order cardinal B-spline. -/
def zakParamCardinalBSplineTwo (b x gamma : ℝ) : ℂ :=
  zakParam (1 / b) (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) x gamma

/-- Definitional equation for `zakParamCardinalBSplineTwo`. -/
theorem zakParam_cardinalBSplineTwo_def (b x gamma : ℝ) :
    zakParamCardinalBSplineTwo b x gamma =
      zakParam (1 / b) (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) x gamma := by rfl

/-- Evaluation formula for `zakParamCardinalBSplineTwo`. -/
@[simp, grind =] theorem zakParam_cardinalBSplineTwo_apply (b x gamma : ℝ) :
    zakParamCardinalBSplineTwo b x gamma =
      zakParam (1 / b) (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) x gamma := by rfl

/-- Bridge between `(Z_{1/b} Q_2)(x, γ)` and `Gabor.zakTransform` of `s ↦ Q_2(s / b)`. -/
theorem zakParam_cardinalBSplineTwo_eq_mul_zakTransform (b x gamma : ℝ) :
    zakParamCardinalBSplineTwo b x gamma =
      ((Real.sqrt (1 / b) : ℝ) : ℂ) *
        Gabor.zakTransform (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) x gamma := by
  rw [zakParam_cardinalBSplineTwo_apply, zakParam_apply]; congr 2; ext s; rw [one_div_mul_eq_div]

/-! ### 2. Index bounds, unimodular phase $\omega$, and Lemma `lem:zakexpr` -/

/-- Lower summation index `ℓ(x) = ⌈-(x + b)⌉` for `(Z_{1/b} Q_2)(x, γ)`. -/
def ellIdx (b x : ℝ) : ℤ := ⌈-(x + b)⌉

/-- Definitional equation for `ellIdx`. -/
theorem ellIdx_def (b x : ℝ) : ellIdx b x = ⌈-(x + b)⌉ := by rfl

/-- Evaluation formula for `ellIdx`. -/
@[simp, grind =] theorem ellIdx_apply (b x : ℝ) : ellIdx b x = ⌈-(x + b)⌉ := by rfl

/-- Upper summation index `n(x) = ⌈b - x⌉` for `(Z_{1/b} Q_2)(x, γ)`. -/
def nIdx (b x : ℝ) : ℤ := ⌈b - x⌉

/-- Definitional equation for `nIdx`. -/
theorem nIdx_def (b x : ℝ) : nIdx b x = ⌈b - x⌉ := by rfl

/-- Evaluation formula for `nIdx`. -/
@[simp, grind =] theorem nIdx_apply (b x : ℝ) : nIdx b x = ⌈b - x⌉ := by rfl

/-- Unimodular Zak phase `ω(γ) = exp (-2π i γ)`. -/
def zakOmega (gamma : ℝ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * gamma))

/-- Definitional equation for `zakOmega`. -/
theorem zakOmega_def (gamma : ℝ) :
    zakOmega gamma = Complex.exp (-(2 * Real.pi * Complex.I * gamma)) := by rfl

/-- Evaluation formula for `zakOmega`. -/
@[simp, grind =] theorem zakOmega_apply (gamma : ℝ) :
    zakOmega gamma = Complex.exp (-(2 * Real.pi * Complex.I * gamma)) := by rfl

/-- Nonvanishing of `zakOmega γ`. -/
theorem zakOmega_ne_zero (gamma : ℝ) : zakOmega gamma ≠ 0 := Complex.exp_ne_zero _

/-- Unit modulus `‖zakOmega γ‖ = 1`. -/
theorem norm_zakOmega (gamma : ℝ) : ‖zakOmega gamma‖ = 1 := by
  rw [zakOmega_apply,
    show -(2 * (Real.pi : ℂ) * Complex.I * (gamma : ℂ)) =
      ((-(2 * Real.pi * gamma) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Integer power law `zakOmega γ ^ k = exp (-2π i k γ)` for `k : ℤ`. -/
theorem zakOmega_zpow (gamma : ℝ) (k : ℤ) :
    zakOmega gamma ^ k = Complex.exp (-(2 * Real.pi * Complex.I * k * gamma)) := by
  rw [zakOmega_apply, ← Complex.exp_int_mul]; congr 1; ring

/-- Natural power law `zakOmega γ ^ n = exp (-2π i n γ)` for `n : ℕ`. -/
theorem zakOmega_pow (gamma : ℝ) (n : ℕ) :
    zakOmega gamma ^ n = Complex.exp (-(2 * Real.pi * Complex.I * n * gamma)) := by
  simpa using zakOmega_zpow gamma n

/-- Characterization of `zakOmega γ = 1` on `ℝ`: `γ ∈ ℤ`. -/
theorem zakOmega_eq_one_iff_exists_int (gamma : ℝ) :
    zakOmega gamma = 1 ↔ ∃ k : ℤ, gamma = (k : ℝ) := by
  rw [zakOmega_apply, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hC : (gamma : ℂ) = ((-k : ℤ) : ℂ) := by
      apply mul_left_cancel₀ hpi
      push_cast; linear_combination -hk
    exact Complex.ofReal_injective (by simpa using hC)
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    push_cast; ring

/-- On `[0, 1)`, `zakOmega γ = 1 ↔ γ = 0`. -/
theorem zakOmega_eq_one_iff {gamma : ℝ} (hgamma : gamma ∈ Set.Ico (0 : ℝ) 1) :
    zakOmega gamma = 1 ↔ gamma = 0 := by
  rw [zakOmega_eq_one_iff_exists_int]
  constructor
  · rintro ⟨k, rfl⟩
    have hk0 : 0 ≤ k := by exact_mod_cast hgamma.1
    have hk1 : k < 1 := by exact_mod_cast hgamma.2
    have : k = 0 := by omega
    simp [this]
  · intro h0; subst h0; exact ⟨0, by simp⟩

/-- For `γ ∈ (0, 1)`, `zakOmega γ ≠ 1`. -/
theorem zakOmega_ne_one_of_mem_Ioo {gamma : ℝ} (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    zakOmega gamma ≠ 1 :=
  mt (zakOmega_eq_one_iff (Set.Ioo_subset_Ico_self hgamma)).mp hgamma.1.ne'

/-- Root-of-unity characterization `zakOmega γ ^ n = 1 ↔ ∃ k : ℤ, γ = k / n` for `n > 0`. -/
theorem zakOmega_pow_eq_one_iff {gamma : ℝ} {n : ℕ} (hn : 0 < n) :
    zakOmega gamma ^ n = 1 ↔ ∃ k : ℤ, gamma = (k : ℝ) / (n : ℝ) := by
  rw [zakOmega_pow, Complex.exp_eq_one_iff]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hC : ((n : ℂ) * (gamma : ℂ)) = ((-k : ℤ) : ℂ) := by
      apply mul_left_cancel₀ hpi
      push_cast; linear_combination -hk
    have hR : (n : ℝ) * gamma = (-k : ℤ) := Complex.ofReal_injective (by simpa using hC)
    field_simp [hnR]; linarith
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast; field_simp [hnC]

/-- Integer-power root-of-unity characterization `zakOmega γ ^ n = 1 ↔ ∃ k : ℤ, γ = k / n`. -/
theorem zakOmega_zpow_eq_one_iff {gamma : ℝ} {n : ℤ} (hn : n ≠ 0) :
    zakOmega gamma ^ n = 1 ↔ ∃ k : ℤ, gamma = (k : ℝ) / (n : ℝ) := by
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
    have hm0 : 0 < m := by omega
    have hnm : n = -(m : ℤ) := by omega
    rw [hnm, zpow_neg, zpow_natCast, inv_eq_one, zakOmega_pow_eq_one_iff hm0]
    constructor
    · rintro ⟨k, rfl⟩; refine ⟨-k, ?_⟩; push_cast; ring
    · rintro ⟨k, rfl⟩; refine ⟨-k, ?_⟩; push_cast; ring
  · exact absurd rfl hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
    have hm0 : 0 < m := by omega
    simpa only [zpow_natCast, Int.cast_natCast] using zakOmega_pow_eq_one_iff (gamma := gamma) hm0

private lemma one_sub_zakOmega_sq_mul_arithGeom (omega a d : ℂ) (N : ℕ) :
    (1 - omega) ^ 2 * (∑ j ∈ Finset.range N, (a + (j : ℂ) * d) * omega ^ j) =
      (1 - omega) * (a - (a + (N : ℂ) * d) * omega ^ N) + d * omega * (1 - omega ^ N) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, pow_succ]
    ring

private lemma zakTransform_cardinalBSplineC_two_finite_sum {b x gamma : ℝ} (hb : 1 < b)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Gabor.zakTransform (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) x gamma =
      (∑ k ∈ Finset.Ico (ellIdx b x) 0,
          ((1 + (x + (k : ℝ)) / b : ℝ) : ℂ) * zakOmega gamma ^ k) +
        (∑ k ∈ Finset.Ico 0 (nIdx b x),
          ((1 - (x + (k : ℝ)) / b : ℝ) : ℂ) * zakOmega gamma ^ k) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hl_le : ellIdx b x ≤ -1 := by
    rw [ellIdx_apply, Int.ceil_le]
    push_cast; linarith [hx.1]
  have hn_ge : 1 ≤ nIdx b x := by
    rw [nIdx_apply, Int.le_ceil_iff]
    push_cast; linarith [hx.2]
  have hvan : ∀ k ∉ Finset.Ico (ellIdx b x) (nIdx b x),
      Gabor.centeredBSpline 2 ((x + (k : ℝ)) / b) = 0 := fun k hk ↦ by
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    refine Gabor.centeredBSpline_eq_zero_of_notMem_Ioo (N := 2) (by omega) fun hmem ↦ ?_
    rw [Set.mem_Ioo, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
      show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num] at hmem
    rcases hk with hlt | hge
    · have hk1 : (k : ℝ) + 1 ≤ (ellIdx b x : ℝ) := by exact_mod_cast Int.lt_iff_add_one_le.mp hlt
      have hce : (ellIdx b x : ℝ) < -(x + b) + 1 := Int.ceil_lt_add_one _
      have hlt_neg : (x + (k : ℝ)) / b < -1 := (div_lt_iff₀ hb_pos).mpr (by linarith)
      linarith [hmem.1]
    · have hce : b - x ≤ (nIdx b x : ℝ) := Int.le_ceil _
      have hk' : (nIdx b x : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      have hge_one : 1 ≤ (x + (k : ℝ)) / b := (le_div_iff₀ hb_pos).mpr (by linarith)
      linarith [hmem.2]
  have hneg : Gabor.zakTransform (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) x gamma =
      ∑ k ∈ Finset.Ico (ellIdx b x) (nIdx b x),
        (Gabor.centeredBSpline 2 ((x + (k : ℝ)) / b) : ℂ) * zakOmega gamma ^ k := by
    rw [Gabor.zakTransform_def, ← (Equiv.neg ℤ).tsum_eq]
    simp only [Equiv.neg_apply]
    have hcongr : ∀ k : ℤ,
        (Gabor.centeredBSpline 2 ((x - ((-k : ℤ) : ℝ)) / b) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * gamma) =
        (Gabor.centeredBSpline 2 ((x + (k : ℝ)) / b) : ℂ) * zakOmega gamma ^ k := fun k ↦ by
      simp only [Int.cast_neg, sub_neg_eq_add, zakOmega_zpow]
      congr 2; ring
    rw [tsum_congr hcongr]
    exact tsum_eq_sum fun k hk ↦ by simp [hvan k hk]
  have hsplit :
      ∑ k ∈ Finset.Ico (ellIdx b x) (nIdx b x),
          (Gabor.centeredBSpline 2 ((x + (k : ℝ)) / b) : ℂ) * zakOmega gamma ^ k =
        (∑ k ∈ Finset.Ico (ellIdx b x) 0,
            (Gabor.centeredBSpline 2 ((x + (k : ℝ)) / b) : ℂ) * zakOmega gamma ^ k) +
          ∑ k ∈ Finset.Ico 0 (nIdx b x),
            (Gabor.centeredBSpline 2 ((x + (k : ℝ)) / b) : ℂ) * zakOmega gamma ^ k := by
    rw [← Finset.Ico_union_Ico_eq_Ico (by omega : ellIdx b x ≤ 0) (by omega : 0 ≤ nIdx b x),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  rw [hneg, hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hk_ce : -(x + b) ≤ (ellIdx b x : ℝ) := Int.le_ceil _
    have hk_lo : (ellIdx b x : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk_hi : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk.2
    have hdiv_ge : -1 ≤ (x + (k : ℝ)) / b := (le_div_iff₀ hb_pos).mpr (by linarith)
    have hdiv_neg : (x + (k : ℝ)) / b < 0 := div_neg_of_neg_of_pos (by linarith [hx.2]) hb_pos
    rw [Gabor.centeredBSpline_two_eq_max, abs_of_neg hdiv_neg, sub_neg_eq_add,
      max_eq_right (by linarith)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hk_lo : 0 ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk_lt : (k : ℝ) < (nIdx b x : ℝ) := by exact_mod_cast hk.2
    have hce : (nIdx b x : ℝ) - 1 < b - x := by
      have := Int.ceil_lt_add_one (b - x); rw [← nIdx_apply] at this; linarith
    have hk1 : (k : ℝ) ≤ (nIdx b x : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hk.2
    have hdiv_nonneg : 0 ≤ (x + (k : ℝ)) / b := div_nonneg (by linarith [hx.1]) hb_pos.le
    have hdiv_lt : (x + (k : ℝ)) / b < 1 := (div_lt_one hb_pos).mpr (by linarith)
    rw [Gabor.centeredBSpline_two_eq_max, abs_of_nonneg hdiv_nonneg, max_eq_right (by linarith)]

/-- **Closed-form Zak transform of $Q_2$** (Lemma 1, Eq. (7), `main.tex:192-202`): for `b > 1` (in
particular `b ≥ 3 / 2`), `x ∈ [0, 1)`, and `γ ∈ (0, 1)`, writing `ω = e^{-2π i γ}`,
`ℓ = ⌈-(x + b)⌉`, and `n = ⌈b - x⌉`, we have `(Z_{1/b} Q_2)(x, γ)` equal to
`b^{-3/2} [((b+x+ℓ) ω^ℓ - 2x - (b-x-n) ω^n)/(1 - ω) + ω (ω^ℓ - 2 + ω^n)/(1 - ω)^2]`. -/
theorem zakParam_cardinalBSplineTwo_eq {b x gamma : ℝ} (hb : 1 < b)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    zakParamCardinalBSplineTwo b x gamma =
      ((b ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        ((((b + x + ellIdx b x : ℝ) : ℂ) * zakOmega gamma ^ ellIdx b x - 2 * (x : ℂ) -
              ((b - x - nIdx b x : ℝ) : ℂ) * zakOmega gamma ^ nIdx b x) / (1 - zakOmega gamma) +
          zakOmega gamma *
              (zakOmega gamma ^ ellIdx b x - 2 + zakOmega gamma ^ nIdx b x) /
            (1 - zakOmega gamma) ^ 2) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hω_ne_zero : zakOmega gamma ≠ 0 := zakOmega_ne_zero gamma
  have h1ω_ne : 1 - zakOmega gamma ≠ 0 := sub_ne_zero.mpr (zakOmega_ne_one_of_mem_Ioo hgamma).symm
  have hl_le : ellIdx b x ≤ -1 := by rw [ellIdx_apply, Int.ceil_le]; push_cast; linarith [hx.1]
  have hn_ge : 1 ≤ nIdx b x := by rw [nIdx_apply, Int.le_ceil_iff]; push_cast; linarith [hx.2]
  let l : ℤ := ellIdx b x
  let n : ℤ := nIdx b x
  let ω : ℂ := zakOmega gamma
  have hscale : ((Real.sqrt (1 / b) : ℝ) : ℂ) * (b : ℂ)⁻¹ = ((b ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
    rw [one_div, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg_one b,
      ← Real.rpow_neg hb_pos.le, ← Real.rpow_add hb_pos]
    congr 1; norm_num
  have hsum_l :
      (b : ℂ) * ∑ k ∈ Finset.Ico l 0, ((1 + (x + (k : ℝ)) / b : ℝ) : ℂ) * ω ^ k =
        ω ^ l * ∑ j ∈ Finset.range (-l).toNat,
          (((b + x + l : ℝ) : ℂ) + (j : ℂ) * 1) * ω ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k - l).toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨l + (j : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hkj : (k - l).toNat = k - l := by omega
      have hk_eq : k = l + ((k - l).toNat : ℤ) := by omega
      rw [show (x + (k : ℝ)) / b = (x + ((l + ((k - l).toNat : ℤ) : ℤ) : ℝ)) / b by rw [← hk_eq],
        show ω ^ k = ω ^ (l + ((k - l).toNat : ℤ)) by rw [← hk_eq],
        zpow_add₀ hω_ne_zero, zpow_natCast]
      have hkjC : ((k - l).toNat : ℂ) = (k : ℂ) - (l : ℂ) := by exact_mod_cast hkj
      have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
      push_cast; rw [hkjC]; field_simp [hbC]; ring
  have hsum_r :
      (b : ℂ) * ∑ k ∈ Finset.Ico 0 n, ((1 - (x + (k : ℝ)) / b : ℝ) : ℂ) * ω ^ k =
        ∑ j ∈ Finset.range n.toNat, (((b - x : ℝ) : ℂ) + (j : ℂ) * (-1)) * ω ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k.toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨(j : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hkj : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.1
      nth_rw 2 [← hkj]
      rw [zpow_natCast]
      have hkjC : (k.toNat : ℂ) = (k : ℂ) := by exact_mod_cast hkj
      have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
      push_cast; rw [hkjC]; field_simp [hbC]; ring
  have hcleared :
      (1 - ω) ^ 2 *
          ((b : ℂ) * Gabor.zakTransform (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) x gamma) =
        (1 - ω) * (((b + x + l : ℝ) : ℂ) * ω ^ l - 2 * (x : ℂ) -
            ((b - x - n : ℝ) : ℂ) * ω ^ n) +
          ω * (ω ^ l - 2 + ω ^ n) := by
    rw [zakTransform_cardinalBSplineC_two_finite_sum hb hx, mul_add, hsum_l, hsum_r, mul_add,
      ← mul_assoc ((1 - ω) ^ 2), mul_comm ((1 - ω) ^ 2) (ω ^ l), mul_assoc (ω ^ l),
      one_sub_zakOmega_sq_mul_arithGeom, one_sub_zakOmega_sq_mul_arithGeom]
    have hl_toNatZ : ((-l).toNat : ℤ) = -l := by omega
    have hn_toNatZ : (n.toNat : ℤ) = n := by omega
    have hl_toNat : ((-l).toNat : ℂ) = -(l : ℂ) := by exact_mod_cast hl_toNatZ
    have hn_toNat : (n.toNat : ℂ) = (n : ℂ) := by exact_mod_cast hn_toNatZ
    have hpow_l : ω ^ l * ω ^ (-l).toNat = 1 := by
      rw [← zpow_natCast ω, hl_toNatZ, ← zpow_add₀ hω_ne_zero, add_neg_cancel, zpow_zero]
    have hpow_n : ω ^ n.toNat = ω ^ n := by rw [← zpow_natCast ω, hn_toNatZ]
    rw [hl_toNat, hn_toNat, hpow_n]
    have hmul_l : ω ^ l * ((1 - ω) * (((b + x + l : ℝ) : ℂ) - (((b + x + l : ℝ) : ℂ) +
          -(l : ℂ) * 1) * ω ^ (-l).toNat) + 1 * ω * (1 - ω ^ (-l).toNat)) =
        (1 - ω) * (((b + x + l : ℝ) : ℂ) * ω ^ l - ((b + x : ℝ) : ℂ)) + ω * (ω ^ l - 1) := by
      calc ω ^ l * ((1 - ω) * (((b + x + l : ℝ) : ℂ) - (((b + x + l : ℝ) : ℂ) +
              -(l : ℂ) * 1) * ω ^ (-l).toNat) + 1 * ω * (1 - ω ^ (-l).toNat))
          = (1 - ω) * (((b + x + l : ℝ) : ℂ) * ω ^ l -
              ((b + x : ℝ) : ℂ) * (ω ^ l * ω ^ (-l).toNat)) +
              ω * (ω ^ l - ω ^ l * ω ^ (-l).toNat) := by push_cast; ring
        _ = (1 - ω) * (((b + x + l : ℝ) : ℂ) * ω ^ l - ((b + x : ℝ) : ℂ)) + ω * (ω ^ l - 1) := by
              rw [hpow_l, mul_one]
    rw [hmul_l]; push_cast; ring
  have hZ_eq :
      (b : ℂ) * Gabor.zakTransform (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) x gamma =
        (((b + x + l : ℝ) : ℂ) * ω ^ l - 2 * (x : ℂ) - ((b - x - n : ℝ) : ℂ) * ω ^ n) /
            (1 - ω) +
          ω * (ω ^ l - 2 + ω ^ n) / (1 - ω) ^ 2 := by
    dsimp only [ω] at hcleared ⊢
    apply mul_left_cancel₀ (pow_ne_zero 2 h1ω_ne)
    rw [hcleared]; field_simp [h1ω_ne]
  rw [zakParam_cardinalBSplineTwo_eq_mul_zakTransform]
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  rw [show ((Real.sqrt (1 / b) : ℝ) : ℂ) *
        Gabor.zakTransform (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) x gamma =
      (((Real.sqrt (1 / b) : ℝ) : ℂ) * (b : ℂ)⁻¹) *
        ((b : ℂ) * Gabor.zakTransform (fun s ↦ (Gabor.centeredBSpline 2 (s / b) : ℂ)) x gamma) by
      field_simp [hbC], hscale, hZ_eq]

/-! ### 3. Region decomposition (`fig:eps-regions`) and Lemma `lem:zerosZak1` -/

/-- Central interval `I_ε = [|ε|, 1 - |ε|)` where `(ℓ, n) = (-R(b), R(b))`. -/
def centerRegion (b : ℝ) : Set ℝ := Set.Ico |Gabor.signedFract b| (1 - |Gabor.signedFract b|)

/-- Definitional equation for `centerRegion`. -/
theorem centerRegion_def (b : ℝ) :
    centerRegion b = Set.Ico |Gabor.signedFract b| (1 - |Gabor.signedFract b|) := by rfl

/-- Membership characterization for `centerRegion`. -/
@[simp, grind =] theorem mem_centerRegion_iff {b x : ℝ} :
    x ∈ centerRegion b ↔ |Gabor.signedFract b| ≤ x ∧ x < 1 - |Gabor.signedFract b| := by rfl

/-- Left boundary interval `I_ε^- = [0, |ε|)` where `(ℓ, n) = (-⌊b⌋, ⌊b⌋ + 1)`. -/
def leftBoundaryRegion (b : ℝ) : Set ℝ := Set.Ico 0 |Gabor.signedFract b|

/-- Definitional equation for `leftBoundaryRegion`. -/
theorem leftBoundaryRegion_def (b : ℝ) :
    leftBoundaryRegion b = Set.Ico 0 |Gabor.signedFract b| := by rfl

/-- Membership characterization for `leftBoundaryRegion`. -/
@[simp, grind =] theorem mem_leftBoundaryRegion_iff {b x : ℝ} :
    x ∈ leftBoundaryRegion b ↔ 0 ≤ x ∧ x < |Gabor.signedFract b| := by rfl

/-- Right boundary interval `I_ε^+ = [1 - |ε|, 1)` where `(ℓ, n) = (-(⌊b⌋ + 1), ⌊b⌋)`. -/
def rightBoundaryRegion (b : ℝ) : Set ℝ := Set.Ico (1 - |Gabor.signedFract b|) 1

/-- Definitional equation for `rightBoundaryRegion`. -/
theorem rightBoundaryRegion_def (b : ℝ) :
    rightBoundaryRegion b = Set.Ico (1 - |Gabor.signedFract b|) 1 := by rfl

/-- Membership characterization for `rightBoundaryRegion`. -/
@[simp, grind =] theorem mem_rightBoundaryRegion_iff {b x : ℝ} :
    x ∈ rightBoundaryRegion b ↔ 1 - |Gabor.signedFract b| ≤ x ∧ x < 1 := by rfl

/-- Exact partition `I_ε^- ∪ I_ε ∪ I_ε^+ = [0, 1)`. -/
theorem epsRegions_partition (b : ℝ) :
    leftBoundaryRegion b ∪ centerRegion b ∪ rightBoundaryRegion b = Set.Ico 0 1 := by
  have h0 : 0 ≤ |Gabor.signedFract b| := abs_nonneg _
  have h12 : |Gabor.signedFract b| ≤ 1 / 2 := Gabor.abs_signedFract_le b
  ext x
  simp only [Set.mem_union, mem_leftBoundaryRegion_iff, mem_centerRegion_iff,
    mem_rightBoundaryRegion_iff, Set.mem_Ico]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hx1⟩
    by_cases hlt1 : x < |Gabor.signedFract b|
    · exact Or.inl (Or.inl ⟨hx0, hlt1⟩)
    · by_cases hlt2 : x < 1 - |Gabor.signedFract b|
      · exact Or.inl (Or.inr ⟨not_lt.mp hlt1, hlt2⟩)
      · exact Or.inr ⟨not_lt.mp hlt2, hx1⟩

/-- Pairwise disjointness of `I_ε^-`, `I_ε`, and `I_ε^+`. -/
theorem epsRegions_pairwiseDisjoint (b : ℝ) :
    Disjoint (leftBoundaryRegion b) (centerRegion b) ∧
      Disjoint (centerRegion b) (rightBoundaryRegion b) ∧
      Disjoint (leftBoundaryRegion b) (rightBoundaryRegion b) := by
  have h12 : |Gabor.signedFract b| ≤ 1 / 2 := Gabor.abs_signedFract_le b
  refine ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ ?_⟩ <;>
    simp only [mem_leftBoundaryRegion_iff, mem_centerRegion_iff, mem_rightBoundaryRegion_iff]
      at h1 h2 <;> linarith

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

/-- Constant index pair `(ℓ(x), n(x)) = (-R(b), R(b))` on `I_ε`. -/
theorem ellIdx_nIdx_eq_on_centerRegion {b x : ℝ} (hx : x ∈ centerRegion b) :
    ellIdx b x = -Gabor.roundInt b ∧ nIdx b x = Gabor.roundInt b := by
  rw [mem_centerRegion_iff] at hx
  have hb : b = (Gabor.roundInt b : ℝ) + Gabor.signedFract b :=
    (Gabor.roundInt_add_signedFract b).symm
  have hx1 : 0 ≤ x + Gabor.signedFract b := by linarith [hx.1, neg_abs_le (Gabor.signedFract b)]
  have hx2 : x + Gabor.signedFract b < 1 := by
    linarith [hx.2, le_abs_self (Gabor.signedFract b)]
  have hx3 : -1 < Gabor.signedFract b - x := by
    linarith [hx.2, neg_abs_le (Gabor.signedFract b)]
  have hx4 : Gabor.signedFract b - x ≤ 0 := by
    linarith [hx.1, le_abs_self (Gabor.signedFract b)]
  rw [ellIdx_apply, nIdx_apply, Int.ceil_eq_iff, Int.ceil_eq_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith

/-- Constant index pair `(ℓ(x), n(x)) = (-⌊b⌋, ⌊b⌋ + 1)` on `I_ε^-`. -/
theorem ellIdx_nIdx_eq_on_leftBoundaryRegion {b x : ℝ} (hx : x ∈ leftBoundaryRegion b) :
    ellIdx b x = -⌊b⌋ ∧ nIdx b x = ⌊b⌋ + 1 := by
  rw [mem_leftBoundaryRegion_iff] at hx
  have hε_mem := Gabor.mem_Ico_signedFract b
  have hb : b = (Gabor.roundInt b : ℝ) + Gabor.signedFract b :=
    (Gabor.roundInt_add_signedFract b).symm
  rcases le_or_gt 0 (Gabor.signedFract b) with hε | hε
  · have hfl : ⌊b⌋ = Gabor.roundInt b := floor_eq_roundInt_of_nonneg hε
    rw [abs_of_nonneg hε] at hx
    rw [ellIdx_apply, nIdx_apply, hfl, Int.ceil_eq_iff, Int.ceil_eq_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith [hε_mem.2]
  · have hfl : ⌊b⌋ = Gabor.roundInt b - 1 := floor_eq_roundInt_sub_one_of_neg hε
    rw [abs_of_neg hε] at hx
    rw [ellIdx_apply, nIdx_apply, hfl, Int.ceil_eq_iff, Int.ceil_eq_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith [hε_mem.1]

/-- Constant index pair `(ℓ(x), n(x)) = (-(⌊b⌋ + 1), ⌊b⌋)` on `I_ε^+`. -/
theorem ellIdx_nIdx_eq_on_rightBoundaryRegion {b x : ℝ} (hx : x ∈ rightBoundaryRegion b) :
    ellIdx b x = -(⌊b⌋ + 1) ∧ nIdx b x = ⌊b⌋ := by
  rw [mem_rightBoundaryRegion_iff] at hx
  have hε_mem := Gabor.mem_Ico_signedFract b
  have hb : b = (Gabor.roundInt b : ℝ) + Gabor.signedFract b :=
    (Gabor.roundInt_add_signedFract b).symm
  rcases le_or_gt 0 (Gabor.signedFract b) with hε | hε
  · have hfl : ⌊b⌋ = Gabor.roundInt b := floor_eq_roundInt_of_nonneg hε
    rw [abs_of_nonneg hε] at hx
    rw [ellIdx_apply, nIdx_apply, hfl, Int.ceil_eq_iff, Int.ceil_eq_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith [hε_mem.2]
  · have hfl : ⌊b⌋ = Gabor.roundInt b - 1 := floor_eq_roundInt_sub_one_of_neg hε
    rw [abs_of_neg hε] at hx
    rw [ellIdx_apply, nIdx_apply, hfl, Int.ceil_eq_iff, Int.ceil_eq_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith [hε_mem.1]

/-- Denominator `ω^ℓ - 2 + ω^n` appearing in the affine root formula (Eq. (8)). -/
def zakDenom (l n : ℤ) (omega : ℂ) : ℂ := omega ^ l - 2 + omega ^ n

/-- Definitional equation for `zakDenom`. -/
theorem zakDenom_def (l n : ℤ) (omega : ℂ) : zakDenom l n omega = omega ^ l - 2 + omega ^ n := by
  rfl

/-- Evaluation formula for `zakDenom`. -/
@[simp, grind =] theorem zakDenom_apply (l n : ℤ) (omega : ℂ) :
    zakDenom l n omega = omega ^ l - 2 + omega ^ n := by rfl

/-- Triangle-inequality rigidity: on the unit circle `‖ω‖ = 1`, `ω^ℓ - 2 + ω^n = 0` if and
only if `ω^ℓ = 1` and `ω^n = 1`. -/
theorem zakDenom_eq_zero_iff {l n : ℤ} {omega : ℂ} (hnorm : ‖omega‖ = 1) :
    zakDenom l n omega = 0 ↔ omega ^ l = 1 ∧ omega ^ n = 1 := by
  constructor
  · intro h0
    have hnorm_l : ‖omega ^ l‖ = 1 := by rw [norm_zpow, hnorm, one_zpow]
    have hnorm_n : ‖omega ^ n‖ = 1 := by rw [norm_zpow, hnorm, one_zpow]
    have hre_l : (omega ^ l).re ≤ 1 := hnorm_l ▸ Complex.re_le_norm (omega ^ l)
    have hre_n : (omega ^ n).re ≤ 1 := hnorm_n ▸ Complex.re_le_norm (omega ^ n)
    have hsum_re : (omega ^ l).re + (omega ^ n).re = 2 := by
      have := congrArg Complex.re h0
      simp only [zakDenom_apply, Complex.add_re, Complex.sub_re, Complex.re_ofNat,
        Complex.zero_re] at this
      linarith
    have hre_l1 : (omega ^ l).re = 1 := by linarith
    have hre_n1 : (omega ^ n).re = 1 := by linarith
    have him_l0 : (omega ^ l).im = 0 := by
      have hsq : (omega ^ l).re ^ 2 + (omega ^ l).im ^ 2 = 1 := by
        have := congrArg (· ^ 2) hnorm_l
        rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, one_pow] at this
      rw [hre_l1, one_pow] at hsq
      nlinarith
    have him_n0 : (omega ^ n).im = 0 := by
      have hsq : (omega ^ n).re ^ 2 + (omega ^ n).im ^ 2 = 1 := by
        have := congrArg (· ^ 2) hnorm_n
        rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, one_pow] at this
      rw [hre_n1, one_pow] at hsq
      nlinarith
    exact ⟨Complex.ext hre_l1 him_l0, Complex.ext hre_n1 him_n0⟩
  · rintro ⟨h1, h2⟩
    rw [zakDenom_apply, h1, h2]; ring

/-- If `gcd(|ℓ|, n) = 1`, `‖ω‖ = 1`, and `ω ≠ 1`, then `ω^ℓ - 2 + ω^n ≠ 0`. -/
theorem zakDenom_ne_zero_of_coprime {l n : ℤ} {omega : ℂ} (hnorm : ‖omega‖ = 1)
    (hω : omega ≠ 1) (hcop : Nat.Coprime l.natAbs n.natAbs) :
    zakDenom l n omega ≠ 0 := by
  intro h0
  obtain ⟨hl, hn⟩ := (zakDenom_eq_zero_iff hnorm).mp h0
  have hω_ne : omega ≠ 0 := by intro h; simp [h] at hnorm
  have hbez := Nat.gcd_eq_gcd_ab l.natAbs n.natAbs
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hl_abs : omega ^ (l.natAbs : ℤ) = 1 := by
    rcases Int.natAbs_eq l with h | h
    · rw [← h]; exact hl
    · have := congrArg Inv.inv hl
      rw [← zpow_neg, inv_one] at this
      have heq : -l = (l.natAbs : ℤ) := by omega
      rwa [← heq]
  have hn_abs : omega ^ (n.natAbs : ℤ) = 1 := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]; exact hn
    · have := congrArg Inv.inv hn
      rw [← zpow_neg, inv_one] at this
      have heq : -n = (n.natAbs : ℤ) := by omega
      rwa [← heq]
  have hpow1 : omega ^ (1 : ℤ) = 1 := by
    rw [hbez, zpow_add₀ hω_ne, zpow_mul, zpow_mul, hl_abs, hn_abs, one_zpow, one_zpow, mul_one]
  exact hω (by simpa using hpow1)

private lemma roundInt_ge_two_of_le {b : ℝ} (hb : 3 / 2 ≤ b) : 2 ≤ Gabor.roundInt b := by
  rw [Gabor.roundInt_apply, Int.le_floor]
  push_cast; linarith

/-- Whole-interval roots of `(Z_{1/b} Q_2)(x, k / N)` on the closed interval `[|ε|, 1 - |ε|]`
for `b ≥ 3 / 2` (`N = R(b) ≥ 2`, `ε = F(b)`, `k ≢ 0 mod N`, covering both Lemma 2 and Eq. (5)). -/
theorem zakParam_cardinalBSplineTwo_eq_zero_of_mem_Icc {b x : ℝ} (hb : 3 / 2 ≤ b)
    {k : ℤ} (hk : ¬ Gabor.roundInt b ∣ k)
    (hx : x ∈ Set.Icc |Gabor.signedFract b| (1 - |Gabor.signedFract b|)) :
    zakParamCardinalBSplineTwo b x ((k : ℝ) / (Gabor.roundInt b : ℝ)) = 0 := by
  let N : ℤ := Gabor.roundInt b
  have hN : 2 ≤ N := roundInt_ge_two_of_le hb
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let gamma : ℝ := (k : ℝ) / (N : ℝ)
  let q : ℤ := k / N
  let r : ℤ := k % N
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
  have hrN : r < N := Int.emod_lt_of_pos k (by omega)
  have hr_ne : r ≠ 0 := fun h0 ↦ hk (Int.dvd_of_emod_eq_zero h0)
  have hgamma_eq : gamma = (r : ℝ) / (N : ℝ) + (q : ℝ) := by
    have hk_eq : k = N * q + r := by dsimp only [q, r]; rw [Int.mul_ediv_add_emod]
    have hk_eqR : (k : ℝ) = (N : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hk_eq
    dsimp only [gamma]
    field_simp [hN_ne]; linarith
  have hshift : zakParamCardinalBSplineTwo b x gamma =
      zakParamCardinalBSplineTwo b x ((r : ℝ) / (N : ℝ)) := by
    rw [hgamma_eq, zakParam_cardinalBSplineTwo_apply, zakParam_add_int_right,
      ← zakParam_cardinalBSplineTwo_apply]
  rw [hshift]
  let gamma0 : ℝ := (r : ℝ) / (N : ℝ)
  have hgamma0_Ioo : gamma0 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast (by omega : 0 < r)) (by exact_mod_cast (by omega : 0 < N)),
      (div_lt_one (by exact_mod_cast (by omega : 0 < N))).mpr (by exact_mod_cast hrN)⟩
  have hω_N : zakOmega gamma0 ^ Gabor.roundInt b = 1 := by
    rw [zakOmega_zpow_eq_one_iff (by omega : Gabor.roundInt b ≠ 0)]; exact ⟨r, rfl⟩
  have hω_negN : zakOmega gamma0 ^ (-Gabor.roundInt b) = 1 := by rw [zpow_neg, hω_N, inv_one]
  have hb_gt1 : 1 < b := by linarith
  have hε_le : |Gabor.signedFract b| ≤ 1 / 2 := Gabor.abs_signedFract_le b
  have hx_nonneg : 0 ≤ x := (abs_nonneg _).trans hx.1
  by_cases hx_lt1 : x < 1 - |Gabor.signedFract b|
  · have hx_center : x ∈ centerRegion b := ⟨hx.1, hx_lt1⟩
    have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨hx_nonneg, by linarith [abs_nonneg (Gabor.signedFract b)]⟩
    obtain ⟨hl, hn⟩ := ellIdx_nIdx_eq_on_centerRegion hx_center
    rw [zakParam_cardinalBSplineTwo_eq hb_gt1 hx_Ico hgamma0_Ioo, hl, hn, hω_N, hω_negN]
    push_cast; ring
  · have hx_eq : x = 1 - |Gabor.signedFract b| := le_antisymm hx.2 (not_lt.mp hx_lt1)
    by_cases hε0 : Gabor.signedFract b = 0
    · have hx1 : x = 1 := by rw [hx_eq, hε0, abs_zero, sub_zero]
      rw [hx1, show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by norm_num, zakParam_cardinalBSplineTwo_apply,
        zakParam_add_int_left, ← zakParam_cardinalBSplineTwo_apply]
      obtain ⟨hl, hn⟩ := ellIdx_nIdx_eq_on_centerRegion
        (by rw [mem_centerRegion_iff, hε0, abs_zero]; norm_num : (0 : ℝ) ∈ centerRegion b)
      rw [zakParam_cardinalBSplineTwo_eq hb_gt1 ⟨le_rfl, zero_lt_one⟩ hgamma0_Ioo, hl, hn,
        hω_N, hω_negN]
      push_cast; ring
    · have hx_right : x ∈ rightBoundaryRegion b := by
        rw [mem_rightBoundaryRegion_iff]; exact ⟨hx_eq.ge, by linarith [abs_pos.mpr hε0]⟩
      obtain ⟨hl, hn⟩ := ellIdx_nIdx_eq_on_rightBoundaryRegion hx_right
      rw [zakParam_cardinalBSplineTwo_eq hb_gt1 ⟨hx_nonneg, by linarith [abs_pos.mpr hε0]⟩
        hgamma0_Ioo, hl, hn]
      have h1ω : 1 - zakOmega gamma0 ≠ 0 :=
        sub_ne_zero.mpr (zakOmega_ne_one_of_mem_Ioo hgamma0_Ioo).symm
      have hω_ne : zakOmega gamma0 ≠ 0 := zakOmega_ne_zero gamma0
      have hbC : (b : ℂ) = (N : ℂ) + (Gabor.signedFract b : ℂ) := by
        exact_mod_cast (Gabor.roundInt_add_signedFract b).symm
      rcases lt_or_gt_of_ne hε0 with hneg | hpos
      · have hfl : ⌊b⌋ = N - 1 := floor_eq_roundInt_sub_one_of_neg hneg
        have hω_M : zakOmega gamma0 ^ (N - 1) = (zakOmega gamma0)⁻¹ := by
          rw [zpow_sub₀ hω_ne, hω_N, zpow_one, one_div]
        rw [show -(⌊b⌋ + 1) = -N by omega, hfl, show zakOmega gamma0 ^ (-N) = 1 from hω_negN,
          hω_M]
        have hxC : (x : ℂ) = 1 + (Gabor.signedFract b : ℂ) := by
          exact_mod_cast (by rw [hx_eq, abs_of_neg hneg]; ring : x = 1 + Gabor.signedFract b)
        have hnum_eq :
            ((b + x + (-N : ℤ) : ℝ) : ℂ) * 1 - 2 * (x : ℂ) -
              ((b - x - (N - 1 : ℤ) : ℝ) : ℂ) * (zakOmega gamma0)⁻¹ = -1 := by
          push_cast; rw [hbC, hxC]; ring
        rw [hnum_eq]; field_simp [h1ω, hω_ne]; ring
      · have hfl : ⌊b⌋ = N := floor_eq_roundInt_of_nonneg hpos.le
        have hω_M1 : zakOmega gamma0 ^ (-N - 1) = (zakOmega gamma0)⁻¹ := by
          rw [zpow_sub₀ hω_ne, hω_negN, zpow_one, one_div]
        rw [show -(⌊b⌋ + 1) = -N - 1 by omega, hfl, hω_M1,
          show zakOmega gamma0 ^ N = 1 from hω_N]
        have hxC : (x : ℂ) = 1 - (Gabor.signedFract b : ℂ) := by
          exact_mod_cast (by rw [hx_eq, abs_of_pos hpos] : x = 1 - Gabor.signedFract b)
        have hnum_eq :
            ((b + x + (-N - 1 : ℤ) : ℝ) : ℂ) * (zakOmega gamma0)⁻¹ - 2 * (x : ℂ) -
              ((b - x - (N : ℤ) : ℝ) : ℂ) * 1 = -1 := by
          push_cast; rw [hbC, hxC]; ring
        rw [hnum_eq]; field_simp [h1ω, hω_ne]; ring

/-- Lemma 2 (`main.tex:243-245`): `(Z_{1/b} Q_2)(x, k / N) = 0` for all
`x ∈ I_ε` and `k ≢ 0 (mod N)`. -/
theorem zakParam_cardinalBSplineTwo_eq_zero_of_mem_center {b x : ℝ} (hb : 3 / 2 ≤ b)
    {k : ℤ} (hk : ¬ Gabor.roundInt b ∣ k) (hx : x ∈ centerRegion b) :
    zakParamCardinalBSplineTwo b x ((k : ℝ) / (Gabor.roundInt b : ℝ)) = 0 :=
  zakParam_cardinalBSplineTwo_eq_zero_of_mem_Icc hb hk ⟨hx.1, hx.2.le⟩

/-- Explicit affine root expression Eq. (8) (`main.tex:264`):
`x'(b, ℓ, n, γ) = -ω / (1 - ω) - ((b + ℓ) ω^ℓ - (b - n) ω^n) / (ω^ℓ - 2 + ω^n)`. -/
def zakAffineRoot (b : ℝ) (l n : ℤ) (gamma : ℝ) : ℂ :=
  -(zakOmega gamma / (1 - zakOmega gamma)) -
    (((b + l : ℝ) : ℂ) * zakOmega gamma ^ l - ((b - n : ℝ) : ℂ) * zakOmega gamma ^ n) /
      zakDenom l n (zakOmega gamma)

/-- Definitional equation for `zakAffineRoot`. -/
theorem zakAffineRoot_def (b : ℝ) (l n : ℤ) (gamma : ℝ) :
    zakAffineRoot b l n gamma =
      -(zakOmega gamma / (1 - zakOmega gamma)) -
        (((b + l : ℝ) : ℂ) * zakOmega gamma ^ l - ((b - n : ℝ) : ℂ) * zakOmega gamma ^ n) /
          zakDenom l n (zakOmega gamma) := by rfl

/-- Evaluation formula for `zakAffineRoot`. -/
@[simp, grind =] theorem zakAffineRoot_apply (b : ℝ) (l n : ℤ) (gamma : ℝ) :
    zakAffineRoot b l n gamma =
      -(zakOmega gamma / (1 - zakOmega gamma)) -
        (((b + l : ℝ) : ℂ) * zakOmega gamma ^ l - ((b - n : ℝ) : ℂ) * zakOmega gamma ^ n) /
          zakDenom l n (zakOmega gamma) := by rfl

/-- In the nondegenerate regime `zakDenom ℓ n (ω(γ)) ≠ 0`, vanishing of `(Z_{1/b} Q_2)(x, γ)`
is equivalent to `x = zakAffineRoot b ℓ(x) n(x) γ`. -/
theorem zakParam_cardinalBSplineTwo_eq_zero_iff_eq_zakAffineRoot {b x gamma : ℝ} (hb : 1 < b)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1)
    (hden : zakDenom (ellIdx b x) (nIdx b x) (zakOmega gamma) ≠ 0) :
    zakParamCardinalBSplineTwo b x gamma = 0 ↔
      (x : ℂ) = zakAffineRoot b (ellIdx b x) (nIdx b x) gamma := by
  rw [zakParam_cardinalBSplineTwo_eq hb hx hgamma]
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hpre_ne : ((b ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hb_pos _).ne'
  have h1ω : 1 - zakOmega gamma ≠ 0 := sub_ne_zero.mpr (zakOmega_ne_one_of_mem_Ioo hgamma).symm
  rw [mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hpre_ne)]
  set l : ℤ := ellIdx b x
  set n : ℤ := nIdx b x
  set ω : ℂ := zakOmega gamma
  have hden' : ω ^ l - 2 + ω ^ n ≠ 0 := by simpa [ω, zakDenom_apply] using hden
  have hlin :
      (((b + x + l : ℝ) : ℂ) * ω ^ l - 2 * (x : ℂ) - ((b - x - n : ℝ) : ℂ) * ω ^ n) /
            (1 - ω) +
          ω * (ω ^ l - 2 + ω ^ n) / (1 - ω) ^ 2 =
        zakDenom l n ω * ((x : ℂ) - zakAffineRoot b l n gamma) / (1 - ω) := by
    simp only [zakAffineRoot_apply, zakDenom_apply]
    dsimp only [ω] at h1ω hden' ⊢
    push_cast
    field_simp [h1ω, hden']
    ring
  rw [hlin, div_eq_zero_iff, mul_eq_zero, or_iff_left h1ω, or_iff_right hden, sub_eq_zero]

end Papers.arxiv_2609_00481
