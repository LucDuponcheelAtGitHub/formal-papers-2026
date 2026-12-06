module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.LaplaceAsymptotics
public import Papers.arxiv_2601_15259.LaplacePaleyWiener

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bromwich Contour Inversion for the BGK Density Mode

Frequency-space Bromwich contour $\gamma_S(s) = \mathrm{i}/(r\tau) - s/r$,
strip $(1 + s^2)^{-1}$ decay estimates along $\mathrm{Re}\,s \in [0, 1]$, and the explicit
Bromwich contour formulas `\label{Laplace1}` and `\label{Laplace2}` for $\hat{\rho}'(t)$ and
$\hat{\rho}(t)$ ($t > 0$, $k_0 \neq 0$) in `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.bromwichZetaPath`,
  `Papers.arxiv_2601_15259.bromwichZetaPath_re`,
  `Papers.arxiv_2601_15259.bromwichZetaPath_im`:
  frequency-space Bromwich contour $\gamma_S(s)$.
* `Papers.arxiv_2601_15259.tendsto_bromwich_bgkDensityDeriv_of_pos`,
  `Papers.arxiv_2601_15259.tendsto_bromwich_bgkDensityDeriv`,
  `Papers.arxiv_2601_15259.tendsto_bromwich_bgkDensityDeriv_bgkQ1`,
  `Papers.arxiv_2601_15259.integral_bromwich_bgkDensityDeriv`:
  Bromwich inversion and $L^1(\mathbb{R})$ integral for $\hat{\rho}'(t)$.
* `Papers.arxiv_2601_15259.tendsto_bromwich_bgkDensityMode_of_pos`,
  `Papers.arxiv_2601_15259.tendsto_bromwich_bgkDensityMode`,
  `Papers.arxiv_2601_15259.tendsto_bromwich_bgkDensityMode_bgkQ2`:
  Bromwich inversion for $\hat{\rho}(t)$.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.2
  (`\label{Laplace1}`, lines 423--443).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2601_15259

/-! ### 1. Bromwich Contour Path and Strip Decay Estimates -/

/-- Frequency-space Bromwich path $\gamma_S(s) = \frac{\mathrm{i}}{r\tau} - \frac{s}{r}$ for
$s \in [-S, S]$. -/
def bromwichZetaPath (r τ s : ℝ) : ℂ :=
  Complex.I / ((r * τ : ℝ) : ℂ) - (s : ℂ) / (r : ℂ)
theorem bromwichZetaPath_def : bromwichZetaPath = fun r τ s : ℝ ↦
    Complex.I / ((r * τ : ℝ) : ℂ) - (s : ℂ) / (r : ℂ) := (rfl)
theorem bromwichZetaPath_apply (r τ s : ℝ) :
    bromwichZetaPath r τ s = Complex.I / ((r * τ : ℝ) : ℂ) - (s : ℂ) / (r : ℂ) := (rfl)

theorem bromwichZetaPath_re (r τ s : ℝ) :
    (bromwichZetaPath r τ s).re = -s / r := by
  rw [bromwichZetaPath_apply, div_eq_mul_inv, div_eq_mul_inv,
    ← Complex.ofReal_inv, ← Complex.ofReal_inv]
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem bromwichZetaPath_im (r τ s : ℝ) :
    (bromwichZetaPath r τ s).im = (r * τ)⁻¹ := by
  rw [bromwichZetaPath_apply, div_eq_mul_inv, div_eq_mul_inv,
    ← Complex.ofReal_inv, ← Complex.ofReal_inv]
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma bromwichZetaPath_eq_laplaceZeta {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (y : ℝ) :
    Complex.I * ((τ : ℂ) * ((y : ℂ) * Complex.I) + 1) / ((τ * r : ℝ) : ℂ) =
      bromwichZetaPath r τ y := by
  rw [bromwichZetaPath_apply]
  push_cast; field_simp [hr.ne', hτ.ne']
  ring_nf; rw [Complex.I_sq]; ring

private lemma laplaceZeta_re {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (s : ℂ) :
    (Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)).re = -s.im / r := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
  have heq : Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ) =
      ((-s.im / r : ℝ) : ℂ) + (((τ * r)⁻¹ + s.re / r : ℝ) : ℂ) * Complex.I := by
    nth_rw 1 [hs]; push_cast; field_simp [hτc, hrc]
    apply Complex.ext
    · simp
    · simp; ring
  rw [heq]; simp

private lemma norm_bgkW1BranchPos_inv_one_add_sq_of_strip {β Y : ℝ} (hβ : 0 < β)
    (hY : β⁻¹ ≤ Y) :
    ∃ C > 0, ∀ ζ : ℂ, β⁻¹ ≤ ζ.im → ζ.im ≤ Y →
      ‖bgkW1BranchPos β ζ‖ ≤ C * (1 + ‖ζ‖ ^ 2)⁻¹ := by
  obtain ⟨R, hR0, C₁, hC₁, _, _, _, _, hbd⟩ := norm_bgkW1BranchPos_strip_bounds hβ Y
  let R' : ℝ := max R 1
  let K : Set ℂ := Metric.closedBall 0 R' ∩ {ζ : ℂ | β⁻¹ ≤ ζ.im ∧ ζ.im ≤ Y}
  have hK_cpct : IsCompact K := (isCompact_closedBall (0 : ℂ) R').inter_right <|
    (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)
  have hK_sub : K ⊆ {ζ : ℂ | (plasmaDispersionRoot β).im < ζ.im} := fun ζ hζ ↦
    (plasmaDispersionRoot_im_lt_inv hβ).trans_le hζ.2.1
  have hK_bd : ∃ M : ℝ, ∀ ζ ∈ K, ‖bgkW1BranchPos β ζ‖ ≤ M := by
    rcases K.eq_empty_or_nonempty with hne | hne
    · exact ⟨0, fun ζ hζ ↦ by rw [hne] at hζ; exact False.elim hζ⟩
    · obtain ⟨ζ₀, _, hmax⟩ := hK_cpct.exists_isMaxOn hne
        ((differentiableOn_bgkW1BranchPos hβ).continuousOn.mono hK_sub).norm
      exact ⟨‖bgkW1BranchPos β ζ₀‖, fun ζ hζ ↦ hmax hζ⟩
  obtain ⟨M, hM⟩ := hK_bd
  let M' : ℝ := max M 0
  refine ⟨max (M' * (1 + R' ^ 2)) (2 * C₁), by positivity, fun ζ hlow hhigh ↦ ?_⟩
  by_cases hle : ‖ζ‖ ≤ R'
  · have hmem : ζ ∈ K := ⟨mem_closedBall_zero_iff.mpr hle, hlow, hhigh⟩
    have h1 : 1 + ‖ζ‖ ^ 2 ≤ 1 + R' ^ 2 := by gcongr
    calc ‖bgkW1BranchPos β ζ‖ ≤ M' := (hM ζ hmem).trans (le_max_left _ _)
      _ ≤ M' * (1 + R' ^ 2) * (1 + ‖ζ‖ ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ ≤ max (M' * (1 + R' ^ 2)) (2 * C₁) * (1 + ‖ζ‖ ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
  · push Not at hle
    have hζR : R ≤ ‖ζ‖ := (le_max_left R 1).trans hle.le
    have hζ1 : 1 ≤ ‖ζ‖ := (le_max_right R 1).trans hle.le
    have hζY : |ζ.im| ≤ Y := abs_le.mpr ⟨by linarith [inv_pos.mpr hβ], hhigh⟩
    have h1 : ‖bgkW1BranchPos β ζ‖ ≤ C₁ * ‖ζ‖⁻¹ ^ 2 := (hbd ζ hζR hζY).1
    have hsq : 1 + ‖ζ‖ ^ 2 ≤ 2 * ‖ζ‖ ^ 2 := by nlinarith
    calc ‖bgkW1BranchPos β ζ‖ ≤ C₁ * (‖ζ‖ ^ 2)⁻¹ := by simpa [inv_pow] using h1
      _ ≤ (2 * C₁) * (1 + ‖ζ‖ ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity), mul_right_comm, mul_inv_le_iff₀ (by positivity)]
          calc C₁ * (1 + ‖ζ‖ ^ 2) ≤ C₁ * (2 * ‖ζ‖ ^ 2) := by gcongr
            _ = 2 * C₁ * ‖ζ‖ ^ 2 := by ring
      _ ≤ max (M' * (1 + R' ^ 2)) (2 * C₁) * (1 + ‖ζ‖ ^ 2)⁻¹ := by
          gcongr; exact le_max_right _ _

private lemma norm_laplaceRemainder_inv_one_add_sq (A : ℝ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) :
    ∃ C > 0, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
      ‖(A : ℂ) * (τ : ℂ) * bgkW2BranchPos (τ * r)
          (Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)) - (A : ℂ) / (s + 1)‖ ≤
        C * (1 + s.im ^ 2)⁻¹ := by
  let β : ℝ := τ * r
  have hβ : 0 < β := mul_pos hτ hr
  let Y : ℝ := β⁻¹ + r⁻¹
  let ζ : ℂ → ℂ := fun s ↦ Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)
  let H : ℂ → ℂ := fun s ↦ (A : ℂ) * (τ : ℂ) * bgkW2BranchPos β (ζ s) - (A : ℂ) / (s + 1)
  have hζ_cont : Continuous ζ := by fun_prop
  have hζ_im : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → β⁻¹ ≤ (ζ s).im ∧ (ζ s).im ≤ Y := by
    intro s hs0 hs1
    have hdiv : s.re / r ≤ r⁻¹ := by
      simpa [one_div] using div_le_div_of_nonneg_right hs1 hr.le
    rw [im_laplaceZeta hr hτ s]
    exact ⟨by dsimp only [β]; linarith [div_nonneg hs0 hr.le], by dsimp only [Y, β]; linarith⟩
  have hH_cont : ContinuousOn H {s : ℂ | 0 ≤ s.re} := by
    refine (((continuousOn_const.mul ((differentiableOn_bgkW2BranchPos hβ).continuousOn.comp
      hζ_cont.continuousOn fun s hs ↦ ?_)).sub (continuousOn_const.div
      (continuous_id.add continuous_const).continuousOn fun s hs h0 ↦ ?_)))
    · exact (plasmaDispersionRoot_im_lt_inv hβ).trans_le (inv_le_im_laplaceZeta hr hτ hs)
    · have hre : s.re = -1 := by simpa using congrArg Complex.re (eq_neg_of_add_eq_zero_left h0)
      have hs0 : (0 : ℝ) ≤ s.re := hs
      linarith
  obtain ⟨R, hR0, _, _, C₂, hC₂, _, _, hbd⟩ := norm_bgkW2BranchPos_strip_bounds hβ Y
  let S₀ : ℝ := max (r * R) 1
  let K : Set ℂ := Metric.closedBall 0 (1 + S₀) ∩ {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1}
  have hK_cpct : IsCompact K := (isCompact_closedBall (0 : ℂ) (1 + S₀)).inter_right <|
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)
  have hK_sub : K ⊆ {s : ℂ | 0 ≤ s.re} := fun s hs ↦ hs.2.1
  have hK_bd : ∃ M : ℝ, ∀ s ∈ K, ‖H s‖ ≤ M := by
    rcases K.eq_empty_or_nonempty with hne | hne
    · exact ⟨0, fun s hs ↦ by rw [hne] at hs; exact False.elim hs⟩
    · obtain ⟨s₀, _, hmax⟩ := hK_cpct.exists_isMaxOn hne (hH_cont.mono hK_sub).norm
      exact ⟨‖H s₀‖, fun s hs ↦ hmax hs⟩
  obtain ⟨M, hM⟩ := hK_bd
  let M' : ℝ := max M 0
  let C_tail : ℝ := |A| * τ * C₂ * r ^ 2 + |A| * |1 - τ⁻¹|
  let C : ℝ := max 1 (max (M' * (1 + S₀ ^ 2)) (2 * C_tail))
  refine ⟨C, by positivity, fun s hs0 hs1 ↦ ?_⟩
  by_cases him : |s.im| ≤ S₀
  · have hnorm : ‖s‖ ≤ 1 + S₀ := (Complex.norm_le_abs_re_add_abs_im s).trans (by
      rw [abs_of_nonneg hs0]; linarith)
    have h1 : 1 + s.im ^ 2 ≤ 1 + S₀ ^ 2 := by
      have : s.im ^ 2 ≤ S₀ ^ 2 := by nlinarith [abs_le.mp him]
      gcongr
    calc ‖H s‖
        ≤ M' := (hM s ⟨mem_closedBall_zero_iff.mpr hnorm, hs0, hs1⟩).trans (le_max_left _ _)
      _ ≤ M' * (1 + S₀ ^ 2) * (1 + s.im ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ ≤ C * (1 + s.im ^ 2)⁻¹ := by
          gcongr; exact le_max_of_le_right (le_max_left _ _)
  · push Not at him
    have him1 : 1 ≤ |s.im| := (le_max_right _ _).trans him.le
    have hζ_re : |s.im| / r ≤ ‖ζ s‖ := by
      have hre_ζ : (ζ s).re = -s.im / r := laplaceZeta_re hr hτ s
      have := Complex.abs_re_le_norm (ζ s)
      rwa [hre_ζ, abs_div, abs_neg, abs_of_pos hr] at this
    have hζR : R ≤ ‖ζ s‖ := by
      have hrR : R ≤ |s.im| / r := (le_div_iff₀ hr).mpr (by
        linarith [(le_max_left (r * R) 1).trans him.le])
      exact hrR.trans hζ_re
    have hζY : |(ζ s).im| ≤ Y := by
      have ⟨hl, hh⟩ := hζ_im s hs0 hs1
      exact abs_le.mpr ⟨by linarith [inv_pos.mpr hβ], hh⟩
    have hζ_ne : ζ s ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have h1_id : (A : ℂ) * (τ : ℂ) * (-(1 / (Complex.I * (β : ℂ) * ζ s))) =
        (A : ℂ) / (s + (τ : ℂ)⁻¹) := by
      have hmul : Complex.I * (β : ℂ) * ζ s = -((τ : ℂ) * s + 1) := by
        dsimp only [ζ, β]; push_cast; field_simp [hτ.ne', hr.ne']; rw [Complex.I_sq]; ring
      have hsτ : s + (τ : ℂ)⁻¹ ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [inv_pos.mpr hτ]
      rw [hmul]; field_simp [hsτ, Complex.ofReal_ne_zero.mpr hτ.ne']
    have hsτ_ne : s + (τ : ℂ)⁻¹ ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith [inv_pos.mpr hτ]
    have hs1_ne : s + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hsplit : H s = (A : ℂ) * (τ : ℂ) *
          (bgkW2BranchPos β (ζ s) + 1 / (Complex.I * (β : ℂ) * ζ s)) +
        (A : ℂ) * ((1 - τ⁻¹ : ℝ) : ℂ) / ((s + (τ : ℂ)⁻¹) * (s + 1)) := by
      dsimp only [H]
      calc (A : ℂ) * (τ : ℂ) * bgkW2BranchPos β (ζ s) - (A : ℂ) / (s + 1)
          = (A : ℂ) * (τ : ℂ) *
              (bgkW2BranchPos β (ζ s) + 1 / (Complex.I * (β : ℂ) * ζ s)) +
            ((A : ℂ) / (s + (τ : ℂ)⁻¹) - (A : ℂ) / (s + 1)) := by
            rw [← h1_id]; ring
        _ = _ := by
            congr 1; push_cast; field_simp [hsτ_ne, hs1_ne]; ring
    have ht1 : ‖(A : ℂ) * (τ : ℂ) *
          (bgkW2BranchPos β (ζ s) + 1 / (Complex.I * (β : ℂ) * ζ s))‖ ≤
        (|A| * τ * C₂ * r ^ 2) * |s.im|⁻¹ ^ 2 := by
      have hw := (hbd (ζ s) hζR hζY).2.1
      have hinv : ‖ζ s‖⁻¹ ≤ r * |s.im|⁻¹ := by
        rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hζ_ne)]
        calc (1 : ℝ) = |s.im| * |s.im|⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
          _ ≤ (r * ‖ζ s‖) * |s.im|⁻¹ := by gcongr; exact (div_le_iff₀' hr).mp hζ_re
          _ = r / |s.im| * ‖ζ s‖ := by ring
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hτ.le]
      calc |A| * τ * ‖bgkW2BranchPos β (ζ s) + 1 / (Complex.I * (β : ℂ) * ζ s)‖
          ≤ |A| * τ * (C₂ * ‖ζ s‖⁻¹ ^ 2) := by gcongr
        _ ≤ |A| * τ * (C₂ * (r * |s.im|⁻¹) ^ 2) := by gcongr
        _ = (|A| * τ * C₂ * r ^ 2) * |s.im|⁻¹ ^ 2 := by ring
    have him_pos : 0 < |s.im| := by linarith
    have hs2 : 0 < s.im ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos him_pos
    have ht2 : ‖(A : ℂ) * ((1 - τ⁻¹ : ℝ) : ℂ) / ((s + (τ : ℂ)⁻¹) * (s + 1))‖ ≤
        (|A| * |1 - τ⁻¹|) * |s.im|⁻¹ ^ 2 := by
      have him_sτ : |s.im| ≤ ‖s + (τ : ℂ)⁻¹‖ := by
        simpa using Complex.abs_im_le_norm (s + (τ : ℂ)⁻¹)
      have him_s1 : |s.im| ≤ ‖s + 1‖ := by
        simpa using Complex.abs_im_le_norm (s + 1)
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, div_eq_mul_inv, inv_pow, sq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_le_inv₀ (by positivity) hs2]
      calc s.im ^ 2 = |s.im| * |s.im| := by rw [← sq, sq_abs]
        _ ≤ ‖s + (τ : ℂ)⁻¹‖ * ‖s + 1‖ := mul_le_mul him_sτ him_s1 (by positivity) (by positivity)
    have hsq : 1 + s.im ^ 2 ≤ 2 * s.im ^ 2 := by
      have : 1 ≤ s.im ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith) him1
      linarith
    calc ‖H s‖ ≤ ‖(A : ℂ) * (τ : ℂ) * _‖ + ‖(A : ℂ) * ((1 - τ⁻¹ : ℝ) : ℂ) / _‖ :=
          hsplit ▸ norm_add_le _ _
      _ ≤ C_tail * (s.im ^ 2)⁻¹ := by
          have := add_le_add ht1 ht2
          simpa [C_tail, inv_pow, sq_abs, add_mul] using this
      _ ≤ (2 * C_tail) * (1 + s.im ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity), mul_right_comm, mul_inv_le_iff₀ hs2]
          calc C_tail * (1 + s.im ^ 2) ≤ C_tail * (2 * s.im ^ 2) := by gcongr
            _ = 2 * C_tail * s.im ^ 2 := by ring
      _ ≤ C * (1 + s.im ^ 2)⁻¹ := by gcongr; exact le_max_of_le_right (le_max_right _ _)

/-! ### 2. Bromwich Inversion Theorems (`\label{Laplace1}` and `\label{Laplace2}`) -/

/-- Bromwich contour inversion for $\hat{\rho}'(t)$ with $0 < r, \tau, t$. -/
theorem tendsto_bromwich_bgkDensityDeriv_of_pos (A : ℝ) {τ r t : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (ht : 0 < t) :
    Tendsto (fun S : ℝ ↦
      (-(A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ s in (-S)..S, bgkQ1BranchPos r τ t (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹)))
      atTop (𝓝 (deriv (bgkDensityMode A τ r) t)) := by
  let ζ : ℂ → ℂ := fun s ↦ Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)
  let L₁ : ℂ → ℂ := fun s ↦ -(A : ℂ) * Complex.I * (r : ℂ) * (τ : ℂ) *
    bgkW1BranchPos (τ * r) (ζ s)
  have hβ : 0 < τ * r := mul_pos hτ hr
  have hcont : ContinuousOn (fun u : ℝ ↦ deriv (bgkDensityMode A τ r) u) (Ioi 0) :=
    continuousOn_deriv_bgkDensityMode_Ioi A hτ r
  have hbd : ∃ M : ℝ, ∀ u : ℝ, 0 < u → ‖deriv (bgkDensityMode A τ r) u‖ ≤ M :=
    ⟨(|r| * Real.sqrt (2 / Real.pi) + 2 * τ⁻¹) * |A|, fun u hu ↦
      norm_deriv_bgkDensityMode_le A hτ r hu.le⟩
  have hdiff : DifferentiableOn ℂ L₁ {s : ℂ | 0 ≤ s.re} := by
    refine (differentiableOn_const _).mul ((differentiableOn_bgkW1BranchPos hβ).comp
      (by fun_prop) fun s hs ↦ ?_)
    exact (plasmaDispersionRoot_im_lt_inv hβ).trans_le (inv_le_im_laplaceZeta hr hτ hs)
  have heq : ∀ s : ℂ, 0 < s.re → L₁ s =
      PaleyWiener.oneSidedLaplace (fun u : ℝ ↦ deriv (bgkDensityMode A τ r) u) s := fun s hs ↦
    (oneSidedLaplace_deriv_bgkDensityMode_eq_bgkW1 A hτ hr hs).symm
  obtain ⟨C₀, _, hC₀⟩ := norm_bgkW1BranchPos_inv_one_add_sq_of_strip hβ
    (by linarith [inv_pos.mpr hr] : (τ * r)⁻¹ ≤ (τ * r)⁻¹ + r⁻¹)
  have hdecay : ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖L₁ s‖ ≤ C * (1 + s.im ^ 2)⁻¹ := by
    refine ⟨|A| * r * τ * C₀ * max 1 (r ^ 2), fun s hs0 hs1 ↦ ?_⟩
    have him : (τ * r)⁻¹ ≤ (ζ s).im ∧ (ζ s).im ≤ (τ * r)⁻¹ + r⁻¹ := by
      have hdiv : s.re / r ≤ r⁻¹ := by
        simpa [one_div] using div_le_div_of_nonneg_right hs1 hr.le
      rw [im_laplaceZeta hr hτ s]
      exact ⟨by linarith [div_nonneg hs0 hr.le], by linarith⟩
    have hre_ζ : |s.im / r| ≤ ‖ζ s‖ := by
      have hre : (ζ s).re = -s.im / r := laplaceZeta_re hr hτ s
      simpa [hre, neg_div, abs_neg] using Complex.abs_re_le_norm (ζ s)
    have hsq_ge : (1 + s.im ^ 2) * (max 1 (r ^ 2))⁻¹ ≤ 1 + ‖ζ s‖ ^ 2 := by
      have hmax : (1 : ℝ) ≤ max 1 (r ^ 2) ∧ r ^ 2 ≤ max 1 (r ^ 2) :=
        ⟨le_max_left _ _, le_max_right _ _⟩
      have h1 : (max 1 (r ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmax.1
      have h2 : s.im ^ 2 * (max 1 (r ^ 2))⁻¹ ≤ s.im ^ 2 / r ^ 2 := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hr) hmax.2) (sq_nonneg _)
      have h3 : s.im ^ 2 / r ^ 2 ≤ ‖ζ s‖ ^ 2 := by
        simpa [div_pow, sq_abs] using
          sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (abs_nonneg _)) hre_ζ
      linarith
    have hW := hC₀ (ζ s) him.1 him.2
    have hnorm_pre : ‖-(A : ℂ) * Complex.I * (r : ℂ) * (τ : ℂ)‖ = |A| * r * τ := by
      simp [Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hτ]
    rw [show L₁ s = -(A : ℂ) * Complex.I * (r : ℂ) * (τ : ℂ) * bgkW1BranchPos (τ * r) (ζ s)
      from rfl, norm_mul, hnorm_pre]
    calc |A| * r * τ * ‖bgkW1BranchPos (τ * r) (ζ s)‖
        ≤ |A| * r * τ * (C₀ * (1 + ‖ζ s‖ ^ 2)⁻¹) := by gcongr
      _ ≤ |A| * r * τ * (C₀ * ((1 + s.im ^ 2) * (max 1 (r ^ 2))⁻¹)⁻¹) := by gcongr
      _ = |A| * r * τ * C₀ * max 1 (r ^ 2) * (1 + s.im ^ 2)⁻¹ := by
          rw [mul_inv, inv_inv]; ring
  refine (tendsto_verticalSegment_zero_of_oneSidedLaplace hcont hbd hdiff heq hdecay ht).congr
    fun S ↦ ?_
  have hQ : ∀ y : ℝ, Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
        L₁ ((y : ℂ) * Complex.I) * Complex.I =
      (A : ℂ) * (τ : ℂ) * (r : ℂ) *
        bgkQ1BranchPos r τ t (bromwichZetaPath r τ y) := fun y ↦ by
    dsimp only [L₁, ζ]
    rw [bromwichZetaPath_eq_laplaceZeta hr hτ y, bgkQ1BranchPos_apply,
      show τ * r = r * τ from mul_comm τ r]
    have hexp : Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) =
        Complex.exp (-(((r * τ : ℝ) : ℂ) * bromwichZetaPath r τ y * Complex.I + 1) *
          (t : ℂ) / (τ : ℂ)) := by
      congr 1; rw [bromwichZetaPath_apply]; push_cast
      field_simp [hr.ne', hτ.ne']; ring_nf; rw [Complex.I_sq]; ring
    rw [hexp]
    calc Complex.exp _ * (-(A : ℂ) * Complex.I * (r : ℂ) * (τ : ℂ) *
          bgkW1BranchPos (r * τ) (bromwichZetaPath r τ y)) * Complex.I
        = -(A : ℂ) * (r : ℂ) * (τ : ℂ) * (Complex.I * Complex.I) *
            (bgkW1BranchPos (r * τ) (bromwichZetaPath r τ y) * Complex.exp _) := by ring
      _ = (A : ℂ) * (τ : ℂ) * (r : ℂ) * _ := by rw [Complex.I_mul_I]; ring
  simp_rw [hQ, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp [Complex.two_pi_I_ne_zero, hr_ne]

/-- Bromwich contour inversion for $\hat{\rho}'(t)$ at $k_0 \neq 0$,
$\tau > 0$, $t > 0$. -/
theorem tendsto_bromwich_bgkDensityDeriv {d : ℕ} (A : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun S : ℝ ↦
      (-(A : ℂ) * (τ : ℂ) * (‖intModeToEuclid k₀‖ : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ s in (-S)..S,
          bgkQ1BranchPos ‖intModeToEuclid k₀‖ τ t (bromwichZetaPath ‖intModeToEuclid k₀‖ τ s) *
            (-((‖intModeToEuclid k₀‖ : ℂ)⁻¹)))
      atTop (𝓝 (deriv (bgkDensityMode A τ ‖intModeToEuclid k₀‖) t)) :=
  tendsto_bromwich_bgkDensityDeriv_of_pos A hτ
    (norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk₀)) ht

/-- Equivalent Bromwich inversion written with the principal branch
`bgkQ1`. -/
theorem tendsto_bromwich_bgkDensityDeriv_bgkQ1 {d : ℕ} (A : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun S : ℝ ↦
      (-(A : ℂ) * (τ : ℂ) * (‖intModeToEuclid k₀‖ : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ s in (-S)..S,
          bgkQ1 ‖intModeToEuclid k₀‖ τ t (bromwichZetaPath ‖intModeToEuclid k₀‖ τ s) *
            (-((‖intModeToEuclid k₀‖ : ℂ)⁻¹)))
      atTop (𝓝 (deriv (bgkDensityMode A τ ‖intModeToEuclid k₀‖) t)) := by
  have hr : 0 < ‖intModeToEuclid k₀‖ :=
    norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk₀)
  refine (tendsto_bromwich_bgkDensityDeriv A hτ hk₀ ht).congr fun S ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [bgkQ1_of_im_pos _ _ _ (by rw [bromwichZetaPath_im]; positivity)]

/-- Unconditional $L^1(\mathbb{R})$ Bromwich integral identity for $\hat{\rho}'(t)$ ($t > 0$,
$k_0 \neq 0$). -/
theorem integral_bromwich_bgkDensityDeriv {d : ℕ} (A : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    (-(A : ℂ) * (τ : ℂ) * (‖intModeToEuclid k₀‖ : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ s : ℝ,
        bgkQ1 ‖intModeToEuclid k₀‖ τ t (bromwichZetaPath ‖intModeToEuclid k₀‖ τ s) *
          (-((‖intModeToEuclid k₀‖ : ℂ)⁻¹)) =
      deriv (bgkDensityMode A τ ‖intModeToEuclid k₀‖) t := by
  let r : ℝ := ‖intModeToEuclid k₀‖
  have hr : 0 < r := norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk₀)
  have hβ : 0 < τ * r := mul_pos hτ hr
  obtain ⟨C₀, hC₀0, hC₀⟩ := norm_bgkW1BranchPos_inv_one_add_sq_of_strip hβ le_rfl
  let g : ℝ → ℂ := fun s ↦
    bgkQ1 r τ t (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹))
  have hg_cont : Continuous g := by
    have hq_cont : Continuous (fun s : ℝ ↦ bgkQ1 r τ t (bromwichZetaPath r τ s)) := by
      have heq : (fun s : ℝ ↦ bgkQ1 r τ t (bromwichZetaPath r τ s)) =
          fun s : ℝ ↦ bgkQ1BranchPos r τ t (bromwichZetaPath r τ s) := funext fun s ↦
        bgkQ1_of_im_pos _ _ _ (by rw [bromwichZetaPath_im]; positivity)
      have hpath_cont : Continuous (bromwichZetaPath r τ) := by
        rw [bromwichZetaPath_def]; fun_prop
      rw [heq]; simp_rw [bgkQ1BranchPos_apply]
      refine ((differentiableOn_bgkW1BranchPos hβ).continuousOn.comp_continuous hpath_cont
        fun s ↦ ?_).mul (by fun_prop)
      dsimp only [Set.mem_ofPred_eq]; rw [bromwichZetaPath_im]
      exact (plasmaDispersionRoot_im_lt_inv hβ).trans_eq (by rw [mul_comm])
    exact hq_cont.mul continuous_const
  have hg_int : Integrable g := by
    refine ((integrable_inv_one_add_sq).const_mul
      (C₀ * max 1 (r ^ 2) * r⁻¹)).mono' hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    have him : (bromwichZetaPath r τ s).im = (τ * r)⁻¹ := by
      rw [bromwichZetaPath_im, mul_comm]
    have hre : |s / r| ≤ ‖bromwichZetaPath r τ s‖ := by
      simpa [bromwichZetaPath_re, neg_div, abs_neg] using
        Complex.abs_re_le_norm (bromwichZetaPath r τ s)
    have hsq : (1 + s ^ 2) * (max 1 (r ^ 2))⁻¹ ≤ 1 + ‖bromwichZetaPath r τ s‖ ^ 2 := by
      have hm : (1 : ℝ) ≤ max 1 (r ^ 2) ∧ r ^ 2 ≤ max 1 (r ^ 2) :=
        ⟨le_max_left _ _, le_max_right _ _⟩
      have h1 : (max 1 (r ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm.1
      have h2 : s ^ 2 * (max 1 (r ^ 2))⁻¹ ≤ s ^ 2 / r ^ 2 := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hr) hm.2)
          (sq_nonneg _)
      have h3 : s ^ 2 / r ^ 2 ≤ ‖bromwichZetaPath r τ s‖ ^ 2 := by
        simpa [div_pow, sq_abs] using
          sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (abs_nonneg _)) hre
      linarith
    have hW := hC₀ (bromwichZetaPath r τ s) him.ge him.le
    dsimp only [g]
    rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_bgkQ1_eq,
      him, bgkW1_of_im_pos _ (by rw [him]; positivity)]
    have hexp0 : τ * r * (τ * r)⁻¹ - 1 = 0 := by rw [mul_inv_cancel₀ hβ.ne', sub_self]
    rw [hexp0, zero_mul, zero_div, Real.exp_zero, mul_one]
    calc ‖bgkW1BranchPos (τ * r) (bromwichZetaPath r τ s)‖ * r⁻¹
        ≤ (C₀ * (1 + ‖bromwichZetaPath r τ s‖ ^ 2)⁻¹) * r⁻¹ := by gcongr
      _ ≤ (C₀ * ((1 + s ^ 2) * (max 1 (r ^ 2))⁻¹)⁻¹) * r⁻¹ := by gcongr
      _ = C₀ * max 1 (r ^ 2) * r⁻¹ * (1 + s ^ 2)⁻¹ := by rw [mul_inv, inv_inv]; ring
  have hlim_int := (intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot
    tendsto_id).const_mul (-(A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I))
  exact tendsto_nhds_unique hlim_int (tendsto_bromwich_bgkDensityDeriv_bgkQ1 A hτ hk₀ ht)

/-- Bromwich contour inversion for $\hat{\rho}(t)$ with $0 < r, \tau, t$. -/
theorem tendsto_bromwich_bgkDensityMode_of_pos (A : ℝ) {τ r t : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (ht : 0 < t) :
    Tendsto (fun S : ℝ ↦
      (-(A : ℂ) * (τ : ℂ) * (r : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ s in (-S)..S, bgkQ2BranchPos r τ t (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹)))
      atTop (𝓝 (bgkDensityMode A τ r t)) := by
  let ζ : ℂ → ℂ := fun s ↦ Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)
  let L₂ : ℂ → ℂ := fun s ↦ (A : ℂ) * (τ : ℂ) * bgkW2BranchPos (τ * r) (ζ s) - (A : ℂ) / (s + 1)
  have hβ : 0 < τ * r := mul_pos hτ hr
  have hcont : ContinuousOn
      (fun u : ℝ ↦ bgkDensityMode A τ r u - (A : ℂ) * Complex.exp (-(u : ℂ))) (Ioi 0) :=
    ((continuousOn_bgkDensityMode A hτ r).mono Ioi_subset_Ici_self).sub
      (Continuous.continuousOn (by fun_prop))
  have hbd : ∃ M : ℝ, ∀ u : ℝ, 0 < u →
      ‖bgkDensityMode A τ r u - (A : ℂ) * Complex.exp (-(u : ℂ))‖ ≤ M := by
    refine ⟨2 * |A|, fun u hu ↦ ?_⟩
    have h1 : ‖bgkDensityMode A τ r u‖ ≤ |A| := norm_bgkDensityMode_le A hτ r hu.le
    have h2 : ‖(A : ℂ) * Complex.exp (-(u : ℂ))‖ ≤ |A| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show (-(u : ℂ)) = ((-u : ℝ) : ℂ) from (Complex.ofReal_neg u).symm,
        Complex.norm_exp, Complex.ofReal_re]
      exact mul_le_of_le_one_right (abs_nonneg A) (Real.exp_le_one_iff.mpr (by linarith))
    calc ‖_ - _‖ ≤ ‖bgkDensityMode A τ r u‖ + ‖(A : ℂ) * Complex.exp (-(u : ℂ))‖ :=
          norm_sub_le _ _
      _ ≤ |A| + |A| := add_le_add h1 h2
      _ = 2 * |A| := by ring
  have hdiff : DifferentiableOn ℂ L₂ {s : ℂ | 0 ≤ s.re} := by
    refine ((differentiableOn_const _).mul ((differentiableOn_bgkW2BranchPos hβ).comp
      (by fun_prop) fun s hs ↦ ?_)).sub ((differentiableOn_const _).div
      (differentiableOn_id.add (differentiableOn_const 1)) fun s hs h0 ↦ ?_)
    · exact (plasmaDispersionRoot_im_lt_inv hβ).trans_le (inv_le_im_laplaceZeta hr hτ hs)
    · have hre : s.re = -1 := by simpa using congrArg Complex.re (eq_neg_of_add_eq_zero_left h0)
      have hs0 : (0 : ℝ) ≤ s.re := hs
      linarith
  have heq : ∀ s : ℂ, 0 < s.re → L₂ s =
      PaleyWiener.oneSidedLaplace
        (fun u : ℝ ↦ bgkDensityMode A τ r u - (A : ℂ) * Complex.exp (-(u : ℂ))) s :=
    fun s hs ↦ by
      rw [PaleyWiener.oneSidedLaplace_def]
      have h1 : IntegrableOn (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * bgkDensityMode A τ r u)
          (Ioi 0) := integrableOn_cexp_neg_mul_bgkDensityMode A hτ r hs
      have h2 : IntegrableOn (fun u : ℝ ↦
          Complex.exp (-s * (u : ℂ)) * ((A : ℂ) * Complex.exp (-(u : ℂ)))) (Ioi 0) := by
        refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul |A|).mono'
          (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
          show (-(u : ℂ)) = ((-u : ℝ) : ℂ) from (Complex.ofReal_neg u).symm,
          Complex.norm_exp, Complex.ofReal_re]
        have hre : (-s * (u : ℂ)).re = -s.re * u := by simp
        have hu0 : 0 ≤ u := hu.le
        rw [hre]
        calc Real.exp (-s.re * u) * (|A| * Real.exp (-u))
            = |A| * (Real.exp (-s.re * u) * Real.exp (-u)) := by ring
          _ ≤ |A| * (Real.exp (-s.re * u) * 1) := by
              gcongr; exact Real.exp_le_one_iff.mpr (by linarith [hu0])
          _ = |A| * Real.exp (-s.re * u) := by ring
      have hrew : (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) *
            (bgkDensityMode A τ r u - (A : ℂ) * Complex.exp (-(u : ℂ)))) =
          fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * bgkDensityMode A τ r u -
            Complex.exp (-s * (u : ℂ)) * ((A : ℂ) * Complex.exp (-(u : ℂ))) :=
        funext fun u ↦ mul_sub _ _ _
      rw [hrew, integral_sub h1 h2, ← PaleyWiener.oneSidedLaplace_def,
        ← PaleyWiener.oneSidedLaplace_def, oneSidedLaplace_bgkDensityMode A hτ hr hs,
        oneSidedLaplace_cexp_neg A hs]
  obtain ⟨C, _, hC⟩ := norm_laplaceRemainder_inv_one_add_sq A hτ hr
  have hdecay : ∃ C' : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖L₂ s‖ ≤ C' * (1 + s.im ^ 2)⁻¹ :=
    ⟨C, hC⟩
  have hlim_sub := tendsto_verticalSegment_zero_of_oneSidedLaplace hcont hbd hdiff heq hdecay ht
  have hlim_pole := tendsto_verticalSegment_cexp_neg_div_add_one A ht
  have hlim_sum := hlim_sub.add hlim_pole
  rw [Complex.ofReal_exp, Complex.ofReal_neg, sub_add_cancel] at hlim_sum
  refine hlim_sum.congr fun S ↦ ?_
  have hcont_w2 : Continuous (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
      ((A : ℂ) * (τ : ℂ) * bgkW2BranchPos (τ * r) (ζ ((y : ℂ) * Complex.I))) * Complex.I) := by
    refine ((Continuous.mul (by fun_prop) (continuous_const.mul
      ((differentiableOn_bgkW2BranchPos hβ).continuousOn.comp_continuous (by fun_prop)
        fun y ↦ ?_))).mul continuous_const)
    exact (plasmaDispersionRoot_im_lt_inv hβ).trans_le
      (inv_le_im_laplaceZeta hr hτ (by simp : 0 ≤ ((y : ℂ) * Complex.I).re))
  have hcont_p : Continuous (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
      ((A : ℂ) / ((y : ℂ) * Complex.I + 1)) * Complex.I) := by
    refine ((Continuous.mul (by fun_prop) (continuous_const.div (by fun_prop) fun y h0 ↦ ?_)).mul
      continuous_const)
    have := congrArg Complex.re h0; simp at this
  have hsplit_int : (∫ y in (-S)..S, Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
        L₂ ((y : ℂ) * Complex.I) * Complex.I) +
      (∫ y in (-S)..S, Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
        ((A : ℂ) / ((y : ℂ) * Complex.I + 1)) * Complex.I) =
      ∫ y in (-S)..S, Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
        ((A : ℂ) * (τ : ℂ) * bgkW2BranchPos (τ * r) (ζ ((y : ℂ) * Complex.I))) * Complex.I := by
    rw [← intervalIntegral.integral_add (hcont_w2.sub hcont_p |>.intervalIntegrable _ _ |>.congr
      (fun y _ ↦ by dsimp only [Pi.sub_apply, L₂]; ring))
      (hcont_p.intervalIntegrable (-S) S)]
    exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [L₂]; ring
  have hQ : ∀ y : ℝ, Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
        ((A : ℂ) * (τ : ℂ) * bgkW2BranchPos (τ * r) (ζ ((y : ℂ) * Complex.I))) * Complex.I =
      (A : ℂ) * (τ : ℂ) * Complex.I *
        bgkQ2BranchPos r τ t (bromwichZetaPath r τ y) := fun y ↦ by
    dsimp only [ζ]
    rw [bromwichZetaPath_eq_laplaceZeta hr hτ y, bgkQ2BranchPos_apply,
      show τ * r = r * τ from mul_comm τ r]
    have hexp : Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) =
        Complex.exp (-(((r * τ : ℝ) : ℂ) * bromwichZetaPath r τ y * Complex.I + 1) *
          (t : ℂ) / (τ : ℂ)) := by
      congr 1; rw [bromwichZetaPath_apply]; push_cast
      field_simp [hr.ne', hτ.ne']; ring_nf; rw [Complex.I_sq]; ring
    rw [hexp]; ring
  rw [← mul_add, hsplit_int]
  simp_rw [hQ, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp [Complex.two_pi_I_ne_zero, hr_ne]

/-- Bromwich contour inversion for $\hat{\rho}(t)$ at $k_0 \neq 0$,
$\tau > 0$, $t > 0$. -/
theorem tendsto_bromwich_bgkDensityMode {d : ℕ} (A : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun S : ℝ ↦
      (-(A : ℂ) * (τ : ℂ) * (‖intModeToEuclid k₀‖ : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ s in (-S)..S,
          bgkQ2BranchPos ‖intModeToEuclid k₀‖ τ t (bromwichZetaPath ‖intModeToEuclid k₀‖ τ s) *
            (-((‖intModeToEuclid k₀‖ : ℂ)⁻¹)))
      atTop (𝓝 (bgkDensityMode A τ ‖intModeToEuclid k₀‖ t)) :=
  tendsto_bromwich_bgkDensityMode_of_pos A hτ
    (norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk₀)) ht

/-- Equivalent Bromwich inversion written with the principal branch
`bgkQ2`. -/
theorem tendsto_bromwich_bgkDensityMode_bgkQ2 {d : ℕ} (A : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun S : ℝ ↦
      (-(A : ℂ) * (τ : ℂ) * (‖intModeToEuclid k₀‖ : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ s in (-S)..S,
          bgkQ2 ‖intModeToEuclid k₀‖ τ t (bromwichZetaPath ‖intModeToEuclid k₀‖ τ s) *
            (-((‖intModeToEuclid k₀‖ : ℂ)⁻¹)))
      atTop (𝓝 (bgkDensityMode A τ ‖intModeToEuclid k₀‖ t)) := by
  have hr : 0 < ‖intModeToEuclid k₀‖ :=
    norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk₀)
  refine (tendsto_bromwich_bgkDensityMode A hτ hk₀ ht).congr fun S ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [bgkQ2_of_im_pos _ _ _ (by rw [bromwichZetaPath_im]; positivity)]

end Papers.arxiv_2601_15259
end
end
