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

public import Papers.arxiv_2601_15259.NonHydrodynamicResidues

import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Supercritical Contour Deformation and Horizontal-Strip Shift

Real-axis deformation in the strictly supercritical regime ($\sqrt{\pi/2} < \tau r$, with the
repaired Bromwich orientation sign) and the repaired horizontal-strip contour shift to
$\mathrm{Im}\,\zeta = -Y < -y_{\tau r}$ valid across the full supercritical regime
$\sqrt{\pi/2} \le \tau r$ (including the critical boundary $\tau r = \sqrt{\pi/2}$) for
`arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.integrable_bgkQ1BranchPos_real_of_supercritical`,
  `Papers.arxiv_2601_15259.tendsto_bromwich_integral_bgkQ1_eq_neg_real`,
  `Papers.arxiv_2601_15259.integral_real_bgkDensityDeriv_of_supercritical`,
  `Papers.arxiv_2601_15259.tendsto_bromwich_integral_bgkQ2_add_real_zero`,
  `Papers.arxiv_2601_15259.tendsto_real_bgkDensityMode_of_supercritical`:
  repaired supercritical real-axis deformation for $\sqrt{\pi/2} < \tau r$.
* `Papers.arxiv_2601_15259.integrable_bgkQ1BranchPos_shifted`,
  `Papers.arxiv_2601_15259.integrable_bgkQ2StripRemainder`,
  `Papers.arxiv_2601_15259.tendsto_bromwich_bgkQ1_shifted_strip`,
  `Papers.arxiv_2601_15259.tendsto_bromwich_bgkQ2_shifted_strip`:
  shifted-strip integrability and horizontal-strip Bromwich contour shift.
* `Papers.arxiv_2601_15259.bgkDensityDeriv_eq_residue_add_shifted_strip`,
  `Papers.arxiv_2601_15259.bgkDensityMode_eq_residue_add_shifted_strip`,
  `Papers.arxiv_2601_15259.exists_shifted_strip_remainder_bound`:
  exact residue-plus-remainder formulas for $\hat{\rho}'(t)$ and $\hat{\rho}(t)$ and
  exponential remainder bounds for all $\sqrt{\pi/2} \le \tau r$.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 5.2
  (eqs. 565, lines 546--678).

## Formalization Notes

* **Orientation sign on $\gamma_S$ (`arXiv:2601.15259v1`, Section 5.2, eq. 565)**: since
  $\gamma_S(s) = \mathrm{i}/(r\tau) - s/r$ traverses the horizontal line from right to left,
  $\lim_{S\to\infty} \int_{\gamma_S} Q_j^+(\zeta)\,d\zeta = -\lim_{S\to\infty}
  \int_{-S/r}^{S/r} Q_j^+(x)\,dx$ when $\beta > \sqrt{\pi/2}$.
* **Critical boundary and lower-semicircle bypass**: at $\beta = \sqrt{\pi/2}$ the pole
  $\hat{\zeta}_\beta = 0$ lies on the real axis, and the lower semicircle $C_S$ encounters
  super-exponential blowup of $Z^+$ in the Stokes sector $-3\pi/4 < \arg\zeta < -\pi/4$. Shifting
  the Bromwich contour to a pole-free horizontal line $\mathrm{Im}\,\zeta = -Y < -y_\beta$ inside
  a rectangle bypasses both obstacles cleanly across all $\beta \ge \sqrt{\pi/2}$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped Interval

namespace Papers.arxiv_2601_15259

/-! ### 1. Rectangular Contour Helpers and Envelope Bounds -/

private lemma differentiableOn_bgkQ1BranchPos_of_sub (r τ t : ℝ) {U : Set ℂ}
    (hU : ∀ ζ ∈ U, Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ ≠ 0) :
    DifferentiableOn ℂ (bgkQ1BranchPos r τ t) U := fun ζ hζ ↦ by
  rw [bgkQ1BranchPos_def, bgkW1BranchPos_def]
  have hw : DifferentiableAt ℂ (fun z : ℂ ↦ (z * plasmaDispersionBranchPos z + 1) /
      (Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos z)) ζ :=
    ((differentiableAt_id.mul (differentiable_plasmaDispersionBranchPos ζ)).add
      (differentiableAt_const 1)).div
      ((differentiableAt_const _).sub (differentiable_plasmaDispersionBranchPos ζ)) (hU ζ hζ)
  exact (hw.mul (by fun_prop)).differentiableWithinAt

private lemma differentiableOn_bgkQ2BranchPos_of_sub (r τ t : ℝ) {U : Set ℂ}
    (hU : ∀ ζ ∈ U, Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ ≠ 0) :
    DifferentiableOn ℂ (bgkQ2BranchPos r τ t) U := fun ζ hζ ↦ by
  rw [bgkQ2BranchPos_def, bgkW2BranchPos_def]
  have hw : DifferentiableAt ℂ (fun z : ℂ ↦ plasmaDispersionBranchPos z /
      (Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos z)) ζ :=
    (differentiable_plasmaDispersionBranchPos ζ).div
      ((differentiableAt_const _).sub (differentiable_plasmaDispersionBranchPos ζ)) (hU ζ hζ)
  exact (hw.mul (by fun_prop)).differentiableWithinAt

private lemma integral_bromwichZetaPath_eq (r τ S : ℝ) (hr : 0 < r) (hτ : 0 < τ) (f : ℂ → ℂ) :
    (∫ s in (-S)..S, f (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹))) =
      -∫ x in (-S / r)..(S / r), f ((x : ℂ) + (((τ * r)⁻¹ : ℝ) : ℂ) * Complex.I) := by
  have hpath : ∀ s : ℝ, bromwichZetaPath r τ s =
      ((-r⁻¹ * s : ℝ) : ℂ) + (((τ * r)⁻¹ : ℝ) : ℂ) * Complex.I := fun s ↦ by
    rw [bromwichZetaPath_apply]; push_cast; field_simp [hr.ne', hτ.ne']; ring
  let h : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (((τ * r)⁻¹ : ℝ) : ℂ) * Complex.I)
  have hcov := intervalIntegral.integral_comp_mul_left h (a := -S) (b := S)
    (c := -r⁻¹) (neg_ne_zero.mpr (inv_pos.mpr hr).ne')
  rw [Complex.real_smul, show -r⁻¹ * (-S) = S / r by field_simp [hr.ne'],
    show -r⁻¹ * S = -S / r by field_simp [hr.ne'],
    show ((-r⁻¹)⁻¹ : ℝ) = -r by field_simp [hr.ne'],
    intervalIntegral.integral_symm (-S / r) (S / r)] at hcov
  have hcongr : (∫ s in (-S)..S, f (bromwichZetaPath r τ s)) =
      ∫ s in (-S)..S, h (-r⁻¹ * s) :=
    intervalIntegral.integral_congr fun s _ ↦ by dsimp only [h]; rw [hpath s]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [intervalIntegral.integral_mul_const, hcongr, hcov]
  set I := ∫ x in (-S / r)..(S / r), h x; push_cast; field_simp [hrc]

private lemma tendsto_vertical_edge_bgkQ_zero {r τ t a σ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (ht : 0 ≤ t) (ha : a ≤ (τ * r)⁻¹) (hσ : σ ^ 2 = 1) {f : ℂ → ℂ} {C R₀ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ ζ : ℂ, R₀ ≤ ‖ζ‖ → |ζ.im| ≤ max |a| |(τ * r)⁻¹| → ‖f ζ‖ ≤ C * ‖ζ‖⁻¹) :
    Tendsto (fun S : ℝ ↦ ∫ y in a..((τ * r)⁻¹),
      f (((σ * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((τ * r : ℝ) : ℂ) * (((σ * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Complex.I + 1) * (t : ℂ) / (τ : ℂ)))
      atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h0 : Tendsto (fun S : ℝ ↦ (((τ * r)⁻¹ - a) * (C * r)) * S⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (((τ * r)⁻¹ - a) * (C * r))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (r * max R₀ 1)] with S hS
  have hS_pos : 0 < S := lt_of_lt_of_le hr
    ((mul_one r).symm.trans_le ((mul_le_mul_of_nonneg_left (le_max_right R₀ 1) hr.le).trans hS))
  have hSr_pos : 0 < S / r := div_pos hS_pos hr
  have hSr_R₀ : R₀ ≤ S / r := (le_div_iff₀ hr).mpr
    ((by ring : R₀ * r = r * R₀).trans_le
      ((mul_le_mul_of_nonneg_left (le_max_left R₀ 1) hr.le).trans hS))
  have hσ_abs : |σ| = 1 := by rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp
  have hle : ∀ y ∈ Ι a ((τ * r)⁻¹),
      ‖f (((σ * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((τ * r : ℝ) : ℂ) * (((σ * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Complex.I + 1) * (t : ℂ) / (τ : ℂ))‖ ≤ (C * r) * S⁻¹ := fun y hy ↦ by
    rw [uIoc_of_le ha] at hy
    set ζ : ℂ := ((σ * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hnorm_ge : S / r ≤ ‖ζ‖ := by
      have hre : |ζ.re| = S / r := by
        rw [show ζ.re = σ * (S / r) by simp [ζ], abs_mul, hσ_abs, one_mul, abs_of_pos hSr_pos]
      exact hre ▸ Complex.abs_re_le_norm ζ
    have him_le : |ζ.im| ≤ max |a| |(τ * r)⁻¹| := by
      rw [show ζ.im = y by simp [ζ], abs_le]
      exact ⟨by linarith [hy.1, neg_abs_le a, le_max_left |a| |(τ * r)⁻¹|],
        by linarith [hy.2, le_abs_self (τ * r)⁻¹, le_max_right |a| |(τ * r)⁻¹|]⟩
    have hf_bd : ‖f ζ‖ ≤ (C * r) * S⁻¹ := by
      calc ‖f ζ‖ ≤ C * ‖ζ‖⁻¹ := hbd ζ (hSr_R₀.trans hnorm_ge) him_le
        _ ≤ C * (S / r)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hSr_pos hnorm_ge) hC
        _ = (C * r) * S⁻¹ := by field_simp [hr.ne', hS_pos.ne']
    have hexp_le : ‖Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) *
        (t : ℂ) / (τ : ℂ))‖ ≤ 1 := by
      rw [norm_bgkQ_exp_factor, show ζ.im = y by simp [ζ], Real.exp_le_one_iff]
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ ht) hτ.le
      have hmul := mul_le_mul_of_nonneg_left hy.2 (mul_pos hτ hr).le
      rw [mul_inv_cancel₀ (mul_pos hτ hr).ne'] at hmul; linarith
    rw [norm_mul]
    exact (mul_le_mul hf_bd hexp_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hle).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr ha)]; ring)

private lemma tendsto_vertical_edges_of_bound {r τ t a : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (ht : 0 ≤ t) (ha : a ≤ (τ * r)⁻¹) {W : ℂ → ℂ} {C R₀ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ ζ : ℂ, R₀ ≤ ‖ζ‖ → |ζ.im| ≤ max |a| |(τ * r)⁻¹| → ‖W ζ‖ ≤ C * ‖ζ‖⁻¹) :
    Tendsto (fun S : ℝ ↦
      Complex.I * (∫ y in a..((τ * r)⁻¹), W (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((τ * r : ℝ) : ℂ) * (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Complex.I + 1) * (t : ℂ) / (τ : ℂ))) -
      Complex.I * (∫ y in a..((τ * r)⁻¹), W (((-S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((τ * r : ℝ) : ℂ) * (((-S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Complex.I + 1) * (t : ℂ) / (τ : ℂ)))) atTop (𝓝 0) := by
  have hR := (tendsto_vertical_edge_bgkQ_zero hr hτ ht ha (one_pow 2) hC hbd).const_mul Complex.I
  have hL := (tendsto_vertical_edge_bgkQ_zero hr hτ ht ha (by norm_num : (-1 : ℝ) ^ 2 = 1)
    hC hbd).const_mul Complex.I
  have h0 : Tendsto (fun S : ℝ ↦
      Complex.I * (∫ y in a..((τ * r)⁻¹),
        W (((1 * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((τ * r : ℝ) : ℂ) * (((1 * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            Complex.I + 1) * (t : ℂ) / (τ : ℂ))) -
      Complex.I * (∫ y in a..((τ * r)⁻¹),
        W ((((-1 : ℝ) * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((τ * r : ℝ) : ℂ) * ((((-1 : ℝ) * (S / r) : ℝ) : ℂ) +
            (y : ℂ) * Complex.I) * Complex.I + 1) * (t : ℂ) / (τ : ℂ)))) atTop (𝓝 0) := by
    simpa using hR.sub hL
  exact h0.congr fun S ↦ by simp only [one_mul, neg_one_mul, neg_div]

private lemma tendsto_vertical_edges_bgkQ1_zero {r τ t a : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (ht : 0 ≤ t) (ha : a ≤ (τ * r)⁻¹) :
    Tendsto (fun S : ℝ ↦
      Complex.I * (∫ y in a..((τ * r)⁻¹),
        bgkQ1BranchPos r τ t (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in a..((τ * r)⁻¹),
        bgkQ1BranchPos r τ t (((-S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
  obtain ⟨R, _, C₁, hC₁, _, _, _, _, hbd⟩ :=
    norm_bgkW1BranchPos_strip_bounds (mul_pos hτ hr) (max |a| |(τ * r)⁻¹|)
  refine (tendsto_vertical_edges_of_bound (W := bgkW1BranchPos (τ * r)) hr hτ ht ha hC₁.le
    (R₀ := max R 1) fun ζ hζR hζY ↦ ?_).congr fun _ ↦ by
      simp only [bgkQ1BranchPos_apply]
  have hinv : ‖ζ‖⁻¹ ^ 2 ≤ ‖ζ‖⁻¹ := by
    rw [sq]; exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _))
      (inv_le_one_of_one_le₀ ((le_max_right R 1).trans hζR))
  exact (hbd ζ ((le_max_left R 1).trans hζR) hζY).1.trans (mul_le_mul_of_nonneg_left hinv hC₁.le)

private lemma tendsto_vertical_edges_bgkQ2_zero {r τ t a : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (ht : 0 ≤ t) (ha : a ≤ (τ * r)⁻¹) :
    Tendsto (fun S : ℝ ↦
      Complex.I * (∫ y in a..((τ * r)⁻¹),
        bgkQ2BranchPos r τ t (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in a..((τ * r)⁻¹),
        bgkQ2BranchPos r τ t (((-S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
  obtain ⟨R, _, C₁, hC₁, _, _, _, _, hbd⟩ :=
    norm_bgkW2BranchPos_strip_bounds (mul_pos hτ hr) (max |a| |(τ * r)⁻¹|)
  exact (tendsto_vertical_edges_of_bound (W := bgkW2BranchPos (τ * r)) hr hτ ht ha hC₁.le
    (R₀ := R) fun ζ hζR hζY ↦ (hbd ζ hζR hζY).1).congr fun _ ↦ by
      simp only [bgkQ2BranchPos_apply]

private lemma bromwich_eq_rectBoundary_sub {r τ a S : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    {f : ℂ → ℂ}
    (hf : ContinuousOn f (frontier (Complex.Rectangle
      (((-S / r : ℝ) : ℂ) + (a : ℂ) * Complex.I)
      (((S / r : ℝ) : ℂ) + (((τ * r)⁻¹ : ℝ) : ℂ) * Complex.I)))) :
    (∫ s in (-S)..S, f (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹))) =
      (∫ u in (0 : ℝ)..4,
        deriv (Complex.rectBoundary (((-S / r : ℝ) : ℂ) + (a : ℂ) * Complex.I)
          (((S / r : ℝ) : ℂ) + (((τ * r)⁻¹ : ℝ) : ℂ) * Complex.I)) u •
          f (Complex.rectBoundary (((-S / r : ℝ) : ℂ) + (a : ℂ) * Complex.I)
            (((S / r : ℝ) : ℂ) + (((τ * r)⁻¹ : ℝ) : ℂ) * Complex.I) u)) -
      (∫ x in (-S / r)..(S / r), f ((x : ℂ) + (a : ℂ) * Complex.I)) -
      (Complex.I * (∫ y in a..((τ * r)⁻¹),
        f (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
       Complex.I * (∫ y in a..((τ * r)⁻¹),
        f (((-S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
  let z : ℂ := ((-S / r : ℝ) : ℂ) + (a : ℂ) * Complex.I
  let w : ℂ := ((S / r : ℝ) : ℂ) + (((τ * r)⁻¹ : ℝ) : ℂ) * Complex.I
  have hrect := Complex.integral_rectBoundary (z := z) (w := w) hf
  have hzre : z.re = -S / r := by simp [z]
  have hwre : w.re = S / r := by simp [w]
  have hzim : z.im = a := by simp [z]
  have hwim : w.im = (τ * r)⁻¹ := by simp [w]
  rw [hzre, hwre, hzim, hwim] at hrect
  dsimp only [z, w] at hrect
  rw [integral_bromwichZetaPath_eq r τ S hr hτ f]
  simp only [smul_eq_mul] at hrect ⊢
  linear_combination -hrect

private lemma exists_horizontal_envelope_bound {y : ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (hbd : ∃ R C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, R ≤ |x| → ‖f x‖ ≤ C * ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ^ 2) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : ℝ, ‖f x‖ ≤ C' * (1 + x ^ 2)⁻¹ := by
  obtain ⟨R, C, hC, hbd⟩ := hbd
  let R' : ℝ := max R 1
  have hR1 : 1 ≤ R' := le_max_right R 1
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc (a := -R') (b := R')).exists_isMaxOn
    ⟨0, by linarith, by linarith⟩ hf.norm.continuousOn
  let C' : ℝ := max (max ‖f x₀‖ 0 * (1 + R' ^ 2)) (2 * C)
  refine ⟨C', le_max_of_le_right (by positivity), fun x ↦ ?_⟩
  by_cases hx : |x| ≤ R'
  · have h1 : 1 + x ^ 2 ≤ 1 + R' ^ 2 := by
      have : x ^ 2 ≤ R' ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
      gcongr
    calc ‖f x‖ ≤ max ‖f x₀‖ 0 := (hx₀ (abs_le.mp hx)).trans (le_max_left _ _)
      _ ≤ max ‖f x₀‖ 0 * (1 + R' ^ 2) * (1 + x ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ ≤ C' * (1 + x ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
  · push Not at hx
    have hx_pos : 0 < |x| := by linarith
    have hnorm : |x| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
    have hinv2 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ^ 2 ≤ (|x| ^ 2)⁻¹ := by
      simpa only [inv_pow] using inv_anti₀ (sq_pos_of_pos hx_pos) (sq_le_sq' (by linarith) hnorm)
    have hsq : 1 + x ^ 2 ≤ 2 * |x| ^ 2 := by
      rw [sq_abs]
      nlinarith [show 1 ≤ x ^ 2 by simpa [sq_abs] using sq_le_sq' (by linarith) (hR1.trans hx.le)]
    calc ‖f x‖ ≤ C * ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ^ 2 :=
          hbd x ((le_max_left R 1).trans hx.le)
      _ ≤ C * (|x| ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv2 hC
      _ ≤ (2 * C) * (1 + x ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity), mul_right_comm,
            mul_inv_le_iff₀ (sq_pos_of_pos hx_pos)]
          calc C * (1 + x ^ 2) ≤ C * (2 * |x| ^ 2) := by gcongr
            _ = 2 * C * |x| ^ 2 := by ring
      _ ≤ C' * (1 + x ^ 2)⁻¹ := by gcongr; exact le_max_right _ _

private lemma integrable_horizontal_of_strip_sq {y : ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (hbd : ∃ R C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, R ≤ |x| → ‖f x‖ ≤ C * ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ^ 2) :
    Integrable f := by
  obtain ⟨C', _, hpt⟩ := exists_horizontal_envelope_bound hf hbd
  exact ((integrable_inv_one_add_sq.const_mul C').mono' hf.aestronglyMeasurable
    (Eventually.of_forall hpt))

private lemma exists_horizontal_L1_norm_bound {y : ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (hbd : ∃ R C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, R ≤ |x| → ‖f x‖ ≤ C * ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∫ x : ℝ, ‖f x‖ ≤ K := by
  obtain ⟨C', _, hpt⟩ := exists_horizontal_envelope_bound hf hbd
  have hint_f : Integrable (fun x : ℝ ↦ ‖f x‖) :=
    ((integrable_inv_one_add_sq.const_mul C').mono' hf.norm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x))
  refine ⟨C' * Real.pi, by positivity, ?_⟩
  have hle := integral_mono hint_f (integrable_inv_one_add_sq.const_mul C') hpt
  rwa [integral_const_mul, integral_univ_inv_one_add_sq] at hle

/-! ### 2. Supercritical Real-Axis Deformation ($\sqrt{\pi/2} < \tau r$) -/

private lemma bromwich_real_axis_rect_eq {r τ S : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hβ : Real.sqrt (Real.pi / 2) < τ * r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {ζ : ℂ | (plasmaDispersionRoot (τ * r)).im < ζ.im}) :
    (∫ s in (-S)..S, f (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹))) =
      -(∫ x in (-S / r)..(S / r), f (x : ℂ)) -
      (Complex.I * (∫ y in (0 : ℝ)..((τ * r)⁻¹),
        f (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
       Complex.I * (∫ y in (0 : ℝ)..((τ * r)⁻¹),
        f (((-S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
  have hβ_pos : 0 < τ * r := mul_pos hτ hr
  have him_neg : (plasmaDispersionRoot (τ * r)).im < 0 :=
    (plasmaDispersionRoot_im_neg_iff hβ_pos).mpr hβ
  let U : Set ℂ := {ζ : ℂ | (plasmaDispersionRoot (τ * r)).im < ζ.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let z : ℂ := ((-S / r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I
  let w : ℂ := ((S / r : ℝ) : ℂ) + (((τ * r)⁻¹ : ℝ) : ℂ) * Complex.I
  have hRU : Complex.Rectangle z w ⊆ U := fun ζ hζ ↦ by
    have hz0 : (Complex.Rectangle z w) = [[-S / r, S / r]] ×ℂ [[0, (τ * r)⁻¹]] := by
      simp [Complex.Rectangle, z, w]
    rw [hz0, Complex.mem_reProdIm, uIcc_of_le (inv_pos.mpr hβ_pos).le] at hζ
    exact him_neg.trans_le hζ.2.1
  have hcauchy : (∫ u in (0 : ℝ)..4, deriv (Complex.rectBoundary z w) u •
      f (Complex.rectBoundary z w u)) = 0 := by
    simpa using TauCeti.Contour.classicalResidueTheorem_nullHomologous (S := (∅ : Finset ℂ))
      hU (hf.mono fun _ hx ↦ hx.1) (fun _ hs _ ↦ False.elim (Finset.notMem_empty _ hs))
      (Complex.isPiecewiseC1On_rectBoundary z w)
      (fun u _ ↦ hRU (Complex.rectBoundary_mem_rectangle u))
      ((Complex.rectBoundary_zero z w).trans (Complex.rectBoundary_four z w).symm)
      (fun _ _ hmem ↦ False.elim (Finset.notMem_empty _ hmem))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
  have hrect := bromwich_eq_rectBoundary_sub hr hτ
    (hf.continuousOn.mono ((Complex.isClosed_rectangle z w).frontier_subset.trans hRU))
  change _ = _ - _ - _ at hrect
  rw [show (∫ u in (0 : ℝ)..4, deriv (Complex.rectBoundary z w) u •
      f (Complex.rectBoundary z w u)) = 0 from hcauchy, zero_sub] at hrect
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hrect

/-- In the strictly supercritical regime $\sqrt{\pi/2} < \tau r$, $Q_1^+(r, \tau, t, \cdot)$ is
integrable on $\mathbb{R}$. -/
theorem integrable_bgkQ1BranchPos_real_of_supercritical {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hβ : Real.sqrt (Real.pi / 2) < τ * r) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ bgkQ1BranchPos r τ t (x : ℂ)) := by
  have hβ_pos : 0 < τ * r := mul_pos hτ hr
  have him_neg : (plasmaDispersionRoot (τ * r)).im < 0 :=
    (plasmaDispersionRoot_im_neg_iff hβ_pos).mpr hβ
  have hcont : Continuous (fun x : ℝ ↦ bgkQ1BranchPos r τ t (x : ℂ)) :=
    (differentiableOn_bgkQ1BranchPos_of_sub r τ t
      (U := {ζ : ℂ | (plasmaDispersionRoot (τ * r)).im < ζ.im})
      (fun _ hζ ↦ sub_plasmaDispersionBranchPos_ne_zero_of_im_gt hβ_pos hζ)).continuousOn
      |>.comp_continuous Complex.continuous_ofReal fun _ ↦ by simpa using him_neg
  obtain ⟨R, _, C₁, hC₁, _, _, _, _, hbd⟩ := norm_bgkW1BranchPos_strip_bounds hβ_pos 0
  refine integrable_horizontal_of_strip_sq (y := 0) hcont ⟨R, C₁, hC₁.le, fun x hxR ↦ ?_⟩
  have hW := (hbd (x : ℂ) (by simpa using hxR) (by simp)).1
  have hexp : Real.exp ((τ * r * (x : ℂ).im - 1) * t / τ) ≤ 1 := by
    rw [Complex.ofReal_im, mul_zero, zero_sub, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht) hτ.le
  rw [norm_bgkQ1BranchPos_eq, Complex.ofReal_zero, zero_mul, add_zero]
  exact (mul_le_mul hW hexp (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)

/-- Repaired supercritical Bromwich real-axis limit (`arXiv:2601.15259v1` eq. 565 with sign):
$\lim_{S\to\infty} \int_{\gamma_S} Q_1^+\,d\zeta = -\int_{\mathbb{R}} Q_1^+(x)\,dx$. -/
theorem tendsto_bromwich_integral_bgkQ1_eq_neg_real {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hβ : Real.sqrt (Real.pi / 2) < τ * r) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun S : ℝ ↦ ∫ s in (-S)..S,
      bgkQ1BranchPos r τ t (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹)))
      atTop (𝓝 (-∫ x : ℝ, bgkQ1BranchPos r τ t (x : ℂ))) := by
  have hβ_pos : 0 < τ * r := mul_pos hτ hr
  have hd : DifferentiableOn ℂ (bgkQ1BranchPos r τ t)
      {ζ : ℂ | (plasmaDispersionRoot (τ * r)).im < ζ.im} :=
    differentiableOn_bgkQ1BranchPos_of_sub r τ t fun _ hζ ↦
      sub_plasmaDispersionBranchPos_ne_zero_of_im_gt hβ_pos hζ
  have hreal_lim : Tendsto (fun S : ℝ ↦
      -(∫ x in (-S / r)..(S / r), bgkQ1BranchPos r τ t (x : ℂ)))
      atTop (𝓝 (-∫ x : ℝ, bgkQ1BranchPos r τ t (x : ℂ))) :=
    ((intervalIntegral_tendsto_integral
      (integrable_bgkQ1BranchPos_real_of_supercritical hr hτ hβ ht)
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hr))
      (tendsto_id.atTop_div_const hr)).congr fun S ↦ by
        dsimp only [Function.comp_def, id_eq]; rw [neg_div]).neg
  have hlim := hreal_lim.sub (tendsto_vertical_edges_bgkQ1_zero (a := 0) hr hτ ht
    (inv_pos.mpr hβ_pos).le)
  rw [sub_zero] at hlim
  exact hlim.congr fun S ↦ (bromwich_real_axis_rect_eq hr hτ hβ hd).symm

/-- Repaired real-axis formula for $\hat{\rho}'(t)$ in the strictly supercritical regime
$\sqrt{\pi/2} < \tau r$ ($0 < r, \tau, t$). -/
theorem integral_real_bgkDensityDeriv_of_supercritical (A : ℝ) {r τ : ℝ} (hr : 0 < r)
    (hτ : 0 < τ) (hβ : Real.sqrt (Real.pi / 2) < τ * r) {t : ℝ} (ht : 0 < t) :
    deriv (bgkDensityMode A τ r) t =
      ((A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ x : ℝ, bgkQ1BranchPos r τ t (x : ℂ) := by
  have h1 := tendsto_bromwich_bgkDensityDeriv_of_pos A hτ hr ht
  have h2 := (tendsto_bromwich_integral_bgkQ1_eq_neg_real hr hτ hβ ht.le).const_mul
    (-(A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I))
  rw [tendsto_nhds_unique h1 h2]; ring

/-- Repaired supercritical Bromwich vs. symmetric real-axis limit for $Q_2^+$
(`arXiv:2601.15259v1` eq. 565 with sign). -/
theorem tendsto_bromwich_integral_bgkQ2_add_real_zero {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hβ : Real.sqrt (Real.pi / 2) < τ * r) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun S : ℝ ↦
      (∫ s in (-S)..S, bgkQ2BranchPos r τ t (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹))) +
      ∫ x in (-S / r)..(S / r), bgkQ2BranchPos r τ t (x : ℂ)) atTop (𝓝 0) := by
  have hβ_pos : 0 < τ * r := mul_pos hτ hr
  have hd : DifferentiableOn ℂ (bgkQ2BranchPos r τ t)
      {ζ : ℂ | (plasmaDispersionRoot (τ * r)).im < ζ.im} :=
    differentiableOn_bgkQ2BranchPos_of_sub r τ t fun _ hζ ↦
      sub_plasmaDispersionBranchPos_ne_zero_of_im_gt hβ_pos hζ
  have hvert := (tendsto_vertical_edges_bgkQ2_zero (a := 0) hr hτ ht (inv_pos.mpr hβ_pos).le).neg
  rw [neg_zero] at hvert
  refine hvert.congr fun S ↦ ?_
  have hrect := bromwich_real_axis_rect_eq (S := S) hr hτ hβ hd
  linear_combination -hrect

/-- Repaired real-axis improper integral representation for $\hat{\rho}(t)$ in the strictly
supercritical regime $\sqrt{\pi/2} < \tau r$ ($0 < r, \tau, t$). -/
theorem tendsto_real_bgkDensityMode_of_supercritical (A : ℝ) {r τ : ℝ} (hr : 0 < r)
    (hτ : 0 < τ) (hβ : Real.sqrt (Real.pi / 2) < τ * r) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun S : ℝ ↦
      ((A : ℂ) * (τ : ℂ) * (r : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ x in (-S / r)..(S / r), bgkQ2BranchPos r τ t (x : ℂ))
      atTop (𝓝 (bgkDensityMode A τ r t)) := by
  have h1 := tendsto_bromwich_bgkDensityMode_of_pos A hτ hr ht
  have h2 := (tendsto_bromwich_integral_bgkQ2_add_real_zero hr hτ hβ ht.le).const_mul
    ((A : ℂ) * (τ : ℂ) * (r : ℂ) / (2 * (Real.pi : ℂ)))
  simpa using (h1.add h2).congr fun S ↦ by ring

/-! ### 3. Repaired Horizontal-Strip Contour Shift ($\sqrt{\pi/2} \le \tau r$) -/

private lemma strip_denom_ne_zero {β Y_gap : ℝ} (hβ : 0 < β)
    (huniq : ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ β⁻¹ →
      plasmaDispersionBranchPos ζ = Complex.I * (β : ℂ) → ζ = plasmaDispersionRoot β)
    {ζ : ℂ} (hlow : -Y_gap < ζ.im) (hne : ζ ≠ plasmaDispersionRoot β) :
    Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ ≠ 0 := by
  intro h0
  have heq : plasmaDispersionBranchPos ζ = Complex.I * (β : ℂ) := (sub_eq_zero.mp h0).symm
  rcases le_or_gt ζ.im β⁻¹ with hle | hgt
  · exact hne (huniq ζ hlow.le hle heq)
  · exact sub_plasmaDispersionBranchPos_ne_zero_of_im_gt hβ
      ((plasmaDispersionRoot_im_lt_inv hβ).trans hgt) h0

private lemma continuous_bgkW1_shifted {β Y Y_gap : ℝ} (hβ : 0 < β)
    (hY_low : zetaImagCoord β < Y) (hY_gap : Y < Y_gap)
    (huniq : ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ β⁻¹ →
      plasmaDispersionBranchPos ζ = Complex.I * (β : ℂ) → ζ = plasmaDispersionRoot β) :
    Continuous (fun x : ℝ ↦ bgkW1BranchPos β ((x : ℂ) - (Y : ℂ) * Complex.I)) := by
  have hc : Continuous (fun x : ℝ ↦ (x : ℂ) - (Y : ℂ) * Complex.I) := by fun_prop
  have hd : ∀ x : ℝ, Complex.I * (β : ℂ) -
      plasmaDispersionBranchPos ((x : ℂ) - (Y : ℂ) * Complex.I) ≠ 0 := fun x ↦
    strip_denom_ne_zero hβ huniq (by simp [hY_gap]) fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
  simp_rw [bgkW1BranchPos_def]
  exact ((hc.mul (differentiable_plasmaDispersionBranchPos.continuous.comp hc)).add
    continuous_const).div (continuous_const.sub
      (differentiable_plasmaDispersionBranchPos.continuous.comp hc)) hd

private lemma continuous_bgkW2_rem_shifted {β Y Y_gap : ℝ} (hβ : 0 < β) (hY_pos : 0 < Y)
    (hY_low : zetaImagCoord β < Y) (hY_gap : Y < Y_gap)
    (huniq : ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ β⁻¹ →
      plasmaDispersionBranchPos ζ = Complex.I * (β : ℂ) → ζ = plasmaDispersionRoot β) :
    Continuous (fun x : ℝ ↦ bgkW2BranchPos β ((x : ℂ) - (Y : ℂ) * Complex.I) +
      1 / (Complex.I * (β : ℂ) * ((x : ℂ) - (Y : ℂ) * Complex.I))) := by
  have hc : Continuous (fun x : ℝ ↦ (x : ℂ) - (Y : ℂ) * Complex.I) := by fun_prop
  have hne : ∀ x : ℝ, (x : ℂ) - (Y : ℂ) * Complex.I ≠ 0 := fun x h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hd : ∀ x : ℝ, Complex.I * (β : ℂ) -
      plasmaDispersionBranchPos ((x : ℂ) - (Y : ℂ) * Complex.I) ≠ 0 := fun x ↦
    strip_denom_ne_zero hβ huniq (by simp [hY_gap]) fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
  simp_rw [bgkW2BranchPos_def]
  exact ((differentiable_plasmaDispersionBranchPos.continuous.comp hc).div
    (continuous_const.sub (differentiable_plasmaDispersionBranchPos.continuous.comp hc)) hd).add
    (continuous_const.div (continuous_const.mul hc) fun x ↦
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne')) (hne x))

private lemma bromwich_shifted_rect_eq {r τ Y Y_gap S : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hS : 0 < S) (hY_low : zetaImagCoord (τ * r) < Y) (hY_gap : Y < Y_gap) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ({ζ : ℂ | -Y_gap < ζ.im} \ {plasmaDispersionRoot (τ * r)}))
    (hmero : MeromorphicAt f (plasmaDispersionRoot (τ * r))) :
    (∫ s in (-S)..S, f (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹))) =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue f (plasmaDispersionRoot (τ * r)) -
      (∫ x in (-S / r)..(S / r), f ((x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I)) -
      (Complex.I * (∫ y in (-Y)..((τ * r)⁻¹),
        f (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
       Complex.I * (∫ y in (-Y)..((τ * r)⁻¹),
        f (((-S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
  have hβ : 0 < τ * r := mul_pos hτ hr
  have hlt_inv := plasmaDispersionRoot_im_lt_inv hβ
  rw [plasmaDispersionRoot_im] at hlt_inv
  have ha_lt_inv : -Y < (τ * r)⁻¹ := by linarith
  let z : ℂ := ((-S / r : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I
  let w : ℂ := ((S / r : ℝ) : ℂ) + (((τ * r)⁻¹ : ℝ) : ℂ) * Complex.I
  let ζ₀ : ℂ := plasmaDispersionRoot (τ * r)
  let U : Set ℂ := {ζ : ℂ | -Y_gap < ζ.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzre : z.re = -S / r := by simp [z]
  have hwre : w.re = S / r := by simp [w]
  have hzim : z.im = -Y := by simp [z]
  have hwim : w.im = (τ * r)⁻¹ := by simp [w]
  have hSr : 0 < S / r := div_pos hS hr
  have hRU : Complex.Rectangle z w ⊆ U := fun ζ hζ ↦ by
    have hz0 : Complex.Rectangle z w = [[-S / r, S / r]] ×ℂ [[-Y, (τ * r)⁻¹]] := by
      simp [Complex.Rectangle, z, w]
    rw [hz0, Complex.mem_reProdIm, uIcc_of_le ha_lt_inv.le] at hζ
    change -Y_gap < ζ.im; linarith [hζ.2.1]
  have hroot_open : ζ₀ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    rw [hzre, hwre, hzim, hwim, Complex.mem_reProdIm]
    simp only [ζ₀, plasmaDispersionRoot_re, plasmaDispersionRoot_im]
    exact ⟨⟨by rw [neg_div]; linarith, hSr⟩, ⟨by linarith, hlt_inv⟩⟩
  have hroot_not_fr : ζ₀ ∉ frontier (Complex.Rectangle z w) :=
    disjoint_left.1 disjoint_interior_frontier (by
      rwa [Complex.interior_rectangle (by rw [hzre, hwre, neg_div]; linarith) (by linarith)])
  have hfr_sub : frontier (Complex.Rectangle z w) ⊆ U \ {ζ₀} := fun ζ hζ ↦
    ⟨hRU ((Complex.isClosed_rectangle z w).frontier_subset hζ), fun heq ↦ hroot_not_fr (heq ▸ hζ)⟩
  have hdiffU : DifferentiableOn ℂ f (U \ ({ζ₀} : Finset ℂ)) := by
    rw [Finset.coe_singleton]; exact hf
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (f := f) (S := {ζ₀}) (U := U) hU hdiffU (fun s hs _ ↦ (Finset.mem_singleton.mp hs) ▸ hmero)
    (Complex.isPiecewiseC1On_rectBoundary z w)
    (fun u _ ↦ hRU (Complex.rectBoundary_mem_rectangle u))
    ((Complex.rectBoundary_zero z w).trans (Complex.rectBoundary_four z w).symm)
    (fun u _ heq ↦ hroot_not_fr ((Finset.mem_singleton.mp (Finset.mem_coe.mp heq)) ▸
      Complex.rectBoundary_mem_frontier u))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
  rw [Finset.sum_singleton, TauCeti.Contour.windingNumber_rectBoundary_eq_one hroot_open,
    one_mul] at hres
  have hrect := bromwich_eq_rectBoundary_sub (a := -Y) hr hτ (hf.continuousOn.mono hfr_sub)
  change _ = (∫ u in (0 : ℝ)..4, deriv (Complex.rectBoundary z w) u •
    f (Complex.rectBoundary z w u)) - _ - _ at hrect
  rw [hrect, hres]

/-- In the supercritical regime $\sqrt{\pi/2} \le \tau r$, $x \mapsto Q_1^+(r, \tau, t,
x - \mathrm{i} Y)$ is integrable on $\mathbb{R}$ along any pole-free horizontal line
$\mathrm{Im}\,\zeta = -Y < -y_{\tau r}$. -/
theorem integrable_bgkQ1BranchPos_shifted {r τ t Y Y_gap : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (ht : 0 ≤ t) (hY_low : zetaImagCoord (τ * r) < Y) (hY_gap : Y < Y_gap)
    (huniq : ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ (τ * r)⁻¹ →
      plasmaDispersionBranchPos ζ = Complex.I * ((τ * r : ℝ) : ℂ) →
      ζ = plasmaDispersionRoot (τ * r)) :
    Integrable (fun x : ℝ ↦ bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)) := by
  have hβ : 0 < τ * r := mul_pos hτ hr
  have hcont : Continuous (fun x : ℝ ↦ bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)) := by
    simp_rw [bgkQ1BranchPos_def]
    exact (continuous_bgkW1_shifted hβ hY_low hY_gap huniq).mul (by fun_prop)
  obtain ⟨R, _, C₁, hC₁, _, _, _, _, hbd⟩ := norm_bgkW1BranchPos_strip_bounds hβ |Y|
  refine integrable_horizontal_of_strip_sq (y := -Y) hcont ⟨R, C₁, hC₁.le, fun x hxR ↦ ?_⟩
  set ζ : ℂ := (x : ℂ) - (Y : ℂ) * Complex.I
  have hζ_eq : (x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I = ζ := by push_cast; ring
  have hW := (hbd ζ (hxR.trans (by simpa [ζ] using Complex.abs_re_le_norm ζ)) (by simp [ζ])).1
  have him_lt_inv : -Y < (τ * r)⁻¹ := by
    have := plasmaDispersionRoot_im_lt_inv hβ
    rw [plasmaDispersionRoot_im] at this; linarith
  have hexp : Real.exp ((τ * r * ζ.im - 1) * t / τ) ≤ 1 := by
    rw [show ζ.im = -Y by simp [ζ], Real.exp_le_one_iff]
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ ht) hτ.le
    have hmul : τ * r * (-Y) < τ * r * (τ * r)⁻¹ := mul_lt_mul_of_pos_left him_lt_inv hβ
    rw [mul_inv_cancel₀ hβ.ne'] at hmul; linarith
  rw [hζ_eq, norm_bgkQ1BranchPos_eq]
  exact (mul_le_mul hW hexp (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)

/-- Along any pole-free horizontal line $\mathrm{Im}\,\zeta = -Y$ with $Y > 0$,
`bgkQ2StripRemainder r τ t Y` is integrable on $\mathbb{R}$. -/
theorem integrable_bgkQ2StripRemainder {r τ t Y Y_gap : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (ht : 0 ≤ t) (hY_pos : 0 < Y) (hY_low : zetaImagCoord (τ * r) < Y) (hY_gap : Y < Y_gap)
    (huniq : ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ (τ * r)⁻¹ →
      plasmaDispersionBranchPos ζ = Complex.I * ((τ * r : ℝ) : ℂ) →
      ζ = plasmaDispersionRoot (τ * r)) :
    Integrable (bgkQ2StripRemainder r τ t Y) := by
  have hβ : 0 < τ * r := mul_pos hτ hr
  have hcont : Continuous (bgkQ2StripRemainder r τ t Y) := by
    simp_rw [bgkQ2StripRemainder_def]
    exact (continuous_bgkW2_rem_shifted hβ hY_pos hY_low hY_gap huniq).mul (by fun_prop)
  obtain ⟨R, _, _, _, C₂, hC₂, _, _, hbd⟩ := norm_bgkW2BranchPos_strip_bounds hβ Y
  refine integrable_horizontal_of_strip_sq (y := -Y) hcont ⟨R, C₂, hC₂.le, fun x hxR ↦ ?_⟩
  set ζ : ℂ := (x : ℂ) - (Y : ℂ) * Complex.I
  have hζ_eq : (x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I = ζ := by push_cast; ring
  have hW := (hbd ζ (hxR.trans (by simpa [ζ] using Complex.abs_re_le_norm ζ))
    (by simp [ζ, abs_of_pos hY_pos])).2.1
  have hexp : Real.exp (-(1 + τ * r * Y) * t / τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [mul_nonneg hβ.le hY_pos.le]) ht) hτ.le
  rw [hζ_eq, norm_bgkQ2StripRemainder_eq]
  exact (mul_le_mul hW hexp (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)

/-- Horizontal-strip Bromwich contour shift for $Q_1^+$ valid for all
$\sqrt{\pi/2} \le \tau r$. -/
theorem tendsto_bromwich_bgkQ1_shifted_strip {r τ t Y Y_gap : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (ht : 0 ≤ t) (hY_low : zetaImagCoord (τ * r) < Y) (hY_gap : Y < Y_gap)
    (huniq : ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ (τ * r)⁻¹ →
      plasmaDispersionBranchPos ζ = Complex.I * ((τ * r : ℝ) : ℂ) →
      ζ = plasmaDispersionRoot (τ * r)) :
    Tendsto (fun S : ℝ ↦ ∫ s in (-S)..S,
      bgkQ1BranchPos r τ t (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹))) atTop
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
        TauCeti.Contour.residue (bgkQ1BranchPos r τ t) (plasmaDispersionRoot (τ * r)) -
        ∫ x : ℝ, bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I))) := by
  have hβ : 0 < τ * r := mul_pos hτ hr
  have ha_lt_inv : -Y < (τ * r)⁻¹ := by
    have := plasmaDispersionRoot_im_lt_inv hβ
    rw [plasmaDispersionRoot_im] at this; linarith
  have hd : DifferentiableOn ℂ (bgkQ1BranchPos r τ t)
      ({ζ : ℂ | -Y_gap < ζ.im} \ {plasmaDispersionRoot (τ * r)}) :=
    differentiableOn_bgkQ1BranchPos_of_sub r τ t fun _ hζ ↦
      strip_denom_ne_zero hβ huniq hζ.1 hζ.2
  have hint := intervalIntegral_tendsto_integral
    (integrable_bgkQ1BranchPos_shifted hr hτ ht hY_low hY_gap huniq)
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hr))
    (tendsto_id.atTop_div_const hr)
  have hbot : Tendsto (fun S : ℝ ↦ ∫ x in (-S / r)..(S / r),
      bgkQ1BranchPos r τ t ((x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I)) atTop
      (𝓝 (∫ x : ℝ, bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I))) :=
    hint.congr fun S ↦ by
      dsimp only [Function.comp_def, id_eq]; rw [neg_div]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show (x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I = (x : ℂ) - (Y : ℂ) * Complex.I by
        push_cast; ring]
  let R₀ : ℂ := 2 * (Real.pi : ℂ) * Complex.I *
    TauCeti.Contour.residue (bgkQ1BranchPos r τ t) (plasmaDispersionRoot (τ * r))
  have hlim := ((tendsto_const_nhds (x := R₀)).sub hbot).sub
    (tendsto_vertical_edges_bgkQ1_zero (a := -Y) hr hτ ht ha_lt_inv.le)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  exact (bromwich_shifted_rect_eq hr hτ hS hY_low hY_gap hd
    (meromorphicAt_bgkQ1BranchPos_nonhydro_root hr hτ t)).symm

/-- Horizontal-strip Bromwich contour shift for $Q_2^+$ valid for all
$\sqrt{\pi/2} \le \tau r$. -/
theorem tendsto_bromwich_bgkQ2_shifted_strip {r τ t Y Y_gap : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (ht : 0 < t) (hY_pos : 0 < Y) (hY_low : zetaImagCoord (τ * r) < Y) (hY_gap : Y < Y_gap)
    (huniq : ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ (τ * r)⁻¹ →
      plasmaDispersionBranchPos ζ = Complex.I * ((τ * r : ℝ) : ℂ) →
      ζ = plasmaDispersionRoot (τ * r)) :
    Tendsto (fun S : ℝ ↦ ∫ s in (-S)..S,
      bgkQ2BranchPos r τ t (bromwichZetaPath r τ s) * (-((r : ℂ)⁻¹))) atTop
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
        TauCeti.Contour.residue (bgkQ2BranchPos r τ t) (plasmaDispersionRoot (τ * r)) -
        ∫ x : ℝ, bgkQ2StripRemainder r τ t Y x)) := by
  have hβ : 0 < τ * r := mul_pos hτ hr
  have ha_lt_inv : -Y < (τ * r)⁻¹ := by
    have := plasmaDispersionRoot_im_lt_inv hβ; rw [plasmaDispersionRoot_im] at this; linarith
  have hd : DifferentiableOn ℂ (bgkQ2BranchPos r τ t)
      ({ζ : ℂ | -Y_gap < ζ.im} \ {plasmaDispersionRoot (τ * r)}) :=
    differentiableOn_bgkQ2BranchPos_of_sub r τ t fun _ hζ ↦ strip_denom_ne_zero hβ huniq hζ.1 hζ.2
  let E₀ : ℂ := Complex.exp (-(1 + ((τ * r : ℝ) : ℂ) * (Y : ℂ)) * (t : ℂ) / (τ : ℂ))
  let c₀ : ℂ := (Complex.I * ((τ * r : ℝ) : ℂ))⁻¹ * E₀
  have hsplit : ∀ x : ℝ, bgkQ2BranchPos r τ t ((x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I) =
      bgkQ2StripRemainder r τ t Y x - c₀ * (((x : ℂ) - Complex.I * (Y : ℂ))⁻¹ *
        Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))) := fun x ↦ by
    have hζ : (x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I = (x : ℂ) - (Y : ℂ) * Complex.I := by
      push_cast; ring
    have hexp : Complex.exp (-(((τ * r : ℝ) : ℂ) * ((x : ℂ) - (Y : ℂ) * Complex.I) * Complex.I +
        1) * (t : ℂ) / (τ : ℂ)) =
        E₀ * Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ)) := by
      dsimp only [E₀]; rw [← Complex.exp_add]; congr 1
      have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      push_cast; field_simp [hτc]; ring_nf; rw [Complex.I_sq]; ring
    have h1 : (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - (Y : ℂ) * Complex.I))⁻¹ =
        (Complex.I * ((τ * r : ℝ) : ℂ))⁻¹ * ((x : ℂ) - Complex.I * (Y : ℂ))⁻¹ := by
      rw [show (x : ℂ) - Complex.I * (Y : ℂ) = (x : ℂ) - (Y : ℂ) * Complex.I by ring, mul_inv]
    rw [hζ, bgkQ2BranchPos_apply, bgkQ2StripRemainder_apply, hexp]; dsimp only [c₀]
    rw [one_div, h1]; ring
  have hint_rem : Tendsto (fun S : ℝ ↦ ∫ x in (-S / r)..(S / r), bgkQ2StripRemainder r τ t Y x)
      atTop (𝓝 (∫ x : ℝ, bgkQ2StripRemainder r τ t Y x)) :=
    (intervalIntegral_tendsto_integral
      (integrable_bgkQ2StripRemainder hr hτ ht.le hY_pos hY_low hY_gap huniq)
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hr))
      (tendsto_id.atTop_div_const hr)).congr fun S ↦ by simp [neg_div]
  have hint_cauchy : Tendsto (fun S : ℝ ↦ c₀ * ∫ x in (-S / r)..(S / r),
      ((x : ℂ) - Complex.I * (Y : ℂ))⁻¹ *
        Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))) atTop (𝓝 0) := by
    simpa [neg_div] using ((tendsto_integral_sub_I_mul_exp_neg_I_zero hY_pos
      (mul_pos hr ht)).comp (tendsto_id.atTop_div_const hr)).const_mul c₀
  have hbot : Tendsto (fun S : ℝ ↦ ∫ x in (-S / r)..(S / r),
      bgkQ2BranchPos r τ t ((x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I)) atTop
      (𝓝 (∫ x : ℝ, bgkQ2StripRemainder r τ t Y x)) := by
    have hc1 : Continuous (bgkQ2StripRemainder r τ t Y) := by
      simp_rw [bgkQ2StripRemainder_def]
      exact (continuous_bgkW2_rem_shifted hβ hY_pos hY_low hY_gap huniq).mul (by fun_prop)
    have hc2 : Continuous (fun x : ℝ ↦ c₀ * (((x : ℂ) - Complex.I * (Y : ℂ))⁻¹ *
        Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ)))) :=
      continuous_const.mul ((Continuous.inv₀ (by fun_prop) fun x h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith).mul (by fun_prop))
    rw [← sub_zero (∫ x : ℝ, bgkQ2StripRemainder r τ t Y x)]
    refine (hint_rem.sub hint_cauchy).congr fun S ↦ ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun x _ ↦ (hsplit x).symm
  let R₀ : ℂ := 2 * (Real.pi : ℂ) * Complex.I *
    TauCeti.Contour.residue (bgkQ2BranchPos r τ t) (plasmaDispersionRoot (τ * r))
  have hlim := ((tendsto_const_nhds (x := R₀)).sub hbot).sub
    (tendsto_vertical_edges_bgkQ2_zero (a := -Y) hr hτ ht.le ha_lt_inv.le)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  exact (bromwich_shifted_rect_eq hr hτ hS hY_low hY_gap hd
    (meromorphicAt_bgkQ2BranchPos_nonhydro_root hr hτ t)).symm

/-- Exact shifted-strip decomposition for $\hat{\rho}'(t)$ valid for all
$\sqrt{\pi/2} \le \tau r$ (including the critical boundary $\tau r = \sqrt{\pi/2}$). -/
theorem bgkDensityDeriv_eq_residue_add_shifted_strip (A : ℝ) {r τ t Y Y_gap : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (ht : 0 < t)
    (hY_low : zetaImagCoord (τ * r) < Y) (hY_gap : Y < Y_gap)
    (huniq : ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ (τ * r)⁻¹ →
      plasmaDispersionBranchPos ζ = Complex.I * ((τ * r : ℝ) : ℂ) →
      ζ = plasmaDispersionRoot (τ * r)) :
    deriv (bgkDensityMode A τ r) t =
      -(A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 *
          (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ) +
        ((A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∫ x : ℝ, bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I) := by
  have h1 := tendsto_bromwich_bgkDensityDeriv_of_pos A hτ hr ht
  have h2 := (tendsto_bromwich_bgkQ1_shifted_strip hr hτ ht.le hY_low hY_gap huniq).const_mul
    (-(A : ℂ) * (τ : ℂ) * (r : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * Complex.I))
  rw [tendsto_nhds_unique h1 h2, residue_bgkQ1BranchPos_nonhydro_root hr hτ t]
  field_simp [Complex.two_pi_I_ne_zero]; ring

/-- Exact shifted-strip decomposition for $\hat{\rho}(t)$ valid for all
$\sqrt{\pi/2} \le \tau r$ (including the critical boundary $\tau r = \sqrt{\pi/2}$). -/
theorem bgkDensityMode_eq_residue_add_shifted_strip (A : ℝ) {r τ t Y Y_gap : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (ht : 0 < t) (hY_pos : 0 < Y)
    (hY_low : zetaImagCoord (τ * r) < Y) (hY_gap : Y < Y_gap)
    (huniq : ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ (τ * r)⁻¹ →
      plasmaDispersionBranchPos ζ = Complex.I * ((τ * r : ℝ) : ℂ) →
      ζ = plasmaDispersionRoot (τ * r)) :
    bgkDensityMode A τ r t =
      ((A : ℂ) * ((τ * r : ℝ) : ℂ) ^ 2 / ((1 + (τ * r) * zetaImagCoord (τ * r) : ℝ) : ℂ)) *
          (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ) +
        ((A : ℂ) * (τ : ℂ) * (r : ℂ) / (2 * (Real.pi : ℂ))) *
          ∫ x : ℝ, bgkQ2StripRemainder r τ t Y x := by
  have h1 := tendsto_bromwich_bgkDensityMode_of_pos A hτ hr ht
  have h2 := (tendsto_bromwich_bgkQ2_shifted_strip hr hτ ht hY_pos hY_low hY_gap huniq).const_mul
    (-(A : ℂ) * (τ : ℂ) * (r : ℂ) / (2 * (Real.pi : ℂ)))
  rw [tendsto_nhds_unique h1 h2, residue_bgkQ2BranchPos_nonhydro_root_eq hr hτ t]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have h1pos : ((1 + (τ * r) * zetaImagCoord (τ * r) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos (mul_pos hτ hr)).ne'
  push_cast; field_simp [hpi, h1pos]; ring_nf; rw [Complex.I_sq]; ring

/-- Exponentially decaying bound on the shifted horizontal-strip remainders along
$\mathrm{Im}\,\zeta = -Y$ for $\sqrt{\pi/2} \le \tau r$. -/
theorem exists_shifted_strip_remainder_bound {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hβ_ge : Real.sqrt (Real.pi / 2) ≤ τ * r) :
    ∃ Y : ℝ, zetaImagCoord (τ * r) < Y ∧ 0 < Y ∧
      ∃ Y_gap : ℝ, Y < Y_gap ∧
        (∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ (τ * r)⁻¹ →
          plasmaDispersionBranchPos ζ = Complex.I * ((τ * r : ℝ) : ℂ) →
          ζ = plasmaDispersionRoot (τ * r)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 ≤ t →
          ‖∫ x : ℝ, bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)‖ ≤
            C * Real.exp (-(1 + τ * r * Y) * t / τ) ∧
          ‖∫ x : ℝ, bgkQ2StripRemainder r τ t Y x‖ ≤
            C * Real.exp (-(1 + τ * r * Y) * t / τ) := by
  have hβ : 0 < τ * r := mul_pos hτ hr
  have hy_nn : 0 ≤ zetaImagCoord (τ * r) := (zero_le_zetaImagCoord_iff hβ).mpr hβ_ge
  obtain ⟨δ, hδ, huniq⟩ := exists_strip_unique_root_plasmaDispersionBranchPos hβ
    (inv_pos.mpr hβ).le
  let Y : ℝ := zetaImagCoord (τ * r) + δ / 2
  let Y_gap : ℝ := zetaImagCoord (τ * r) + δ
  have hY_low : zetaImagCoord (τ * r) < Y := by dsimp only [Y]; linarith [hδ.1]
  have hY_pos : 0 < Y := by linarith
  have hY_gap : Y < Y_gap := by dsimp only [Y, Y_gap]; linarith [hδ.1]
  have hζ_eq : ∀ x : ℝ, (x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I =
      (x : ℂ) - (Y : ℂ) * Complex.I := fun x ↦ by push_cast; ring
  have hre_ge : ∀ x : ℝ, |x| ≤ ‖(x : ℂ) - (Y : ℂ) * Complex.I‖ := fun x ↦ by
    simpa using Complex.abs_re_le_norm ((x : ℂ) - (Y : ℂ) * Complex.I)
  obtain ⟨R₁, _, C₁, hC₁, _, _, _, _, hbd₁⟩ := norm_bgkW1BranchPos_strip_bounds hβ Y
  obtain ⟨R₂, _, _, _, C₂, hC₂, _, _, hbd₂⟩ := norm_bgkW2BranchPos_strip_bounds hβ Y
  obtain ⟨K₁, hK₁, hI₁⟩ := exists_horizontal_L1_norm_bound (y := -Y)
    (continuous_bgkW1_shifted hβ hY_low hY_gap huniq) ⟨R₁, C₁, hC₁.le, fun x hxR ↦ by
      rw [hζ_eq x]; exact (hbd₁ _ (hxR.trans (hre_ge x)) (by simp [abs_of_pos hY_pos])).1⟩
  obtain ⟨K₂, hK₂, hI₂⟩ := exists_horizontal_L1_norm_bound (y := -Y)
    (continuous_bgkW2_rem_shifted hβ hY_pos hY_low hY_gap huniq) ⟨R₂, C₂, hC₂.le, fun x hxR ↦ by
      rw [hζ_eq x]; exact (hbd₂ _ (hxR.trans (hre_ge x)) (by simp [abs_of_pos hY_pos])).2.1⟩
  refine ⟨Y, hY_low, hY_pos, Y_gap, hY_gap, huniq, max K₁ K₂, le_max_of_le_left hK₁,
    fun {t} _ ↦ ⟨?_, ?_⟩⟩
  · refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [norm_bgkQ1BranchPos_shifted_eq, integral_mul_const]
    exact mul_le_mul (hI₁.trans (le_max_left _ _)) le_rfl (Real.exp_pos _).le (by positivity)
  · refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [norm_bgkQ2StripRemainder_eq, integral_mul_const]
    exact mul_le_mul (hI₂.trans (le_max_right _ _)) le_rfl (Real.exp_pos _).le (by positivity)

end Papers.arxiv_2601_15259
end
end
