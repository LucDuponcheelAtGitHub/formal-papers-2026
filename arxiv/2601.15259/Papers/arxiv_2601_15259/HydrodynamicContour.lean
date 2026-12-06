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

public import Papers.arxiv_2601_15259.LaplaceInversion
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Residue.SimplePole

import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Hydrodynamic Contour Integration and Residue Calculus

Real-axis non-vanishing and strip root isolation for $Z^+(\zeta) = \mathrm{i}\beta$
($0 < \beta < \sqrt{\pi/2}$), residue calculus for $W_1^+, W_2^+, Q_1^+, Q_2^+$ at
$\hat{\zeta}_\beta$, the rectangular contour residue theorem on $\Gamma_S$, and vertical-edge
vanishing as $S \to \infty$ for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.re_erf_neg_I_mul_div_sqrt_two`,
  `Papers.arxiv_2601_15259.re_plasmaDispersionBranchPos_ofReal_neg`,
  `Papers.arxiv_2601_15259.re_plasmaDispersionBranchPos_ofReal_pos`,
  `Papers.arxiv_2601_15259.plasmaDispersionBranchPos_ofReal_ne_I_mul`,
  `Papers.arxiv_2601_15259.exists_strip_root_isolation`: real-axis sign structure,
  real-axis non-vanishing, and open horizontal-strip root isolation.
* `Papers.arxiv_2601_15259.residue_bgkW1BranchPos_root`,
  `Papers.arxiv_2601_15259.residue_bgkW2BranchPos_root`,
  `Papers.arxiv_2601_15259.residue_bgkQ1BranchPos_root`,
  `Papers.arxiv_2601_15259.residue_bgkQ2BranchPos_root`: residues at $\hat{\zeta}_\beta$.
* `Papers.arxiv_2601_15259.contour_rectBoundary_bgkQ1BranchPos`,
  `Papers.arxiv_2601_15259.contour_rectBoundary_bgkQ2BranchPos`,
  `Papers.arxiv_2601_15259.tendsto_vertical_edges_bgkQ_zero`: rectangular contour residue
  theorems on $\Gamma_S$ and vertical-edge vanishing as $S \to \infty$.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 5.1
  (`\label{ResW1}`, eqs. 472--496).

## Formalization Notes

* **Missing $2\pi\mathrm{i}$ and reversed real-axis sign (`arXiv:2601.15259v1`, Section 5.1,
  eqs. 476, 500)**: eq. 500 drops the factor $2\pi\mathrm{i}$ multiplying
  $\mathrm{Res}(Q_i, \hat{\zeta})$ and writes $+\int_{-S/|k_0|}^{S/|k_0|} Q_i(x)\,dx$
  instead of $-\int_{-S/|k_0|}^{S/|k_0|} Q_i(x)\,dx$; see `HydrodynamicBromwich.lean` for the
  repaired limit identity `\label{formulaintgammaL}`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2601_15259

/-! ### 1. Real-Axis Bounds and Upper-Half-Plane Root Isolation -/

private lemma neg_I_pow_odd (n : ℕ) :
    (-Complex.I) ^ (2 * n + 1) = (-1 : ℂ) ^ n * (-Complex.I) := by
  rw [pow_succ, pow_mul, neg_sq, Complex.I_sq]

private lemma erf_neg_I_mul_hasSum (u : ℝ) :
    HasSum (fun n : ℕ ↦ -Complex.I *
      ((2 / Real.sqrt Real.pi *
        (u ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (2 * n + 1 : ℝ))) : ℝ) : ℂ))
      (Complex.erf (-Complex.I * (u : ℂ))) := by
  refine (Complex.hasSum_erf (-Complex.I * (u : ℂ))).congr_fun fun n ↦ ?_
  rw [mul_pow, neg_I_pow_odd]
  have hid : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (-Complex.I)) = -Complex.I := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  calc -Complex.I *
        ((2 / Real.sqrt Real.pi *
          (u ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (2 * n + 1 : ℝ))) : ℝ) : ℂ)
      = (2 / Real.sqrt Real.pi : ℂ) *
          ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (-Complex.I)) * (u : ℂ) ^ (2 * n + 1) /
            ((Nat.factorial n : ℂ) * (2 * n + 1 : ℂ))) := by
        rw [hid]; push_cast; ring
    _ = (2 / Real.sqrt Real.pi : ℂ) *
          ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (-Complex.I) * (u : ℂ) ^ (2 * n + 1)) /
            ((Nat.factorial n : ℂ) * (2 * n + 1 : ℂ))) := by ring

/-- For every real $u$, $\mathrm{Re}\,\mathrm{erf}(-\mathrm{i} u) = 0$. -/
theorem re_erf_neg_I_mul_ofReal (u : ℝ) :
    (Complex.erf (-Complex.I * (u : ℂ))).re = 0 := by
  have hs : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (Complex.erf (-Complex.I * (u : ℂ))).re := by
    refine (Complex.reCLM.hasSum (erf_neg_I_mul_hasSum u)).congr_fun fun _ ↦ ?_
    rw [Complex.reCLM_apply, neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.ofReal_im,
      neg_zero, neg_zero]
  exact (hasSum_zero.unique hs).symm

/-- For every real $x$, $\mathrm{Re}\,\mathrm{erf}(-\mathrm{i} x / \sqrt{2}) = 0$. -/
theorem re_erf_neg_I_mul_div_sqrt_two (x : ℝ) :
    (Complex.erf (-Complex.I * ((x / Real.sqrt 2 : ℝ) : ℂ))).re = 0 :=
  re_erf_neg_I_mul_ofReal (x / Real.sqrt 2)

private lemma re_I_mul_erf_neg_I_mul_ofReal_ge {u : ℝ} (hu : 0 ≤ u) :
    2 / Real.sqrt Real.pi * u ≤ (Complex.I * Complex.erf (-Complex.I * (u : ℂ))).re := by
  have hs0 : HasSum (fun n : ℕ ↦
      2 / Real.sqrt Real.pi *
        (u ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (2 * n + 1 : ℝ))))
      (Complex.I * Complex.erf (-Complex.I * (u : ℂ))).re := by
    have hmul := (erf_neg_I_mul_hasSum u).mul_left Complex.I
    have hre := Complex.reCLM.hasSum hmul
    refine hre.congr_fun fun n ↦ ?_
    simp only [Complex.reCLM_apply, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
      Complex.ofReal_re]
  simpa using le_hasSum hs0 0 fun n _ ↦ by positivity

/-- Exact imaginary part of $Z^+(x)$ on the real axis:
$\mathrm{Im}\,Z^+(x) = \sqrt{\pi/2}\,e^{-x^2/2}$. -/
theorem im_plasmaDispersionBranchPos_ofReal (x : ℝ) :
    (plasmaDispersionBranchPos (x : ℂ)).im =
      Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) := by
  have harg : -Complex.I * (x : ℂ) / (Real.sqrt 2 : ℂ) =
      -Complex.I * ((x / Real.sqrt 2 : ℝ) : ℂ) := by push_cast; ring
  have h1 : Complex.I * (1 - Complex.erf (-Complex.I * (x : ℂ) / (Real.sqrt 2 : ℂ))) =
      Complex.I - Complex.I * Complex.erf (-Complex.I * ((x / Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [mul_sub, mul_one, harg]
  have hexp : Complex.exp (-(x : ℂ) ^ 2 / 2) = (Real.exp (-x ^ 2 / 2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hreal : Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2) *
      (1 - Complex.erf (-Complex.I * (x : ℂ) / (Real.sqrt 2 : ℂ))) =
      ((Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) *
        (Complex.I * (1 - Complex.erf (-Complex.I * (x : ℂ) / (Real.sqrt 2 : ℂ)))) := by
    rw [hexp]; push_cast; ring
  rw [plasmaDispersionBranchPos_apply, hreal, Complex.im_ofReal_mul, h1, Complex.sub_im,
    Complex.I_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    re_erf_neg_I_mul_div_sqrt_two, sub_zero, mul_one]

/-- Exact real part of $Z^+(x)$ on the real axis:
$\mathrm{Re}\,Z^+(x) = -\sqrt{\pi/2}\,e^{-x^2/2}\,
\mathrm{Re}(\mathrm{i}\,\mathrm{erf}(-\mathrm{i}x/\sqrt{2}))$. -/
theorem re_plasmaDispersionBranchPos_ofReal (x : ℝ) :
    (plasmaDispersionBranchPos (x : ℂ)).re =
      -(Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2)) *
        (Complex.I * Complex.erf (-Complex.I * ((x / Real.sqrt 2 : ℝ) : ℂ))).re := by
  have harg : -Complex.I * (x : ℂ) / (Real.sqrt 2 : ℂ) =
      -Complex.I * ((x / Real.sqrt 2 : ℝ) : ℂ) := by push_cast; ring
  have h1 : Complex.I * (1 - Complex.erf (-Complex.I * (x : ℂ) / (Real.sqrt 2 : ℂ))) =
      Complex.I - Complex.I * Complex.erf (-Complex.I * ((x / Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [mul_sub, mul_one, harg]
  have hexp : Complex.exp (-(x : ℂ) ^ 2 / 2) = (Real.exp (-x ^ 2 / 2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hreal : Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / 2) *
      (1 - Complex.erf (-Complex.I * (x : ℂ) / (Real.sqrt 2 : ℂ))) =
      ((Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) *
        (Complex.I * (1 - Complex.erf (-Complex.I * (x : ℂ) / (Real.sqrt 2 : ℂ)))) := by
    rw [hexp]; push_cast; ring
  rw [plasmaDispersionBranchPos_apply, hreal, Complex.re_ofReal_mul, h1, Complex.sub_re,
    Complex.I_re, zero_sub, mul_neg, neg_mul]; ring

/-- Lower bound $|\mathrm{Re}\,Z^+(x)| \ge |x|\,e^{-x^2/2}$ for all $x \in \mathbb{R}$. -/
theorem abs_re_plasmaDispersionBranchPos_ofReal_ge (x : ℝ) :
    |x| * Real.exp (-x ^ 2 / 2) ≤ |(plasmaDispersionBranchPos (x : ℂ)).re| := by
  have hpi : Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi / Real.sqrt 2) = 1 := by
    rw [Real.sqrt_div Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [Real.sq_sqrt zero_le_two]
  have hsign : ∀ y : ℝ, 0 ≤ y → y * Real.exp (-y ^ 2 / 2) ≤
      -(plasmaDispersionBranchPos (y : ℂ)).re := fun y hy ↦ by
    rw [re_plasmaDispersionBranchPos_ofReal, neg_mul, neg_neg]
    have hge := re_I_mul_erf_neg_I_mul_ofReal_ge (div_nonneg hy (Real.sqrt_nonneg 2))
    calc y * Real.exp (-y ^ 2 / 2)
        = Real.sqrt (Real.pi / 2) * Real.exp (-y ^ 2 / 2) *
            (2 / Real.sqrt Real.pi * (y / Real.sqrt 2)) := by
          calc y * Real.exp (-y ^ 2 / 2)
              = 1 * y * Real.exp (-y ^ 2 / 2) := by ring
            _ = (Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi / Real.sqrt 2)) * y *
                  Real.exp (-y ^ 2 / 2) := by rw [hpi]
            _ = _ := by ring
      _ ≤ Real.sqrt (Real.pi / 2) * Real.exp (-y ^ 2 / 2) *
            (Complex.I * Complex.erf (-Complex.I * ((y / Real.sqrt 2 : ℝ) : ℂ))).re := by
          gcongr
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact (hsign x hx).trans (neg_le_abs _)
  · rw [abs_of_neg hx]
    have hneg_ge := hsign (-x) (neg_pos.mpr hx).le
    rw [neg_sq] at hneg_ge
    have hodd : (plasmaDispersionBranchPos ((-x : ℝ) : ℂ)).re =
        -(plasmaDispersionBranchPos (x : ℂ)).re := by
      rw [re_plasmaDispersionBranchPos_ofReal, re_plasmaDispersionBranchPos_ofReal, neg_sq,
        show ((-x / Real.sqrt 2 : ℝ) : ℂ) = -((x / Real.sqrt 2 : ℝ) : ℂ) by push_cast; ring,
        show -Complex.I * -((x / Real.sqrt 2 : ℝ) : ℂ) =
          -(-Complex.I * ((x / Real.sqrt 2 : ℝ) : ℂ)) by ring,
        Complex.erf_neg, mul_neg, Complex.neg_re]; ring
    rw [hodd, neg_neg] at hneg_ge
    exact hneg_ge.trans (le_abs_self _)

/-- Strict negativity $\mathrm{Re}\,Z^+(x) < 0$ for $x > 0$. -/
theorem re_plasmaDispersionBranchPos_ofReal_neg {x : ℝ} (hx : 0 < x) :
    (plasmaDispersionBranchPos (x : ℂ)).re < 0 := by
  rw [re_plasmaDispersionBranchPos_ofReal]
  have h1 := re_I_mul_erf_neg_I_mul_ofReal_ge (div_pos hx (Real.sqrt_pos.mpr zero_lt_two)).le
  have h2 : 0 < (Complex.I * Complex.erf (-Complex.I * ((x / Real.sqrt 2 : ℝ) : ℂ))).re := by
    have : 0 < 2 / Real.sqrt Real.pi * (x / Real.sqrt 2) := by positivity
    linarith
  have h3 : 0 < Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) := by positivity
  nlinarith

/-- Strict positivity $\mathrm{Re}\,Z^+(x) > 0$ for $x < 0$. -/
theorem re_plasmaDispersionBranchPos_ofReal_pos {x : ℝ} (hx : x < 0) :
    0 < (plasmaDispersionBranchPos (x : ℂ)).re := by
  have hneg := re_plasmaDispersionBranchPos_ofReal_neg (neg_pos.mpr hx)
  have hodd : (plasmaDispersionBranchPos ((-x : ℝ) : ℂ)).re =
      -(plasmaDispersionBranchPos (x : ℂ)).re := by
    rw [re_plasmaDispersionBranchPos_ofReal, re_plasmaDispersionBranchPos_ofReal, neg_sq,
      show ((-x / Real.sqrt 2 : ℝ) : ℂ) = -((x / Real.sqrt 2 : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * -((x / Real.sqrt 2 : ℝ) : ℂ) =
        -(-Complex.I * ((x / Real.sqrt 2 : ℝ) : ℂ)) by ring,
      Complex.erf_neg, mul_neg, Complex.neg_re]; ring
  linarith

/-- For $\beta > 0$ with $\beta \neq \sqrt{\pi/2}$, $Z^+(x) \neq \mathrm{i}\beta$ for all
$x \in \mathbb{R}$. -/
theorem plasmaDispersionBranchPos_ofReal_ne_I_mul {β : ℝ} (hβ_ne : β ≠ Real.sqrt (Real.pi / 2))
    (x : ℝ) : plasmaDispersionBranchPos (x : ℂ) ≠ Complex.I * (β : ℂ) := by
  intro heq
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hre := congrArg Complex.re heq
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self] at hre
    exact (re_plasmaDispersionBranchPos_ofReal_pos hx).ne' hre
  · have him := congrArg Complex.im heq
    rw [Complex.ofReal_zero, plasmaDispersionBranchPos_zero] at him
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_add] at him
    exact hβ_ne him.symm
  · have hre := congrArg Complex.re heq
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self] at hre
    exact (re_plasmaDispersionBranchPos_ofReal_neg hx).ne hre

/-- For $0 < \beta < \sqrt{\pi/2}$ and $M \in \mathbb{R}$, there exists $\delta \in (0, 1)$ such
that $\hat{\zeta}_\beta$ is the unique root of $Z^+(\zeta) = \mathrm{i}\beta$ in the open strip
$\{-\delta < \mathrm{Im}\,\zeta < M + 1\}$. -/
theorem exists_strip_root_isolation {β : ℝ} (hβ : 0 < β) (hβ_lt : β < Real.sqrt (Real.pi / 2))
    (M : ℝ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ ζ ∈ {ζ : ℂ | -δ < ζ.im ∧ ζ.im < M + 1},
      plasmaDispersionBranchPos ζ = Complex.I * (β : ℂ) → ζ = plasmaDispersionRoot β := by
  obtain ⟨C, _, hC⟩ := norm_plasmaDispersionBranchPos_le_of_strip 1
  let R : ℝ := max (C / β + 1) 1
  have hfar : ∀ ζ : ℂ, R ≤ ‖ζ‖ → |ζ.im| ≤ 1 →
      plasmaDispersionBranchPos ζ ≠ Complex.I * (β : ℂ) := fun ζ hζR hζY heq ↦ by
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith [le_max_right (C / β + 1) 1])
    have hZ := hC ζ hζ0 hζY
    rw [heq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ.le] at hZ
    have hCβ : C / β < ‖ζ‖ := lt_of_lt_of_le (by linarith [le_max_left (C / β + 1) 1]) hζR
    have hle : C * ‖ζ‖⁻¹ < β := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (norm_pos_iff.mpr hζ0)]
      rw [div_lt_iff₀ hβ] at hCβ; linarith
    linarith
  have hlower : ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ ζ : ℂ, -δ < ζ.im → ζ.im ≤ 0 →
      plasmaDispersionBranchPos ζ ≠ Complex.I * (β : ℂ) := by
    by_contra! hbad
    have hchoose : ∀ n : ℕ, ∃ ζ : ℂ, -((n : ℝ) + 2)⁻¹ < ζ.im ∧ ζ.im ≤ 0 ∧
        plasmaDispersionBranchPos ζ = Complex.I * (β : ℂ) := fun n ↦
      hbad ((n : ℝ) + 2)⁻¹ ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
    choose ζ hζ_low hζ_high hζ_eq using hchoose
    let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {ζ : ℂ | -1 ≤ ζ.im ∧ ζ.im ≤ 0}
    have hK_cpct : IsCompact K := (isCompact_closedBall (0 : ℂ) R).inter_right
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
    have hζ_mem : ∀ n : ℕ, ζ n ∈ K := fun n ↦ by
      have h1 : -1 ≤ (ζ n).im := by
        have : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith [hζ_low n]
      have hY : |(ζ n).im| ≤ 1 := abs_le.mpr ⟨h1, by linarith [hζ_high n]⟩
      have hball : ζ n ∈ Metric.closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff]; by_contra! hgt; exact hfar (ζ n) hgt.le hY (hζ_eq n)
      exact ⟨hball, h1, hζ_high n⟩
    obtain ⟨ζs, _, φ, hφ_mono, hφ_lim⟩ := hK_cpct.tendsto_subseq hζ_mem
    have hlim_eq : plasmaDispersionBranchPos ζs = Complex.I * (β : ℂ) :=
      tendsto_nhds_unique
        (differentiable_plasmaDispersionBranchPos.continuous.continuousAt.tendsto.comp hφ_lim)
        (tendsto_const_nhds.congr fun n ↦ (hζ_eq (φ n)).symm)
    have him_ge : 0 ≤ ζs.im := by
      have ht0 : Tendsto (fun n : ℕ ↦ -((φ n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ_mono.tendsto_atTop).atTop_add
            (tendsto_const_nhds (x := (2 : ℝ))))).neg
      exact le_of_tendsto_of_tendsto ht0 (Complex.continuous_im.continuousAt.tendsto.comp hφ_lim)
        (Eventually.of_forall fun n ↦ (hζ_low (φ n)).le)
    have him_le : ζs.im ≤ 0 :=
      le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hφ_lim)
        (Eventually.of_forall fun n ↦ hζ_high (φ n))
    have him0 : ζs.im = 0 := le_antisymm him_le him_ge
    have hre_eq : ζs = (ζs.re : ℂ) := Complex.ext rfl (by simpa using him0)
    rw [hre_eq] at hlim_eq
    exact plasmaDispersionBranchPos_ofReal_ne_I_mul hβ_lt.ne ζs.re hlim_eq
  obtain ⟨δ, hδ, hδ_no⟩ := hlower
  refine ⟨δ, hδ, fun ζ hζ hroot ↦ ?_⟩
  rcases le_or_gt ζ.im 0 with hle | hgt
  · exact absurd hroot (hδ_no ζ hζ.1 hle)
  · rw [← plasmaDispersion_of_im_pos hgt] at hroot
    exact ((plasmaDispersion_eq_I_mul_iff_of_im_pos hβ hgt).mp hroot).2

/-! ### 2. Residues of $W_1^+, W_2^+, Q_1^+, Q_2^+$ at $\hat{\zeta}_\beta$ -/

private lemma eventually_sub_plasmaDispersionBranchPos_ne_zero {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ ζ in 𝓝[≠] (plasmaDispersionRoot β),
      Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ ≠ 0 := by
  let ζ₀ : ℂ := plasmaDispersionRoot β
  let D : ℂ → ℂ := fun ζ ↦ Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ
  let c : ℂ := ((1 + β * zetaImagCoord β : ℝ) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ).ne'
  have hsl : Tendsto (fun ζ : ℂ ↦ D ζ / (ζ - ζ₀)) (𝓝[≠] ζ₀) (𝓝 c) := by
    refine (hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_sub_plasmaDispersionBranchPos_root hβ)).congr fun ζ ↦ ?_
    rw [slope_def_field]
    simp only [D, ζ₀, plasmaDispersionBranchPos_plasmaDispersionRoot hβ, sub_self, sub_zero]
  filter_upwards [hsl.eventually_ne hc0] with ζ hζ h0
  exact hζ (by dsimp only [D]; rw [h0, zero_div])

private lemma tendsto_sub_root_div_denom {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℂ ↦ (ζ - plasmaDispersionRoot β) /
      (Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ))
      (𝓝[≠] (plasmaDispersionRoot β)) (𝓝 (((1 + β * zetaImagCoord β : ℝ) : ℂ)⁻¹)) := by
  let ζ₀ : ℂ := plasmaDispersionRoot β
  let D : ℂ → ℂ := fun ζ ↦ Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ
  let c : ℂ := ((1 + β * zetaImagCoord β : ℝ) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ).ne'
  have hsl : Tendsto (fun ζ : ℂ ↦ D ζ / (ζ - ζ₀)) (𝓝[≠] ζ₀) (𝓝 c) := by
    refine (hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_sub_plasmaDispersionBranchPos_root hβ)).congr fun ζ ↦ ?_
    rw [slope_def_field]
    simp only [D, ζ₀, plasmaDispersionBranchPos_plasmaDispersionRoot hβ, sub_self, sub_zero]
  refine (hsl.inv₀ hc0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ _
  dsimp only [D, ζ₀]; rw [inv_div]

private lemma differentiableAt_bgkW1BranchPos {β : ℝ} {ζ : ℂ}
    (hζ : Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ ≠ 0) :
    DifferentiableAt ℂ (bgkW1BranchPos β) ζ := by
  rw [bgkW1BranchPos_def]
  exact ((differentiableAt_id.mul (differentiable_plasmaDispersionBranchPos ζ)).add
    (differentiableAt_const 1)).div
    ((differentiableAt_const _).sub (differentiable_plasmaDispersionBranchPos ζ)) hζ

private lemma differentiableAt_bgkW2BranchPos {β : ℝ} {ζ : ℂ}
    (hζ : Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ ≠ 0) :
    DifferentiableAt ℂ (bgkW2BranchPos β) ζ := by
  rw [bgkW2BranchPos_def]
  exact (differentiable_plasmaDispersionBranchPos ζ).div
    ((differentiableAt_const _).sub (differentiable_plasmaDispersionBranchPos ζ)) hζ

private lemma differentiableAt_bgkQ1BranchPos {r τ t : ℝ} {ζ : ℂ}
    (hζ : Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ ≠ 0) :
    DifferentiableAt ℂ (bgkQ1BranchPos r τ t) ζ := by
  rw [bgkQ1BranchPos_def]
  exact (differentiableAt_bgkW1BranchPos hζ).mul (by fun_prop)

private lemma differentiableAt_bgkQ2BranchPos {r τ t : ℝ} {ζ : ℂ}
    (hζ : Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ ≠ 0) :
    DifferentiableAt ℂ (bgkQ2BranchPos r τ t) ζ := by
  rw [bgkQ2BranchPos_def]
  exact (differentiableAt_bgkW2BranchPos hζ).mul (by fun_prop)

private lemma tendsto_sub_mul_bgkW1BranchPos_root {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℂ ↦ (ζ - plasmaDispersionRoot β) * bgkW1BranchPos β ζ)
      (𝓝[≠] (plasmaDispersionRoot β)) (𝓝 1) := by
  let ζ₀ : ℂ := plasmaDispersionRoot β
  let c : ℂ := ((1 + β * zetaImagCoord β : ℝ) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ).ne'
  have hnum : Tendsto (fun ζ : ℂ ↦ ζ * plasmaDispersionBranchPos ζ + 1) (𝓝[≠] ζ₀) (𝓝 c) := by
    have hcont : ContinuousAt (fun ζ : ℂ ↦ ζ * plasmaDispersionBranchPos ζ + 1) ζ₀ :=
      ((continuous_id.mul differentiable_plasmaDispersionBranchPos.continuous).add
        continuous_const).continuousAt
    have hval : ζ₀ * plasmaDispersionBranchPos ζ₀ + 1 = c := by
      dsimp only [ζ₀, c]
      rw [plasmaDispersionBranchPos_plasmaDispersionRoot hβ, plasmaDispersionRoot_def]
      push_cast
      calc -(zetaImagCoord β : ℂ) * Complex.I * (Complex.I * (β : ℂ)) + 1
          = -(zetaImagCoord β : ℂ) * (Complex.I * Complex.I) * (β : ℂ) + 1 := by ring
        _ = 1 + (β : ℂ) * (zetaImagCoord β : ℂ) := by rw [Complex.I_mul_I]; ring
    exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hnum.mul (tendsto_sub_root_div_denom hβ)
  rw [mul_inv_cancel₀ hc0] at hlim
  refine hlim.congr fun ζ ↦ ?_
  rw [bgkW1BranchPos_apply]; ring

private lemma tendsto_sub_mul_bgkW2BranchPos_root {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℂ ↦ (ζ - plasmaDispersionRoot β) * bgkW2BranchPos β ζ)
      (𝓝[≠] (plasmaDispersionRoot β))
      (𝓝 (Complex.I * (β : ℂ) / ((1 + β * zetaImagCoord β : ℝ) : ℂ))) := by
  let ζ₀ : ℂ := plasmaDispersionRoot β
  have hnum : Tendsto plasmaDispersionBranchPos (𝓝[≠] ζ₀) (𝓝 (Complex.I * (β : ℂ))) := by
    have hcont : ContinuousAt plasmaDispersionBranchPos ζ₀ :=
      differentiable_plasmaDispersionBranchPos.continuous.continuousAt
    exact (plasmaDispersionBranchPos_plasmaDispersionRoot hβ) ▸
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hnum.mul (tendsto_sub_root_div_denom hβ)
  rw [← div_eq_mul_inv] at hlim
  refine hlim.congr fun ζ ↦ ?_
  rw [bgkW2BranchPos_apply]; ring

/-- Residue $\mathrm{Res}(W_1^+(\beta, \cdot), \hat{\zeta}_\beta) = 1$. -/
theorem residue_bgkW1BranchPos_root {β : ℝ} (hβ : 0 < β) :
    TauCeti.Contour.residue (bgkW1BranchPos β) (plasmaDispersionRoot β) = 1 := by
  have hdiff : ∀ᶠ ζ in 𝓝[≠] (plasmaDispersionRoot β), DifferentiableAt ℂ (bgkW1BranchPos β) ζ :=
    (eventually_sub_plasmaDispersionBranchPos_ne_zero hβ).mono fun _ hζ ↦
      differentiableAt_bgkW1BranchPos hζ
  have hlim := tendsto_sub_mul_bgkW1BranchPos_root hβ
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff hlim) hlim

/-- Explicit residue $\mathrm{Res}(W_2^+(\beta, \cdot), \hat{\zeta}_\beta) =
\frac{\mathrm{i}\beta}{1 + \beta y_\beta}$. -/
theorem residue_bgkW2BranchPos_root_eq {β : ℝ} (hβ : 0 < β) :
    TauCeti.Contour.residue (bgkW2BranchPos β) (plasmaDispersionRoot β) =
      Complex.I * (β : ℂ) / ((1 + β * zetaImagCoord β : ℝ) : ℂ) := by
  have hdiff : ∀ᶠ ζ in 𝓝[≠] (plasmaDispersionRoot β), DifferentiableAt ℂ (bgkW2BranchPos β) ζ :=
    (eventually_sub_plasmaDispersionBranchPos_ne_zero hβ).mono fun _ hζ ↦
      differentiableAt_bgkW2BranchPos hζ
  have hlim := tendsto_sub_mul_bgkW2BranchPos_root hβ
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff hlim) hlim

/-- Residue $\mathrm{Res}(W_2^+(\beta, \cdot), \hat{\zeta}_\beta) =
-\frac{\mathrm{i}\beta}{(Z^+)'(\hat{\zeta}_\beta)}$. -/
theorem residue_bgkW2BranchPos_root {β : ℝ} (hβ : 0 < β) :
    TauCeti.Contour.residue (bgkW2BranchPos β) (plasmaDispersionRoot β) =
      -Complex.I * (β : ℂ) / deriv plasmaDispersionBranchPos (plasmaDispersionRoot β) := by
  rw [residue_bgkW2BranchPos_root_eq hβ, deriv_plasmaDispersionBranchPos_plasmaDispersionRoot hβ]
  ring

private lemma bgkQ_exp_at_root {r τ : ℝ} (t : ℝ) (hτ : 0 < τ) :
    Complex.exp (-(((τ * r : ℝ) : ℂ) * plasmaDispersionRoot (τ * r) * Complex.I + 1) *
      (t : ℂ) / (τ : ℂ)) = Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ) := by
  congr 1
  rw [Complex.ofReal_mul (bgkEigenvalue r τ) t, bgkEigenvalue_eq_of_plasmaDispersionRoot r hτ.ne']
  push_cast; ring

private lemma tendsto_sub_mul_bgkQ1BranchPos_root {r τ : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    Tendsto (fun ζ : ℂ ↦ (ζ - plasmaDispersionRoot (τ * r)) * bgkQ1BranchPos r τ t ζ)
      (𝓝[≠] (plasmaDispersionRoot (τ * r)))
      (𝓝 (Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ))) := by
  let E : ℂ → ℂ := fun ζ ↦
    Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ))
  have hE : Tendsto E (𝓝[≠] (plasmaDispersionRoot (τ * r)))
      (𝓝 (Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ))) := by
    have hcont : Continuous E := by dsimp only [E]; fun_prop
    exact bgkQ_exp_at_root t hτ ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (tendsto_sub_mul_bgkW1BranchPos_root (mul_pos hτ hr)).mul hE
  rw [one_mul] at hlim
  refine hlim.congr fun ζ ↦ ?_
  rw [bgkQ1BranchPos_apply]; ring

private lemma tendsto_sub_mul_bgkQ2BranchPos_root {r τ : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    Tendsto (fun ζ : ℂ ↦ (ζ - plasmaDispersionRoot (τ * r)) * bgkQ2BranchPos r τ t ζ)
      (𝓝[≠] (plasmaDispersionRoot (τ * r)))
      (𝓝 ((-Complex.I * (r : ℂ) / (bgkEigenvalue r τ : ℂ)) *
        Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ))) := by
  let E : ℂ → ℂ := fun ζ ↦
    Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ))
  have hE : Tendsto E (𝓝[≠] (plasmaDispersionRoot (τ * r)))
      (𝓝 (Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ))) := by
    have hcont : Continuous E := by dsimp only [E]; fun_prop
    exact bgkQ_exp_at_root t hτ ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlam : Complex.I * ((τ * r : ℝ) : ℂ) /
      ((1 + (τ * r) * zetaImagCoord (τ * r) : ℝ) : ℂ) =
      -Complex.I * (r : ℂ) / (bgkEigenvalue r τ : ℂ) := by
    have hpos : 0 < 1 + (τ * r) * zetaImagCoord (τ * r) :=
      one_add_mul_zetaImagCoord_pos (mul_pos hτ hr)
    have hlam0 : (bgkEigenvalue r τ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by rw [bgkEigenvalue_apply]; nlinarith [inv_pos.mpr hτ])
    have h1 : ((1 + (τ * r) * zetaImagCoord (τ * r) : ℝ) : ℂ) =
        -(τ : ℂ) * (bgkEigenvalue r τ : ℂ) := by
      rw [bgkEigenvalue_apply]; push_cast; field_simp [hτ.ne']
    rw [h1]; push_cast; field_simp [hτ.ne', hlam0]
  have hlim := (tendsto_sub_mul_bgkW2BranchPos_root (mul_pos hτ hr)).mul hE
  rw [hlam] at hlim
  refine hlim.congr fun ζ ↦ ?_
  rw [bgkQ2BranchPos_apply]; ring

/-- Residue $\mathrm{Res}(Q_1^+(r, \tau, t, \cdot), \hat{\zeta}_{\tau r}) =
e^{\lambda(r, \tau) t}$. -/
theorem residue_bgkQ1BranchPos_root {r τ : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    TauCeti.Contour.residue (bgkQ1BranchPos r τ t) (plasmaDispersionRoot (τ * r)) =
      Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ) := by
  have hdiff : ∀ᶠ ζ in 𝓝[≠] (plasmaDispersionRoot (τ * r)),
      DifferentiableAt ℂ (bgkQ1BranchPos r τ t) ζ :=
    (eventually_sub_plasmaDispersionBranchPos_ne_zero (mul_pos hτ hr)).mono fun _ hζ ↦
      differentiableAt_bgkQ1BranchPos hζ
  have hlim := tendsto_sub_mul_bgkQ1BranchPos_root t hτ hr
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff hlim) hlim

/-- Residue $\mathrm{Res}(Q_2^+(r, \tau, t, \cdot), \hat{\zeta}_{\tau r}) =
-\frac{\mathrm{i} r}{\lambda(r, \tau)} e^{\lambda(r, \tau) t}$. -/
theorem residue_bgkQ2BranchPos_root {r τ : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    TauCeti.Contour.residue (bgkQ2BranchPos r τ t) (plasmaDispersionRoot (τ * r)) =
      (-Complex.I * (r : ℂ) / (bgkEigenvalue r τ : ℂ)) *
        Complex.exp ((bgkEigenvalue r τ * t : ℝ) : ℂ) := by
  have hdiff : ∀ᶠ ζ in 𝓝[≠] (plasmaDispersionRoot (τ * r)),
      DifferentiableAt ℂ (bgkQ2BranchPos r τ t) ζ :=
    (eventually_sub_plasmaDispersionBranchPos_ne_zero (mul_pos hτ hr)).mono fun _ hζ ↦
      differentiableAt_bgkQ2BranchPos hζ
  have hlim := tendsto_sub_mul_bgkQ2BranchPos_root t hτ hr
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff hlim) hlim

/-! ### 3. Rectangular Contour $\Gamma_S$ and Vertical-Edge Vanishing -/

private lemma rectBoundary_single_root {r τ S : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hr_crit : r < criticalWaveNumber τ) (hS : 0 < S) {f : ℂ → ℂ}
    (hf_diff : ∀ ζ : ℂ, Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ ≠ 0 →
      DifferentiableAt ℂ f ζ)
    (hf_mero : MeromorphicAt f (plasmaDispersionRoot (τ * r))) :
    let z : ℂ := -((S / r : ℝ) : ℂ)
    let w : ℂ := ((S / r : ℝ) : ℂ) + (((r * τ)⁻¹ : ℝ) : ℂ) * Complex.I
    (∫ s in (0 : ℝ)..4, deriv (Complex.rectBoundary z w) s • f (Complex.rectBoundary z w s)) =
        2 * (Real.pi : ℂ) * Complex.I *
          TauCeti.Contour.residue f (plasmaDispersionRoot (τ * r)) ∧
      (∫ x in (-(S / r))..(S / r), f (x : ℂ)) -
        (∫ x in (-(S / r))..(S / r), f ((x : ℂ) + (((r * τ)⁻¹ : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (0 : ℝ)..(r * τ)⁻¹, f (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..(r * τ)⁻¹,
          f ((-((S / r : ℝ) : ℂ)) + (y : ℂ) * Complex.I)) =
        2 * (Real.pi : ℂ) * Complex.I *
          TauCeti.Contour.residue f (plasmaDispersionRoot (τ * r)) := by
  intro z w
  have hβ : 0 < τ * r := mul_pos hτ hr
  have hβ_lt : τ * r < Real.sqrt (Real.pi / 2) := (lt_criticalWaveNumber_iff hτ).mp hr_crit
  obtain ⟨δ, hδ, hiso⟩ := exists_strip_root_isolation hβ hβ_lt (r * τ)⁻¹
  let U : Set ℂ := {ζ : ℂ | -δ < ζ.im ∧ ζ.im < (r * τ)⁻¹ + 1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have hzre : z.re = -(S / r) := by simp [z]
  have hwre : w.re = S / r := by simp [w]
  have hzim : z.im = 0 := by simp [z]
  have hwim : w.im = (r * τ)⁻¹ := by simp [w]
  have hre_le : z.re ≤ w.re := by rw [hzre, hwre]; linarith [div_pos hS hr]
  have him_le : z.im ≤ w.im := by rw [hzim, hwim]; positivity
  have hRectU : Complex.Rectangle z w ⊆ U := fun ζ hζ ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le him_le, hzim, hwim] at hζ
    exact ⟨by linarith [hζ.2.1, hδ.1], by linarith [hζ.2.2]⟩
  let ζ₀ : ℂ := plasmaDispersionRoot (τ * r)
  have hζ₀_open : ζ₀ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    rw [Complex.mem_reProdIm, hzre, hwre, hzim, hwim]
    refine ⟨⟨by simp only [ζ₀, plasmaDispersionRoot_re, neg_lt_zero]; exact div_pos hS hr,
        by simp only [ζ₀, plasmaDispersionRoot_re]; exact div_pos hS hr⟩,
      (plasmaDispersionRoot_im_pos_iff hβ).mpr hβ_lt,
      (plasmaDispersionRoot_im_lt_inv hβ).trans_eq (by rw [mul_comm])⟩
  have hdiffU : DifferentiableOn ℂ f (U \ ({ζ₀} : Finset ℂ)) := fun ζ hζ ↦
    (hf_diff ζ fun h0 ↦ hζ.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr
      (hiso ζ hζ.1 (sub_eq_zero.mp h0).symm)))).differentiableWithinAt
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ∉ ({ζ₀} : Finset ℂ) :=
    fun t _ ht ↦ by
      have hint : ζ₀ ∈ interior (Complex.Rectangle z w) :=
        (Complex.interior_rectangle hre_le him_le).symm ▸ hζ₀_open
      replace ht := Finset.mem_singleton.mp ht
      exact disjoint_left.mp disjoint_interior_frontier (ht ▸ hint)
        (Complex.rectBoundary_mem_frontier t)
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hdiffU
    (fun s hs _ ↦ by rw [Finset.mem_singleton.mp hs]; exact hf_mero)
    (Complex.isPiecewiseC1On_rectBoundary z w)
    (fun t _ ↦ hRectU (Complex.rectBoundary_mem_rectangle t))
    (by simp) hoff (TauCeti.Contour.isNullHomologous_rectBoundary hRectU)
  simp only [Finset.sum_singleton,
    TauCeti.Contour.windingNumber_rectBoundary_eq_one hζ₀_open, one_mul] at hres
  refine ⟨hres, ?_⟩
  have hfront : frontier (Complex.Rectangle z w) ⊆ U \ ({ζ₀} : Finset ℂ) := fun ζ hζ ↦
    ⟨hRectU ((Complex.isClosed_rectangle z w).frontier_subset hζ), fun hmem ↦ by
      have hint : ζ₀ ∈ interior (Complex.Rectangle z w) :=
        (Complex.interior_rectangle hre_le him_le).symm ▸ hζ₀_open
      rw [Finset.mem_coe, Finset.mem_singleton] at hmem
      exact disjoint_left.mp disjoint_interior_frontier (hmem ▸ hint) hζ⟩
  have hedge := Complex.integral_rectBoundary (hdiffU.continuousOn.mono hfront)
  rw [hzre, hwre, hzim, hwim] at hedge
  simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul, Complex.ofReal_neg] at hedge
  simp only [smul_eq_mul] at hres
  rw [← hedge, hres]

/-- Rectangular contour residue theorem for $Q_1^+$ on $\Gamma_S$. -/
theorem contour_rectBoundary_bgkQ1BranchPos {r τ S : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r)
    (hr_crit : r < criticalWaveNumber τ) (hS : 0 < S) :
    let z : ℂ := -((S / r : ℝ) : ℂ)
    let w : ℂ := ((S / r : ℝ) : ℂ) + (((r * τ)⁻¹ : ℝ) : ℂ) * Complex.I
    (∫ s in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z w) s • bgkQ1BranchPos r τ t (Complex.rectBoundary z w s)) =
      2 * (Real.pi : ℂ) * Complex.I *
        TauCeti.Contour.residue (bgkQ1BranchPos r τ t) (plasmaDispersionRoot (τ * r)) ∧
    (∫ x in (-(S / r))..(S / r), bgkQ1BranchPos r τ t (x : ℂ)) -
      (∫ x in (-(S / r))..(S / r),
        bgkQ1BranchPos r τ t ((x : ℂ) + (((r * τ)⁻¹ : ℝ) : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (0 : ℝ)..(r * τ)⁻¹,
        bgkQ1BranchPos r τ t (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (0 : ℝ)..(r * τ)⁻¹,
        bgkQ1BranchPos r τ t ((-((S / r : ℝ) : ℂ)) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I *
        TauCeti.Contour.residue (bgkQ1BranchPos r τ t) (plasmaDispersionRoot (τ * r)) :=
  rectBoundary_single_root hτ hr hr_crit hS (fun _ hζ ↦ differentiableAt_bgkQ1BranchPos hζ)
    (TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul
      ((eventually_sub_plasmaDispersionBranchPos_ne_zero (mul_pos hτ hr)).mono
        fun _ hζ ↦ differentiableAt_bgkQ1BranchPos hζ)
      (tendsto_sub_mul_bgkQ1BranchPos_root t hτ hr))

/-- Rectangular contour residue theorem for $Q_2^+$ on $\Gamma_S$. -/
theorem contour_rectBoundary_bgkQ2BranchPos {r τ S : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r)
    (hr_crit : r < criticalWaveNumber τ) (hS : 0 < S) :
    let z : ℂ := -((S / r : ℝ) : ℂ)
    let w : ℂ := ((S / r : ℝ) : ℂ) + (((r * τ)⁻¹ : ℝ) : ℂ) * Complex.I
    (∫ s in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z w) s • bgkQ2BranchPos r τ t (Complex.rectBoundary z w s)) =
      2 * (Real.pi : ℂ) * Complex.I *
        TauCeti.Contour.residue (bgkQ2BranchPos r τ t) (plasmaDispersionRoot (τ * r)) ∧
    (∫ x in (-(S / r))..(S / r), bgkQ2BranchPos r τ t (x : ℂ)) -
      (∫ x in (-(S / r))..(S / r),
        bgkQ2BranchPos r τ t ((x : ℂ) + (((r * τ)⁻¹ : ℝ) : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (0 : ℝ)..(r * τ)⁻¹,
        bgkQ2BranchPos r τ t (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (0 : ℝ)..(r * τ)⁻¹,
        bgkQ2BranchPos r τ t ((-((S / r : ℝ) : ℂ)) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I *
        TauCeti.Contour.residue (bgkQ2BranchPos r τ t) (plasmaDispersionRoot (τ * r)) :=
  rectBoundary_single_root hτ hr hr_crit hS (fun _ hζ ↦ differentiableAt_bgkQ2BranchPos hζ)
    (TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul
      ((eventually_sub_plasmaDispersionBranchPos_ne_zero (mul_pos hτ hr)).mono
        fun _ hζ ↦ differentiableAt_bgkQ2BranchPos hζ)
      (tendsto_sub_mul_bgkQ2BranchPos_root t hτ hr))

private lemma tendsto_vertical_edge_zero_of_bound {r τ t : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    {W : ℂ → ℂ} {R₀ C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ ζ : ℂ, R₀ ≤ ‖ζ‖ → |ζ.im| ≤ (r * τ)⁻¹ → ‖W ζ‖ ≤ C₀ * ‖ζ‖⁻¹) (sgn : ℝ)
    (hsgn : |sgn| = 1) :
    Tendsto (fun S : ℝ ↦
      ∫ y in (0 : ℝ)..(r * τ)⁻¹,
        W (((sgn * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((τ * r : ℝ) : ℂ) *
            (((sgn * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) * Complex.I + 1) *
            (t : ℂ) / (τ : ℂ)))
      atTop (𝓝 0) := by
  let Y : ℝ := (r * τ)⁻¹
  have hY : 0 ≤ Y := by positivity
  let M : ℝ := Real.exp (|t| / τ) * C₀ * Y
  have hM : 0 ≤ M := by positivity
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hupp : ∀ᶠ S : ℝ in atTop,
      ‖∫ y in (0 : ℝ)..Y,
        W (((sgn * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((τ * r : ℝ) : ℂ) *
            (((sgn * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) * Complex.I + 1) *
            (t : ℂ) / (τ : ℂ))‖ ≤ M * (S / r)⁻¹ := by
    filter_upwards [eventually_ge_atTop (r * max R₀ 1)] with S hS
    have hSr : max R₀ 1 ≤ S / r := (le_div_iff₀' hr).mpr hS
    have hSr_pos : 0 < S / r := lt_of_lt_of_le (by positivity) hSr
    have hbound : ∀ y ∈ Set.uIoc (0 : ℝ) Y,
        ‖W (((sgn * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((τ * r : ℝ) : ℂ) *
            (((sgn * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I) * Complex.I + 1) *
            (t : ℂ) / (τ : ℂ))‖ ≤ Real.exp (|t| / τ) * C₀ * (S / r)⁻¹ := fun y hy ↦ by
      rw [Set.uIoc_of_le hY] at hy
      let ζ : ℂ := ((sgn * (S / r) : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hζ_im : |ζ.im| ≤ Y := by
        dsimp only [ζ]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, abs_of_pos hy.1]
        exact hy.2
      have hζ_re : S / r ≤ ‖ζ‖ := by
        simpa [ζ, abs_mul, hsgn, abs_of_pos hSr_pos] using Complex.abs_re_le_norm ζ
      have hW : ‖W ζ‖ ≤ C₀ * (S / r)⁻¹ := (hbd ζ ((le_max_left R₀ 1).trans hSr |>.trans hζ_re)
        hζ_im).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hSr_pos hζ_re) hC₀)
      have hexp : ‖Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) *
          (t : ℂ) / (τ : ℂ))‖ ≤ Real.exp (|t| / τ) := by
        rw [norm_bgkQ_exp_factor]
        refine Real.exp_le_exp.mpr ?_
        have him : ζ.im = y := by simp [ζ]
        rw [him]
        have h01 : |τ * r * y - 1| ≤ 1 := by
          have hmul1 : τ * r * y ≤ 1 := by
            calc τ * r * y ≤ τ * r * (r * τ)⁻¹ := mul_le_mul_of_nonneg_left hy.2 (by positivity)
              _ = 1 := by field_simp [hτ.ne', hr.ne']
          rw [abs_le]; constructor <;> nlinarith [mul_nonneg (mul_pos hτ hr).le hy.1.le]
        calc (τ * r * y - 1) * t / τ ≤ |(τ * r * y - 1) * t| / τ := by
              rw [div_le_div_iff_of_pos_right hτ]; exact le_abs_self _
          _ = |τ * r * y - 1| * |t| / τ := by rw [abs_mul]
          _ ≤ 1 * |t| / τ := by gcongr
          _ = |t| / τ := by ring
      rw [norm_mul]
      calc ‖W ζ‖ * ‖Complex.exp _‖ ≤ (C₀ * (S / r)⁻¹) * Real.exp (|t| / τ) :=
            mul_le_mul hW hexp (norm_nonneg _) (by positivity)
        _ = Real.exp (|t| / τ) * C₀ * (S / r)⁻¹ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq ?_
    rw [sub_zero, abs_of_nonneg hY]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hupp
  have hSr_top : Tendsto (fun S : ℝ ↦ S / r) atTop atTop := tendsto_id.atTop_div_const hr
  simpa using (tendsto_inv_atTop_zero.comp hSr_top).const_mul M

/-- Left and right vertical edges of $\Gamma_S$ for $Q_1^+$ and $Q_2^+$ vanish as
$S \to \infty$. -/
theorem tendsto_vertical_edges_bgkQ_zero {r τ : ℝ} (t : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    Tendsto (fun S : ℝ ↦
      Complex.I * (∫ y in (0 : ℝ)..(r * τ)⁻¹,
        bgkQ1BranchPos r τ t (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (0 : ℝ)..(r * τ)⁻¹,
        bgkQ1BranchPos r τ t ((-((S / r : ℝ) : ℂ)) + (y : ℂ) * Complex.I))) atTop (𝓝 0) ∧
    Tendsto (fun S : ℝ ↦
      Complex.I * (∫ y in (0 : ℝ)..(r * τ)⁻¹,
        bgkQ2BranchPos r τ t (((S / r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (0 : ℝ)..(r * τ)⁻¹,
        bgkQ2BranchPos r τ t ((-((S / r : ℝ) : ℂ)) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
  have hβ : 0 < τ * r := mul_pos hτ hr
  obtain ⟨R₁, _, C₁, hC₁, _, _, _, _, hbd1⟩ := norm_bgkW1BranchPos_strip_bounds hβ (r * τ)⁻¹
  obtain ⟨R₂, _, C₂, hC₂, _, _, _, _, hbd2⟩ := norm_bgkW2BranchPos_strip_bounds hβ (r * τ)⁻¹
  have hW1 : ∀ ζ : ℂ, max R₁ 1 ≤ ‖ζ‖ → |ζ.im| ≤ (r * τ)⁻¹ →
      ‖bgkW1BranchPos (τ * r) ζ‖ ≤ C₁ * ‖ζ‖⁻¹ := fun ζ hR hY ↦ by
    have h1 := (hbd1 ζ ((le_max_left R₁ 1).trans hR) hY).1
    have hζ1 : 1 ≤ ‖ζ‖ := (le_max_right R₁ 1).trans hR
    have hinv : ‖ζ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hζ1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _)) hinv) hC₁.le)
  have hW2 : ∀ ζ : ℂ, R₂ ≤ ‖ζ‖ → |ζ.im| ≤ (r * τ)⁻¹ →
      ‖bgkW2BranchPos (τ * r) ζ‖ ≤ C₂ * ‖ζ‖⁻¹ := fun ζ hR hY ↦ (hbd2 ζ hR hY).1
  have h1r := (tendsto_vertical_edge_zero_of_bound hτ hr (t := t) hC₁.le hW1 1
    (by simp)).const_mul Complex.I
  have h1l := (tendsto_vertical_edge_zero_of_bound hτ hr (t := t) hC₁.le hW1 (-1)
    (by simp)).const_mul Complex.I
  have h2r := (tendsto_vertical_edge_zero_of_bound hτ hr (t := t) hC₂.le hW2 1
    (by simp)).const_mul Complex.I
  have h2l := (tendsto_vertical_edge_zero_of_bound hτ hr (t := t) hC₂.le hW2 (-1)
    (by simp)).const_mul Complex.I
  constructor
  · simpa [bgkQ1BranchPos_apply, mul_comm τ r] using h1r.sub h1l
  · simpa [bgkQ2BranchPos_apply, mul_comm τ r] using h2r.sub h2l

end Papers.arxiv_2601_15259
end
end
