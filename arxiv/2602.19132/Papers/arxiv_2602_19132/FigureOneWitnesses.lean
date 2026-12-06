module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
   Polynomials of the Second Kind", arXiv:2602.19132, https://arxiv.org/abs/2602.19132. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19132.S2BoundaryPiSlices
public import Papers.arxiv_2602_19132.S2BoundaryZeroSlices

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Figure 1 Concrete $s = 2$ Witnesses for $N = 11$ and $N = 12$

This module formalizes the concrete geometric and boundary witnesses from Section 5 Figure 1
(`fig1a.eps` for $N = 11$, `fig1b.eps` for $N = 12$, `main.tex` lines 563–580) of Dmitrishin,
Gray, and Stokolos, *Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of
Chebyshev Polynomials of the Second Kind* (`arXiv:2602.19132v1`), proved in Lean with standard
axioms:

1. **Figure 1(a), $N = 11$, $s = 2$ (`fig1a.eps`)**:
   - Exact coordinate rectangle $\hat\Pi_{11} = \{|\gamma_1| \le 28/11,\ |\gamma_2| \le 91/55\}$,
     inner cross-polytope $\tilde\Pi \subseteq \mathcal{U}_{11,2} \subseteq \hat\Pi_{11}$,
     explicit $U_0$ and $U_\pi$ line segments meeting at $(0, -7/5)$ with extremal corners
     $(\pm 28/11, 91/55)$, outer points $(0, \pm 3/2) \in \hat\Pi_{11} \setminus
     \mathcal{U}_{11,2}$,
     and explicit Cramer boundary curve witnesses `s2Curve 11 (π/2) = ![0, 1]`,
     `s2Curve 11 (π/3) = ![1, 1]`, and `s2Curve 11 (2π/3) = ![-1, 1]`.
2. **Figure 1(b), $N = 12$, $s = 2$ (`fig1b.eps`)**:
   - Exact coordinate rectangle $\hat\Pi_{12} = \{|\gamma_1| \le 5/2,\ |\gamma_2| \le 35/22\}$,
     inner cross-polytope $\tilde\Pi \subseteq \mathcal{U}_{12,2} \subseteq \hat\Pi_{12}$,
     repaired $U_0$ ($\frac{1}{6} \le \gamma_1 \le \frac{5}{2}$) and $U_\pi$
     ($-\frac{13}{6} \le \gamma_1 \le \frac{1}{6}$) segments meeting at $(1/6, -7/6)$,
     diamond-boundary tangency $(-1, 0) \in \tilde\Pi \cap U_\pi$, erratum witness
     $(0, -15/11) \in \hat\Pi_{12} \setminus \mathcal{U}_{12,2}$ with $P(-1) = -8/11 < 0$, and
     Cramer curve witness `s2Curve 12 (π/2) = ![-1/6, 7/6] ∈ boundarySetTau 12 2 (π/2)`.

## Main declarations

* `Papers.arxiv_2602_19132.mem_outerParallelepiped_eleven_two_iff`,
  `Papers.arxiv_2602_19132.mem_boundarySetZero_eleven_two_iff`,
  `Papers.arxiv_2602_19132.mem_boundarySetPi_eleven_two_iff`,
  `Papers.arxiv_2602_19132.s2Curve_eleven_pi_div_two`,
  `Papers.arxiv_2602_19132.s2Curve_eleven_pi_div_three`,
  `Papers.arxiv_2602_19132.s2Curve_eleven_two_pi_div_three`
* `Papers.arxiv_2602_19132.mem_outerParallelepiped_twelve_two_iff`,
  `Papers.arxiv_2602_19132.mem_boundarySetZero_twelve_two_iff`,
  `Papers.arxiv_2602_19132.mem_boundarySetPi_twelve_two_iff`,
  `Papers.arxiv_2602_19132.s2Curve_twelve_pi_div_two`,
  `Papers.arxiv_2602_19132.figureOne_witnesses_eleven_twelve`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v1`), Section 5 (lines 563–580),
  Figure 1 (`fig1a.eps`, `fig1b.eps`): concrete $N = 11$ and $N = 12$ coefficient-space slices.

## Formalization Notes

* Cross-verifies the `main.tex` line 551 erratum at $N = 12$: `![0, -15/11]` lies in
  $\hat\Pi_{12}$ but has $P(-1) = -8/11 < 0$ and fails membership in $\mathcal{U}_{12,2}$ and
  $U_0$, while the true bottom corner is `![1/6, -7/6] ∈ boundarySetZero 12 2 ∩ boundarySetPi 12 2`.
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2602_19132

noncomputable section

/-! ### Section 1: Figure 1(a) Witnesses for $N = 11$, $s = 2$ -/

/-- Exact rectangle characterization of `outerParallelepiped 11 2` ($\hat\Pi$ for $N = 11$):
$|\gamma_1| \le 28/11$ and $|\gamma_2| \le 91/55$. -/
theorem mem_outerParallelepiped_eleven_two_iff (γ : Fin 2 → ℝ) :
    γ ∈ outerParallelepiped 11 2 ↔ |γ 0| ≤ 28 / 11 ∧ |γ 1| ≤ 91 / 55 := by
  rw [mem_outerParallelepiped_iff, Fin.forall_fin_two]
  have he0 : extremalGamma 11 2 1 = 28 / 11 := by
    simp [extremalGamma_def]; norm_num
  have he1 : extremalGamma 11 2 2 = 91 / 55 := by
    simp [extremalGamma_def]; norm_num [Nat.choose]
  rw [Fin.val_zero, zero_add, Fin.val_one, show (1 + 1 : ℕ) = 2 from rfl, he0, he1]

/-- Exact $U_0$ line-segment characterization for $N = 11, s = 2$:
$\gamma_2 = \frac{6}{5}\gamma_1 - \frac{7}{5}$ with $0 \le \gamma_1 \le \frac{28}{11}$. -/
theorem mem_boundarySetZero_eleven_two_iff (γ : Fin 2 → ℝ) :
    γ ∈ boundarySetZero 11 2 ↔
      γ 1 = (6 / 5 : ℝ) * γ 0 - 7 / 5 ∧ 0 ≤ γ 0 ∧ γ 0 ≤ 28 / 11 := by
  rw [mem_boundarySetZero_two_iff_of_odd (by decide : 3 ≤ 11) (by decide : Odd 11)]
  norm_num

/-- Exact $U_\pi$ line-segment characterization for $N = 11, s = 2$:
$\gamma_2 = -\frac{6}{5}\gamma_1 - \frac{7}{5}$ with $-\frac{28}{11} \le \gamma_1 \le 0$. -/
theorem mem_boundarySetPi_eleven_two_iff (γ : Fin 2 → ℝ) :
    γ ∈ boundarySetPi 11 2 ↔
      γ 1 = -(6 / 5 : ℝ) * γ 0 - 7 / 5 ∧ -(28 / 11 : ℝ) ≤ γ 0 ∧ γ 0 ≤ 0 := by
  rw [mem_boundarySetPi_two_iff_of_odd (by decide : 3 ≤ 11) (by decide : Odd 11)]
  norm_num

/-- Cramer curve value at $\tau = \pi / 2$ for $N = 11$: `s2Curve 11 (π / 2) = ![0, 1]`,
which also witnesses the tangency vertex of $\tilde\Pi$ with $U_{\pi/2}$. -/
theorem s2Curve_eleven_pi_div_two :
    s2Curve 11 (Real.pi / 2) = ![(0 : ℝ), 1] ∧
      ![(0 : ℝ), 1] ∈ innerL1Cube 2 ∩ boundarySetTau 11 2 (Real.pi / 2) := by
  have hs1 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hs2 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_pi]
  have hs11 : Real.sin (((11 : ℕ) : ℝ) * (Real.pi / 2)) = -1 := by
    rw [show (((11 : ℕ) : ℝ) * (Real.pi / 2)) = (5 : ℕ) * Real.pi + Real.pi / 2 by
        push_cast; ring,
      Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, hs1]
    norm_num
  have hs12 : Real.sin (((11 + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 0 := by
    rw [show (((11 + 1 : ℕ) : ℝ) * (Real.pi / 2)) = (6 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hs13 : Real.sin (((11 + 2 : ℕ) : ℝ) * (Real.pi / 2)) = 1 := by
    rw [show (((11 + 2 : ℕ) : ℝ) * (Real.pi / 2)) = (6 : ℕ) * Real.pi + Real.pi / 2 by
        push_cast; ring,
      Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, hs1]
    norm_num
  have hden : s2CurveDenom 11 (Real.pi / 2) = 12 := by
    rw [s2CurveDenom_def, hs1, hs11]; norm_num
  have hcurve : s2Curve 11 (Real.pi / 2) = ![(0 : ℝ), 1] := by
    ext i; fin_cases i
    · change s2CurveGamma1 11 (Real.pi / 2) = 0
      rw [s2CurveGamma1_def, hs2, hs12, hden]; norm_num
    · change s2CurveGamma2 11 (Real.pi / 2) = 1
      rw [s2CurveGamma2_def, hs1, hs13, hden]; norm_num
  have hτ : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hin : ![(0 : ℝ), 1] ∈ innerL1Cube 2 := by
    rw [mem_innerL1Cube_iff, Fin.sum_univ_two]; norm_num
  have htau : ![(0 : ℝ), 1] ∈ boundarySetTau 11 2 (Real.pi / 2) :=
    (mem_boundarySetTau_two_iff (by decide : 2 ≤ 11) hτ ![0, 1]).mpr hcurve.symm
  exact ⟨hcurve, hin, htau⟩

/-- Cramer curve value at $\tau = \pi / 3$ for $N = 11$: `s2Curve 11 (π / 3) = ![1, 1]`,
lying on `boundarySetTau 11 2 (π / 3)` outside $\tilde\Pi$. -/
theorem s2Curve_eleven_pi_div_three :
    s2Curve 11 (Real.pi / 3) = ![(1 : ℝ), 1] ∧
      ![(1 : ℝ), 1] ∈ boundarySetTau 11 2 (Real.pi / 3) ∧
      ![(1 : ℝ), 1] ∉ innerL1Cube 2 := by
  have hs1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hs2 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, hs1]
  have hs11 : Real.sin (((11 : ℕ) : ℝ) * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show (((11 : ℕ) : ℝ) * (Real.pi / 3)) = (4 : ℕ) * Real.pi - Real.pi / 3 by
        push_cast; ring,
      Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, hs1]
    ring
  have hs12 : Real.sin (((11 + 1 : ℕ) : ℝ) * (Real.pi / 3)) = 0 := by
    rw [show (((11 + 1 : ℕ) : ℝ) * (Real.pi / 3)) = (4 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hs13 : Real.sin (((11 + 2 : ℕ) : ℝ) * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show (((11 + 2 : ℕ) : ℝ) * (Real.pi / 3)) = (4 : ℕ) * Real.pi + Real.pi / 3 by
        push_cast; ring,
      Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, hs1]
    ring
  have hden : s2CurveDenom 11 (Real.pi / 3) = 12 * (Real.sqrt 3 / 2) := by
    rw [s2CurveDenom_def, hs1, hs11]; ring
  have hcurve : s2Curve 11 (Real.pi / 3) = ![(1 : ℝ), 1] := by
    ext i; fin_cases i
    · change s2CurveGamma1 11 (Real.pi / 3) = 1
      rw [s2CurveGamma1_def, hs2, hs12, hden, mul_zero, sub_zero]
      push_cast; ring_nf; rw [mul_inv_cancel₀ (by positivity)]
    · change s2CurveGamma2 11 (Real.pi / 3) = 1
      rw [s2CurveGamma2_def, hs1, hs13, hden]
      push_cast; ring_nf; rw [mul_inv_cancel₀ (by positivity)]
  have hτ : Real.pi / 3 ∈ Set.Ioo 0 Real.pi :=
    ⟨div_pos Real.pi_pos (by norm_num), div_lt_self Real.pi_pos (by norm_num)⟩
  have htau : ![(1 : ℝ), 1] ∈ boundarySetTau 11 2 (Real.pi / 3) :=
    (mem_boundarySetTau_two_iff (by decide : 2 ≤ 11) hτ ![1, 1]).mpr hcurve.symm
  have hnot : ![(1 : ℝ), 1] ∉ innerL1Cube 2 := by
    rw [mem_innerL1Cube_iff, Fin.sum_univ_two]; norm_num
  exact ⟨hcurve, htau, hnot⟩

/-- Cramer curve value at $\tau = 2\pi / 3$ for $N = 11$: `s2Curve 11 (2π / 3) = ![-1, 1]`,
symmetric companion to `s2Curve_eleven_pi_div_three` via odd-$N$ reflection. -/
theorem s2Curve_eleven_two_pi_div_three :
    s2Curve 11 (2 * Real.pi / 3) = ![(-1 : ℝ), 1] ∧
      ![(-1 : ℝ), 1] ∈ boundarySetTau 11 2 (2 * Real.pi / 3) ∧
      ![(-1 : ℝ), 1] ∉ innerL1Cube 2 := by
  have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hs2 : Real.sin (2 * (2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show 2 * (2 * Real.pi / 3) = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.sin_pi,
      Real.cos_pi, Real.sin_pi_div_three]
    ring
  have hs11 : Real.sin (((11 : ℕ) : ℝ) * (2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show (((11 : ℕ) : ℝ) * (2 * Real.pi / 3)) = (8 : ℕ) * Real.pi - 2 * Real.pi / 3 by
        push_cast; ring,
      Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, hs1]
    ring
  have hs12 : Real.sin (((11 + 1 : ℕ) : ℝ) * (2 * Real.pi / 3)) = 0 := by
    rw [show (((11 + 1 : ℕ) : ℝ) * (2 * Real.pi / 3)) = (8 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hs13 : Real.sin (((11 + 2 : ℕ) : ℝ) * (2 * Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show (((11 + 2 : ℕ) : ℝ) * (2 * Real.pi / 3)) = (8 : ℕ) * Real.pi + 2 * Real.pi / 3 by
        push_cast; ring,
      Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, hs1]
    ring
  have hden : s2CurveDenom 11 (2 * Real.pi / 3) = 12 * (Real.sqrt 3 / 2) := by
    rw [s2CurveDenom_def, hs1, hs11]; ring
  have hcurve : s2Curve 11 (2 * Real.pi / 3) = ![(-1 : ℝ), 1] := by
    ext i; fin_cases i
    · change s2CurveGamma1 11 (2 * Real.pi / 3) = -1
      rw [s2CurveGamma1_def, hs2, hs12, hden, mul_zero, sub_zero]
      push_cast
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]
    · change s2CurveGamma2 11 (2 * Real.pi / 3) = 1
      rw [s2CurveGamma2_def, hs1, hs13, hden]
      push_cast
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]; ring
  have hτ : 2 * Real.pi / 3 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have htau : ![(-1 : ℝ), 1] ∈ boundarySetTau 11 2 (2 * Real.pi / 3) :=
    (mem_boundarySetTau_two_iff (by decide : 2 ≤ 11) hτ ![(-1 : ℝ), 1]).mpr hcurve.symm
  have hnot : ![(-1 : ℝ), 1] ∉ innerL1Cube 2 := by
    rw [mem_innerL1Cube_iff, Fin.sum_univ_two]; norm_num
  exact ⟨hcurve, htau, hnot⟩

/-! ### Section 2: Figure 1(b) Witnesses for $N = 12$, $s = 2$ -/

/-- Exact rectangle characterization of `outerParallelepiped 12 2` ($\hat\Pi$ for $N = 12$):
$|\gamma_1| \le 5/2$ and $|\gamma_2| \le 35/22$. -/
theorem mem_outerParallelepiped_twelve_two_iff (γ : Fin 2 → ℝ) :
    γ ∈ outerParallelepiped 12 2 ↔ |γ 0| ≤ 5 / 2 ∧ |γ 1| ≤ 35 / 22 := by
  rw [mem_outerParallelepiped_iff, Fin.forall_fin_two]
  have he0 : extremalGamma 12 2 1 = 5 / 2 := by
    simp [extremalGamma_def]; norm_num
  have he1 : extremalGamma 12 2 2 = 35 / 22 := by
    simp [extremalGamma_def]; norm_num [Nat.choose]
  rw [Fin.val_zero, zero_add, Fin.val_one, show (1 + 1 : ℕ) = 2 from rfl, he0, he1]

/-- Sharp repaired $U_0$ line-segment characterization for $N = 12, s = 2$:
$\gamma_2 = \frac{13}{11}\gamma_1 - \frac{15}{11}$ with $\frac{1}{6} \le \gamma_1 \le \frac{5}{2}$.
-/
theorem mem_boundarySetZero_twelve_two_iff (γ : Fin 2 → ℝ) :
    γ ∈ boundarySetZero 12 2 ↔
      γ 1 = (13 / 11 : ℝ) * γ 0 - 15 / 11 ∧ 1 / 6 ≤ γ 0 ∧ γ 0 ≤ 5 / 2 := by
  rw [mem_boundarySetZero_two_iff_of_even (by decide : 2 ≤ 12) (by decide : Even 12)]
  norm_num

/-- Exact $U_\pi$ line-segment characterization for $N = 12, s = 2$:
$\gamma_2 = -\gamma_1 - 1$ with $-\frac{13}{6} \le \gamma_1 \le \frac{1}{6}$. -/
theorem mem_boundarySetPi_twelve_two_iff (γ : Fin 2 → ℝ) :
    γ ∈ boundarySetPi 12 2 ↔
      γ 1 = -γ 0 - 1 ∧ -(13 / 6 : ℝ) ≤ γ 0 ∧ γ 0 ≤ 1 / 6 := by
  rw [mem_boundarySetPi_two_iff_of_even (by decide : 2 ≤ 12) (by decide : Even 12)]
  norm_num

/-- Cramer curve value at $\tau = \pi / 2$ for $N = 12$: `s2Curve 12 (π / 2) = ![-1 / 6, 7 / 6]`,
lying on `boundarySetTau 12 2 (π / 2)` outside $\tilde\Pi$. -/
theorem s2Curve_twelve_pi_div_two :
    s2Curve 12 (Real.pi / 2) = ![(-1 / 6 : ℝ), 7 / 6] ∧
      ![(-1 / 6 : ℝ), 7 / 6] ∈ boundarySetTau 12 2 (Real.pi / 2) ∧
      ![(-1 / 6 : ℝ), 7 / 6] ∉ innerL1Cube 2 := by
  have hs1 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hs2 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_pi]
  have hs12 : Real.sin (((12 : ℕ) : ℝ) * (Real.pi / 2)) = 0 := by
    rw [show (((12 : ℕ) : ℝ) * (Real.pi / 2)) = (6 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hs13 : Real.sin (((12 + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 1 := by
    rw [show (((12 + 1 : ℕ) : ℝ) * (Real.pi / 2)) = (6 : ℕ) * Real.pi + Real.pi / 2 by
        push_cast; ring,
      Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, hs1]
    ring
  have hs14 : Real.sin (((12 + 2 : ℕ) : ℝ) * (Real.pi / 2)) = 0 := by
    rw [show (((12 + 2 : ℕ) : ℝ) * (Real.pi / 2)) = (7 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hden : s2CurveDenom 12 (Real.pi / 2) = 12 := by
    rw [s2CurveDenom_def, hs1, hs12]; norm_num
  have hcurve : s2Curve 12 (Real.pi / 2) = ![(-1 / 6 : ℝ), 7 / 6] := by
    ext i; fin_cases i
    · change s2CurveGamma1 12 (Real.pi / 2) = -1 / 6
      rw [s2CurveGamma1_def, hs2, hs13, hden]; norm_num
    · change s2CurveGamma2 12 (Real.pi / 2) = 7 / 6
      rw [s2CurveGamma2_def, hs1, hs14, hden]; norm_num
  have hτ : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have htau : ![(-1 / 6 : ℝ), 7 / 6] ∈ boundarySetTau 12 2 (Real.pi / 2) :=
    (mem_boundarySetTau_two_iff (by decide : 2 ≤ 12) hτ ![(-1 / 6 : ℝ), 7 / 6]).mpr hcurve.symm
  have hnot : ![(-1 / 6 : ℝ), 7 / 6] ∉ innerL1Cube 2 := by
    rw [mem_innerL1Cube_iff, Fin.sum_univ_two]; norm_num
  exact ⟨hcurve, htau, hnot⟩

/-! ### Section 3: Combined Figure 1 Witness Summary ($N = 11$ and $N = 12$) -/

/-- Joint verification of the concrete Figure 1 witnesses (`fig1a.eps` at $N = 11$ and `fig1b.eps`
at $N = 12$, `main.tex` lines 563–580): set inclusions, extremal corners, linear boundary vertices,
tangencies with $\tilde\Pi$, Cramer boundary points, and the $N = 12$ lower-endpoint erratum. -/
theorem figureOne_witnesses_eleven_twelve :
    (innerL1Cube 2 ⊆ unitCircleCoeffSet 11 2 ∧
      unitCircleCoeffSet 11 2 ⊆ outerParallelepiped 11 2 ∧
      extremalCoeffVec 11 2 = ![(28 / 11 : ℝ), 91 / 55] ∧
      ![(0 : ℝ), -7 / 5] ∈ boundarySetZero 11 2 ∩ boundarySetPi 11 2 ∧
      ![(28 / 11 : ℝ), 91 / 55] ∈ boundarySetZero 11 2 ∧
      ![(-28 / 11 : ℝ), 91 / 55] ∈ boundarySetPi 11 2 ∧
      ![(0 : ℝ), 3 / 2] ∈ outerParallelepiped 11 2 ∧
      ![(0 : ℝ), 3 / 2] ∉ unitCircleCoeffSet 11 2 ∧
      ![(0 : ℝ), -3 / 2] ∈ outerParallelepiped 11 2 ∧
      ![(0 : ℝ), -3 / 2] ∉ unitCircleCoeffSet 11 2 ∧
      ![(0 : ℝ), 1] ∈ innerL1Cube 2 ∩ boundarySetTau 11 2 (Real.pi / 2) ∧
      ![(1 : ℝ), 1] ∈ boundarySetTau 11 2 (Real.pi / 3) ∧
      ![(-1 : ℝ), 1] ∈ boundarySetTau 11 2 (2 * Real.pi / 3)) ∧
    (innerL1Cube 2 ⊆ unitCircleCoeffSet 12 2 ∧
      unitCircleCoeffSet 12 2 ⊆ outerParallelepiped 12 2 ∧
      extremalCoeffVec 12 2 = ![(5 / 2 : ℝ), 35 / 22] ∧
      ![(1 / 6 : ℝ), -7 / 6] ∈ boundarySetZero 12 2 ∩ boundarySetPi 12 2 ∧
      ![(5 / 2 : ℝ), 35 / 22] ∈ boundarySetZero 12 2 ∧
      ![(-13 / 6 : ℝ), 7 / 6] ∈ boundarySetPi 12 2 ∧
      ![(-1 : ℝ), 0] ∈ innerL1Cube 2 ∩ boundarySetPi 12 2 ∧
      ![(0 : ℝ), -15 / 11] ∈ outerParallelepiped 12 2 ∧
      (coeffSpacePoly 12 2 ![(0 : ℝ), -15 / 11]).eval (-1) = -8 / 11 ∧
      ![(0 : ℝ), -15 / 11] ∉ unitCircleCoeffSet 12 2 ∧
      ![(0 : ℝ), -15 / 11] ∉ boundarySetZero 12 2 ∧
      ![(-1 / 6 : ℝ), 7 / 6] ∈ boundarySetTau 12 2 (Real.pi / 2)) := by
  have hext11 : extremalCoeffVec 11 2 = ![(28 / 11 : ℝ), 91 / 55] := by
    ext i; fin_cases i <;> [norm_num [extremalCoeffVec_apply, extremalGamma_def];
      norm_num [extremalCoeffVec_apply, extremalGamma_def, Nat.choose]]
  have hext12 : extremalCoeffVec 12 2 = ![(5 / 2 : ℝ), 35 / 22] := by
    ext i; fin_cases i <;> [norm_num [extremalCoeffVec_apply, extremalGamma_def];
      norm_num [extremalCoeffVec_apply, extremalGamma_def, Nat.choose]]
  have hout11_pos : ![(0 : ℝ), 3 / 2] ∈ outerParallelepiped 11 2 :=
    (mem_outerParallelepiped_eleven_two_iff _).mpr ⟨by norm_num, by norm_num⟩
  have hnot11_pos : ![(0 : ℝ), 3 / 2] ∉ unitCircleCoeffSet 11 2 := by
    rw [mem_unitCircleCoeffSet_iff, coeffSpacePoly_two_zero_cons_eq_sparseGamma2Poly]
    intro h
    have hle := le_one_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_three 2 h
    norm_num at hle
  have hout11_neg : ![(0 : ℝ), -3 / 2] ∈ outerParallelepiped 11 2 :=
    (mem_outerParallelepiped_eleven_two_iff _).mpr ⟨by norm_num, by norm_num⟩
  have hnot11_neg : ![(0 : ℝ), -3 / 2] ∉ unitCircleCoeffSet 11 2 := by
    rw [mem_unitCircleCoeffSet_iff, coeffSpacePoly_two_zero_cons_eq_sparseGamma2Poly,
      show (11 : ℕ) = 2 * 4 + 3 from rfl,
      allRootsOnUnitCircle_sparseGamma2Poly_two_mul_add_three_iff,
      allRootsOnUnitCircle_quadrinomialQ_iff (by decide : 3 ≤ 4 + 3)]
    norm_num
  have herr12 := zero_bottom_not_mem_boundarySetZero_two_of_even (by decide : 2 ≤ 12)
    (by decide : Even 12)
  have h15 : (-(((12 + 3 : ℕ) : ℝ) / ((12 - 1 : ℕ) : ℝ))) = -15 / 11 := by norm_num
  have h8 : (-8 / ((12 - 1 : ℕ) : ℝ)) = -8 / 11 := by norm_num
  rw [h15, h8] at herr12
  refine ⟨⟨innerL1Cube_subset_unitCircleCoeffSet (by decide : 2 ≤ 11),
      unitCircleCoeffSet_subset_outerParallelepiped (by decide : 2 ≤ 11), hext11,
      ⟨(mem_boundarySetZero_eleven_two_iff _).mpr (by norm_num),
        (mem_boundarySetPi_eleven_two_iff _).mpr (by norm_num)⟩,
      (mem_boundarySetZero_eleven_two_iff _).mpr (by norm_num),
      (mem_boundarySetPi_eleven_two_iff _).mpr (by norm_num),
      hout11_pos, hnot11_pos, hout11_neg, hnot11_neg,
      s2Curve_eleven_pi_div_two.2, s2Curve_eleven_pi_div_three.2.1,
      s2Curve_eleven_two_pi_div_three.2.1⟩,
    ⟨innerL1Cube_subset_unitCircleCoeffSet (by decide : 2 ≤ 12),
      unitCircleCoeffSet_subset_outerParallelepiped (by decide : 2 ≤ 12), hext12,
      ⟨(mem_boundarySetZero_twelve_two_iff _).mpr (by norm_num),
        (mem_boundarySetPi_twelve_two_iff _).mpr (by norm_num)⟩,
      (mem_boundarySetZero_twelve_two_iff _).mpr (by norm_num),
      (mem_boundarySetPi_twelve_two_iff _).mpr (by norm_num),
      ⟨(mem_innerL1Cube_iff _ _).mpr (by norm_num [Fin.sum_univ_two]),
        (mem_boundarySetPi_twelve_two_iff _).mpr (by norm_num)⟩,
      (mem_outerParallelepiped_twelve_two_iff _).mpr ⟨by norm_num, by norm_num⟩,
      herr12.1, herr12.2.2.1, herr12.2.2.2,
      s2Curve_twelve_pi_div_two.2.1⟩⟩

end

end Papers.arxiv_2602_19132
