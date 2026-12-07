module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiji Xiao, Yufeng Zhang, Chubo Liu, Yan
   Ding, Keqin Li, Kenli Li, "Relaxed Triangle Inequality for Kullback-Leibler Divergence
   Between Multivariate Gaussian Distributions", arXiv:2602.02577 (v2),
   https://arxiv.org/abs/2602.02577v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02577.LambertAux
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousOn

/-!
# Global Maximizer of the Auxiliary Bivariate Objective $H(x, y; \Delta_1, \Delta_2)$

This module formalizes Appendix C (`appendix/MaxH.tex`, Lemmas C.1 and C.2) and Appendix G
(`appendix/HExperiment.tex`) of `arXiv:2602.02577v2`:

1. **Algebraic expansion and boundary evaluations of $H(x, y; \Delta_1, \Delta_2)$**:
   expanded representation of $H$ on $\Omega(\Delta_1, \Delta_2) = [0, 2\Delta_1] \times
   [0, 2\Delta_2]$, boundary formulas on the upper edge $y = 2\Delta_2$, right edge
   $x = 2\Delta_1$, lower edge $y = 0$, and corner comparison
   $H(0, 0; \Delta_1, \Delta_2) < H(2\Delta_1, 2\Delta_2; \Delta_1, \Delta_2) =
   \frac{1}{2} F(2\Delta_1, 2\Delta_2)$ via Lemma C.3 (`sqrt_two_mul_lt_w2_sub_one`).
2. **Partial derivatives of $H$ and absence of interior critical points (Lemma C.2)**: explicit
partial derivatives $\partial H / \partial x$ and
   $\partial H / \partial y$ on $\mathrm{int}(\Omega(\Delta_1, \Delta_2)) =
   (0, 2\Delta_1) \times (0, 2\Delta_2)$, proof that the critical-point system
   $\partial H / \partial x = \partial H / \partial y = 0$ has no solution in
   $\mathrm{int}(\Omega(\Delta_1, \Delta_2))$, and consequent impossibility of an interior local
   maximum.
3. **Global maximum of $H$ on $\Omega(\Delta_1, \Delta_2)$ (Lemma C.1)**:
   compactness and continuity on $\Omega(\Delta_1, \Delta_2)$, boundary exclusion along
   $\partial\Omega_L = \{0\} \times (0, 2\Delta_2)$,
   $\partial\Omega_U = [0, 2\Delta_1) \times \{2\Delta_2\}$,
   $\partial\Omega_R = \{2\Delta_1\} \times [0, 2\Delta_2)$, and
   $\partial\Omega_D = [0, 2\Delta_1) \times \{0\}$, establishing
   $H(x, y; \Delta_1, \Delta_2) \le \frac{1}{2} F(2\Delta_1, 2\Delta_2)$ on
   $\Omega(\Delta_1, \Delta_2)$ with equality if and only if $(x, y) = (2\Delta_1, 2\Delta_2)$.
4. **Normalized bivariate surface $\bar{H}(\bar{x}, \bar{y}; \Delta_1, \Delta_2)$ on $[0, 2]^2$
   (Appendix G, `appendix/HExperiment.tex`)**: rescaling identity
   $H(x, y; \Delta_1, \Delta_2) = \bar{H}(x / \Delta_1, y / \Delta_2; \Delta_1, \Delta_2)
   F(2\Delta_1, 2\Delta_2)$, sharp upper bound $\bar{H} \le 1 / 2$ on $[0, 2]^2$ with unique
   maximizer $(\bar{x}^*, \bar{y}^*) = (2, 2)$, and absence of interior critical points on
   $(0, 2)^2$.

## Main declarations

* `Papers.arxiv_2602_02577.auxH_eq_expanded`, `Papers.arxiv_2602_02577.auxH_two_mul_right`,
  `Papers.arxiv_2602_02577.auxH_two_mul_left`, `Papers.arxiv_2602_02577.auxH_corner`,
  `Papers.arxiv_2602_02577.auxH_zero_right`,
  `Papers.arxiv_2602_02577.auxH_zero_zero_lt_corner`.
* `Papers.arxiv_2602_02577.hasDerivAt_auxH_left`,
  `Papers.arxiv_2602_02577.hasDerivAt_auxH_right`,
  `Papers.arxiv_2602_02577.deriv_auxH_left`, `Papers.arxiv_2602_02577.deriv_auxH_right`,
  `Papers.arxiv_2602_02577.not_criticalPoint_auxH_intOmegaDomain`,
  `Papers.arxiv_2602_02577.not_isLocalMax_auxH_intOmegaDomain`.
* `Papers.arxiv_2602_02577.auxH_le_half_auxF`,
  `Papers.arxiv_2602_02577.auxH_eq_half_auxF_iff`,
  `Papers.arxiv_2602_02577.auxH_lt_half_auxF`.
* `Papers.arxiv_2602_02577.normalizedAuxH`,
  `Papers.arxiv_2602_02577.auxH_eq_normalizedAuxH_mul`,
  `Papers.arxiv_2602_02577.normalizedAuxH_le_half`,
  `Papers.arxiv_2602_02577.normalizedAuxH_eq_half_iff`,
  `Papers.arxiv_2602_02577.not_criticalPoint_normalizedAuxH_Ioo`.

## Source correspondence

* `appendix/MaxH.tex`:
  - Lemma C.1 (`\label{lem_MaxH}`, `appendix/MaxH.tex:3-9, 108-223`):
    `auxH_le_half_auxF`, `auxH_eq_half_auxF_iff`, `auxH_lt_half_auxF`.
  - Lemma C.2 (`\label{lem_MaxHNotOnInternal}`, `appendix/MaxH.tex:14-78`):
    `hasDerivAt_auxH_left`, `hasDerivAt_auxH_right`, `deriv_auxH_left`, `deriv_auxH_right`,
    `not_criticalPoint_auxH_intOmegaDomain`, `not_isLocalMax_auxH_intOmegaDomain`.
  - Boundary analysis (`appendix/MaxH.tex:123-215`):
    `exists_auxH_zero_left_lt`, `strictMonoOn_auxH_two_mul_right`,
    `auxH_two_mul_right_lt_corner`, `strictMonoOn_auxH_two_mul_left`,
    `auxH_two_mul_left_lt_corner`, `auxH_zero_right_le_zero_zero`,
    `auxH_zero_zero_lt_corner`, `auxH_zero_right_lt_corner`.
* `appendix/HExperiment.tex`:
  - Normalized bivariate objective $\bar{H}$ (`appendix/HExperiment.tex:6-64`):
    `normalizedAuxH`, `auxH_eq_normalizedAuxH_mul`, `normalizedAuxH_le_half`,
    `normalizedAuxH_eq_half_iff`, `not_criticalPoint_normalizedAuxH_Ioo`.

## Formalization Notes

None. (In the intermediate proof displays of `appendix/MaxH.tex:33-59, 163-212`, the positive
constant prefactor $\frac{1}{2}$ from $H = \frac{1}{2}(F + G)$ is suppressed when analyzing signs
and critical points, and restored in the conclusion `appendix/MaxH.tex:219`; all statements
in Lemma C.1 and Lemma C.2 hold as stated.)
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2602_02577

/-! ### 1. Algebraic expansion and boundary evaluations of $H(x, y; \Delta_1, \Delta_2)$ -/

/-- Expanded form of $G(x, y; \Delta_1, \Delta_2)$ for $(x, y) \in \Omega(\Delta_1, \Delta_2)$. -/
theorem auxG_eq_expanded {x y Δ₁ Δ₂ : ℝ} (hxy : (x, y) ∈ omegaDomain Δ₁ Δ₂) :
    auxG x y Δ₁ Δ₂ =
      w2 y * (2 * Δ₁ - x) + (2 * Δ₂ - y) + 2 * √(w2 y * (2 * Δ₂ - y) * (2 * Δ₁ - x)) := by
  rcases mem_omegaDomain_iff.mp hxy with ⟨⟨_hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hdx : 0 ≤ 2 * Δ₁ - x := sub_nonneg.mpr hx1
  have hdy : 0 ≤ 2 * Δ₂ - y := sub_nonneg.mpr hy1
  have hw2 : 0 ≤ w2 y := (w2_pos hy0).le
  have h1 : (√(w2 y * (2 * Δ₁ - x))) ^ 2 = w2 y * (2 * Δ₁ - x) :=
    Real.sq_sqrt (mul_nonneg hw2 hdx)
  have h2 : (√(2 * Δ₂ - y)) ^ 2 = 2 * Δ₂ - y :=
    Real.sq_sqrt hdy
  have h3 : √(w2 y * (2 * Δ₁ - x)) * √(2 * Δ₂ - y) =
      √(w2 y * (2 * Δ₂ - y) * (2 * Δ₁ - x)) := by
    rw [← Real.sqrt_mul (mul_nonneg hw2 hdx)]
    congr 1
    ring
  rw [auxG_def, add_sq, h1, h2]
  calc w2 y * (2 * Δ₁ - x) + 2 * √(w2 y * (2 * Δ₁ - x)) * √(2 * Δ₂ - y) + (2 * Δ₂ - y)
      = w2 y * (2 * Δ₁ - x) + (2 * Δ₂ - y) +
          2 * (√(w2 y * (2 * Δ₁ - x)) * √(2 * Δ₂ - y)) := by ring
    _ = w2 y * (2 * Δ₁ - x) + (2 * Δ₂ - y) +
          2 * √(w2 y * (2 * Δ₂ - y) * (2 * Δ₁ - x)) := by rw [h3]

/-- Expanded form of $H(x, y; \Delta_1, \Delta_2)$ on $\Omega(\Delta_1, \Delta_2)$
(`appendix/MaxH.tex:30-37`):
$H(x, y; \Delta_1, \Delta_2) = \frac{1}{2}\bigl((w_2(x) - 1)(w_2(y) - 1) + x +
w_2(y)(2\Delta_1 - x) + 2\Delta_2 + 2\sqrt{w_2(y)(2\Delta_2 - y)(2\Delta_1 - x)}\bigr)$. -/
theorem auxH_eq_expanded {x y Δ₁ Δ₂ : ℝ} (hxy : (x, y) ∈ omegaDomain Δ₁ Δ₂) :
    auxH x y Δ₁ Δ₂ =
      2⁻¹ * ((w2 x - 1) * (w2 y - 1) + x + w2 y * (2 * Δ₁ - x) + 2 * Δ₂ +
        2 * √(w2 y * (2 * Δ₂ - y) * (2 * Δ₁ - x))) := by
  rw [auxH_def, auxF_def, auxG_eq_expanded hxy]
  ring

/-- Evaluation of $H(x, 2\Delta_2; \Delta_1, \Delta_2)$ along the upper boundary $y = 2\Delta_2$
(`appendix/MaxH.tex:162-167`). -/
theorem auxH_two_mul_right {x Δ₁ Δ₂ : ℝ} (hΔ₂ : 0 ≤ Δ₂) (hx : x ≤ 2 * Δ₁) :
    auxH x (2 * Δ₂) Δ₁ Δ₂ =
      2⁻¹ * ((w2 x - 1) * (w2 (2 * Δ₂) - 1) + x + w2 (2 * Δ₂) * (2 * Δ₁ - x) + 2 * Δ₂) := by
  have hdx : 0 ≤ 2 * Δ₁ - x := sub_nonneg.mpr hx
  have hw2 : 0 ≤ w2 (2 * Δ₂) := (w2_pos (by positivity)).le
  rw [auxH_def, auxF_def, auxG_def, sub_self, Real.sqrt_zero, add_zero,
    Real.sq_sqrt (mul_nonneg hw2 hdx)]
  ring

/-- Evaluation of $H(2\Delta_1, y; \Delta_1, \Delta_2)$ along the right boundary $x = 2\Delta_1$
(`appendix/MaxH.tex:181-186`). -/
theorem auxH_two_mul_left {y Δ₁ Δ₂ : ℝ} (hy : y ≤ 2 * Δ₂) :
    auxH (2 * Δ₁) y Δ₁ Δ₂ =
      2⁻¹ * ((w2 (2 * Δ₁) - 1) * (w2 y - 1) + 2 * Δ₁ + 2 * Δ₂) := by
  have hdy : 0 ≤ 2 * Δ₂ - y := sub_nonneg.mpr hy
  rw [auxH_def, auxF_def, auxG_def, sub_self, mul_zero, Real.sqrt_zero, zero_add,
    Real.sq_sqrt hdy]
  ring

/-- Evaluation of $H$ at the upper-right corner $(2\Delta_1, 2\Delta_2)$
(`appendix/MaxH.tex:219`):
$H(2\Delta_1, 2\Delta_2; \Delta_1, \Delta_2) = \frac{1}{2} F(2\Delta_1, 2\Delta_2)$. -/
theorem auxH_corner (Δ₁ Δ₂ : ℝ) :
    auxH (2 * Δ₁) (2 * Δ₂) Δ₁ Δ₂ = 2⁻¹ * auxF (2 * Δ₁) (2 * Δ₂) :=
  auxH_two_mul Δ₁ Δ₂

/-- Evaluation of $H(x, 0; \Delta_1, \Delta_2)$ along the lower boundary $y = 0$
(`appendix/MaxH.tex:195-199`). -/
theorem auxH_zero_right {x Δ₁ Δ₂ : ℝ} (hΔ₂ : 0 ≤ Δ₂) (hx : x ≤ 2 * Δ₁) :
    auxH x 0 Δ₁ Δ₂ = 2⁻¹ * (2 * Δ₁ + 2 * Δ₂ + 2 * √(2 * Δ₂ * (2 * Δ₁ - x))) := by
  have hdx : 0 ≤ 2 * Δ₁ - x := sub_nonneg.mpr hx
  have hdy : 0 ≤ 2 * Δ₂ := by positivity
  have hmul : √(2 * Δ₁ - x) * √(2 * Δ₂) = √(2 * Δ₂ * (2 * Δ₁ - x)) := by
    rw [← Real.sqrt_mul hdx, mul_comm]
  rw [auxH_def, auxF_zero_right, auxG_def, w2_zero, one_mul, sub_zero, add_sq,
    Real.sq_sqrt hdx, Real.sq_sqrt hdy]
  calc 2⁻¹ * (x + (2 * Δ₁ - x + 2 * √(2 * Δ₁ - x) * √(2 * Δ₂) + 2 * Δ₂))
      = 2⁻¹ * (2 * Δ₁ + 2 * Δ₂ + 2 * (√(2 * Δ₁ - x) * √(2 * Δ₂))) := by ring
    _ = 2⁻¹ * (2 * Δ₁ + 2 * Δ₂ + 2 * √(2 * Δ₂ * (2 * Δ₁ - x))) := by rw [hmul]

/-- Along the lower boundary $y = 0$, $H(x, 0; \Delta_1, \Delta_2) \le H(0, 0; \Delta_1, \Delta_2)$
for all $x \in [0, 2\Delta_1]$ (`appendix/MaxH.tex:200-203`). -/
theorem auxH_zero_right_le_zero_zero {x Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂)
    (hx : x ∈ Icc 0 (2 * Δ₁)) :
    auxH x 0 Δ₁ Δ₂ ≤ auxH 0 0 Δ₁ Δ₂ := by
  rw [auxH_zero_right hΔ₂ hx.2, auxH_zero_right hΔ₂ (by positivity : (0 : ℝ) ≤ 2 * Δ₁), sub_zero]
  have hle : 2 * Δ₂ * (2 * Δ₁ - x) ≤ 2 * Δ₂ * (2 * Δ₁) :=
    mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)
  have hsqrt := Real.sqrt_le_sqrt hle
  linarith

/-- Strict inequality $H(0, 0; \Delta_1, \Delta_2) < H(2\Delta_1, 2\Delta_2; \Delta_1, \Delta_2)$
for $\Delta_1, \Delta_2 > 0$, proved via Lemma C.3 (`sqrt_two_mul_lt_w2_sub_one`,
`appendix/MaxH.tex:205-213`). -/
theorem auxH_zero_zero_lt_corner {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    auxH 0 0 Δ₁ Δ₂ < auxH (2 * Δ₁) (2 * Δ₂) Δ₁ Δ₂ := by
  have h2Δ₁ : 0 < 2 * Δ₁ := by positivity
  have h2Δ₂ : 0 < 2 * Δ₂ := by positivity
  rw [auxH_zero_right hΔ₂.le h2Δ₁.le, sub_zero, auxH_corner, auxF_def]
  have h1 : √(2 * (2 * Δ₁)) < w2 (2 * Δ₁) - 1 := sqrt_two_mul_lt_w2_sub_one h2Δ₁
  have h2 : √(2 * (2 * Δ₂)) < w2 (2 * Δ₂) - 1 := sqrt_two_mul_lt_w2_sub_one h2Δ₂
  have hprod : √(2 * (2 * Δ₁)) * √(2 * (2 * Δ₂)) <
      (w2 (2 * Δ₁) - 1) * (w2 (2 * Δ₂) - 1) :=
    mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  have hsqrt_eq : 2 * √(2 * Δ₂ * (2 * Δ₁)) = √(2 * (2 * Δ₁)) * √(2 * (2 * Δ₂)) := by
    have h4 : (2 : ℝ) = √(2 * 2) := (Real.sqrt_mul_self zero_le_two).symm
    calc 2 * √(2 * Δ₂ * (2 * Δ₁))
        = √(2 * 2) * √(2 * Δ₂ * (2 * Δ₁)) := by rw [← h4]
      _ = √((2 * 2) * (2 * Δ₂ * (2 * Δ₁))) := (Real.sqrt_mul (by positivity) _).symm
      _ = √((2 * (2 * Δ₁)) * (2 * (2 * Δ₂))) := by congr 1; ring
      _ = √(2 * (2 * Δ₁)) * √(2 * (2 * Δ₂)) := Real.sqrt_mul (by positivity) _
  rw [hsqrt_eq]
  linarith

/-- For all $\Delta_1, \Delta_2 > 0$ and $x \in [0, 2\Delta_1]$,
$H(x, 0; \Delta_1, \Delta_2) < H(2\Delta_1, 2\Delta_2; \Delta_1, \Delta_2)$
(`appendix/MaxH.tex:193-214`). -/
theorem auxH_zero_right_lt_corner {x Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hx : x ∈ Icc 0 (2 * Δ₁)) :
    auxH x 0 Δ₁ Δ₂ < auxH (2 * Δ₁) (2 * Δ₂) Δ₁ Δ₂ :=
  (auxH_zero_right_le_zero_zero hΔ₁.le hΔ₂.le hx).trans_lt (auxH_zero_zero_lt_corner hΔ₁ hΔ₂)

/-! ### 2. Partial derivatives of $H$ and Lemma C.2 -/

/-- Partial derivative of $H(x, y; \Delta_1, \Delta_2)$ with respect to $x$ at any interior point
$(x, y) \in \mathrm{int}(\Omega(\Delta_1, \Delta_2))$ (`appendix/MaxH.tex:43-49`):
$\frac{\partial H}{\partial x} = \frac{1}{2}\left(\frac{w_2(y) - 1}{w_2(x) - 1} -
\frac{\sqrt{w_2(y)(2\Delta_2 - y)}}{\sqrt{2\Delta_1 - x}}\right)$. -/
theorem hasDerivAt_auxH_left {x y Δ₁ Δ₂ : ℝ} (hxy : (x, y) ∈ intOmegaDomain Δ₁ Δ₂) :
    HasDerivAt (fun u ↦ auxH u y Δ₁ Δ₂)
      (2⁻¹ * ((w2 y - 1) / (w2 x - 1) - √(w2 y * (2 * Δ₂ - y)) / √(2 * Δ₁ - x))) x := by
  rcases mem_intOmegaDomain_iff.mp hxy with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hdx : 0 < 2 * Δ₁ - x := sub_pos.mpr hx1
  have hdy : 0 < 2 * Δ₂ - y := sub_pos.mpr hy1
  have hw2x : 0 < w2 x - 1 := w2_sub_one_pos hx0
  have hw2y_pos : 0 < w2 y := w2_pos hy0.le
  have hprod_pos : 0 < w2 y * (2 * Δ₁ - x) := mul_pos hw2y_pos hdx
  have hd_F : HasDerivAt (fun u ↦ auxF u y) (w2 x / (w2 x - 1) * (w2 y - 1) + 1) x := by
    simp only [auxF_def]
    have hd_w2 : HasDerivAt (fun u ↦ (w2 u - 1) * (w2 y - 1))
        (w2 x / (w2 x - 1) * (w2 y - 1)) x :=
      ((hasDerivAt_w2 hx0).sub_const 1).mul_const (w2 y - 1)
    exact (hd_w2.add (hasDerivAt_id x)).add_const y
  have hd_inner : HasDerivAt (fun u ↦ w2 y * (2 * Δ₁ - u)) (-w2 y) x := by
    have hsub : HasDerivAt (fun u ↦ 2 * Δ₁ - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (2 * Δ₁)
    convert hsub.const_mul (w2 y) using 1
    ring
  have hd_sqrt : HasDerivAt (fun u ↦ √(w2 y * (2 * Δ₁ - u)) + √(2 * Δ₂ - y))
      (-w2 y / (2 * √(w2 y * (2 * Δ₁ - x)))) x :=
    (hd_inner.sqrt hprod_pos.ne').add_const √(2 * Δ₂ - y)
  have hd_G : HasDerivAt (fun u ↦ auxG u y Δ₁ Δ₂)
      ((2 : ℕ) * (√(w2 y * (2 * Δ₁ - x)) + √(2 * Δ₂ - y)) ^ (2 - 1) *
        (-w2 y / (2 * √(w2 y * (2 * Δ₁ - x))))) x := by
    simp only [auxG_def]
    exact hd_sqrt.pow 2
  have hd_H : HasDerivAt (fun u ↦ auxH u y Δ₁ Δ₂)
      (2⁻¹ * (w2 x / (w2 x - 1) * (w2 y - 1) + 1 +
        (2 : ℕ) * (√(w2 y * (2 * Δ₁ - x)) + √(2 * Δ₂ - y)) ^ (2 - 1) *
          (-w2 y / (2 * √(w2 y * (2 * Δ₁ - x)))))) x := by
    simp only [auxH_def]
    exact (hd_F.add hd_G).const_mul (2⁻¹ : ℝ)
  convert hd_H using 1
  set A : ℝ := √(w2 y)
  set B : ℝ := √(2 * Δ₁ - x)
  set C : ℝ := √(2 * Δ₂ - y)
  have hA_ne : A ≠ 0 := (Real.sqrt_pos.mpr hw2y_pos).ne'
  have hB_ne : B ≠ 0 := (Real.sqrt_pos.mpr hdx).ne'
  have hA_sq : w2 y = A ^ 2 := (Real.sq_sqrt hw2y_pos.le).symm
  have hAB : √(w2 y * (2 * Δ₁ - x)) = A * B := Real.sqrt_mul hw2y_pos.le (2 * Δ₁ - x)
  have hAC : √(w2 y * (2 * Δ₂ - y)) = A * C := Real.sqrt_mul hw2y_pos.le (2 * Δ₂ - y)
  rw [hAB, hAC, hA_sq]
  push_cast
  field_simp [hw2x.ne', hA_ne, hB_ne]
  ring

/-- `deriv` form of `hasDerivAt_auxH_left` on $\mathrm{int}(\Omega(\Delta_1, \Delta_2))$. -/
theorem deriv_auxH_left {x y Δ₁ Δ₂ : ℝ} (hxy : (x, y) ∈ intOmegaDomain Δ₁ Δ₂) :
    deriv (fun u ↦ auxH u y Δ₁ Δ₂) x =
      2⁻¹ * ((w2 y - 1) / (w2 x - 1) - √(w2 y * (2 * Δ₂ - y)) / √(2 * Δ₁ - x)) :=
  (hasDerivAt_auxH_left hxy).deriv

/-- Partial derivative of $H(x, y; \Delta_1, \Delta_2)$ with respect to $y$ at any interior point
$(x, y) \in \mathrm{int}(\Omega(\Delta_1, \Delta_2))$ (`appendix/MaxH.tex:52-59`). -/
theorem hasDerivAt_auxH_right {x y Δ₁ Δ₂ : ℝ} (hxy : (x, y) ∈ intOmegaDomain Δ₁ Δ₂) :
    HasDerivAt (fun v ↦ auxH x v Δ₁ Δ₂)
      (2⁻¹ * (w2 y / (w2 y - 1) * (w2 x - 1 + (2 * Δ₁ - x)) -
        √(2 * Δ₁ - x) / √(w2 y * (2 * Δ₂ - y)) * (w2 y / (w2 y - 1)) *
          (w2 y - 1 - (2 * Δ₂ - y)))) y := by
  rcases mem_intOmegaDomain_iff.mp hxy with ⟨⟨_hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hdx : 0 < 2 * Δ₁ - x := sub_pos.mpr hx1
  have hdy : 0 < 2 * Δ₂ - y := sub_pos.mpr hy1
  have hw2y : 0 < w2 y - 1 := w2_sub_one_pos hy0
  have hw2y_pos : 0 < w2 y := w2_pos hy0.le
  have hprod_pos : 0 < w2 y * (2 * Δ₁ - x) := mul_pos hw2y_pos hdx
  have hd_F : HasDerivAt (fun v ↦ auxF x v) ((w2 x - 1) * (w2 y / (w2 y - 1)) + 1) y := by
    simp only [auxF_def]
    have hd_w2 : HasDerivAt (fun v ↦ (w2 x - 1) * (w2 v - 1))
        ((w2 x - 1) * (w2 y / (w2 y - 1))) y :=
      ((hasDerivAt_w2 hy0).sub_const 1).const_mul (w2 x - 1)
    exact (hd_w2.add_const x).add (hasDerivAt_id y)
  have hd_inner1 : HasDerivAt (fun v ↦ w2 v * (2 * Δ₁ - x))
      (w2 y / (w2 y - 1) * (2 * Δ₁ - x)) y :=
    (hasDerivAt_w2 hy0).mul_const (2 * Δ₁ - x)
  have hd_sqrt1 : HasDerivAt (fun v ↦ √(w2 v * (2 * Δ₁ - x)))
      ((w2 y / (w2 y - 1) * (2 * Δ₁ - x)) / (2 * √(w2 y * (2 * Δ₁ - x)))) y :=
    hd_inner1.sqrt hprod_pos.ne'
  have hd_inner2 : HasDerivAt (fun v ↦ 2 * Δ₂ - v) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (2 * Δ₂)
  have hd_sqrt2 : HasDerivAt (fun v ↦ √(2 * Δ₂ - v)) (-1 / (2 * √(2 * Δ₂ - y))) y :=
    hd_inner2.sqrt hdy.ne'
  have hd_G : HasDerivAt (fun v ↦ auxG x v Δ₁ Δ₂)
      ((2 : ℕ) * (√(w2 y * (2 * Δ₁ - x)) + √(2 * Δ₂ - y)) ^ (2 - 1) *
        ((w2 y / (w2 y - 1) * (2 * Δ₁ - x)) / (2 * √(w2 y * (2 * Δ₁ - x))) +
          -1 / (2 * √(2 * Δ₂ - y)))) y := by
    simp only [auxG_def]
    exact (hd_sqrt1.add hd_sqrt2).pow 2
  have hd_H : HasDerivAt (fun v ↦ auxH x v Δ₁ Δ₂)
      (2⁻¹ * ((w2 x - 1) * (w2 y / (w2 y - 1)) + 1 +
        (2 : ℕ) * (√(w2 y * (2 * Δ₁ - x)) + √(2 * Δ₂ - y)) ^ (2 - 1) *
          ((w2 y / (w2 y - 1) * (2 * Δ₁ - x)) / (2 * √(w2 y * (2 * Δ₁ - x))) +
            -1 / (2 * √(2 * Δ₂ - y))))) y := by
    simp only [auxH_def]
    exact (hd_F.add hd_G).const_mul (2⁻¹ : ℝ)
  convert hd_H using 1
  set A : ℝ := √(w2 y)
  set B : ℝ := √(2 * Δ₁ - x)
  set C : ℝ := √(2 * Δ₂ - y)
  set D : ℝ := w2 y - 1
  have hA_ne : A ≠ 0 := (Real.sqrt_pos.mpr hw2y_pos).ne'
  have hB_ne : B ≠ 0 := (Real.sqrt_pos.mpr hdx).ne'
  have hC_ne : C ≠ 0 := (Real.sqrt_pos.mpr hdy).ne'
  have hD_ne : D ≠ 0 := hw2y.ne'
  have hA_sq : w2 y = A ^ 2 := (Real.sq_sqrt hw2y_pos.le).symm
  have hB_sq : 2 * Δ₁ - x = B ^ 2 := (Real.sq_sqrt hdx.le).symm
  have hC_sq : 2 * Δ₂ - y = C ^ 2 := (Real.sq_sqrt hdy.le).symm
  have hAB : √(w2 y * (2 * Δ₁ - x)) = A * B := Real.sqrt_mul hw2y_pos.le (2 * Δ₁ - x)
  have hAC : √(w2 y * (2 * Δ₂ - y)) = A * C := Real.sqrt_mul hw2y_pos.le (2 * Δ₂ - y)
  change 2⁻¹ * (w2 y / D * (w2 x - 1 + (2 * Δ₁ - x)) -
        B / √(w2 y * (2 * Δ₂ - y)) * (w2 y / D) * (D - (2 * Δ₂ - y))) =
      2⁻¹ * ((w2 x - 1) * (w2 y / D) + 1 +
        (2 : ℕ) * (√(w2 y * (2 * Δ₁ - x)) + C) ^ (2 - 1) *
          ((w2 y / D * (2 * Δ₁ - x)) / (2 * √(w2 y * (2 * Δ₁ - x))) + -1 / (2 * C)))
  rw [hAB, hAC, hA_sq, hB_sq, hC_sq]
  push_cast
  field_simp [hA_ne, hB_ne, hC_ne, hD_ne]
  ring

/-- `deriv` form of `hasDerivAt_auxH_right` on $\mathrm{int}(\Omega(\Delta_1, \Delta_2))$. -/
theorem deriv_auxH_right {x y Δ₁ Δ₂ : ℝ} (hxy : (x, y) ∈ intOmegaDomain Δ₁ Δ₂) :
    deriv (fun v ↦ auxH x v Δ₁ Δ₂) y =
      2⁻¹ * (w2 y / (w2 y - 1) * (w2 x - 1 + (2 * Δ₁ - x)) -
        √(2 * Δ₁ - x) / √(w2 y * (2 * Δ₂ - y)) * (w2 y / (w2 y - 1)) *
          (w2 y - 1 - (2 * Δ₂ - y))) :=
  (hasDerivAt_auxH_right hxy).deriv

/-- **Lemma C.2 (`\label{lem_MaxHNotOnInternal}`, `appendix/MaxH.tex:14-78`)**:
$H(x, y; \Delta_1, \Delta_2)$ has no critical point in
$\mathrm{int}(\Omega(\Delta_1, \Delta_2)) = (0, 2\Delta_1) \times (0, 2\Delta_2)$. -/
theorem not_criticalPoint_auxH_intOmegaDomain {x y Δ₁ Δ₂ : ℝ}
    (hxy : (x, y) ∈ intOmegaDomain Δ₁ Δ₂) :
    ¬ (deriv (fun u ↦ auxH u y Δ₁ Δ₂) x = 0 ∧ deriv (fun v ↦ auxH x v Δ₁ Δ₂) y = 0) := by
  rintro ⟨hdx_eq, hdy_eq⟩
  rw [deriv_auxH_left hxy] at hdx_eq
  rw [deriv_auxH_right hxy] at hdy_eq
  rcases mem_intOmegaDomain_iff.mp hxy with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  set Dx : ℝ := w2 x - 1
  set Dy : ℝ := w2 y - 1
  set B : ℝ := √(2 * Δ₁ - x)
  set P : ℝ := √(w2 y * (2 * Δ₂ - y))
  set Cy : ℝ := 2 * Δ₂ - y
  have hDx : 0 < Dx := w2_sub_one_pos hx0
  have hDy : 0 < Dy := w2_sub_one_pos hy0
  have hcx : 0 < 2 * Δ₁ - x := sub_pos.mpr hx1
  have hCy : 0 < Cy := sub_pos.mpr hy1
  have hWy : 0 < w2 y := w2_pos hy0.le
  have hB : 0 < B := Real.sqrt_pos.mpr hcx
  have hP : 0 < P := Real.sqrt_pos.mpr (mul_pos hWy hCy)
  have hB_sq : B ^ 2 = 2 * Δ₁ - x := Real.sq_sqrt hcx.le
  have heq1 : Dy / Dx = P / B := by linarith
  have hmul1 : B * Dy = P * Dx := by
    have h := (div_eq_div_iff hDx.ne' hB.ne').mp heq1
    linarith
  have hw_ratio : 0 < w2 y / Dy := div_pos hWy hDy
  have heq2_raw : (w2 y / Dy) * ((Dx + B ^ 2) - B / P * (Dy - Cy)) = 0 := by
    rw [← hB_sq] at hdy_eq
    linarith
  have heq2 : Dx + B ^ 2 = B / P * (Dy - Cy) := by
    rcases mul_eq_zero.mp heq2_raw with h0 | h0
    · exact absurd h0 hw_ratio.ne'
    · linarith
  have hmul2 : P * (Dx + B ^ 2) = B * (Dy - Cy) := by
    rw [heq2]
    field_simp [hP.ne']
  have hpos1 : 0 < P * B ^ 2 := mul_pos hP (sq_pos_of_pos hB)
  have hpos2 : 0 < B * Cy := mul_pos hB hCy
  linarith

/-- Consequence of Lemma C.2 (`appendix/MaxH.tex:118-121`):
$H(x, y; \Delta_1, \Delta_2)$ cannot attain a local maximum at any interior point
$(x, y) \in \mathrm{int}(\Omega(\Delta_1, \Delta_2))$. -/
theorem not_isLocalMax_auxH_intOmegaDomain {x y Δ₁ Δ₂ : ℝ}
    (hxy : (x, y) ∈ intOmegaDomain Δ₁ Δ₂) :
    ¬ IsLocalMax (fun p : ℝ × ℝ ↦ auxH p.1 p.2 Δ₁ Δ₂) (x, y) := by
  intro hmax
  have hmax_x : IsLocalMax (fun u : ℝ ↦ auxH u y Δ₁ Δ₂) x :=
    (Continuous.prodMk_left y).continuousAt.eventually hmax
  have hmax_y : IsLocalMax (fun v : ℝ ↦ auxH x v Δ₁ Δ₂) y :=
    (Continuous.prodMk_right x).continuousAt.eventually hmax
  exact not_criticalPoint_auxH_intOmegaDomain hxy
    ⟨hmax_x.deriv_eq_zero, hmax_y.deriv_eq_zero⟩

/-! ### 3. Boundary analysis and Lemma C.1 -/

/-- The domain $\Omega(\Delta_1, \Delta_2) = [0, 2\Delta_1] \times [0, 2\Delta_2]$ is compact. -/
theorem isCompact_omegaDomain (Δ₁ Δ₂ : ℝ) : IsCompact (omegaDomain Δ₁ Δ₂) := by
  rw [omegaDomain_def]
  exact isCompact_Icc.prod isCompact_Icc

/-- For $\Delta_1, \Delta_2 \ge 0$, the corner $(2\Delta_1, 2\Delta_2)$ belongs to
$\Omega(\Delta_1, \Delta_2)$. -/
theorem corner_mem_omegaDomain {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) :
    (2 * Δ₁, 2 * Δ₂) ∈ omegaDomain Δ₁ Δ₂ :=
  mem_omegaDomain_iff.mpr ⟨⟨by positivity, le_rfl⟩, ⟨by positivity, le_rfl⟩⟩

/-- Continuity of $(x, y) \mapsto H(x, y; \Delta_1, \Delta_2)$ on $\Omega(\Delta_1, \Delta_2)$
(`appendix/MaxH.tex:113`). -/
theorem continuousOn_auxH (Δ₁ Δ₂ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ auxH p.1 p.2 Δ₁ Δ₂) (omegaDomain Δ₁ Δ₂) := by
  simp only [auxH_def, auxF_def, auxG_def]
  have hw2_fst : ContinuousOn (fun p : ℝ × ℝ ↦ w2 p.1) (omegaDomain Δ₁ Δ₂) :=
    continuousOn_w2.comp continuous_fst.continuousOn fun p hp ↦ (mem_omegaDomain_iff.mp hp).1.1
  have hw2_snd : ContinuousOn (fun p : ℝ × ℝ ↦ w2 p.2) (omegaDomain Δ₁ Δ₂) :=
    continuousOn_w2.comp continuous_snd.continuousOn fun p hp ↦ (mem_omegaDomain_iff.mp hp).2.1
  have hF : ContinuousOn (fun p : ℝ × ℝ ↦ (w2 p.1 - 1) * (w2 p.2 - 1) + p.1 + p.2)
      (omegaDomain Δ₁ Δ₂) :=
    (((hw2_fst.sub continuousOn_const).mul (hw2_snd.sub continuousOn_const)).add
      continuous_fst.continuousOn).add continuous_snd.continuousOn
  have hsqrt1 : ContinuousOn (fun p : ℝ × ℝ ↦ √(w2 p.2 * (2 * Δ₁ - p.1))) (omegaDomain Δ₁ Δ₂) :=
    (hw2_snd.mul (continuousOn_const.sub continuous_fst.continuousOn)).sqrt
  have hsqrt2 : ContinuousOn (fun p : ℝ × ℝ ↦ √(2 * Δ₂ - p.2)) (omegaDomain Δ₁ Δ₂) :=
    (continuousOn_const.sub continuous_snd.continuousOn).sqrt
  have hG : ContinuousOn (fun p : ℝ × ℝ ↦ (√(w2 p.2 * (2 * Δ₁ - p.1)) + √(2 * Δ₂ - p.2)) ^ 2)
      (omegaDomain Δ₁ Δ₂) :=
    (hsqrt1.add hsqrt2).pow 2
  exact (hF.add hG).const_mul 2⁻¹

/-- Left-boundary exclusion along $\partial\Omega_L = \{0\} \times (0, 2\Delta_2)$
(`appendix/MaxH.tex:139-158`): for every $y \in (0, 2\Delta_2)$, there exists
$x_0 \in (0, 2\Delta_1)$ such that $H(0, y; \Delta_1, \Delta_2) < H(x_0, y; \Delta_1, \Delta_2)$. -/
theorem exists_auxH_zero_left_lt {y Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hy : y ∈ Ioo 0 (2 * Δ₂)) :
    ∃ x₀ ∈ Ioo 0 (2 * Δ₁), auxH 0 y Δ₁ Δ₂ < auxH x₀ y Δ₁ Δ₂ := by
  have hy0 : 0 < y := hy.1
  have hy1 : y < 2 * Δ₂ := hy.2
  have hw2y : 0 < w2 y - 1 := w2_sub_one_pos hy0
  have hdy : 0 < 2 * Δ₂ - y := sub_pos.mpr hy1
  have hP : 0 < √(w2 y * (2 * Δ₂ - y)) := Real.sqrt_pos.mpr (mul_pos (w2_pos hy0.le) hdy)
  set C : ℝ := (w2 y - 1) * √Δ₁ / √(w2 y * (2 * Δ₂ - y))
  have hC_pos : 0 < C := div_pos (mul_pos hw2y (Real.sqrt_pos.mpr hΔ₁)) hP
  set c : ℝ := C / 2
  have hc_pos : 0 < c := half_pos hC_pos
  have h1c_gt : 1 < 1 + c := by linarith
  have hkl_gt : 1 < klAuxFun (1 + c) := by
    calc (1 : ℝ) = klAuxFun 1 := klAuxFun_one.symm
      _ < klAuxFun (1 + c) := strictMonoOn_klAuxFun_Ici le_rfl h1c_gt.le h1c_gt
  set t₁ : ℝ := klAuxFun (1 + c) - 1
  have ht₁_pos : 0 < t₁ := sub_pos.mpr hkl_gt
  have hw2_t₁ : w2 t₁ = 1 + c := w2_klAuxFun_sub_one h1c_gt.le
  set x₀ : ℝ := min (Δ₁ / 2) t₁
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hΔ₁) ht₁_pos
  have hx₀_lt_Δ₁ : x₀ < Δ₁ := (min_le_left _ _).trans_lt (half_lt_self hΔ₁)
  have hx₀_lt : x₀ < 2 * Δ₁ := by linarith
  have hx₀_le_t₁ : x₀ ≤ t₁ := min_le_right _ _
  refine ⟨x₀, ⟨hx₀_pos, hx₀_lt⟩, ?_⟩
  have hcont : ContinuousOn (fun u ↦ auxH u y Δ₁ Δ₂) (Icc 0 x₀) := by
    have hmap : MapsTo (fun u : ℝ ↦ (u, y)) (Icc 0 x₀) (omegaDomain Δ₁ Δ₂) :=
      fun u hu ↦ mem_omegaDomain_iff.mpr ⟨⟨hu.1, hu.2.trans hx₀_lt.le⟩, ⟨hy0.le, hy1.le⟩⟩
    exact (continuousOn_auxH Δ₁ Δ₂).comp (Continuous.prodMk_left y).continuousOn hmap
  have hmono : StrictMonoOn (fun u ↦ auxH u y Δ₁ Δ₂) (Icc 0 x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀) hcont fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu_mem : (u, y) ∈ intOmegaDomain Δ₁ Δ₂ :=
      mem_intOmegaDomain_iff.mpr ⟨⟨hu.1, hu.2.trans hx₀_lt⟩, hy⟩
    rw [deriv_auxH_left hu_mem]
    have hw2u_pos : 0 < w2 u - 1 := w2_sub_one_pos hu.1
    have hw2u_le : w2 u - 1 ≤ c := by
      have hle : w2 u ≤ w2 t₁ :=
        monotoneOn_w2 hu.1.le ht₁_pos.le (hu.2.le.trans hx₀_le_t₁)
      linarith [hw2_t₁]
    have hw2u_lt_C : w2 u - 1 < C := by
      dsimp [c] at hw2u_le
      linarith
    have hsqrt_le : √Δ₁ ≤ √(2 * Δ₁ - u) :=
      Real.sqrt_le_sqrt (by linarith [hu.2, hx₀_lt_Δ₁])
    have hsqrt_pos : 0 < √(2 * Δ₁ - u) :=
      Real.sqrt_pos.mpr (by linarith [hu.2, hx₀_lt])
    have hC_le : C ≤ (w2 y - 1) * √(2 * Δ₁ - u) / √(w2 y * (2 * Δ₂ - y)) := by
      dsimp [C]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_le hw2y.le) hP.le
    have hlt_frac : √(w2 y * (2 * Δ₂ - y)) / √(2 * Δ₁ - u) < (w2 y - 1) / (w2 u - 1) := by
      rw [div_lt_div_iff₀ hsqrt_pos hw2u_pos]
      have h1 : w2 u - 1 < (w2 y - 1) * √(2 * Δ₁ - u) / √(w2 y * (2 * Δ₂ - y)) :=
        hw2u_lt_C.trans_le hC_le
      have h2 := (lt_div_iff₀ hP).mp h1
      linarith
    linarith
  exact hmono ⟨le_rfl, hx₀_pos.le⟩ ⟨hx₀_pos.le, le_rfl⟩ hx₀_pos

/-- Upper-boundary derivative along $y = 2\Delta_2$ (`appendix/MaxH.tex:169-175`): for
$x \in (0, 2\Delta_1]$ and $\Delta_2 \ge 0$,
$\frac{d}{dx} H(x, 2\Delta_2; \Delta_1, \Delta_2) =
\frac{1}{2} \frac{w_2(2\Delta_2) - 1}{w_2(x) - 1}$. -/
theorem hasDerivAt_auxH_two_mul_right {x Δ₁ Δ₂ : ℝ}
    (hΔ₂ : 0 ≤ Δ₂) (hx0 : 0 < x) (hx1 : x < 2 * Δ₁) :
    HasDerivAt (fun u ↦ auxH u (2 * Δ₂) Δ₁ Δ₂)
      (2⁻¹ * ((w2 (2 * Δ₂) - 1) / (w2 x - 1))) x := by
  let g : ℝ → ℝ := fun u ↦
    2⁻¹ * ((w2 u - 1) * (w2 (2 * Δ₂) - 1) + u + w2 (2 * Δ₂) * (2 * Δ₁ - u) + 2 * Δ₂)
  have hev : g =ᶠ[𝓝 x] fun u ↦ auxH u (2 * Δ₂) Δ₁ Δ₂ := by
    filter_upwards [Iio_mem_nhds hx1] with u hu
    exact (auxH_two_mul_right hΔ₂ (le_of_lt hu)).symm
  have hd_w2 : HasDerivAt (fun u ↦ (w2 u - 1) * (w2 (2 * Δ₂) - 1))
      (w2 x / (w2 x - 1) * (w2 (2 * Δ₂) - 1)) x :=
    ((hasDerivAt_w2 hx0).sub_const 1).mul_const (w2 (2 * Δ₂) - 1)
  have hd_lin : HasDerivAt (fun u ↦ w2 (2 * Δ₂) * (2 * Δ₁ - u)) (-w2 (2 * Δ₂)) x := by
    have hsub : HasDerivAt (fun u ↦ 2 * Δ₁ - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (2 * Δ₁)
    convert hsub.const_mul (w2 (2 * Δ₂)) using 1
    ring
  have hd_g : HasDerivAt g
      (2⁻¹ * (w2 x / (w2 x - 1) * (w2 (2 * Δ₂) - 1) + 1 + -w2 (2 * Δ₂))) x :=
    (((hd_w2.add (hasDerivAt_id x)).add hd_lin).add_const (2 * Δ₂)).const_mul 2⁻¹
  refine (hd_g.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hw2x : w2 x - 1 ≠ 0 := (w2_sub_one_pos hx0).ne'
  field_simp [hw2x]
  ring

/-- Strict monotonicity of $x \mapsto H(x, 2\Delta_2; \Delta_1, \Delta_2)$ on $[0, 2\Delta_1]$
for $\Delta_2 > 0$ (`appendix/MaxH.tex:168-177`). -/
theorem strictMonoOn_auxH_two_mul_right {Δ₁ Δ₂ : ℝ} (hΔ₂ : 0 < Δ₂) :
    StrictMonoOn (fun u ↦ auxH u (2 * Δ₂) Δ₁ Δ₂) (Icc 0 (2 * Δ₁)) := by
  have hcont : ContinuousOn (fun u ↦ auxH u (2 * Δ₂) Δ₁ Δ₂) (Icc 0 (2 * Δ₁)) := by
    have hmap : MapsTo (fun u : ℝ ↦ (u, 2 * Δ₂)) (Icc 0 (2 * Δ₁)) (omegaDomain Δ₁ Δ₂) :=
      fun u hu ↦ mem_omegaDomain_iff.mpr ⟨hu, ⟨by positivity, le_rfl⟩⟩
    exact (continuousOn_auxH Δ₁ Δ₂).comp (Continuous.prodMk_left (2 * Δ₂)).continuousOn hmap
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (2 * Δ₁)) hcont fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_auxH_two_mul_right hΔ₂.le hu.1 hu.2).deriv]
  have h1 : 0 < w2 (2 * Δ₂) - 1 := w2_sub_one_pos (by positivity)
  have h2 : 0 < w2 u - 1 := w2_sub_one_pos hu.1
  positivity

/-- Upper-boundary exclusion along $\partial\Omega_U = [0, 2\Delta_1) \times \{2\Delta_2\}$
(`appendix/MaxH.tex:176-177`): for $x \in [0, 2\Delta_1)$,
$H(x, 2\Delta_2; \Delta_1, \Delta_2) < H(2\Delta_1, 2\Delta_2; \Delta_1, \Delta_2)$. -/
theorem auxH_two_mul_right_lt_corner {x Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hx : x ∈ Ico 0 (2 * Δ₁)) :
    auxH x (2 * Δ₂) Δ₁ Δ₂ < auxH (2 * Δ₁) (2 * Δ₂) Δ₁ Δ₂ :=
  strictMonoOn_auxH_two_mul_right hΔ₂ ⟨hx.1, hx.2.le⟩ ⟨by positivity, le_rfl⟩ hx.2

/-- Strict monotonicity of $y \mapsto H(2\Delta_1, y; \Delta_1, \Delta_2)$ on $[0, 2\Delta_2]$
for $\Delta_1 > 0$ (`appendix/MaxH.tex:179-191`). -/
theorem strictMonoOn_auxH_two_mul_left {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) :
    StrictMonoOn (fun v ↦ auxH (2 * Δ₁) v Δ₁ Δ₂) (Icc 0 (2 * Δ₂)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  dsimp only
  rw [auxH_two_mul_left hy₁.2, auxH_two_mul_left hy₂.2]
  have hw2_Δ₁ : 0 < w2 (2 * Δ₁) - 1 := w2_sub_one_pos (by positivity)
  have hw2_lt : w2 y₁ < w2 y₂ := strictMonoOn_w2 hy₁.1 hy₂.1 hlt
  have hmul : (w2 (2 * Δ₁) - 1) * (w2 y₁ - 1) < (w2 (2 * Δ₁) - 1) * (w2 y₂ - 1) :=
    mul_lt_mul_of_pos_left (by linarith) hw2_Δ₁
  linarith

/-- Right-boundary exclusion along $\partial\Omega_R = \{2\Delta_1\} \times [0, 2\Delta_2)$
(`appendix/MaxH.tex:188-191`): for $y \in [0, 2\Delta_2)$,
$H(2\Delta_1, y; \Delta_1, \Delta_2) < H(2\Delta_1, 2\Delta_2; \Delta_1, \Delta_2)$. -/
theorem auxH_two_mul_left_lt_corner {y Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hy : y ∈ Ico 0 (2 * Δ₂)) :
    auxH (2 * Δ₁) y Δ₁ Δ₂ < auxH (2 * Δ₁) (2 * Δ₂) Δ₁ Δ₂ :=
  strictMonoOn_auxH_two_mul_left hΔ₁ ⟨hy.1, hy.2.le⟩ ⟨by positivity, le_rfl⟩ hy.2

/-- Uniqueness of any global maximizer of $H$ on $\Omega(\Delta_1, \Delta_2)$
(`appendix/MaxH.tex:113-222`): any point $p \in \Omega(\Delta_1, \Delta_2)$ at which
$H(\cdot, \cdot; \Delta_1, \Delta_2)$ attains a maximum on $\Omega(\Delta_1, \Delta_2)$ must be
$(2\Delta_1, 2\Delta_2)$. -/
theorem eq_corner_of_isMaxOn_auxH_omegaDomain {p : ℝ × ℝ} {Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hp : p ∈ omegaDomain Δ₁ Δ₂)
    (hmax : IsMaxOn (fun q : ℝ × ℝ ↦ auxH q.1 q.2 Δ₁ Δ₂) (omegaDomain Δ₁ Δ₂) p) :
    p = (2 * Δ₁, 2 * Δ₂) := by
  rcases p with ⟨x, y⟩
  have hx_mem : x ∈ Icc 0 (2 * Δ₁) := (mem_omegaDomain_iff.mp hp).1
  have hy_mem : y ∈ Icc 0 (2 * Δ₂) := (mem_omegaDomain_iff.mp hp).2
  have hle_corner : auxH (2 * Δ₁) (2 * Δ₂) Δ₁ Δ₂ ≤ auxH x y Δ₁ Δ₂ :=
    hmax (corner_mem_omegaDomain hΔ₁.le hΔ₂.le)
  rcases eq_or_lt_of_le hy_mem.1 with hy0 | hy_pos
  · subst hy0
    exact absurd (auxH_zero_right_lt_corner hΔ₁ hΔ₂ hx_mem) (not_lt_of_ge hle_corner)
  · rcases eq_or_lt_of_le hy_mem.2 with rfl | hy_lt
    · rcases eq_or_lt_of_le hx_mem.2 with rfl | hx_lt
      · rfl
      · exact absurd (auxH_two_mul_right_lt_corner hΔ₁ hΔ₂ ⟨hx_mem.1, hx_lt⟩)
          (not_lt_of_ge hle_corner)
    · rcases eq_or_lt_of_le hx_mem.1 with hx0 | hx_pos
      · subst hx0
        obtain ⟨x₀, hx₀, hlt⟩ := exists_auxH_zero_left_lt hΔ₁ ⟨hy_pos, hy_lt⟩
        have hx₀_mem : (x₀, y) ∈ omegaDomain Δ₁ Δ₂ :=
          mem_omegaDomain_iff.mpr ⟨⟨hx₀.1.le, hx₀.2.le⟩, hy_mem⟩
        exact absurd hlt (not_lt_of_ge (hmax hx₀_mem))
      · rcases eq_or_lt_of_le hx_mem.2 with rfl | hx_lt
        · exact absurd (auxH_two_mul_left_lt_corner hΔ₁ hΔ₂ ⟨hy_mem.1, hy_lt⟩)
            (not_lt_of_ge hle_corner)
        · have hint : (x, y) ∈ intOmegaDomain Δ₁ Δ₂ :=
            mem_intOmegaDomain_iff.mpr ⟨⟨hx_pos, hx_lt⟩, ⟨hy_pos, hy_lt⟩⟩
          have hnhds : omegaDomain Δ₁ Δ₂ ∈ 𝓝 (x, y) := by
            rw [← mem_interior_iff_mem_nhds, interior_omegaDomain]
            exact hint
          exact absurd (hmax.isLocalMax hnhds) (not_isLocalMax_auxH_intOmegaDomain hint)

/-- **Lemma C.1 inequality (`\label{lem_MaxH}`, `appendix/MaxH.tex:3-7`)**:
for all $\Delta_1, \Delta_2 > 0$ and $(x, y) \in \Omega(\Delta_1, \Delta_2)$,
$H(x, y; \Delta_1, \Delta_2) \le \frac{1}{2} F(2\Delta_1, 2\Delta_2)$. -/
theorem auxH_le_half_auxF {x y Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hxy : (x, y) ∈ omegaDomain Δ₁ Δ₂) :
    auxH x y Δ₁ Δ₂ ≤ 2⁻¹ * auxF (2 * Δ₁) (2 * Δ₂) := by
  obtain ⟨p, hp_mem, hp_max⟩ :=
    (isCompact_omegaDomain Δ₁ Δ₂).exists_isMaxOn
      ⟨(2 * Δ₁, 2 * Δ₂), corner_mem_omegaDomain hΔ₁.le hΔ₂.le⟩ (continuousOn_auxH Δ₁ Δ₂)
  have hp_eq : p = (2 * Δ₁, 2 * Δ₂) :=
    eq_corner_of_isMaxOn_auxH_omegaDomain hΔ₁ hΔ₂ hp_mem hp_max
  subst hp_eq
  simpa [auxH_corner] using hp_max hxy

/-- **Lemma C.1 equality characterization (`\label{lem_MaxH}`, `appendix/MaxH.tex:8`)**:
for all $\Delta_1, \Delta_2 > 0$ and $(x, y) \in \Omega(\Delta_1, \Delta_2)$,
$H(x, y; \Delta_1, \Delta_2) = \frac{1}{2} F(2\Delta_1, 2\Delta_2)$ if and only if
$x = 2\Delta_1$ and $y = 2\Delta_2$. -/
theorem auxH_eq_half_auxF_iff {x y Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hxy : (x, y) ∈ omegaDomain Δ₁ Δ₂) :
    auxH x y Δ₁ Δ₂ = 2⁻¹ * auxF (2 * Δ₁) (2 * Δ₂) ↔ x = 2 * Δ₁ ∧ y = 2 * Δ₂ := by
  constructor
  · intro heq
    have hmax : IsMaxOn (fun q : ℝ × ℝ ↦ auxH q.1 q.2 Δ₁ Δ₂) (omegaDomain Δ₁ Δ₂) (x, y) := by
      intro q hq
      exact (auxH_le_half_auxF hΔ₁ hΔ₂ hq).trans_eq heq.symm
    have hpair := eq_corner_of_isMaxOn_auxH_omegaDomain hΔ₁ hΔ₂ hxy hmax
    exact Prod.mk.injEq x y (2 * Δ₁) (2 * Δ₂) ▸ hpair
  · rintro ⟨rfl, rfl⟩
    exact auxH_corner Δ₁ Δ₂

/-- Strict inequality form of Lemma C.1 (`\label{lem_MaxH}`, `appendix/MaxH.tex:3-8`):
for $\Delta_1, \Delta_2 > 0$ and $(x, y) \in \Omega(\Delta_1, \Delta_2)$ with
$(x, y) \ne (2\Delta_1, 2\Delta_2)$,
$H(x, y; \Delta_1, \Delta_2) < \frac{1}{2} F(2\Delta_1, 2\Delta_2)$. -/
theorem auxH_lt_half_auxF {x y Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hxy : (x, y) ∈ omegaDomain Δ₁ Δ₂)
    (hne : (x, y) ≠ (2 * Δ₁, 2 * Δ₂)) :
    auxH x y Δ₁ Δ₂ < 2⁻¹ * auxF (2 * Δ₁) (2 * Δ₂) := by
  refine lt_of_le_of_ne (auxH_le_half_auxF hΔ₁ hΔ₂ hxy) ?_
  rw [ne_eq, auxH_eq_half_auxF_iff hΔ₁ hΔ₂ hxy]
  rintro ⟨rfl, rfl⟩
  exact hne rfl

/-! ### 4. Normalized bivariate objective $\bar{H}$ on $[0, 2]^2$ (Appendix G) -/

/-- The normalized bivariate function
$\bar{H}(\bar{x}, \bar{y}; \Delta_1, \Delta_2) =
\frac{H(\bar{x}\Delta_1, \bar{y}\Delta_2; \Delta_1, \Delta_2)}{F(2\Delta_1, 2\Delta_2)}$
on $[0, 2]^2$ from Appendix G (`appendix/HExperiment.tex:7-12`). -/
def normalizedAuxH (xBar yBar Δ₁ Δ₂ : ℝ) : ℝ :=
  auxH (xBar * Δ₁) (yBar * Δ₂) Δ₁ Δ₂ / auxF (2 * Δ₁) (2 * Δ₂)

/-- Definitional unfolding of `normalizedAuxH`. -/
theorem normalizedAuxH_def (xBar yBar Δ₁ Δ₂ : ℝ) :
    normalizedAuxH xBar yBar Δ₁ Δ₂ =
      auxH (xBar * Δ₁) (yBar * Δ₂) Δ₁ Δ₂ / auxF (2 * Δ₁) (2 * Δ₂) := by rfl

/-- Rescaling identity from Appendix G (`appendix/HExperiment.tex:13-18`): for
$\Delta_1, \Delta_2 > 0$,
$H(x, y; \Delta_1, \Delta_2) =
\bar{H}(x / \Delta_1, y / \Delta_2; \Delta_1, \Delta_2) \cdot F(2\Delta_1, 2\Delta_2)$. -/
theorem auxH_eq_normalizedAuxH_mul {x y Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    auxH x y Δ₁ Δ₂ = normalizedAuxH (x / Δ₁) (y / Δ₂) Δ₁ Δ₂ * auxF (2 * Δ₁) (2 * Δ₂) := by
  have hF_pos : 0 < auxF (2 * Δ₁) (2 * Δ₂) :=
    auxF_pos_of_pos_left (by positivity) (by positivity)
  rw [normalizedAuxH_def, div_mul_cancel₀ _ hΔ₁.ne', div_mul_cancel₀ _ hΔ₂.ne',
    div_mul_cancel₀ _ hF_pos.ne']

/-- Corner evaluation of $\bar{H}$ at $(\bar{x}, \bar{y}) = (2, 2)$ for $\Delta_1, \Delta_2 > 0$:
$\bar{H}(2, 2; \Delta_1, \Delta_2) = \frac{1}{2}$. -/
@[simp, grind =]
theorem normalizedAuxH_two_two {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    normalizedAuxH 2 2 Δ₁ Δ₂ = 2⁻¹ := by
  have hF_pos : 0 < auxF (2 * Δ₁) (2 * Δ₂) :=
    auxF_pos_of_pos_left (by positivity) (by positivity)
  rw [normalizedAuxH_def, auxH_corner, mul_div_cancel_right₀ _ hF_pos.ne']

/-- Membership mapping from $[0, 2]^2$ to $\Omega(\Delta_1, \Delta_2)$ under
$(\bar{x}, \bar{y}) \mapsto (\bar{x}\Delta_1, \bar{y}\Delta_2)$. -/
theorem mul_mem_omegaDomain_of_mem_Icc_prod {xBar yBar Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂)
    (hxy : (xBar, yBar) ∈ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) :
    (xBar * Δ₁, yBar * Δ₂) ∈ omegaDomain Δ₁ Δ₂ :=
  mem_omegaDomain_iff.mpr
    ⟨⟨mul_nonneg hxy.1.1 hΔ₁, mul_le_mul_of_nonneg_right hxy.1.2 hΔ₁⟩,
      ⟨mul_nonneg hxy.2.1 hΔ₂, mul_le_mul_of_nonneg_right hxy.2.2 hΔ₂⟩⟩

/-- Interior membership mapping from $(0, 2)^2$ to $\mathrm{int}(\Omega(\Delta_1, \Delta_2))$
under $(\bar{x}, \bar{y}) \mapsto (\bar{x}\Delta_1, \bar{y}\Delta_2)$. -/
theorem mul_mem_intOmegaDomain_of_mem_Ioo_prod {xBar yBar Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hxy : (xBar, yBar) ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2) :
    (xBar * Δ₁, yBar * Δ₂) ∈ intOmegaDomain Δ₁ Δ₂ :=
  mem_intOmegaDomain_iff.mpr
    ⟨⟨mul_pos hxy.1.1 hΔ₁, mul_lt_mul_of_pos_right hxy.1.2 hΔ₁⟩,
      ⟨mul_pos hxy.2.1 hΔ₂, mul_lt_mul_of_pos_right hxy.2.2 hΔ₂⟩⟩

/-- Normalized upper bound $\bar{H}(\bar{x}, \bar{y}; \Delta_1, \Delta_2) \le \frac{1}{2}$ on
$[0, 2]^2$ (`appendix/HExperiment.tex:6-28, 63-64`). -/
theorem normalizedAuxH_le_half {xBar yBar Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hxy : (xBar, yBar) ∈ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) :
    normalizedAuxH xBar yBar Δ₁ Δ₂ ≤ 2⁻¹ := by
  have hF_pos : 0 < auxF (2 * Δ₁) (2 * Δ₂) :=
    auxF_pos_of_pos_left (by positivity) (by positivity)
  rw [normalizedAuxH_def, div_le_iff₀ hF_pos]
  exact auxH_le_half_auxF hΔ₁ hΔ₂ (mul_mem_omegaDomain_of_mem_Icc_prod hΔ₁.le hΔ₂.le hxy)

/-- Unique maximizer characterization on $[0, 2]^2$ (`appendix/HExperiment.tex:22-28, 63-64`):
for $(\bar{x}, \bar{y}) \in [0, 2]^2$ and $\Delta_1, \Delta_2 > 0$,
$\bar{H}(\bar{x}, \bar{y}; \Delta_1, \Delta_2) = \frac{1}{2}$ if and only if
$\bar{x} = 2$ and $\bar{y} = 2$. -/
theorem normalizedAuxH_eq_half_iff {xBar yBar Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hxy : (xBar, yBar) ∈ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) :
    normalizedAuxH xBar yBar Δ₁ Δ₂ = 2⁻¹ ↔ xBar = 2 ∧ yBar = 2 := by
  have hF_pos : 0 < auxF (2 * Δ₁) (2 * Δ₂) :=
    auxF_pos_of_pos_left (by positivity) (by positivity)
  rw [normalizedAuxH_def, div_eq_iff hF_pos.ne',
    auxH_eq_half_auxF_iff hΔ₁ hΔ₂ (mul_mem_omegaDomain_of_mem_Icc_prod hΔ₁.le hΔ₂.le hxy),
    mul_eq_mul_right_iff, mul_eq_mul_right_iff]
  simp [hΔ₁.ne', hΔ₂.ne']

/-- Strict upper bound $\bar{H}(\bar{x}, \bar{y}; \Delta_1, \Delta_2) < \frac{1}{2}$ on
$[0, 2]^2 \setminus \{(2, 2)\}$ for $\Delta_1, \Delta_2 > 0$. -/
theorem normalizedAuxH_lt_half {xBar yBar Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hxy : (xBar, yBar) ∈ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2)
    (hne : (xBar, yBar) ≠ (2, 2)) :
    normalizedAuxH xBar yBar Δ₁ Δ₂ < 2⁻¹ := by
  refine lt_of_le_of_ne (normalizedAuxH_le_half hΔ₁ hΔ₂ hxy) ?_
  rw [ne_eq, normalizedAuxH_eq_half_iff hΔ₁ hΔ₂ hxy]
  rintro ⟨rfl, rfl⟩
  exact hne rfl

/-- Partial derivative of $\bar{H}$ with respect to $\bar{x}$ on $(0, 2)^2$. -/
theorem deriv_normalizedAuxH_left {xBar yBar Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hxy : (xBar, yBar) ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2) :
    deriv (fun u ↦ normalizedAuxH u yBar Δ₁ Δ₂) xBar =
      deriv (fun u ↦ auxH u (yBar * Δ₂) Δ₁ Δ₂) (xBar * Δ₁) * Δ₁ / auxF (2 * Δ₁) (2 * Δ₂) := by
  have hint := mul_mem_intOmegaDomain_of_mem_Ioo_prod hΔ₁ hΔ₂ hxy
  have hd_inner : HasDerivAt (fun u : ℝ ↦ u * Δ₁) Δ₁ xBar := by
    simpa using (hasDerivAt_id xBar).mul_const Δ₁
  have hd_comp : HasDerivAt (fun u ↦ auxH (u * Δ₁) (yBar * Δ₂) Δ₁ Δ₂)
      (deriv (fun u ↦ auxH u (yBar * Δ₂) Δ₁ Δ₂) (xBar * Δ₁) * Δ₁) xBar := by
    rw [deriv_auxH_left hint]
    exact (hasDerivAt_auxH_left hint).comp xBar hd_inner
  exact (hd_comp.div_const (auxF (2 * Δ₁) (2 * Δ₂))).deriv

/-- Partial derivative of $\bar{H}$ with respect to $\bar{y}$ on $(0, 2)^2$. -/
theorem deriv_normalizedAuxH_right {xBar yBar Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hxy : (xBar, yBar) ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2) :
    deriv (fun v ↦ normalizedAuxH xBar v Δ₁ Δ₂) yBar =
      deriv (fun v ↦ auxH (xBar * Δ₁) v Δ₁ Δ₂) (yBar * Δ₂) * Δ₂ / auxF (2 * Δ₁) (2 * Δ₂) := by
  have hint := mul_mem_intOmegaDomain_of_mem_Ioo_prod hΔ₁ hΔ₂ hxy
  have hd_inner : HasDerivAt (fun v : ℝ ↦ v * Δ₂) Δ₂ yBar := by
    simpa using (hasDerivAt_id yBar).mul_const Δ₂
  have hd_comp : HasDerivAt (fun v ↦ auxH (xBar * Δ₁) (v * Δ₂) Δ₁ Δ₂)
      (deriv (fun v ↦ auxH (xBar * Δ₁) v Δ₁ Δ₂) (yBar * Δ₂) * Δ₂) yBar := by
    rw [deriv_auxH_right hint]
    exact (hasDerivAt_auxH_right hint).comp yBar hd_inner
  exact (hd_comp.div_const (auxF (2 * Δ₁) (2 * Δ₂))).deriv

/-- Absence of interior critical points of $\bar{H}$ on $(0, 2)^2$
(`appendix/HExperiment.tex:30-38, 63`). -/
theorem not_criticalPoint_normalizedAuxH_Ioo {xBar yBar Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hxy : (xBar, yBar) ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2) :
    ¬ (deriv (fun u ↦ normalizedAuxH u yBar Δ₁ Δ₂) xBar = 0 ∧
        deriv (fun v ↦ normalizedAuxH xBar v Δ₁ Δ₂) yBar = 0) := by
  rintro ⟨hdx, hdy⟩
  have hF_pos : 0 < auxF (2 * Δ₁) (2 * Δ₂) :=
    auxF_pos_of_pos_left (by positivity) (by positivity)
  rw [deriv_normalizedAuxH_left hΔ₁ hΔ₂ hxy, div_eq_zero_iff, mul_eq_zero] at hdx
  rw [deriv_normalizedAuxH_right hΔ₁ hΔ₂ hxy, div_eq_zero_iff, mul_eq_zero] at hdy
  have hdx0 : deriv (fun u ↦ auxH u (yBar * Δ₂) Δ₁ Δ₂) (xBar * Δ₁) = 0 := by
    rcases hdx with (h | h) | h
    · exact h
    · exact absurd h hΔ₁.ne'
    · exact absurd h hF_pos.ne'
  have hdy0 : deriv (fun v ↦ auxH (xBar * Δ₁) v Δ₁ Δ₂) (yBar * Δ₂) = 0 := by
    rcases hdy with (h | h) | h
    · exact h
    · exact absurd h hΔ₂.ne'
    · exact absurd h hF_pos.ne'
  exact not_criticalPoint_auxH_intOmegaDomain
    (mul_mem_intOmegaDomain_of_mem_Ioo_prod hΔ₁ hΔ₂ hxy) ⟨hdx0, hdy0⟩

/-- Absence of interior local maxima of $\bar{H}$ on $(0, 2)^2$
(`appendix/HExperiment.tex:63`). -/
theorem not_isLocalMax_normalizedAuxH_Ioo {xBar yBar Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hxy : (xBar, yBar) ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2) :
    ¬ IsLocalMax (fun p : ℝ × ℝ ↦ normalizedAuxH p.1 p.2 Δ₁ Δ₂) (xBar, yBar) := by
  intro hmax
  have hmax_x : IsLocalMax (fun u : ℝ ↦ normalizedAuxH u yBar Δ₁ Δ₂) xBar :=
    (Continuous.prodMk_left yBar).continuousAt.eventually hmax
  have hmax_y : IsLocalMax (fun v : ℝ ↦ normalizedAuxH xBar v Δ₁ Δ₂) yBar :=
    (Continuous.prodMk_right xBar).continuousAt.eventually hmax
  exact not_criticalPoint_normalizedAuxH_Ioo hΔ₁ hΔ₂ hxy
    ⟨hmax_x.deriv_eq_zero, hmax_y.deriv_eq_zero⟩

end Papers.arxiv_2602_02577

end
