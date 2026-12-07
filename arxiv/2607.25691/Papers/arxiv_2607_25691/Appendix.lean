module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu,
"Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces",
arXiv:2607.25691 (v2), https://arxiv.org/abs/2607.25691v2. Original paper copyright (c) 2026
Yuerong Bian, Xu Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25691.Defs

/-!
# Uniform Hyperbolic Angle Perturbation, Nondegeneracy Persistence, and Cotangent Estimates

Establishes the single-triangle uniform hyperbolic angle perturbation lemma (`\label{lem: zl}`,
Appendix), persistence of uniform nondegeneracy on triangulated surfaces, and uniform angle,
tangent, and weighted cotangent bounds for curvature variations (`arXiv:2607.25691v2`).

## Main declarations

- **Hyperbolic second law of cosines and side-length comparability**:
  `DiscreteConformal.sinh_half_sq_eq_cos_div_sin`,
  `DiscreteConformal.sinh_half_sq_lt_inv_sin_sq`,
  `DiscreteConformal.sinh_half_sq_div_sinh_half_sq_lt`.
- **Single-triangle uniform angle perturbation**:
  `DiscreteConformal.abs_cos_phTriAngle_hyperConformalScale_sub_lt`,
  `DiscreteConformal.isHyperTriAdmissible_hyperConformalScale_of_le_delta`,
  `DiscreteConformal.hyperConformalScale_triangle_ineq_of_le_delta`,
  `DiscreteConformal.abs_phTriAngle_hyperConformalScale_sub_le`,
  `DiscreteConformal.abs_phTriAngle_hyperConformalScale_sub_le_of_forall`,
  `DiscreteConformal.seven_eighths_mul_le_phTriAngle_hyperConformalScale`,
  `DiscreteConformal.exists_delta_abs_phTriAngle_sub_le`.
- **Surface-level persistence of uniform nondegeneracy**:
  `DiscreteConformal.isHyperUniformlyNondegenerate_hyperConformalScale_of_le_delta`,
  `DiscreteConformal.isPHMetric_hyperConformalScale_of_le_delta`,
  `DiscreteConformal.abs_phTriAngle_sub_le_of_isHyperUniformlyNondegenerate`.
- **Uniform angle, tangent, and weighted cotangent bounds**:
  `DiscreteConformal.half_add_sub_opp_mem_Ioo`, `DiscreteConformal.abs_half_add_sub_opp_lt`,
  `DiscreteConformal.tan_half_add_sub_opp_bounds`,
  `DiscreteConformal.abs_tan_half_add_sub_opp_lt_cot`,
  `DiscreteConformal.tan_half_add_sub_opp_add_bounds`,
  `DiscreteConformal.abs_tan_add_tan_lt_two_cot`,
  `DiscreteConformal.inv_two_cosh_half_sq_mem_Ioo`,
  `DiscreteConformal.inv_two_cosh_sq_mul_abs_tan_add_tan_lt_cot`,
  `DiscreteConformal.tanh_sq_mul_abs_tan_add_tan_lt_two_cot`,
  `DiscreteConformal.cosh_div_cosh_add_one_mul_abs_tan_lt_cot`, and their `7 * ε / 8`
  specializations.

## Source correspondence

Corresponds to Yuerong Bian and Xu Xu, *Combinatorial Yamabe flow on infinitely triangulated
hyperbolic surfaces*, `arXiv:2607.25691v2`:
- Section 3 and Appendix: hyperbolic second law of cosines,
  half-length $\sinh^2$ upper and ratio bounds, four-term cosine perturbation estimate,
  continuity-based persistence of strict triangle inequalities, and uniform angle perturbation.
- Section 3 (`\label{eq:uangle}`, and
  the $\tanh^2$ estimate) and Section 4: uniform angle and weighted cotangent bounds.

## Formalization Notes

None.
-/

@[expose] public section

namespace DiscreteConformal

open Filter Set
open scoped Topology

/-! ### 1. Elementary Trigonometric, Hyperbolic, and Exponential Helpers -/

section TrigAndExpHelpers

private lemma sinh_eq_two_sinh_half_mul_cosh_half (x : ℝ) :
    Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
  have h := Real.sinh_two_mul (x / 2)
  rwa [mul_div_cancel₀ _ two_ne_zero] at h

private lemma cosh_eq_one_add_two_sinh_half_sq (x : ℝ) :
    Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
  have h := Real.cosh_two_mul (x / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linear_combination h + Real.cosh_sq_sub_sinh_sq (x / 2)

private lemma sin_ge_sin_of_Icc {ε θ : ℝ} (hε : 0 ≤ ε) (h1 : ε ≤ θ) (h2 : θ ≤ Real.pi - ε) :
    Real.sin ε ≤ Real.sin θ := by
  by_cases hhalf : θ ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf h1
  · push Not at hhalf
    rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma cos_gt_sin_of_abs_lt {x ε : ℝ} (hε0 : 0 ≤ ε) (hεπ : ε ≤ Real.pi / 2)
    (hx : |x| < Real.pi / 2 - ε) : Real.sin ε < Real.cos x := by
  rw [← Real.cos_abs x, ← Real.cos_pi_div_two_sub ε]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith) hx

private lemma abs_exp_sub_one_le_exp_sub_one {t δ : ℝ} (hδ : 0 ≤ δ) (ht : |t| ≤ δ) :
    |Real.exp t - 1| ≤ Real.exp δ - 1 := by
  have h1 : Real.exp (-δ) ≤ Real.exp t := Real.exp_le_exp.mpr (abs_le.mp ht).1
  have h2 : Real.exp t ≤ Real.exp δ := Real.exp_le_exp.mpr (abs_le.mp ht).2
  have hmul : Real.exp δ * Real.exp (-δ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hge1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ
  have hinv : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
    nlinarith [sq_nonneg (Real.exp δ - 1), Real.exp_pos δ]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma one_sub_cos_le_abs_cos_sub_cos {a b : ℝ} (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi)
    (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi) :
    1 - Real.cos |a - b| ≤ |Real.cos a - Real.cos b| := by
  wlog hab : b ≤ a
  · rw [abs_sub_comm a b, abs_sub_comm (Real.cos a) (Real.cos b)]
    exact this hb0 hbπ ha0 haπ (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have hsin_sub_nn : 0 ≤ Real.sin ((a - b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_sum_nn : 0 ≤ Real.sin ((a + b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_le : Real.sin ((a - b) / 2) ≤ Real.sin ((a + b) / 2) :=
    sin_ge_sin_of_Icc (by linarith) (by linarith) (by linarith)
  have h1m : 1 - Real.cos (a - b) = 2 * Real.sin ((a - b) / 2) ^ 2 := by
    have hcos := Real.cos_two_mul' ((a - b) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hcos
    linarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
  have hdiff : |Real.cos a - Real.cos b| =
      2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2) := by
    rw [Real.cos_sub_cos,
      show -2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2) =
        -(2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
  nlinarith

private lemma abs_sub_le_of_one_sub_cos_le {a b ε : ℝ} (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi)
    (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi) (hε0 : 0 ≤ ε)
    (hcos : |Real.cos a - Real.cos b| ≤ 1 - Real.cos ε) : |a - b| ≤ ε := by
  have h1 : 1 - Real.cos |a - b| ≤ 1 - Real.cos ε :=
    (one_sub_cos_le_abs_cos_sub_cos ha0 haπ hb0 hbπ).trans hcos
  have h3 : |a - b| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  by_contra! hgt
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hε0 h3 hgt]

private lemma tan_pi_div_two_sub_eq_cot (x : ℝ) : Real.tan (Real.pi / 2 - x) = Real.cot x := by
  rw [Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot]

private lemma tan_sub_pi_div_two_eq_neg_cot (x : ℝ) :
    Real.tan (x - Real.pi / 2) = -Real.cot x := by
  rw [show x - Real.pi / 2 = -(Real.pi / 2 - x) by ring, Real.tan_neg, tan_pi_div_two_sub_eq_cot]

end TrigAndExpHelpers

/-! ### 2. Hyperbolic Second Law of Cosines and Side-Length Ratio Bounds -/

section SingleTriangleLaws

variable {V : Type*}

private lemma admissible_zero_of_strictTri {d : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (h1 : d j k < d i j + d i k) (h2 : d i k < d i j + d j k) (h3 : d i j < d i k + d j k) :
    IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d i j k) ![0, 0, 0] := by
  rw [show (![0, 0, 0] : Fin 3 → ℝ) = ![(0 : V → ℝ) i, (0 : V → ℝ) j, (0 : V → ℝ) k] from rfl,
    isHyperTriAdmissible_zero_phTriEta_iff hdjk hdik hdij]
  simp only [hyperConformalScale_zero]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma phTriAngle_of_admissible_angles {d : V → V → ℝ} (hd_symm : ∀ a b : V, d a b = d b a)
    {i j k : V} (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j) :
    phTriAngle d i j k = hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![0, 0, 0] 0 ∧
    phTriAngle d j i k = hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![0, 0, 0] 1 ∧
    phTriAngle d k i j = hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![0, 0, 0] 2 := by
  have hlen : hyperEdgeLen (fun _ ↦ 0) (phTriEta d i j k) ![0, 0, 0] = ![d j k, d i k, d i j] := by
    simpa only [Pi.zero_apply, hyperConformalScale_zero] using
      hyperEdgeLen_zero_phTriEta hdjk.le hdik.le hdij.le (0 : V → ℝ)
  have h0 : phTriAngle d i j k = hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![0, 0, 0] 0 := by
    simpa only [Pi.zero_apply, hyperConformalScale_zero] using
      phTriAngle_hyperConformalScale_eq_hyperAngle hdjk.le hdik.le hdij.le (0 : V → ℝ)
  have h1 : phTriAngle d j i k = hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![0, 0, 0] 1 := by
    rw [phTriAngle_def, hyperAngle_def, hyperCosAngle_def, hlen, phCosAngle_def, hd_symm j i]
    simp only [triNext_one, triPrev_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have h2 : phTriAngle d k i j = hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![0, 0, 0] 2 := by
    rw [phTriAngle_def, hyperAngle_def, hyperCosAngle_def, hlen, phCosAngle_def,
      hd_symm k i, hd_symm k j]
    simp only [triNext_two, triPrev_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    congr 1; ring
  exact ⟨h0, h1, h2⟩

private lemma phTriAngle_bounds_of_strictTri {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k) :
    0 < phTriAngle d i j k ∧ phTriAngle d i j k < Real.pi ∧
    0 < phTriAngle d j i k ∧ phTriAngle d j i k < Real.pi ∧
    0 < phTriAngle d k i j ∧ phTriAngle d k i j < Real.pi ∧
    phTriAngle d i j k + phTriAngle d j i k + phTriAngle d k i j < Real.pi ∧
    Real.cos (phTriAngle d i j k) = phCosAngle d i j k := by
  have hadm := admissible_zero_of_strictTri hdjk hdik hdij htri₁ htri₂ htri₃
  obtain ⟨ha0, ha1, ha2⟩ := phTriAngle_of_admissible_angles hd_symm hdjk hdik hdij
  have harea := hyperArea_pos hadm
  rw [hyperArea_def, Fin.sum_univ_three] at harea
  have hc0 : Real.cos (phTriAngle d i j k) = phCosAngle d i j k := by
    have hce : phCosAngle d i j k =
        hyperCosAngle (fun _ ↦ 0) (phTriEta d i j k) ![0, 0, 0] 0 := by
      simpa only [Pi.zero_apply, hyperConformalScale_zero] using
        phCosAngle_hyperConformalScale_eq_hyperCosAngle hdjk.le hdik.le hdij.le (0 : V → ℝ)
    rw [ha0, hadm.cos_hyperAngle 0, ← hce]
  exact ⟨ha0 ▸ hyperAngle_pos hadm 0, ha0 ▸ hyperAngle_lt_pi hadm 0,
    ha1 ▸ hyperAngle_pos hadm 1, ha1 ▸ hyperAngle_lt_pi hadm 1,
    ha2 ▸ hyperAngle_pos hadm 2, ha2 ▸ hyperAngle_lt_pi hadm 2,
    by linarith, hc0⟩

private lemma cos_phTriAngle_mul_sin_sq_alg {c1 c2 c3 s1 s2 s3 sG : ℝ}
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hs3 : s3 ≠ 0) (hsG : sG ≠ 0)
    (hsq3 : s3 ^ 2 = c3 ^ 2 - 1)
    (hsqG : sG ^ 2 = 1 + 2 * c1 * c2 * c3 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2) :
    let cosA := (c2 * c3 - c1) / (s2 * s3)
    let cosB := (c1 * c3 - c2) / (s1 * s3)
    let cosC := (c1 * c2 - c3) / (s1 * s2)
    let sinA := sG / (s2 * s3)
    let sinB := sG / (s1 * s3)
    (c3 - 1) / 2 = (cosC + cosA * cosB - sinA * sinB) / (2 * sinA * sinB) := by
  intro cosA cosB cosC sinA sinB
  have hden : 2 * sinA * sinB ≠ 0 := by dsimp only [sinA, sinB]; positivity
  rw [eq_div_iff hden]
  dsimp only [cosA, cosB, cosC, sinA, sinB]
  field_simp
  linear_combination (c3 - 1) * hsqG - (c1 * c2 - c3) * hsq3 + hsqG

private lemma cos_phTriAngle_mul_sin_sq_identity {c1 c2 c3 : ℝ}
    (hc1 : 1 < c1) (hc2 : 1 < c2) (hc3 : 1 < c3)
    (hG : 0 < 1 + 2 * c1 * c2 * c3 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2) :
    let cosA := (c2 * c3 - c1) / (Real.sqrt (c2 ^ 2 - 1) * Real.sqrt (c3 ^ 2 - 1))
    let cosB := (c1 * c3 - c2) / (Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c3 ^ 2 - 1))
    let cosC := (c1 * c2 - c3) / (Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1))
    let sinA := Real.sqrt (1 + 2 * c1 * c2 * c3 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2) /
      (Real.sqrt (c2 ^ 2 - 1) * Real.sqrt (c3 ^ 2 - 1))
    let sinB := Real.sqrt (1 + 2 * c1 * c2 * c3 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2) /
      (Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c3 ^ 2 - 1))
    (c3 - 1) / 2 = (cosC + cosA * cosB - sinA * sinB) / (2 * sinA * sinB) := by
  have hd1 : 0 < c1 ^ 2 - 1 := by nlinarith
  have hd2 : 0 < c2 ^ 2 - 1 := by nlinarith
  have hd3 : 0 < c3 ^ 2 - 1 := by nlinarith
  exact cos_phTriAngle_mul_sin_sq_alg
    (Real.sqrt_pos.mpr hd1).ne' (Real.sqrt_pos.mpr hd2).ne'
    (Real.sqrt_pos.mpr hd3).ne' (Real.sqrt_pos.mpr hG).ne'
    (Real.sq_sqrt hd3.le) (Real.sq_sqrt hG.le)

/-- Hyperbolic second law of cosines on a nondegenerate hyperbolic triangle `(i, j, k)`:
$\sinh^2(d_{ij}/2) = \frac{\cos(\frac{\theta_k + \theta_i + \theta_j}{2})
\cos(\frac{\theta_k - \theta_i - \theta_j}{2})}{\sin\theta_i \sin\theta_j}$. -/
theorem sinh_half_sq_eq_cos_div_sin {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k) :
    Real.sinh (d i j / 2) ^ 2 =
      Real.cos ((phTriAngle d k i j + phTriAngle d i j k + phTriAngle d j i k) / 2) *
          Real.cos ((phTriAngle d k i j - phTriAngle d i j k - phTriAngle d j i k) / 2) /
        (Real.sin (phTriAngle d i j k) * Real.sin (phTriAngle d j i k)) := by
  have hadm := admissible_zero_of_strictTri hdjk hdik hdij htri₁ htri₂ htri₃
  obtain ⟨ha0, ha1, ha2⟩ := phTriAngle_of_admissible_angles hd_symm hdjk hdik hdij
  obtain ⟨hθi0, hθiπ, hθj0, hθjπ, _, _, _, _⟩ :=
    phTriAngle_bounds_of_strictTri hd_symm hdjk hdik hdij htri₁ htri₂ htri₃
  have hc_eq : hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d i j k) ![0, 0, 0] =
      ![Real.cosh (d j k), Real.cosh (d i k), Real.cosh (d i j)] := by
    simpa only [Pi.zero_apply, hyperConformalScale_zero] using
      hyperCoshEdgeLen_zero_phTriEta d (0 : V → ℝ) i j k
  have hc_lt1 : 1 < Real.cosh (d j k) := by have h := hadm.2.1 0; rw [hc_eq] at h; exact h
  have hc_lt2 : 1 < Real.cosh (d i k) := by have h := hadm.2.1 1; rw [hc_eq] at h; exact h
  have hc_lt3 : 1 < Real.cosh (d i j) := by have h := hadm.2.1 2; rw [hc_eq] at h; exact h
  have hG : 0 < 1 + 2 * Real.cosh (d j k) * Real.cosh (d i k) * Real.cosh (d i j) -
      Real.cosh (d j k) ^ 2 - Real.cosh (d i k) ^ 2 - Real.cosh (d i j) ^ 2 := by
    have hg := hadm.hyperGramDet_pos
    rw [hyperGramDet_def, hc_eq] at hg
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] using hg
  have hid := cos_phTriAngle_mul_sin_sq_identity hc_lt1 hc_lt2 hc_lt3 hG
  dsimp only at hid
  have hcos_i : Real.cos (phTriAngle d i j k) =
      (Real.cosh (d i k) * Real.cosh (d i j) - Real.cosh (d j k)) /
        (Real.sqrt (Real.cosh (d i k) ^ 2 - 1) * Real.sqrt (Real.cosh (d i j) ^ 2 - 1)) := by
    rw [ha0, hadm.cos_hyperAngle 0, hadm.hyperCosAngle_eq_coshEdge 0, hc_eq]
    simp only [triNext_zero, triPrev_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hcos_j : Real.cos (phTriAngle d j i k) =
      (Real.cosh (d j k) * Real.cosh (d i j) - Real.cosh (d i k)) /
        (Real.sqrt (Real.cosh (d j k) ^ 2 - 1) * Real.sqrt (Real.cosh (d i j) ^ 2 - 1)) := by
    rw [ha1, hadm.cos_hyperAngle 1, hadm.hyperCosAngle_eq_coshEdge 1, hc_eq]
    simp only [triNext_one, triPrev_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hcos_k : Real.cos (phTriAngle d k i j) =
      (Real.cosh (d j k) * Real.cosh (d i k) - Real.cosh (d i j)) /
        (Real.sqrt (Real.cosh (d j k) ^ 2 - 1) * Real.sqrt (Real.cosh (d i k) ^ 2 - 1)) := by
    rw [ha2, hadm.cos_hyperAngle 2, hadm.hyperCosAngle_eq_coshEdge 2, hc_eq]
    simp only [triNext_two, triPrev_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hsin_i : Real.sin (phTriAngle d i j k) =
      Real.sqrt (1 + 2 * Real.cosh (d j k) * Real.cosh (d i k) * Real.cosh (d i j) -
          Real.cosh (d j k) ^ 2 - Real.cosh (d i k) ^ 2 - Real.cosh (d i j) ^ 2) /
        (Real.sqrt (Real.cosh (d i k) ^ 2 - 1) * Real.sqrt (Real.cosh (d i j) ^ 2 - 1)) := by
    rw [ha0, hadm.sin_hyperAngle 0, hyperGramDet_def, hc_eq]
    simp only [triNext_zero, triPrev_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hsin_j : Real.sin (phTriAngle d j i k) =
      Real.sqrt (1 + 2 * Real.cosh (d j k) * Real.cosh (d i k) * Real.cosh (d i j) -
          Real.cosh (d j k) ^ 2 - Real.cosh (d i k) ^ 2 - Real.cosh (d i j) ^ 2) /
        (Real.sqrt (Real.cosh (d j k) ^ 2 - 1) * Real.sqrt (Real.cosh (d i j) ^ 2 - 1)) := by
    rw [ha1, hadm.sin_hyperAngle 1, hyperGramDet_def, hc_eq]
    simp only [triNext_one, triPrev_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    congr 1; rw [mul_comm (Real.sqrt (Real.cosh (d i j) ^ 2 - 1))]
  have hsinh_sq : Real.sinh (d i j / 2) ^ 2 = (Real.cosh (d i j) - 1) / 2 := by
    linarith [cosh_eq_one_add_two_sinh_half_sq (d i j)]
  have hcos_sum : Real.cos (phTriAngle d k i j) +
      Real.cos (phTriAngle d i j k + phTriAngle d j i k) =
      2 * Real.cos ((phTriAngle d k i j + phTriAngle d i j k + phTriAngle d j i k) / 2) *
        Real.cos ((phTriAngle d k i j - phTriAngle d i j k - phTriAngle d j i k) / 2) := by
    rw [Real.cos_add_cos,
      show (phTriAngle d k i j + (phTriAngle d i j k + phTriAngle d j i k)) / 2 =
        (phTriAngle d k i j + phTriAngle d i j k + phTriAngle d j i k) / 2 by ring,
      show (phTriAngle d k i j - (phTriAngle d i j k + phTriAngle d j i k)) / 2 =
        (phTriAngle d k i j - phTriAngle d i j k - phTriAngle d j i k) / 2 by ring]
  rw [hsinh_sq, hid, ← hcos_i, ← hcos_j, ← hcos_k, ← hsin_i, ← hsin_j,
    show Real.cos (phTriAngle d k i j) +
        Real.cos (phTriAngle d i j k) * Real.cos (phTriAngle d j i k) -
        Real.sin (phTriAngle d i j k) * Real.sin (phTriAngle d j i k) =
      Real.cos (phTriAngle d k i j) + Real.cos (phTriAngle d i j k + phTriAngle d j i k) by
        rw [Real.cos_add]; ring,
    hcos_sum]
  have hs_ne : Real.sin (phTriAngle d i j k) * Real.sin (phTriAngle d j i k) ≠ 0 :=
    (mul_pos (Real.sin_pos_of_pos_of_lt_pi hθi0 hθiπ)
      (Real.sin_pos_of_pos_of_lt_pi hθj0 hθjπ)).ne'
  field_simp

/-- Half-length upper bound $\sinh^2(d_{ij}/2) < 1 / \sin^2 \varepsilon$ on any nondegenerate
hyperbolic triangle `(i, j, k)` whose three interior angles are at least `ε > 0`. -/
theorem sinh_half_sq_lt_inv_sin_sq {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k) {ε : ℝ} (hε : 0 < ε)
    (hθi : ε ≤ phTriAngle d i j k) (hθj : ε ≤ phTriAngle d j i k)
    (hθk : ε ≤ phTriAngle d k i j) :
    Real.sinh (d i j / 2) ^ 2 < 1 / Real.sin ε ^ 2 := by
  obtain ⟨_, _, _, _, _, _, hsum, _⟩ :=
    phTriAngle_bounds_of_strictTri hd_symm hdjk hdik hdij htri₁ htri₂ htri₃
  have hsinε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hsini := sin_ge_sin_of_Icc hε.le hθi (by linarith)
  have hsinj := sin_ge_sin_of_Icc hε.le hθj (by linarith)
  have hsin_prod :
      Real.sin ε ^ 2 ≤ Real.sin (phTriAngle d i j k) * Real.sin (phTriAngle d j i k) := by
    nlinarith
  have hcos_sum_pos : 0 < Real.cos ((phTriAngle d k i j + phTriAngle d i j k +
      phTriAngle d j i k) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_diff_le : Real.cos ((phTriAngle d k i j - phTriAngle d i j k -
      phTriAngle d j i k) / 2) ≤ 1 := Real.cos_le_one _
  have hcos_sum_lt : Real.cos ((phTriAngle d k i j + phTriAngle d i j k +
      phTriAngle d j i k) / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hnum_lt : Real.cos ((phTriAngle d k i j + phTriAngle d i j k +
      phTriAngle d j i k) / 2) *
      Real.cos ((phTriAngle d k i j - phTriAngle d i j k - phTriAngle d j i k) / 2) < 1 := by
    rcases le_or_gt 0 (Real.cos ((phTriAngle d k i j - phTriAngle d i j k -
        phTriAngle d j i k) / 2)) with hnn | hneg
    · nlinarith
    · exact (mul_neg_of_pos_of_neg hcos_sum_pos hneg).trans zero_lt_one
  rw [sinh_half_sq_eq_cos_div_sin hd_symm hdjk hdik hdij htri₁ htri₂ htri₃]
  exact (div_lt_div_of_pos_right hnum_lt (mul_pos (lt_of_lt_of_le hsinε hsini)
    (lt_of_lt_of_le hsinε hsinj))).trans_le
    (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hsinε) hsin_prod)

/-- Side-length ratio bound $\sinh^2(d_{ij}/2) / \sinh^2(d_{ik}/2) < 1 / \sin^2 \varepsilon$ on
any nondegenerate hyperbolic triangle `(i, j, k)` whose three interior angles are `≥ ε > 0`. -/
theorem sinh_half_sq_div_sinh_half_sq_lt {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k) {ε : ℝ} (hε : 0 < ε)
    (hθi : ε ≤ phTriAngle d i j k) (hθj : ε ≤ phTriAngle d j i k)
    (hθk : ε ≤ phTriAngle d k i j) :
    Real.sinh (d i j / 2) ^ 2 / Real.sinh (d i k / 2) ^ 2 < 1 / Real.sin ε ^ 2 := by
  obtain ⟨_, _, _, _, _, _, hsum, _⟩ :=
    phTriAngle_bounds_of_strictTri hd_symm hdjk hdik hdij htri₁ htri₂ htri₃
  have hsinε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hsinj := sin_ge_sin_of_Icc hε.le hθj (by linarith)
  have hsink_le : Real.sin (phTriAngle d k i j) ≤ 1 := Real.sin_le_one _
  have hcos_num_le : Real.cos ((phTriAngle d k i j - phTriAngle d i j k -
      phTriAngle d j i k) / 2) ≤ 1 := Real.cos_le_one _
  have h1 := sinh_half_sq_eq_cos_div_sin hd_symm hdjk hdik hdij htri₁ htri₂ htri₃
  have h2 := sinh_half_sq_eq_cos_div_sin (i := i) (j := k) (k := j) hd_symm
    (by rwa [hd_symm k j]) hdij hdik
    (by linarith [hd_symm k j]) (by linarith [hd_symm k j]) (by linarith [hd_symm k j])
  rw [phTriAngle_swap_23 (hd_symm k j)] at h2
  have hcos_sum_pos : 0 < Real.cos ((phTriAngle d k i j + phTriAngle d i j k +
      phTriAngle d j i k) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_den_gt : Real.sin ε < Real.cos ((phTriAngle d j i k - phTriAngle d i j k -
      phTriAngle d k i j) / 2) := by
    refine cos_gt_sin_of_abs_lt hε.le (by linarith) ?_
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hs_j_pos : 0 < Real.sin (phTriAngle d j i k) := lt_of_lt_of_le hsinε hsinj
  have hs_k_pos : 0 < Real.sin (phTriAngle d k i j) :=
    lt_of_lt_of_le hsinε (sin_ge_sin_of_Icc hε.le hθk (by linarith))
  have hcos_sum_eq : (phTriAngle d j i k + phTriAngle d i j k + phTriAngle d k i j) / 2 =
      (phTriAngle d k i j + phTriAngle d i j k + phTriAngle d j i k) / 2 := by ring
  rw [hcos_sum_eq] at h2
  have hratio : Real.sinh (d i j / 2) ^ 2 / Real.sinh (d i k / 2) ^ 2 =
      (Real.cos ((phTriAngle d k i j - phTriAngle d i j k - phTriAngle d j i k) / 2) *
        Real.sin (phTriAngle d k i j)) /
      (Real.cos ((phTriAngle d j i k - phTriAngle d i j k - phTriAngle d k i j) / 2) *
        Real.sin (phTriAngle d j i k)) := by
    rw [h1, h2]
    have hsi_ne : Real.sin (phTriAngle d i j k) ≠ 0 :=
      (lt_of_lt_of_le hsinε (sin_ge_sin_of_Icc hε.le hθi (by linarith))).ne'
    field_simp [hsi_ne, hs_j_pos.ne', hs_k_pos.ne', hcos_sum_pos.ne',
      (lt_trans hsinε hcos_den_gt).ne']
  rw [hratio]
  have hnum_le : Real.cos ((phTriAngle d k i j - phTriAngle d i j k - phTriAngle d j i k) / 2) *
      Real.sin (phTriAngle d k i j) ≤ 1 := by
    rcases le_or_gt 0 (Real.cos ((phTriAngle d k i j - phTriAngle d i j k -
        phTriAngle d j i k) / 2)) with hnn | hneg
    · exact (mul_le_mul hcos_num_le hsink_le hs_k_pos.le zero_le_one).trans_eq (one_mul 1)
    · exact (mul_neg_of_neg_of_pos hneg hs_k_pos).le.trans zero_le_one
  have hden_lt : Real.sin ε ^ 2 <
      Real.cos ((phTriAngle d j i k - phTriAngle d i j k - phTriAngle d k i j) / 2) *
        Real.sin (phTriAngle d j i k) := by nlinarith
  have hden_pos' : 0 < Real.cos ((phTriAngle d j i k - phTriAngle d i j k -
      phTriAngle d k i j) / 2) * Real.sin (phTriAngle d j i k) :=
    mul_pos (lt_trans hsinε hcos_den_gt) hs_j_pos
  exact (div_le_div_of_nonneg_right hnum_le hden_pos'.le).trans_lt
    (div_lt_div_of_pos_left zero_lt_one (sq_pos_of_pos hsinε) hden_lt)

end SingleTriangleLaws

/-! ### 3. Single-Triangle Uniform Angle Perturbation and Surface Persistence -/

section UniformAnglePerturbation

variable {V : Type*}

private lemma cosh_ratio_sub_one_bound {C1 C2 C1t C2t s1 s2 e1 e2 e3 B2 B4 E : ℝ}
    (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hC1t : 1 ≤ C1t) (hC2t : 1 ≤ C2t)
    (h1 : C1 ^ 2 = 1 + s1) (h2 : C2 ^ 2 = 1 + s2)
    (h1t : C1t ^ 2 = 1 + e1 * s1) (h2t : C2t ^ 2 = 1 + e2 * s2) (he3_eq : e3 = e1 * e2)
    (hs1_nn : 0 ≤ s1) (hs2_nn : 0 ≤ s2) (hs1_lt : s1 < B2) (hs2_lt : s2 < B2)
    (hB2_le : B2 ≤ B4) (hs_prod : s1 * s2 < B4)
    (he1 : |e1 - 1| ≤ E) (he2 : |e2 - 1| ≤ E) (he3 : |e3 - 1| ≤ E) (hE : 0 < E) :
    |C1t * C2t / (C1 * C2) - 1| < 3 * B4 * E := by
  have hden_ge : 1 ≤ C1 * C2 * (C1t * C2t + C1 * C2) := by
    have hcc : 1 ≤ C1 * C2 := one_le_mul_of_one_le_of_one_le hC1 hC2
    have hcct : 1 ≤ C1t * C2t := one_le_mul_of_one_le_of_one_le hC1t hC2t
    nlinarith
  have hden_pos : 0 < C1 * C2 := mul_pos (by linarith) (by linarith)
  have hsum_pos : 0 < C1t * C2t + C1 * C2 := by positivity
  have hstep1 : |C1t * C2t / (C1 * C2) - 1| ≤ |C1t ^ 2 * C2t ^ 2 - C1 ^ 2 * C2 ^ 2| := by
    rw [show C1t * C2t / (C1 * C2) - 1 =
        (C1t ^ 2 * C2t ^ 2 - C1 ^ 2 * C2 ^ 2) / (C1 * C2 * (C1t * C2t + C1 * C2)) by
      field_simp [hden_pos.ne', hsum_pos.ne']; ring,
      abs_div, abs_of_pos (mul_pos hden_pos hsum_pos)]
    exact div_le_self (abs_nonneg _) hden_ge
  have hpoly : C1t ^ 2 * C2t ^ 2 - C1 ^ 2 * C2 ^ 2 =
      s1 * (e1 - 1) + s2 * (e2 - 1) + s1 * s2 * (e3 - 1) := by
    rw [h1t, h2t, h1, h2, he3_eq]; ring
  have htri : |C1t ^ 2 * C2t ^ 2 - C1 ^ 2 * C2 ^ 2| ≤
      s1 * |e1 - 1| + s2 * |e2 - 1| + s1 * s2 * |e3 - 1| := by
    rw [hpoly]
    calc |s1 * (e1 - 1) + s2 * (e2 - 1) + s1 * s2 * (e3 - 1)|
        ≤ |s1 * (e1 - 1) + s2 * (e2 - 1)| + |s1 * s2 * (e3 - 1)| := abs_add_le _ _
      _ ≤ (|s1 * (e1 - 1)| + |s2 * (e2 - 1)|) + |s1 * s2 * (e3 - 1)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = _ := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs1_nn, abs_of_nonneg hs2_nn,
            abs_of_nonneg (mul_nonneg hs1_nn hs2_nn)]
  have hsum_lt : s1 + s2 + s1 * s2 < 3 * B4 := by
    linarith [hs1_lt.trans_le hB2_le, hs2_lt.trans_le hB2_le, hs_prod]
  have hcomb : s1 * |e1 - 1| + s2 * |e2 - 1| + s1 * s2 * |e3 - 1| ≤ (s1 + s2 + s1 * s2) * E := by
    linarith [mul_le_mul_of_nonneg_left he1 hs1_nn, mul_le_mul_of_nonneg_left he2 hs2_nn,
      mul_le_mul_of_nonneg_left he3 (mul_nonneg hs1_nn hs2_nn)]
  exact (hstep1.trans (htri.trans hcomb)).trans_lt (mul_lt_mul_of_pos_right hsum_lt hE)

private lemma four_term_cos_diff_identity (a b c a' b' c' : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') :
    (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) -
        (Real.cosh a' * Real.cosh b' - Real.cosh c') / (Real.sinh a' * Real.sinh b') =
      (2 * Real.sinh (a / 2) ^ 2 / (Real.sinh a * Real.sinh b) -
        2 * Real.sinh (a' / 2) ^ 2 / (Real.sinh a' * Real.sinh b')) +
      (2 * Real.sinh (b / 2) ^ 2 / (Real.sinh a * Real.sinh b) -
        2 * Real.sinh (b' / 2) ^ 2 / (Real.sinh a' * Real.sinh b')) -
      (2 * Real.sinh (c / 2) ^ 2 / (Real.sinh a * Real.sinh b) -
        2 * Real.sinh (c' / 2) ^ 2 / (Real.sinh a' * Real.sinh b')) +
      (4 * Real.sinh (a / 2) ^ 2 * Real.sinh (b / 2) ^ 2 / (Real.sinh a * Real.sinh b) -
        4 * Real.sinh (a' / 2) ^ 2 * Real.sinh (b' / 2) ^ 2 / (Real.sinh a' * Real.sinh b')) := by
  have h1 : Real.sinh a * Real.sinh b ≠ 0 :=
    (mul_pos (Real.sinh_pos_iff.mpr ha) (Real.sinh_pos_iff.mpr hb)).ne'
  have h2 : Real.sinh a' * Real.sinh b' ≠ 0 :=
    (mul_pos (Real.sinh_pos_iff.mpr ha') (Real.sinh_pos_iff.mpr hb')).ne'
  rw [cosh_eq_one_add_two_sinh_half_sq a, cosh_eq_one_add_two_sinh_half_sq b,
    cosh_eq_one_add_two_sinh_half_sq c, cosh_eq_one_add_two_sinh_half_sq a',
    cosh_eq_one_add_two_sinh_half_sq b', cosh_eq_one_add_two_sinh_half_sq c']
  field_simp [h1, h2]
  ring

private lemma alg_term1 (s1 s2 c1 c2 c1t c2t e12 e13 : ℝ)
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (hc1t : c1t ≠ 0) (hc2t : c2t ≠ 0) (he13 : e13 ≠ 0) :
    2 * s1 ^ 2 / ((2 * s1 * c1) * (2 * s2 * c2)) -
        2 * (e12 * s1) ^ 2 / ((2 * (e12 * s1) * c1t) * (2 * (e13 * s2) * c2t)) =
      (s1 / (2 * s2 * (c1t * c2t))) * (c1t * c2t / (c1 * c2) - e12 / e13) := by
  field_simp

private lemma alg_term3 (s1 s2 s3 c1 c2 c1t c2t e12 e13 e23 : ℝ)
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (hc1t : c1t ≠ 0) (hc2t : c2t ≠ 0) (he13 : e13 ≠ 0) :
    2 * s3 ^ 2 / ((2 * s1 * c1) * (2 * s2 * c2)) -
        2 * (e23 * s3) ^ 2 / ((2 * (e12 * s1) * c1t) * (2 * (e13 * s2) * c2t)) =
      (s3 ^ 2 / (2 * s1 * s2 * (c1t * c2t))) *
        (c1t * c2t / (c1 * c2) - e23 ^ 2 / (e12 * e13)) := by
  field_simp

private lemma alg_term4 (s1 s2 c1 c2 c1t c2t e12 e13 : ℝ)
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (hc1t : c1t ≠ 0) (hc2t : c2t ≠ 0) :
    4 * s1 ^ 2 * s2 ^ 2 / ((2 * s1 * c1) * (2 * s2 * c2)) -
        4 * (e12 * s1) ^ 2 * (e13 * s2) ^ 2 /
          ((2 * (e12 * s1) * c1t) * (2 * (e13 * s2) * c2t)) =
      (s1 * s2 / (c1t * c2t)) * (c1t * c2t / (c1 * c2) - e12 * e13) := by
  field_simp; ring

private lemma scale_diff_bound {prefac B R t s δ : ℝ}
    (hpre_nn : 0 ≤ prefac) (hpre_lt : prefac < B)
    (hs_pos : 0 < s) (hs_le : s ≤ 1) (hδ : 0 < δ)
    (hR : |R - 1| < 3 / s ^ 4 * (Real.exp (4 * δ) - 1)) (ht : |t| ≤ 4 * δ) :
    prefac * |R - Real.exp t| < B * (4 / s ^ 4 * (Real.exp (4 * δ) - 1)) := by
  have hexp_pos : 0 < Real.exp (4 * δ) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 4 * δ)]
  have het : |1 - Real.exp t| ≤ Real.exp (4 * δ) - 1 := by
    rw [abs_sub_comm]
    exact abs_exp_sub_one_le_exp_sub_one (by linarith) ht
  have h1_le : 1 ≤ 1 / s ^ 4 := (one_le_div (pow_pos hs_pos 4)).mpr (by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    nlinarith)
  have hR_lt : |R - Real.exp t| < 4 / s ^ 4 * (Real.exp (4 * δ) - 1) := by
    have h1 : |R - Real.exp t| ≤ |R - 1| + |1 - Real.exp t| := by
      rw [show R - Real.exp t = (R - 1) + (1 - Real.exp t) by ring]
      exact abs_add_le _ _
    have h2 : Real.exp (4 * δ) - 1 ≤ 1 / s ^ 4 * (Real.exp (4 * δ) - 1) :=
      le_mul_of_one_le_left hexp_pos.le h1_le
    have hsum : 3 / s ^ 4 * (Real.exp (4 * δ) - 1) + 1 / s ^ 4 * (Real.exp (4 * δ) - 1) =
        4 / s ^ 4 * (Real.exp (4 * δ) - 1) := by ring
    linarith [h1, hR, het, h2, hsum]
  exact mul_lt_mul'' hpre_lt hR_lt hpre_nn (abs_nonneg _)

private lemma sinh_half_pos_and_cosh_prod_ge {d : V → V → ℝ} {i j k : V} (u : V → ℝ)
    (hdij : 0 < d i j) (hdik : 0 < d i k) :
    0 < Real.sinh (d i j / 2) ∧ 0 < Real.sinh (d i k / 2) ∧
      1 ≤ Real.cosh (hyperConformalScale u d i j / 2) *
        Real.cosh (hyperConformalScale u d i k / 2) :=
  ⟨Real.sinh_pos_iff.mpr (half_pos hdij), Real.sinh_pos_iff.mpr (half_pos hdik),
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)⟩

private lemma est_term1_of_bounds {d : V → V → ℝ} {i j k : V} {u : V → ℝ} {ε δ : ℝ}
    (hdij : 0 < d i j) (hdik : 0 < d i k) (hsinε : 0 < Real.sin ε) (hsin_le : Real.sin ε ≤ 1)
    (hδ : 0 < δ) (huj : |u j| ≤ δ) (huk : |u k| ≤ δ)
    (hrat : Real.sinh (d i j / 2) ^ 2 / Real.sinh (d i k / 2) ^ 2 < 1 / Real.sin ε ^ 2)
    (hC : |Real.cosh (hyperConformalScale u d i j / 2) *
          Real.cosh (hyperConformalScale u d i k / 2) /
          (Real.cosh (d i j / 2) * Real.cosh (d i k / 2)) - 1| <
        3 / Real.sin ε ^ 4 * (Real.exp (4 * δ) - 1)) :
    |2 * Real.sinh (d i j / 2) ^ 2 / (Real.sinh (d i j) * Real.sinh (d i k)) -
        2 * Real.sinh (hyperConformalScale u d i j / 2) ^ 2 /
          (Real.sinh (hyperConformalScale u d i j) * Real.sinh (hyperConformalScale u d i k))| <
      2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 5 := by
  obtain ⟨hsij_pos, hsik_pos, hCp_ge⟩ := sinh_half_pos_and_cosh_prod_ge u hdij hdik
  have hid := alg_term1 (Real.sinh (d i j / 2)) (Real.sinh (d i k / 2))
    (Real.cosh (d i j / 2)) (Real.cosh (d i k / 2))
    (Real.cosh (hyperConformalScale u d i j / 2)) (Real.cosh (hyperConformalScale u d i k / 2))
    (Real.exp ((u i + u j) / 2)) (Real.exp ((u i + u k) / 2))
    hsij_pos.ne' hsik_pos.ne' (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'
    (Real.cosh_pos _).ne' (Real.cosh_pos _).ne' (Real.exp_pos _).ne'
  rw [← sinh_eq_two_sinh_half_mul_cosh_half (d i j),
    ← sinh_eq_two_sinh_half_mul_cosh_half (d i k),
    ← sinh_half_hyperConformalScale u d i j, ← sinh_half_hyperConformalScale u d i k,
    ← sinh_eq_two_sinh_half_mul_cosh_half (hyperConformalScale u d i j),
    ← sinh_eq_two_sinh_half_mul_cosh_half (hyperConformalScale u d i k),
    ← Real.exp_sub, show (u i + u j) / 2 - (u i + u k) / 2 = (u j - u k) / 2 by ring] at hid
  have hrat1 : Real.sinh (d i j / 2) / Real.sinh (d i k / 2) < 1 / Real.sin ε :=
    (abs_lt_of_sq_lt_sq' (by simpa [div_pow] using hrat) (by positivity)).2
  have hpre : Real.sinh (d i j / 2) / (2 * Real.sinh (d i k / 2) *
      (Real.cosh (hyperConformalScale u d i j / 2) *
        Real.cosh (hyperConformalScale u d i k / 2))) < 1 / (2 * Real.sin ε) := by
    have hle : Real.sinh (d i j / 2) / (2 * Real.sinh (d i k / 2) *
        (Real.cosh (hyperConformalScale u d i j / 2) *
          Real.cosh (hyperConformalScale u d i k / 2))) ≤
        (Real.sinh (d i j / 2) / Real.sinh (d i k / 2)) / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left hsij_pos.le (by positivity) (by nlinarith)
    exact hle.trans_lt ((div_lt_div_of_pos_right hrat1 zero_lt_two).trans_eq (by ring))
  rw [hid, abs_mul, abs_of_pos (by positivity)]
  exact (scale_diff_bound (by positivity) hpre hsinε hsin_le hδ hC
    (abs_le.mpr ⟨by linarith [(abs_le.mp huj).1, (abs_le.mp huk).2],
      by linarith [(abs_le.mp huj).2, (abs_le.mp huk).1]⟩)).trans_eq (by ring)

private lemma est_term3_of_bounds {d : V → V → ℝ} {i j k : V} {u : V → ℝ} {ε δ : ℝ}
    (hdij : 0 < d i j) (hdik : 0 < d i k) (hsinε : 0 < Real.sin ε) (hsin_le : Real.sin ε ≤ 1)
    (hδ : 0 < δ) (hui : |u i| ≤ δ) (huj : |u j| ≤ δ) (huk : |u k| ≤ δ)
    (hrat1 : Real.sinh (d j k / 2) ^ 2 / Real.sinh (d i j / 2) ^ 2 < 1 / Real.sin ε ^ 2)
    (hrat2 : Real.sinh (d j k / 2) ^ 2 / Real.sinh (d i k / 2) ^ 2 < 1 / Real.sin ε ^ 2)
    (hC : |Real.cosh (hyperConformalScale u d i j / 2) *
          Real.cosh (hyperConformalScale u d i k / 2) /
          (Real.cosh (d i j / 2) * Real.cosh (d i k / 2)) - 1| <
        3 / Real.sin ε ^ 4 * (Real.exp (4 * δ) - 1)) :
    |2 * Real.sinh (d j k / 2) ^ 2 / (Real.sinh (d i j) * Real.sinh (d i k)) -
        2 * Real.sinh (hyperConformalScale u d j k / 2) ^ 2 /
          (Real.sinh (hyperConformalScale u d i j) * Real.sinh (hyperConformalScale u d i k))| <
      2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 := by
  obtain ⟨hsij_pos, hsik_pos, hCp_ge⟩ := sinh_half_pos_and_cosh_prod_ge u hdij hdik
  have hid := alg_term3 (Real.sinh (d i j / 2)) (Real.sinh (d i k / 2)) (Real.sinh (d j k / 2))
    (Real.cosh (d i j / 2)) (Real.cosh (d i k / 2))
    (Real.cosh (hyperConformalScale u d i j / 2)) (Real.cosh (hyperConformalScale u d i k / 2))
    (Real.exp ((u i + u j) / 2)) (Real.exp ((u i + u k) / 2)) (Real.exp ((u j + u k) / 2))
    hsij_pos.ne' hsik_pos.ne' (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'
    (Real.cosh_pos _).ne' (Real.cosh_pos _).ne' (Real.exp_pos _).ne'
  have hexp_t3 : Real.exp ((u j + u k) / 2) ^ 2 /
      (Real.exp ((u i + u j) / 2) * Real.exp ((u i + u k) / 2)) =
      Real.exp ((u j + u k) / 2 - u i) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  rw [← sinh_eq_two_sinh_half_mul_cosh_half (d i j),
    ← sinh_eq_two_sinh_half_mul_cosh_half (d i k),
    ← sinh_half_hyperConformalScale u d i j, ← sinh_half_hyperConformalScale u d i k,
    ← sinh_half_hyperConformalScale u d j k,
    ← sinh_eq_two_sinh_half_mul_cosh_half (hyperConformalScale u d i j),
    ← sinh_eq_two_sinh_half_mul_cosh_half (hyperConformalScale u d i k), hexp_t3] at hid
  have hrat_prod : Real.sinh (d j k / 2) ^ 2 / (Real.sinh (d i j / 2) * Real.sinh (d i k / 2)) <
      1 / Real.sin ε ^ 2 := by
    have hsq : (Real.sinh (d j k / 2) ^ 2 / (Real.sinh (d i j / 2) * Real.sinh (d i k / 2))) ^ 2 <
        (1 / Real.sin ε ^ 2) ^ 2 := by
      rw [show (Real.sinh (d j k / 2) ^ 2 / (Real.sinh (d i j / 2) * Real.sinh (d i k / 2))) ^ 2 =
          (Real.sinh (d j k / 2) ^ 2 / Real.sinh (d i j / 2) ^ 2) *
          (Real.sinh (d j k / 2) ^ 2 / Real.sinh (d i k / 2) ^ 2) by ring,
        show (1 / Real.sin ε ^ 2) ^ 2 = (1 / Real.sin ε ^ 2) * (1 / Real.sin ε ^ 2) by ring]
      exact mul_lt_mul'' hrat1 hrat2 (by positivity) (by positivity)
    exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
  have hpre : Real.sinh (d j k / 2) ^ 2 / (2 * Real.sinh (d i j / 2) * Real.sinh (d i k / 2) *
      (Real.cosh (hyperConformalScale u d i j / 2) *
        Real.cosh (hyperConformalScale u d i k / 2))) < 1 / (2 * Real.sin ε ^ 2) := by
    have hle : Real.sinh (d j k / 2) ^ 2 / (2 * Real.sinh (d i j / 2) * Real.sinh (d i k / 2) *
        (Real.cosh (hyperConformalScale u d i j / 2) *
          Real.cosh (hyperConformalScale u d i k / 2))) ≤
        (Real.sinh (d j k / 2) ^ 2 / (Real.sinh (d i j / 2) * Real.sinh (d i k / 2))) / 2 := by
      rw [div_div]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      have hs_pos : 0 < Real.sinh (d i j / 2) * Real.sinh (d i k / 2) := mul_pos hsij_pos hsik_pos
      nlinarith
    exact hle.trans_lt ((div_lt_div_of_pos_right hrat_prod zero_lt_two).trans_eq (by ring))
  rw [hid, abs_mul, abs_of_nonneg (by positivity)]
  exact (scale_diff_bound (by positivity) hpre hsinε hsin_le hδ hC
    (abs_le.mpr ⟨by linarith [(abs_le.mp huj).1, (abs_le.mp huk).1, (abs_le.mp hui).2],
      by linarith [(abs_le.mp huj).2, (abs_le.mp huk).2, (abs_le.mp hui).1]⟩)).trans_eq (by ring)

private lemma est_term4_of_bounds {d : V → V → ℝ} {i j k : V} {u : V → ℝ} {ε δ : ℝ}
    (hdij : 0 < d i j) (hdik : 0 < d i k) (hsinε : 0 < Real.sin ε) (hsin_le : Real.sin ε ≤ 1)
    (hδ : 0 < δ) (hui : |u i| ≤ δ) (huj : |u j| ≤ δ) (huk : |u k| ≤ δ)
    (hs_ij_lt : Real.sinh (d i j / 2) ^ 2 < 1 / Real.sin ε ^ 2)
    (hs_ik_lt : Real.sinh (d i k / 2) ^ 2 < 1 / Real.sin ε ^ 2)
    (hC : |Real.cosh (hyperConformalScale u d i j / 2) *
          Real.cosh (hyperConformalScale u d i k / 2) /
          (Real.cosh (d i j / 2) * Real.cosh (d i k / 2)) - 1| <
        3 / Real.sin ε ^ 4 * (Real.exp (4 * δ) - 1)) :
    |4 * Real.sinh (d i j / 2) ^ 2 * Real.sinh (d i k / 2) ^ 2 /
          (Real.sinh (d i j) * Real.sinh (d i k)) -
        4 * Real.sinh (hyperConformalScale u d i j / 2) ^ 2 *
            Real.sinh (hyperConformalScale u d i k / 2) ^ 2 /
          (Real.sinh (hyperConformalScale u d i j) * Real.sinh (hyperConformalScale u d i k))| <
      4 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 := by
  obtain ⟨hsij_pos, hsik_pos, hCp_ge⟩ := sinh_half_pos_and_cosh_prod_ge u hdij hdik
  have hid := alg_term4 (Real.sinh (d i j / 2)) (Real.sinh (d i k / 2))
    (Real.cosh (d i j / 2)) (Real.cosh (d i k / 2))
    (Real.cosh (hyperConformalScale u d i j / 2)) (Real.cosh (hyperConformalScale u d i k / 2))
    (Real.exp ((u i + u j) / 2)) (Real.exp ((u i + u k) / 2))
    hsij_pos.ne' hsik_pos.ne' (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'
    (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'
  have hexp_t4 : Real.exp ((u i + u j) / 2) * Real.exp ((u i + u k) / 2) =
      Real.exp (u i + (u j + u k) / 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [← sinh_eq_two_sinh_half_mul_cosh_half (d i j),
    ← sinh_eq_two_sinh_half_mul_cosh_half (d i k),
    ← sinh_half_hyperConformalScale u d i j, ← sinh_half_hyperConformalScale u d i k,
    ← sinh_eq_two_sinh_half_mul_cosh_half (hyperConformalScale u d i j),
    ← sinh_eq_two_sinh_half_mul_cosh_half (hyperConformalScale u d i k), hexp_t4] at hid
  have hs_prod_lt : Real.sinh (d i j / 2) * Real.sinh (d i k / 2) < 1 / Real.sin ε ^ 2 := by
    have hsq : (Real.sinh (d i j / 2) * Real.sinh (d i k / 2)) ^ 2 <
        (1 / Real.sin ε ^ 2) ^ 2 := by
      rw [mul_pow, show (1 / Real.sin ε ^ 2) ^ 2 = (1 / Real.sin ε ^ 2) * (1 / Real.sin ε ^ 2) by
        ring]
      exact mul_lt_mul'' hs_ij_lt hs_ik_lt (sq_nonneg _) (sq_nonneg _)
    exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
  have hpre : Real.sinh (d i j / 2) * Real.sinh (d i k / 2) /
      (Real.cosh (hyperConformalScale u d i j / 2) *
        Real.cosh (hyperConformalScale u d i k / 2)) < 1 / Real.sin ε ^ 2 :=
    (div_le_self (mul_pos hsij_pos hsik_pos).le hCp_ge).trans_lt hs_prod_lt
  rw [hid, abs_mul, abs_of_pos (by positivity)]
  exact (scale_diff_bound (by positivity) hpre hsinε hsin_le hδ hC
    (abs_le.mpr ⟨by linarith [(abs_le.mp hui).1, (abs_le.mp huj).1, (abs_le.mp huk).1],
      by linarith [(abs_le.mp hui).2, (abs_le.mp huj).2, (abs_le.mp huk).2]⟩)).trans_eq (by ring)

/-- Quantitative cosine-perturbation bound under hyperbolic vertex scaling: when `(i, j, k)` has
positive symmetric edge lengths satisfying strict triangle inequalities with angles `≥ ε > 0`,
`hyperConformalScale u d` is admissible on `(i, j, k)`, and `|u r| ≤ δ` (`δ > 0`),
$|\cos\theta_i - \cos\hat{\theta}_i| < \frac{10 (e^{4\delta} - 1)}{\sin^6 \varepsilon}$. -/
theorem abs_cos_phTriAngle_hyperConformalScale_sub_lt {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V} {u : V → ℝ}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k)
    (hadm_u : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k])
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hθi : ε ≤ phTriAngle d i j k) (hθj : ε ≤ phTriAngle d j i k)
    (hθk : ε ≤ phTriAngle d k i j)
    (hui : |u i| ≤ δ) (huj : |u j| ≤ δ) (huk : |u k| ≤ δ) :
    |Real.cos (phTriAngle d i j k) -
        Real.cos (phTriAngle (hyperConformalScale u d) i j k)| <
      10 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 := by
  obtain ⟨_, _, _, _, _, _, hsum, hcos_d⟩ :=
    phTriAngle_bounds_of_strictTri hd_symm hdjk hdik hdij htri₁ htri₂ htri₃
  have hcos_du : Real.cos (phTriAngle (hyperConformalScale u d) i j k) =
      phCosAngle (hyperConformalScale u d) i j k := by
    rw [phTriAngle_hyperConformalScale_eq_hyperAngle hdjk.le hdik.le hdij.le u,
      hadm_u.cos_hyperAngle 0,
      phCosAngle_hyperConformalScale_eq_hyperCosAngle hdjk.le hdik.le hdij.le u]
  rw [hcos_d, hcos_du, phCosAngle_def, phCosAngle_def,
    four_term_cos_diff_identity (d i j) (d i k) (d j k)
      (hyperConformalScale u d i j) (hyperConformalScale u d i k) (hyperConformalScale u d j k)
      hdij hdik (hyperConformalScale_pos u hdij) (hyperConformalScale_pos u hdik)]
  have hsinε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hsin_le : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hs_ij_lt := sinh_half_sq_lt_inv_sin_sq hd_symm hdjk hdik hdij htri₁ htri₂ htri₃
    hε hθi hθj hθk
  have hs_ik_lt := sinh_half_sq_lt_inv_sin_sq (i := i) (j := k) (k := j) hd_symm
    (by rwa [hd_symm k j]) hdij hdik
    (by linarith [hd_symm k j]) (by linarith [hd_symm k j]) (by linarith [hd_symm k j]) hε
    (by rwa [phTriAngle_swap_23 (hd_symm k j)]) hθk hθj
  have hrat_ij := sinh_half_sq_div_sinh_half_sq_lt hd_symm hdjk hdik hdij htri₁ htri₂ htri₃
    hε hθi hθj hθk
  have hrat_ik := sinh_half_sq_div_sinh_half_sq_lt (i := i) (j := k) (k := j) hd_symm
    (by rwa [hd_symm k j]) hdij hdik
    (by linarith [hd_symm k j]) (by linarith [hd_symm k j]) (by linarith [hd_symm k j]) hε
    (by rwa [phTriAngle_swap_23 (hd_symm k j)]) hθk hθj
  have hrat_jk_ij : Real.sinh (d j k / 2) ^ 2 / Real.sinh (d i j / 2) ^ 2 < 1 / Real.sin ε ^ 2 := by
    have h0 := sinh_half_sq_div_sinh_half_sq_lt (i := j) (j := k) (k := i) hd_symm
      (by rwa [hd_symm k i]) (by rwa [hd_symm j i]) hdjk
      (by linarith [hd_symm k i, hd_symm j i]) (by linarith [hd_symm k i, hd_symm j i])
      (by linarith [hd_symm k i, hd_symm j i]) hε (by rwa [phTriAngle_swap_23 (hd_symm k i)])
      (by rwa [phTriAngle_swap_23 (hd_symm j i)]) hθi
    rwa [hd_symm j i] at h0
  have hrat_jk_ik : Real.sinh (d j k / 2) ^ 2 / Real.sinh (d i k / 2) ^ 2 < 1 / Real.sin ε ^ 2 := by
    have h0 := sinh_half_sq_div_sinh_half_sq_lt (i := k) (j := j) (k := i) hd_symm
      (by rwa [hd_symm j i]) (by rwa [hd_symm k i]) (by rwa [hd_symm k j])
      (by linarith [hd_symm j i, hd_symm k i, hd_symm k j])
      (by linarith [hd_symm j i, hd_symm k i, hd_symm k j])
      (by linarith [hd_symm j i, hd_symm k i, hd_symm k j]) hε
      (by rwa [phTriAngle_swap_23 (hd_symm j i)]) (by rwa [phTriAngle_swap_23 (hd_symm k i)])
      (by rwa [phTriAngle_swap_23 (hd_symm k j)])
    rwa [hd_symm k j, hd_symm k i] at h0
  have hexp_pos : 0 < Real.exp (4 * δ) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 4 * δ)]
  have hinv_sq : 1 / Real.sin ε ^ 2 ≤ 1 / Real.sin ε ^ 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hsinε) (pow_pos hsinε 4)]
    nlinarith [sq_pos_of_pos hsinε, Real.sin_sq_le_one ε]
  have hs_prod_lt : Real.sinh (d i j / 2) ^ 2 * Real.sinh (d i k / 2) ^ 2 <
      1 / Real.sin ε ^ 4 := by
    have hmul := mul_lt_mul'' hs_ij_lt hs_ik_lt (sq_nonneg _) (sq_nonneg _)
    rwa [show (1 / Real.sin ε ^ 2) * (1 / Real.sin ε ^ 2) = 1 / Real.sin ε ^ 4 by ring] at hmul
  have hC : |Real.cosh (hyperConformalScale u d i j / 2) *
        Real.cosh (hyperConformalScale u d i k / 2) /
        (Real.cosh (d i j / 2) * Real.cosh (d i k / 2)) - 1| <
      3 / Real.sin ε ^ 4 * (Real.exp (4 * δ) - 1) := by
    have h1t : Real.cosh (hyperConformalScale u d i j / 2) ^ 2 =
        1 + Real.exp (u i + u j) * Real.sinh (d i j / 2) ^ 2 := by
      have h := Real.cosh_sq_sub_sinh_sq (hyperConformalScale u d i j / 2)
      rw [sinh_half_hyperConformalScale, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
        show 2 * ((u i + u j) / 2) = u i + u j by ring] at h
      linarith
    have h2t : Real.cosh (hyperConformalScale u d i k / 2) ^ 2 =
        1 + Real.exp (u i + u k) * Real.sinh (d i k / 2) ^ 2 := by
      have h := Real.cosh_sq_sub_sinh_sq (hyperConformalScale u d i k / 2)
      rw [sinh_half_hyperConformalScale, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
        show 2 * ((u i + u k) / 2) = u i + u k by ring] at h
      linarith
    have he12 : |Real.exp (u i + u j) - 1| ≤ Real.exp (4 * δ) - 1 :=
      abs_exp_sub_one_le_exp_sub_one (by linarith) (abs_le.mpr
        ⟨by linarith [(abs_le.mp hui).1, (abs_le.mp huj).1],
         by linarith [(abs_le.mp hui).2, (abs_le.mp huj).2]⟩)
    have he13 : |Real.exp (u i + u k) - 1| ≤ Real.exp (4 * δ) - 1 :=
      abs_exp_sub_one_le_exp_sub_one (by linarith) (abs_le.mpr
        ⟨by linarith [(abs_le.mp hui).1, (abs_le.mp huk).1],
         by linarith [(abs_le.mp hui).2, (abs_le.mp huk).2]⟩)
    have he23 : |Real.exp (u i + u j) * Real.exp (u i + u k) - 1| ≤ Real.exp (4 * δ) - 1 := by
      rw [← Real.exp_add]
      exact abs_exp_sub_one_le_exp_sub_one (by linarith) (abs_le.mpr
        ⟨by linarith [(abs_le.mp hui).1, (abs_le.mp huj).1, (abs_le.mp huk).1],
         by linarith [(abs_le.mp hui).2, (abs_le.mp huj).2, (abs_le.mp huk).2]⟩)
    have hb := cosh_ratio_sub_one_bound (Real.one_le_cosh _) (Real.one_le_cosh _)
      (Real.one_le_cosh _) (Real.one_le_cosh _)
      (by linear_combination Real.cosh_sq_sub_sinh_sq (d i j / 2))
      (by linear_combination Real.cosh_sq_sub_sinh_sq (d i k / 2))
      h1t h2t rfl (sq_nonneg _) (sq_nonneg _) hs_ij_lt hs_ik_lt hinv_sq hs_prod_lt
      he12 he13 he23 hexp_pos
    rwa [show 3 * (1 / Real.sin ε ^ 4) * (Real.exp (4 * δ) - 1) =
      3 / Real.sin ε ^ 4 * (Real.exp (4 * δ) - 1) by ring] at hb
  have term1 := est_term1_of_bounds hdij hdik hsinε hsin_le hδ huj huk hrat_ij hC
  have term2 :
      |2 * Real.sinh (d i k / 2) ^ 2 / (Real.sinh (d i j) * Real.sinh (d i k)) -
        2 * Real.sinh (hyperConformalScale u d i k / 2) ^ 2 /
          (Real.sinh (hyperConformalScale u d i j) * Real.sinh (hyperConformalScale u d i k))| <
      2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 5 := by
    have hC' : |Real.cosh (hyperConformalScale u d i k / 2) *
          Real.cosh (hyperConformalScale u d i j / 2) /
          (Real.cosh (d i k / 2) * Real.cosh (d i j / 2)) - 1| <
        3 / Real.sin ε ^ 4 * (Real.exp (4 * δ) - 1) := by
      simpa only [mul_comm (Real.cosh (hyperConformalScale u d i k / 2)),
        mul_comm (Real.cosh (d i k / 2))] using hC
    simpa only [mul_comm (Real.sinh (d i k)) (Real.sinh (d i j)),
      mul_comm (Real.sinh (hyperConformalScale u d i k)) (Real.sinh (hyperConformalScale u d i j))]
      using est_term1_of_bounds hdik hdij hsinε hsin_le hδ huk huj hrat_ik hC'
  have term3 := est_term3_of_bounds hdij hdik hsinε hsin_le hδ hui huj huk
    hrat_jk_ij hrat_jk_ik hC
  have term4 := est_term4_of_bounds hdij hdik hsinε hsin_le hδ hui huj huk
    hs_ij_lt hs_ik_lt hC
  have h5_le_6 : 2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 5 ≤
      2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 := by
    rw [div_le_div_iff₀ (pow_pos hsinε 5) (pow_pos hsinε 6)]
    have hsp : 0 ≤ 2 * (Real.exp (4 * δ) - 1) * Real.sin ε ^ 5 := by positivity
    nlinarith [hsp, hsin_le]
  have htri4 : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ + x₂ - x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
    fun x₁ x₂ x₃ x₄ ↦ by
      calc |x₁ + x₂ - x₃ + x₄| ≤ |x₁ + x₂ - x₃| + |x₄| := abs_add_le _ _
        _ ≤ (|x₁ + x₂| + |-x₃|) + |x₄| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (|x₁| + |x₂| + |x₃|) + |x₄| := by
            rw [abs_neg]; exact add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ = |x₁| + |x₂| + |x₃| + |x₄| := by ring
  have hsum_le : 2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 5 +
        2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 5 +
        2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 +
        4 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 ≤
      10 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 := by
    calc 2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 5 +
          2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 5 +
          2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 +
          4 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6
        ≤ 2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 +
          2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 +
          2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 +
          4 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 :=
            add_le_add (add_le_add (add_le_add h5_le_6 h5_le_6) le_rfl) le_rfl
      _ = 10 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 := by ring
  calc |_ + _ - _ + _| ≤ _ := htri4 _ _ _ _
    _ < 2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 5 +
        2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 5 +
        2 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 +
        4 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 :=
          add_lt_add (add_lt_add (add_lt_add term1 term2) term3) term4
    _ ≤ 10 * (Real.exp (4 * δ) - 1) / Real.sin ε ^ 6 := hsum_le

private lemma exp_four_yamabeAngleDelta_sub_one {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < Real.pi / 3) :
    Real.exp (4 * yamabeAngleDelta ε) - 1 = Real.sin ε ^ 6 / 10 * (1 - Real.cos (ε / 8)) := by
  rw [yamabeAngleDelta_of_mem_Ioo hε0 hεπ, show 4 * ((1 / 4 : ℝ) * _) = _ by ring]
  have hsin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  have hcos_lt : Real.cos (ε / 8) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
  have hpos : 0 < 1 + Real.sin ε ^ 6 / 10 * (1 - Real.cos (ε / 8)) := by
    have : 0 < 1 - Real.cos (ε / 8) := sub_pos.mpr hcos_lt
    positivity
  rw [Real.exp_log hpos]
  ring

private lemma abs_phTriAngle_sub_le_of_admissible {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V} {u : V → ℝ}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k)
    (hadm_u : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k])
    {ε : ℝ} (hε : 0 < ε) (hθi : ε ≤ phTriAngle d i j k)
    (hθj : ε ≤ phTriAngle d j i k) (hθk : ε ≤ phTriAngle d k i j)
    (hui : |u i| ≤ yamabeAngleDelta ε) (huj : |u j| ≤ yamabeAngleDelta ε)
    (huk : |u k| ≤ yamabeAngleDelta ε) :
    |phTriAngle (hyperConformalScale u d) i j k - phTriAngle d i j k| ≤ ε / 8 := by
  obtain ⟨hθi0, hθiπ, _, _, _, _, hsum, _⟩ :=
    phTriAngle_bounds_of_strictTri hd_symm hdjk hdik hdij htri₁ htri₂ htri₃
  have hεπ : ε < Real.pi / 3 := by linarith
  have hsinε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hcos_lt := abs_cos_phTriAngle_hyperConformalScale_sub_lt hd_symm hdjk hdik hdij
    htri₁ htri₂ htri₃ hadm_u hε (yamabeAngleDelta_pos ε) hθi hθj hθk hui huj huk
  have hbound : 10 * (Real.exp (4 * yamabeAngleDelta ε) - 1) / Real.sin ε ^ 6 =
      1 - Real.cos (ε / 8) := by
    rw [exp_four_yamabeAngleDelta_sub_one hε hεπ]
    field_simp [hsinε.ne']
  rw [hbound] at hcos_lt
  have hθu_0 : 0 ≤ phTriAngle (hyperConformalScale u d) i j k := by
    rw [phTriAngle_hyperConformalScale_eq_hyperAngle hdjk.le hdik.le hdij.le u]
    exact (hyperAngle_pos hadm_u 0).le
  have hθu_π : phTriAngle (hyperConformalScale u d) i j k ≤ Real.pi := by
    rw [phTriAngle_hyperConformalScale_eq_hyperAngle hdjk.le hdik.le hdij.le u]
    exact (hyperAngle_lt_pi hadm_u 0).le
  rw [abs_sub_comm]
  exact abs_sub_le_of_one_sub_cos_le hθi0.le hθiπ.le hθu_0 hθu_π (by linarith) hcos_lt.le

private lemma admissible_perm_12 {d : V → V → ℝ} (hd_symm : ∀ a b : V, d a b = d b a)
    {i j k : V} {u : V → ℝ} (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k]) :
    IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d j i k) ![u j, u i, u k] := by
  rw [isHyperTriAdmissible_zero_phTriEta_iff hdik hdjk (hd_symm i j ▸ hdij)]
  obtain ⟨a1, a2, a3⟩ := (isHyperTriAdmissible_zero_phTriEta_iff hdjk hdik hdij u).mp hadm
  rw [hyperConformalScale_symm hd_symm u j i]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma admissible_perm_rot {d : V → V → ℝ} (hd_symm : ∀ a b : V, d a b = d b a)
    {i j k : V} {u : V → ℝ} (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k]) :
    IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d k i j) ![u k, u i, u j] := by
  rw [isHyperTriAdmissible_zero_phTriEta_iff hdij (hd_symm j k ▸ hdjk) (hd_symm i k ▸ hdik)]
  obtain ⟨a1, a2, a3⟩ := (isHyperTriAdmissible_zero_phTriEta_iff hdjk hdik hdij u).mp hadm
  rw [hyperConformalScale_symm hd_symm u k i, hyperConformalScale_symm hd_symm u k j]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Continuity along `s ↦ s • u` preserves single-triangle hyperbolic admissibility whenever
`(i, j, k)` has positive symmetric edge lengths satisfying strict triangle inequalities, all three
interior angles are `≥ ε > 0`, and `|u r| ≤ yamabeAngleDelta ε` for `r ∈ {i, j, k}`. -/
theorem isHyperTriAdmissible_hyperConformalScale_of_le_delta {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k) {ε : ℝ} (hε : 0 < ε)
    (hθi : ε ≤ phTriAngle d i j k) (hθj : ε ≤ phTriAngle d j i k)
    (hθk : ε ≤ phTriAngle d k i j) {u : V → ℝ}
    (hui : |u i| ≤ yamabeAngleDelta ε) (huj : |u j| ≤ yamabeAngleDelta ε)
    (huk : |u k| ≤ yamabeAngleDelta ε) :
    IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] := by
  have hadm := admissible_zero_of_strictTri hdjk hdik hdij htri₁ htri₂ htri₃
  let γc : ℝ → Fin 3 → ℝ := fun s ↦ (max 0 (min s 1)) • ![u i, u j, u k]
  let ε₀ : Fin 3 → ℝ := fun _ ↦ 0
  let η := phTriEta d i j k
  have hstruct : HyperTriStructCond ε₀ η := hyperTriStructCond_zero_phTriEta hdjk hdik hdij
  have hγc_cont : Continuous γc :=
    (continuous_const.max (continuous_id.min continuous_const)).smul continuous_const
  let A : Set ℝ := {s : ℝ | IsHyperTriAdmissible ε₀ η (γc s)}
  have h0_mem : (0 : ℝ) ∈ A := by
    have hz : max (0 : ℝ) (min 0 1) = 0 := by norm_num
    have hz_vec : (0 : ℝ) • ![u i, u j, u k] = ![0, 0, 0] := by ext m; fin_cases m <;> simp
    change IsHyperTriAdmissible ε₀ η ((max 0 (min 0 1)) • ![u i, u j, u k])
    rw [hz, hz_vec]
    exact hadm
  have hA_open : IsOpen A :=
    (isOpen_hyperTriAdmissible (fun _ ↦ Or.inl rfl) η).preimage hγc_cont
  have hangle_bound : ∀ s ∈ A, ∀ r : Fin 3, 7 * ε / 8 ≤ hyperAngle ε₀ η (γc s) r := by
    intro s hadm_s r
    set t : ℝ := max 0 (min s 1)
    have ht_abs : |t| ≤ 1 := abs_le.mpr
      ⟨by linarith [le_max_left (0 : ℝ) (min s 1)], max_le zero_le_one (min_le_right s 1)⟩
    have hsmul_le : ∀ {x : ℝ}, |x| ≤ yamabeAngleDelta ε → |t * x| ≤ yamabeAngleDelta ε :=
      fun hx ↦ by
        rw [abs_mul]; exact (mul_le_mul ht_abs hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hγs_eq : γc s = ![(t • u) i, (t • u) j, (t • u) k] := by ext m; fin_cases m <;> rfl
    have hadm_tu : IsHyperTriAdmissible ε₀ η ![(t • u) i, (t • u) j, (t • u) k] :=
      hγs_eq ▸ hadm_s
    have hlen : hyperEdgeLen ε₀ η ![(t • u) i, (t • u) j, (t • u) k] =
        ![hyperConformalScale (t • u) d j k, hyperConformalScale (t • u) d i k,
          hyperConformalScale (t • u) d i j] :=
      hyperEdgeLen_zero_phTriEta hdjk.le hdik.le hdij.le (t • u)
    fin_cases r <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hab := abs_phTriAngle_sub_le_of_admissible hd_symm hdjk hdik hdij htri₁ htri₂ htri₃
        hadm_tu hε hθi hθj hθk (hsmul_le hui) (hsmul_le huj) (hsmul_le huk)
      have h_eq : phTriAngle (hyperConformalScale (t • u) d) i j k = hyperAngle ε₀ η (γc s) 0 := by
        rw [hγs_eq]; exact phTriAngle_hyperConformalScale_eq_hyperAngle hdjk.le hdik.le hdij.le _
      rw [← h_eq]; linarith [(abs_le.mp hab).1]
    · have hab := abs_phTriAngle_sub_le_of_admissible hd_symm hdik hdjk (hd_symm i j ▸ hdij)
        (by linarith [hd_symm j i]) (by linarith [hd_symm j i]) (by linarith [hd_symm j i])
        (admissible_perm_12 hd_symm hdjk hdik hdij hadm_tu) hε hθj hθi
        (by rwa [phTriAngle_swap_23 (hd_symm j i)]) (hsmul_le huj) (hsmul_le hui) (hsmul_le huk)
      have h_eq : phTriAngle (hyperConformalScale (t • u) d) j i k = hyperAngle ε₀ η (γc s) 1 := by
        rw [phTriAngle_def, hγs_eq, hyperAngle_def, hyperCosAngle_def, hlen, phCosAngle_def,
          hyperConformalScale_symm hd_symm (t • u) j i]
        simp only [triNext_one, triPrev_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [← h_eq]; linarith [(abs_le.mp hab).1]
    · have hab := abs_phTriAngle_sub_le_of_admissible hd_symm hdij (hd_symm j k ▸ hdjk)
        (hd_symm i k ▸ hdik) (by linarith [hd_symm k j, hd_symm k i])
        (by linarith [hd_symm k j, hd_symm k i]) (by linarith [hd_symm k j, hd_symm k i])
        (admissible_perm_rot hd_symm hdjk hdik hdij hadm_tu) hε hθk
        (by rwa [phTriAngle_swap_23 (hd_symm k j)]) (by rwa [phTriAngle_swap_23 (hd_symm k i)])
        (hsmul_le huk) (hsmul_le hui) (hsmul_le huj)
      have h_eq : phTriAngle (hyperConformalScale (t • u) d) k i j = hyperAngle ε₀ η (γc s) 2 := by
        rw [phTriAngle_def, hγs_eq, hyperAngle_def, hyperCosAngle_def, hlen, phCosAngle_def,
          hyperConformalScale_symm hd_symm (t • u) k i,
          hyperConformalScale_symm hd_symm (t • u) k j]
        simp only [triNext_two, triPrev_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        congr 1; ring
      rw [← h_eq]; linarith [(abs_le.mp hab).1]
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ A := by
    refine isPreconnected_Icc.subset_of_closure_inter_subset hA_open
      ⟨0, ⟨le_rfl, zero_le_one⟩, h0_mem⟩ ?_
    rintro s ⟨hs_cl, _⟩
    by_contra hnot
    have hs_valid : HyperParamValid ε₀ (γc s) := fun _ h ↦ absurd h zero_ne_one
    obtain ⟨q, _, hq_mem⟩ := exists_mem_hyperDegenRegion_of_not_admissible hstruct hs_valid hnot
    let r : Fin 3 := triNext q
    have hzero_ext : hyperAngleExt ε₀ η (γc s) r = 0 :=
      hyperAngleExt_of_mem_degenRegion_of_ne hstruct hq_mem (triNext_ne_self q)
    have hcont : Continuous (fun t : ℝ ↦ hyperAngleExt ε₀ η (γc t) r) :=
      (continuousOn_hyperAngleExt hstruct r).comp_continuous hγc_cont fun _ _ h ↦
        absurd h zero_ne_one
    have hs_neBot : (𝓝[A] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs_cl
    have h_ev : ∀ᶠ t in 𝓝[A] s, 7 * ε / 8 ≤ hyperAngleExt ε₀ η (γc t) r := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hyperAngleExt_of_admissible ht r]
      exact hangle_bound t ht r
    have htend : Tendsto (fun t : ℝ ↦ hyperAngleExt ε₀ η (γc t) r) (𝓝[A] s) (𝓝 0) := by
      rw [← hzero_ext]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    linarith [ge_of_tendsto htend h_ev]
  have h1 : (1 : ℝ) ∈ A := hIcc_sub ⟨zero_le_one, le_rfl⟩
  change IsHyperTriAdmissible ε₀ η ((max 0 (min 1 1)) • ![u i, u j, u k]) at h1
  have h1_val : max (0 : ℝ) (min 1 1) = 1 := by norm_num
  rwa [h1_val, one_smul] at h1

/-- Explicit persistence of all three strict hyperbolic triangle inequalities on `(i, j, k)` under
`hyperConformalScale u d` whenever `|u r| ≤ yamabeAngleDelta ε` for `r ∈ {i, j, k}`. -/
theorem hyperConformalScale_triangle_ineq_of_le_delta {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k) {ε : ℝ} (hε : 0 < ε)
    (hθi : ε ≤ phTriAngle d i j k) (hθj : ε ≤ phTriAngle d j i k)
    (hθk : ε ≤ phTriAngle d k i j) {u : V → ℝ}
    (hui : |u i| ≤ yamabeAngleDelta ε) (huj : |u j| ≤ yamabeAngleDelta ε)
    (huk : |u k| ≤ yamabeAngleDelta ε) :
    hyperConformalScale u d j k <
        hyperConformalScale u d i j + hyperConformalScale u d i k ∧
      hyperConformalScale u d i k <
        hyperConformalScale u d i j + hyperConformalScale u d j k ∧
      hyperConformalScale u d i j <
        hyperConformalScale u d i k + hyperConformalScale u d j k := by
  have hadm := isHyperTriAdmissible_hyperConformalScale_of_le_delta hd_symm hdjk hdik hdij
    htri₁ htri₂ htri₃ hε hθi hθj hθk hui huj huk
  obtain ⟨a1, a2, a3⟩ := (isHyperTriAdmissible_zero_phTriEta_iff hdjk hdik hdij u).mp hadm
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Single-triangle uniform angle perturbation bound: if `(i, j, k)` has positive symmetric edge
lengths satisfying strict triangle inequalities, all three interior angles are `≥ ε > 0`, and
`|u i|, |u j|, |u k| ≤ yamabeAngleDelta ε`, then
`|\hat{\theta}_i - \theta_i| \le \varepsilon / 8`. -/
theorem abs_phTriAngle_hyperConformalScale_sub_le {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k) {ε : ℝ} (hε : 0 < ε)
    (hθi : ε ≤ phTriAngle d i j k) (hθj : ε ≤ phTriAngle d j i k)
    (hθk : ε ≤ phTriAngle d k i j) {u : V → ℝ}
    (hui : |u i| ≤ yamabeAngleDelta ε) (huj : |u j| ≤ yamabeAngleDelta ε)
    (huk : |u k| ≤ yamabeAngleDelta ε) :
    |phTriAngle (hyperConformalScale u d) i j k - phTriAngle d i j k| ≤ ε / 8 :=
  abs_phTriAngle_sub_le_of_admissible hd_symm hdjk hdik hdij htri₁ htri₂ htri₃
    (isHyperTriAdmissible_hyperConformalScale_of_le_delta hd_symm hdjk hdik hdij
      htri₁ htri₂ htri₃ hε hθi hθj hθk hui huj huk)
    hε hθi hθj hθk hui huj huk

/-- Uniform angle perturbation bound across all three corners of `(i, j, k)` whenever `u : V → ℝ`
satisfies `∀ v, |u v| ≤ yamabeAngleDelta ε`. -/
theorem abs_phTriAngle_hyperConformalScale_sub_le_of_forall {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k) {ε : ℝ} (hε : 0 < ε)
    (hθi : ε ≤ phTriAngle d i j k) (hθj : ε ≤ phTriAngle d j i k)
    (hθk : ε ≤ phTriAngle d k i j) {u : V → ℝ}
    (hu : ∀ v : V, |u v| ≤ yamabeAngleDelta ε) :
    IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] ∧
      |phTriAngle (hyperConformalScale u d) i j k - phTriAngle d i j k| ≤ ε / 8 ∧
      |phTriAngle (hyperConformalScale u d) j i k - phTriAngle d j i k| ≤ ε / 8 ∧
      |phTriAngle (hyperConformalScale u d) k i j - phTriAngle d k i j| ≤ ε / 8 :=
  ⟨isHyperTriAdmissible_hyperConformalScale_of_le_delta hd_symm hdjk hdik hdij
      htri₁ htri₂ htri₃ hε hθi hθj hθk (hu i) (hu j) (hu k),
    abs_phTriAngle_hyperConformalScale_sub_le hd_symm hdjk hdik hdij
      htri₁ htri₂ htri₃ hε hθi hθj hθk (hu i) (hu j) (hu k),
    abs_phTriAngle_hyperConformalScale_sub_le hd_symm hdik hdjk
      (hd_symm i j ▸ hdij) (by linarith [hd_symm j i])
      (by linarith [hd_symm j i]) (by linarith [hd_symm j i])
      hε hθj hθi (by rwa [phTriAngle_swap_23 (hd_symm j i)]) (hu j) (hu i) (hu k),
    abs_phTriAngle_hyperConformalScale_sub_le hd_symm hdij (hd_symm j k ▸ hdjk)
      (hd_symm i k ▸ hdik) (by linarith [hd_symm k j, hd_symm k i])
      (by linarith [hd_symm k j, hd_symm k i]) (by linarith [hd_symm k j, hd_symm k i])
      hε hθk (by rwa [phTriAngle_swap_23 (hd_symm k j)])
      (by rwa [phTriAngle_swap_23 (hd_symm k i)]) (hu k) (hu i) (hu j)⟩

/-- Angle lower bound `7 * ε / 8 ≤ phTriAngle (hyperConformalScale u d) i j k` under conformal
factors bounded by `yamabeAngleDelta ε`. -/
theorem seven_eighths_mul_le_phTriAngle_hyperConformalScale {d : V → V → ℝ}
    (hd_symm : ∀ a b : V, d a b = d b a) {i j k : V}
    (hdjk : 0 < d j k) (hdik : 0 < d i k) (hdij : 0 < d i j)
    (htri₁ : d j k < d i j + d i k) (htri₂ : d i k < d i j + d j k)
    (htri₃ : d i j < d i k + d j k) {ε : ℝ} (hε : 0 < ε)
    (hθi : ε ≤ phTriAngle d i j k) (hθj : ε ≤ phTriAngle d j i k)
    (hθk : ε ≤ phTriAngle d k i j) {u : V → ℝ}
    (hui : |u i| ≤ yamabeAngleDelta ε) (huj : |u j| ≤ yamabeAngleDelta ε)
    (huk : |u k| ≤ yamabeAngleDelta ε) :
    7 * ε / 8 ≤ phTriAngle (hyperConformalScale u d) i j k := by
  have hab := abs_phTriAngle_hyperConformalScale_sub_le hd_symm hdjk hdik hdij
    htri₁ htri₂ htri₃ hε hθi hθj hθk hui huj huk
  linarith [(abs_le.mp hab).1]

/-- Existential single-triangle uniform angle perturbation lemma: for any `ε > 0`, there exists a
constant `δ > 0` depending only on `ε` such that for every hyperbolic triangle `(i, j, k)` with
interior angles `≥ ε` and every `u : V → ℝ` satisfying `∀ v, |u v| ≤ δ`, the conformally scaled
metric `hyperConformalScale u d` remains strictly nondegenerate and each interior angle changes by
at most `ε / 8`. -/
theorem exists_delta_abs_phTriAngle_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {d : V → V → ℝ}, (∀ a b : V, d a b = d b a) →
      ∀ {i j k : V}, 0 < d j k → 0 < d i k → 0 < d i j →
        d j k < d i j + d i k → d i k < d i j + d j k → d i j < d i k + d j k →
        ε ≤ phTriAngle d i j k → ε ≤ phTriAngle d j i k → ε ≤ phTriAngle d k i j →
        ∀ {u : V → ℝ}, (∀ v : V, |u v| ≤ δ) →
          IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] ∧
            |phTriAngle (hyperConformalScale u d) i j k - phTriAngle d i j k| ≤ ε / 8 ∧
            |phTriAngle (hyperConformalScale u d) j i k - phTriAngle d j i k| ≤ ε / 8 ∧
            |phTriAngle (hyperConformalScale u d) k i j - phTriAngle d k i j| ≤ ε / 8 :=
  ⟨yamabeAngleDelta ε, yamabeAngleDelta_pos ε,
    fun {_} hd_symm {_ _ _} hdjk hdik hdij htri₁ htri₂ htri₃ hθi hθj hθk {_} hu ↦
      abs_phTriAngle_hyperConformalScale_sub_le_of_forall hd_symm hdjk hdik hdij
        htri₁ htri₂ htri₃ hε hθi hθj hθk hu⟩

/-! #### Surface-Level Persistence of Uniform Nondegeneracy -/

/-- Surface-level persistence of uniform nondegeneracy: if `d₀` is `ε`-uniformly nondegenerate on
`T` and `∀ v, |u v| ≤ yamabeAngleDelta ε`, then `hyperConformalScale u d₀` is `(7 * ε / 8)`-
uniformly nondegenerate on `T`. -/
theorem isHyperUniformlyNondegenerate_hyperConformalScale_of_le_delta
    {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ} {ε : ℝ}
    (hd₀ : IsHyperUniformlyNondegenerate T d₀ ε) {u : V → ℝ}
    (hu : ∀ v : V, |u v| ≤ yamabeAngleDelta ε) :
    IsHyperUniformlyNondegenerate T (hyperConformalScale u d₀) (7 * ε / 8) := by
  obtain ⟨hd, hε, hang⟩ := isHyperUniformlyNondegenerate_iff.mp hd₀
  have hph : IsPHMetric T (hyperConformalScale u d₀) := by
    rw [isPHMetric_iff]
    refine ⟨hyperConformalScale_symm hd.symm u,
      fun i j hadj ↦ hyperConformalScale_pos u (hd.pos_of_adj hadj),
      fun i j k htri ↦ ?_⟩
    exact (hyperConformalScale_triangle_ineq_of_le_delta hd.symm
      (hd.pos_23 htri) (hd.pos_13 htri) (hd.pos_12 htri)
      (hd.triangle_ineq htri)
      (by have h := hd.triangle_ineq htri.swap_12; rwa [hd.symm j i] at h)
      (by have h := hd.triangle_ineq htri.rot'; rwa [hd.symm k i, hd.symm k j] at h)
      hε (hang i j k htri) (hang j i k htri.swap_12) (hang k i j htri.rot')
      (hu i) (hu j) (hu k)).1
  rw [isHyperUniformlyNondegenerate_iff]
  refine ⟨hph, by positivity, fun i j k htri ↦ ?_⟩
  exact seven_eighths_mul_le_phTriAngle_hyperConformalScale hd.symm
    (hd.pos_23 htri) (hd.pos_13 htri) (hd.pos_12 htri)
    (hd.triangle_ineq htri)
    (by have h := hd.triangle_ineq htri.swap_12; rwa [hd.symm j i] at h)
    (by have h := hd.triangle_ineq htri.rot'; rwa [hd.symm k i, hd.symm k j] at h)
    hε (hang i j k htri) (hang j i k htri.swap_12) (hang k i j htri.rot')
    (hu i) (hu j) (hu k)

/-- Every conformal scaling of an `ε`-uniformly nondegenerate PH metric by `u` with
`∀ v, |u v| ≤ yamabeAngleDelta ε` remains a PH metric on `T`. -/
theorem isPHMetric_hyperConformalScale_of_le_delta
    {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ} {ε : ℝ}
    (hd₀ : IsHyperUniformlyNondegenerate T d₀ ε) {u : V → ℝ}
    (hu : ∀ v : V, |u v| ≤ yamabeAngleDelta ε) :
    IsPHMetric T (hyperConformalScale u d₀) :=
  (isHyperUniformlyNondegenerate_iff.mp
    (isHyperUniformlyNondegenerate_hyperConformalScale_of_le_delta hd₀ hu)).1

/-- On every triangle of an `ε`-uniformly nondegenerate PH metric `d₀`, scaling by `u` with
`∀ v, |u v| ≤ yamabeAngleDelta ε` perturbs each interior angle by at most `ε / 8`. -/
theorem abs_phTriAngle_sub_le_of_isHyperUniformlyNondegenerate
    {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ} {ε : ℝ}
    (hd₀ : IsHyperUniformlyNondegenerate T d₀ ε) {u : V → ℝ}
    (hu : ∀ v : V, |u v| ≤ yamabeAngleDelta ε) {i j k : V} (htri : IsTriangle T i j k) :
    |phTriAngle (hyperConformalScale u d₀) i j k - phTriAngle d₀ i j k| ≤ ε / 8 := by
  obtain ⟨hd, hε, hang⟩ := isHyperUniformlyNondegenerate_iff.mp hd₀
  exact abs_phTriAngle_hyperConformalScale_sub_le hd.symm
    (hd.pos_23 htri) (hd.pos_13 htri) (hd.pos_12 htri)
    (hd.triangle_ineq htri)
    (by have h := hd.triangle_ineq htri.swap_12; rwa [hd.symm j i] at h)
    (by have h := hd.triangle_ineq htri.rot'; rwa [hd.symm k i, hd.symm k j] at h)
    hε (hang i j k htri) (hang j i k htri.swap_12) (hang k i j htri.rot')
    (hu i) (hu j) (hu k)

end UniformAnglePerturbation

/-! ### 4. Uniform Angle, Tangent, and Cotangent Bounds for Curvature Variations -/

section AngleAndCotangentBounds

variable {V : Type*}

/-- Two-sided angle-combination bound
$2\eta - \frac{\pi}{2} < \frac{\theta_i + \theta_j - \theta_k}{2} < \frac{\pi}{2} - \eta$ on any
triangle of a PH metric whose three interior angles are at least `η > 0`. -/
theorem half_add_sub_opp_mem_Ioo {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) {η : ℝ}
    (hθi : η ≤ phTriAngle d i j k) (hθj : η ≤ phTriAngle d j i k)
    (hθk : η ≤ phTriAngle d k i j) :
    2 * η - Real.pi / 2 < (phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2 ∧
      (phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2 < Real.pi / 2 - η := by
  have hsum := phTriAngle_sum_lt_pi hd htri
  exact ⟨by linarith, by linarith⟩

/-- Symmetric absolute-value bound
$\left|\frac{\theta_i + \theta_j - \theta_k}{2}\right| < \frac{\pi}{2} - \eta$
($\in (0, \frac{\pi}{2})$) on any triangle of a PH metric whose interior angles are `≥ η > 0`. -/
theorem abs_half_add_sub_opp_lt {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) {η : ℝ} (hη : 0 < η)
    (hθi : η ≤ phTriAngle d i j k) (hθj : η ≤ phTriAngle d j i k)
    (hθk : η ≤ phTriAngle d k i j) :
    |(phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2| < Real.pi / 2 - η ∧
      0 < Real.pi / 2 - η ∧ Real.pi / 2 - η < Real.pi / 2 := by
  have h := half_add_sub_opp_mem_Ioo hd htri hθi hθj hθk
  have hsum := phTriAngle_sum_lt_pi hd htri
  exact ⟨abs_lt.mpr ⟨by linarith [h.1], h.2⟩, by linarith, by linarith⟩

/-- Single-triangle tangent bounds
$-\cot(2\eta) < \tan\frac{\theta_i + \theta_j - \theta_k}{2} < \cot\eta$ on any triangle of a PH
metric whose three interior angles are at least `η > 0`. -/
theorem tan_half_add_sub_opp_bounds {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) {η : ℝ} (hη : 0 < η)
    (hθi : η ≤ phTriAngle d i j k) (hθj : η ≤ phTriAngle d j i k)
    (hθk : η ≤ phTriAngle d k i j) :
    -Real.cot (2 * η) <
        Real.tan ((phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2) ∧
      Real.tan ((phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2) <
        Real.cot η := by
  obtain ⟨hlow, hhigh⟩ := half_add_sub_opp_mem_Ioo hd htri hθi hθj hθk
  have hsum := phTriAngle_sum_lt_pi hd htri
  have h1 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hlow
  have h2 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hhigh
  rw [tan_sub_pi_div_two_eq_neg_cot] at h1
  rw [tan_pi_div_two_sub_eq_cot] at h2
  exact ⟨h1, h2⟩

/-- Single-triangle absolute tangent bound
$\left|\tan\frac{\theta_i + \theta_j - \theta_k}{2}\right| < \cot\eta$ on any triangle of a PH
metric whose three interior angles are at least `η > 0`. -/
theorem abs_tan_half_add_sub_opp_lt_cot {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) {η : ℝ} (hη : 0 < η)
    (hθi : η ≤ phTriAngle d i j k) (hθj : η ≤ phTriAngle d j i k)
    (hθk : η ≤ phTriAngle d k i j) :
    |Real.tan ((phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2)| <
      Real.cot η := by
  obtain ⟨habs, _, hlt⟩ := abs_half_add_sub_opp_lt hd htri hη hθi hθj hθk
  have hlow := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith)
    (by linarith [(abs_lt.mp habs).2]) (abs_lt.mp habs).1
  have hhigh := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [(abs_lt.mp habs).1]) hlt
    (abs_lt.mp habs).2
  rw [Real.tan_neg, tan_pi_div_two_sub_eq_cot] at hlow
  rw [tan_pi_div_two_sub_eq_cot] at hhigh
  exact abs_lt.mpr ⟨hlow, hhigh⟩

/-- Two-triangle tangent-sum bounds
$-2\cot(2\eta) < \tan\alpha_1 + \tan\alpha_2 < 2\cot\eta$ across two triangles `(i, j, k₁)` and
`(i, j, k₂)` whose interior angles are at least `η > 0`. -/
theorem tan_half_add_sub_opp_add_bounds {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k₁ k₂ : V}
    (htri₁ : IsTriangle T i j k₁) (htri₂ : IsTriangle T i j k₂) {η : ℝ} (hη : 0 < η)
    (hθi₁ : η ≤ phTriAngle d i j k₁) (hθj₁ : η ≤ phTriAngle d j i k₁)
    (hθk₁ : η ≤ phTriAngle d k₁ i j)
    (hθi₂ : η ≤ phTriAngle d i j k₂) (hθj₂ : η ≤ phTriAngle d j i k₂)
    (hθk₂ : η ≤ phTriAngle d k₂ i j) :
    -2 * Real.cot (2 * η) <
        Real.tan ((phTriAngle d i j k₁ + phTriAngle d j i k₁ - phTriAngle d k₁ i j) / 2) +
          Real.tan ((phTriAngle d i j k₂ + phTriAngle d j i k₂ - phTriAngle d k₂ i j) / 2) ∧
      Real.tan ((phTriAngle d i j k₁ + phTriAngle d j i k₁ - phTriAngle d k₁ i j) / 2) +
          Real.tan ((phTriAngle d i j k₂ + phTriAngle d j i k₂ - phTriAngle d k₂ i j) / 2) <
        2 * Real.cot η := by
  obtain ⟨l1, u1⟩ := tan_half_add_sub_opp_bounds hd htri₁ hη hθi₁ hθj₁ hθk₁
  obtain ⟨l2, u2⟩ := tan_half_add_sub_opp_bounds hd htri₂ hη hθi₂ hθj₂ hθk₂
  exact ⟨by linarith, by linarith⟩

/-- Two-triangle absolute tangent-sum bound $|\tan\alpha_1 + \tan\alpha_2| < 2\cot\eta$ across two
triangles `(i, j, k₁)` and `(i, j, k₂)` whose interior angles are at least `η > 0`. -/
theorem abs_tan_add_tan_lt_two_cot {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k₁ k₂ : V}
    (htri₁ : IsTriangle T i j k₁) (htri₂ : IsTriangle T i j k₂) {η : ℝ} (hη : 0 < η)
    (hθi₁ : η ≤ phTriAngle d i j k₁) (hθj₁ : η ≤ phTriAngle d j i k₁)
    (hθk₁ : η ≤ phTriAngle d k₁ i j)
    (hθi₂ : η ≤ phTriAngle d i j k₂) (hθj₂ : η ≤ phTriAngle d j i k₂)
    (hθk₂ : η ≤ phTriAngle d k₂ i j) :
    |Real.tan ((phTriAngle d i j k₁ + phTriAngle d j i k₁ - phTriAngle d k₁ i j) / 2) +
        Real.tan ((phTriAngle d i j k₂ + phTriAngle d j i k₂ - phTriAngle d k₂ i j) / 2)| <
      2 * Real.cot η := by
  have b1 := abs_tan_half_add_sub_opp_lt_cot hd htri₁ hη hθi₁ hθj₁ hθk₁
  have b2 := abs_tan_half_add_sub_opp_lt_cot hd htri₂ hη hθi₂ hθj₂ hθk₂
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Hyperbolic edge weight bound $0 < \frac{1}{2\cosh^2(d_{ij}/2)} < \frac{1}{2}$ on any
$1$-skeleton edge of a PH metric `d`. -/
theorem inv_two_cosh_half_sq_mem_Ioo {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    0 < 1 / (2 * Real.cosh (d i j / 2) ^ 2) ∧ 1 / (2 * Real.cosh (d i j / 2) ^ 2) < 1 / 2 := by
  have hs : 0 < Real.sinh (d i j / 2) := Real.sinh_pos_iff.mpr (half_pos (hd.pos_of_adj hadj))
  have hc_gt : 1 < Real.cosh (d i j / 2) ^ 2 := by
    have hsq := Real.cosh_sq_sub_sinh_sq (d i j / 2); nlinarith
  exact ⟨by positivity, (div_lt_div_iff_of_pos_left zero_lt_one (by positivity) zero_lt_two).mpr
    (by linarith)⟩

/-- Off-diagonal curvature-derivative weight bound
$\frac{1}{2\cosh^2(d_{ij}/2)} |\tan\alpha_1 + \tan\alpha_2| < \cot\eta$ across two triangles
sharing edge `{i, j}` with interior angles at least `η > 0`. -/
theorem inv_two_cosh_sq_mul_abs_tan_add_tan_lt_cot {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} (hd : IsPHMetric T d) {i j k₁ k₂ : V}
    (htri₁ : IsTriangle T i j k₁) (htri₂ : IsTriangle T i j k₂) {η : ℝ} (hη : 0 < η)
    (hθi₁ : η ≤ phTriAngle d i j k₁) (hθj₁ : η ≤ phTriAngle d j i k₁)
    (hθk₁ : η ≤ phTriAngle d k₁ i j)
    (hθi₂ : η ≤ phTriAngle d i j k₂) (hθj₂ : η ≤ phTriAngle d j i k₂)
    (hθk₂ : η ≤ phTriAngle d k₂ i j) :
    1 / (2 * Real.cosh (d i j / 2) ^ 2) *
        |Real.tan ((phTriAngle d i j k₁ + phTriAngle d j i k₁ - phTriAngle d k₁ i j) / 2) +
          Real.tan ((phTriAngle d i j k₂ + phTriAngle d j i k₂ - phTriAngle d k₂ i j) / 2)| <
      Real.cot η := by
  have hw := (inv_two_cosh_half_sq_mem_Ioo hd htri₁.adj_12).2.le
  have htan := abs_tan_add_tan_lt_two_cot hd htri₁ htri₂ hη hθi₁ hθj₁ hθk₁ hθi₂ hθj₂ hθk₂
  exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans_lt (by linarith)

/-- Area-variation weight bound
$\tanh^2(d_{ij}/2) |\tan\alpha_1 + \tan\alpha_2| < 2\cot\eta$ across two triangles sharing edge
`{i, j}` with interior angles at least `η > 0`. -/
theorem tanh_sq_mul_abs_tan_add_tan_lt_two_cot {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} (hd : IsPHMetric T d) {i j k₁ k₂ : V}
    (htri₁ : IsTriangle T i j k₁) (htri₂ : IsTriangle T i j k₂) {η : ℝ} (hη : 0 < η)
    (hθi₁ : η ≤ phTriAngle d i j k₁) (hθj₁ : η ≤ phTriAngle d j i k₁)
    (hθk₁ : η ≤ phTriAngle d k₁ i j)
    (hθi₂ : η ≤ phTriAngle d i j k₂) (hθj₂ : η ≤ phTriAngle d j i k₂)
    (hθk₂ : η ≤ phTriAngle d k₂ i j) :
    Real.tanh (d i j / 2) ^ 2 *
        |Real.tan ((phTriAngle d i j k₁ + phTriAngle d j i k₁ - phTriAngle d k₁ i j) / 2) +
          Real.tan ((phTriAngle d i j k₂ + phTriAngle d j i k₂ - phTriAngle d k₂ i j) / 2)| <
      2 * Real.cot η := by
  have htanh : Real.tanh (d i j / 2) ^ 2 ≤ 1 := (Real.tanh_sq_lt_one (d i j / 2)).le
  have htan := abs_tan_add_tan_lt_two_cot hd htri₁ htri₂ hη hθi₁ hθj₁ hθk₁ hθi₂ hθj₂ hθk₂
  exact (mul_le_mul_of_nonneg_right htanh (abs_nonneg _)).trans_lt (by linarith)

/-- Diagonal curvature-derivative weight bound
$\frac{\cosh d_{ij}}{\cosh d_{ij} + 1} \left|\tan\frac{\theta_i + \theta_j - \theta_k}{2}\right|
< \cot\eta$ on any triangle of a PH metric with interior angles at least `η > 0`. -/
theorem cosh_div_cosh_add_one_mul_abs_tan_lt_cot {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k)
    {η : ℝ} (hη : 0 < η)
    (hθi : η ≤ phTriAngle d i j k) (hθj : η ≤ phTriAngle d j i k)
    (hθk : η ≤ phTriAngle d k i j) :
    Real.cosh (d i j) / (Real.cosh (d i j) + 1) *
        |Real.tan ((phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2)| <
      Real.cot η := by
  have hc_pos : 0 < Real.cosh (d i j) := Real.cosh_pos _
  have hw : Real.cosh (d i j) / (Real.cosh (d i j) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have htan := abs_tan_half_add_sub_opp_lt_cot hd htri hη hθi hθj hθk
  exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans_lt (by linarith)

/-! #### Direct Specializations at Threshold $\eta = 7\varepsilon / 8$ -/

/-- Specialization of `half_add_sub_opp_mem_Ioo` to a `(7 * ε / 8)`-uniformly nondegenerate PH
metric: $\frac{7\varepsilon}{4} - \frac{\pi}{2} <
\frac{\theta_i + \theta_j - \theta_k}{2} < \frac{\pi}{2} - \frac{7\varepsilon}{8}$. -/
theorem half_add_sub_opp_mem_Ioo_seven_eighths {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    {ε : ℝ} (hd : IsHyperUniformlyNondegenerate T d (7 * ε / 8)) {i j k : V}
    (htri : IsTriangle T i j k) :
    7 * ε / 4 - Real.pi / 2 <
        (phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2 ∧
      (phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2 <
        Real.pi / 2 - 7 * ε / 8 := by
  obtain ⟨hph, _, hang⟩ := isHyperUniformlyNondegenerate_iff.mp hd
  have h := half_add_sub_opp_mem_Ioo hph htri (hang i j k htri) (hang j i k htri.swap_12)
    (hang k i j htri.rot')
  exact ⟨by linarith [h.1], h.2⟩

/-- Specialization of `tan_half_add_sub_opp_add_bounds` to a `(7 * ε / 8)`-uniformly nondegenerate
PH metric: $-2\cot\frac{7\varepsilon}{4} < \tan\alpha_1 + \tan\alpha_2
< 2\cot\frac{7\varepsilon}{8}$. -/
theorem tan_half_add_sub_opp_add_bounds_seven_eighths {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} {ε : ℝ} (hd : IsHyperUniformlyNondegenerate T d (7 * ε / 8))
    {i j k₁ k₂ : V} (htri₁ : IsTriangle T i j k₁) (htri₂ : IsTriangle T i j k₂) :
    -2 * Real.cot (7 * ε / 4) <
        Real.tan ((phTriAngle d i j k₁ + phTriAngle d j i k₁ - phTriAngle d k₁ i j) / 2) +
          Real.tan ((phTriAngle d i j k₂ + phTriAngle d j i k₂ - phTriAngle d k₂ i j) / 2) ∧
      Real.tan ((phTriAngle d i j k₁ + phTriAngle d j i k₁ - phTriAngle d k₁ i j) / 2) +
          Real.tan ((phTriAngle d i j k₂ + phTriAngle d j i k₂ - phTriAngle d k₂ i j) / 2) <
        2 * Real.cot (7 * ε / 8) := by
  obtain ⟨hph, hη, hang⟩ := isHyperUniformlyNondegenerate_iff.mp hd
  have h := tan_half_add_sub_opp_add_bounds hph htri₁ htri₂ hη
    (hang i j k₁ htri₁) (hang j i k₁ htri₁.swap_12) (hang k₁ i j htri₁.rot')
    (hang i j k₂ htri₂) (hang j i k₂ htri₂.swap_12) (hang k₂ i j htri₂.rot')
  rwa [show 2 * (7 * ε / 8) = 7 * ε / 4 by ring] at h

/-- Specialization of `abs_tan_add_tan_lt_two_cot` to a `(7 * ε / 8)`-uniformly nondegenerate PH
metric: $|\tan\alpha_1 + \tan\alpha_2| < 2\cot\frac{7\varepsilon}{8}$. -/
theorem abs_tan_add_tan_lt_two_cot_seven_eighths {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} {ε : ℝ} (hd : IsHyperUniformlyNondegenerate T d (7 * ε / 8))
    {i j k₁ k₂ : V} (htri₁ : IsTriangle T i j k₁) (htri₂ : IsTriangle T i j k₂) :
    |Real.tan ((phTriAngle d i j k₁ + phTriAngle d j i k₁ - phTriAngle d k₁ i j) / 2) +
        Real.tan ((phTriAngle d i j k₂ + phTriAngle d j i k₂ - phTriAngle d k₂ i j) / 2)| <
      2 * Real.cot (7 * ε / 8) := by
  obtain ⟨hph, hη, hang⟩ := isHyperUniformlyNondegenerate_iff.mp hd
  exact abs_tan_add_tan_lt_two_cot hph htri₁ htri₂ hη
    (hang i j k₁ htri₁) (hang j i k₁ htri₁.swap_12) (hang k₁ i j htri₁.rot')
    (hang i j k₂ htri₂) (hang j i k₂ htri₂.swap_12) (hang k₂ i j htri₂.rot')

/-- Specialization of `inv_two_cosh_sq_mul_abs_tan_add_tan_lt_cot` to a `(7 * ε / 8)`-uniformly
nondegenerate PH metric:
$\frac{1}{2\cosh^2(d_{ij}/2)} |\tan\alpha_1 + \tan\alpha_2| < \cot\frac{7\varepsilon}{8}$. -/
theorem inv_two_cosh_sq_mul_abs_tan_add_tan_lt_cot_seven_eighths {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} {ε : ℝ} (hd : IsHyperUniformlyNondegenerate T d (7 * ε / 8))
    {i j k₁ k₂ : V} (htri₁ : IsTriangle T i j k₁) (htri₂ : IsTriangle T i j k₂) :
    1 / (2 * Real.cosh (d i j / 2) ^ 2) *
        |Real.tan ((phTriAngle d i j k₁ + phTriAngle d j i k₁ - phTriAngle d k₁ i j) / 2) +
          Real.tan ((phTriAngle d i j k₂ + phTriAngle d j i k₂ - phTriAngle d k₂ i j) / 2)| <
      Real.cot (7 * ε / 8) := by
  obtain ⟨hph, hη, hang⟩ := isHyperUniformlyNondegenerate_iff.mp hd
  exact inv_two_cosh_sq_mul_abs_tan_add_tan_lt_cot hph htri₁ htri₂ hη
    (hang i j k₁ htri₁) (hang j i k₁ htri₁.swap_12) (hang k₁ i j htri₁.rot')
    (hang i j k₂ htri₂) (hang j i k₂ htri₂.swap_12) (hang k₂ i j htri₂.rot')

/-- Specialization of `tanh_sq_mul_abs_tan_add_tan_lt_two_cot` to a `(7 * ε / 8)`-uniformly
nondegenerate PH metric:
$\tanh^2(d_{ij}/2) |\tan\alpha_1 + \tan\alpha_2| < 2\cot\frac{7\varepsilon}{8}$. -/
theorem tanh_sq_mul_abs_tan_add_tan_lt_two_cot_seven_eighths {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} {ε : ℝ} (hd : IsHyperUniformlyNondegenerate T d (7 * ε / 8))
    {i j k₁ k₂ : V} (htri₁ : IsTriangle T i j k₁) (htri₂ : IsTriangle T i j k₂) :
    Real.tanh (d i j / 2) ^ 2 *
        |Real.tan ((phTriAngle d i j k₁ + phTriAngle d j i k₁ - phTriAngle d k₁ i j) / 2) +
          Real.tan ((phTriAngle d i j k₂ + phTriAngle d j i k₂ - phTriAngle d k₂ i j) / 2)| <
      2 * Real.cot (7 * ε / 8) := by
  obtain ⟨hph, hη, hang⟩ := isHyperUniformlyNondegenerate_iff.mp hd
  exact tanh_sq_mul_abs_tan_add_tan_lt_two_cot hph htri₁ htri₂ hη
    (hang i j k₁ htri₁) (hang j i k₁ htri₁.swap_12) (hang k₁ i j htri₁.rot')
    (hang i j k₂ htri₂) (hang j i k₂ htri₂.swap_12) (hang k₂ i j htri₂.rot')

/-- Specialization of `cosh_div_cosh_add_one_mul_abs_tan_lt_cot` to a `(7 * ε / 8)`-uniformly
nondegenerate PH metric:
$\frac{\cosh d_{ij}}{\cosh d_{ij} + 1} |\tan\alpha| < \cot\frac{7\varepsilon}{8}$. -/
theorem cosh_div_cosh_add_one_mul_abs_tan_lt_cot_seven_eighths {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} {ε : ℝ} (hd : IsHyperUniformlyNondegenerate T d (7 * ε / 8))
    {i j k : V} (htri : IsTriangle T i j k) :
    Real.cosh (d i j) / (Real.cosh (d i j) + 1) *
        |Real.tan ((phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2)| <
      Real.cot (7 * ε / 8) := by
  obtain ⟨hph, hη, hang⟩ := isHyperUniformlyNondegenerate_iff.mp hd
  exact cosh_div_cosh_add_one_mul_abs_tan_lt_cot hph htri hη
    (hang i j k htri) (hang j i k htri.swap_12) (hang k i j htri.rot')

end AngleAndCotangentBounds

end DiscreteConformal
