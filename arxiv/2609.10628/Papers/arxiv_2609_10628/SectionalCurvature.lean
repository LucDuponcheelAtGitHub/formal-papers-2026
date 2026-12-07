module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Qi, "Convexity of a ratio function
   involving polygamma functions and monotonicity of the sectional curvature of the Fisher--Rao
   manifold", arXiv:2609.10628 (v2), https://arxiv.org/abs/2609.10628. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_10628.PolygammaRatio

/-!
# Sectional Curvature of the Fisher--Rao Manifold of Beta Distributions

This module formalizes the Fisher--Rao Riemannian metric $\mathrm{d}s^2$ on the parameter manifold
$M = \{(x, y) : x, y > 0\}$ of beta distributions, its sectional curvature $K(x, y)$, the diagonal
restriction $\mathcal{K}(x) = K(x, x)$, the strict decrease and sharp bounds
$-1/2 < \mathcal{K}(x) < 0$ on $(0, \infty)$ with limits $\lim_{x \to 0^+} \mathcal{K}(x) = 0$
and $\lim_{x \to +\infty} \mathcal{K}(x) = -1/2$, the sharp polygamma quotient bounds for
$\psi^{(2k)}(x) / (\psi^{(k)}(x))^2$, and the reduction of Conjecture 1.1 to the monotonicity
of $Q(x, y)$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2609_10628

/-! ### Fisher--Rao Riemannian metric on the beta manifold `M = (0, ∞) × (0, ∞)` -/

/-- The Fisher--Rao Riemannian metric tensor on $M = \{(x, y) : x, y > 0\}$, representing
$\mathrm{d}s^2 = \psi'(x)\,\mathrm{d}x^2 + \psi'(y)\,\mathrm{d}y^2
  - \psi'(x + y)(\mathrm{d}x + \mathrm{d}y)^2$. -/
@[expose] noncomputable def betaFisherMetric (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.polygamma 1 x - Real.polygamma 1 (x + y)
    | 0, 1 => -Real.polygamma 1 (x + y)
    | 1, 0 => -Real.polygamma 1 (x + y)
    | 1, 1 => Real.polygamma 1 y - Real.polygamma 1 (x + y)

/-- Explicit matrix entries of `betaFisherMetric`. -/
@[simp, grind =]
theorem betaFisherMetric_apply (x y : ℝ) (i j : Fin 2) :
    betaFisherMetric x y i j =
      match i, j with
      | 0, 0 => Real.polygamma 1 x - Real.polygamma 1 (x + y)
      | 0, 1 => -Real.polygamma 1 (x + y)
      | 1, 0 => -Real.polygamma 1 (x + y)
      | 1, 1 => Real.polygamma 1 y - Real.polygamma 1 (x + y) :=
  rfl

/-- Symmetry of `betaFisherMetric x y`. -/
theorem betaFisherMetric_isHermitian (x y : ℝ) : (betaFisherMetric x y).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Strict superadditivity of $t \mapsto 1 / \psi'(t)$ on $(0, \infty)$:
$1 / \psi'(x) + 1 / \psi'(y) < 1 / \psi'(x + y)$ for all $x, y > 0$. -/
theorem inv_polygamma_one_strictSuperadd {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / Real.polygamma 1 x + 1 / Real.polygamma 1 y < 1 / Real.polygamma 1 (x + y) := by
  let h : ℝ → ℝ := fun t ↦ 1 / Real.polygamma 1 t
  have hp1_pos {t : ℝ} (ht : 0 < t) : 0 < Real.polygamma 1 t := by
    simpa using Real.neg_one_pow_mul_polygamma_pos le_rfl ht
  have hd_h {t : ℝ} (ht : 0 < t) :
      HasDerivAt h (-Real.polygamma 2 t / (Real.polygamma 1 t) ^ 2) t := by
    have hd1 : HasDerivAt (Real.polygamma 1) (Real.polygamma 2 t) t := by
      rw [Real.polygamma_succ]
      exact (((Real.contDiffOn_polygamma_Ioi 1).contDiffAt
        (isOpen_Ioi.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    convert (hasDerivAt_const t (1 : ℝ)).div hd1 (hp1_pos ht).ne' using 1
    ring
  have hd_mono : StrictMonoOn (fun t ↦ -Real.polygamma 2 t / (Real.polygamma 1 t) ^ 2) (Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    dsimp only
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact Real.strictAntiOn_polygamma_two_div_polygamma_one_sq ht₁ ht₂ ht₁₂
  let g : ℝ → ℝ := fun t ↦ h (t + y) - h t
  have hd_g {t : ℝ} (ht : 0 < t) :
      HasDerivAt g (-Real.polygamma 2 (t + y) / (Real.polygamma 1 (t + y)) ^ 2 -
        (-Real.polygamma 2 t / (Real.polygamma 1 t) ^ 2)) t := by
    have hcomp : HasDerivAt (h ∘ fun u ↦ u + y)
        ((-Real.polygamma 2 (t + y) / (Real.polygamma 1 (t + y)) ^ 2) * 1) t :=
      (hd_h (add_pos ht hy)).comp t ((hasDerivAt_id' t).add_const y)
    have hshift : HasDerivAt (fun u ↦ h (u + y))
        (-Real.polygamma 2 (t + y) / (Real.polygamma 1 (t + y)) ^ 2) t := by
      simpa only [Function.comp_def, mul_one] using hcomp
    exact hshift.sub (hd_h ht)
  have hg_mono : StrictMonoOn g (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hd_g ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [(hd_g ht).deriv, sub_pos]
    exact hd_mono ht (add_pos ht hy) (by linarith)
  have hlim0 : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have heq : h =ᶠ[𝓝[>] 0] fun t ↦ t ^ 2 / (t ^ 2 * Real.polygamma 1 t) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [h]; field_simp [ht.ne']
    rw [tendsto_congr' heq]
    have h1 := Real.tendsto_pow_mul_polygamma_nhdsGT_zero (m := 1) le_rfl
    norm_num at h1
    have hpow : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    convert hpow.div h1 one_ne_zero using 1
    norm_num
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (h y)) := by
    have hadd : Tendsto (fun t : ℝ ↦ t + y) (𝓝[>] 0) (𝓝 y) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        nhdsWithin_le_nhds).add_const y
    simpa using ((hd_h hy).continuousAt.tendsto.comp hadd).sub hlim0
  obtain ⟨z, hz0, hzx⟩ := exists_between hx
  have hge : h y ≤ g z := by
    refine le_of_tendsto (f := g) hg_lim ?_
    filter_upwards [Ioo_mem_nhdsGT hz0] with w hw
    exact (hg_mono hw.1 hz0 hw.2).le
  have hlt := lt_of_le_of_lt hge (hg_mono hz0 hx hzx)
  dsimp only [g, h] at hlt
  linarith

/-- Strict positivity of $\det(\mathrm{betaFisherMetric}\ x\ y)$ on
$(0, \infty) \times (0, \infty)$. -/
theorem det_betaFisherMetric_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < (betaFisherMetric x y).det := by
  rw [Matrix.det_fin_two]
  simp only [betaFisherMetric_apply]
  have hp1x : 0 < Real.polygamma 1 x := by
    simpa using Real.neg_one_pow_mul_polygamma_pos le_rfl hx
  have hp1y : 0 < Real.polygamma 1 y := by
    simpa using Real.neg_one_pow_mul_polygamma_pos le_rfl hy
  have hp1xy : 0 < Real.polygamma 1 (x + y) := by
    simpa using Real.neg_one_pow_mul_polygamma_pos le_rfl (add_pos hx hy)
  have hsup := inv_polygamma_one_strictSuperadd hx hy
  rw [one_div_add_one_div hp1x.ne' hp1y.ne', div_lt_div_iff₀ (mul_pos hp1x hp1y) hp1xy,
    one_mul] at hsup
  linarith

/-- `betaFisherMetric x y` is a symmetric positive-definite Riemannian metric tensor on
$M = \{(x, y) : x, y > 0\}$. -/
theorem betaFisherMetric_posDef {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (betaFisherMetric x y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨betaFisherMetric_isHermitian x y, fun v hv ↦ ?_⟩
  have h00 : 0 < betaFisherMetric x y 0 0 := by
    simp only [betaFisherMetric_apply, sub_pos]
    have hanti : StrictAntiOn (Real.polygamma 1) (Ioi 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
        (fun t ht ↦ (((Real.contDiffOn_polygamma_Ioi 1).contDiffAt
          (isOpen_Ioi.mem_nhds ht)).differentiableAt (by norm_num)).continuousAt.continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ioi] at ht
      rw [← Real.polygamma_succ]
      have h2 := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) ht
      norm_num at h2; linarith
    exact hanti hx (add_pos hx hy) (by linarith)
  have hdet := det_betaFisherMetric_pos hx hy
  rw [Matrix.det_fin_two] at hdet
  have hquad : star v ⬝ᵥ (betaFisherMetric x y).mulVec v =
      betaFisherMetric x y 0 0 * v 0 ^ 2 +
        2 * betaFisherMetric x y 0 1 * v 0 * v 1 +
        betaFisherMetric x y 1 1 * v 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      betaFisherMetric_apply]
    ring
  rw [hquad]
  have hsq_id : betaFisherMetric x y 0 0 *
      (betaFisherMetric x y 0 0 * v 0 ^ 2 +
        2 * betaFisherMetric x y 0 1 * v 0 * v 1 +
        betaFisherMetric x y 1 1 * v 1 ^ 2) =
      (betaFisherMetric x y 0 0 * v 0 + betaFisherMetric x y 0 1 * v 1) ^ 2 +
        (betaFisherMetric x y 0 0 * betaFisherMetric x y 1 1 -
          betaFisherMetric x y 0 1 * betaFisherMetric x y 1 0) * v 1 ^ 2 := by
    simp only [betaFisherMetric_apply]; ring
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv; ext i; fin_cases i <;> simp [hall]
  have hrhs_pos : 0 < (betaFisherMetric x y 0 0 * v 0 + betaFisherMetric x y 0 1 * v 1) ^ 2 +
      (betaFisherMetric x y 0 0 * betaFisherMetric x y 1 1 -
        betaFisherMetric x y 0 1 * betaFisherMetric x y 1 0) * v 1 ^ 2 := by
    rcases hne with hv0 | hv1
    · by_cases hv1' : v 1 = 0
      · rw [hv1', mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' hv0)
      · nlinarith [sq_nonneg (betaFisherMetric x y 0 0 * v 0 + betaFisherMetric x y 0 1 * v 1),
          sq_pos_of_ne_zero hv1']
    · nlinarith [sq_nonneg (betaFisherMetric x y 0 0 * v 0 + betaFisherMetric x y 0 1 * v 1),
        sq_pos_of_ne_zero hv1]
  nlinarith

/-! ### Sectional curvature `K(x, y)` and diagonal curvature `𝒦(x)` -/

/-- Sectional curvature $K(x, y)$ of the Fisher--Rao metric $\mathrm{d}s^2$ on the beta manifold
$M = \{(x, y) : x, y > 0\}$:
$$K(x, y) = \frac{1}{4}\frac{\psi''(x)\psi''(y)\psi''(x+y)
  [\frac{\psi'(x)}{\psi''(x)} + \frac{\psi'(y)}{\psi''(y)}
    - \frac{\psi'(x+y)}{\psi''(x+y)}]}
  {[\psi'(x)\psi'(x+y) + \psi'(y)\psi'(x+y) - \psi'(x)\psi'(y)]^2}.$$ -/
@[expose] noncomputable def fisherRaoSectionalCurvature (x y : ℝ) : ℝ :=
  (1 / 4) *
    (Real.polygamma 2 x * Real.polygamma 2 y * Real.polygamma 2 (x + y) *
      (Real.polygamma 1 x / Real.polygamma 2 x +
        Real.polygamma 1 y / Real.polygamma 2 y -
        Real.polygamma 1 (x + y) / Real.polygamma 2 (x + y))) /
    (Real.polygamma 1 x * Real.polygamma 1 (x + y) +
      Real.polygamma 1 y * Real.polygamma 1 (x + y) -
      Real.polygamma 1 x * Real.polygamma 1 y) ^ 2

/-- Definitional unfolding of `fisherRaoSectionalCurvature`. -/
theorem fisherRaoSectionalCurvature_def (x y : ℝ) :
    fisherRaoSectionalCurvature x y =
      (1 / 4) *
        (Real.polygamma 2 x * Real.polygamma 2 y * Real.polygamma 2 (x + y) *
          (Real.polygamma 1 x / Real.polygamma 2 x +
            Real.polygamma 1 y / Real.polygamma 2 y -
            Real.polygamma 1 (x + y) / Real.polygamma 2 (x + y))) /
        (Real.polygamma 1 x * Real.polygamma 1 (x + y) +
          Real.polygamma 1 y * Real.polygamma 1 (x + y) -
          Real.polygamma 1 x * Real.polygamma 1 y) ^ 2 :=
  rfl

/-- Pointwise evaluation of `fisherRaoSectionalCurvature`. -/
@[simp, grind =]
theorem fisherRaoSectionalCurvature_apply (x y : ℝ) :
    fisherRaoSectionalCurvature x y =
      (1 / 4) *
        (Real.polygamma 2 x * Real.polygamma 2 y * Real.polygamma 2 (x + y) *
          (Real.polygamma 1 x / Real.polygamma 2 x +
            Real.polygamma 1 y / Real.polygamma 2 y -
            Real.polygamma 1 (x + y) / Real.polygamma 2 (x + y))) /
        (Real.polygamma 1 x * Real.polygamma 1 (x + y) +
          Real.polygamma 1 y * Real.polygamma 1 (x + y) -
          Real.polygamma 1 x * Real.polygamma 1 y) ^ 2 :=
  rfl

/-- Symmetry $K(x, y) = K(y, x)$ of the Fisher--Rao sectional curvature. -/
theorem fisherRaoSectionalCurvature_comm (x y : ℝ) :
    fisherRaoSectionalCurvature x y = fisherRaoSectionalCurvature y x := by
  simp only [fisherRaoSectionalCurvature_apply, add_comm x y]
  ring

/-- Brioschi Gaussian curvature formula for `betaFisherMetric x y`: for $x, y > 0$,
$-\frac{1}{4 \det(g)^2}
  \det \begin{pmatrix} E & E_x & E_y \\ F & F_x & F_y \\ G & G_x & G_y \end{pmatrix}$
coincides identically with `fisherRaoSectionalCurvature x y`. -/
theorem brioschiCurvature_betaFisherMetric_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -(1 / (4 * (betaFisherMetric x y).det ^ 2)) *
      (Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => Real.polygamma 1 x - Real.polygamma 1 (x + y)
        | 0, 1 => Real.polygamma 2 x - Real.polygamma 2 (x + y)
        | 0, 2 => -Real.polygamma 2 (x + y)
        | 1, 0 => -Real.polygamma 1 (x + y)
        | 1, 1 => -Real.polygamma 2 (x + y)
        | 1, 2 => -Real.polygamma 2 (x + y)
        | 2, 0 => Real.polygamma 1 y - Real.polygamma 1 (x + y)
        | 2, 1 => -Real.polygamma 2 (x + y)
        | 2, 2 => Real.polygamma 2 y - Real.polygamma 2 (x + y)).det =
      fisherRaoSectionalCurvature x y := by
  have hp2x : Real.polygamma 2 x ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hx; norm_num at h; linarith
  have hp2y : Real.polygamma 2 y ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hy; norm_num at h; linarith
  have hp2xy : Real.polygamma 2 (x + y) ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) (add_pos hx hy)
    norm_num at h; linarith
  have hdet_ne : (betaFisherMetric x y).det ≠ 0 := (det_betaFisherMetric_pos hx hy).ne'
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.of_apply, betaFisherMetric_apply, fisherRaoSectionalCurvature_apply]
  field_simp [hp2x, hp2y, hp2xy]
  ring

/-- Strict negativity $K(x, y) < 0$ of the Fisher--Rao sectional curvature for all $x, y > 0$. -/
theorem fisherRaoSectionalCurvature_neg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    fisherRaoSectionalCurvature x y < 0 := by
  let H : ℝ → ℝ := fun t ↦ -Real.polygamma 1 t / Real.polygamma 2 t
  have hH_mono : StrictMonoOn H (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (((Real.contDiffOn_polygamma_Ioi 1).neg.div (Real.contDiffOn_polygamma_Ioi 2)
        fun u hu ↦ by
          have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hu
          norm_num at h; linarith).contDiffAt
          (isOpen_Ioi.mem_nhds ht)).differentiableAt
            (by norm_num) |>.continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    exact lt_trans (by positivity) (deriv_neg_polygamma_div_succ_mem_Ioo le_rfl ht).1
  have hH_lim0 : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have heq : H =ᶠ[𝓝[>] 0]
        fun t ↦ -t * (t ^ 2 * Real.polygamma 1 t) / (t ^ 3 * Real.polygamma 2 t) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [H]; field_simp [ht.ne']
    rw [tendsto_congr' heq]
    have h1 := Real.tendsto_pow_mul_polygamma_nhdsGT_zero (m := 1) le_rfl
    have h2 := Real.tendsto_pow_mul_polygamma_nhdsGT_zero (m := 2) (by omega)
    norm_num at h1 h2
    have hid : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).neg
    convert (hid.mul h1).div h2 (by norm_num) using 1; norm_num
  let g : ℝ → ℝ := fun t ↦ H (t + y) - H t
  have hH_da {z : ℝ} (hz : 0 < z) : DifferentiableAt ℝ H z :=
    (((Real.contDiffOn_polygamma_Ioi 1).neg.div (Real.contDiffOn_polygamma_Ioi 2)
      fun w hw ↦ by
        have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hw
        norm_num at h; linarith).contDiffAt
        (isOpen_Ioi.mem_nhds hz)).differentiableAt (by norm_num)
  have hd_g {u : ℝ} (hu : 0 < u) : HasDerivAt g (deriv H (u + y) - deriv H u) u := by
    have hcomp : HasDerivAt (H ∘ fun t ↦ t + y) (deriv H (u + y) * 1) u :=
      (hH_da (add_pos hu hy)).hasDerivAt.comp u ((hasDerivAt_id' u).add_const y)
    have hshift : HasDerivAt (fun t ↦ H (t + y)) (deriv H (u + y)) u := by
      simpa only [Function.comp_def, mul_one] using hcomp
    exact hshift.sub (hH_da hu).hasDerivAt
  have hg_mono : StrictMonoOn g (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun u hu ↦ (hd_g hu).continuousAt.continuousWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ioi] at hu
    rw [(hd_g hu).deriv, sub_pos]
    exact strictMonoOn_deriv_neg_polygamma_div_succ le_rfl hu (add_pos hu hy) (by linarith)
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (H y)) := by
    have hadd : Tendsto (fun t : ℝ ↦ t + y) (𝓝[>] 0) (𝓝 y) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        nhdsWithin_le_nhds).add_const y
    simpa using ((hH_da hy).continuousAt.tendsto.comp hadd).sub hH_lim0
  obtain ⟨z, hz0, hzx⟩ := exists_between hx
  have hge : H y ≤ g z := by
    refine le_of_tendsto (f := g) hg_lim ?_
    filter_upwards [Ioo_mem_nhdsGT hz0] with w hw
    exact (hg_mono hw.1 hz0 hw.2).le
  have hH_sup := lt_of_le_of_lt hge (hg_mono hz0 hx hzx)
  have hbr_pos : 0 < Real.polygamma 1 x / Real.polygamma 2 x +
      Real.polygamma 1 y / Real.polygamma 2 y -
      Real.polygamma 1 (x + y) / Real.polygamma 2 (x + y) := by
    dsimp only [g, H] at hH_sup
    rw [neg_div, neg_div, neg_div] at hH_sup
    linarith
  have hp2x : Real.polygamma 2 x < 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hx; norm_num at h; linarith
  have hp2y : Real.polygamma 2 y < 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hy; norm_num at h; linarith
  have hp2xy : Real.polygamma 2 (x + y) < 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) (add_pos hx hy)
    norm_num at h; linarith
  have hprod_neg : Real.polygamma 2 x * Real.polygamma 2 y * Real.polygamma 2 (x + y) < 0 := by
    nlinarith [mul_pos_of_neg_of_neg hp2x hp2y]
  have hdet := det_betaFisherMetric_pos hx hy
  rw [Matrix.det_fin_two] at hdet
  simp only [betaFisherMetric_apply] at hdet
  have hden_pos : 0 < (Real.polygamma 1 x * Real.polygamma 1 (x + y) +
      Real.polygamma 1 y * Real.polygamma 1 (x + y) -
      Real.polygamma 1 x * Real.polygamma 1 y) ^ 2 :=
    sq_pos_of_ne_zero (by linarith)
  rw [fisherRaoSectionalCurvature_apply]
  have hnum_neg :
      (1 / 4 : ℝ) *
        (Real.polygamma 2 x * Real.polygamma 2 y * Real.polygamma 2 (x + y) *
          (Real.polygamma 1 x / Real.polygamma 2 x +
            Real.polygamma 1 y / Real.polygamma 2 y -
            Real.polygamma 1 (x + y) / Real.polygamma 2 (x + y))) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos hprod_neg hbr_pos)
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- **Conjecture 1.1** (Le Brigant--Puechmorel 2019; Le Brigant--Preston--Puechmorel 2021):
for all $x, y > 0$, $K(x, y) > -1/2$ and $K(x, y)$ is decreasing in each of $x$ and $y$. -/
def fisherRaoLowerBoundConjecture : Prop :=
  (∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), -(1 / 2 : ℝ) < fisherRaoSectionalCurvature x y) ∧
    (∀ y ∈ Ioi (0 : ℝ), AntitoneOn (fun x ↦ fisherRaoSectionalCurvature x y) (Ioi 0)) ∧
    (∀ x ∈ Ioi (0 : ℝ), AntitoneOn (fun y ↦ fisherRaoSectionalCurvature x y) (Ioi 0))

/-- Unfolding lemma for `fisherRaoLowerBoundConjecture`. -/
@[simp]
theorem fisherRaoLowerBoundConjecture_iff :
    fisherRaoLowerBoundConjecture ↔
      (∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), -(1 / 2 : ℝ) < fisherRaoSectionalCurvature x y) ∧
        (∀ y ∈ Ioi (0 : ℝ), AntitoneOn (fun x ↦ fisherRaoSectionalCurvature x y) (Ioi 0)) ∧
        (∀ x ∈ Ioi (0 : ℝ), AntitoneOn (fun y ↦ fisherRaoSectionalCurvature x y) (Ioi 0)) :=
  Iff.rfl

/-! ### Diagonal sectional curvature $\mathcal{K}(x) = K(x, x)$ -/

/-- The diagonal sectional curvature $\mathcal{K}(x) = K(x, x)$ of the beta manifold:
$$\mathcal{K}(x) = \frac{1}{4}\frac{\psi''(x)}{[\psi'(x)]^2}
  \frac{2\psi'(x)\psi''(2x) - \psi'(2x)\psi''(x)}{[\psi'(x) - 2\psi'(2x)]^2}.$$ -/
@[expose] noncomputable def diagonalSectionalCurvature (x : ℝ) : ℝ :=
  (1 / 4) * (Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) * curvatureThirdFactor x

/-- Definitional unfolding of `diagonalSectionalCurvature`. -/
theorem diagonalSectionalCurvature_def (x : ℝ) :
    diagonalSectionalCurvature x =
      (1 / 4) * (Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) * curvatureThirdFactor x :=
  rfl

/-- Pointwise evaluation of `diagonalSectionalCurvature`. -/
@[simp, grind =]
theorem diagonalSectionalCurvature_apply (x : ℝ) :
    diagonalSectionalCurvature x =
      (1 / 4) * (Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) * curvatureThirdFactor x :=
  rfl

/-- Agreement $\mathcal{K}(x) = K(x, x)$ for all $x > 0$. -/
theorem diagonalSectionalCurvature_eq_fisherRaoSectionalCurvature_diag {x : ℝ} (hx : 0 < x) :
    diagonalSectionalCurvature x = fisherRaoSectionalCurvature x x := by
  have hp1 : Real.polygamma 1 x ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos le_rfl hx; norm_num at h; exact h.ne'
  have hp2 : Real.polygamma 2 x ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hx; norm_num at h; linarith
  have hp2_2x : Real.polygamma 2 (2 * x) ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) (by linarith : 0 < 2 * x)
    norm_num at h; linarith
  have hden1 : Real.polygamma 1 x - 2 * Real.polygamma 1 (2 * x) ≠ 0 := by
    have hpos := curvatureThirdFactor_pos hx
    rw [curvatureThirdFactor_apply] at hpos
    intro h0; rw [h0, zero_pow two_ne_zero, div_zero] at hpos; exact lt_irrefl _ hpos
  rw [diagonalSectionalCurvature_apply, curvatureThirdFactor_apply,
    fisherRaoSectionalCurvature_apply, show x + x = 2 * x by ring]
  have hden2 : Real.polygamma 1 x * Real.polygamma 1 (2 * x) +
      Real.polygamma 1 x * Real.polygamma 1 (2 * x) -
      Real.polygamma 1 x * Real.polygamma 1 x =
      -(Real.polygamma 1 x * (Real.polygamma 1 x - 2 * Real.polygamma 1 (2 * x))) := by ring
  rw [hden2]
  field_simp [hp1, hp2, hp2_2x, hden1]
  ring

/-- Sharp double inequality
$0 < \frac{2\psi'(x)\psi''(2x) - \psi'(2x)\psi''(x)}{[\psi'(x) - 2\psi'(2x)]^2} < 2$
on $(0, \infty)$. -/
theorem curvatureThirdFactor_mem_Ioo {x : ℝ} (hx : 0 < x) :
    curvatureThirdFactor x ∈ Ioo 0 2 :=
  ⟨curvatureThirdFactor_pos hx, curvatureThirdFactor_lt_two hx⟩

/-- Sharp double inequality $-1/2 < \mathcal{K}(x) < 0$ on $(0, \infty)$. -/
theorem diagonalSectionalCurvature_mem_Ioo {x : ℝ} (hx : 0 < x) :
    diagonalSectionalCurvature x ∈ Ioo (-(1 / 2)) 0 := by
  have h1 := Real.neg_one_lt_polygamma_two_div_polygamma_one_sq hx
  have h2 := Real.polygamma_two_div_polygamma_one_sq_lt_zero hx
  have h3 := curvatureThirdFactor_pos hx
  have h4 := curvatureThirdFactor_lt_two hx
  rw [diagonalSectionalCurvature_apply, mem_Ioo]
  constructor <;> nlinarith

/-! ### Main Theorem 3.1: Strict decrease and sharpness of $\mathcal{K}(x)$ -/

/-- **Main Theorem 3.1**: the diagonal sectional curvature $\mathcal{K}(x)$ is strictly decreasing
on $(0, \infty)$. -/
theorem strictAntiOn_diagonalSectionalCurvature :
    StrictAntiOn diagonalSectionalCurvature (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  rw [diagonalSectionalCurvature_apply, diagonalSectionalCurvature_apply]
  have ha1 : -Real.polygamma 2 x₁ / (Real.polygamma 1 x₁) ^ 2 <
      -Real.polygamma 2 x₂ / (Real.polygamma 1 x₂) ^ 2 := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact Real.strictAntiOn_polygamma_two_div_polygamma_one_sq hx₁ hx₂ hx₁₂
  have ha1_pos : 0 < -Real.polygamma 2 x₁ / (Real.polygamma 1 x₁) ^ 2 := by
    rw [neg_div, neg_pos]
    exact Real.polygamma_two_div_polygamma_one_sq_lt_zero hx₁
  have hb_pos : 0 < curvatureThirdFactor x₁ := curvatureThirdFactor_pos hx₁
  have hb_lt : curvatureThirdFactor x₁ < curvatureThirdFactor x₂ :=
    strictMonoOn_curvatureThirdFactor hx₁ hx₂ hx₁₂
  have hprod_lt : (-Real.polygamma 2 x₁ / (Real.polygamma 1 x₁) ^ 2) * curvatureThirdFactor x₁ <
      (-Real.polygamma 2 x₂ / (Real.polygamma 1 x₂) ^ 2) * curvatureThirdFactor x₂ :=
    mul_lt_mul'' ha1 hb_lt ha1_pos.le hb_pos.le
  rw [neg_div, neg_div] at hprod_lt
  linarith

/-- Sharpness limit $\lim_{x \to 0^+} \mathcal{K}(x) = 0$. -/
theorem tendsto_diagonalSectionalCurvature_nhdsGT_zero :
    Tendsto diagonalSectionalCurvature (𝓝[>] 0) (𝓝 0) := by
  have h1 :
      Tendsto (fun x : ℝ ↦ Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun x : ℝ ↦ Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) =ᶠ[𝓝[>] 0]
        fun x ↦ x * (x ^ 3 * Real.polygamma 2 x) / (x ^ 2 * Real.polygamma 1 x) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); field_simp [hx.ne']
    rw [tendsto_congr' heq]
    have ha := Real.tendsto_pow_mul_polygamma_nhdsGT_zero (m := 1) le_rfl
    have hb := Real.tendsto_pow_mul_polygamma_nhdsGT_zero (m := 2) (by omega)
    norm_num at ha hb
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
    convert (hid.mul hb).div (ha.pow 2) (by norm_num) using 1; norm_num
  have h2 := tendsto_curvatureThirdFactor_nhdsGT_zero
  have heq : diagonalSectionalCurvature =
      fun x ↦ (1 / 4) * (Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) *
        curvatureThirdFactor x :=
    funext diagonalSectionalCurvature_apply
  rw [heq]
  convert ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul h1).mul h2 using 1
  norm_num

/-- Sharpness limit $\lim_{x \to +\infty} \mathcal{K}(x) = -1/2$. -/
theorem tendsto_diagonalSectionalCurvature_atTop :
    Tendsto diagonalSectionalCurvature atTop (𝓝 (-(1 / 2))) := by
  have h1 :
      Tendsto (fun x : ℝ ↦ Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) atTop (𝓝 (-1)) := by
    have heq : (fun x : ℝ ↦ Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) =ᶠ[atTop]
        fun x ↦ (x ^ 2 * Real.polygamma 2 x) / (x * Real.polygamma 1 x) ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
    rw [tendsto_congr' heq]
    have ha := Real.tendsto_pow_mul_polygamma_atTop (m := 1) le_rfl
    have hb := Real.tendsto_pow_mul_polygamma_atTop (m := 2) (by omega)
    norm_num at ha hb
    convert hb.div (ha.pow 2) (by norm_num) using 1; norm_num
  have h2 := tendsto_curvatureThirdFactor_atTop
  have heq : diagonalSectionalCurvature =
      fun x ↦ (1 / 4) * (Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) *
        curvatureThirdFactor x :=
    funext diagonalSectionalCurvature_apply
  rw [heq]
  convert ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul h1).mul h2 using 1
  norm_num

/-! ### Supplementary Remarks 4.2 and 4.3 -/

/-- Sharp double inequality $-1 < \psi''(x) / [\psi'(x)]^2 < 0$ on $(0, \infty)$ (Eq. (7)). -/
theorem polygamma_two_div_polygamma_one_sq_mem_Ioo {x : ℝ} (hx : 0 < x) :
    Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2 ∈ Ioo (-1) 0 :=
  ⟨Real.neg_one_lt_polygamma_two_div_polygamma_one_sq hx,
    Real.polygamma_two_div_polygamma_one_sq_lt_zero hx⟩

/-- Rearranged form of $K(x, y)$ in Remark 4.3 for $x, y > 0$. -/
theorem fisherRaoSectionalCurvature_rearranged {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    fisherRaoSectionalCurvature x y =
      (1 / 4) *
        (Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) *
        (Real.polygamma 2 y / (Real.polygamma 1 y) ^ 2) *
        (Real.polygamma 2 (x + y) / (Real.polygamma 1 (x + y)) ^ 2) *
        ((Real.polygamma 1 x / Real.polygamma 2 x +
            Real.polygamma 1 y / Real.polygamma 2 y -
            Real.polygamma 1 (x + y) / Real.polygamma 2 (x + y)) /
          (1 / Real.polygamma 1 x + 1 / Real.polygamma 1 y -
            1 / Real.polygamma 1 (x + y)) ^ 2) := by
  have hp1x : Real.polygamma 1 x ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos le_rfl hx; norm_num at h; exact h.ne'
  have hp1y : Real.polygamma 1 y ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos le_rfl hy; norm_num at h; exact h.ne'
  have hp1xy : Real.polygamma 1 (x + y) ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos le_rfl (add_pos hx hy)
    norm_num at h; exact h.ne'
  have hdet := det_betaFisherMetric_pos hx hy
  rw [Matrix.det_fin_two] at hdet
  simp only [betaFisherMetric_apply] at hdet
  have hden : Real.polygamma 1 x * Real.polygamma 1 (x + y) +
      Real.polygamma 1 y * Real.polygamma 1 (x + y) -
      Real.polygamma 1 x * Real.polygamma 1 y ≠ 0 := by linarith
  have hsup : 1 / Real.polygamma 1 x + 1 / Real.polygamma 1 y -
      1 / Real.polygamma 1 (x + y) ≠ 0 :=
    sub_ne_zero.mpr (inv_polygamma_one_strictSuperadd hx hy).ne
  rw [fisherRaoSectionalCurvature_apply]
  field_simp [hp1x, hp1y, hp1xy, hden, hsup]
  ring

/-- The auxiliary function $Q(x, y)$ defined in Remark 4.3. -/
@[expose] noncomputable def curvatureReductionRatio (x y : ℝ) : ℝ :=
  (Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) *
    ((Real.polygamma 1 x / Real.polygamma 2 x +
        Real.polygamma 1 y / Real.polygamma 2 y -
        Real.polygamma 1 (x + y) / Real.polygamma 2 (x + y)) /
      (1 / Real.polygamma 1 x + 1 / Real.polygamma 1 y -
        1 / Real.polygamma 1 (x + y)) ^ 2)

/-- Second equivalent algebraic form of $Q(x, y)$ displayed in Remark 4.3 for $x, y > 0$. -/
theorem curvatureReductionRatio_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    curvatureReductionRatio x y =
      (Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) *
        ((Real.polygamma 1 (x + y) / Real.polygamma 2 (x + y)) /
          (1 / Real.polygamma 1 (x + y)) ^ 2) *
        (((Real.polygamma 1 x / Real.polygamma 2 x + Real.polygamma 1 y / Real.polygamma 2 y) /
            (Real.polygamma 1 (x + y) / Real.polygamma 2 (x + y)) - 1) /
          ((1 / Real.polygamma 1 x + 1 / Real.polygamma 1 y) /
            (1 / Real.polygamma 1 (x + y)) - 1) ^ 2) := by
  have hp1x : Real.polygamma 1 x ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos le_rfl hx; norm_num at h; exact h.ne'
  have hp1y : Real.polygamma 1 y ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos le_rfl hy; norm_num at h; exact h.ne'
  have hp1xy : Real.polygamma 1 (x + y) ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos le_rfl (add_pos hx hy); norm_num at h; exact h.ne'
  have hp2xy : Real.polygamma 2 (x + y) ≠ 0 := by
    have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) (add_pos hx hy)
    norm_num at h; linarith
  have hsup : 1 / Real.polygamma 1 x + 1 / Real.polygamma 1 y -
      1 / Real.polygamma 1 (x + y) ≠ 0 :=
    sub_ne_zero.mpr (inv_polygamma_one_strictSuperadd hx hy).ne
  rw [curvatureReductionRatio]
  field_simp [hp1x, hp1y, hp1xy, hp2xy, hsup]

/-- **Remark 4.3 reduction**: if $x \mapsto Q(x, y)$ is decreasing on $(0, \infty)$ for every
fixed $y > 0$, then $K(x, y)$ is decreasing in each of $x$ and $y$ on $(0, \infty)$. -/
theorem antitoneOn_curvatureReductionRatio_implies_monotone
    (hQ : ∀ y ∈ Ioi (0 : ℝ), AntitoneOn (fun x ↦ curvatureReductionRatio x y) (Ioi 0)) :
    (∀ y ∈ Ioi (0 : ℝ), AntitoneOn (fun x ↦ fisherRaoSectionalCurvature x y) (Ioi 0)) ∧
    (∀ x ∈ Ioi (0 : ℝ), AntitoneOn (fun y ↦ fisherRaoSectionalCurvature x y) (Ioi 0)) := by
  have hmono_x :
      ∀ y ∈ Ioi (0 : ℝ), AntitoneOn (fun x ↦ fisherRaoSectionalCurvature x y) (Ioi 0) := by
    intro y hy x₁ hx₁ x₂ hx₂ hx₁₂
    dsimp only
    rw [fisherRaoSectionalCurvature_rearranged hx₁ hy,
      fisherRaoSectionalCurvature_rearranged hx₂ hy]
    let g : ℝ → ℝ := fun t ↦ -Real.polygamma 2 t / (Real.polygamma 1 t) ^ 2
    have hg_pos {t : ℝ} (ht : 0 < t) : 0 < g t := by
      dsimp only [g]; rw [neg_div, neg_pos]
      exact Real.polygamma_two_div_polygamma_one_sq_lt_zero ht
    have hg_mono : MonotoneOn g (Ioi 0) := by
      intro t₁ ht₁ t₂ ht₂ ht₁₂
      dsimp only [g]; rw [neg_div, neg_div, neg_le_neg_iff]
      exact Real.strictAntiOn_polygamma_two_div_polygamma_one_sq.antitoneOn ht₁ ht₂ ht₁₂
    let R : ℝ → ℝ := fun x ↦ -curvatureReductionRatio x y
    have hR_pos {x : ℝ} (hx : 0 < x) : 0 < R x := by
      have hK := fisherRaoSectionalCurvature_neg hx hy
      rw [fisherRaoSectionalCurvature_rearranged hx hy] at hK
      have hgy := hg_pos hy
      have hgxy := hg_pos (add_pos hx hy)
      have hid : (1 / 4) * (Real.polygamma 2 x / (Real.polygamma 1 x) ^ 2) *
          (Real.polygamma 2 y / (Real.polygamma 1 y) ^ 2) *
          (Real.polygamma 2 (x + y) / (Real.polygamma 1 (x + y)) ^ 2) *
          ((Real.polygamma 1 x / Real.polygamma 2 x +
              Real.polygamma 1 y / Real.polygamma 2 y -
              Real.polygamma 1 (x + y) / Real.polygamma 2 (x + y)) /
            (1 / Real.polygamma 1 x + 1 / Real.polygamma 1 y -
              1 / Real.polygamma 1 (x + y)) ^ 2) =
          -(1 / 4) * g y * g (x + y) * R x := by
        dsimp only [g, R, curvatureReductionRatio]; ring
      rw [hid] at hK
      have hprod_pos : 0 < (1 / 4 : ℝ) * g y * g (x + y) := by positivity
      nlinarith
    have hR_mono : R x₁ ≤ R x₂ := neg_le_neg (hQ y hy hx₁ hx₂ hx₁₂)
    have hgy_pos : 0 < g y := hg_pos hy
    have hgxy_le : g (x₁ + y) ≤ g (x₂ + y) :=
      hg_mono (add_pos hx₁ hy) (add_pos hx₂ hy) (by linarith)
    have hprod_le : g y * g (x₁ + y) * R x₁ ≤ g y * g (x₂ + y) * R x₂ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgxy_le hgy_pos.le) hR_mono
        (hR_pos hx₁).le (mul_nonneg hgy_pos.le (hg_pos (add_pos hx₂ hy)).le)
    have hid1 : (1 / 4) * (Real.polygamma 2 x₁ / (Real.polygamma 1 x₁) ^ 2) *
        (Real.polygamma 2 y / (Real.polygamma 1 y) ^ 2) *
        (Real.polygamma 2 (x₁ + y) / (Real.polygamma 1 (x₁ + y)) ^ 2) *
        ((Real.polygamma 1 x₁ / Real.polygamma 2 x₁ +
            Real.polygamma 1 y / Real.polygamma 2 y -
            Real.polygamma 1 (x₁ + y) / Real.polygamma 2 (x₁ + y)) /
          (1 / Real.polygamma 1 x₁ + 1 / Real.polygamma 1 y -
            1 / Real.polygamma 1 (x₁ + y)) ^ 2) =
        -(1 / 4) * (g y * g (x₁ + y) * R x₁) := by
      dsimp only [g, R, curvatureReductionRatio]; ring
    have hid2 : (1 / 4) * (Real.polygamma 2 x₂ / (Real.polygamma 1 x₂) ^ 2) *
        (Real.polygamma 2 y / (Real.polygamma 1 y) ^ 2) *
        (Real.polygamma 2 (x₂ + y) / (Real.polygamma 1 (x₂ + y)) ^ 2) *
        ((Real.polygamma 1 x₂ / Real.polygamma 2 x₂ +
            Real.polygamma 1 y / Real.polygamma 2 y -
            Real.polygamma 1 (x₂ + y) / Real.polygamma 2 (x₂ + y)) /
          (1 / Real.polygamma 1 x₂ + 1 / Real.polygamma 1 y -
            1 / Real.polygamma 1 (x₂ + y)) ^ 2) =
        -(1 / 4) * (g y * g (x₂ + y) * R x₂) := by
      dsimp only [g, R, curvatureReductionRatio]; ring
    rw [hid1, hid2]
    linarith
  exact ⟨hmono_x, fun x hx y₁ hy₁ y₂ hy₂ hy₁₂ ↦ by
    dsimp only
    rw [fisherRaoSectionalCurvature_comm x y₁, fisherRaoSectionalCurvature_comm x y₂]
    exact hmono_x x hx hy₁ hy₂ hy₁₂⟩

end Papers.arxiv_2609_10628
