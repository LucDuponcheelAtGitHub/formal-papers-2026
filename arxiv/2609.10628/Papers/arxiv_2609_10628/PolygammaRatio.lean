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

public import PaperLib.Analysis.SpecialFunctions.DigammaBounds.PolygammaTuranRatio
public import Papers.arxiv_2609_10628.RatioConvexity

/-!
# Strict Convexity and Monotonicity of the Polygamma Ratio Function

This module formalizes the strict convexity and strict increase of
$$\Phi_{n,\alpha}(x) = \frac{1}{1 - \psi^{(n)}(x + \alpha) / \psi^{(n)}(x)}$$
on $(0, \infty)$ for every integer $n \ge 1$ and $\alpha > 0$, together with the third-order
polygamma quotient inequality $H''(x) \ge 0$, the alternative Laplace-transform monotonicity proof,
the duplication identities for $\psi'(2x)$ and $\psi''(2x)$, and the strict increase and sharp
range $(0, 2)$ of the third factor in the diagonal sectional curvature $\mathcal{K}(x)$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2609_10628

/-! ### Definition of `polygammaRatio` -/

/-- The polygamma ratio function
$\Phi_{n,\alpha}(x) = \frac{1}{1 - \psi^{(n)}(x + \alpha) / \psi^{(n)}(x)}$. -/
noncomputable def polygammaRatio (n : ℕ) (α x : ℝ) : ℝ :=
  shiftedRatio (fun t ↦ Real.polygamma n t) α x

/-- Definitional unfolding of `polygammaRatio`. -/
theorem polygammaRatio_def (n : ℕ) (α x : ℝ) :
    polygammaRatio n α x = 1 / (1 - Real.polygamma n (x + α) / Real.polygamma n x) := by
  rw [polygammaRatio, shiftedRatio_def]

/-- Pointwise evaluation of `polygammaRatio`. -/
@[simp, grind =]
theorem polygammaRatio_apply (n : ℕ) (α x : ℝ) :
    polygammaRatio n α x = 1 / (1 - Real.polygamma n (x + α) / Real.polygamma n x) :=
  polygammaRatio_def n α x

/-- Signed-polygamma form of `polygammaRatio`, cancelling the alternating sign `(-1)^(n + 1)`. -/
theorem polygammaRatio_eq_shiftedRatio_abs (n : ℕ) (α x : ℝ) :
    polygammaRatio n α x =
      shiftedRatio (fun t ↦ (-1 : ℝ) ^ (n + 1) * Real.polygamma n t) α x := by
  rw [polygammaRatio_apply, shiftedRatio_apply]
  have hs : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_mul_left _ _ hs]

/-! ### Properties of `H_n(x) = -ψ^{(n)}(x) / ψ^{(n + 1)}(x)` -/

private lemma polygamma_ne_zero_of_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Real.polygamma n x ≠ 0 :=
  right_ne_zero_of_mul (Real.neg_one_pow_mul_polygamma_pos hn hx).ne'

private lemma strictAntiOn_signed_polygamma {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun t ↦ (-1 : ℝ) ^ (n + 1) * Real.polygamma n t) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht ↦ (((Real.contDiffOn_polygamma_Ioi n).contDiffAt
      (isOpen_Ioi.mem_nhds ht)).differentiableAt (by norm_num)).continuousAt.const_mul
      _ |>.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  have hd : HasDerivAt (fun u ↦ (-1 : ℝ) ^ (n + 1) * Real.polygamma n u)
      ((-1 : ℝ) ^ (n + 1) * Real.polygamma (n + 1) t) t := by
    rw [Real.polygamma_succ]
    exact (((Real.contDiffOn_polygamma_Ioi n).contDiffAt
      (isOpen_Ioi.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt.const_mul _
  rw [hd.deriv]
  have hpos := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ n + 1) ht
  rw [pow_succ'] at hpos
  linarith

private lemma polygamma_sub_shift_ne_zero {n : ℕ} (hn : 1 ≤ n) {α x : ℝ}
    (hα : 0 < α) (hx : 0 < x) :
    Real.polygamma n x - Real.polygamma n (x + α) ≠ 0 := by
  have hlt := strictAntiOn_signed_polygamma hn hx (add_pos hx hα) (by linarith)
  dsimp only at hlt
  intro heq
  rw [sub_eq_zero.mp heq] at hlt
  exact lt_irrefl _ hlt

private lemma differentiableAt_polygammaRatio {n : ℕ} (hn : 1 ≤ n) {α x : ℝ}
    (hα : 0 < α) (hx : 0 < x) :
    DifferentiableAt ℝ (polygammaRatio n α) x := by
  have hsub := polygamma_sub_shift_ne_zero hn hα hx
  have heq : polygammaRatio n α =ᶠ[𝓝 x]
      fun t ↦ Real.polygamma n t / (Real.polygamma n t - Real.polygamma n (t + α)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    rw [polygammaRatio_apply]
    have ht0 : Real.polygamma n t ≠ 0 := polygamma_ne_zero_of_pos hn ht
    field_simp [ht0]
  have hd_num : DifferentiableAt ℝ (Real.polygamma n) x :=
    ((Real.contDiffOn_polygamma_Ioi n).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)
  have hd_shift : DifferentiableAt ℝ (fun t ↦ Real.polygamma n (t + α)) x :=
    (((Real.contDiffOn_polygamma_Ioi n).contDiffAt
      (isOpen_Ioi.mem_nhds (add_pos hx hα))).differentiableAt (by norm_num)).comp x
      ((differentiableAt_id).add_const α)
  exact (hd_num.div (hd_num.sub hd_shift) hsub).congr_of_eventuallyEq heq

/-- Derivative formula `H_n'(x) = 1 / R_n(x) - 1` for `H_n(x) = -ψ^{(n)}(x) / ψ^{(n + 1)}(x)` on
`(0, ∞)`. -/
theorem deriv_neg_polygamma_div_succ {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    deriv (fun t ↦ -Real.polygamma n t / Real.polygamma (n + 1) t) x =
      1 / Real.polygammaTuranRatio n x - 1 := by
  have hd0 : HasDerivAt (fun t ↦ -Real.polygamma n t) (-Real.polygamma (n + 1) x) x := by
    rw [Real.polygamma_succ]
    exact (((Real.contDiffOn_polygamma_Ioi n).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt.neg
  have hd1 : HasDerivAt (Real.polygamma (n + 1)) (Real.polygamma (n + 2) x) x := by
    rw [Real.polygamma_succ]
    exact (((Real.contDiffOn_polygamma_Ioi (n + 1)).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hp0 : Real.polygamma n x ≠ 0 := polygamma_ne_zero_of_pos hn hx
  have hp1 : Real.polygamma (n + 1) x ≠ 0 := polygamma_ne_zero_of_pos (by omega) hx
  have hp2 : Real.polygamma (n + 2) x ≠ 0 := polygamma_ne_zero_of_pos (by omega) hx
  have hdiv := (hd0.div hd1 hp1).deriv
  change deriv (fun t ↦ -Real.polygamma n t / Real.polygamma (n + 1) t) x = _ at hdiv
  rw [hdiv, Real.polygammaTuranRatio_apply]
  field_simp [hp0, hp1, hp2]
  ring

/-- `H_n'(x)` is strictly increasing on `(0, ∞)` for every `n ≥ 1`. -/
theorem strictMonoOn_deriv_neg_polygamma_div_succ {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (deriv (fun t ↦ -Real.polygamma n t / Real.polygamma (n + 1) t)) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  rw [deriv_neg_polygamma_div_succ hn hx₁, deriv_neg_polygamma_div_succ hn hx₂]
  have hR_pos {x : ℝ} (hx : 0 < x) : 0 < Real.polygammaTuranRatio n x := by
    have hmem : Real.polygammaTuranRatio n x ∈
        Ioo ((n : ℝ) / ((n : ℝ) + 1)) (((n : ℝ) + 1) / ((n : ℝ) + 2)) :=
      (Set.ext_iff.mp (Real.range_polygammaTuranRatio_Ioi hn) _).mp ⟨x, hx, rfl⟩
    exact lt_of_le_of_lt (by positivity) hmem.1
  have hR_lt : Real.polygammaTuranRatio n x₂ < Real.polygammaTuranRatio n x₁ :=
    Real.strictAntiOn_polygammaTuranRatio hn hx₁ hx₂ hx₁₂
  linarith [one_div_lt_one_div_of_lt (hR_pos hx₂) hR_lt]

/-- For `n ≥ 1` and `x > 0`, `H_n'(x) ∈ (1 / (n + 1), 1 / n) ⊂ (0, 1)`. -/
theorem deriv_neg_polygamma_div_succ_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    deriv (fun t ↦ -Real.polygamma n t / Real.polygamma (n + 1) t) x ∈
      Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) := by
  rw [deriv_neg_polygamma_div_succ hn hx]
  have hmem : Real.polygammaTuranRatio n x ∈
      Ioo ((n : ℝ) / ((n : ℝ) + 1)) (((n : ℝ) + 1) / ((n : ℝ) + 2)) :=
    (Set.ext_iff.mp (Real.range_polygammaTuranRatio_Ioi hn) _).mp ⟨x, hx, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hR_pos : 0 < Real.polygammaTuranRatio n x :=
    lt_of_le_of_lt (by positivity) hmem.1
  constructor
  · have h1 := one_div_lt_one_div_of_lt hR_pos hmem.2
    rw [one_div_div] at h1
    have heq : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 := by
      field_simp [hn1_pos.ne']; ring
    linarith
  · have h2 := one_div_lt_one_div_of_lt (by positivity) hmem.1
    rw [one_div_div] at h2
    have heq : ((n : ℝ) + 1) / (n : ℝ) = 1 / (n : ℝ) + 1 := by
      field_simp [hn_pos.ne']; ring
    linarith

/-- Nonnegativity of the second derivative `H_n''(x) ≥ 0` on `(0, ∞)` for `n ≥ 1`. -/
theorem iteratedDeriv_two_neg_polygamma_div_succ_nonneg {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ iteratedDeriv 2 (fun t ↦ -Real.polygamma n t / Real.polygamma (n + 1) t) x := by
  let H : ℝ → ℝ := fun t ↦ -Real.polygamma n t / Real.polygamma (n + 1) t
  have hH_smooth : ContDiffOn ℝ ∞ H (Ioi 0) :=
    (Real.contDiffOn_polygamma_Ioi n).neg.div (Real.contDiffOn_polygamma_Ioi (n + 1))
      fun t ht ↦ polygamma_ne_zero_of_pos (by omega) ht
  have hdH_smooth : ContDiffOn ℝ ∞ (deriv H) (Ioi 0) :=
    hH_smooth.deriv_of_isOpen isOpen_Ioi le_rfl
  have hdH_da : DifferentiableAt ℝ (deriv H) x :=
    (hdH_smooth.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hsl : Tendsto (fun h : ℝ ↦ (deriv H (x + h) - deriv H x) / h) (𝓝[>] 0)
      (𝓝 (deriv (deriv H) x)) := by
    simpa [div_eq_inv_mul] using hdH_da.hasDerivAt.tendsto_slope_zero_right
  refine ge_of_tendsto hsl ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact div_nonneg (sub_nonneg.mpr ((strictMonoOn_deriv_neg_polygamma_div_succ hn) hx
    (add_pos hx hh) (by linarith)).le) hh.le

/-- **Third-order polygamma quotient inequality**: for all `n ≥ 1` and `x > 0`,
$$\frac{1}{2}\left[\frac{\psi^{(n+2)}(x)}{\psi^{(n+1)}(x)} +
  \frac{\psi^{(n)}(x)\psi^{(n+3)}(x)}{(\psi^{(n+1)}(x))^2}\right] \ge
  \frac{\psi^{(n)}(x)(\psi^{(n+2)}(x))^2}{(\psi^{(n+1)}(x))^3}.$$ -/
theorem polygamma_quotient_ineq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Real.polygamma n x * (Real.polygamma (n + 2) x) ^ 2 / (Real.polygamma (n + 1) x) ^ 3 ≤
      (1 / 2) * (Real.polygamma (n + 2) x / Real.polygamma (n + 1) x +
        Real.polygamma n x * Real.polygamma (n + 3) x / (Real.polygamma (n + 1) x) ^ 2) := by
  have hH'' := iteratedDeriv_two_neg_polygamma_div_succ_nonneg hn hx
  have hp1 : Real.polygamma (n + 1) x ≠ 0 := polygamma_ne_zero_of_pos (by omega) hx
  have hd1_eq : deriv (fun t ↦ -Real.polygamma n t / Real.polygamma (n + 1) t) =ᶠ[𝓝 x]
      fun t ↦ Real.polygamma n t * Real.polygamma (n + 2) t /
        (Real.polygamma (n + 1) t) ^ 2 - 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    rw [deriv_neg_polygamma_div_succ hn ht, Real.polygammaTuranRatio_apply]
    have ht0 : Real.polygamma n t ≠ 0 := polygamma_ne_zero_of_pos hn ht
    have ht1 : Real.polygamma (n + 1) t ≠ 0 := polygamma_ne_zero_of_pos (by omega) ht
    have ht2 : Real.polygamma (n + 2) t ≠ 0 := polygamma_ne_zero_of_pos (by omega) ht
    field_simp [ht0, ht1, ht2]
  have hd_num : HasDerivAt (fun t ↦ Real.polygamma n t * Real.polygamma (n + 2) t)
      (Real.polygamma (n + 1) x * Real.polygamma (n + 2) x +
        Real.polygamma n x * Real.polygamma (n + 3) x) x := by
    have hda : HasDerivAt (Real.polygamma n) (Real.polygamma (n + 1) x) x := by
      rw [Real.polygamma_succ]
      exact (((Real.contDiffOn_polygamma_Ioi n).contDiffAt
        (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hdb : HasDerivAt (Real.polygamma (n + 2)) (Real.polygamma (n + 3) x) x := by
      rw [Real.polygamma_succ]
      exact (((Real.contDiffOn_polygamma_Ioi (n + 2)).contDiffAt
        (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    exact hda.mul hdb
  have hd_den : HasDerivAt (fun t ↦ (Real.polygamma (n + 1) t) ^ 2)
      (2 * Real.polygamma (n + 1) x * Real.polygamma (n + 2) x) x := by
    have hdc : HasDerivAt (Real.polygamma (n + 1)) (Real.polygamma (n + 2) x) x := by
      rw [Real.polygamma_succ]
      exact (((Real.contDiffOn_polygamma_Ioi (n + 1)).contDiffAt
        (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    convert hdc.pow 2 using 1; ring
  have hd2 := ((hd_num.div hd_den (pow_ne_zero 2 hp1)).sub_const (1 : ℝ)).congr_of_eventuallyEq
    hd1_eq
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv] at hH''
  have h_id : ((Real.polygamma (n + 1) x * Real.polygamma (n + 2) x +
        Real.polygamma n x * Real.polygamma (n + 3) x) * (Real.polygamma (n + 1) x) ^ 2 -
      Real.polygamma n x * Real.polygamma (n + 2) x *
        (2 * Real.polygamma (n + 1) x * Real.polygamma (n + 2) x)) /
      ((Real.polygamma (n + 1) x) ^ 2) ^ 2 - 0 =
      2 * ((1 / 2) * (Real.polygamma (n + 2) x / Real.polygamma (n + 1) x +
        Real.polygamma n x * Real.polygamma (n + 3) x / (Real.polygamma (n + 1) x) ^ 2) -
      Real.polygamma n x * (Real.polygamma (n + 2) x) ^ 2 / (Real.polygamma (n + 1) x) ^ 3) := by
    field_simp [hp1]; ring
  linarith

/-! ### Strict convexity and strict increase of `polygammaRatio` -/

/-- **Strict convexity of $\Phi_{n,\alpha}$**: for fixed $\alpha > 0$ and integer $n \ge 1$,
$\Phi_{n,\alpha}(x) = \frac{1}{1 - \psi^{(n)}(x + \alpha) / \psi^{(n)}(x)}$ is strictly convex on
$(0, \infty)$. -/
theorem strictConvexOn_polygammaRatio {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Ioi 0) (polygammaRatio n α) := by
  let f : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (n + 1) * Real.polygamma n t
  have hs : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf3 : ContDiffOn ℝ 3 f (Ioi 0) :=
    ((Real.contDiffOn_polygamma_Ioi n).of_le (by norm_num)).const_smul ((-1 : ℝ) ^ (n + 1))
  have hf_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x := fun _ hx ↦
    Real.neg_one_pow_mul_polygamma_pos hn hx
  have hf'_neg : ∀ x ∈ Ioi (0 : ℝ), deriv f x < 0 := by
    intro x hx
    have hd : HasDerivAt f ((-1 : ℝ) ^ (n + 1) * Real.polygamma (n + 1) x) x := by
      rw [Real.polygamma_succ]
      exact (((Real.contDiffOn_polygamma_Ioi n).contDiffAt
        (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt.const_mul _
    rw [hd.deriv]
    have hpos := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ n + 1) hx
    rw [pow_succ'] at hpos
    linarith
  have hH_eq : (fun t ↦ -f t / deriv f t) =
      fun t ↦ -Real.polygamma n t / Real.polygamma (n + 1) t := by
    ext t
    by_cases ht : 0 < t
    · have hd : HasDerivAt f ((-1 : ℝ) ^ (n + 1) * Real.polygamma (n + 1) t) t := by
        rw [Real.polygamma_succ]
        exact (((Real.contDiffOn_polygamma_Ioi n).contDiffAt
          (isOpen_Ioi.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt.const_mul _
      dsimp only [f]
      rw [hd.deriv]
      field_simp [hs]
    · have hd0 : deriv f t = (-1 : ℝ) ^ (n + 1) * deriv (Real.polygamma n) t :=
        deriv_const_mul_field ((-1 : ℝ) ^ (n + 1))
      dsimp only [f]
      rw [hd0, Real.polygamma_succ]
      field_simp [hs]
  have hH'_mem : ∀ x ∈ Ioi (0 : ℝ), deriv (fun t ↦ -f t / deriv f t) x ∈ Ioo 0 1 := by
    intro x hx
    rw [hH_eq]
    have hmem := deriv_neg_polygamma_div_succ_mem_Ioo hn hx
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    exact ⟨lt_trans (by positivity) hmem.1,
      lt_of_lt_of_le hmem.2 (div_le_one_of_le₀ hn_ge_one hn_pos.le)⟩
  have hH''_nonneg : ∀ x ∈ Ioi (0 : ℝ),
      0 ≤ iteratedDeriv 2 (fun t ↦ -f t / deriv f t) x := by
    intro x hx
    rw [hH_eq]
    exact iteratedDeriv_two_neg_polygamma_div_succ_nonneg hn hx
  have hconv := strictConvexOn_shiftedRatio hf3 hf_pos hf'_neg hH'_mem hH''_nonneg hα
  convert hconv using 1
  ext x
  exact polygammaRatio_eq_shiftedRatio_abs n α x

/-- Explicit first-derivative identity for $\Phi_{n,\alpha}(x)$ on $(0, \infty)$. -/
theorem deriv_polygammaRatio_eq {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {x : ℝ} (hx : 0 < x) :
    deriv (polygammaRatio n α) x =
      (Real.polygamma (n + 1) x * Real.polygamma (n + 1) (x + α) /
        (Real.polygamma n x - Real.polygamma n (x + α)) ^ 2) *
      (Real.polygamma n x / Real.polygamma (n + 1) x -
        Real.polygamma n (x + α) / Real.polygamma (n + 1) (x + α)) := by
  have hxa : 0 < x + α := add_pos hx hα
  have hp1 : Real.polygamma (n + 1) x ≠ 0 := polygamma_ne_zero_of_pos (by omega) hx
  have hp1a : Real.polygamma (n + 1) (x + α) ≠ 0 :=
    polygamma_ne_zero_of_pos (by omega) hxa
  have hsub_ne := polygamma_sub_shift_ne_zero hn hα hx
  have heq : polygammaRatio n α =ᶠ[𝓝 x]
      fun t ↦ Real.polygamma n t / (Real.polygamma n t - Real.polygamma n (t + α)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    rw [polygammaRatio_apply]
    have ht0 : Real.polygamma n t ≠ 0 := polygamma_ne_zero_of_pos hn ht
    field_simp [ht0]
  have hd_num : HasDerivAt (Real.polygamma n) (Real.polygamma (n + 1) x) x := by
    rw [Real.polygamma_succ]
    exact (((Real.contDiffOn_polygamma_Ioi n).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hd_shift : HasDerivAt (fun t ↦ Real.polygamma n (t + α))
      (Real.polygamma (n + 1) (x + α)) x := by
    rw [Real.polygamma_succ]
    exact ((((Real.contDiffOn_polygamma_Ioi n).contDiffAt
      (isOpen_Ioi.mem_nhds hxa)).differentiableAt (by norm_num)).hasDerivAt.comp x
        ((hasDerivAt_id' x).add_const α)).congr_deriv (mul_one _)
  have hd_quot := (hd_num.div (hd_num.sub hd_shift) hsub_ne).congr_of_eventuallyEq heq
  rw [hd_quot.deriv]
  calc
    (Real.polygamma (n + 1) x * (Real.polygamma n x - Real.polygamma n (x + α)) -
        Real.polygamma n x * (Real.polygamma (n + 1) x - Real.polygamma (n + 1) (x + α))) /
      (Real.polygamma n x - Real.polygamma n (x + α)) ^ 2
      = (Real.polygamma (n + 1) x * Real.polygamma (n + 1) (x + α) /
          (Real.polygamma n x - Real.polygamma n (x + α)) ^ 2) *
        (Real.polygamma n x / Real.polygamma (n + 1) x -
          Real.polygamma n (x + α) / Real.polygamma (n + 1) (x + α)) := by
      field_simp [hp1, hp1a, hsub_ne]; ring

/-- Boundary derivative limit $\lim_{x \to 0^+} \Phi_{n,\alpha}'(x) = 0$ for $n \ge 1$ and
$\alpha > 0$. -/
theorem tendsto_deriv_polygammaRatio_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    Tendsto (deriv (polygammaRatio n α)) (𝓝[>] 0) (𝓝 0) := by
  have heq : deriv (polygammaRatio n α) =ᶠ[𝓝[>] 0]
      fun x ↦ (x ^ n * (x ^ (n + 2) * Real.polygamma (n + 1) x) *
        Real.polygamma (n + 1) (x + α) /
        (x ^ (n + 1) * Real.polygamma n x - x ^ (n + 1) * Real.polygamma n (x + α)) ^ 2) *
      (x * (x ^ (n + 1) * Real.polygamma n x) / (x ^ (n + 2) * Real.polygamma (n + 1) x) -
        Real.polygamma n (x + α) / Real.polygamma (n + 1) (x + α)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [deriv_polygammaRatio_eq hn hα hx]
    have hxne : x ≠ 0 := hx.ne'
    have hpow : x ^ n * x ^ (n + 2) = (x ^ (n + 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    have hp1 : Real.polygamma (n + 1) x ≠ 0 := polygamma_ne_zero_of_pos (by omega) hx
    have hsub := polygamma_sub_shift_ne_zero hn hα hx
    have hsub_pow :
        x ^ (n + 1) * Real.polygamma n x - x ^ (n + 1) * Real.polygamma n (x + α) ≠ 0 := by
      rw [← mul_sub]; exact mul_ne_zero (pow_ne_zero _ hxne) hsub
    field_simp [hxne, hp1, hsub, hsub_pow]
    linear_combination Real.polygamma (n + 1) (x + α) * Real.polygamma n x * x * hpow
  rw [tendsto_congr' heq]
  have hlim0 := Real.tendsto_pow_mul_polygamma_nhdsGT_zero hn
  have hlim1 := Real.tendsto_pow_mul_polygamma_nhdsGT_zero (by omega : 1 ≤ n + 1)
  have h0_nhds : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hc_p0a : Tendsto (fun x : ℝ ↦ Real.polygamma n (x + α)) (𝓝[>] 0)
      (𝓝 (Real.polygamma n α)) := by
    have hc : ContinuousAt (Real.polygamma n) α :=
      ((Real.contDiffOn_polygamma_Ioi n).contDiffAt
        (isOpen_Ioi.mem_nhds hα)).differentiableAt (by norm_num) |>.continuousAt
    have hadd : Tendsto (fun x : ℝ ↦ x + α) (𝓝[>] 0) (𝓝 α) := by
      simpa using h0_nhds.add_const α
    exact hc.tendsto.comp hadd
  have hc_p1a : Tendsto (fun x : ℝ ↦ Real.polygamma (n + 1) (x + α)) (𝓝[>] 0)
      (𝓝 (Real.polygamma (n + 1) α)) := by
    have hc : ContinuousAt (Real.polygamma (n + 1)) α :=
      ((Real.contDiffOn_polygamma_Ioi (n + 1)).contDiffAt
        (isOpen_Ioi.mem_nhds hα)).differentiableAt (by norm_num) |>.continuousAt
    have hadd : Tendsto (fun x : ℝ ↦ x + α) (𝓝[>] 0) (𝓝 α) := by
      simpa using h0_nhds.add_const α
    exact hc.tendsto.comp hadd
  have hpow0 : Tendsto (fun x : ℝ ↦ x ^ n) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : n ≠ 0)] using
      ((continuous_pow n).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hpow1 : Tendsto (fun x : ℝ ↦ x ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero n)] using
      ((continuous_pow (n + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto (fun x : ℝ ↦
      (x ^ (n + 1) * Real.polygamma n x - x ^ (n + 1) * Real.polygamma n (x + α)) ^ 2)
      (𝓝[>] 0) (𝓝 (((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) - 0 * Real.polygamma n α) ^ 2)) :=
    (hlim0.sub (hpow1.mul hc_p0a)).pow 2
  have hden_ne : ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) - 0 * Real.polygamma n α) ^ 2 ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  have hfac1 : Tendsto (fun x : ℝ ↦
      x ^ n * (x ^ (n + 2) * Real.polygamma (n + 1) x) * Real.polygamma (n + 1) (x + α) /
        (x ^ (n + 1) * Real.polygamma n x - x ^ (n + 1) * Real.polygamma n (x + α)) ^ 2)
      (𝓝[>] 0)
      (𝓝 (0 * ((-1 : ℝ) ^ (n + 1 + 1) * ((n + 1).factorial : ℝ)) * Real.polygamma (n + 1) α /
        ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) - 0 * Real.polygamma n α) ^ 2)) :=
    ((hpow0.mul hlim1).mul hc_p1a).div hden_lim hden_ne
  have hden2_ne : (-1 : ℝ) ^ (n + 1 + 1) * ((n + 1).factorial : ℝ) ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  have hp1a_ne : Real.polygamma (n + 1) α ≠ 0 := polygamma_ne_zero_of_pos (by omega) hα
  have hfac2 : Tendsto (fun x : ℝ ↦
      x * (x ^ (n + 1) * Real.polygamma n x) / (x ^ (n + 2) * Real.polygamma (n + 1) x) -
        Real.polygamma n (x + α) / Real.polygamma (n + 1) (x + α))
      (𝓝[>] 0)
      (𝓝 (0 * ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ)) /
        ((-1 : ℝ) ^ (n + 1 + 1) * ((n + 1).factorial : ℝ)) -
        Real.polygamma n α / Real.polygamma (n + 1) α)) :=
    ((h0_nhds.mul hlim0).div hlim1 hden2_ne).sub (hc_p0a.div hc_p1a hp1a_ne)
  convert hfac1.mul hfac2 using 1
  norm_num

/-- **Strict increase of $\Phi_{n,\alpha}$**: for fixed $\alpha > 0$ and integer $n \ge 1$,
$\Phi_{n,\alpha}$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_polygammaRatio {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (polygammaRatio n α) (Ioi 0) := by
  have hconv := strictConvexOn_polygammaRatio hn hα
  have hd_mono : StrictMonoOn (deriv (polygammaRatio n α)) (Ioi 0) :=
    hconv.strictMonoOn_deriv fun x hx ↦ differentiableAt_polygammaRatio hn hα hx
  have hd_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < deriv (polygammaRatio n α) x := by
    intro x hx
    obtain ⟨y, hy0, hyx⟩ := exists_between hx
    have hge : 0 ≤ deriv (polygammaRatio n α) y := by
      refine le_of_tendsto (f := deriv (polygammaRatio n α))
        (tendsto_deriv_polygammaRatio_nhdsGT_zero hn hα) ?_
      filter_upwards [Ioo_mem_nhdsGT hy0] with z hz
      exact (hd_mono hz.1 hy0 hz.2).le
    exact lt_of_le_of_lt hge (hd_mono hy0 hx hyx)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (differentiableAt_polygammaRatio hn hα hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  exact hd_pos x hx

/-! ### Alternative Laplace-transform proof of strict increase -/

/-- For `n ≥ 1` and `α > 0`, the ratio `x ↦ ψ^{(n)}(x + α) / ψ^{(n)}(x)` is strictly increasing on
`(0, ∞)` via the Laplace-transform ratio monotonicity rule. -/
theorem strictMonoOn_polygamma_add_div_polygamma {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun x ↦ Real.polygamma n (x + α) / Real.polygamma n x) (Ioi 0) := by
  let A : ℝ → ℝ := fun t ↦ t ^ n * Real.exp (-α * t) / (1 - Real.exp (-t))
  let B : ℝ → ℝ := fun t ↦ t ^ n / (1 - Real.exp (-t))
  have h1e (t : ℝ) (ht : 0 < t) : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hB : ∀ t ∈ Ioi (0 : ℝ), 0 < B t := fun t ht ↦
    div_pos (pow_pos ht n) (h1e t ht)
  have hanti : StrictAntiOn (fun t ↦ A t / B t) (Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    dsimp only [A, B]
    have ht1 : t₁ ^ n ≠ 0 := pow_ne_zero n ht₁.ne'
    have ht2 : t₂ ^ n ≠ 0 := pow_ne_zero n ht₂.ne'
    have he1 : 1 - Real.exp (-t₁) ≠ 0 := (h1e t₁ ht₁).ne'
    have he2 : 1 - Real.exp (-t₂) ≠ 0 := (h1e t₂ ht₂).ne'
    field_simp [ht1, ht2, he1, he2]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hmono_neg : StrictMonoOn (fun t ↦ (-A t) / B t) (Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    dsimp only
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact hanti ht₁ ht₂ ht₁₂
  have hA_int : ∀ x ∈ Ioi (0 : ℝ), IntegrableOn (fun t ↦ (-A t) * Real.exp (-x * t)) (Ioi 0) := by
    intro x hx
    have h1 := (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hn (add_pos hx hα)).neg
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [A]
    simp only [Pi.neg_apply]
    have hexp : Real.exp (-(x + α) * t) = Real.exp (-α * t) * Real.exp (-x * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hB_int : ∀ x ∈ Ioi (0 : ℝ), IntegrableOn (fun t ↦ B t * Real.exp (-x * t)) (Ioi 0) := by
    intro x hx
    refine (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hn hx).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [B]; ring
  have hlap := Real.strictAntiOn_laplace_ratio_of_strictMonoOn hB hmono_neg hA_int hB_int
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  have hnum (x : ℝ) (hx : 0 < x) :
      (∫ t in Ioi (0 : ℝ), (-A t) * Real.exp (-x * t)) =
        -((-1 : ℝ) ^ (n + 1) * Real.polygamma n (x + α)) := by
    rw [Real.neg_one_pow_mul_polygamma_eq_integral hn (add_pos hx hα), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [A]
    have hexp : Real.exp (-(x + α) * t) = Real.exp (-α * t) * Real.exp (-x * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hden (x : ℝ) (hx : 0 < x) :
      (∫ t in Ioi (0 : ℝ), B t * Real.exp (-x * t)) =
        (-1 : ℝ) ^ (n + 1) * Real.polygamma n x := by
    rw [Real.neg_one_pow_mul_polygamma_eq_integral hn hx]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [B]; ring
  have hlt := hlap hx₁ hx₂ hx₁₂
  dsimp only at hlt
  rw [hnum x₁ hx₁, hden x₁ hx₁, hnum x₂ hx₂, hden x₂ hx₂, neg_div, neg_div, neg_lt_neg_iff] at hlt
  have hs : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rwa [mul_div_mul_left _ _ hs, mul_div_mul_left _ _ hs] at hlt

/-- Alternative proof of strict increase of $\Phi_{n,\alpha}$ on $(0, \infty)$ deduced directly from
the Laplace-transform monotonicity of $\psi^{(n)}(x + \alpha) / \psi^{(n)}(x)$. -/
theorem strictMonoOn_polygammaRatio_of_laplace {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (polygammaRatio n α) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  rw [polygammaRatio_apply, polygammaRatio_apply]
  have hratio_pos (x : ℝ) (hx : 0 < x) : 0 < 1 - Real.polygamma n (x + α) / Real.polygamma n x := by
    rw [sub_pos]
    have hs : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [← mul_div_mul_left _ _ hs, div_lt_one (Real.neg_one_pow_mul_polygamma_pos hn hx)]
    exact strictAntiOn_signed_polygamma hn hx (add_pos hx hα) (by linarith)
  have hq_lt : Real.polygamma n (x₁ + α) / Real.polygamma n x₁ <
      Real.polygamma n (x₂ + α) / Real.polygamma n x₂ :=
    strictMonoOn_polygamma_add_div_polygamma hn hα hx₁ hx₂ hx₁₂
  exact one_div_lt_one_div_of_lt (hratio_pos x₂ hx₂) (by linarith)

/-! ### Duplication identities and the third factor of $\mathcal{K}(x)$ -/

/-- First derivative of the polygamma duplication formula on $(0, \infty)$:
$\psi'(2x) = \frac{1}{4}\bigl[\psi'(x) + \psi'(x + \tfrac{1}{2})\bigr]$. -/
theorem polygamma_one_two_mul {x : ℝ} (hx : 0 < x) :
    Real.polygamma 1 (2 * x) = (1 / 4) * (Real.polygamma 1 x + Real.polygamma 1 (x + 1 / 2)) := by
  have h := Real.two_pow_mul_polygamma_two_mul_of_pos le_rfl hx
  norm_num at h
  linarith

/-- Second derivative of the polygamma duplication formula on $(0, \infty)$:
$\psi''(2x) = \frac{1}{8}\bigl[\psi''(x) + \psi''(x + \tfrac{1}{2})\bigr]$. -/
theorem polygamma_two_two_mul {x : ℝ} (hx : 0 < x) :
    Real.polygamma 2 (2 * x) = (1 / 8) * (Real.polygamma 2 x + Real.polygamma 2 (x + 1 / 2)) := by
  have h := Real.two_pow_mul_polygamma_two_mul_of_pos (by omega : 1 ≤ 2) hx
  norm_num at h
  linarith

/-- The third factor appearing in the diagonal sectional curvature $\mathcal{K}(x)$:
$$T(x) = \frac{2\psi'(x)\psi''(2x) - \psi'(2x)\psi''(x)}{[\psi'(x) - 2\psi'(2x)]^2}.$$ -/
@[expose] noncomputable def curvatureThirdFactor (x : ℝ) : ℝ :=
  (2 * Real.polygamma 1 x * Real.polygamma 2 (2 * x) -
      Real.polygamma 1 (2 * x) * Real.polygamma 2 x) /
    (Real.polygamma 1 x - 2 * Real.polygamma 1 (2 * x)) ^ 2

/-- Definitional unfolding of `curvatureThirdFactor`. -/
theorem curvatureThirdFactor_def (x : ℝ) :
    curvatureThirdFactor x =
      (2 * Real.polygamma 1 x * Real.polygamma 2 (2 * x) -
          Real.polygamma 1 (2 * x) * Real.polygamma 2 x) /
        (Real.polygamma 1 x - 2 * Real.polygamma 1 (2 * x)) ^ 2 :=
  rfl

/-- Pointwise evaluation of `curvatureThirdFactor`. -/
@[simp, grind =]
theorem curvatureThirdFactor_apply (x : ℝ) :
    curvatureThirdFactor x =
      (2 * Real.polygamma 1 x * Real.polygamma 2 (2 * x) -
          Real.polygamma 1 (2 * x) * Real.polygamma 2 x) /
        (Real.polygamma 1 x - 2 * Real.polygamma 1 (2 * x)) ^ 2 :=
  rfl

/-- Duplication-formula identity expressing `curvatureThirdFactor x` as
$\Phi_{1, 1/2}'(x)$ for $x > 0$. -/
theorem curvatureThirdFactor_eq_deriv_polygammaRatio {x : ℝ} (hx : 0 < x) :
    curvatureThirdFactor x = deriv (polygammaRatio 1 (1 / 2)) x := by
  rw [curvatureThirdFactor_apply, polygamma_one_two_mul hx, polygamma_two_two_mul hx,
    deriv_polygammaRatio_eq le_rfl (by norm_num : (0 : ℝ) < 1 / 2) hx]
  have hp1 : Real.polygamma 1 x ≠ 0 := polygamma_ne_zero_of_pos le_rfl hx
  have hp1h : Real.polygamma 1 (x + 1 / 2) ≠ 0 := polygamma_ne_zero_of_pos le_rfl (by linarith)
  have hsub := polygamma_sub_shift_ne_zero le_rfl (by norm_num : (0 : ℝ) < 1 / 2) hx
  have hden_eq :
      Real.polygamma 1 x - 2 * ((1 / 4) * (Real.polygamma 1 x + Real.polygamma 1 (x + 1 / 2))) =
        (1 / 2) * (Real.polygamma 1 x - Real.polygamma 1 (x + 1 / 2)) := by ring
  have h2_eq : Real.polygamma (1 + 1) x = Real.polygamma 2 x := rfl
  have h2h_eq : Real.polygamma (1 + 1) (x + 1 / 2) = Real.polygamma 2 (x + 1 / 2) := rfl
  rw [hden_eq, h2_eq, h2h_eq]
  have hp2 : Real.polygamma 2 x ≠ 0 := polygamma_ne_zero_of_pos (by omega) hx
  have hp2h : Real.polygamma 2 (x + 1 / 2) ≠ 0 := polygamma_ne_zero_of_pos (by omega) (by linarith)
  set a1 := Real.polygamma 1 x
  set b1 := Real.polygamma 1 (x + 1 / 2)
  set a2 := Real.polygamma 2 x
  set b2 := Real.polygamma 2 (x + 1 / 2)
  field_simp [hp1, hp1h, hp2, hp2h, hsub]
  ring

/-- `curvatureThirdFactor` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_curvatureThirdFactor : StrictMonoOn curvatureThirdFactor (Ioi 0) := by
  have hconv :=
    (strictConvexOn_polygammaRatio le_rfl (by norm_num : (0 : ℝ) < 1 / 2)).strictMonoOn_deriv
      fun x hx ↦ differentiableAt_polygammaRatio le_rfl (by norm_num : (0 : ℝ) < 1 / 2) hx
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  rw [curvatureThirdFactor_eq_deriv_polygammaRatio hx₁,
    curvatureThirdFactor_eq_deriv_polygammaRatio hx₂]
  exact hconv hx₁ hx₂ hx₁₂

/-- Boundary limit $\lim_{x \to 0^+} T(x) = 0$. -/
theorem tendsto_curvatureThirdFactor_nhdsGT_zero :
    Tendsto curvatureThirdFactor (𝓝[>] 0) (𝓝 0) := by
  have heq : curvatureThirdFactor =ᶠ[𝓝[>] 0] deriv (polygammaRatio 1 (1 / 2)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact curvatureThirdFactor_eq_deriv_polygammaRatio hx
  rw [tendsto_congr' heq]
  exact tendsto_deriv_polygammaRatio_nhdsGT_zero le_rfl (by norm_num)

/-- Positivity of `curvatureThirdFactor x` for all `x > 0`. -/
theorem curvatureThirdFactor_pos {x : ℝ} (hx : 0 < x) : 0 < curvatureThirdFactor x := by
  obtain ⟨y, hy0, hyx⟩ := exists_between hx
  have hge : 0 ≤ curvatureThirdFactor y := by
    refine le_of_tendsto (f := curvatureThirdFactor)
      tendsto_curvatureThirdFactor_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hy0] with z hz
    exact (strictMonoOn_curvatureThirdFactor hz.1 hy0 hz.2).le
  exact lt_of_le_of_lt hge (strictMonoOn_curvatureThirdFactor hy0 hx hyx)

private lemma tendsto_pow_succ_mul_polygamma_sub_half_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun x : ℝ ↦ x ^ (m + 1) * (Real.polygamma m x - Real.polygamma m (x + 1 / 2)))
      atTop (𝓝 ((1 / 2 : ℝ) * ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ)))) := by
  have hm1 : 1 ≤ m + 1 := by omega
  have hlim := Real.tendsto_pow_mul_polygamma_atTop hm1
  simp only [Nat.add_sub_cancel] at hlim
  have hsigned_lim :
      Tendsto (fun x : ℝ ↦ x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) x))
        atTop (𝓝 (m.factorial : ℝ)) := by
    have heq : (fun x : ℝ ↦ x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) x)) =
        fun x ↦ (-1 : ℝ) ^ (m + 2) * (x ^ (m + 1) * Real.polygamma (m + 1) x) := by
      ext x; ring
    rw [heq]
    convert hlim.const_mul ((-1 : ℝ) ^ (m + 2)) using 2
    have hsq : (-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 2) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨m + 2, by omega⟩
    calc
      (m.factorial : ℝ) = 1 * (m.factorial : ℝ) := (one_mul _).symm
      _ = ((-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 2)) * (m.factorial : ℝ) := by rw [hsq]
      _ = (-1 : ℝ) ^ (m + 2) * ((-1 : ℝ) ^ (m + 1 + 1) * (m.factorial : ℝ)) := by ring
  have hrat : Tendsto (fun x : ℝ ↦ x / (x + 1 / 2)) atTop (𝓝 1) := by
    have heq3 : (fun x : ℝ ↦ x / (x + 1 / 2)) =ᶠ[atTop] fun x ↦ 1 / (1 + (1 / 2) / x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne', (by linarith : x + 1 / 2 ≠ 0)]
    rw [tendsto_congr' heq3]
    have hlim0 : Tendsto (fun x : ℝ ↦ 1 + (1 / 2) / x) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    convert (tendsto_const_nhds (x := (1 : ℝ))).div hlim0 (by norm_num : (1 : ℝ) + 0 ≠ 0) using 1
    norm_num
  have hsigned_shift :
      Tendsto (fun x : ℝ ↦ x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2)))
        atTop (𝓝 (m.factorial : ℝ)) := by
    have heq2 :
        (fun x : ℝ ↦
            x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2))) =ᶠ[atTop]
          fun x ↦ (x / (x + 1 / 2)) ^ (m + 1) *
            ((x + 1 / 2) ^ (m + 1) *
              ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hxh : x + 1 / 2 ≠ 0 := by linarith
      rw [div_pow, div_mul_eq_mul_div]
      symm
      calc
        x ^ (m + 1) *
            ((x + 1 / 2) ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2))) /
          (x + 1 / 2) ^ (m + 1)
          = (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2))) *
              (x + 1 / 2) ^ (m + 1) / (x + 1 / 2) ^ (m + 1) := by ring
        _ = x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2)) :=
              mul_div_cancel_right₀ _ (pow_ne_zero (m + 1) hxh)
    rw [tendsto_congr' heq2]
    have hcomp := hsigned_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ))))
    simpa using (hrat.pow (m + 1)).mul hcomp
  have hbounds : ∀ᶠ x : ℝ in atTop,
      ((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
          (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2))) ≤
        x ^ (m + 1) * (Real.polygamma m x - Real.polygamma m (x + 1 / 2)) ∧
      x ^ (m + 1) * (Real.polygamma m x - Real.polygamma m (x + 1 / 2)) ≤
        ((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
          (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) x)) ∨
      ((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
          (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) x)) ≤
        x ^ (m + 1) * (Real.polygamma m x - Real.polygamma m (x + 1 / 2)) ∧
      x ^ (m + 1) * (Real.polygamma m x - Real.polygamma m (x + 1 / 2)) ≤
        ((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
          (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmvt := exists_hasDerivAt_eq_slope (Real.polygamma m) (Real.polygamma (m + 1))
      (by linarith : x < x + 1 / 2)
      ((Real.contDiffOn_polygamma_Ioi m).continuousOn.mono fun t ht ↦ lt_of_lt_of_le hx ht.1)
      fun t ht ↦ by
        rw [Real.polygamma_succ]
        exact (((Real.contDiffOn_polygamma_Ioi m).contDiffAt
          (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hx ht.1.le))).differentiableAt
            (by norm_num)).hasDerivAt
    rcases hmvt with ⟨c, ⟨hxc, hcx⟩, hc_eq⟩
    have hc_pos : 0 < c := hx.trans hxc
    have hanti := strictAntiOn_signed_polygamma hm1
    have hlow : (-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2) ≤
        (-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) c :=
      (hanti hc_pos (by linarith : 0 < x + 1 / 2) hcx).le
    have hup : (-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) c ≤
        (-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) x :=
      (hanti hx hc_pos hxc).le
    have hdiff_id :
        x ^ (m + 1) * (Real.polygamma m x - Real.polygamma m (x + 1 / 2)) =
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
            (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) c)) := by
      have h12 : x + 1 / 2 - x = 1 / 2 := by ring
      rw [h12] at hc_eq
      have hsub_eq : Real.polygamma m x - Real.polygamma m (x + 1 / 2) =
          -(1 / 2) * Real.polygamma (m + 1) c := by linarith
      rw [hsub_eq]
      have hpow_id : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 2) = -1 := by
        rw [← pow_add, show m + 1 + (m + 2) = 2 * (m + 1) + 1 by omega, pow_succ]
        rw [Even.neg_one_pow ⟨m + 1, by omega⟩]
        ring
      calc
        x ^ (m + 1) * (-(1 / 2) * Real.polygamma (m + 1) c)
          = (1 / 2 : ℝ) * (-1) * (x ^ (m + 1) * Real.polygamma (m + 1) c) := by ring
        _ = (1 / 2 : ℝ) * ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 2)) *
              (x ^ (m + 1) * Real.polygamma (m + 1) c) := by rw [hpow_id]
        _ = ((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
              (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) c)) := by ring
    have hlow_x := mul_le_mul_of_nonneg_left hlow (pow_nonneg hx.le (m + 1))
    have hup_x := mul_le_mul_of_nonneg_left hup (pow_nonneg hx.le (m + 1))
    rw [hdiff_id]
    rcases neg_one_pow_eq_or ℝ (m + 1) with hs | hs
    · left
      have hc_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1) := by rw [hs]; norm_num
      exact ⟨mul_le_mul_of_nonneg_left hlow_x hc_nonneg,
        mul_le_mul_of_nonneg_left hup_x hc_nonneg⟩
    · right
      have hc_nonpos : (1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1) ≤ 0 := by rw [hs]; norm_num
      exact ⟨mul_le_mul_of_nonpos_left hup_x hc_nonpos,
        mul_le_mul_of_nonpos_left hlow_x hc_nonpos⟩
  have h1_lim := hsigned_shift.const_mul ((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1))
  have h2_lim := hsigned_lim.const_mul ((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1))
  have h_env : ∀ᶠ x : ℝ in atTop,
      min (((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
            (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2))))
          (((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
            (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) x))) ≤
        x ^ (m + 1) * (Real.polygamma m x - Real.polygamma m (x + 1 / 2)) ∧
      x ^ (m + 1) * (Real.polygamma m x - Real.polygamma m (x + 1 / 2)) ≤
      max (((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
            (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2))))
          (((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
            (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) x))) := by
    filter_upwards [hbounds] with x hx_b
    rcases hx_b with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
  have hmin_lim :
      Tendsto (fun x : ℝ ↦
        min (((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
              (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2))))
            (((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
              (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) x))))
        atTop (𝓝 ((1 / 2 : ℝ) * ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ)))) := by
    convert h1_lim.min h2_lim using 1
    rw [min_self]; congr 1; ring
  have hmax_lim :
      Tendsto (fun x : ℝ ↦
        max (((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
              (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) (x + 1 / 2))))
            (((1 / 2 : ℝ) * (-1 : ℝ) ^ (m + 1)) *
              (x ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * Real.polygamma (m + 1) x))))
        atTop (𝓝 ((1 / 2 : ℝ) * ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ)))) := by
    convert h1_lim.max h2_lim using 1
    rw [max_self]; congr 1; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin_lim hmax_lim
    (h_env.mono fun _ h ↦ h.1) (h_env.mono fun _ h ↦ h.2)

/-- Asymptotic limit $\lim_{x \to +\infty} T(x) = 2$. -/
theorem tendsto_curvatureThirdFactor_atTop :
    Tendsto curvatureThirdFactor atTop (𝓝 2) := by
  have heq : curvatureThirdFactor =ᶠ[atTop]
      fun x ↦ ((x ^ 2 * (Real.polygamma 1 x - Real.polygamma 1 (x + 1 / 2))) *
          ((x / (x + 1 / 2)) ^ 2 * ((x + 1 / 2) ^ 2 * Real.polygamma 2 (x + 1 / 2))) -
        ((x / (x + 1 / 2)) * ((x + 1 / 2) * Real.polygamma 1 (x + 1 / 2))) *
          (x ^ 3 * (Real.polygamma 2 x - Real.polygamma 2 (x + 1 / 2)))) /
        (x ^ 2 * (Real.polygamma 1 x - Real.polygamma 1 (x + 1 / 2))) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [curvatureThirdFactor_eq_deriv_polygammaRatio hx,
      deriv_polygammaRatio_eq le_rfl (by norm_num : (0 : ℝ) < 1 / 2) hx]
    have hxne : x ≠ 0 := hx.ne'
    have hxh : x + 1 / 2 ≠ 0 := by linarith
    have hp1 : Real.polygamma 1 x ≠ 0 := polygamma_ne_zero_of_pos le_rfl hx
    have hp1h : Real.polygamma 1 (x + 1 / 2) ≠ 0 := polygamma_ne_zero_of_pos le_rfl (by linarith)
    have hp2 : Real.polygamma 2 x ≠ 0 := polygamma_ne_zero_of_pos (by omega) hx
    have hp2h : Real.polygamma 2 (x + 1 / 2) ≠ 0 :=
      polygamma_ne_zero_of_pos (by omega) (by linarith)
    have hsub := polygamma_sub_shift_ne_zero le_rfl (by norm_num : (0 : ℝ) < 1 / 2) hx
    have h2_eq : Real.polygamma (1 + 1) x = Real.polygamma 2 x := rfl
    have h2h_eq : Real.polygamma (1 + 1) (x + 1 / 2) = Real.polygamma 2 (x + 1 / 2) := rfl
    rw [h2_eq, h2h_eq]
    set a1 := Real.polygamma 1 x
    set b1 := Real.polygamma 1 (x + 1 / 2)
    set a2 := Real.polygamma 2 x
    set b2 := Real.polygamma 2 (x + 1 / 2)
    field_simp [hxne, hxh, hp1, hp1h, hp2, hp2h, hsub]
    ring
  rw [tendsto_congr' heq]
  have hd1 := tendsto_pow_succ_mul_polygamma_sub_half_atTop (m := 1) le_rfl
  have hd2 := tendsto_pow_succ_mul_polygamma_sub_half_atTop (m := 2) (by omega)
  norm_num at hd1 hd2
  have h1 := Real.tendsto_pow_mul_polygamma_atTop (m := 1) le_rfl
  have h2 := Real.tendsto_pow_mul_polygamma_atTop (m := 2) (by omega)
  norm_num at h1 h2
  have h1_shift : Tendsto (fun x : ℝ ↦ (x + 1 / 2) * Real.polygamma 1 (x + 1 / 2)) atTop (𝓝 1) :=
    h1.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ))))
  have h2_shift :
      Tendsto (fun x : ℝ ↦ (x + 1 / 2) ^ 2 * Real.polygamma 2 (x + 1 / 2)) atTop (𝓝 (-1)) :=
    h2.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ))))
  have hrat : Tendsto (fun x : ℝ ↦ x / (x + 1 / 2)) atTop (𝓝 1) := by
    have heq3 : (fun x : ℝ ↦ x / (x + 1 / 2)) =ᶠ[atTop] fun x ↦ 1 / (1 + (1 / 2) / x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne', (by linarith : x + 1 / 2 ≠ 0)]
    rw [tendsto_congr' heq3]
    have hlim0 : Tendsto (fun x : ℝ ↦ 1 + (1 / 2) / x) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    convert (tendsto_const_nhds (x := (1 : ℝ))).div hlim0 (by norm_num : (1 : ℝ) + 0 ≠ 0) using 1
    norm_num
  have hnum_lim := (hd1.mul ((hrat.pow 2).mul h2_shift)).sub ((hrat.mul h1_shift).mul hd2)
  convert hnum_lim.div (hd1.pow 2) (by norm_num) using 1
  norm_num

/-- Sharp upper bound `T(x) < 2` for all `x > 0`. -/
theorem curvatureThirdFactor_lt_two {x : ℝ} (hx : 0 < x) : curvatureThirdFactor x < 2 := by
  obtain ⟨y, hxy⟩ := exists_gt x
  have hle : curvatureThirdFactor y ≤ 2 := by
    refine ge_of_tendsto (f := curvatureThirdFactor) tendsto_curvatureThirdFactor_atTop ?_
    filter_upwards [eventually_ge_atTop y] with z hz
    rcases eq_or_lt_of_le hz with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_curvatureThirdFactor (hx.trans hxy) (hx.trans (hxy.trans hlt)) hlt).le
  exact lt_of_lt_of_le (strictMonoOn_curvatureThirdFactor hx (hx.trans hxy) hxy) hle

end Papers.arxiv_2609_10628
