module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, "A proof of the Szegő
   conjecture on Jacobi extrema", arXiv:2608.01404v1, https://arxiv.org/abs/2608.01404. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Sphere.SphericalDistanceGraph.HarmonicFormula
public import PaperLib.Geometry.Sphere.SphericalDistanceGraph.MehlerHeine
public import Papers.arxiv_2608_01404.PhaseComparison
public import Papers.arxiv_2608_01404.QuadraticReduction

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import PaperLib.Geometry.Sphere.SphericalDistanceGraph.CompactTheta
import PaperLib.Geometry.Sphere.SphericalDistanceGraph.SliceFunkHecke
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2608_01404.AngularPrufer
import Papers.arxiv_2608_01404.JacobiBetaContinuity
import Papers.arxiv_2608_01404.SphericalLimit
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing

/-!
# Quadratic Boundary Case and Spherical Distance Graph Consequence

Formalizes Section 3 of K. Castillo, *A Proof of the Szegő Conjecture on
Jacobi Extrema* (`arXiv:2608.01404v1`):

1. **Quadratic boundary inequality**: for `-1 / 2 < γ`, `1 ≤ n`,
   and `1 ≤ k ≤ n`, the normalized relative maxima of `|P_n^{(γ, -1 / 2)}|` on `[-1, 1]` decrease
   strictly with the degree `n`, deduced via the quadratic transformation
   `p_n^{(γ, -1 / 2)}(2 u^2 - 1) = p_{2n}^{(γ, γ)}(u)` and two applications of the main
   ultraspherical inequality (`M_{k, 2n+2} < M_{k, 2n+1} < M_{k, 2n}`).
2. **Spherical parameter extremum comparison**: for every ambient dimension `4 ≤ d` and every
   `2 ≤ m`, setting `(α, β) = ((d - 3) / 2, (d - 5) / 2)`, the rightmost interior relative maximum
   `z_{1, m}` satisfies `|P_{m+1}^{(α, β)}(z_{1, m+1})| / P_{m+1}^{(α, β)}(1) <
   |P_m^{(α, β)}(z_{1, m})| / P_m^{(α, β)}(1)`.
3. **Lovász theta small-distance consequence**: for every `4 ≤ d`
   and every `-1 ≤ u < 1`, the limit `lim_{t ↑ 1} ϑ_μ(G(S^{d-1}, t))` exists unconditionally and
   satisfies `lim_{t ↑ 1} ϑ_μ(G(S^{d-1}, t)) ≤ ϑ_μ(G(S^{d-1}, u))`, contrasting
   with the `d = 3` jump `lim_{t ↑ 1} ϑ_μ(G(S², t)) > ϑ_μ(G(S², -1 / 3))`.

## Main declarations

* Quadratic boundary case:
  `Polynomial.abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_succ_lt`,
  `Polynomial.abs_eval_jacobiPoly_neg_half_div_eval_one_succ_lt`,
  `Polynomial.abs_eval_jacobiPoly_neg_half_div_eval_one_succ_lt_of_strictAntiOn`,
  `Polynomial.jacobiPoly_neg_half_extremum_witness`.
* Spherical parameter comparison and `d ≥ 4` Lovász theta consequence:
  `Polynomial.abs_eval_normalizedJacobiPoly_spherical_param_succ_lt`,
  `Polynomial.abs_eval_jacobiPoly_spherical_param_div_eval_one_succ_lt`,
  `eventually_sphericalLegendreInf_le_of_four_le`,
  `SimpleGraph.tendsto_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le`,
  `SimpleGraph.limsup_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le`,
  `SimpleGraph.le_of_tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le`,
  `SimpleGraph.limsup_compactLovaszTheta_sphericalDistanceGraph_smul_le_of_four_le`,
  `SimpleGraph.limsup_compactLovaszTheta_sphericalDistanceGraph_toSphere_le_of_four_le`,
  `SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_three_jump_contrast`,
  `SimpleGraph.lim_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le`,
  `SimpleGraph.lim_compactLovaszTheta_sphericalDistanceGraph_smul_le_of_four_le`,
  `SimpleGraph.lim_compactLovaszTheta_sphericalDistanceGraph_toSphere_le_of_four_le`,
  `SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_three_jump_contrast_lim`.

## Source correspondence

* `SzegoConj.tex`:
  - Proposition 3.1:
    `Polynomial.abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_succ_lt`,
    `Polynomial.abs_eval_jacobiPoly_neg_half_div_eval_one_succ_lt`,
    `Polynomial.abs_eval_jacobiPoly_neg_half_div_eval_one_succ_lt_of_strictAntiOn`,
    `Polynomial.jacobiPoly_neg_half_extremum_witness`.
  - Corollary 3.1:
    `Polynomial.abs_eval_normalizedJacobiPoly_spherical_param_succ_lt` through
    `SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_three_jump_contrast_lim`, together with
    `SimpleGraph.tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le` (`SphericalLimit`).

## Formalization Notes

For Corollary 3.1, existence of the limit `lim_{t ↑ 1} ϑ(G(S^{d-1}, t))`
for every `d ≥ 4` (implicitly invoked from de Oliveira Filho 2009 in the source proof) is proved
unconditionally in `Papers.arxiv_2608_01404.SphericalLimit` under standard Lean axioms and combined
here with the eventual dominance inequality to yield both the exact `limUnder` formulation
(`SimpleGraph.lim_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le`, `.smul`, `.toSphere`,
`SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_three_jump_contrast_lim`) and the
pointwise / `limsup` / conditional limit forms.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_01404

open Filter MeasureTheory Metric Set TauCeti.Probability Topology _root_.Polynomial
open PaperLib PaperLib.SimpleGraph Papers.arxiv_2608_01404.Polynomial _root_.SimpleGraph
open scoped ENNReal

namespace Polynomial

/-! ### 1. Quadratic Boundary Case (`β = -1 / 2`) -/

section QuadraticBoundary

/-- Strict decrease of normalized relative maxima along the boundary ray `(γ, -1 / 2)` for
`-1 / 2 < γ`, `1 ≤ n`, and `1 ≤ k ≤ n`: `|p_{n+1}^{(γ, -1/2)}(ξ_{k, n+1})| <
|p_n^{(γ, -1/2)}(ξ_{k, n})|`, proved via `M_{k, 2n+2} < M_{k, 2n+1} < M_{k, 2n}`. -/
theorem abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_succ_lt {γ : ℝ} (hγ : -1 / 2 < γ)
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |(normalizedJacobiPoly γ (-1 / 2) (n + 1)).eval (jacobiExtremum γ (-1 / 2) (n + 1) k)| <
      |(normalizedJacobiPoly γ (-1 / 2) n).eval (jacobiExtremum γ (-1 / 2) n k)| := by
  rw [abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_eq hγ (by omega) (by omega),
    abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_eq hγ hn hkn,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  exact (abs_eval_normalizedJacobiPoly_jacobiExtremum_succ_lt hγ hγ (by omega) hk1
    (by omega)).trans
    (abs_eval_normalizedJacobiPoly_jacobiExtremum_succ_lt hγ hγ (by omega) hk1 (by omega))

/-- Unnormalized `P_n^{(γ, -1 / 2)}` quotient form of `prop:quadratic-boundary` (`-1 / 2 < γ`,
`1 ≤ n`, `1 ≤ k ≤ n`). -/
theorem abs_eval_jacobiPoly_neg_half_div_eval_one_succ_lt {γ : ℝ} (hγ : -1 / 2 < γ) {n k : ℕ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |(jacobiPoly ℝ γ (-1 / 2) (n + 1)).eval (jacobiExtremum γ (-1 / 2) (n + 1) k)| /
        (jacobiPoly ℝ γ (-1 / 2) (n + 1)).eval 1 <
      |(jacobiPoly ℝ γ (-1 / 2) n).eval (jacobiExtremum γ (-1 / 2) n k)| /
        (jacobiPoly ℝ γ (-1 / 2) n).eval 1 := by
  have hlt := abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_succ_lt hγ hn hk1 hkn
  rwa [eval_normalizedJacobiPoly, eval_normalizedJacobiPoly, abs_div, abs_div,
    abs_of_pos (eval_one_jacobiPoly_pos (α := γ) (by linarith) (-1 / 2) n),
    abs_of_pos (eval_one_jacobiPoly_pos (α := γ) (by linarith) (-1 / 2) (n + 1))] at hlt

/-- Formulation of the boundary extremum decrease for arbitrary strictly decreasing enumerations
`ξ₀`, `ξ₁` of `jacobiLocalMaxSet γ (-1 / 2) n` and `jacobiLocalMaxSet γ (-1 / 2) (n + 1)`
(`-1 / 2 < γ`, `1 ≤ n`, `1 ≤ k ≤ n`). -/
theorem abs_eval_jacobiPoly_neg_half_div_eval_one_succ_lt_of_strictAntiOn {γ : ℝ} (hγ : -1 / 2 < γ)
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) {ξ₀ ξ₁ : ℕ → ℝ}
    (hanti₀ : StrictAntiOn ξ₀ (Set.Iic n))
    (him₀ : ξ₀ '' Set.Iic n = jacobiLocalMaxSet γ (-1 / 2) n)
    (hanti₁ : StrictAntiOn ξ₁ (Set.Iic (n + 1)))
    (him₁ : ξ₁ '' Set.Iic (n + 1) = jacobiLocalMaxSet γ (-1 / 2) (n + 1)) :
    |(jacobiPoly ℝ γ (-1 / 2) (n + 1)).eval (ξ₁ k)| / (jacobiPoly ℝ γ (-1 / 2) (n + 1)).eval 1 <
      |(jacobiPoly ℝ γ (-1 / 2) n).eval (ξ₀ k)| / (jacobiPoly ℝ γ (-1 / 2) n).eval 1 := by
  have hγ1 : -1 < γ := by linarith
  have hb1 : (-1 : ℝ) < -1 / 2 := by norm_num
  rw [eq_jacobiExtremum_of_strictAntiOn hγ1 hb1 hn hanti₀ him₀ k hkn,
    eq_jacobiExtremum_of_strictAntiOn hγ1 hb1 (by omega) hanti₁ him₁ k (by omega)]
  exact abs_eval_jacobiPoly_neg_half_div_eval_one_succ_lt hγ hn hk1 hkn

/-- Concrete boundary witness at the four-dimensional spherical parameter `(1 / 2, -1 / 2)`,
`n = 2`, `k = 1`. -/
theorem jacobiPoly_neg_half_extremum_witness :
    jacobiExtremum (1 / 2) (-1 / 2) 2 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧
      jacobiExtremum (1 / 2) (-1 / 2) 3 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧
      IsStrictLocalMaxOn (fun t ↦ |(jacobiPoly ℝ (1 / 2) (-1 / 2) 2).eval t|) (Set.Icc (-1) 1)
        (jacobiExtremum (1 / 2) (-1 / 2) 2 1) ∧
      IsStrictLocalMaxOn (fun t ↦ |(jacobiPoly ℝ (1 / 2) (-1 / 2) 3).eval t|) (Set.Icc (-1) 1)
        (jacobiExtremum (1 / 2) (-1 / 2) 3 1) ∧
      |(jacobiPoly ℝ (1 / 2) (-1 / 2) 3).eval (jacobiExtremum (1 / 2) (-1 / 2) 3 1)| /
          (jacobiPoly ℝ (1 / 2) (-1 / 2) 3).eval 1 <
        |(jacobiPoly ℝ (1 / 2) (-1 / 2) 2).eval (jacobiExtremum (1 / 2) (-1 / 2) 2 1)| /
          (jacobiPoly ℝ (1 / 2) (-1 / 2) 2).eval 1 :=
  ⟨jacobiExtremum_mem_Ioo (by norm_num) (by norm_num) (by omega) (by omega),
    jacobiExtremum_mem_Ioo (by norm_num) (by norm_num) (by omega) (by omega),
    isStrictLocalMaxOn_of_mem_jacobiLocalMaxSet (by norm_num) (by norm_num) (by omega)
      (jacobiExtremum_mem_jacobiLocalMaxSet (by norm_num) (by norm_num) (by omega) (by omega)),
    isStrictLocalMaxOn_of_mem_jacobiLocalMaxSet (by norm_num) (by norm_num) (by omega)
      (jacobiExtremum_mem_jacobiLocalMaxSet (by norm_num) (by norm_num) (by omega) (by omega)),
    abs_eval_jacobiPoly_neg_half_div_eval_one_succ_lt (by norm_num) (by omega) (by omega)
      (by omega)⟩

end QuadraticBoundary

/-! ### 2. Spherical Parameter Comparison (`d ≥ 4`) -/

section SphericalParamComparison

/-- Strict decrease of the rightmost interior normalized extremum for the spherical parameters
`(α, β) = ((d - 3) / 2, (d - 5) / 2)` for every `4 ≤ d` and `2 ≤ m`. -/
theorem abs_eval_normalizedJacobiPoly_spherical_param_succ_lt {d m : ℕ} (hd : 4 ≤ d) (hm : 2 ≤ m) :
    |(normalizedJacobiPoly (((d : ℝ) - 3) / 2) (((d : ℝ) - 5) / 2) (m + 1)).eval
        (jacobiExtremum (((d : ℝ) - 3) / 2) (((d : ℝ) - 5) / 2) (m + 1) 1)| <
      |(normalizedJacobiPoly (((d : ℝ) - 3) / 2) (((d : ℝ) - 5) / 2) m).eval
        (jacobiExtremum (((d : ℝ) - 3) / 2) (((d : ℝ) - 5) / 2) m 1)| := by
  rcases eq_or_lt_of_le hd with rfl | hd5
  · have ha : (((4 : ℕ) : ℝ) - 3) / 2 = 1 / 2 := by norm_num
    have hb : (((4 : ℕ) : ℝ) - 5) / 2 = -1 / 2 := by norm_num
    rw [ha, hb]
    exact abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_succ_lt (by norm_num)
      (by omega) le_rfl (by omega)
  · have hd5R : (5 : ℝ) ≤ d := by exact_mod_cast hd5
    exact abs_eval_normalizedJacobiPoly_jacobiExtremum_succ_lt (by linarith) (by linarith)
      (by omega) le_rfl (by omega)

/-- Unnormalized `P_m^{(α, β)}` quotient form of the rightmost interior extremum comparison for
`(α, β) = ((d - 3) / 2, (d - 5) / 2)` (`4 ≤ d`, `2 ≤ m`). -/
theorem abs_eval_jacobiPoly_spherical_param_div_eval_one_succ_lt {d m : ℕ} (hd : 4 ≤ d)
    (hm : 2 ≤ m) :
    |(jacobiPoly ℝ (((d : ℝ) - 3) / 2) (((d : ℝ) - 5) / 2) (m + 1)).eval
        (jacobiExtremum (((d : ℝ) - 3) / 2) (((d : ℝ) - 5) / 2) (m + 1) 1)| /
        (jacobiPoly ℝ (((d : ℝ) - 3) / 2) (((d : ℝ) - 5) / 2) (m + 1)).eval 1 <
      |(jacobiPoly ℝ (((d : ℝ) - 3) / 2) (((d : ℝ) - 5) / 2) m).eval
        (jacobiExtremum (((d : ℝ) - 3) / 2) (((d : ℝ) - 5) / 2) m 1)| /
        (jacobiPoly ℝ (((d : ℝ) - 3) / 2) (((d : ℝ) - 5) / 2) m).eval 1 := by
  have hd4R : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hlt := abs_eval_normalizedJacobiPoly_spherical_param_succ_lt hd hm
  rwa [eval_normalizedJacobiPoly, eval_normalizedJacobiPoly, abs_div, abs_div,
    abs_of_pos (eval_one_jacobiPoly_pos (α := ((d : ℝ) - 3) / 2) (by linarith) _ m),
    abs_of_pos (eval_one_jacobiPoly_pos (α := ((d : ℝ) - 3) / 2) (by linarith) _ (m + 1))] at hlt

end SphericalParamComparison

end Polynomial

/-! ### 3. Lovász Theta Small-Distance Consequence (`d ≥ 4`) and `d = 3` Contrast -/

section SphericalThetaConsequence

private lemma neg_div_one_sub_antiOn_Iic_zero :
    AntitoneOn (fun x : ℝ ↦ -x / (1 - x)) (Set.Iic 0) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 - x := by linarith [Set.mem_Iic.mp hx]
  have hy1 : 0 < 1 - y := by linarith [Set.mem_Iic.mp hy]
  rw [div_le_div_iff₀ hy1 hx1]
  have hdiff : (-y) * (1 - x) - (-x) * (1 - y) = x - y := by ring
  linarith

private lemma jacobiExtremum_ultraspherical_nonneg {γ : ℝ} (hγ : -1 / 2 < γ) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ jacobiExtremum γ γ k 1 := by
  have hγ1 : -1 < γ + 1 := by linarith
  rw [jacobiExtremum_one_of_two_le γ γ hk]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [show 2 - 1 = 1 by rfl, jacobiLargestZero_one hγ1 hγ1]; ring_nf; norm_num
  · calc (0 : ℝ) = jacobiLargestZero (γ + 1) (γ + 1) 1 := by
          rw [jacobiLargestZero_one hγ1 hγ1]; ring
      _ ≤ jacobiLargestZero (γ + 1) (γ + 1) (k - 1) := by
          obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, k - 1 = d + 2 := ⟨k - 3, by omega⟩
          rw [hd_eq]
          clear hk hk3 hd_eq
          induction d with
          | zero => exact (jacobiLargestZero_lt_succ hγ1 hγ1 le_rfl).le
          | succ d ih => exact ih.trans (jacobiLargestZero_lt_succ hγ1 hγ1 (by omega)).le

private lemma jacobiInvPhase_ultraspherical_le_pi_div_two {γ : ℝ} (hγ : -1 / 2 < γ) {k : ℕ}
    (hk : 2 ≤ k) : jacobiInvPhase γ γ k Real.pi ≤ Real.pi / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hpi_lt : Real.pi < (k : ℝ) * Real.pi := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have hΘ_mem := jacobiInvPhase_mem_Ioo hγ hγ hk1 ⟨Real.pi_pos, hpi_lt⟩
  have hcos_nonneg : 0 ≤ Real.cos (jacobiInvPhase γ γ k Real.pi) := by
    rw [← one_mul Real.pi, ← Nat.cast_one,
      ← jacobiExtremum_eq_cos_jacobiInvPhase hγ hγ hk1 (by omega)]
    exact jacobiExtremum_ultraspherical_nonneg hγ hk
  by_contra hgt; push Not at hgt
  exact not_lt_of_ge hcos_nonneg
    (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hΘ_mem.2, Real.pi_pos]))

private lemma antitoneOn_jacobiPruferAmp_ultraspherical {γ : ℝ} (hγ : -1 / 2 < γ) {k : ℕ}
    (hk : 1 ≤ k) :
    AntitoneOn (jacobiPruferAmp γ γ k) (Set.Icc 0 (Real.pi / 2)) := by
  have hθ0 : jacobiCoeffZero γ γ = Real.pi / 2 := by
    rw [jacobiCoeffZero_def, div_self (by linarith), Real.sqrt_one, Real.arctan_one]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
    (contDiff_jacobiPruferAmp hγ hγ hk).continuous.continuousOn
    (fun θ _ ↦ (contDiff_jacobiPruferAmp hγ hγ hk).differentiable (by decide) |>.differentiableAt
      |>.differentiableWithinAt) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hθIoo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
  have hr_pos := jacobiPruferAmp_pos hγ hγ hk θ
  have hH_pos : 0 < jacobiAngularCoeff γ γ θ :=
    (jacobiAngularCoeff_pos_iff hγ hγ hθIoo).mpr (hθ0 ▸ hθ.2)
  have hdiv := deriv_jacobiPruferAmp_div_self hγ hγ hk hθIoo
  have hder : deriv (jacobiPruferAmp γ γ k) θ =
      -jacobiAngularCoeff γ γ θ * Real.sin (jacobiPruferPhase γ γ k θ) ^ 2 *
        jacobiPruferAmp γ γ k θ := by
    rw [← hdiv, div_mul_cancel₀ _ hr_pos.ne']
  rw [hder]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH_pos.le) (sq_nonneg _)) hr_pos.le

private lemma eval_normalizedJacobiPoly_ultraspherical_ge_extremum_of_nonneg {γ : ℝ}
    (hγ : -1 / 2 < γ) {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (normalizedJacobiPoly γ γ k).eval (jacobiExtremum γ γ k 1) ≤
      (normalizedJacobiPoly γ γ k).eval t := by
  have hk1 : 1 ≤ k := by omega
  have hpi_le_kpi : Real.pi ≤ (k : ℝ) * Real.pi := by
    simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hk1 : (1 : ℝ) ≤ k) Real.pi_pos.le
  let θ := Real.arccos t
  have hθ_Icc : θ ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Real.arccos_nonneg t, Real.arccos_le_pi_div_two.mpr ht.1⟩
  have hθ_pi : θ ∈ Set.Icc 0 Real.pi := ⟨hθ_Icc.1, hθ_Icc.2.trans (by linarith [Real.pi_pos])⟩
  have ht_eq : (normalizedJacobiPoly γ γ k).eval t = jacobiAngularY γ γ k θ := by
    rw [jacobiAngularY_def, Real.cos_arccos (by linarith [ht.1]) ht.2]
  have hw_eq : (normalizedJacobiPoly γ γ k).eval (jacobiExtremum γ γ k 1) =
      -jacobiPhaseAmp γ γ k Real.pi := by
    rw [eval_normalizedJacobiPoly_jacobiExtremum_eq hγ hγ hk1 (by omega), Nat.cast_one, one_mul,
      pow_one, neg_one_mul, jacobiPhaseAmp_def]
  rw [ht_eq, hw_eq]
  set θ₁ := jacobiInvPhase γ γ k Real.pi
  have hθ₁_le : θ₁ ≤ Real.pi / 2 := jacobiInvPhase_ultraspherical_le_pi_div_two hγ hk
  have hθ₁_Icc : θ₁ ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨(jacobiInvPhase_mem_Icc hγ hγ hk1 ⟨Real.pi_pos.le, hpi_le_kpi⟩).1, hθ₁_le⟩
  rcases le_or_gt θ θ₁ with hle | hgt
  · have hφ_le : jacobiPruferPhase γ γ k θ ≤ Real.pi := by
      have hmono := (strictMonoOn_jacobiPruferPhase hγ hγ hk1).monotoneOn hθ_pi
        ⟨hθ₁_Icc.1, by linarith [Real.pi_pos]⟩ hle
      rwa [jacobiPruferPhase_jacobiInvPhase hγ hγ hk1 ⟨Real.pi_pos.le, hpi_le_kpi⟩] at hmono
    rcases le_or_gt (jacobiPruferPhase γ γ k θ) (Real.pi / 2) with hφ_half | hφ_gt
    · have hφ_nonneg : 0 ≤ jacobiPruferPhase γ γ k θ := by
        rw [← jacobiPruferPhase_zero γ γ k]
        exact (strictMonoOn_jacobiPruferPhase hγ hγ hk1).monotoneOn
          ⟨le_rfl, Real.pi_pos.le⟩ hθ_pi hθ_pi.1
      have hY_nonneg : 0 ≤ jacobiAngularY γ γ k θ := by
        rw [jacobiAngularY_eq_mul_cos hγ hγ hk1]
        exact mul_nonneg (jacobiPruferAmp_pos hγ hγ hk1 θ).le
          (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
            (by linarith [Real.pi_pos]) hφ_half)
      linarith [jacobiPhaseAmp_pos hγ hγ hk1 Real.pi]
    · have hY_anti : AntitoneOn (jacobiAngularY γ γ k) (Set.Icc θ θ₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc θ θ₁)
          (contDiff_jacobiAngularY γ γ k).continuous.continuousOn
          (fun u _ ↦ (contDiff_jacobiAngularY γ γ k).differentiable (by decide) |>.differentiableAt
            |>.differentiableWithinAt) fun u hu ↦ ?_
        rw [interior_Icc] at hu
        rw [deriv_jacobiAngularY_eq_neg_mul_sin hγ hγ hk1]
        have hφu_lo : Real.pi / 2 ≤ jacobiPruferPhase γ γ k u :=
          hφ_gt.le.trans ((strictMonoOn_jacobiPruferPhase hγ hγ hk1).monotoneOn hθ_pi
            ⟨hθ_Icc.1.trans hu.1.le, hu.2.le.trans (by linarith [Real.pi_pos])⟩ hu.1.le)
        have hφu_hi : jacobiPruferPhase γ γ k u ≤ Real.pi :=
          ((strictMonoOn_jacobiPruferPhase hγ hγ hk1).monotoneOn
            ⟨hθ_Icc.1.trans hu.1.le, hu.2.le.trans (by linarith [Real.pi_pos])⟩
            ⟨hθ₁_Icc.1, by linarith [Real.pi_pos]⟩ hu.2.le).trans_eq
            (jacobiPruferPhase_jacobiInvPhase hγ hγ hk1 ⟨Real.pi_pos.le, hpi_le_kpi⟩)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (jacobiFreq_pos hγ hγ hk1).le)
            (jacobiPruferAmp_pos hγ hγ hk1 u).le)
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hφu_hi)
      have hstep := hY_anti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hY_θ₁ : jacobiAngularY γ γ k θ₁ = -jacobiPhaseAmp γ γ k Real.pi := by
        rw [jacobiAngularY_eq_mul_cos hγ hγ hk1,
          jacobiPruferPhase_jacobiInvPhase hγ hγ hk1 ⟨Real.pi_pos.le, hpi_le_kpi⟩,
          Real.cos_pi, mul_neg_one, jacobiPhaseAmp_def]
      linarith
  · have hr_le := antitoneOn_jacobiPruferAmp_ultraspherical hγ hk1 hθ₁_Icc hθ_Icc hgt.le
    rw [jacobiAngularY_eq_mul_cos hγ hγ hk1]
    have hcos_ge : -1 ≤ Real.cos (jacobiPruferPhase γ γ k θ) := Real.neg_one_le_cos _
    have hr_pos := jacobiPruferAmp_pos hγ hγ hk1 θ
    nlinarith [jacobiPhaseAmp_def γ γ k Real.pi]

private lemma jacobiLargestZero_le_of_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    jacobiLargestZero α β k ≤ jacobiLargestZero α β m := by
  induction hkm with
  | refl => exact le_rfl
  | @step l hkl ih =>
    have hl : 1 ≤ l := hk.trans hkl
    exact ih.trans (jacobiLargestZero_lt_succ hα hβ hl).le

private lemma jacobiLargestZero_mem_Ioo_of_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (j : Fin k) :
    jacobiZero α β k j < jacobiLargestZero α β m + 1 := by
  have hk0 : 0 < k := by omega
  have hle1 : jacobiZero α β k j ≤ jacobiLargestZero α β k := by
    rw [jacobiLargestZero_def]; simp only [hk0, ↓reduceDIte]
    exact (strictMono_jacobiZero hα hβ k).monotone (Fin.mk_le_mk.mpr (by omega))
  linarith [hle1, jacobiLargestZero_le_of_le hα hβ hk hkm]

private lemma two_mul_A_mul_neg_deriv_jacobiAngularCoeff {α β θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    2 * (α + 1 / 2) * (-deriv (jacobiAngularCoeff α β) θ) =
      jacobiAngularCoeff α β θ ^ 2 + (α + 1 / 2) * ((α + 1 / 2) + 3 * (β + 1 / 2)) +
        (β + 1 / 2) * ((α + 1 / 2) - (β + 1 / 2)) * Real.tan (θ / 2) ^ 2 := by
  set A := α + 1 / 2; set B := β + 1 / 2; set u := Real.tan (θ / 2)
  have hs : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])).ne'
  have hc : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
  have hu : u ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) (by linarith [hθ.2])).ne'
  have hH : jacobiAngularCoeff α β θ = (A - B * u ^ 2) / u := by
    rw [jacobiAngularCoeff_eq_cot_sub_tan α β hθ]; dsimp only [A, B, u]
    rw [Real.tan_eq_sin_div_cos]; field_simp [hs, hc]
  have hdH : deriv (jacobiAngularCoeff α β) θ = -(1 + u ^ 2) * (A + B * u ^ 2) / (2 * u ^ 2) := by
    rw [(hasDerivAt_jacobiAngularCoeff α β hθ).deriv]; dsimp only [A, B, u]
    rw [Real.tan_eq_sin_div_cos]; field_simp [hs, hc]
    rw [show Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]]; ring
  rw [hH, hdH]; field_simp [hu]; ring

private lemma jacobiNormCoeff_beta_lt_of_small {γ : ℝ} (hγ : 1 / 2 < γ) {n : ℕ} (hn : 3 ≤ n)
    {B₁ : ℝ} (hB₁_pos : 0 < B₁) (hB₁_lt : B₁ < γ - 1 / 2)
    (hB₁_small : ∀ {s : ℝ}, s ∈ Set.Ioo 0 Real.pi →
      jacobiNormCoeff γ (γ - 1) n s = jacobiNormCoeff γ (B₁ - 1 / 2) n s →
        B₁ * ((γ + 1 / 2) - B₁) *
            (Real.tan (jacobiInvPhase γ (B₁ - 1 / 2) n s / 2) /
              jacobiFreq γ (B₁ - 1 / 2) n) ^ 2 <
          (γ - 1 / 2) * 1 *
            (Real.tan (jacobiInvPhase γ (γ - 1) n s / 2) /
              jacobiFreq γ (γ - 1) n) ^ 2)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi) :
    jacobiNormCoeff γ (γ - 1) n s < jacobiNormCoeff γ (B₁ - 1 / 2) n s := by
  have hn1 : 1 ≤ n := by omega
  have hγ_half : -1 / 2 < γ := by linarith
  have hβ₁ : -1 / 2 < B₁ - 1 / 2 := by linarith
  have hβ₂ : -1 / 2 < γ - 1 := by linarith
  set A := γ + 1 / 2; set B₂ := γ - 1 / 2
  have hA : 0 < A := by dsimp only [A]; linarith
  have hB₂ : 0 < B₂ := by dsimp only [B₂]; linarith
  have hAB₂ : A - B₂ = 1 := by dsimp only [A, B₂]; ring
  set ω₁ := jacobiFreq γ (B₁ - 1 / 2) n; set ω₂ := jacobiFreq γ (γ - 1) n
  have hω₁ : 0 < ω₁ := jacobiFreq_pos hγ_half hβ₁ hn1
  have hω₂ : 0 < ω₂ := jacobiFreq_pos hγ_half hβ₂ hn1
  have hdiff_lim := (tendsto_jacobiNormCoeff_sub_div (α := γ) (β := B₁ - 1 / 2) hγ_half hβ₁ hn1).sub
    (tendsto_jacobiNormCoeff_sub_div (α := γ) (β := γ - 1) hγ_half hβ₂ hn1)
  have hB₂_eq : (γ - 1) + 1 / 2 = B₂ := by dsimp only [B₂]; ring
  have hB₁_eq : (B₁ - 1 / 2) + 1 / 2 = B₁ := by ring
  set δ₁ := (A + 3 * B₁) / 6; set δ₂ := (A + 3 * B₂) / 6
  set C_pos := 3 * (2 * γ + 2) / (2 * γ + 4) * (δ₂ / ω₂ ^ 2 - δ₁ / ω₁ ^ 2)
  have hlim_eq : (8 * A ^ 2 / (3 * (2 * γ + 2) * (2 * γ + 4)) -
      3 * ((A + 3 * ((B₁ - 1 / 2) + 1 / 2)) / 6) * (2 * γ + 2) / ((2 * γ + 4) * ω₁ ^ 2)) -
      (8 * A ^ 2 / (3 * (2 * γ + 2) * (2 * γ + 4)) -
        3 * ((A + 3 * ((γ - 1) + 1 / 2)) / 6) * (2 * γ + 2) / ((2 * γ + 4) * ω₂ ^ 2)) =
      C_pos := by
    rw [hB₁_eq, hB₂_eq]; dsimp only [C_pos, δ₁, δ₂]
    field_simp [(by linarith : 2 * γ + 4 ≠ 0), hω₁.ne', hω₂.ne']; ring
  rw [hlim_eq] at hdiff_lim
  have hB₁_lt_B₂ : B₁ < B₂ := hB₁_lt
  have hC_pos : 0 < C_pos := by
    have hω₁_sq : ω₁ ^ 2 = (n : ℝ) * ((n : ℝ) + A + B₁) := by
      dsimp only [ω₁, A]; rw [jacobiFreq_sq hγ_half hβ₁]; ring
    have hω₂_sq : ω₂ ^ 2 = (n : ℝ) * ((n : ℝ) + A + B₂) := by
      dsimp only [ω₂, A, B₂]; rw [jacobiFreq_sq hγ_half hβ₂]; ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hδ_lt : δ₁ / ω₁ ^ 2 < δ₂ / ω₂ ^ 2 := by
      dsimp only [δ₁, δ₂]; rw [hω₁_sq, hω₂_sq, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hdiff_alg : (A + 3 * B₂) * ((n : ℝ) * ((n : ℝ) + A + B₁)) -
          (A + 3 * B₁) * ((n : ℝ) * ((n : ℝ) + A + B₂)) =
          (B₂ - B₁) * (n : ℝ) * (3 * (n : ℝ) + 2 * A) := by ring
      linarith [show 0 < (B₂ - B₁) * (n : ℝ) * (3 * (n : ℝ) + 2 * A) by positivity]
    dsimp only [C_pos]
    exact mul_pos (div_pos (mul_pos three_pos (by linarith)) (by linarith)) (sub_pos.mpr hδ_lt)
  have hdiff_lim' : Tendsto
      (fun t : ℝ ↦ (jacobiNormCoeff γ (B₁ - 1 / 2) n t - jacobiNormCoeff γ (γ - 1) n t) / t)
      (𝓝[>] 0) (𝓝 C_pos) := hdiff_lim.congr fun _ ↦ by ring
  obtain ⟨a, ha_gt, haIoo⟩ :=
    (((hdiff_lim'.eventually (eventually_gt_nhds hC_pos)).and (Ioo_mem_nhdsGT hs.1))).exists
  have hnpi_ge : Real.pi ≤ (n : ℝ) * Real.pi := by
    simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) Real.pi_pos.le
  let f : ℝ → ℝ := fun t ↦ jacobiNormCoeff γ (B₁ - 1 / 2) n t - jacobiNormCoeff γ (γ - 1) n t
  let f' : ℝ → ℝ := fun t ↦
    deriv (jacobiAngularCoeff γ (B₁ - 1 / 2)) (jacobiInvPhase γ (B₁ - 1 / 2) n t) /
      (ω₁ ^ 2 * (1 - jacobiNormCoeff γ (B₁ - 1 / 2) n t * (Real.sin t * Real.cos t))) -
    deriv (jacobiAngularCoeff γ (γ - 1)) (jacobiInvPhase γ (γ - 1) n t) /
      (ω₂ ^ 2 * (1 - jacobiNormCoeff γ (γ - 1) n t * (Real.sin t * Real.cos t)))
  have hf_deriv : ∀ t ∈ Set.Icc a s, HasDerivAt f (f' t) t := fun t ht ↦ by
    have ht_n : t ∈ Set.Ioo 0 ((n : ℝ) * Real.pi) :=
      ⟨haIoo.1.trans_le ht.1, (ht.2.trans_lt hs.2).trans_le hnpi_ge⟩
    exact (hasDerivAt_jacobiNormCoeff hγ_half hβ₁ hn1 ht_n).sub
      (hasDerivAt_jacobiNormCoeff hγ_half hβ₂ hn1 ht_n)
  refine sub_pos.mp (_root_.TauCeti.lt_image_of_deriv_pos_boundary (g := f) (g' := f')
    (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt) (fun t ht hzt ↦ ?_)
    ((div_pos_iff_of_pos_right haIoo.1).mp ha_gt).le ⟨haIoo.2, le_rfl⟩)
  refine ⟨hf_deriv t ht, ?_⟩
  have ht_pi : t ∈ Set.Ioo 0 Real.pi := ⟨haIoo.1.trans_le ht.1, ht.2.trans_lt hs.2⟩
  have ht_n : t ∈ Set.Ioo 0 ((n : ℝ) * Real.pi) := ⟨ht_pi.1, ht_pi.2.trans_le hnpi_ge⟩
  have hq_eq : jacobiNormCoeff γ (γ - 1) n t = jacobiNormCoeff γ (B₁ - 1 / 2) n t :=
    (sub_eq_zero.mp hzt).symm
  set q := jacobiNormCoeff γ (B₁ - 1 / 2) n t
  set θ₁ := jacobiInvPhase γ (B₁ - 1 / 2) n t; set θ₂ := jacobiInvPhase γ (γ - 1) n t
  have hθ₁ := jacobiInvPhase_mem_Ioo hγ_half hβ₁ hn1 ht_n
  have hθ₂ := jacobiInvPhase_mem_Ioo hγ_half hβ₂ hn1 ht_n
  have hden_pos := one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hγ_half hβ₁ hn1 ht_n
  have hid₁ := two_mul_A_mul_neg_deriv_jacobiAngularCoeff (α := γ) (β := B₁ - 1 / 2) hθ₁
  have hid₂ := two_mul_A_mul_neg_deriv_jacobiAngularCoeff (α := γ) (β := γ - 1) hθ₂
  rw [hB₁_eq] at hid₁; rw [hB₂_eq, hAB₂] at hid₂
  have hH₁_eq : jacobiAngularCoeff γ (B₁ - 1 / 2) θ₁ = ω₁ * q := by
    change jacobiAngularCoeff γ (B₁ - 1 / 2) θ₁ = ω₁ * jacobiNormCoeff γ (B₁ - 1 / 2) n t
    rw [jacobiNormCoeff_def]
    exact (mul_div_cancel₀ _ hω₁.ne').symm
  have hH₂_eq : jacobiAngularCoeff γ (γ - 1) θ₂ = ω₂ * q := by
    rw [← hq_eq, jacobiNormCoeff_def]
    exact (mul_div_cancel₀ _ hω₂.ne').symm
  have hω₁_sq : ω₁ ^ 2 = (n : ℝ) * ((n : ℝ) + A + B₁) := by
    dsimp only [ω₁, A]; rw [jacobiFreq_sq (by linarith) (by linarith) n]; ring
  have hω₂_sq : ω₂ ^ 2 = (n : ℝ) * ((n : ℝ) + A + B₂) := by
    dsimp only [ω₂, A, B₂]; rw [jacobiFreq_sq (by linarith) (by linarith) n]; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hterm1 : (A + 3 * B₁) / (2 * ω₁ ^ 2) < (A + 3 * B₂) / (2 * ω₂ ^ 2) := by
    rw [hω₁_sq, hω₂_sq, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff_alg : (A + 3 * B₂) * (2 * ((n : ℝ) * ((n : ℝ) + A + B₁))) -
        (A + 3 * B₁) * (2 * ((n : ℝ) * ((n : ℝ) + A + B₂))) =
        2 * (B₂ - B₁) * (n : ℝ) * (3 * (n : ℝ) + 2 * A) := by ring
    linarith [show 0 < 2 * (B₂ - B₁) * (n : ℝ) * (3 * (n : ℝ) + 2 * A) by positivity]
  have hterm2 := hB₁_small ht_pi hq_eq
  have hd₁ : -deriv (jacobiAngularCoeff γ (B₁ - 1 / 2)) θ₁ / ω₁ ^ 2 =
      q ^ 2 / (2 * A) + (A + 3 * B₁) / (2 * ω₁ ^ 2) +
        B₁ * (A - B₁) / (2 * A) * (Real.tan (θ₁ / 2) / ω₁) ^ 2 := by
    rw [div_eq_iff (sq_pos_of_pos hω₁).ne']
    apply mul_left_cancel₀ (show 2 * A ≠ 0 by positivity)
    calc 2 * A * (-deriv (jacobiAngularCoeff γ (B₁ - 1 / 2)) θ₁)
        = (ω₁ * q) ^ 2 + A * (A + 3 * B₁) + B₁ * (A - B₁) * Real.tan (θ₁ / 2) ^ 2 := by
            rw [← hH₁_eq]; exact hid₁
      _ = 2 * A * ((q ^ 2 / (2 * A) + (A + 3 * B₁) / (2 * ω₁ ^ 2) +
            B₁ * (A - B₁) / (2 * A) * (Real.tan (θ₁ / 2) / ω₁) ^ 2) * ω₁ ^ 2) := by
            field_simp [hA.ne', hω₁.ne']
  have hd₂ : -deriv (jacobiAngularCoeff γ (γ - 1)) θ₂ / ω₂ ^ 2 =
      q ^ 2 / (2 * A) + (A + 3 * B₂) / (2 * ω₂ ^ 2) +
        B₂ * 1 / (2 * A) * (Real.tan (θ₂ / 2) / ω₂) ^ 2 := by
    rw [div_eq_iff (sq_pos_of_pos hω₂).ne']
    apply mul_left_cancel₀ (show 2 * A ≠ 0 by positivity)
    calc 2 * A * (-deriv (jacobiAngularCoeff γ (γ - 1)) θ₂)
        = (ω₂ * q) ^ 2 + A * (A + 3 * B₂) + B₂ * 1 * Real.tan (θ₂ / 2) ^ 2 := by
            rw [← hH₂_eq]; exact hid₂
      _ = 2 * A * ((q ^ 2 / (2 * A) + (A + 3 * B₂) / (2 * ω₂ ^ 2) +
            B₂ * 1 / (2 * A) * (Real.tan (θ₂ / 2) / ω₂) ^ 2) * ω₂ ^ 2) := by
            field_simp [hA.ne', hω₂.ne']
  have hd_lt : -deriv (jacobiAngularCoeff γ (B₁ - 1 / 2)) θ₁ / ω₁ ^ 2 <
      -deriv (jacobiAngularCoeff γ (γ - 1)) θ₂ / ω₂ ^ 2 := by
    rw [hd₁, hd₂]
    have hterm2' : B₁ * (A - B₁) / (2 * A) * (Real.tan (θ₁ / 2) / ω₁) ^ 2 <
        B₂ * 1 / (2 * A) * (Real.tan (θ₂ / 2) / ω₂) ^ 2 := by
      have hdiv := div_lt_div_of_pos_right hterm2 (show 0 < 2 * A by positivity)
      linarith [show B₁ * (A - B₁) * (Real.tan (θ₁ / 2) / ω₁) ^ 2 / (2 * A) =
          B₁ * (A - B₁) / (2 * A) * (Real.tan (θ₁ / 2) / ω₁) ^ 2 by ring,
        show B₂ * 1 * (Real.tan (θ₂ / 2) / ω₂) ^ 2 / (2 * A) =
          B₂ * 1 / (2 * A) * (Real.tan (θ₂ / 2) / ω₂) ^ 2 by ring]
    linarith
  have hf'_eq : f' t = (-deriv (jacobiAngularCoeff γ (γ - 1)) θ₂ / ω₂ ^ 2 -
      (-deriv (jacobiAngularCoeff γ (B₁ - 1 / 2)) θ₁ / ω₁ ^ 2)) /
      (1 - q * (Real.sin t * Real.cos t)) := by
    change (deriv (jacobiAngularCoeff γ (B₁ - 1 / 2)) θ₁ /
        (ω₁ ^ 2 * (1 - jacobiNormCoeff γ (B₁ - 1 / 2) n t * (Real.sin t * Real.cos t))) -
      deriv (jacobiAngularCoeff γ (γ - 1)) θ₂ /
        (ω₂ ^ 2 * (1 - jacobiNormCoeff γ (γ - 1) n t * (Real.sin t * Real.cos t)))) = _
    rw [hq_eq, ← div_div, ← div_div (deriv (jacobiAngularCoeff γ (γ - 1)) θ₂)]
    field_simp [hden_pos.ne']
    rw [show jacobiNormCoeff γ ((B₁ * 2 - 1) / 2) n t = q by dsimp only [q]; ring_nf]; ring
  rw [hf'_eq]; exact div_pos (sub_pos.mpr hd_lt) hden_pos

private lemma eval_normalizedJacobiPoly_extremum_one_neg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 2 ≤ n) :
    (normalizedJacobiPoly α β n).eval (jacobiExtremum α β n 1) < 0 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by omega⟩
  let P := normalizedJacobiPoly α β (r + 2)
  let x := jacobiExtremum α β (r + 2) 1
  let z₁ := jacobiZero α β (r + 2) ⟨r + 1, by omega⟩
  have hint := jacobiZero_interlace_deriv hα hβ (r + 1) ⟨r, Nat.lt_succ_self r⟩
  have hx_eq : x = jacobiZero (α + 1) (β + 1) (r + 1) ⟨r, Nat.lt_succ_self r⟩ := by
    dsimp only [x]
    rw [jacobiExtremum_one_of_two_le α β (by omega), jacobiLargestZero_def]; simp
  have hlo : jacobiZero α β (r + 2) ⟨r, by omega⟩ < x := by
    rw [hx_eq]; exact hint.1
  have hhi : x < z₁ := by
    rw [hx_eq]; exact hint.2
  have hno_root : ∀ y ∈ Set.Ico x z₁, P.eval y ≠ 0 := by
    intro y hy hy0
    have hy0' : (jacobiPoly ℝ α β (r + 2)).eval y = 0 := by
      dsimp only [P] at hy0
      rw [eval_normalizedJacobiPoly, div_eq_zero_iff] at hy0
      exact hy0.resolve_right (eval_one_jacobiPoly_pos hα β (r + 2)).ne'
    obtain ⟨j, rfl⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ).mp
      ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β (r + 2))).mpr hy0')
    have hj_lt : j.1 < r + 1 := Nat.lt_of_le_of_ne (by have := j.isLt; omega) fun heq ↦
      hy.2.ne (congrArg (jacobiZero α β (r + 2)) (Fin.ext heq))
    have hle := (strictMono_jacobiZero hα hβ (r + 2)).monotone
      (show j ≤ ⟨r, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    linarith [hy.1]
  have hz₁_root : P.eval z₁ = 0 := by
    dsimp only [P, z₁]
    rw [eval_normalizedJacobiPoly, eval_jacobiZero hα hβ (r + 2) ⟨r + 1, by omega⟩, zero_div]
  have hder_pos : 0 < P.derivative.eval z₁ := by
    dsimp only [P]
    rw [derivative_normalizedJacobiPoly_succ hα β (r + 1), eval_mul, eval_C]
    have hc_pos : 0 < (((r + 1 : ℕ) : ℝ) + 1) * (((r + 1 : ℕ) : ℝ) + α + β + 2) /
        (2 * (α + 1)) := by
      have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    refine mul_pos hc_pos (eval_pos_normalizedJacobiPoly_of_gt_zeros (by linarith) (by linarith)
      (r + 1) fun k ↦ ?_)
    have hk_lt : jacobiZero (α + 1) (β + 1) (r + 1) k <
        jacobiZero α β (r + 2) ⟨k.1 + 1, by omega⟩ :=
      (jacobiZero_interlace_deriv hα hβ (r + 1) k).2
    have hle : jacobiZero α β (r + 2) ⟨k.1 + 1, by omega⟩ ≤ z₁ :=
      (strictMono_jacobiZero hα hβ (r + 2)).monotone
        (Fin.le_def.mpr (by simp; have := k.isLt; omega))
    linarith
  have hslope := (P.hasDerivAt z₁).tendsto_slope_zero_left
  rw [hz₁_root] at hslope
  obtain ⟨t, ht_slope, htx, ht_neg⟩ :=
    (((hslope.eventually (lt_mem_nhds hder_pos)).and (Ioo_mem_nhdsLT (sub_neg.mpr hhi)))).exists
  rw [sub_zero] at ht_slope
  have hneg_t : P.eval (z₁ + t) < 0 := by
    have hprod : 0 < (-t)⁻¹ * (-P.eval (z₁ + t)) := by
      have hinv : (-t)⁻¹ * (-P.eval (z₁ + t)) = t⁻¹ * P.eval (z₁ + t) := by
        rw [inv_neg, neg_mul_neg]
      change 0 < t⁻¹ * P.eval (z₁ + t) at ht_slope
      linarith
    have hneg' := pos_of_mul_pos_right hprod (inv_nonneg.mpr (by linarith))
    linarith
  by_contra hnonneg; push Not at hnonneg
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' (by linarith : x ≤ z₁ + t)
    P.continuous.continuousOn ⟨hneg_t.le, hnonneg⟩
  exact hno_root y ⟨hy.1, by linarith [hy.2]⟩ hy0

private lemma jacobiAngular_small_beta_bound {γ : ℝ} (hγ : 1 / 2 < γ) {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ B₁ in 𝓝[>] (0 : ℝ), ∀ {s : ℝ}, s ∈ Set.Ioo 0 Real.pi →
      jacobiNormCoeff γ (γ - 1) n s = jacobiNormCoeff γ (B₁ - 1 / 2) n s →
        B₁ * ((γ + 1 / 2) - B₁) *
            (Real.tan (jacobiInvPhase γ (B₁ - 1 / 2) n s / 2) /
              jacobiFreq γ (B₁ - 1 / 2) n) ^ 2 <
          (γ - 1 / 2) * 1 *
            (Real.tan (jacobiInvPhase γ (γ - 1) n s / 2) /
              jacobiFreq γ (γ - 1) n) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hγ_half : -1 / 2 < γ := by linarith
  have hβ₂ : -1 / 2 < γ - 1 := by linarith
  set A := γ + 1 / 2; set B₂ := γ - 1 / 2
  have hA : 0 < A := by dsimp only [A]; linarith
  have hB₂ : 0 < B₂ := by dsimp only [B₂]; linarith
  let x_lo : ℝ := (-1 / 2 - γ) / (γ + 7 / 2)
  have hx_lo_Ioo : x_lo ∈ Set.Ioo (-1 : ℝ) 1 := by
    dsimp only [x_lo]; constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  let θ_max : ℝ := Real.arccos x_lo
  have hθ_max_lt : θ_max < Real.pi := Real.arccos_lt_pi.mpr hx_lo_Ioo.1
  let U_max : ℝ := Real.tan (θ_max / 2) + 1
  have hU_max_pos : 0 < U_max := by
    dsimp only [U_max]
    linarith [Real.tan_pos_of_pos_of_lt_pi_div_two
      (half_pos (Real.arccos_pos.mpr hx_lo_Ioo.2)) (by linarith)]
  have hω_lo : 0 < jacobiFreq γ (-1 / 2) n := by
    rw [jacobiFreq_def]
    refine Real.sqrt_pos.mpr ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    nlinarith
  set C_max : ℝ := (U_max / jacobiFreq γ (-1 / 2) n) ^ 2
  have hC_max_pos : 0 < C_max := sq_pos_of_pos (div_pos hU_max_pos hω_lo)
  set ω₂ := jacobiFreq γ (γ - 1) n
  have hω₂_pos : 0 < ω₂ := jacobiFreq_pos hγ_half hβ₂ hn1
  set K : ℝ := max (C_max * B₂ * ω₂ ^ 2 / A)
      (max (C_max * 2 * B₂ * ω₂ ^ 2 / A) ((2 * ω₂ ^ 2 / jacobiFreq γ (-1 / 2) n ^ 2) ^ 2)) + 1
  have hK_pos : 0 < K := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min hB₂ (div_pos hB₂ (mul_pos hA hK_pos)))] with B₁ hB₁
  have hB₁_pos : 0 < B₁ := hB₁.1
  have hB₁_bound : B₁ < B₂ / (A * K) := lt_of_lt_of_le hB₁.2 (min_le_right _ _)
  have hβ₁ : -1 / 2 < B₁ - 1 / 2 := by linarith
  have hAB₁ : 0 < A - B₁ := by
    have : B₁ < B₂ := lt_of_lt_of_le hB₁.2 (min_le_left _ _)
    dsimp only [A, B₂] at *; linarith
  have hB₁_eq : (B₁ - 1 / 2) + 1 / 2 = B₁ := by ring
  have hB₂_eq : (γ - 1) + 1 / 2 = B₂ := by dsimp only [B₂]; ring
  intro s hs hq_eq
  set θ₁ := jacobiInvPhase γ (B₁ - 1 / 2) n s
  set θ₂ := jacobiInvPhase γ (γ - 1) n s
  set ω₁ := jacobiFreq γ (B₁ - 1 / 2) n
  have hnpi_ge : Real.pi ≤ (n : ℝ) * Real.pi := by
    simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) Real.pi_pos.le
  have hs_n : s ∈ Set.Ioo 0 ((n : ℝ) * Real.pi) := ⟨hs.1, hs.2.trans_le hnpi_ge⟩
  have hθ₁ := jacobiInvPhase_mem_Ioo hγ_half hβ₁ hn1 hs_n
  have hθ₂ := jacobiInvPhase_mem_Ioo hγ_half hβ₂ hn1 hs_n
  have hθ₁_lt_max : θ₁ < θ_max := by
    have hcos_gt : x_lo < Real.cos θ₁ := by
      have hpi_le : θ₁ ≤ jacobiInvPhase γ (B₁ - 1 / 2) n Real.pi :=
        (strictMonoOn_jacobiInvPhase hγ_half hβ₁ hn1).monotoneOn
          (Ioo_subset_Icc_self hs_n) ⟨Real.pi_pos.le, hnpi_ge⟩ hs.2.le
      have hpi_lt : Real.pi < (n : ℝ) * Real.pi := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      have hΘpi := jacobiInvPhase_mem_Ioo hγ_half hβ₁ hn1 ⟨Real.pi_pos, hpi_lt⟩
      have hcos_ge := Real.strictAntiOn_cos.antitoneOn
        ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hΘpi.1.le, hΘpi.2.le⟩ hpi_le
      have hcos_pi_eq : Real.cos (jacobiInvPhase γ (B₁ - 1 / 2) n Real.pi) =
          jacobiExtremum γ (B₁ - 1 / 2) n 1 := by
        simpa using (jacobiExtremum_eq_cos_jacobiInvPhase hγ_half hβ₁ hn1 hn1).symm
      rw [hcos_pi_eq, jacobiExtremum_one_of_two_le γ (B₁ - 1 / 2) (by omega)] at hcos_ge
      have h1_lt : jacobiLargestZero (γ + 1) ((B₁ - 1 / 2) + 1) 1 <
          jacobiLargestZero (γ + 1) ((B₁ - 1 / 2) + 1) (n - 1) :=
        lt_of_lt_of_le (jacobiLargestZero_lt_succ (by linarith) (by linarith) le_rfl)
          (jacobiLargestZero_le_of_le (by linarith) (by linarith) (by omega) (by omega))
      rw [jacobiLargestZero_one (by linarith) (by linarith)] at h1_lt
      have hx_lo_lt : x_lo <
          (((B₁ - 1 / 2) + 1) - (γ + 1)) / ((γ + 1) + ((B₁ - 1 / 2) + 1) + 2) := by
        dsimp only [x_lo]
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      linarith
    have hcos_eq : Real.cos θ_max = x_lo := Real.cos_arccos hx_lo_Ioo.1.le hx_lo_Ioo.2.le
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨Real.arccos_nonneg _, hθ_max_lt.le⟩
      ⟨hθ₁.1.le, hθ₁.2.le⟩).mp (hcos_eq.symm ▸ hcos_gt)
  have hu₁_le : Real.tan (θ₁ / 2) ≤ U_max := by
    have hle := Real.strictMonoOn_tan.monotoneOn
      (⟨by linarith [hθ₁.1, Real.pi_pos], by linarith [hθ₁.2]⟩ :
        θ₁ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (⟨by linarith [Real.arccos_nonneg x_lo, Real.pi_pos], by linarith⟩ :
        θ_max / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (by linarith)
    dsimp only [U_max]; linarith
  have hω₁_gt : jacobiFreq γ (-1 / 2) n < ω₁ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only [ω₁]; rw [jacobiFreq_def, jacobiFreq_def]
    exact Real.sqrt_lt_sqrt (mul_nonneg hn_pos.le (by linarith)) (by nlinarith)
  have hLHS_le : (Real.tan (θ₁ / 2) / ω₁) ^ 2 ≤ C_max := by
    dsimp only [C_max]
    have h1 : 0 ≤ Real.tan (θ₁ / 2) / ω₁ := div_nonneg
      (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ₁.1) (by linarith [hθ₁.2])).le
      (jacobiFreq_pos hγ_half hβ₁ hn1).le
    have h2 : Real.tan (θ₁ / 2) / ω₁ ≤ U_max / jacobiFreq γ (-1 / 2) n :=
      div_le_div₀ hU_max_pos.le hu₁_le hω_lo hω₁_gt.le
    exact pow_le_pow_left₀ h1 h2 2
  have hu₁_pos := Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ₁.1) (by linarith [hθ₁.2])
  have hu₂_pos := Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ₂.1) (by linarith [hθ₂.2])
  have hω₁_pos := jacobiFreq_pos hγ_half hβ₁ hn1
  set u₁ := Real.tan (θ₁ / 2); set u₂ := Real.tan (θ₂ / 2)
  have hu₂_sq_pos : 0 < (u₂ / ω₂) ^ 2 := by positivity
  have hratio_sq : (u₁ / ω₁) ^ 2 ≤ K * (u₂ / ω₂) ^ 2 := by
    rcases le_or_gt (A / 2) (B₂ * u₂ ^ 2) with hge_half | hlt_half
    · have hu₂_lb : A / (2 * B₂ * ω₂ ^ 2) ≤ (u₂ / ω₂) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hK2 : C_max * 2 * B₂ * ω₂ ^ 2 / A ≤ K :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans (by linarith)
      have hCK : C_max ≤ K * (A / (2 * B₂ * ω₂ ^ 2)) := by
        rw [div_le_iff₀ (by positivity)] at hK2
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith
      exact hLHS_le.trans (hCK.trans (mul_le_mul_of_nonneg_left hu₂_lb hK_pos.le))
    · have hs₁ : Real.sin (θ₁ / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₁.1) (by linarith [hθ₁.2, Real.pi_pos])).ne'
      have hc₁ : Real.cos (θ₁ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo (x := θ₁ / 2)
          ⟨by linarith [hθ₁.1, Real.pi_pos], by linarith [hθ₁.2]⟩).ne'
      have hs₂ : Real.sin (θ₂ / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₂.1) (by linarith [hθ₂.2, Real.pi_pos])).ne'
      have hc₂ : Real.cos (θ₂ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo (x := θ₂ / 2)
          ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2]⟩).ne'
      have hu₁_eq : u₁ = Real.sin (θ₁ / 2) / Real.cos (θ₁ / 2) := Real.tan_eq_sin_div_cos _
      have hu₂_eq : u₂ = Real.sin (θ₂ / 2) / Real.cos (θ₂ / 2) := Real.tan_eq_sin_div_cos _
      have hH₁ : jacobiAngularCoeff γ (B₁ - 1 / 2) θ₁ = (A - B₁ * u₁ ^ 2) / u₁ := by
        rw [jacobiAngularCoeff_eq_cot_sub_tan γ (B₁ - 1 / 2) hθ₁, hB₁_eq, hu₁_eq,
          Real.tan_eq_sin_div_cos]
        dsimp only [A, θ₁] at hs₁ hc₁ ⊢
        rw [show B₁ - 1 / 2 = (2 * B₁ - 1) / 2 by ring] at hs₁ hc₁
        field_simp [hs₁, hc₁]
      have hH₂ : jacobiAngularCoeff γ (γ - 1) θ₂ = (A - B₂ * u₂ ^ 2) / u₂ := by
        rw [jacobiAngularCoeff_eq_cot_sub_tan γ (γ - 1) hθ₂, hB₂_eq, hu₂_eq,
          Real.tan_eq_sin_div_cos]
        dsimp only [A, θ₂] at hs₂ hc₂ ⊢
        field_simp [hs₂, hc₂]
      have hq_rel : (A - B₂ * u₂ ^ 2) / (ω₂ * u₂) = (A - B₁ * u₁ ^ 2) / (ω₁ * u₁) := by
        have hq' : jacobiAngularCoeff γ (γ - 1) θ₂ / ω₂ =
            jacobiAngularCoeff γ (B₁ - 1 / 2) θ₁ / ω₁ := by
          simpa only [jacobiNormCoeff_def] using hq_eq
        rw [hH₂, hH₁, div_div, div_div] at hq'
        simpa only [mul_comm] using hq'
      have hlow2 : A / (2 * ω₂ * u₂) < (A - B₂ * u₂ ^ 2) / (ω₂ * u₂) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hpos_prod : 0 < (A - 2 * B₂ * u₂ ^ 2) * (ω₂ * u₂) :=
          mul_pos (by linarith) (mul_pos hω₂_pos hu₂_pos)
        linarith
      have hhi1 : (A - B₁ * u₁ ^ 2) / (ω₁ * u₁) ≤ A / (ω₁ * u₁) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn_prod : 0 ≤ B₁ * u₁ ^ 2 * (ω₁ * u₁) := by positivity
        linarith
      have hchain : A / (2 * ω₂ * u₂) < A / (ω₁ * u₁) := hlow2.trans_le (hq_rel ▸ hhi1)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hchain
      have hu_ineq : ω₁ * u₁ ≤ 2 * ω₂ * u₂ := by
        have hmul : A * (ω₁ * u₁) < A * (2 * ω₂ * u₂) := by
          simpa only [mul_comm, mul_left_comm, mul_assoc] using hchain
        exact (lt_of_mul_lt_mul_left hmul hA.le).le
      have hdiv_ineq : u₁ / ω₁ ≤ (2 * ω₂ ^ 2 / jacobiFreq γ (-1 / 2) n ^ 2) * (u₂ / ω₂) := by
        have hω₁_sq_gt : jacobiFreq γ (-1 / 2) n ^ 2 ≤ ω₁ ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hω_lo, abs_of_pos hω₁_pos]; exact hω₁_gt.le)
        have h1 : u₁ / ω₁ ≤ (2 * ω₂ ^ 2 / ω₁ ^ 2) * (u₂ / ω₂) := by
          calc u₁ / ω₁ = (ω₁ * u₁) / ω₁ ^ 2 := by field_simp [hω₁_pos.ne']
            _ ≤ (2 * ω₂ * u₂) / ω₁ ^ 2 := div_le_div_of_nonneg_right hu_ineq (sq_nonneg ω₁)
            _ = (2 * ω₂ ^ 2 / ω₁ ^ 2) * (u₂ / ω₂) := by field_simp [hω₁_pos.ne', hω₂_pos.ne']
        exact h1.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hω_lo) hω₁_sq_gt)
          (by positivity))
      have hsq_ineq : (u₁ / ω₁) ^ 2 ≤
          (2 * ω₂ ^ 2 / jacobiFreq γ (-1 / 2) n ^ 2) ^ 2 * (u₂ / ω₂) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hdiv_ineq 2
      have hK3 : (2 * ω₂ ^ 2 / jacobiFreq γ (-1 / 2) n ^ 2) ^ 2 ≤ K :=
        (le_trans (le_max_right _ _) (le_max_right _ _)).trans (by linarith)
      exact hsq_ineq.trans (mul_le_mul_of_nonneg_right hK3 hu₂_sq_pos.le)
  have hB₁_mul_lt : B₁ * (A - B₁) * K < B₂ := by
    rw [lt_div_iff₀ (mul_pos hA hK_pos)] at hB₁_bound
    calc B₁ * (A - B₁) * K = (B₁ * K) * (A - B₁) := by ring
      _ < (B₁ * K) * A := mul_lt_mul_of_pos_left (by linarith) (mul_pos hB₁_pos hK_pos)
      _ = B₁ * (A * K) := by ring
      _ < B₂ := hB₁_bound
  calc B₁ * (A - B₁) * (u₁ / ω₁) ^ 2
      ≤ B₁ * (A - B₁) * (K * (u₂ / ω₂) ^ 2) :=
        mul_le_mul_of_nonneg_left hratio_sq (mul_nonneg hB₁_pos.le hAB₁.le)
    _ = (B₁ * (A - B₁) * K) * (u₂ / ω₂) ^ 2 := by ring
    _ < B₂ * (u₂ / ω₂) ^ 2 := mul_lt_mul_of_pos_right hB₁_mul_lt hu₂_sq_pos
    _ = B₂ * 1 * (u₂ / ω₂) ^ 2 := by ring

private lemma eval_normalizedJacobiPoly_sub_one_le_ultraspherical_double {γ : ℝ} (hγ : 1 / 2 ≤ γ)
    {n : ℕ} (hn : 3 ≤ n) :
    (normalizedJacobiPoly γ (γ - 1) n).eval (jacobiExtremum γ (γ - 1) n 1) ≤
      (normalizedJacobiPoly γ γ (2 * n)).eval (jacobiExtremum γ γ (2 * n) 1) := by
  have hγ_neg1 : -1 < γ := by linarith
  have hγ_half : -1 / 2 < γ := by linarith
  have hquad_abs := abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_eq (k := 1) hγ_half
    (by omega : 1 ≤ n) (by omega : 1 ≤ n)
  have h2n_neg : (normalizedJacobiPoly γ γ (2 * n)).eval (jacobiExtremum γ γ (2 * n) 1) < 0 :=
    eval_normalizedJacobiPoly_extremum_one_neg hγ_neg1 hγ_neg1 (by omega)
  have hnh_neg : (normalizedJacobiPoly γ (-1 / 2) n).eval (jacobiExtremum γ (-1 / 2) n 1) < 0 :=
    eval_normalizedJacobiPoly_extremum_one_neg hγ_neg1 (by norm_num) (by omega)
  have hquad_eq : (normalizedJacobiPoly γ γ (2 * n)).eval (jacobiExtremum γ γ (2 * n) 1) =
      (normalizedJacobiPoly γ (-1 / 2) n).eval (jacobiExtremum γ (-1 / 2) n 1) := by
    rw [abs_of_neg hnh_neg, abs_of_neg h2n_neg] at hquad_abs; linarith
  rw [hquad_eq]
  rcases eq_or_lt_of_le hγ with rfl | hγ_gt
  · have hsub : (1 / 2 : ℝ) - 1 = -1 / 2 := by norm_num
    rw [hsub]
  · have hn1 : 1 ≤ n := by omega
    have hβ₂ : -1 / 2 < γ - 1 := by linarith
    have hev_lt : ∀ᶠ B₁ in 𝓝[>] (0 : ℝ),
        (normalizedJacobiPoly γ (γ - 1) n).eval (jacobiExtremum γ (γ - 1) n 1) ≤
          (normalizedJacobiPoly γ (B₁ - 1 / 2) n).eval (jacobiExtremum γ (B₁ - 1 / 2) n 1) := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < γ - 1 / 2 by linarith),
        jacobiAngular_small_beta_bound hγ_gt hn] with B₁ hB₁ hsmall
      have hB₁_pos : 0 < B₁ := hB₁.1
      have hβ₁ : -1 / 2 < B₁ - 1 / 2 := by linarith
      have hq_lt : ∀ {s : ℝ}, s ∈ Set.Ioo 0 Real.pi →
          jacobiNormCoeff γ (γ - 1) n s < jacobiNormCoeff γ (B₁ - 1 / 2) n s :=
        fun hs ↦ jacobiNormCoeff_beta_lt_of_small hγ_gt hn hB₁_pos hB₁.2 hsmall hs
      have hnpi_ge : Real.pi ≤ (n : ℝ) * Real.pi := by
        simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) Real.pi_pos.le
      let F : ℝ → ℝ := fun t ↦ Real.log (jacobiPhaseAmp γ (B₁ - 1 / 2) n t) -
        Real.log (jacobiPhaseAmp γ (γ - 1) n t)
      have hF0 : F 0 = 0 := by
        dsimp only [F]; rw [jacobiPhaseAmp_zero hγ_half hβ₁ hn1,
          jacobiPhaseAmp_zero hγ_half hβ₂ hn1, sub_self]
      have hF_cont : ContinuousOn F (Set.Icc 0 Real.pi) :=
        (((continuousOn_jacobiPhaseAmp hγ_half hβ₁ hn1).mono (Icc_subset_Icc_right hnpi_ge)).log
          fun t _ ↦ (jacobiPhaseAmp_pos hγ_half hβ₁ hn1 t).ne').sub
          (((continuousOn_jacobiPhaseAmp hγ_half hβ₂ hn1).mono (Icc_subset_Icc_right hnpi_ge)).log
            fun t _ ↦ (jacobiPhaseAmp_pos hγ_half hβ₂ hn1 t).ne')
      have hF_strict : StrictAntiOn F (Set.Icc 0 Real.pi) :=
        strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) hF_cont fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_n : t ∈ Set.Ioo 0 ((n : ℝ) * Real.pi) := ⟨ht.1, ht.2.trans_le hnpi_ge⟩
          have hlog_deriv : ∀ {β : ℝ} (hβ : -1 / 2 < β),
              HasDerivAt (fun x ↦ Real.log (jacobiPhaseAmp γ β n x))
                (-jacobiNormCoeff γ β n t * Real.sin t ^ 2 /
                  (1 - jacobiNormCoeff γ β n t * (Real.sin t * Real.cos t))) t := by
            intro β hβ
            have hθ := jacobiInvPhase_mem_Ioo hγ_half hβ hn1 ht_n
            have hr_pos := (jacobiPhaseAmp_pos hγ_half hβ hn1 t).ne'
            have hR0 := (hasDerivAt_jacobiPruferAmp_on_Ioo hγ_half hβ hn1 hθ).comp t
              (hasDerivAt_jacobiInvPhase hγ_half hβ hn1 ht_n)
            have hR : HasDerivAt (jacobiPhaseAmp γ β n) _ t :=
              hR0.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ jacobiPhaseAmp_def γ β n x)
            refine (hR.log hr_pos).congr_deriv ?_
            rw [jacobiPruferPhase_jacobiInvPhase hγ_half hβ hn1 (Ioo_subset_Icc_self ht_n),
              deriv_jacobiPruferPhase hγ_half hβ hn1,
              jacobiPruferPhaseSpeed_eq_on_Ioo hγ_half hβ hn1 hθ,
              jacobiPruferPhase_jacobiInvPhase hγ_half hβ hn1 (Ioo_subset_Icc_self ht_n),
              jacobiNormCoeff_def, jacobiPhaseAmp_def]
            rw [jacobiPhaseAmp_def] at hr_pos
            field_simp [hr_pos, (jacobiFreq_pos hγ_half hβ hn1).ne',
              (deriv_jacobiPruferPhase_pos hγ_half hβ hn1 hθ).ne']
          have hd1 := hlog_deriv hβ₁
          have hd2 := hlog_deriv hβ₂
          refine (hd1.sub hd2).deriv.trans_lt ?_
          have hsub_eq : -jacobiNormCoeff γ (B₁ - 1 / 2) n t * Real.sin t ^ 2 /
                (1 - jacobiNormCoeff γ (B₁ - 1 / 2) n t * (Real.sin t * Real.cos t)) -
              -jacobiNormCoeff γ (γ - 1) n t * Real.sin t ^ 2 /
                (1 - jacobiNormCoeff γ (γ - 1) n t * (Real.sin t * Real.cos t)) =
              -(jacobiNormCoeff γ (B₁ - 1 / 2) n t - jacobiNormCoeff γ (γ - 1) n t) *
                Real.sin t ^ 2 /
                ((1 - jacobiNormCoeff γ (B₁ - 1 / 2) n t * (Real.sin t * Real.cos t)) *
                  (1 - jacobiNormCoeff γ (γ - 1) n t * (Real.sin t * Real.cos t))) := by
            rw [div_sub_div _ _
              (one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hγ_half hβ₁ hn1 ht_n).ne'
              (one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hγ_half hβ₂ hn1 ht_n).ne']
            congr 1; ring
          rw [hsub_eq]
          exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
            (neg_neg_of_pos (sub_pos.mpr (hq_lt ht)))
            (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)))
            (mul_pos (one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hγ_half hβ₁ hn1 ht_n)
              (one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hγ_half hβ₂ hn1 ht_n))
      have hFpi_neg : F Real.pi < 0 := by
        rw [← hF0]; exact hF_strict ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos
      have hamp_lt : jacobiPhaseAmp γ (B₁ - 1 / 2) n Real.pi <
          jacobiPhaseAmp γ (γ - 1) n Real.pi :=
        (Real.log_lt_log_iff (jacobiPhaseAmp_pos hγ_half hβ₁ hn1 Real.pi)
          (jacobiPhaseAmp_pos hγ_half hβ₂ hn1 Real.pi)).mp (sub_neg.mp hFpi_neg)
      rw [eval_normalizedJacobiPoly_jacobiExtremum_eq hγ_half hβ₂ hn1 (by omega),
        eval_normalizedJacobiPoly_jacobiExtremum_eq hγ_half hβ₁ hn1 (by omega),
        Nat.cast_one, one_mul, pow_one, neg_one_mul, neg_one_mul,
        ← jacobiPhaseAmp_def, ← jacobiPhaseAmp_def]
      linarith
    -- Pass to the limit `B₁ ↓ 0` (`B₁ - 1 / 2 → -1 / 2`)
    have hx_tend : Tendsto (fun B₁ : ℝ ↦ jacobiExtremum γ (B₁ - 1 / 2) n 1)
        (𝓝[>] (0 : ℝ)) (𝓝 (jacobiExtremum γ (-1 / 2) n 1)) := by
      have hcont := continuous_jacobiLargestZero_beta (α := γ + 1) (by linarith)
        (m := n - 1) (by omega)
      have hsub_tend : Tendsto (fun B₁ : ℝ ↦ (B₁ - 1 / 2) + 1) (𝓝[>] (0 : ℝ))
          (𝓝 ((0 - 1 / 2) + 1)) := by
        have hc : Continuous (fun B₁ : ℝ ↦ (B₁ - 1 / 2) + 1) :=
          (continuous_id.sub continuous_const).add continuous_const
        exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
      have hcat : ContinuousAt (fun β : ℝ ↦ jacobiLargestZero (γ + 1) β (n - 1))
          ((0 - 1 / 2) + 1) :=
        (hcont ((0 - 1 / 2) + 1) (by norm_num : (-1 : ℝ) < (0 - 1 / 2) + 1)).continuousAt
          (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < (0 - 1 / 2) + 1))
      have hcomp := hcat.tendsto.comp hsub_tend
      rw [show (0 : ℝ) - 1 / 2 = -1 / 2 by norm_num] at hcomp
      rw [jacobiExtremum_one_of_two_le γ (-1 / 2) (by omega)]
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with B₁ _
      dsimp only [Function.comp_apply]
      rw [jacobiExtremum_one_of_two_le γ (B₁ - 1 / 2) (by omega)]
    have heval_tend : Tendsto
        (fun B₁ : ℝ ↦ (normalizedJacobiPoly γ (B₁ - 1 / 2) n).eval
          (jacobiExtremum γ (B₁ - 1 / 2) n 1))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((normalizedJacobiPoly γ (-1 / 2) n).eval (jacobiExtremum γ (-1 / 2) n 1))) := by
      rw [eval_normalizedJacobiPoly γ (-1 / 2) n]
      simp_rw [eval_normalizedJacobiPoly]
      have hpoly_cont : Continuous (fun p : ℝ × ℝ ↦ (jacobiPoly ℝ γ (p.1 - 1 / 2) n).eval p.2) := by
        simp_rw [jacobiPoly_def, eval_finsetSum, eval_mul, eval_C]
        refine Finset.induction_on (Finset.range (n + 1))
          (by simp [continuous_const]) fun k s _ ih ↦ ?_
        simp only [Finset.sum_insert ‹_›]
        have hch_cont : Continuous (fun p : ℝ × ℝ ↦
            Ring.choose ((p.1 - 1 / 2) + (n : ℝ)) (n - k)) := by
          induction (n - k) with
          | zero => simp [continuous_const]
          | succ d ihd =>
            have hch : ∀ B₁ : ℝ, Ring.choose ((B₁ - 1 / 2) + (n : ℝ)) (d + 1) =
                Ring.choose ((B₁ - 1 / 2) + (n : ℝ)) d *
                  (((B₁ - 1 / 2) + (n : ℝ) - (d : ℝ)) / ((d : ℝ) + 1)) := fun B₁ ↦ by
              have h := Ring.choose_smul_choose ((B₁ - 1 / 2) + (n : ℝ)) (show d ≤ d + 1 by omega)
              rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
                Ring.choose_one_right] at h
              have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
              rw [← mul_div_assoc, eq_div_iff hd1]; push_cast at h ⊢; linear_combination h
            simp_rw [hch]
            exact ihd.mul (((continuous_fst.sub continuous_const).add continuous_const).sub
              continuous_const |>.div_const _)
        have hp1 : Continuous (fun p : ℝ × ℝ ↦ ((C (2 : ℝ)⁻¹ * (X - 1)) ^ (n - k)).eval p.2) :=
          ((C (2 : ℝ)⁻¹ * (X - 1)) ^ (n - k)).continuous.comp continuous_snd
        have hp2 : Continuous (fun p : ℝ × ℝ ↦ ((C (2 : ℝ)⁻¹ * (X + 1)) ^ k).eval p.2) :=
          ((C (2 : ℝ)⁻¹ * (X + 1)) ^ k).continuous.comp continuous_snd
        exact (((continuous_const.mul hch_cont).mul hp1).mul hp2).add ih
      have hid_tend : Tendsto (fun B₁ : ℝ ↦ B₁) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hnum : Tendsto
          (fun B₁ : ℝ ↦ (jacobiPoly ℝ γ (B₁ - 1 / 2) n).eval (jacobiExtremum γ (B₁ - 1 / 2) n 1))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((jacobiPoly ℝ γ (0 - 1 / 2) n).eval (jacobiExtremum γ (-1 / 2) n 1))) :=
        (hpoly_cont.tendsto (0, jacobiExtremum γ (-1 / 2) n 1)).comp
          (hid_tend.prodMk_nhds hx_tend)
      have hden : Tendsto
          (fun B₁ : ℝ ↦ (jacobiPoly ℝ γ (B₁ - 1 / 2) n).eval 1)
          (𝓝[>] (0 : ℝ))
          (𝓝 ((jacobiPoly ℝ γ (0 - 1 / 2) n).eval 1)) := (hpoly_cont.tendsto (0, 1)).comp
          (hid_tend.prodMk_nhds tendsto_const_nhds)
      rw [show (-1 / 2 : ℝ) = 0 - 1 / 2 by norm_num] at hnum ⊢
      exact (hnum.div hden (eval_one_jacobiPoly_pos hγ_neg1 (0 - 1 / 2) n).ne').congr'
        (Eventually.of_forall fun _ ↦ rfl)
    exact ge_of_tendsto heval_tend hev_lt

/-- For every ambient dimension `4 ≤ d` and every `u ∈ [-1, 1)`, the small-distance limit of the
positive-degree ultraspherical infimum satisfies `m_d(u) ≤ lim_{t ↑ 1} m_d(t)`. -/
theorem eventually_sphericalLegendreInf_le_of_four_le {d : ℕ} (hd : 4 ≤ d) {u : ℝ}
    (hu : u ∈ Set.Ico (-1 : ℝ) 1) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ),
      MvPolynomial.sphericalLegendreInf d u ≤ MvPolynomial.sphericalLegendreInf d t := by
  have hd3 : 3 ≤ d := by omega
  have hd4R : (4 : ℝ) ≤ d := by exact_mod_cast hd
  set γ : ℝ := ((d : ℝ) - 3) / 2
  have hγ_ge : 1 / 2 ≤ γ := by dsimp only [γ]; linarith
  have hγ_half : -1 / 2 < γ := by linarith
  have hγ_neg1 : -1 < γ := by linarith
  have h2γ3 : 2 * γ + 3 = (d : ℝ) := by dsimp only [γ]; ring
  have h_ge_neg_inv_dim : ∀ v ∈ Set.Ico (-1 / (2 * γ + 3)) 1,
      ∀ᶠ t in 𝓝[<] (1 : ℝ),
        MvPolynomial.sphericalLegendreInf d v ≤ MvPolynomial.sphericalLegendreInf d t := by
    intro v hv
    obtain ⟨m, hm2, hv_mem⟩ := exists_mem_Icc_jacobiExtremum_sub_one hγ_neg1 hv
    set n := m + 1
    have hn3 : 3 ≤ n := by omega
    set c : ℝ := (normalizedJacobiPoly γ (γ - 1) n).eval (jacobiExtremum γ (γ - 1) n 1)
    have hc_neg : c < 0 := eval_normalizedJacobiPoly_sub_one_extremum_neg hγ_neg1 (by omega)
    have hmu_le_c : MvPolynomial.sphericalLegendreInf d v ≤ c := by
      refine (MvPolynomial.sphericalLegendreInf_le hd3 ⟨hv.1.trans' (by
        have hd_pos : 0 < (d : ℝ) := by linarith
        rw [h2γ3, neg_div, neg_le_neg_iff]
        exact div_le_one_of_le₀ (by linarith) hd_pos.le), hv.2.le⟩ (by omega : 1 ≤ m)).trans ?_
      rw [eval_sphericalLegendrePoly_eq_normalizedJacobiPoly hd3 m]
      refine (eval_normalizedJacobiPoly_ultraspherical_le_max_endpoints hγ_neg1 hm2 hv_mem).trans ?_
      apply max_le _ le_rfl
      have hsph := abs_eval_normalizedJacobiPoly_spherical_param_succ_lt hd hm2
      have hβ_eq : (((d : ℝ) - 5) / 2) = γ - 1 := by dsimp only [γ]; ring
      rw [hβ_eq] at hsph
      have hneg_m := eval_normalizedJacobiPoly_sub_one_extremum_neg hγ_neg1 hm2
      rw [abs_of_neg hc_neg, abs_of_neg hneg_m] at hsph; linarith
    have hc_le_2n : c ≤ (normalizedJacobiPoly γ γ (2 * n)).eval (jacobiExtremum γ γ (2 * n) 1) :=
      eval_normalizedJacobiPoly_sub_one_le_ultraspherical_double hγ_ge hn3
    let r₀ := jacobiLargestZero γ γ (2 * n)
    have hr₀_lt : r₀ < 1 := (jacobiLargestZero_mem_Ioo hγ_neg1 hγ_neg1 (by omega)).2
    have hlow_lt : max (0 : ℝ) r₀ < 1 := max_lt zero_lt_one hr₀_lt
    filter_upwards [Ioo_mem_nhdsLT hlow_lt] with t ht
    have ht_pos : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have hr₀_lt_t : r₀ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    have htIco : t ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, ht.2⟩
    refine hmu_le_c.trans (MvPolynomial.le_sphericalLegendreInf d t fun k hk1 ↦ ?_)
    rw [eval_sphericalLegendrePoly_eq_normalizedJacobiPoly hd3 k]
    rcases lt_or_ge k (2 * n) with hk_lt | hk_ge
    · have hpos_k : 0 < (normalizedJacobiPoly γ γ k).eval t :=
        eval_pos_normalizedJacobiPoly_of_gt_zeros hγ_neg1 hγ_neg1 k fun j ↦ by
          have hk0 : 0 < k := by omega
          have hj_le : jacobiZero γ γ k j ≤ jacobiLargestZero γ γ k := by
            rw [jacobiLargestZero_def]; simp only [hk0, ↓reduceDIte]
            exact (strictMono_jacobiZero hγ_neg1 hγ_neg1 k).monotone
              (show j ≤ ⟨k - 1, by omega⟩ from
                Fin.le_def.mpr (show j.1 ≤ k - 1 by have := j.isLt; omega))
          exact lt_of_le_of_lt hj_le
            (lt_of_le_of_lt (jacobiLargestZero_le_of_le hγ_neg1 hγ_neg1 hk1 hk_lt.le) hr₀_lt_t)
      linarith
    · have hmono_k :
          (normalizedJacobiPoly γ γ (2 * n)).eval (jacobiExtremum γ γ (2 * n) 1) ≤
            (normalizedJacobiPoly γ γ k).eval (jacobiExtremum γ γ k 1) := by
        obtain ⟨s, rfl⟩ : ∃ s : ℕ, k = 2 * n + s := ⟨k - 2 * n, by omega⟩
        clear hk_ge hk1
        induction s with
        | zero => simp
        | succ s ih =>
          refine ih.trans ?_
          have hlt_s := abs_eval_normalizedJacobiPoly_jacobiExtremum_succ_lt hγ_half hγ_half
            (by omega : 1 ≤ 2 * n + s) le_rfl (by omega)
          have hneg1 : (normalizedJacobiPoly γ γ (2 * n + s)).eval
              (jacobiExtremum γ γ (2 * n + s) 1) < 0 := by
            rw [eval_normalizedJacobiPoly_jacobiExtremum_eq hγ_half hγ_half (by omega) (by omega),
              Nat.cast_one, one_mul, pow_one, neg_one_mul]
            exact neg_lt_zero.mpr (jacobiPruferAmp_pos hγ_half hγ_half (by omega) _)
          have hneg2 : (normalizedJacobiPoly γ γ (2 * n + s + 1)).eval
              (jacobiExtremum γ γ (2 * n + s + 1) 1) < 0 := by
            rw [eval_normalizedJacobiPoly_jacobiExtremum_eq hγ_half hγ_half (by omega) (by omega),
              Nat.cast_one, one_mul, pow_one, neg_one_mul]
            exact neg_lt_zero.mpr (jacobiPruferAmp_pos hγ_half hγ_half (by omega) _)
          rw [abs_of_neg hneg2, abs_of_neg hneg1] at hlt_s
          rw [← add_assoc]; linarith
      exact hc_le_2n.trans (hmono_k.trans
        (eval_normalizedJacobiPoly_ultraspherical_ge_extremum_of_nonneg hγ_half (by omega)
          ⟨ht_pos.le, ht.2.le⟩))
  rcases lt_or_ge u (-1 / (2 * γ + 3)) with hu_lt | hu_ge
  · have hpos : 0 < 2 * γ + 3 := by linarith
    have hneg : -1 / (2 * γ + 3) < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
    have hmid_mem : -1 / (2 * γ + 3) ∈ Set.Ico (-1 / (2 * γ + 3)) 1 := ⟨le_rfl, by linarith⟩
    filter_upwards [h_ge_neg_inv_dim (-1 / (2 * γ + 3)) hmid_mem] with t ht
    have hu_le_mid : MvPolynomial.sphericalLegendreInf d u ≤
        MvPolynomial.sphericalLegendreInf d (-1 / (2 * γ + 3)) := by
      have h1 := MvPolynomial.sphericalLegendreInf_le hd3 ⟨hu.1, hu.2.le⟩ le_rfl
      rw [eval_sphericalLegendrePoly_eq_normalizedJacobiPoly hd3 1,
        normalizedJacobiPoly_ultraspherical_one hγ_neg1, eval_X] at h1
      rw [h2γ3, MvPolynomial.sphericalLegendreInf_neg_inv_dim hd3]
      rw [h2γ3] at hu_lt; linarith
    exact hu_le_mid.trans ht
  · exact h_ge_neg_inv_dim u ⟨hu_ge, hu.2⟩

namespace SimpleGraph

/-- **Small-distance dominance for `compactLovaszTheta` (`4 ≤ d`)** on `uniformSphereMeasure`:
for every `u ∈ [-1, 1)`, `ϑ_σ(G(S^{d-1}, t)) ≤ ϑ_σ(G(S^{d-1}, u))` eventually as `t ↑ 1`. -/
theorem tendsto_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le {d : ℕ} (hd : 4 ≤ d)
    {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ),
      (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≤
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) u).compactLovaszTheta
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have hd3 : 3 ≤ d := by omega
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1),
    eventually_sphericalLegendreInf_le_of_four_le hd hu] with t ht hinf
  have htIco : t ∈ Set.Ico (-1 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  rw [compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd3 htIco,
    compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd3 hu]
  exact neg_div_one_sub_antiOn_Iic_zero
    (Set.mem_Iic.mpr (MvPolynomial.sphericalLegendreInf_neg hd3 hu).le)
    (Set.mem_Iic.mpr (MvPolynomial.sphericalLegendreInf_neg hd3 htIco).le) hinf

/-- **Upper-limit form of Corollary 3.1 (`4 ≤ d`)** on
`uniformSphereMeasure`: `limsup_{t ↑ 1} ϑ_σ(G(S^{d-1}, t)) ≤ ϑ_σ(G(S^{d-1}, u))` for every
`u ∈ [-1, 1)`. -/
theorem limsup_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le {d : ℕ} (hd : 4 ≤ d)
    {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) :
    limsup
        (fun t : ℝ ↦
          (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
            (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
        (𝓝[<] (1 : ℝ)) ≤
      (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) u).compactLovaszTheta
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := limsup_le_of_le
    ⟨0, fun _ ha ↦ by
      dsimp only at ha
      rw [Filter.eventually_map] at ha
      obtain ⟨t, ht, _⟩ := (ha.and (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1))).exists
      exact ((sphericalDistanceGraph _ _).compactLovaszTheta_nonneg _).trans ht⟩
    (tendsto_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le hd hu)

/-- **Limit form of Corollary 3.1 (`4 ≤ d`)**: whenever
`ϑ_σ(G(S^{d-1}, t)) → L` as `t ↑ 1`, `L ≤ ϑ_σ(G(S^{d-1}, u))` for every `u ∈ [-1, 1)`. -/
theorem le_of_tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le {d : ℕ} (hd : 4 ≤ d)
    {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) {L : ℝ}
    (hL : Tendsto
      (fun t : ℝ ↦
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
      (𝓝[<] (1 : ℝ)) (𝓝 L)) :
    L ≤ (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) u).compactLovaszTheta
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  le_of_tendsto hL (tendsto_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le hd hu)

/-- **Corollary 3.1 (`4 ≤ d`)** for positive scalar multiples
`μ = ENNReal.ofReal c • uniformSphereMeasure` (`0 < c`). -/
theorem limsup_compactLovaszTheta_sphericalDistanceGraph_smul_le_of_four_le {d : ℕ} (hd : 4 ≤ d)
    {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) {c : ℝ} (hc : 0 < c) :
    limsup
        (fun t : ℝ ↦
          (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
            (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
        (𝓝[<] (1 : ℝ)) ≤
      (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) u).compactLovaszTheta
        (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have hd3 : 3 ≤ d := by omega
  have hμ_nn : 0 ≤ (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
    Set.univ := measureReal_nonneg
  have hnonneg_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      0 ≤ (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
        (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
    rw [compactLovaszTheta_sphericalDistanceGraph_smul hd3 ⟨ht.1.le, ht.2⟩ hc,
      ← compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd3 ⟨ht.1.le, ht.2⟩]
    exact mul_nonneg hμ_nn ((sphericalDistanceGraph _ _).compactLovaszTheta_nonneg _)
  refine limsup_le_of_le
    ⟨0, fun _ ha ↦ by
      dsimp only at ha
      rw [Filter.eventually_map] at ha
      obtain ⟨t, ht, h0⟩ := (ha.and hnonneg_ev).exists
      exact h0.trans ht⟩ ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1),
    tendsto_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le hd hu] with t ht hle
  rw [compactLovaszTheta_sphericalDistanceGraph_smul hd3 ⟨ht.1.le, ht.2⟩ hc,
    compactLovaszTheta_sphericalDistanceGraph_smul hd3 hu hc,
    ← compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd3 ⟨ht.1.le, ht.2⟩,
    ← compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd3 hu]
  exact mul_le_mul_of_nonneg_left hle hμ_nn

/-- **Corollary 3.1 (`4 ≤ d`)** for polar surface measure
`Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))`. -/
theorem limsup_compactLovaszTheta_sphericalDistanceGraph_toSphere_le_of_four_le {d : ℕ}
    (hd : 4 ≤ d) {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) :
    limsup
        (fun t : ℝ ↦
          (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
            (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))))
        (𝓝[<] (1 : ℝ)) ≤
      (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) u).compactLovaszTheta
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hd1 : 1 ≤ d := by omega
  rw [_root_.MvPolynomial.toSphere_eq_smul_uniformSphereMeasure hd1]
  exact limsup_compactLovaszTheta_sphericalDistanceGraph_smul_le_of_four_le hd hu
    (_root_.MvPolynomial.sphereSurfaceArea_pos hd1)

/-- **Dimension contrast (`d = 3` jump vs `d ≥ 4` affirmative answer)**: in dimension `3`,
`ϑ_σ(G(S², -1 / 3)) = 1 / 4 < lim_{t ↑ 1} ϑ_σ(G(S², t))`, whereas for every `d ≥ 4` and every
`u ∈ [-1, 1)`, `limsup_{t ↑ 1} ϑ_σ(G(S^{d-1}, t)) ≤ ϑ_σ(G(S^{d-1}, u))`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_three_jump_contrast :
    (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) (-1 / 3)).compactLovaszTheta
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) <
        limUnder (𝓝[<] (1 : ℝ))
          (fun t : ℝ ↦
            (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t).compactLovaszTheta
              (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ {d : ℕ}, 4 ≤ d → ∀ {u : ℝ}, u ∈ Set.Ico (-1 : ℝ) 1 →
        limsup
            (fun t : ℝ ↦
              (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
                (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
            (𝓝[<] (1 : ℝ)) ≤
          (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) u).compactLovaszTheta
            (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  ⟨compactLovaszTheta_sphericalDistanceGraph_three_neg_one_third_lt_lim.2.2,
    fun {_} hd {_} hu ↦ limsup_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le hd hu⟩

/-- **Exact limit form of Corollary 3.1 (`4 ≤ d`)** on
`uniformSphereMeasure`: the left-hand limit `lim_{t ↑ 1} ϑ_σ(G(S^{d-1}, t))` exists and satisfies
`lim_{t ↑ 1} ϑ_σ(G(S^{d-1}, t)) ≤ ϑ_σ(G(S^{d-1}, u))` for every `u ∈ [-1, 1)`. -/
theorem lim_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le {d : ℕ} (hd : 4 ≤ d)
    {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) :
    (∃ L : ℝ, Tendsto
        (fun t : ℝ ↦
          (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
            (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
        (𝓝[<] (1 : ℝ)) (𝓝 L)) ∧
      limUnder (𝓝[<] (1 : ℝ))
          (fun t : ℝ ↦
            (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
              (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) ≤
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) u).compactLovaszTheta
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have hlim := tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le hd
  refine ⟨⟨_, hlim⟩, ?_⟩
  rw [hlim.limUnder_eq]
  exact le_of_tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le hd hu hlim

/-- **Exact limit form of Corollary 3.1 (`4 ≤ d`)** for positive scalar
multiples `μ = ENNReal.ofReal c • uniformSphereMeasure` (`0 < c`). -/
theorem lim_compactLovaszTheta_sphericalDistanceGraph_smul_le_of_four_le {d : ℕ} (hd : 4 ≤ d)
    {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) {c : ℝ} (hc : 0 < c) :
    (∃ L : ℝ, Tendsto
        (fun t : ℝ ↦
          (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
            (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
        (𝓝[<] (1 : ℝ)) (𝓝 L)) ∧
      limUnder (𝓝[<] (1 : ℝ))
          (fun t : ℝ ↦
            (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
              (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) ≤
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) u).compactLovaszTheta
          (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have hd3 : 3 ≤ d := by omega
  have hlim := tendsto_compactLovaszTheta_sphericalDistanceGraph_smul_of_four_le hd hc
  refine ⟨⟨_, hlim⟩, ?_⟩
  rw [hlim.limUnder_eq]
  refine le_of_tendsto hlim ?_
  have hμ_nn : 0 ≤ (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
      Set.univ := measureReal_nonneg
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1),
    tendsto_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le hd hu] with t ht hle
  rw [compactLovaszTheta_sphericalDistanceGraph_smul hd3 ⟨ht.1.le, ht.2⟩ hc,
    compactLovaszTheta_sphericalDistanceGraph_smul hd3 hu hc,
    ← compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd3 ⟨ht.1.le, ht.2⟩,
    ← compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd3 hu]
  exact mul_le_mul_of_nonneg_left hle hμ_nn

/-- **Exact limit form of Corollary 3.1 (`4 ≤ d`)** for polar surface
measure `Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))`. -/
theorem lim_compactLovaszTheta_sphericalDistanceGraph_toSphere_le_of_four_le {d : ℕ}
    (hd : 4 ≤ d) {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) :
    (∃ L : ℝ, Tendsto
        (fun t : ℝ ↦
          (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
            (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))))
        (𝓝[<] (1 : ℝ)) (𝓝 L)) ∧
      limUnder (𝓝[<] (1 : ℝ))
          (fun t : ℝ ↦
            (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
              (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))))) ≤
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) u).compactLovaszTheta
          (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hd1 : 1 ≤ d := by omega
  rw [_root_.MvPolynomial.toSphere_eq_smul_uniformSphereMeasure hd1]
  exact lim_compactLovaszTheta_sphericalDistanceGraph_smul_le_of_four_le hd hu
    (_root_.MvPolynomial.sphereSurfaceArea_pos hd1)

/-- **Exact-limit dimension contrast (`d = 3` jump vs `d ≥ 4` affirmative answer)**: in dimension
`3`, `ϑ_σ(G(S², -1 / 3)) < lim_{t ↑ 1} ϑ_σ(G(S², t))`, whereas for every `d ≥ 4`, the
left-hand limit `lim_{t ↑ 1} ϑ_σ(G(S^{d-1}, t))` exists and satisfies
`lim_{t ↑ 1} ϑ_σ(G(S^{d-1}, t)) ≤ ϑ_σ(G(S^{d-1}, u))` for every `u ∈ [-1, 1)`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_three_jump_contrast_lim :
    (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) (-1 / 3)).compactLovaszTheta
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) <
        limUnder (𝓝[<] (1 : ℝ))
          (fun t : ℝ ↦
            (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t).compactLovaszTheta
              (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ {d : ℕ}, 4 ≤ d →
        (∃ L : ℝ, Tendsto
            (fun t : ℝ ↦
              (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
                (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
            (𝓝[<] (1 : ℝ)) (𝓝 L)) ∧
          ∀ {u : ℝ}, u ∈ Set.Ico (-1 : ℝ) 1 →
            limUnder (𝓝[<] (1 : ℝ))
                (fun t : ℝ ↦
                  (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
                    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) ≤
              (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) u).compactLovaszTheta
                (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  ⟨compactLovaszTheta_sphericalDistanceGraph_three_neg_one_third_lt_lim.2.2, fun {_} hd ↦
    ⟨exists_tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le hd, fun {_} hu ↦
      (lim_compactLovaszTheta_sphericalDistanceGraph_le_of_four_le hd hu).2⟩⟩

end SimpleGraph

end SphericalThetaConsequence

end Papers.arxiv_2608_01404
