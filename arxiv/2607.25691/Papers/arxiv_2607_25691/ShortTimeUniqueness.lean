module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu,
"Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces",
arXiv:2607.25691 (v2), https://arxiv.org/abs/2607.25691v2. Original paper copyright (c) 2026
Yuerong Bian, Xu Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_25691.Appendix
public import Papers.arxiv_2607_25691.Defs
public import Papers.arxiv_2607_25691.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Short-Time Uniqueness of the Hyperbolic Combinatorial Yamabe Flow

Formalizes Section 4 (*Uniqueness of the Hyperbolic Combinatorial Yamabe Flow*, lines 661–889) and
the short-time uniqueness theorem (`\label{thm:uq}`, lines 212–224) of Yuerong Bian and Xu Xu,
*Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces*, `arXiv:2607.25691v2`.

Combining the variational formulas for hyperbolic angles and combinatorial curvature, the uniform
persistence of angle lower bounds under bounded conformal deformations, and uniform cotangent bounds
across bounded-degree vertex stars, we establish uniform $L^\infty$-Lipschitz continuity of the
combinatorial curvature on the $\delta_0(\varepsilon)$-ball and deduce short-time uniqueness of
solutions to the hyperbolic combinatorial Yamabe flow via the integral Grönwall inequality.

## Main declarations

- **Integral Grönwall inequality**:
  `DiscreteConformal.eq_zero_of_le_mul_integral_Icc`.
- **Uniform curvature partial-derivative bounds on $(7\varepsilon/8)$-nondegenerate PH metrics**:
  `DiscreteConformal.abs_phEdgeConductance_lt_cot_seven_eighths`,
  `DiscreteConformal.abs_phEdgeConductance_le_cot_seven_eighths`,
  `DiscreteConformal.abs_diag_hyperCurvature_partial_le`,
  `DiscreteConformal.sum_abs_hyperCurvature_partial_le`.
- **Interpolating $L^\infty$-Lipschitz bound for combinatorial curvature**:
  `DiscreteConformal.abs_hyperCurvature_sub_le_mul_sup`.
- **Short-time uniqueness of the hyperbolic combinatorial Yamabe flow**:
  `DiscreteConformal.eq_of_isHyperYamabeFlowSol_shortTime_zero`,
  `DiscreteConformal.eq_of_isHyperYamabeFlowSol_shortTime`,
  `DiscreteConformal.eqOn_Icc_of_isHyperYamabeFlowSol_shortTime`.

## Source correspondence

Corresponds to Yuerong Bian and Xu Xu, *Combinatorial Yamabe flow on infinitely triangulated
hyperbolic surfaces*, `arXiv:2607.25691v2`:
- Section 4, integral Grönwall inequality (lines 675–682):
  `eq_zero_of_le_mul_integral_Icc`.
- Section 4, off-diagonal, diagonal, and $\ell^1$ row-sum curvature derivative estimates
  (`\label{eq:off-diagonal-bound}`,
  lines 714–808): `abs_phEdgeConductance_lt_cot_seven_eighths`,
  `abs_phEdgeConductance_le_cot_seven_eighths`, `abs_diag_hyperCurvature_partial_le`,
  `sum_abs_hyperCurvature_partial_le`.
- Section 4, interpolating combinatorial curvature Lipschitz estimate (`\label{eq:chazhiK}`,
  lines 819–850): `abs_hyperCurvature_sub_le_mul_sup`.
- Section 1.2 (`\label{thm:uq}`, lines 212–224) and Section 4 (lines 684–889):
  `eq_of_isHyperYamabeFlowSol_shortTime_zero`, `eq_of_isHyperYamabeFlowSol_shortTime`,
  `eqOn_Icc_of_isHyperYamabeFlowSol_shortTime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DiscreteConformal

open Set Filter MeasureTheory intervalIntegral PreAbstractSimplicialComplex
  AbstractSimplicialComplex
open scoped Topology

/-! ### 1. Integral Grönwall Inequality -/

section IntegralGronwall

/-- Integral Grönwall inequality on `[0, T₁]`: if a nonnegative continuous function `f : ℝ → ℝ` on
`[0, T₁]` (`0 ≤ T₁`) satisfies $f(t) \le C \int_0^t f(\tau)\,d\tau$ for all `t ∈ [0, T₁]` with
`0 ≤ C`, then `f t = 0` for all `t ∈ [0, T₁]`. -/
theorem eq_zero_of_le_mul_integral_Icc {T₁ C : ℝ} (hT₁ : 0 ≤ T₁) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T₁))
    (hf_nonneg : ∀ t ∈ Set.Icc 0 T₁, 0 ≤ f t)
    (hf_le : ∀ t ∈ Set.Icc 0 T₁, f t ≤ C * ∫ τ in (0 : ℝ)..t, f τ) :
    ∀ t ∈ Set.Icc 0 T₁, f t = 0 := by
  let F : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  let g : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * F t
  have hF_deriv : ∀ t ∈ Set.Icc 0 T₁, HasDerivWithinAt F (f t) (Set.Icc 0 T₁) t := fun t ht ↦ by
    let _ : Fact (t ∈ Set.Icc 0 T₁) := ⟨ht⟩
    exact integral_hasDerivWithinAt_right
      ((hf_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      (hf_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hf_cont.continuousWithinAt ht)
  have hg_deriv : ∀ t ∈ Set.Icc 0 T₁,
      HasDerivWithinAt g (Real.exp (-C * t) * (f t - C * F t)) (Set.Icc 0 T₁) t := fun t ht ↦ by
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (-C * s))
        (Real.exp (-C * t) * (-C)) (Set.Icc 0 T₁) t :=
      (((hasDerivAt_id' t).const_mul (-C)).exp.congr_deriv (by ring)).hasDerivWithinAt
    refine (hexp.mul (hF_deriv t ht)).congr_deriv ?_
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 T₁) :=
    fun t ht ↦ (hg_deriv t ht).continuousWithinAt
  have hg_anti : AntitoneOn g (Set.Icc 0 T₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T₁) hg_cont
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hf_le t (interior_subset ht))))
  intro t ht
  have hg0 : g 0 = 0 := by simp [g, F]
  have hgt_le : g t ≤ 0 := hg0 ▸ hg_anti ⟨le_rfl, hT₁⟩ ht ht.1
  have hFt_le : F t ≤ 0 := nonpos_of_mul_nonpos_right hgt_le (Real.exp_pos _)
  have hft_le : f t ≤ 0 := (hf_le t ht).trans (mul_nonpos_of_nonneg_of_nonpos hC hFt_le)
  exact le_antisymm hft_le (hf_nonneg t ht)

end IntegralGronwall

/-! ### 2. Uniform Curvature Partial-Derivative Bounds -/

section CurvatureDerivativeBounds

variable {V : Type*}

private lemma cosh_div_two_cosh_half_sq_eq (x : ℝ) :
    Real.cosh x / (2 * Real.cosh (x / 2) ^ 2) = Real.cosh x / (Real.cosh x + 1) := by
  have hden : Real.cosh x + 1 = 2 * Real.cosh (x / 2) ^ 2 := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cosh_two_mul]
    linear_combination -Real.cosh_sq_sub_sinh_sq (x / 2)
  rw [hden]

private lemma cot_seven_eighths_pos {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d : V → V → ℝ} {ε : ℝ}
    (hd : IsHyperUniformlyNondegenerate T d (7 * ε / 8)) :
    0 < Real.cot (7 * ε / 8) := by
  have hlt := lt_pi_div_three_of_isHyperUniformlyNondegenerate hT hd
  obtain ⟨_, hpos, _⟩ := isHyperUniformlyNondegenerate_iff.mp hd
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos]))

private lemma card_adj_le_degree {T : AbstractSimplicialComplex V}
    {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D) (i : V)
    [Fintype {j : V // T.oneSkeleton.Adj i j}] :
    (Fintype.card {j : V // T.oneSkeleton.Adj i j} : ℝ) ≤ (D : ℝ) := by
  have hcard : Fintype.card ↑{j : V | T.oneSkeleton.Adj i j} = vertexDegree T i := by
    rw [vertexDegree_def, Set.fintypeCard_eq_ncard]
  exact Nat.cast_le.mpr (hcard ▸ hD i)

/-- Strict off-diagonal curvature partial-derivative bound on a `(7 * ε / 8)`-uniformly
nondegenerate scaled PH metric: for every $1$-skeleton edge `{i, j}`,
$|w_{ij}(u)| < \cot(7\varepsilon / 8)$. -/
theorem abs_phEdgeConductance_lt_cot_seven_eighths {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u : V → ℝ} {ε : ℝ}
    (hdu : IsHyperUniformlyNondegenerate T (hyperConformalScale u d₀) (7 * ε / 8))
    {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    |phEdgeConductance T d₀ u i j| < Real.cot (7 * ε / 8) := by
  obtain ⟨hph, _, _⟩ := isHyperUniformlyNondegenerate_iff.mp hdu
  obtain ⟨k₁, k₂, hne, htri₁, htri₂, hopp⟩ := exists_two_opp_vertices_of_adj hT hadj
  have hadm₁ := isHyperTriAdmissible_of_isPHMetric hd₀ hph htri₁
  have hadm₂ := isHyperTriAdmissible_of_isPHMetric hd₀ hph htri₂
  rw [phEdgeConductance_eq_add_opp T d₀ u hne hopp,
    phAnglePartial_eq_tan_half hd₀ htri₁ hadm₁,
    phAnglePartial_eq_tan_half hd₀ htri₂ hadm₂, ← mul_add, abs_mul,
    abs_of_nonneg (by positivity)]
  exact inv_two_cosh_sq_mul_abs_tan_add_tan_lt_cot_seven_eighths hdu htri₁ htri₂

/-- Off-diagonal curvature partial-derivative bound on a `(7 * ε / 8)`-uniformly nondegenerate
scaled PH metric: for every $1$-skeleton edge `{i, j}`,
$|w_{ij}(u)| \le \cot(7\varepsilon / 8)$. -/
theorem abs_phEdgeConductance_le_cot_seven_eighths {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u : V → ℝ} {ε : ℝ}
    (hdu : IsHyperUniformlyNondegenerate T (hyperConformalScale u d₀) (7 * ε / 8))
    {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    |phEdgeConductance T d₀ u i j| ≤ Real.cot (7 * ε / 8) :=
  (abs_phEdgeConductance_lt_cot_seven_eighths hT hd₀ hdu hadj).le

private lemma abs_phEdgeConductance_mul_cosh_le_two_cot {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u : V → ℝ} {ε : ℝ}
    (hdu : IsHyperUniformlyNondegenerate T (hyperConformalScale u d₀) (7 * ε / 8))
    {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    |phEdgeConductance T d₀ u i j * Real.cosh (hyperConformalScale u d₀ i j)| ≤
      2 * Real.cot (7 * ε / 8) := by
  set d := hyperConformalScale u d₀
  obtain ⟨hph, _, _⟩ := isHyperUniformlyNondegenerate_iff.mp hdu
  obtain ⟨k₁, k₂, hne, htri₁, htri₂, hopp⟩ := exists_two_opp_vertices_of_adj hT hadj
  have hadm₁ := isHyperTriAdmissible_of_isPHMetric hd₀ hph htri₁
  have hadm₂ := isHyperTriAdmissible_of_isPHMetric hd₀ hph htri₂
  have hterm (k : V) (htri : IsTriangle T i j k)
      (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
      |phAnglePartial d₀ u i j k * Real.cosh (d i j)| < Real.cot (7 * ε / 8) := by
    rw [phAnglePartial_eq_tan_half hd₀ htri hadm,
      show (1 / (2 * Real.cosh (d i j / 2) ^ 2) *
          Real.tan ((phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2)) *
          Real.cosh (d i j) =
        (Real.cosh (d i j) / (2 * Real.cosh (d i j / 2) ^ 2)) *
          Real.tan ((phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2) by ring,
      cosh_div_two_cosh_half_sq_eq, abs_mul,
      abs_of_pos (div_pos (Real.cosh_pos _) (by linarith [Real.cosh_pos (d i j)]))]
    exact cosh_div_cosh_add_one_mul_abs_tan_lt_cot_seven_eighths hdu htri
  rw [phEdgeConductance_eq_add_opp T d₀ u hne hopp, add_mul]
  calc |phAnglePartial d₀ u i j k₁ * Real.cosh (d i j) +
          phAnglePartial d₀ u i j k₂ * Real.cosh (d i j)|
      ≤ |phAnglePartial d₀ u i j k₁ * Real.cosh (d i j)| +
          |phAnglePartial d₀ u i j k₂ * Real.cosh (d i j)| := abs_add_le _ _
    _ ≤ 2 * Real.cot (7 * ε / 8) := by
        linarith [hterm k₁ htri₁ hadm₁, hterm k₂ htri₂ hadm₂]

/-- Diagonal curvature partial-derivative bound on a `(7 * ε / 8)`-uniformly nondegenerate scaled
PH metric with vertex degrees at most `D`:
$\left|\sum_{j \sim i} w_{ij}(u) \cosh d_{ij}\right| \le 2 D \cot(7\varepsilon / 8)$. -/
theorem abs_diag_hyperCurvature_partial_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {ε : ℝ}
    (hdu : IsHyperUniformlyNondegenerate T (hyperConformalScale u d₀) (7 * ε / 8)) (i : V) :
    |∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        phEdgeConductance T d₀ u i j.1 * Real.cosh (hyperConformalScale u d₀ i j.1)| ≤
      2 * (D : ℝ) * Real.cot (7 * ε / 8) := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} :=
    (finite_adj_of_isInfTriangulatedSurface hT i).fintype
  have hcot := (cot_seven_eighths_pos hT hdu).le
  have hcard := card_adj_le_degree hD i
  rw [finsum_eq_sum_of_fintype]
  calc |∑ j : {j : V // T.oneSkeleton.Adj i j},
          phEdgeConductance T d₀ u i j.1 * Real.cosh (hyperConformalScale u d₀ i j.1)|
      ≤ ∑ j : {j : V // T.oneSkeleton.Adj i j},
          |phEdgeConductance T d₀ u i j.1 * Real.cosh (hyperConformalScale u d₀ i j.1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : {j : V // T.oneSkeleton.Adj i j}, (2 * Real.cot (7 * ε / 8)) :=
        Finset.sum_le_sum fun j _ ↦
          abs_phEdgeConductance_mul_cosh_le_two_cot hT hd₀ hdu j.2
    _ = (Fintype.card {j : V // T.oneSkeleton.Adj i j} : ℝ) * (2 * Real.cot (7 * ε / 8)) := by
        simp [nsmul_eq_mul]
    _ ≤ (D : ℝ) * (2 * Real.cot (7 * ε / 8)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (D : ℝ) * Real.cot (7 * ε / 8) := by ring

/-- Uniform $\ell^1$ row-sum bound for the combinatorial curvature partial-derivative weights on a
`(7 * ε / 8)`-uniformly nondegenerate scaled PH metric with vertex degrees at most `D`:
$\left|\sum_{j \sim i} w_{ij}(u) \cosh d_{ij}\right| + \sum_{j \sim i} |w_{ij}(u)|
\le 3 D \cot(7\varepsilon / 8)$. -/
theorem sum_abs_hyperCurvature_partial_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {ε : ℝ}
    (hdu : IsHyperUniformlyNondegenerate T (hyperConformalScale u d₀) (7 * ε / 8)) (i : V) :
    |∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        phEdgeConductance T d₀ u i j.1 * Real.cosh (hyperConformalScale u d₀ i j.1)| +
      (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, |phEdgeConductance T d₀ u i j.1|) ≤
      3 * (D : ℝ) * Real.cot (7 * ε / 8) := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} :=
    (finite_adj_of_isInfTriangulatedSurface hT i).fintype
  have hdiag := abs_diag_hyperCurvature_partial_le hT hD hd₀ hdu i
  have hcot := (cot_seven_eighths_pos hT hdu).le
  have hcard := card_adj_le_degree hD i
  have hoff : (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, |phEdgeConductance T d₀ u i j.1|) ≤
      (D : ℝ) * Real.cot (7 * ε / 8) := by
    rw [finsum_eq_sum_of_fintype]
    calc (∑ j : {j : V // T.oneSkeleton.Adj i j}, |phEdgeConductance T d₀ u i j.1|)
        ≤ ∑ _j : {j : V // T.oneSkeleton.Adj i j}, Real.cot (7 * ε / 8) :=
          Finset.sum_le_sum fun j _ ↦
            abs_phEdgeConductance_le_cot_seven_eighths hT hd₀ hdu j.2
      _ = (Fintype.card {j : V // T.oneSkeleton.Adj i j} : ℝ) * Real.cot (7 * ε / 8) := by
          simp [nsmul_eq_mul]
      _ ≤ (D : ℝ) * Real.cot (7 * ε / 8) := mul_le_mul_of_nonneg_right hcard hcot
  linarith

end CurvatureDerivativeBounds

/-! ### 3. Interpolating $L^\infty$-Lipschitz Bound for Combinatorial Curvature -/

section CurvatureLipschitz

variable {V : Type*}

/-- Interpolating $L^\infty$-Lipschitz estimate for combinatorial curvature on the
`yamabeAngleDelta ε`-ball: if `T` is an infinitely triangulated surface with vertex degrees at most
`D`, `d₀` is `ε`-uniformly nondegenerate on `T`, and `u, uhat : V → ℝ` satisfy
`∀ v, |u v| ≤ yamabeAngleDelta ε` and `∀ v, |uhat v| ≤ yamabeAngleDelta ε`, then the pointwise
difference range `Set.range (fun v : V ↦ |u v - uhat v|)` is nonempty and bounded above, and for
every vertex `i : V`,
$|K_i(u) - K_i(\hat u)| \le 3 D \cot(7\varepsilon / 8) \sup_{v \in V} |u_v - \hat u_v|$. -/
theorem abs_hyperCurvature_sub_le_mul_sup {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {ε : ℝ} (hd₀ : IsHyperUniformlyNondegenerate T d₀ ε)
    {u uhat : V → ℝ} (hu : ∀ v : V, |u v| ≤ yamabeAngleDelta ε)
    (huhat : ∀ v : V, |uhat v| ≤ yamabeAngleDelta ε) :
    (Set.range fun v : V ↦ |u v - uhat v|).Nonempty ∧
      BddAbove (Set.range fun v : V ↦ |u v - uhat v|) ∧
      ∀ i : V, |hyperCurvature T d₀ u i - hyperCurvature T d₀ uhat i| ≤
        3 * (D : ℝ) * Real.cot (7 * ε / 8) * sSup (Set.range fun v : V ↦ |u v - uhat v|) := by
  obtain ⟨v₀⟩ := hT.nonempty
  have hne : (Set.range fun v : V ↦ |u v - uhat v|).Nonempty := ⟨|u v₀ - uhat v₀|, v₀, rfl⟩
  have hbdd : BddAbove (Set.range fun v : V ↦ |u v - uhat v|) := by
    refine ⟨2 * yamabeAngleDelta ε, ?_⟩
    rintro _ ⟨v, rfl⟩
    calc |u v - uhat v| ≤ |u v| + |uhat v| := abs_sub _ _
      _ ≤ 2 * yamabeAngleDelta ε := by linarith [hu v, huhat v]
  refine ⟨hne, hbdd, fun i ↦ ?_⟩
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} :=
    (finite_adj_of_isInfTriangulatedSurface hT i).fintype
  set M := sSup (Set.range fun v : V ↦ |u v - uhat v|)
  have hM_le : ∀ v : V, |u v - uhat v| ≤ M := fun v ↦ le_csSup hbdd ⟨v, rfl⟩
  have hM_nn : 0 ≤ M := (abs_nonneg (u v₀ - uhat v₀)).trans (hM_le v₀)
  let γ : ℝ → V → ℝ := fun s v ↦ s * u v + (1 - s) * uhat v
  have hγ_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, |γ s v| ≤ yamabeAngleDelta ε := by
    intro s hs v
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    calc |s * u v + (1 - s) * uhat v|
        ≤ |s * u v| + |(1 - s) * uhat v| := abs_add_le _ _
      _ = s * |u v| + (1 - s) * |uhat v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg hs1]
      _ ≤ s * yamabeAngleDelta ε + (1 - s) * yamabeAngleDelta ε :=
          add_le_add (mul_le_mul_of_nonneg_left (hu v) hs.1)
            (mul_le_mul_of_nonneg_left (huhat v) hs1)
      _ = yamabeAngleDelta ε := by ring
  have hγ_nondeg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsHyperUniformlyNondegenerate T (hyperConformalScale (γ s) d₀) (7 * ε / 8) :=
    fun s hs ↦ isHyperUniformlyNondegenerate_hyperConformalScale_of_le_delta hd₀ (hγ_le s hs)
  have hγ_coord_deriv : ∀ (v : V) (s : ℝ),
      HasDerivWithinAt (fun r ↦ γ r v) (u v - uhat v) (Set.Icc 0 1) s := fun v s ↦ by
    have h1 := (hasDerivWithinAt_id s (Set.Icc (0 : ℝ) 1)).mul_const (u v)
    have h2 := ((hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) (1 : ℝ)).sub
      (hasDerivWithinAt_id s (Set.Icc (0 : ℝ) 1))).mul_const (uhat v)
    exact (h1.add h2).congr_deriv (by ring)
  let K' : ℝ → ℝ := fun s ↦ ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
    phEdgeConductance T d₀ (γ s) i j.1 *
      (Real.cosh (hyperConformalScale (γ s) d₀ i j.1) * (u i - uhat i) - (u j.1 - uhat j.1))
  have hK_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r ↦ hyperCurvature T d₀ (γ r) i) (K' s) (Set.Icc 0 1) s := by
    intro s hs
    have hph_s := (isHyperUniformlyNondegenerate_iff.mp (hγ_nondeg s hs)).1
    exact hasDerivWithinAt_hyperCurvature_curve hT hd₀.1
      (fun j k htri ↦ isHyperTriAdmissible_of_isPHMetric hd₀.1 hph_s htri)
      (hγ_coord_deriv i s) (fun j _ ↦ hγ_coord_deriv j s)
  have hK'_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖K' s‖ ≤ 3 * (D : ℝ) * Real.cot (7 * ε / 8) * M := by
    intro s hs
    rw [Real.norm_eq_abs]
    have hsplit : K' s =
        (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          phEdgeConductance T d₀ (γ s) i j.1 *
            Real.cosh (hyperConformalScale (γ s) d₀ i j.1)) * (u i - uhat i) -
        ∑ j : {j : V // T.oneSkeleton.Adj i j},
          phEdgeConductance T d₀ (γ s) i j.1 * (u j.1 - uhat j.1) := by
      dsimp only [K']
      simp only [finsum_eq_sum_of_fintype]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hoff_le : |∑ j : {j : V // T.oneSkeleton.Adj i j},
          phEdgeConductance T d₀ (γ s) i j.1 * (u j.1 - uhat j.1)| ≤
        (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, |phEdgeConductance T d₀ (γ s) i j.1|) * M := by
      rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM_le j.1) (abs_nonneg _)
    have hdiag_le : |(∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          phEdgeConductance T d₀ (γ s) i j.1 *
            Real.cosh (hyperConformalScale (γ s) d₀ i j.1)) * (u i - uhat i)| ≤
        |∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          phEdgeConductance T d₀ (γ s) i j.1 *
            Real.cosh (hyperConformalScale (γ s) d₀ i j.1)| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM_le i) (abs_nonneg _)
    have hrow := sum_abs_hyperCurvature_partial_le hT hD hd₀.1 (hγ_nondeg s hs) i
    calc |K' s|
        ≤ |(∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
              phEdgeConductance T d₀ (γ s) i j.1 *
                Real.cosh (hyperConformalScale (γ s) d₀ i j.1)) * (u i - uhat i)| +
            |∑ j : {j : V // T.oneSkeleton.Adj i j},
              phEdgeConductance T d₀ (γ s) i j.1 * (u j.1 - uhat j.1)| := by
          rw [hsplit]; exact abs_sub _ _
      _ ≤ (|∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
              phEdgeConductance T d₀ (γ s) i j.1 *
                Real.cosh (hyperConformalScale (γ s) d₀ i j.1)| +
            ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
              |phEdgeConductance T d₀ (γ s) i j.1|) * M := by
          linarith [hdiag_le, hoff_le]
      _ ≤ (3 * (D : ℝ) * Real.cot (7 * ε / 8)) * M :=
          mul_le_mul_of_nonneg_right hrow hM_nn
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hK_deriv hK'_bound ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hγ0 : γ 0 = uhat := by ext v; simp [γ]
  have hγ1 : γ 1 = u := by ext v; simp [γ]
  simpa only [Real.norm_eq_abs, hγ0, hγ1, sub_zero, abs_one, mul_one] using hmvt

end CurvatureLipschitz

/-! ### 4. Short-Time Uniqueness of the Hyperbolic Combinatorial Yamabe Flow -/

section ShortTimeUniqueness

variable {V : Type*}

private lemma abs_hyperCurvature_le_of_phMetric {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {u : V → ℝ} (hph : IsPHMetric T (hyperConformalScale u d₀)) (i : V) :
    |hyperCurvature T d₀ u i| ≤ (2 + (D : ℝ)) * Real.pi := by
  rw [hyperCurvature_def]
  exact (abs_hyperCombCurvature_le hT hph i).trans
    (mul_le_mul_of_nonneg_right
      (add_le_add_right (Nat.cast_le.mpr (hD i)) 2) Real.pi_pos.le)

private lemma sol_coord_lipschitz_zero {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {T₁ : ℝ} {z : ℝ → V → ℝ}
    (hz : IsHyperYamabeFlowSol T d₀ 0 T₁ z) (i : V) {r t : ℝ}
    (hr : r ∈ Set.Icc 0 T₁) (ht : t ∈ Set.Icc 0 T₁) :
    |z t i - z r i| ≤ (2 + (D : ℝ)) * Real.pi * |t - r| := by
  obtain ⟨hph, hderiv, _⟩ := isHyperYamabeFlowSol_iff.mp hz
  have hmvt := (convex_Icc 0 T₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ hderiv i s hs)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      exact abs_hyperCurvature_le_of_phMetric hT hD (hph s hs) i)
    hr ht
  simpa only [Real.norm_eq_abs] using hmvt

private lemma abs_sol_le_yamabeAngleDelta_of_zero {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {ε T₁ : ℝ} (hT₁_le : T₁ ≤ yamabeShortTime ε D)
    {z : ℝ → V → ℝ} (hz : IsHyperYamabeFlowSol T d₀ 0 T₁ z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) (i : V) :
    |z t i| ≤ yamabeAngleDelta ε := by
  have hz0 : z 0 i = 0 := (isHyperYamabeFlowSol_iff.mp hz).2.2 i
  have hlip := sol_coord_lipschitz_zero hT hD hz i ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rw [hz0, sub_zero, sub_zero, abs_of_nonneg ht.1] at hlip
  have hden_pos : 0 < (2 + (D : ℝ)) * Real.pi := mul_pos (by positivity) Real.pi_pos
  have ht_le : (2 + (D : ℝ)) * Real.pi * t ≤ yamabeAngleDelta ε := by
    have h1 : t ≤ yamabeAngleDelta ε / ((2 + (D : ℝ)) * Real.pi) :=
      ht.2.trans (yamabeShortTime_def ε D ▸ hT₁_le)
    calc (2 + (D : ℝ)) * Real.pi * t
        ≤ (2 + (D : ℝ)) * Real.pi * (yamabeAngleDelta ε / ((2 + (D : ℝ)) * Real.pi)) :=
          mul_le_mul_of_nonneg_left h1 hden_pos.le
      _ = yamabeAngleDelta ε := mul_div_cancel₀ _ hden_pos.ne'
  exact hlip.trans ht_le

/-- Zero-initial-data short-time uniqueness for the hyperbolic combinatorial Yamabe flow: if `d₀`
is `ε`-uniformly nondegenerate on an infinitely triangulated surface `T` with vertex degrees at most
`D`, and `z, zhat` are two solutions of the flow on `[0, T₁]` (`0 < T₁ ≤ yamabeShortTime ε D`) with
zero initial value, then `z t = zhat t` for all `t ∈ [0, T₁]`. -/
theorem eq_of_isHyperYamabeFlowSol_shortTime_zero {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ i : V, vertexDegree T i ≤ D)
    {d₀ : V → V → ℝ} {ε : ℝ} (hd₀ : IsHyperUniformlyNondegenerate T d₀ ε)
    {T₁ : ℝ} (hT₁_pos : 0 < T₁) (hT₁_le : T₁ ≤ yamabeShortTime ε D)
    {z zhat : ℝ → V → ℝ} (hz : IsHyperYamabeFlowSol T d₀ 0 T₁ z)
    (hzhat : IsHyperYamabeFlowSol T d₀ 0 T₁ zhat) :
    ∀ t ∈ Set.Icc 0 T₁, z t = zhat t := by
  obtain ⟨v₀⟩ := hT.nonempty
  obtain ⟨_, hz_deriv, hz_init⟩ := isHyperYamabeFlowSol_iff.mp hz
  obtain ⟨_, hzhat_deriv, hzhat_init⟩ := isHyperYamabeFlowSol_iff.mp hzhat
  have hz_bd : ∀ t ∈ Set.Icc 0 T₁, ∀ i : V, |z t i| ≤ yamabeAngleDelta ε :=
    fun t ht i ↦ abs_sol_le_yamabeAngleDelta_of_zero hT hD hT₁_le hz ht i
  have hzhat_bd : ∀ t ∈ Set.Icc 0 T₁, ∀ i : V, |zhat t i| ≤ yamabeAngleDelta ε :=
    fun t ht i ↦ abs_sol_le_yamabeAngleDelta_of_zero hT hD hT₁_le hzhat ht i
  let wSup : ℝ → ℝ := fun t ↦ sSup (Set.range fun i : V ↦ |z t i - zhat t i|)
  have hw_ne : ∀ t : ℝ, (Set.range fun i : V ↦ |z t i - zhat t i|).Nonempty :=
    fun t ↦ ⟨|z t v₀ - zhat t v₀|, v₀, rfl⟩
  have hw_bdd : ∀ t ∈ Set.Icc 0 T₁,
      BddAbove (Set.range fun i : V ↦ |z t i - zhat t i|) := fun t ht ↦
    (abs_hyperCurvature_sub_le_mul_sup hT hD hd₀ (hz_bd t ht) (hzhat_bd t ht)).2.1
  have hw_nonneg : ∀ t ∈ Set.Icc 0 T₁, 0 ≤ wSup t := fun t ht ↦
    (abs_nonneg (z t v₀ - zhat t v₀)).trans (le_csSup (hw_bdd t ht) ⟨v₀, rfl⟩)
  have hw_lip : ∀ t ∈ Set.Icc 0 T₁, ∀ r ∈ Set.Icc 0 T₁,
      |wSup t - wSup r| ≤ 2 * (2 + (D : ℝ)) * Real.pi * |t - r| := by
    have hpt : ∀ {a b : ℝ}, a ∈ Set.Icc 0 T₁ → b ∈ Set.Icc 0 T₁ →
        wSup a - wSup b ≤ 2 * (2 + (D : ℝ)) * Real.pi * |a - b| := by
      intro a b ha hb
      rw [sub_le_iff_le_add]
      refine csSup_le (hw_ne a) ?_
      rintro _ ⟨i, rfl⟩
      have h1 := sol_coord_lipschitz_zero hT hD hz i hb ha
      have h2 := sol_coord_lipschitz_zero hT hD hzhat i hb ha
      have h3 : |z b i - zhat b i| ≤ wSup b := le_csSup (hw_bdd b hb) ⟨i, rfl⟩
      calc |z a i - zhat a i|
          = |(z b i - zhat b i) + ((z a i - z b i) - (zhat a i - zhat b i))| := by
            congr 1; ring
        _ ≤ |z b i - zhat b i| + |(z a i - z b i) - (zhat a i - zhat b i)| := abs_add_le _ _
        _ ≤ |z b i - zhat b i| + (|z a i - z b i| + |zhat a i - zhat b i|) :=
            add_le_add_right (abs_sub _ _) _
        _ ≤ wSup b + ((2 + (D : ℝ)) * Real.pi * |a - b| + (2 + (D : ℝ)) * Real.pi * |a - b|) :=
            add_le_add h3 (add_le_add h1 h2)
        _ = 2 * (2 + (D : ℝ)) * Real.pi * |a - b| + wSup b := by ring
    intro t ht r hr
    rw [abs_sub_le_iff]
    exact ⟨hpt ht hr, by rw [abs_sub_comm]; exact hpt hr ht⟩
  have hw_cont : ContinuousOn wSup (Set.Icc 0 T₁) := by
    rw [Metric.continuousOn_iff]
    intro r hr δ hδ
    set L := 2 * (2 + (D : ℝ)) * Real.pi + 1
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    refine ⟨δ / L, div_pos hδ hL_pos, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |wSup t - wSup r|
        ≤ 2 * (2 + (D : ℝ)) * Real.pi * |t - r| := hw_lip t ht r hr
      _ ≤ L * |t - r| := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _)
      _ < L * (δ / L) := mul_lt_mul_of_pos_left hdist hL_pos
      _ = δ := mul_div_cancel₀ δ hL_pos.ne'
  set C := 3 * (D : ℝ) * Real.cot (7 * ε / 8)
  have hcot_pos : 0 < Real.cot (7 * ε / 8) :=
    cot_seven_eighths_pos hT
      (isHyperUniformlyNondegenerate_hyperConformalScale_of_le_delta (u := 0) hd₀
        fun _ ↦ by simp [(yamabeAngleDelta_pos ε).le])
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hw_gronwall_hyp : ∀ t ∈ Set.Icc 0 T₁,
      wSup t ≤ C * ∫ τ in (0 : ℝ)..t, wSup τ := by
    intro t ht
    refine csSup_le (hw_ne t) ?_
    rintro _ ⟨i, rfl⟩
    let F : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, wSup τ
    let w : ℝ → ℝ := fun s ↦ z s i - zhat s i
    let w' : ℝ → ℝ := fun s ↦ -(hyperCurvature T d₀ (z s) i - hyperCurvature T d₀ (zhat s) i)
    have hF_deriv : ∀ s ∈ Set.Icc 0 T₁, HasDerivWithinAt F (wSup s) (Set.Icc 0 T₁) s := by
      intro s hs
      let _ : Fact (s ∈ Set.Icc 0 T₁) := ⟨hs⟩
      exact integral_hasDerivWithinAt_right
        ((hw_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
        (hw_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
        (hw_cont.continuousWithinAt hs)
    have hw_deriv : ∀ s ∈ Set.Icc 0 T₁, HasDerivWithinAt w (w' s) (Set.Icc 0 T₁) s := fun s hs ↦
      ((hz_deriv i s hs).sub (hzhat_deriv i s hs)).congr_deriv (by dsimp only [w']; ring)
    have hK_lip : ∀ s ∈ Set.Icc 0 T₁, |w' s| ≤ C * wSup s := fun s hs ↦ by
      dsimp only [w']
      rw [abs_neg]
      exact (abs_hyperCurvature_sub_le_mul_sup hT hD hd₀ (hz_bd s hs) (hzhat_bd s hs)).2.2 i
    have hupper : w t ≤ C * F t := by
      let g₁ : ℝ → ℝ := fun s ↦ w s - C * F s
      have hg₁_deriv : ∀ s ∈ Set.Icc 0 T₁,
          HasDerivWithinAt g₁ (w' s - C * wSup s) (Set.Icc 0 T₁) s :=
        fun s hs ↦ (hw_deriv s hs).sub ((hF_deriv s hs).const_mul C)
      have hg₁_anti : AntitoneOn g₁ (Set.Icc 0 T₁) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T₁)
          (fun s hs ↦ (hg₁_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hg₁_deriv s (interior_subset hs)).mono interior_subset)
          (fun s hs ↦ sub_nonpos.mpr ((le_abs_self _).trans (hK_lip s (interior_subset hs))))
      have hg₁0 : g₁ 0 = 0 := by simp [g₁, w, F, hz_init i, hzhat_init i]
      linarith [hg₁0 ▸ hg₁_anti ⟨le_rfl, hT₁_pos.le⟩ ht ht.1]
    have hlower : -w t ≤ C * F t := by
      let g₂ : ℝ → ℝ := fun s ↦ -w s - C * F s
      have hg₂_deriv : ∀ s ∈ Set.Icc 0 T₁,
          HasDerivWithinAt g₂ (-w' s - C * wSup s) (Set.Icc 0 T₁) s :=
        fun s hs ↦ (hw_deriv s hs).neg.sub ((hF_deriv s hs).const_mul C)
      have hg₂_anti : AntitoneOn g₂ (Set.Icc 0 T₁) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T₁)
          (fun s hs ↦ (hg₂_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hg₂_deriv s (interior_subset hs)).mono interior_subset)
          (fun s hs ↦ sub_nonpos.mpr ((neg_le_abs _).trans (hK_lip s (interior_subset hs))))
      have hg₂0 : g₂ 0 = 0 := by simp [g₂, w, F, hz_init i, hzhat_init i]
      linarith [hg₂0 ▸ hg₂_anti ⟨le_rfl, hT₁_pos.le⟩ ht ht.1]
    exact abs_le.mpr ⟨by linarith, hupper⟩
  have hw_zero := eq_zero_of_le_mul_integral_Icc hT₁_pos.le hC_nn hw_cont hw_nonneg hw_gronwall_hyp
  intro t ht
  ext i
  have hi_le : |z t i - zhat t i| ≤ 0 :=
    hw_zero t ht ▸ le_csSup (hw_bdd t ht) ⟨i, rfl⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi_le)

/-- Short-time uniqueness of solutions to the hyperbolic combinatorial Yamabe flow: let `T` be an
infinitely triangulated surface without boundary with vertex degrees bounded by `D`, `d₀` be an
edge-length assignment on `T`, and `u0 : V → ℝ` be an initial discrete conformal factor whose
scaled metric `hyperConformalScale u0 d₀` is `ε`-uniformly nondegenerate on `T`. If
`0 < T₁ ≤ yamabeShortTime ε D` and `u, uhat` are two solutions of the hyperbolic combinatorial
Yamabe flow on `[0, T₁]` with initial value `u0`, then `u t = uhat t` for all `t ∈ [0, T₁]`. -/
theorem eq_of_isHyperYamabeFlowSol_shortTime {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ i : V, vertexDegree T i ≤ D)
    {d₀ : V → V → ℝ} {u0 : V → ℝ} {ε : ℝ}
    (hu0 : IsHyperUniformlyNondegenerate T (hyperConformalScale u0 d₀) ε)
    {T₁ : ℝ} (hT₁_pos : 0 < T₁) (hT₁_le : T₁ ≤ yamabeShortTime ε D)
    {u uhat : ℝ → V → ℝ} (hu : IsHyperYamabeFlowSol T d₀ u0 T₁ u)
    (huhat : IsHyperYamabeFlowSol T d₀ u0 T₁ uhat) :
    ∀ t ∈ Set.Icc 0 T₁, u t = uhat t := by
  have hz : IsHyperYamabeFlowSol T (hyperConformalScale u0 d₀) 0 T₁ (fun t i ↦ u t i - u0 i) :=
    isHyperYamabeFlowSol_sub_iff.mp hu
  have hzhat : IsHyperYamabeFlowSol T (hyperConformalScale u0 d₀) 0 T₁
      (fun t i ↦ uhat t i - u0 i) :=
    isHyperYamabeFlowSol_sub_iff.mp huhat
  have heq := eq_of_isHyperYamabeFlowSol_shortTime_zero hT hD hu0 hT₁_pos hT₁_le hz hzhat
  intro t ht
  ext i
  have hti : u t i - u0 i = uhat t i - u0 i := congrFun (heq t ht) i
  linarith

/-- `Set.EqOn` formulation of short-time uniqueness for the hyperbolic combinatorial Yamabe flow:
if `T` is an infinitely triangulated surface without boundary with vertex degrees bounded by `D`,
`hyperConformalScale u0 d₀` is `ε`-uniformly nondegenerate on `T`, and
`0 < T₁ ≤ yamabeShortTime ε D`, then any two solutions `u, uhat` of the flow on `[0, T₁]` with
initial value `u0` satisfy `Set.EqOn u uhat (Set.Icc 0 T₁)`. -/
theorem eqOn_Icc_of_isHyperYamabeFlowSol_shortTime {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ i : V, vertexDegree T i ≤ D)
    {d₀ : V → V → ℝ} {u0 : V → ℝ} {ε : ℝ}
    (hu0 : IsHyperUniformlyNondegenerate T (hyperConformalScale u0 d₀) ε)
    {T₁ : ℝ} (hT₁_pos : 0 < T₁) (hT₁_le : T₁ ≤ yamabeShortTime ε D)
    {u uhat : ℝ → V → ℝ} (hu : IsHyperYamabeFlowSol T d₀ u0 T₁ u)
    (huhat : IsHyperYamabeFlowSol T d₀ u0 T₁ uhat) :
    Set.EqOn u uhat (Set.Icc 0 T₁) :=
  fun t ht ↦ eq_of_isHyperYamabeFlowSol_shortTime hT hD hu0 hT₁_pos hT₁_le hu huhat t ht

end ShortTimeUniqueness

end DiscreteConformal
