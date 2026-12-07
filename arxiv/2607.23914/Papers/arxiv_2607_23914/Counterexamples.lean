module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Papers.arxiv_2607_23914.FiltrationAndProb
public import Papers.arxiv_2607_23914.ComponentIndependence
public import Papers.arxiv_2607_23914.SphereInitLimit

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.ChiSquared.Support
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Genuine-Carrier Counterexamples for Compiled Statement Discrepancies

Counterexamples on the canonical Johnstone spiked streaming probability space
`(StreamingSpace d, streamingMeasure θ v₀)` for Apratim Dey, *The Phase Transition in Online PCA
Depends on $n/d\log(d)$, not $n/d$* (`arXiv:2607.23914v2`).

## Main declarations

* `stdUnitTwo`, `stdUnitTwo_def`, `norm_stdUnitTwo`: canonical unit spike vector
  $e_0 = (1, 0) \in \mathbb{R}^2$.
* `exists_pos_lower_bound_integral_abs_cube`: for every $d \ge 2$, $\theta \in \mathbb{R}$,
  $\delta > 0$, and unit vector $v_0 \in \mathbb{R}^d$, there exists $c > 0$ independent of $k$
  such that $c \le \mathbb{E}[|\rho_k|^3]$ for all $k \ge 1$.
* `counterexample_uniform_bounds_rho_neg_alpha`: refutation of the unrestricted exponential bound
  $\mathbb{E}[|\rho_k|^3] \le C e^{3\alpha k/d} / d^{3/2}$ whenever $\alpha < 0$ and $\delta > 0$.
* `counterexample_uniform_bounds_rho_d2_theta1_delta3`: concrete specialization at $d = 2$,
  $\theta = 1$, $\delta = 3$ ($\alpha = -3/2 < 0$).
* `counterexample_BAGJ_unfolded_missing_weight`: refutation of the unweighted unfolded spherical
  Oja recursion at $n = 2$, $d = 2$, $\theta = 2$, $\delta = 6$ ($\alpha = 6 > 0$, $\beta = 96$)
  for any integrable martingale difference $M$ and remainder $R$ satisfying the one-step recursion.
* `exists_counterexample_BAGJ_unfolded_missing_weight`: non-vacuity witness constructing the
  spherical martingale difference and exact remainder satisfying all standing assumptions and
  violating the unweighted unfolded identity.

## Source correspondence

* `sections/proofs.tex` (`lemma:uniform_bounds_rho`, `lemma:BAGJ_recursion`,
  `eqn:BAGJ_rho_recursion`, `eqn:BAGJ_rho_recursion_unfolded`).

## Formalization Notes

Documents two statement discrepancies in `arXiv:2607.23914v2`:
1. In `sections/proofs.tex` (`lemma:uniform_bounds_rho`), the bound
   $\mathbb{E}[|\rho_k|^3] \le C e^{3\alpha k/d} / d^{3/2}$ fails when $\alpha < 0$ because
   persistent Gaussian step noise keeps $\inf_{k \ge 1} \mathbb{E}[|\rho_k|^3] > 0$ while
   $e^{3\alpha k/d} \to 0$ as $k \to \infty$.
2. In `sections/proofs.tex` (`eqn:BAGJ_rho_recursion_unfolded`), the remainder sum omits the
   geometric weights $c_d^{n-k}$, causing the $n = 2$ identity to fail with positive probability
   even when $\alpha > 0$.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2607_23914

/-! ### Canonical Unit Vector in $\mathbb{R}^2$ and Support Positivity Helpers -/

/-- The first standard basis unit vector $e_0 = (1, 0) \in \mathbb{R}^2$. -/
noncomputable def stdUnitTwo : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

theorem stdUnitTwo_def : stdUnitTwo = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- The vector `stdUnitTwo` has Euclidean norm $1$. -/
theorem norm_stdUnitTwo : ‖stdUnitTwo‖ = 1 := by
  rw [stdUnitTwo_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- Every non-degenerate closed interval has strictly positive measure under a centered
non-degenerate Gaussian law. -/
private lemma gaussianReal_Icc_pos {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 v (Set.Icc a b) := by
  have hmem : (a + b) / 2 ∈ (gaussianReal 0 v).support := by
    rw [support_gaussianReal 0 v]
    simp [hv]
  have hopen : Set.Ioo a b ∈ 𝓝 ((a + b) / 2) :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hpos : 0 < gaussianReal 0 v (Set.Ioo a b) :=
    (Measure.mem_support_iff_forall ((a + b) / 2)).mp hmem (Set.Ioo a b) hopen
  exact lt_of_lt_of_le hpos (measure_mono Set.Ioo_subset_Icc_self)

/-- For every $d \ge 2$, the interval $(-\infty, d]$ has strictly positive measure under
$\chi^2_{d-2}$. -/
private lemma chiSquared_Iic_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < chiSquaredMeasure ((d : ℝ) - 2) (Set.Iic (d : ℝ)) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hmem : (0 : ℝ) ∈ (chiSquaredMeasure ((d : ℝ) - 2)).support := by
    rw [support_chiSquaredMeasure ((d : ℝ) - 2)]
    split_ifs with h0 hpos
    · exact Set.mem_singleton 0
    · exact Set.mem_Ici.mpr le_rfl
    · exact h0 (le_antisymm (not_lt.mp hpos) (by linarith))
  have hopen : Set.Iio (d : ℝ) ∈ 𝓝 (0 : ℝ) :=
    isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by linarith))
  have hpos : 0 < chiSquaredMeasure ((d : ℝ) - 2) (Set.Iio (d : ℝ)) :=
    (Measure.mem_support_iff_forall (0 : ℝ)).mp hmem (Set.Iio (d : ℝ)) hopen
  exact lt_of_lt_of_le hpos (measure_mono Set.Iio_subset_Iic_self)

/-- Every box $[a, b] \times [a, b] \times (-\infty, d]$ with $a < b$ has strictly positive
`ℝ`-valued probability under `orthoComponentLaw d θ`. -/
private lemma orthoComponentLaw_box_real_pos {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) {a b : ℝ}
    (hab : a < b) :
    0 < (orthoComponentLaw d θ).real (Set.Icc a b ×ˢ (Set.Icc a b ×ˢ Set.Iic (d : ℝ))) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have _ : IsProbabilityMeasure (chiSquaredMeasure ((d : ℝ) - 2)) :=
    isProbabilityMeasure_chiSquaredMeasure (by linarith)
  have _ : IsProbabilityMeasure (orthoComponentLaw d θ) := by
    rw [orthoComponentLaw_def]
    infer_instance
  have hv_ne : spikeVar θ ≠ 0 := by
    intro h0
    have hcoe : ((spikeVar θ : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [coe_spikeVar] at hcoe
    nlinarith [sq_nonneg θ]
  have hpos : 0 < orthoComponentLaw d θ (Set.Icc a b ×ˢ (Set.Icc a b ×ˢ Set.Iic (d : ℝ))) := by
    rw [orthoComponentLaw_def, Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (gaussianReal_Icc_pos hv_ne hab).ne'
      (ENNReal.mul_pos (gaussianReal_Icc_pos one_ne_zero hab).ne'
        (chiSquared_Iic_pos hd).ne').ne'
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-! ### Counterexample 1: Unrestricted `lemma:uniform_bounds_rho` Fails When $\alpha < 0$ -/

/-- Deterministic one-step lower bound on $|\rho_{m+1}|$: on either the small-overlap box
$(A, C, D^2) \in [1, 2]^2 \times (-\infty, d]$ or the large-overlap box
$(A, C, D^2) \in [-\varepsilon_1, \varepsilon_1]^2 \times (-\infty, d]$, the next overlap satisfies
$|\rho_{m+1}| \ge (3\varepsilon_0 / 4) / M_1$. -/
private lemma deterministic_ojaOverlap_succ_lower {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (vInit : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    let ε₀ : ℝ := min (1 / 4) (δ / (8 * (d : ℝ)))
    let ε₁ : ℝ := min (1 / 2) (Real.sqrt (ε₀ * (d : ℝ) / (8 * δ)))
    let M₁ : ℝ := Real.sqrt (1 + 32 * (δ / (d : ℝ)) + 16 * (δ / (d : ℝ)) ^ 2 * (8 + (d : ℝ)))
    let u := ojaIterate δ vInit X m
    let r := ojaOverlap δ v₀ vInit X m
    let e := orthoUnitVec hd v₀ u
    let A := ⟪X m, v₀⟫
    let C := ⟪X m, e⟫
    let Dsq := ‖projOrtho v₀ e (X m)‖ ^ 2
    ((|r| ≤ ε₀ ∧ A ∈ Set.Icc (1 : ℝ) 2 ∧ C ∈ Set.Icc (1 : ℝ) 2 ∧ Dsq ≤ (d : ℝ)) ∨
      (ε₀ < |r| ∧ A ∈ Set.Icc (-ε₁) ε₁ ∧ C ∈ Set.Icc (-ε₁) ε₁ ∧ Dsq ≤ (d : ℝ))) →
      (3 * ε₀ / 4) / M₁ ≤ |ojaOverlap δ v₀ vInit X (m + 1)| := by
  intro ε₀ ε₁ M₁ u r e A C Dsq hcase
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hδd_pos : 0 < δ / (d : ℝ) := div_pos hδ hd_pos
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hε₀_le1 : ε₀ ≤ 1 / 4 := min_le_left _ _
  have hε₀_le2 : ε₀ ≤ δ / (8 * (d : ℝ)) := min_le_right _ _
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hε₁_le1 : ε₁ ≤ 1 / 2 := min_le_left _ _
  have hε₁_sq : ε₁ ^ 2 ≤ ε₀ * (d : ℝ) / (8 * δ) := by
    calc ε₁ ^ 2 ≤ Real.sqrt (ε₀ * (d : ℝ) / (8 * δ)) ^ 2 :=
          pow_le_pow_left₀ hε₁_pos.le (min_le_right _ _) 2
      _ = ε₀ * (d : ℝ) / (8 * δ) := Real.sq_sqrt (by positivity)
  have hr_le1 : |r| ≤ 1 := abs_ojaOverlap_le_one δ hv₀ vInit X m
  have hsqrt_le1 : Real.sqrt (1 - r ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith only [sq_nonneg r])
  set B : ℝ := ⟪X m, (u : EuclideanSpace ℝ (Fin d))⟫
  have hB_eq : B = r * A + Real.sqrt (1 - r ^ 2) * C := by
    simpa only [B, r, ojaOverlap_def, A, C, e, u] using inner_sphere_decomp hd hv₀ u (X m)
  have hB_abs : |B| ≤ |A| + |C| := by
    rw [hB_eq]
    calc |r * A + Real.sqrt (1 - r ^ 2) * C|
        ≤ |r * A| + |Real.sqrt (1 - r ^ 2) * C| := abs_add_le _ _
      _ = |r| * |A| + Real.sqrt (1 - r ^ 2) * |C| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * |A| + 1 * |C| := by gcongr
      _ = |A| + |C| := by ring
  have hnorm_sq : ‖X m‖ ^ 2 = A ^ 2 + C ^ 2 + Dsq := by
    simpa only [A, C, Dsq] using
      norm_sq_decomp_ortho hv₀ (norm_orthoUnitVec hd v₀ u)
        (inner_orthoUnitVec_eq_zero hd hv₀ u) (X m)
  have hA_le2 : |A| ≤ 2 := by
    rcases hcase with ⟨_, hA, _, _⟩ | ⟨_, hA, _, _⟩
    · exact abs_le.mpr ⟨by linarith only [hA.1], hA.2⟩
    · exact abs_le.mpr ⟨by linarith only [hA.1, hε₁_le1], by linarith only [hA.2, hε₁_le1]⟩
  have hC_le2 : |C| ≤ 2 := by
    rcases hcase with ⟨_, _, hC, _⟩ | ⟨_, _, hC, _⟩
    · exact abs_le.mpr ⟨by linarith only [hC.1], hC.2⟩
    · exact abs_le.mpr ⟨by linarith only [hC.1, hε₁_le1], by linarith only [hC.2, hε₁_le1]⟩
  have hD_le : Dsq ≤ (d : ℝ) := by
    rcases hcase with ⟨_, _, _, hD⟩ | ⟨_, _, _, hD⟩ <;> exact hD
  have hB_sq : B ^ 2 ≤ 16 := by
    have hB4 : |B| ≤ 4 := by linarith only [hB_abs, hA_le2, hC_le2]
    nlinarith only [hB4, sq_abs B, abs_nonneg B]
  have hX_sq : ‖X m‖ ^ 2 ≤ 8 + (d : ℝ) := by
    have hA2 : A ^ 2 ≤ 4 := by nlinarith only [hA_le2, sq_abs A, abs_nonneg A]
    have hC2 : C ^ 2 ≤ 4 := by nlinarith only [hC_le2, sq_abs C, abs_nonneg C]
    linarith only [hnorm_sq, hA2, hC2, hD_le]
  set denomSq : ℝ :=
    1 + 2 * (δ / (d : ℝ)) * B ^ 2 + (δ / (d : ℝ)) ^ 2 * B ^ 2 * ‖X m‖ ^ 2
  have hdenomSq_pos : 0 < denomSq := by
    have h1 : 0 ≤ 2 * (δ / (d : ℝ)) * B ^ 2 := by positivity
    have h2 : 0 ≤ (δ / (d : ℝ)) ^ 2 * B ^ 2 * ‖X m‖ ^ 2 := by positivity
    linarith only [h1, h2]
  have hdenomSq_le : denomSq ≤
      1 + 32 * (δ / (d : ℝ)) + 16 * (δ / (d : ℝ)) ^ 2 * (8 + (d : ℝ)) := by
    have h1 : 2 * (δ / (d : ℝ)) * B ^ 2 ≤ 32 * (δ / (d : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hB_sq (show 0 ≤ 2 * (δ / (d : ℝ)) by positivity)
      linarith only [this]
    have h2 : B ^ 2 * ‖X m‖ ^ 2 ≤ 16 * (8 + (d : ℝ)) :=
      mul_le_mul hB_sq hX_sq (sq_nonneg _) (by norm_num)
    have h3 : (δ / (d : ℝ)) ^ 2 * B ^ 2 * ‖X m‖ ^ 2 ≤
        16 * (δ / (d : ℝ)) ^ 2 * (8 + (d : ℝ)) := by
      calc (δ / (d : ℝ)) ^ 2 * B ^ 2 * ‖X m‖ ^ 2
          = (δ / (d : ℝ)) ^ 2 * (B ^ 2 * ‖X m‖ ^ 2) := by ring
        _ ≤ (δ / (d : ℝ)) ^ 2 * (16 * (8 + (d : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = 16 * (δ / (d : ℝ)) ^ 2 * (8 + (d : ℝ)) := by ring
    linarith only [h1, h3]
  have hdenom_pos : 0 < Real.sqrt denomSq := Real.sqrt_pos.mpr hdenomSq_pos
  have hdenom_le : Real.sqrt denomSq ≤ M₁ := Real.sqrt_le_sqrt hdenomSq_le
  have hnum : 3 * ε₀ / 4 ≤ |r + (δ / (d : ℝ)) * A * B| := by
    rcases hcase with ⟨hr, hA, hC, _⟩ | ⟨hr, hA, hC, _⟩
    · have hr_lo : -ε₀ ≤ r := (abs_le.mp hr).1
      have hr_sq : r ^ 2 ≤ 1 / 16 := by nlinarith only [hr, hε₀_le1, sq_abs r, abs_nonneg r]
      have hsqrt_lo : (3 / 4 : ℝ) ≤ Real.sqrt (1 - r ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith only [hr_sq])
      have hB_lo : (1 / 4 : ℝ) ≤ B := by
        rw [hB_eq]
        have hrA : -(1 / 2 : ℝ) ≤ r * A := by nlinarith only [hr_lo, hε₀_le1, hA.1, hA.2]
        have hsC : (3 / 4 : ℝ) ≤ Real.sqrt (1 - r ^ 2) * C := by nlinarith only [hsqrt_lo, hC.1]
        linarith only [hrA, hsC]
      have hAB_lo : (1 / 4 : ℝ) ≤ A * B := by nlinarith only [hA.1, hB_lo]
      have hstep : δ / (4 * (d : ℝ)) ≤ (δ / (d : ℝ)) * A * B := by
        calc δ / (4 * (d : ℝ)) = (δ / (d : ℝ)) * (1 / 4) := by ring
          _ ≤ (δ / (d : ℝ)) * (A * B) := mul_le_mul_of_nonneg_left hAB_lo hδd_pos.le
          _ = (δ / (d : ℝ)) * A * B := by ring
      have h8 : δ / (8 * (d : ℝ)) + δ / (8 * (d : ℝ)) = δ / (4 * (d : ℝ)) := by ring
      have hnum_lo : δ / (8 * (d : ℝ)) ≤ r + (δ / (d : ℝ)) * A * B := by
        linarith only [hr_lo, hε₀_le2, hstep, h8]
      have hnonneg : 0 ≤ r + (δ / (d : ℝ)) * A * B := by
        linarith only [hnum_lo, hε₀_pos, hε₀_le2]
      rw [abs_of_nonneg hnonneg]
      linarith only [hnum_lo, hε₀_le2, hε₀_pos]
    · have hA_abs : |A| ≤ ε₁ := abs_le.mpr hA
      have hC_abs : |C| ≤ ε₁ := abs_le.mpr hC
      have hB_le : |B| ≤ 2 * ε₁ := by linarith only [hB_abs, hA_abs, hC_abs]
      have hpert : |(δ / (d : ℝ)) * A * B| ≤ ε₀ / 4 := by
        calc |(δ / (d : ℝ)) * A * B|
            = (δ / (d : ℝ)) * |A| * |B| := by
              rw [abs_mul, abs_mul, abs_of_pos hδd_pos]
          _ ≤ (δ / (d : ℝ)) * ε₁ * (2 * ε₁) := by gcongr
          _ = (2 * δ / (d : ℝ)) * ε₁ ^ 2 := by ring
          _ ≤ (2 * δ / (d : ℝ)) * (ε₀ * (d : ℝ) / (8 * δ)) :=
              mul_le_mul_of_nonneg_left hε₁_sq (by positivity)
          _ = ε₀ / 4 := by field_simp [hd_pos.ne', hδ.ne']; ring
      have htri : |r| - |(δ / (d : ℝ)) * A * B| ≤ |r + (δ / (d : ℝ)) * A * B| := by
        have h := abs_add_le (r + (δ / (d : ℝ)) * A * B) (-((δ / (d : ℝ)) * A * B))
        rw [add_neg_cancel_right, abs_neg] at h
        linarith only [h]
      linarith only [hr, hpert, htri]
  rw [ojaOverlap_succ hδ.le v₀ vInit X m, abs_div, abs_of_pos hdenom_pos]
  calc (3 * ε₀ / 4) / M₁
      ≤ |r + (δ / (d : ℝ)) * A * B| / M₁ :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
    _ ≤ |r + (δ / (d : ℝ)) * A * B| / Real.sqrt denomSq :=
        div_le_div_of_nonneg_left (abs_nonneg _) hdenom_pos hdenom_le

/-- Uniform-in-$k$ positive lower bound on $\mathbb{E}[|\rho_k|^3]$: on the canonical streaming
space for any $d \ge 2$, $\theta \in \mathbb{R}$, $\delta > 0$, and unit spike $v_0$, there
exists $c > 0$ independent of $k$ such that $c \le \mathbb{E}[|\rho_k|^3]$ for all $k \ge 1$. -/
theorem exists_pos_lower_bound_integral_abs_cube {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1) :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      c ≤ ∫ ω, |ojaOverlap δ v₀ ω.1 ω.2 k| ^ 3 ∂streamingMeasure θ v₀ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let P : Measure (StreamingSpace d) := streamingMeasure θ v₀
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_streamingMeasure hd θ v₀
  let ε₀ : ℝ := min (1 / 4) (δ / (8 * (d : ℝ)))
  let ε₁ : ℝ := min (1 / 2) (Real.sqrt (ε₀ * (d : ℝ) / (8 * δ)))
  let M₁ : ℝ := Real.sqrt (1 + 32 * (δ / (d : ℝ)) + 16 * (δ / (d : ℝ)) ^ 2 * (8 + (d : ℝ)))
  let η : ℝ := (3 * ε₀ / 4) / M₁
  let S₁ : Set (ℝ × ℝ × ℝ) := Set.Icc (1 : ℝ) 2 ×ˢ (Set.Icc (1 : ℝ) 2 ×ˢ Set.Iic (d : ℝ))
  let S₂ : Set (ℝ × ℝ × ℝ) := Set.Icc (-ε₁) ε₁ ×ˢ (Set.Icc (-ε₁) ε₁ ×ˢ Set.Iic (d : ℝ))
  let p : ℝ := min ((orthoComponentLaw d θ).real S₁) ((orthoComponentLaw d θ).real S₂)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hM₁_pos : 0 < M₁ := Real.sqrt_pos.mpr (by positivity)
  have hη_pos : 0 < η := div_pos (by linarith) hM₁_pos
  have hp_pos : 0 < p :=
    lt_min (orthoComponentLaw_box_real_pos hd θ (by norm_num))
      (orthoComponentLaw_box_real_pos hd θ (by linarith))
  refine ⟨η ^ 3 * p, mul_pos (pow_pos hη_pos 3) hp_pos, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hX_meas : ∀ j : ℕ, Measurable (fun ω : StreamingSpace d ↦ ω.2 j) :=
    fun j ↦ (measurable_pi_apply j).comp measurable_snd
  let ℱ := streamingFiltration (d := d) Prod.fst (fun j (ω : StreamingSpace d) ↦ ω.2 j)
    measurable_fst hX_meas
  let u : StreamingSpace d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun ω ↦ ojaIterate δ ω.1 ω.2 m
  let r : StreamingSpace d → ℝ := fun ω ↦ ojaOverlap δ v₀ ω.1 ω.2 m
  let T : StreamingSpace d → ℝ × ℝ × ℝ :=
    fun ω ↦ (⟪ω.2 m, v₀⟫, ⟪ω.2 m, orthoUnitVec hd v₀ (u ω)⟫,
      ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (ω.2 m)‖ ^ 2)
  have hu_F : Measurable[ℱ m] u :=
    measurable_ojaIterate_streamingFiltration δ Prod.fst (fun j (ω : StreamingSpace d) ↦ ω.2 j)
      measurable_fst hX_meas m
  have hinner_meas : Measurable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(x : EuclideanSpace ℝ (Fin d)), v₀⟫) :=
    continuous_inner.measurable.comp (continuous_subtype_val.measurable.prodMk measurable_const)
  have hr_F : Measurable[ℱ m] r := by
    have hreq : r = (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪(x : EuclideanSpace ℝ (Fin d)), v₀⟫) ∘ u := funext fun ω ↦ ojaOverlap_def δ v₀ ω.1 ω.2 m
    rw [hreq]
    exact hinner_meas.comp hu_F
  have hr_meas : Measurable r := hr_F.mono (ℱ.le m) le_rfl
  have hT_law : HasLaw T (orthoComponentLaw d θ) P :=
    (lemma_Xk_components_indep_joint hd θ hv₀ measurable_fst hX_meas
      (iIndepFun_sample_streamingMeasure hd θ v₀) (indepFun_init_samples_streamingMeasure hd θ v₀)
      (hasLaw_sample_streamingMeasure hd θ v₀ m) hu_F).2
  have hrT_indep : IndepFun r T P :=
    indepFun_past_triple hd θ hv₀ measurable_fst hX_meas
      (iIndepFun_sample_streamingMeasure hd θ v₀) (indepFun_init_samples_streamingMeasure hd θ v₀)
      (hasLaw_sample_streamingMeasure hd θ v₀ m) hu_F hr_F
  have hS₁_meas : MeasurableSet S₁ :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Iic)
  have hS₂_meas : MeasurableSet S₂ :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Iic)
  have hT_meas : Measurable T := by
    have he_meas := (measurable_orthoUnitVec hd v₀).comp (hu_F.mono (ℱ.le m) le_rfl)
    have hA_meas : Measurable (fun ω : StreamingSpace d ↦ ⟪ω.2 m, v₀⟫) :=
      continuous_inner.measurable.comp ((hX_meas m).prodMk measurable_const)
    have hC_meas : Measurable (fun ω : StreamingSpace d ↦ ⟪ω.2 m, orthoUnitVec hd v₀ (u ω)⟫) :=
      continuous_inner.measurable.comp ((hX_meas m).prodMk he_meas)
    have hP_meas : Measurable (fun ω ↦ projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (ω.2 m)) := by
      have hEq : (fun ω ↦ projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (ω.2 m)) =
          fun ω ↦ ω.2 m - ⟪ω.2 m, v₀⟫ • v₀ -
            ⟪ω.2 m, orthoUnitVec hd v₀ (u ω)⟫ • orthoUnitVec hd v₀ (u ω) :=
        funext fun ω ↦ projOrtho_def v₀ (orthoUnitVec hd v₀ (u ω)) (ω.2 m)
      rw [hEq]
      exact ((hX_meas m).sub (hA_meas.smul measurable_const)).sub (hC_meas.smul he_meas)
    exact hA_meas.prodMk (hC_meas.prodMk ((measurable_norm.comp hP_meas).pow_const 2))
  let A₁ : Set ℝ := Set.Icc (-ε₀) ε₀
  have hA₁_meas : MeasurableSet A₁ := measurableSet_Icc
  let R₁ := r ⁻¹' A₁
  let R₂ := r ⁻¹' A₁ᶜ
  let E₁ := R₁ ∩ T ⁻¹' S₁
  let E₂ := R₂ ∩ T ⁻¹' S₂
  have hE₁_meas : MeasurableSet E₁ := (hr_meas hA₁_meas).inter (hT_meas hS₁_meas)
  have hE₂_meas : MeasurableSet E₂ := (hr_meas hA₁_meas.compl).inter (hT_meas hS₂_meas)
  have hdisj_R : Disjoint R₁ R₂ := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2 h1
  have hdisj_E : Disjoint E₁ E₂ := hdisj_R.mono Set.inter_subset_left Set.inter_subset_left
  have hPE₁ : P.real E₁ = P.real R₁ * (orthoComponentLaw d θ).real S₁ := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      hrT_indep.measure_inter_preimage_eq_mul A₁ S₁ hA₁_meas hS₁_meas,
      ← Measure.map_apply hT_meas hS₁_meas, hT_law.map_eq, ENNReal.toReal_mul]
  have hPE₂ : P.real E₂ = P.real R₂ * (orthoComponentLaw d θ).real S₂ := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      hrT_indep.measure_inter_preimage_eq_mul A₁ᶜ S₂ hA₁_meas.compl hS₂_meas,
      ← Measure.map_apply hT_meas hS₂_meas, hT_law.map_eq, ENNReal.toReal_mul]
  have hPR_sum : P.real R₁ + P.real R₂ = 1 := by
    rw [← measureReal_union hdisj_R (hr_meas hA₁_meas.compl)]
    have huniv : R₁ ∪ R₂ = Set.univ := by ext ω; simp [R₁, R₂]
    rw [huniv, probReal_univ]
  have hPE_union : p ≤ P.real (E₁ ∪ E₂) := by
    rw [measureReal_union hdisj_E hE₂_meas, hPE₁, hPE₂]
    have h1 : P.real R₁ * p ≤ P.real R₁ * (orthoComponentLaw d θ).real S₁ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) measureReal_nonneg
    have h2 : P.real R₂ * p ≤ P.real R₂ * (orthoComponentLaw d θ).real S₂ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) measureReal_nonneg
    have hsum : p = P.real R₁ * p + P.real R₂ * p := by rw [← add_mul, hPR_sum, one_mul]
    linarith only [hsum, h1, h2]
  let f : StreamingSpace d → ℝ := fun ω ↦ |ojaOverlap δ v₀ ω.1 ω.2 (m + 1)| ^ 3
  have hf_meas : Measurable f := by
    have hu_succ := (measurable_ojaIterate_streamingFiltration δ Prod.fst
      (fun j (ω : StreamingSpace d) ↦ ω.2 j) measurable_fst hX_meas (m + 1)).mono
      (ℱ.le (m + 1)) le_rfl
    have hfeq : f = fun ω ↦ |((fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪(x : EuclideanSpace ℝ (Fin d)), v₀⟫) ∘
        fun ω : StreamingSpace d ↦ ojaIterate δ ω.1 ω.2 (m + 1)) ω| ^ 3 :=
      funext fun ω ↦ by simp only [f, Function.comp_apply, ojaOverlap_def]
    rw [hfeq]
    exact (continuous_abs.measurable.comp (hinner_meas.comp hu_succ)).pow_const 3
  have hf_int : Integrable f P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    have hle := abs_ojaOverlap_le_one δ hv₀ ω.1 ω.2 (m + 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hle 3
  have hpoint : ∀ ω ∈ E₁ ∪ E₂, η ^ 3 ≤ f ω := by
    intro ω hω
    refine pow_le_pow_left₀ hη_pos.le (deterministic_ojaOverlap_succ_lower hd hδ hv₀ ω.1 ω.2 m ?_) 3
    rcases hω with ⟨hR, hS⟩ | ⟨hR, hS⟩
    · exact Or.inl ⟨abs_le.mpr hR, hS.1, hS.2.1, hS.2.2⟩
    · exact Or.inr ⟨lt_of_not_ge fun hle ↦ hR (abs_le.mp hle), hS.1, hS.2.1, hS.2.2⟩
  calc η ^ 3 * p
      ≤ η ^ 3 * P.real (E₁ ∪ E₂) := mul_le_mul_of_nonneg_left hPE_union (pow_nonneg hη_pos.le 3)
    _ = ∫ _ in E₁ ∪ E₂, η ^ 3 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in E₁ ∪ E₂, f ω ∂P :=
        setIntegral_mono_on (integrable_const (η ^ 3)).integrableOn hf_int.integrableOn
          (hE₁_meas.union hE₂_meas) hpoint
    _ ≤ ∫ ω, f ω ∂P :=
        setIntegral_le_integral hf_int (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) 3)

/-- General counterexample to the unrestricted form of `lemma:uniform_bounds_rho` when
$\alpha < 0$: for any $d \ge 2$, $\theta \in \mathbb{R}$, $\delta > 0$ with $\alpha(\theta,\delta)
< 0$, unit spike $v_0$, and any constant $C > 0$, there exists $k \ge 1$ where the exponential
bound $C e^{3\alpha k / d} / d^{3/2}$ is strictly smaller than $\mathbb{E}[|\rho_k|^3]$. -/
theorem counterexample_uniform_bounds_rho_neg_alpha {d : ℕ} (hd : 2 ≤ d) {θ δ : ℝ}
    (hδ : 0 < δ) (hα : alpha θ δ < 0) {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1) :
    ∀ C > 0, ∃ k : ℕ, 1 ≤ k ∧
      C * Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ ((3 : ℝ) / 2) <
        ∫ ω, |ojaOverlap δ v₀ ω.1 ω.2 k| ^ 3 ∂streamingMeasure θ v₀ := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_lower_bound_integral_abs_cube hd θ hδ hv₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hrate_neg : 3 * alpha θ δ / (d : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hd_pos
  have hexp_zero :
      Tendsto (fun k : ℕ ↦ Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ (3 * alpha θ δ / (d : ℝ)) * (k : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hrate_neg tendsto_natCast_atTop_atTop
    have hrew : (fun k : ℕ ↦ Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ))) =
        fun k : ℕ ↦ Real.exp ((3 * alpha θ δ / (d : ℝ)) * (k : ℝ)) := by
      funext k; rw [mul_div_right_comm]
    rw [hrew]
    exact Real.tendsto_exp_atBot.comp hmul
  intro C _
  have hrhs_zero :
      Tendsto (fun k : ℕ ↦
        C * Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ ((3 : ℝ) / 2))
        atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      (hexp_zero.const_mul C).div_const ((d : ℝ) ^ ((3 : ℝ) / 2))
  have hev := hrhs_zero.eventually (Iio_mem_nhds hc_pos)
  obtain ⟨k, hk_lt, hk_ge⟩ := (hev.and (eventually_ge_atTop 1)).exists
  exact ⟨k, hk_ge, lt_of_lt_of_le hk_lt (hc k hk_ge)⟩

/-- Concrete counterexample to the unrestricted form of `lemma:uniform_bounds_rho` at $d = 2$,
$\theta = 1$, $\delta = 3$ (so $\theta > 0$, $\delta > 0$, and $\alpha(1, 3) = -3/2 < 0$) with
unit spike `stdUnitTwo`. -/
theorem counterexample_uniform_bounds_rho_d2_theta1_delta3 :
    ‖stdUnitTwo‖ = 1 ∧
      alpha 1 3 = -(3 / 2 : ℝ) ∧
      ∀ C > 0, ∃ k : ℕ, 1 ≤ k ∧
        C * Real.exp (3 * alpha 1 3 * (k : ℝ) / (2 : ℝ)) / (2 : ℝ) ^ ((3 : ℝ) / 2) <
          ∫ ω, |ojaOverlap 3 stdUnitTwo ω.1 ω.2 k| ^ 3 ∂streamingMeasure 1 stdUnitTwo := by
  have hα : alpha 1 3 = -(3 / 2 : ℝ) := by rw [alpha_def]; norm_num
  exact ⟨norm_stdUnitTwo, hα, counterexample_uniform_bounds_rho_neg_alpha (d := 2) le_rfl
    (by norm_num : (0 : ℝ) < 3) (by linarith) norm_stdUnitTwo⟩

/-! ### Counterexample 2: Unweighted `eqn:BAGJ_rho_recursion_unfolded` Fails at $n = 2$ -/

/-- The streaming filtration on `StreamingSpace 2`. -/
private abbrev streamFilt2 : Filtration ℕ (inferInstance : MeasurableSpace (StreamingSpace 2)) :=
  streamingFiltration (d := 2) Prod.fst (fun k (ω : StreamingSpace 2) ↦ ω.2 k) measurable_fst
    (fun k ↦ (measurable_pi_apply k).comp measurable_snd)

/-- Measurability of the spherical Oja overlap `sphericalOjaOverlap 6 stdUnitTwo · · k` with respect
to `streamFilt2 k`. -/
private lemma measurable_sphOverlap2_filt (k : ℕ) :
    Measurable[streamFilt2 k]
      (fun ω : StreamingSpace 2 ↦ sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k) := by
  have hu := measurable_sphericalOjaIterate_streamingFiltration (d := 2) 6 Prod.fst
    (fun j (ω : StreamingSpace 2) ↦ ω.2 j) measurable_fst
    (fun j ↦ (measurable_pi_apply j).comp measurable_snd) k
  have hinner : Measurable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ⟪(x : EuclideanSpace ℝ (Fin 2)), stdUnitTwo⟫) :=
    continuous_inner.measurable.comp (continuous_subtype_val.measurable.prodMk measurable_const)
  have heq : (fun ω : StreamingSpace 2 ↦ sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k) =
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ⟪(x : EuclideanSpace ℝ (Fin 2)), stdUnitTwo⟫) ∘
        fun ω : StreamingSpace 2 ↦ sphericalOjaIterate 6 ω.1 ω.2 k :=
    funext fun ω ↦ sphericalOjaOverlap_def 6 stdUnitTwo ω.1 ω.2 k
  rw [heq]
  exact hinner.comp hu

/-- Integrability of any natural power of `sphericalOjaOverlap 6 stdUnitTwo` under
`streamingMeasure 2 stdUnitTwo`. -/
private lemma integrable_sphOverlap2_pow (k n : ℕ) :
    Integrable (fun ω : StreamingSpace 2 ↦ sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k ^ n)
      (streamingMeasure 2 stdUnitTwo) := by
  have _ := isProbabilityMeasure_streamingMeasure (d := 2) le_rfl 2 stdUnitTwo
  have hm := ((measurable_sphOverlap2_filt k).mono (streamFilt2.le k) le_rfl).pow_const n
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_sphericalOjaOverlap_le_one 6 norm_stdUnitTwo ω.1 ω.2 k) n

/-- Universal refutation of the unweighted unfolded spherical Oja recursion
(`eqn:BAGJ_rho_recursion_unfolded`) at $n = 2$ on the genuine streaming space with $d = 2$,
$\theta = 2$, $\delta = 6$ ($\alpha = 6 > 0$, $\beta = 96 > 0$, $c_2 = 1 + \alpha / 2 = 4$): for
any processes $(M_k, R_k)$ where $M_0$ is an integrable $\mathcal{F}_0$-martingale difference and
the one-step recursion (`eqn:BAGJ_rho_recursion`) holds a.e. at steps $1$ and $2$, the unweighted
unfolded formula at $n = 2$ is false. -/
theorem counterexample_BAGJ_unfolded_missing_weight
    (M R : ℕ → StreamingSpace 2 → ℝ)
    (hM_int : Integrable (M 0) (streamingMeasure 2 stdUnitTwo))
    (hM_mart : ∀ s,
      MeasurableSet[streamingFiltration (d := 2) Prod.fst (fun k (ω : StreamingSpace 2) ↦ ω.2 k)
        measurable_fst (fun k ↦ (measurable_pi_apply k).comp measurable_snd) 0] s →
      ∫ ω in s, M 0 ω ∂streamingMeasure 2 stdUnitTwo = 0)
    (hrec0 : ∀ᵐ ω ∂streamingMeasure 2 stdUnitTwo,
      sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 1 =
        (1 + alpha 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 0 -
        (beta 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 0 ^ 3 +
        M 0 ω / 2 + R 0 ω / 4)
    (hrec1 : ∀ᵐ ω ∂streamingMeasure 2 stdUnitTwo,
      sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 2 =
        (1 + alpha 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 1 -
        (beta 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 1 ^ 3 +
        M 1 ω / 2 + R 1 ω / 4) :
    ¬ (∀ᵐ ω ∂streamingMeasure 2 stdUnitTwo,
      sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 2 =
        (1 + alpha 2 6 / 2) ^ 2 * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 0 -
        (beta 2 6 / 2) *
          ((1 + alpha 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 0 ^ 3 +
            sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 1 ^ 3) +
        ((1 + alpha 2 6 / 2) * M 0 ω + M 1 ω) / 2 +
        (R 0 ω + R 1 ω) / 4) := by
  intro hunfolded
  let P : Measure (StreamingSpace 2) := streamingMeasure 2 stdUnitTwo
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_streamingMeasure le_rfl 2 stdUnitTwo
  have hα : alpha 2 6 = 6 := by rw [alpha_def]; norm_num
  have hβ : beta 2 6 = 96 := by rw [beta_def]; norm_num
  have hR0_zero : ∀ᵐ ω ∂P, R 0 ω = 0 := by
    filter_upwards [hrec0, hrec1, hunfolded] with ω h0 h1 hu
    rw [hα, hβ] at h0 h1 hu
    linarith
  let ρ : ℕ → StreamingSpace 2 → ℝ := fun k ω ↦ sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k
  let U : Set (StreamingSpace 2) := {ω | (1 / 2 : ℝ) < ρ 0 ω}
  have hU_F0 : MeasurableSet[streamFilt2 0] U :=
    (measurable_sphOverlap2_filt 0) measurableSet_Ioi
  have hU_meas : MeasurableSet U := (streamFilt2.le 0) U hU_F0
  have hPU_pos : 0 < P.real U := by
    let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      {u | (1 / 2 : ℝ) < ⟪(u : EuclideanSpace ℝ (Fin 2)), stdUnitTwo⟫}
    have hS_open : IsOpen S :=
      isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
    let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨stdUnitTwo, mem_sphere_zero_iff_norm.mpr norm_stdUnitTwo⟩
    have hu₀_mem : u₀ ∈ S := by
      change (1 / 2 : ℝ) < ⟪stdUnitTwo, stdUnitTwo⟫
      rw [real_inner_self_eq_norm_sq, norm_stdUnitTwo]
      norm_num
    have hu₀_supp : u₀ ∈ (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).support := by
      rw [support_uniformSphereMeasure]; trivial
    have hS_pos : 0 < uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) S :=
      (Measure.mem_support_iff_forall u₀).mp hu₀_supp S (hS_open.mem_nhds hu₀_mem)
    have hU_eq : U = S ×ˢ Set.univ := by ext ω; simp [U, S, ρ, sphericalOjaOverlap_def]
    have hP_pos : 0 < P U := by
      change 0 < streamingMeasure 2 stdUnitTwo U
      rw [hU_eq, streamingMeasure_def, Measure.prod_prod, measure_univ, mul_one]
      exact hS_pos
    rw [measureReal_def]
    exact ENNReal.toReal_pos hP_pos.ne' (measure_ne_top P U)
  have hρ1_int : Integrable (ρ 1) P := by
    simpa only [pow_one] using integrable_sphOverlap2_pow 1 1
  have hdrift_int : Integrable (fun ω ↦ 4 * ρ 0 ω - 48 * ρ 0 ω ^ 3) P :=
    (((by simpa only [pow_one] using integrable_sphOverlap2_pow 0 1 :
        Integrable (ρ 0) P).const_mul 4).sub ((integrable_sphOverlap2_pow 0 3).const_mul 48))
  have hrec0_ae : ∀ᵐ ω ∂P, ρ 1 ω = (4 * ρ 0 ω - 48 * ρ 0 ω ^ 3) + M 0 ω / 2 := by
    filter_upwards [hrec0, hR0_zero] with ω h0 hR0
    rw [hα, hβ] at h0
    change ρ 1 ω = _ at h0
    linarith
  have hint_eq : ∫ ω in U, ρ 1 ω ∂P = ∫ ω in U, (4 * ρ 0 ω - 48 * ρ 0 ω ^ 3) ∂P := by
    have hcongr : ∫ ω in U, ρ 1 ω ∂P =
        ∫ ω in U, ((4 * ρ 0 ω - 48 * ρ 0 ω ^ 3) + M 0 ω / 2) ∂P :=
      integral_congr_ae (ae_restrict_of_ae (s := U) hrec0_ae)
    have hM_div : ∫ ω in U, M 0 ω / 2 ∂P = 0 := by rw [integral_div, hM_mart U hU_F0, zero_div]
    rw [hcongr, integral_add hdrift_int.integrableOn (hM_int.div_const 2).integrableOn, hM_div,
      add_zero]
  have hlow : -P.real U ≤ ∫ ω in U, ρ 1 ω ∂P := by
    calc -P.real U = ∫ _ in U, (-1 : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ ∫ ω in U, ρ 1 ω ∂P :=
          setIntegral_mono_on (integrable_const (-1 : ℝ)).integrableOn hρ1_int.integrableOn
            hU_meas fun ω _ ↦
              (abs_le.mp (abs_sphericalOjaOverlap_le_one 6 norm_stdUnitTwo ω.1 ω.2 1)).1
  have hhigh : ∫ ω in U, (4 * ρ 0 ω - 48 * ρ 0 ω ^ 3) ∂P ≤ -4 * P.real U := by
    calc ∫ ω in U, (4 * ρ 0 ω - 48 * ρ 0 ω ^ 3) ∂P
        ≤ ∫ _ in U, (-4 : ℝ) ∂P := by
          refine setIntegral_mono_on hdrift_int.integrableOn
            (integrable_const (-4 : ℝ)).integrableOn hU_meas fun ω hω ↦ ?_
          have hr : (1 / 2 : ℝ) < ρ 0 ω := hω
          have hfac : 4 * ρ 0 ω - 48 * ρ 0 ω ^ 3 + 4 =
              -4 * (ρ 0 ω - 1 / 2) * (12 * ρ 0 ω ^ 2 + 6 * ρ 0 ω + 2) := by ring
          nlinarith [sq_nonneg (ρ 0 ω)]
      _ = -4 * P.real U := by rw [setIntegral_const, smul_eq_mul]; ring
  linarith

/-- Helper: if $g$ is $\mathcal{F}_k$-measurable and bounded while $h$ is integrable, centered,
and independent of $\mathcal{F}_k$, then $g \cdot h$ is integrable with zero integral over every
$s \in \mathcal{F}_k$. -/
private lemma integrable_and_setIntegral_zero_of_indep
    {P : Measure (StreamingSpace 2)} [IsProbabilityMeasure P] {k : ℕ}
    {g h : StreamingSpace 2 → ℝ} (hg_F : Measurable[streamFilt2 k] g)
    (hg_bdd : ∃ B : ℝ, ∀ ω, |g ω| ≤ B) (hh_int : Integrable h P)
    (hh_zero : ∫ ω, h ω ∂P = 0)
    (hind : Indep (streamFilt2 k) (MeasurableSpace.comap h inferInstance) P) :
    Integrable (fun ω ↦ g ω * h ω) P ∧
      ∀ s, MeasurableSet[streamFilt2 k] s → ∫ ω in s, g ω * h ω ∂P = 0 := by
  obtain ⟨B, hB⟩ := hg_bdd
  have hg_int : Integrable g P :=
    Integrable.of_bound (hg_F.mono (streamFilt2.le k) le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB ω)
  have hind_gh : IndepFun g h P :=
    (IndepFun_iff_Indep g h P).mpr (indep_of_indep_of_le_left hind hg_F.comap_le)
  refine ⟨hind_gh.integrable_mul hg_int hh_int, fun s hs ↦ ?_⟩
  have hsg_F : Measurable[streamFilt2 k] (s.indicator g) := hg_F.indicator hs
  have hind_sgh : IndepFun (s.indicator g) h P :=
    (IndepFun_iff_Indep (s.indicator g) h P).mpr (indep_of_indep_of_le_left hind hsg_F.comap_le)
  have heq : s.indicator (fun ω ↦ g ω * h ω) = fun ω ↦ s.indicator g ω * h ω :=
    funext fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω]
  rw [← integral_indicator ((streamFilt2.le k) s hs), heq,
    hind_sgh.integral_fun_mul_eq_mul_integral
      (hsg_F.mono (streamFilt2.le k) le_rfl).aestronglyMeasurable hh_int.aestronglyMeasurable,
    hh_zero, mul_zero]

/-- Explicit spherical Oja martingale difference $M_k^{\mathrm{sph}}$ (`sections/proofs.tex`) at
$d = 2$, $\theta = 2$, $\delta = 6$. -/
private noncomputable def sphMartWitness (k : ℕ) (ω : StreamingSpace 2) : ℝ :=
  let u := sphericalOjaIterate 6 ω.1 ω.2 k
  let r := ⟪(u : EuclideanSpace ℝ (Fin 2)), stdUnitTwo⟫
  let e := orthoUnitVec (by omega : 2 ≤ 2) stdUnitTwo u
  let A := ⟪ω.2 k, stdUnitTwo⟫
  let C := ⟪ω.2 k, e⟫
  (6 * r * (1 - r ^ 2) - 18 * r ^ 3) * (A ^ 2 - 5) -
    24 * r * (1 - r ^ 2) * (C ^ 2 - 1) +
    (6 * (1 - 2 * r ^ 2) - 36 * r ^ 2) * Real.sqrt (1 - r ^ 2) * (A * C)

/-- Integrability and martingale-difference property of `sphMartWitness k` under
`streamingMeasure 2 stdUnitTwo`. -/
private lemma sphMartWitness_props (k : ℕ) :
    Integrable (sphMartWitness k) (streamingMeasure 2 stdUnitTwo) ∧
      ∀ s, MeasurableSet[streamFilt2 k] s →
        ∫ ω in s, sphMartWitness k ω ∂streamingMeasure 2 stdUnitTwo = 0 := by
  let P : Measure (StreamingSpace 2) := streamingMeasure 2 stdUnitTwo
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_streamingMeasure le_rfl 2 stdUnitTwo
  have hX_meas : ∀ j : ℕ, Measurable (fun ω : StreamingSpace 2 ↦ ω.2 j) :=
    fun j ↦ (measurable_pi_apply j).comp measurable_snd
  let u : StreamingSpace 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun ω ↦ sphericalOjaIterate 6 ω.1 ω.2 k
  let r : StreamingSpace 2 → ℝ := fun ω ↦ sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k
  let A : StreamingSpace 2 → ℝ := fun ω ↦ ⟪ω.2 k, stdUnitTwo⟫
  let C : StreamingSpace 2 → ℝ := fun ω ↦ ⟪ω.2 k, orthoUnitVec le_rfl stdUnitTwo (u ω)⟫
  have hu_F : Measurable[streamFilt2 k] u :=
    measurable_sphericalOjaIterate_streamingFiltration 6 Prod.fst
      (fun j (ω : StreamingSpace 2) ↦ ω.2 j) measurable_fst hX_meas k
  have hr_F : Measurable[streamFilt2 k] r := measurable_sphOverlap2_filt k
  have hInd := iIndepFun_sample_streamingMeasure (d := 2) le_rfl 2 stdUnitTwo
  have hInit := indepFun_init_samples_streamingMeasure (d := 2) le_rfl 2 stdUnitTwo
  have hLaw := hasLaw_sample_streamingMeasure (d := 2) le_rfl 2 stdUnitTwo k
  have hjoint := lemma_Xk_components_indep_joint (d := 2) le_rfl 2 norm_stdUnitTwo
    measurable_fst hX_meas hInd hInit hLaw hu_F
  have hA_law := hasLaw_compA le_rfl 2 norm_stdUnitTwo measurable_fst hX_meas hInd hInit hLaw hu_F
  have hC_law := hasLaw_compC le_rfl 2 norm_stdUnitTwo measurable_fst hX_meas hInd hInit hLaw hu_F
  have hAC_ind := indepFun_compA_compC le_rfl 2 norm_stdUnitTwo measurable_fst hX_meas hInd hInit
    hLaw hu_F
  have hA_int : Integrable A P := hA_law.integrable (by
    change Integrable (fun x : ℝ ↦ x) (gaussianReal 0 (spikeVar 2))
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 (spikeVar 2) 1)
  have hC_int : Integrable C P := hC_law.integrable (by
    change Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1)
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1)
  have hA2_int : Integrable (fun ω ↦ A ω ^ 2) P :=
    hA_law.integrable_fun_comp (TauCeti.integrable_pow_gaussianReal 0 (spikeVar 2) 2)
  have hC2_int : Integrable (fun ω ↦ C ω ^ 2) P :=
    hC_law.integrable_fun_comp (TauCeti.integrable_pow_gaussianReal 0 1 2)
  have hA2_mean : ∫ ω, (A ω ^ 2 - 5) ∂P = 0 := by
    have hA2_eq : ∫ ω, A ω ^ 2 ∂P = ∫ x, x ^ 2 ∂gaussianReal 0 (spikeVar 2) :=
      hA_law.integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)
    rw [integral_sub hA2_int (integrable_const 5), integral_const, probReal_univ, one_smul,
      hA2_eq, integral_sq_gaussianReal, coe_spikeVar]
    norm_num
  have hC2_mean : ∫ ω, (C ω ^ 2 - 1) ∂P = 0 := by
    have hC2_eq : ∫ ω, C ω ^ 2 ∂P = ∫ x, x ^ 2 ∂gaussianReal 0 1 :=
      hC_law.integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)
    rw [integral_sub hC2_int (integrable_const 1), integral_const, probReal_univ, one_smul,
      hC2_eq, integral_sq_gaussianReal]
    norm_num
  have hAC_mean : ∫ ω, A ω * C ω ∂P = 0 := by
    rw [hAC_ind.integral_fun_mul_eq_mul_integral hA_int.aestronglyMeasurable
        hC_int.aestronglyMeasurable, hA_law.integral_eq, integral_id_gaussianReal, zero_mul]
  have hF_ind (φ : ℝ × ℝ × ℝ → ℝ) (hφ : Measurable φ) :
      Indep (streamFilt2 k)
        (MeasurableSpace.comap (fun ω ↦ φ (A ω, C ω,
          ‖projOrtho stdUnitTwo (orthoUnitVec le_rfl stdUnitTwo (u ω)) (ω.2 k)‖ ^ 2))
          inferInstance) P := by
    refine indep_of_indep_of_le_right hjoint.1 ?_
    change MeasurableSpace.comap (φ ∘ fun ω ↦ (A ω, C ω,
      ‖projOrtho stdUnitTwo (orthoUnitVec le_rfl stdUnitTwo (u ω)) (ω.2 k)‖ ^ 2)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  have hr_bd (ω : StreamingSpace 2) : -1 ≤ r ω ∧ r ω ≤ 1 :=
    abs_le.mp (abs_sphericalOjaOverlap_le_one 6 norm_stdUnitTwo ω.1 ω.2 k)
  have h1 := integrable_and_setIntegral_zero_of_indep
    (g := fun ω ↦ 6 * r ω * (1 - r ω ^ 2) - 18 * r ω ^ 3) (h := fun ω ↦ A ω ^ 2 - 5)
    (by fun_prop)
    ⟨30, fun ω ↦ by
      rcases hr_bd ω with ⟨hlo, hhi⟩
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (r ω)], by nlinarith [sq_nonneg (r ω)]⟩⟩
    (hA2_int.sub (integrable_const 5)) hA2_mean (hF_ind (fun q ↦ q.1 ^ 2 - 5) (by fun_prop))
  have h2 := integrable_and_setIntegral_zero_of_indep
    (g := fun ω ↦ -(24 * r ω * (1 - r ω ^ 2))) (h := fun ω ↦ C ω ^ 2 - 1)
    (by fun_prop)
    ⟨24, fun ω ↦ by
      rcases hr_bd ω with ⟨hlo, hhi⟩
      have h1r : 0 ≤ 1 - r ω ^ 2 := by nlinarith
      have h1r' : 1 - r ω ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r ω)]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
    (hC2_int.sub (integrable_const 1)) hC2_mean (hF_ind (fun q ↦ q.2.1 ^ 2 - 1) (by fun_prop))
  have h3 := integrable_and_setIntegral_zero_of_indep
    (g := fun ω ↦ (6 * (1 - 2 * r ω ^ 2) - 36 * r ω ^ 2) * Real.sqrt (1 - r ω ^ 2))
    (h := fun ω ↦ A ω * C ω) (by fun_prop)
    ⟨54, fun ω ↦ by
      rcases hr_bd ω with ⟨hlo, hhi⟩
      have hs1 : Real.sqrt (1 - r ω ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hcoeff : |6 * (1 - 2 * r ω ^ 2) - 36 * r ω ^ 2| ≤ 54 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (r ω)], by nlinarith [sq_nonneg (r ω)]⟩
      nlinarith [Real.sqrt_nonneg (1 - r ω ^ 2)]⟩
    (hAC_ind.integrable_mul hA_int hC_int) hAC_mean (hF_ind (fun q ↦ q.1 * q.2.1) (by fun_prop))
  have hMeq : sphMartWitness k = fun ω ↦
      ((6 * r ω * (1 - r ω ^ 2) - 18 * r ω ^ 3) * (A ω ^ 2 - 5) +
        (-(24 * r ω * (1 - r ω ^ 2))) * (C ω ^ 2 - 1)) +
      ((6 * (1 - 2 * r ω ^ 2) - 36 * r ω ^ 2) * Real.sqrt (1 - r ω ^ 2)) * (A ω * C ω) := by
    funext ω
    dsimp only [sphMartWitness, r, A, C, u]
    rw [sphericalOjaOverlap_def]
    ring
  rw [hMeq]
  have h12_int : Integrable (fun ω ↦
      (6 * r ω * (1 - r ω ^ 2) - 18 * r ω ^ 3) * (A ω ^ 2 - 5) +
        (-(24 * r ω * (1 - r ω ^ 2))) * (C ω ^ 2 - 1)) P := h1.1.add h2.1
  refine ⟨h12_int.add h3.1, fun s hs ↦ ?_⟩
  change ∫ ω in s, (((6 * r ω * (1 - r ω ^ 2) - 18 * r ω ^ 3) * (A ω ^ 2 - 5) +
      (-(24 * r ω * (1 - r ω ^ 2))) * (C ω ^ 2 - 1)) +
    ((6 * (1 - 2 * r ω ^ 2) - 36 * r ω ^ 2) * Real.sqrt (1 - r ω ^ 2)) * (A ω * C ω)) ∂P = 0
  rw [integral_add h12_int.integrableOn h3.1.integrableOn,
    integral_add h1.1.integrableOn h2.1.integrableOn,
    h1.2 s hs, h2.2 s hs, h3.2 s hs, add_zero, add_zero]

/-- Non-vacuity witness for `counterexample_BAGJ_unfolded_missing_weight`: at $d = 2$,
$\theta = 2$, $\delta = 6$ ($\alpha = 6 > 0$, $\beta = 96 > 0$), there exist integrable processes
$(M_k, R_k)$ where $M_k$ is the spherical martingale difference adapted to the streaming
filtration, the exact one-step recursion (`eqn:BAGJ_rho_recursion`) holds for every $k \in
\mathbb{N}$, and the unweighted unfolded identity (`eqn:BAGJ_rho_recursion_unfolded`) fails at
$n = 2$. -/
theorem exists_counterexample_BAGJ_unfolded_missing_weight :
    0 < alpha 2 6 ∧ 0 < beta 2 6 ∧
      ∃ M R : ℕ → StreamingSpace 2 → ℝ,
        (∀ k, Integrable (M k) (streamingMeasure 2 stdUnitTwo)) ∧
        (∀ k, Integrable (R k) (streamingMeasure 2 stdUnitTwo)) ∧
        (∀ k s,
          MeasurableSet[streamingFiltration (d := 2) Prod.fst
            (fun j (ω : StreamingSpace 2) ↦ ω.2 j) measurable_fst
            (fun j ↦ (measurable_pi_apply j).comp measurable_snd) k] s →
          ∫ ω in s, M k ω ∂streamingMeasure 2 stdUnitTwo = 0) ∧
        (∀ k, ∀ᵐ ω ∂streamingMeasure 2 stdUnitTwo,
          sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 (k + 1) =
            (1 + alpha 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k -
            (beta 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k ^ 3 +
            M k ω / 2 + R k ω / 4) ∧
        ¬ (∀ᵐ ω ∂streamingMeasure 2 stdUnitTwo,
          sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 2 =
            (1 + alpha 2 6 / 2) ^ 2 * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 0 -
            (beta 2 6 / 2) *
              ((1 + alpha 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 0 ^ 3 +
                sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 1 ^ 3) +
            ((1 + alpha 2 6 / 2) * M 0 ω + M 1 ω) / 2 +
            (R 0 ω + R 1 ω) / 4) := by
  have hα_pos : 0 < alpha 2 6 := by rw [alpha_def]; norm_num
  have hβ_pos : 0 < beta 2 6 := by rw [beta_def]; norm_num
  let M : ℕ → StreamingSpace 2 → ℝ := sphMartWitness
  let R : ℕ → StreamingSpace 2 → ℝ := fun k ω ↦
    4 * (sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 (k + 1) -
      ((1 + alpha 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k -
        (beta 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k ^ 3 + M k ω / 2))
  have hR_int : ∀ k : ℕ, Integrable (R k) (streamingMeasure 2 stdUnitTwo) := fun k ↦ by
    have hρ1 : Integrable (fun ω : StreamingSpace 2 ↦
        sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 (k + 1)) (streamingMeasure 2 stdUnitTwo) := by
      simpa only [pow_one] using integrable_sphOverlap2_pow (k + 1) 1
    have hρ0 : Integrable (fun ω : StreamingSpace 2 ↦
        sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k) (streamingMeasure 2 stdUnitTwo) := by
      simpa only [pow_one] using integrable_sphOverlap2_pow k 1
    exact (hρ1.sub (((hρ0.const_mul _).sub ((integrable_sphOverlap2_pow k 3).const_mul _)).add
      ((sphMartWitness_props k).1.div_const 2))).const_mul 4
  have hrec : ∀ k : ℕ, ∀ᵐ ω ∂streamingMeasure 2 stdUnitTwo,
      sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 (k + 1) =
        (1 + alpha 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k -
        (beta 2 6 / 2) * sphericalOjaOverlap 6 stdUnitTwo ω.1 ω.2 k ^ 3 +
        M k ω / 2 + R k ω / 4 := fun k ↦
    ae_of_all _ fun ω ↦ by dsimp only [R]; ring
  exact ⟨hα_pos, hβ_pos, M, R, fun k ↦ (sphMartWitness_props k).1, hR_int,
    fun k ↦ (sphMartWitness_props k).2, hrec,
    counterexample_BAGJ_unfolded_missing_weight M R (sphMartWitness_props 0).1
      (sphMartWitness_props 0).2 (hrec 0) (hrec 1)⟩

end Papers.arxiv_2607_23914
