module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_23489.Defs
public import Papers.arxiv_2608_23489.PerturbedODE
public import Papers.arxiv_2608_23489.PerturbedFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall

/-!
# Perturbed Heteroclinic Orbit (Proposition 12: Existence)

Existence of a heteroclinic orbit $\gamma(\xi) = (U(\xi), W(\xi))$ of `pertPhaseField2D n ε`
connecting $Q^- = (1, c_{\min})$ at $-\infty$ to $Q^+ = (0, c_{\min})$ at $+\infty$ inside
`inRegionR n` for $\varepsilon > 0$ (`arXiv:2608.23489v2`, Section 2.5, Proposition 12).

## Main declarations

- `Papers.arxiv_2608_23489.exists_perturbedHeteroclinicOrbit_of_pos`
- `Papers.arxiv_2608_23489.exists_perturbedHeteroclinicOrbit`

## Source correspondence

- Section 2.5 (`\eqref{ode epsilon}`, Proposition 12, line 460):
  `exists_perturbedHeteroclinicOrbit_of_pos`, `exists_perturbedHeteroclinicOrbit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_23489

open Filter Metric Set
open scoped NNReal Topology

private lemma exists_unstable_wedge_params {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ₂ μ₁ δ₁ : ℝ, 0 < μ₂ ∧ μ₂ < μ₁ ∧ μ₁ < (n : ℝ) * minWaveSpeed n ∧
      0 < δ₁ ∧ δ₁ < 1 / 2 ∧
      (∀ U W : ℝ, 0 < 1 - U → 1 - U ≤ δ₁ →
        μ₂ * (1 - U) ≤ minWaveSpeed n - W → minWaveSpeed n - W ≤ μ₁ * (1 - U) →
        inRegionR n (U, W)) ∧
      (∀ x : ℝ, 0 < x → x ≤ δ₁ →
        0 < -(μ₂ * x) * (minWaveSpeed n - μ₂ * x + ε) +
          (1 - x) ^ n * (1 - (1 - x) ^ n) - μ₂ * ((1 - x) * (μ₂ * x))) ∧
      (∀ x : ℝ, 0 < x → x ≤ δ₁ →
        -(μ₁ * x) * (minWaveSpeed n - μ₁ * x + ε) +
          (1 - x) ^ n * (1 - (1 - x) ^ n) - μ₁ * ((1 - x) * (μ₁ * x)) < 0) := by
  let c : ℝ := pertWaveSpeed n ε
  have hc_min : 0 < minWaveSpeed n := minWaveSpeed_pos n
  have hc_pos : 0 < c := pertWaveSpeed_pos n hε.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdisc_pos : 0 < c ^ 2 + 4 * (n : ℝ) := by positivity
  let lam : ℝ := (-c + √(c ^ 2 + 4 * (n : ℝ))) / 2
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    have hlt : c < √(c ^ 2 + 4 * (n : ℝ)) := by
      conv_lhs => rw [← Real.sqrt_sq hc_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
    linarith
  have hlam_eq : lam ^ 2 + c * lam - (n : ℝ) = 0 := by
    dsimp only [lam]
    have hsq : √(c ^ 2 + 4 * (n : ℝ)) ^ 2 = c ^ 2 + 4 * (n : ℝ) := Real.sq_sqrt hdisc_pos.le
    calc
      ((-c + √(c ^ 2 + 4 * (n : ℝ))) / 2) ^ 2 +
          c * ((-c + √(c ^ 2 + 4 * (n : ℝ))) / 2) - (n : ℝ)
          = (√(c ^ 2 + 4 * (n : ℝ)) ^ 2 - (c ^ 2 + 4 * (n : ℝ))) / 4 := by ring
      _ = 0 := by rw [hsq]; ring
  have hP_top : 0 < ((n : ℝ) * minWaveSpeed n) ^ 2 + c * ((n : ℝ) * minWaveSpeed n) - (n : ℝ) := by
    have hsq := one_add_mul_minWaveSpeed_sq n
    have hcalc : ((n : ℝ) * minWaveSpeed n) ^ 2 + c * ((n : ℝ) * minWaveSpeed n) - (n : ℝ) =
        (n : ℝ) * ((1 + (n : ℝ)) * minWaveSpeed n ^ 2 - 1) +
          (n : ℝ) * ε * minWaveSpeed n := by
      dsimp only [c]; rw [pertWaveSpeed_def]; ring
    rw [hcalc, hsq]; positivity
  have hlam_lt_top : lam < (n : ℝ) * minWaveSpeed n := by
    by_contra hge
    push Not at hge
    have h1 : ((n : ℝ) * minWaveSpeed n) ^ 2 ≤ lam ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hn_pos hc_min), abs_of_pos hlam_pos]; exact hge)
    have h2 : c * ((n : ℝ) * minWaveSpeed n) ≤ c * lam := mul_le_mul_of_nonneg_left hge hc_pos.le
    linarith
  let μ₂ : ℝ := lam / 2
  let μ₁ : ℝ := (lam + (n : ℝ) * minWaveSpeed n) / 2
  have hμ₂_pos : 0 < μ₂ := half_pos hlam_pos
  have hμ₂_lt_lam : μ₂ < lam := half_lt_self hlam_pos
  have hlam_lt_μ₁ : lam < μ₁ := by dsimp only [μ₁]; linarith
  have hμ₁_lt_top : μ₁ < (n : ℝ) * minWaveSpeed n := by dsimp only [μ₁]; linarith
  have hP₂_neg : μ₂ ^ 2 + c * μ₂ - (n : ℝ) < 0 := by
    have h1 : μ₂ ^ 2 < lam ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hμ₂_pos, abs_of_pos hlam_pos]; exact hμ₂_lt_lam)
    have h2 : c * μ₂ < c * lam := mul_lt_mul_of_pos_left hμ₂_lt_lam hc_pos
    linarith
  have hP₁_pos : 0 < μ₁ ^ 2 + c * μ₁ - (n : ℝ) := by
    have h1 : lam ^ 2 < μ₁ ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_pos hlam_pos, abs_of_pos (lt_trans hlam_pos hlam_lt_μ₁)]; exact hlam_lt_μ₁)
    have h2 : c * lam < c * μ₁ := mul_lt_mul_of_pos_left hlam_lt_μ₁ hc_pos
    linarith
  let f : ℝ → ℝ := fun x ↦ (1 - x) ^ n * (1 - (1 - x) ^ n)
  have hf_deriv : HasDerivAt f (n : ℝ) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ n) (-(n : ℝ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_pow n)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ n) (n : ℝ) 0 := by
      simpa using h1.const_sub 1
    exact (h1.mul h2).congr_deriv (by ring)
  let gap₂ : ℝ := (n : ℝ) - (μ₂ ^ 2 + c * μ₂)
  let gap₁ : ℝ := μ₁ ^ 2 + c * μ₁ - (n : ℝ)
  have hgap₂_pos : 0 < gap₂ := by dsimp only [gap₂]; linarith
  have hgap₁_pos : 0 < gap₁ := by dsimp only [gap₁]; linarith
  obtain ⟨r_f, hr_f_pos, hr_f⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hf_deriv).eventually
      (Metric.ball_mem_nhds (n : ℝ) (lt_min (half_pos hgap₂_pos) (half_pos hgap₁_pos))))
  let g_b : ℝ → ℝ := fun x ↦ minWaveSpeed n * (1 - (1 - x) ^ n)
  have hg_b_deriv : HasDerivAt g_b ((n : ℝ) * minWaveSpeed n) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ n) (-(n : ℝ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_pow n)
    simpa [g_b, mul_comm] using (h1.const_sub 1).const_mul (minWaveSpeed n)
  obtain ⟨r_b, hr_b_pos, hr_b⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hg_b_deriv).eventually (lt_mem_nhds hμ₁_lt_top))
  let δ₁ : ℝ := min (min (r_f / 2) (r_b / 2)) (min (1 / 4) (gap₁ / (8 * μ₁ ^ 2 + 1)))
  have hδ₁_pos : 0 < δ₁ := by
    dsimp only [δ₁]
    exact lt_min (lt_min (half_pos hr_f_pos) (half_pos hr_b_pos))
      (lt_min (by norm_num) (by positivity))
  have hδ₁_lt_half : δ₁ < 1 / 2 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  refine ⟨μ₂, μ₁, δ₁, hμ₂_pos, lt_trans hμ₂_lt_lam hlam_lt_μ₁, hμ₁_lt_top, hδ₁_pos, hδ₁_lt_half,
    ?_, ?_, ?_⟩
  · intro U W hU_lt1 hU_ge hW_up hW_low
    set x : ℝ := 1 - U
    set y : ℝ := minWaveSpeed n - W
    have hx_pos : 0 < x := hU_lt1
    have hx_le : x ≤ δ₁ := hU_ge
    have hx_mem : x ∈ Metric.ball (0 : ℝ) r_b ∩ {(0 : ℝ)}ᶜ := by
      refine ⟨?_, hx_pos.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact lt_of_le_of_lt (hx_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
        (half_lt_self hr_b_pos)
    have hgb_gt : μ₁ < slope g_b 0 x := hr_b hx_mem
    have hg_b_zero : g_b 0 = 0 := by dsimp only [g_b]; simp
    rw [slope_def_field, sub_zero, hg_b_zero, sub_zero, lt_div_iff₀ hx_pos] at hgb_gt
    have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos hμ₂_pos hx_pos) hW_up
    rw [inRegionR_def]
    refine ⟨by linarith, by linarith, ?_, by linarith⟩
    have hU_eq : U = 1 - x := by dsimp only [x]; ring
    have hW_eq : W = minWaveSpeed n - y := by dsimp only [y]; ring
    have hgb_val : g_b x = minWaveSpeed n - minWaveSpeed n * (1 - x) ^ n := by
      dsimp only [g_b]; ring
    rw [hU_eq, hW_eq]
    linarith
  · intro x hx_pos hx_le
    have hx_mem : x ∈ Metric.ball (0 : ℝ) r_f ∩ {(0 : ℝ)}ᶜ := by
      refine ⟨?_, hx_pos.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact lt_of_le_of_lt (hx_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (half_lt_self hr_f_pos)
    have hdist := Metric.mem_ball.mp (hr_f hx_mem)
    rw [Real.dist_eq, slope_def_field, sub_zero, show f 0 = 0 by dsimp only [f]; simp,
      sub_zero, abs_lt] at hdist
    have hmin_le : min (gap₂ / 2) (gap₁ / 2) ≤ gap₂ / 2 := min_le_left _ _
    have hf_ge : ((n : ℝ) - gap₂ / 2) * x ≤ f x := by
      have h1 : (n : ℝ) - gap₂ / 2 < f x / x := by linarith [hdist.1]
      exact ((lt_div_iff₀ hx_pos).mp h1).le
    have hcalc : -(μ₂ * x) * (minWaveSpeed n - μ₂ * x + ε) +
        (1 - x) ^ n * (1 - (1 - x) ^ n) - μ₂ * ((1 - x) * (μ₂ * x)) =
        (f x - (μ₂ ^ 2 + c * μ₂) * x) + 2 * μ₂ ^ 2 * x ^ 2 := by
      dsimp only [f, c]; rw [pertWaveSpeed_def]; ring
    rw [hcalc]
    have hlin_pos : 0 < f x - (μ₂ ^ 2 + c * μ₂) * x := by
      have hmul : ((n : ℝ) - gap₂ / 2 - (μ₂ ^ 2 + c * μ₂)) * x = (gap₂ / 2) * x := by
        dsimp only [gap₂]; ring
      have hgap_x : 0 < (gap₂ / 2) * x := mul_pos (half_pos hgap₂_pos) hx_pos
      linarith
    have hsq_nn : 0 ≤ 2 * μ₂ ^ 2 * x ^ 2 := by positivity
    linarith
  · intro x hx_pos hx_le
    have hx_mem : x ∈ Metric.ball (0 : ℝ) r_f ∩ {(0 : ℝ)}ᶜ := by
      refine ⟨?_, hx_pos.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact lt_of_le_of_lt (hx_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (half_lt_self hr_f_pos)
    have hdist := Metric.mem_ball.mp (hr_f hx_mem)
    rw [Real.dist_eq, slope_def_field, sub_zero, show f 0 = 0 by dsimp only [f]; simp,
      sub_zero, abs_lt] at hdist
    have hmin_le : min (gap₂ / 2) (gap₁ / 2) ≤ gap₁ / 2 := min_le_right _ _
    have hf_le : f x ≤ ((n : ℝ) + gap₁ / 2) * x := by
      have h1 : f x / x < (n : ℝ) + gap₁ / 2 := by linarith [hdist.2]
      exact ((div_lt_iff₀ hx_pos).mp h1).le
    have hcalc : -(μ₁ * x) * (minWaveSpeed n - μ₁ * x + ε) +
        (1 - x) ^ n * (1 - (1 - x) ^ n) - μ₁ * ((1 - x) * (μ₁ * x)) =
        (f x - (μ₁ ^ 2 + c * μ₁) * x) + 2 * μ₁ ^ 2 * x ^ 2 := by
      dsimp only [f, c]; rw [pertWaveSpeed_def]; ring
    rw [hcalc]
    have hlin_le : f x - (μ₁ ^ 2 + c * μ₁) * x ≤ -(gap₁ / 2) * x := by
      have hmul : ((n : ℝ) + gap₁ / 2 - (μ₁ ^ 2 + c * μ₁)) * x = -(gap₁ / 2) * x := by
        dsimp only [gap₁]; ring
      linarith
    have hx_small : x ≤ gap₁ / (8 * μ₁ ^ 2 + 1) :=
      hx_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hquad_le : 2 * μ₁ ^ 2 * x ^ 2 ≤ (gap₁ / 4) * x := by
      have h1 : x * (8 * μ₁ ^ 2 + 1) ≤ gap₁ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * μ₁ ^ 2 + 1)).mp hx_small
      have h2 : 8 * μ₁ ^ 2 * x ≤ gap₁ := by linarith
      have h3 : 2 * μ₁ ^ 2 * x ≤ gap₁ / 4 := by linarith
      calc
        2 * μ₁ ^ 2 * x ^ 2 = (2 * μ₁ ^ 2 * x) * x := by ring
        _ ≤ (gap₁ / 4) * x := mul_le_mul_of_nonneg_right h3 hx_pos.le
    have hqx : (gap₁ / 4) * x < (gap₁ / 2) * x := mul_lt_mul_of_pos_right (by linarith) hx_pos
    linarith

private lemma hasDerivAt_wedgeBoundary {n : ℕ} {ε μ x u : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : HasDerivAt γ (pertPhaseField2D n ε (γ u)) u)
    (hx : 1 - (γ u).1 = x) (hy : minWaveSpeed n - (γ u).2 = μ * x) :
    HasDerivAt (fun s ↦ (minWaveSpeed n - (γ s).2) - μ * (1 - (γ s).1))
      (-(μ * x) * (minWaveSpeed n - μ * x + ε) +
        (1 - x) ^ n * (1 - (1 - x) ^ n) - μ * ((1 - x) * (μ * x))) u := by
  have h1 := (hasDerivAt_minWaveSpeed_sub_snd_pertPhaseField2D hγ).sub
    ((hasDerivAt_one_sub_fst_pertPhaseField2D hγ).const_mul μ)
  refine h1.congr_deriv ?_
  have hU : (γ u).1 = 1 - x := by linarith
  have hW : (γ u).2 = minWaveSpeed n - μ * x := by linarith
  rw [hU, hW]
  ring

private lemma exists_left_neg_of_hasDerivAt_pos {g : ℝ → ℝ} {u g' r₁ : ℝ}
    (hr₁ : 0 < r₁) (hu0 : g u = 0) (hg : HasDerivAt g g' u) (hg' : 0 < g') :
    ∃ s < u, u - r₁ < s ∧ g s < 0 := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hg')
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhdsWithin_iff.mp hsl
  let s : ℝ := u - min r₁ r₂ / 2
  have hs_lt : s < u := by dsimp only [s]; linarith [lt_min hr₁ hr₂_pos]
  have hs_mem : s ∈ Metric.ball u r₂ ∩ {u}ᶜ := by
    refine ⟨?_, hs_lt.ne⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    dsimp only [s]; linarith [min_le_right r₁ r₂, lt_min hr₁ hr₂_pos]
  have hsl_pos := hr₂ hs_mem
  change 0 < slope g u s at hsl_pos
  rw [slope_def_field, hu0, sub_zero, div_pos_iff] at hsl_pos
  have hg_neg : g s < 0 := by
    rcases hsl_pos with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith
    · exact hnum
  refine ⟨s, hs_lt, ?_, hg_neg⟩
  dsimp only [s]; linarith [min_le_left r₁ r₂, lt_min hr₁ hr₂_pos]

private lemma exists_left_pos_of_hasDerivAt_neg {g : ℝ → ℝ} {u g' r₁ : ℝ}
    (hr₁ : 0 < r₁) (hu0 : g u = 0) (hg : HasDerivAt g g' u) (hg' : g' < 0) :
    ∃ s < u, u - r₁ < s ∧ 0 < g s := by
  obtain ⟨s, hs_lt, hs_gt, hneg⟩ :=
    exists_left_neg_of_hasDerivAt_pos hr₁ (by simp [hu0]) hg.neg (neg_pos.mpr hg')
  rw [Pi.neg_apply, neg_lt_zero] at hneg
  exact ⟨s, hs_lt, hs_gt, hneg⟩

private def InLowerExitRay (n : ℕ) (μ₁ μ₂ δ₁ R : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∃ t < (0 : ℝ),
    (∀ s ∈ Icc t 0, 0 < 1 - (γ s).1 ∧ 1 - (γ s).1 < δ₁ + 1 / 4 ∧
      minWaveSpeed n - (γ s).2 < μ₁ * (1 - (γ s).1) ∧ γ s ∈ ball (0 : ℝ × ℝ) R) ∧
    minWaveSpeed n - (γ t).2 < μ₂ * (1 - (γ t).1)

private def InUpperExitRay (n : ℕ) (μ₁ μ₂ δ₁ R : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∃ t < (0 : ℝ),
    (∀ s ∈ Icc t 0, 0 < 1 - (γ s).1 ∧ 1 - (γ s).1 < δ₁ + 1 / 4 ∧
      μ₂ * (1 - (γ s).1) < minWaveSpeed n - (γ s).2 ∧ γ s ∈ ball (0 : ℝ × ℝ) R) ∧
    μ₁ * (1 - (γ t).1) < minWaveSpeed n - (γ t).2

private lemma disjoint_exitRays {n : ℕ} {μ₁ μ₂ δ₁ R : ℝ} {γ : ℝ → ℝ × ℝ}
    (h1 : InLowerExitRay n μ₁ μ₂ δ₁ R γ) (h2 : InUpperExitRay n μ₁ μ₂ δ₁ R γ) : False := by
  obtain ⟨t₁, ht₁, hall₁, hlow₁⟩ := h1
  obtain ⟨t₂, ht₂, hall₂, hhigh₂⟩ := h2
  rcases le_total t₁ t₂ with hle | hle
  · have h := (hall₁ t₂ ⟨hle, ht₂.le⟩).2.2.1; linarith
  · have h := (hall₂ t₁ ⟨hle, ht₁.le⟩).2.2.1; linarith

private lemma shooting_low_open {n : ℕ} {μ₁ μ₂ δ₁ R : ℝ} {K : ℝ≥0}
    (hμ₂_pos : 0 < μ₂) (hμ₂_lt_μ₁ : μ₂ < μ₁) (hδ₁_pos : 0 < δ₁)
    {γ_fun : ℝ → ℝ → ℝ × ℝ}
    (hcont : ∀ θ ∈ Icc (0 : ℝ) 1, Continuous (γ_fun θ))
    (h_unif : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Icc 0 1 → θ₂ ∈ Icc 0 1 → ∀ {t s : ℝ},
      t ≤ s → s ≤ 0 →
      dist (γ_fun θ₁ s) (γ_fun θ₂ s) ≤
        |(θ₁ - θ₂)| * ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t))) :
    ∀ θ ∈ Icc (0 : ℝ) 1, InLowerExitRay n μ₁ μ₂ δ₁ R (γ_fun θ) →
      ∃ r > 0, ∀ θ' ∈ Icc (0 : ℝ) 1, |θ' - θ| < r →
        InLowerExitRay n μ₁ μ₂ δ₁ R (γ_fun θ') := by
  intro θ hθ ⟨t, ht0, hall, ht_low⟩
  have hcont_γ : Continuous (γ_fun θ) := hcont θ hθ
  let f1 : ℝ → ℝ := fun s ↦ 1 - (γ_fun θ s).1
  let f2 : ℝ → ℝ := fun s ↦ δ₁ + 1 / 4 - (1 - (γ_fun θ s).1)
  let f3 : ℝ → ℝ := fun s ↦ μ₁ * (1 - (γ_fun θ s).1) - (minWaveSpeed n - (γ_fun θ s).2)
  let f4 : ℝ → ℝ := fun s ↦ R - ‖γ_fun θ s‖
  have hne_Icc : (Icc t 0).Nonempty := ⟨0, ht0.le, le_rfl⟩
  obtain ⟨s1, hs1_mem, hs1_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
    (continuous_const.sub hcont_γ.fst).continuousOn
  obtain ⟨s2, hs2_mem, hs2_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
    (continuous_const.sub (continuous_const.sub hcont_γ.fst)).continuousOn
  obtain ⟨s3, hs3_mem, hs3_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
    ((continuous_const.mul (continuous_const.sub hcont_γ.fst)).sub
      (continuous_const.sub hcont_γ.snd)).continuousOn
  obtain ⟨s4, hs4_mem, hs4_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
    (continuous_const.sub hcont_γ.norm).continuousOn
  have hm1 : 0 < f1 s1 := (hall s1 hs1_mem).1
  have hm2 : 0 < f2 s2 := sub_pos.mpr (hall s2 hs2_mem).2.1
  have hm3 : 0 < f3 s3 := sub_pos.mpr (hall s3 hs3_mem).2.2.1
  have hm4 : 0 < f4 s4 := by
    have hb := (hall s4 hs4_mem).2.2.2
    rw [mem_ball, dist_zero_right] at hb
    exact sub_pos.mpr hb
  let gap_t : ℝ := μ₂ * (1 - (γ_fun θ t).1) - (minWaveSpeed n - (γ_fun θ t).2)
  have hgap_t : 0 < gap_t := sub_pos.mpr ht_low
  let m : ℝ := min (min (f1 s1) (f2 s2)) (min (min (f3 s3) (f4 s4)) gap_t)
  have hm_pos : 0 < m := lt_min (lt_min hm1 hm2) (lt_min (lt_min hm3 hm4) hgap_t)
  let η : ℝ := m / (μ₁ + μ₂ + 2)
  have hη_pos : 0 < η := div_pos hm_pos (by linarith)
  let C : ℝ := ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t)) + 1
  have hC_pos : 0 < C := by
    dsimp only [C]; have : 0 ≤ ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t)) := by positivity
    linarith
  refine ⟨η / C, div_pos hη_pos hC_pos, fun θ' hθ' hdist ↦ ⟨t, ht0, fun s hs ↦ ?_, ?_⟩⟩
  · have hds : dist (γ_fun θ' s) (γ_fun θ s) < η := by
      have h1 := h_unif hθ' hθ hs.1 hs.2
      have h2 : |θ' - θ| * ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t)) ≤ |θ' - θ| * C := by
        dsimp only [C]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h3 : |θ' - θ| * C < η := by
        rw [mul_comm]; exact (lt_div_iff₀' hC_pos).mp hdist
      linarith
    have hd_max : max |(γ_fun θ' s).1 - (γ_fun θ s).1|
        |(γ_fun θ' s).2 - (γ_fun θ s).2| < η := by
      simpa only [Prod.dist_eq, Real.dist_eq] using hds
    have hd1 : |(γ_fun θ' s).1 - (γ_fun θ s).1| < η := lt_of_le_of_lt (le_max_left _ _) hd_max
    have hd2 : |(γ_fun θ' s).2 - (γ_fun θ s).2| < η := lt_of_le_of_lt (le_max_right _ _) hd_max
    have hnorm_diff : |‖γ_fun θ' s‖ - ‖γ_fun θ s‖| < η :=
      lt_of_le_of_lt (by rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _) hds
    have hf1 : m ≤ f1 s := ((min_le_left _ _).trans (min_le_left _ _)).trans (hs1_min hs)
    have hf2 : m ≤ f2 s := ((min_le_left _ _).trans (min_le_right _ _)).trans (hs2_min hs)
    have hf3 : m ≤ f3 s :=
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans (hs3_min hs)
    have hf4 : m ≤ f4 s :=
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans (hs4_min hs)
    have hm_eq : η * (μ₁ + μ₂ + 2) = m := div_mul_cancel₀ _ (by linarith)
    have hm_lt1 : η < m := by
      have : η * 1 < η * (μ₁ + μ₂ + 2) := mul_lt_mul_of_pos_left (by linarith) hη_pos
      linarith
    have h12 : (μ₁ + 1) * η < m := by
      have : η * (μ₁ + 1) < η * (μ₁ + μ₂ + 2) := mul_lt_mul_of_pos_left (by linarith) hη_pos
      linarith
    rw [abs_lt] at hd1 hd2 hnorm_diff
    refine ⟨by dsimp only [f1] at hf1; linarith, by dsimp only [f2] at hf2; linarith,
      by dsimp only [f3] at hf3; nlinarith, ?_⟩
    rw [mem_ball, dist_zero_right]
    dsimp only [f4] at hf4; linarith
  · have hds : dist (γ_fun θ' t) (γ_fun θ t) < η := by
      have h1 := h_unif hθ' hθ le_rfl ht0.le
      have h2 : |θ' - θ| * ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t)) ≤ |θ' - θ| * C := by
        dsimp only [C]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h3 : |θ' - θ| * C < η := by
        rw [mul_comm]; exact (lt_div_iff₀' hC_pos).mp hdist
      linarith
    have hd_max : max |(γ_fun θ' t).1 - (γ_fun θ t).1|
        |(γ_fun θ' t).2 - (γ_fun θ t).2| < η := by
      simpa only [Prod.dist_eq, Real.dist_eq] using hds
    have hd1 : |(γ_fun θ' t).1 - (γ_fun θ t).1| < η := lt_of_le_of_lt (le_max_left _ _) hd_max
    have hd2 : |(γ_fun θ' t).2 - (γ_fun θ t).2| < η := lt_of_le_of_lt (le_max_right _ _) hd_max
    have hm_le : m ≤ μ₂ * (1 - (γ_fun θ t).1) - (minWaveSpeed n - (γ_fun θ t).2) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hm_eq : η * (μ₁ + μ₂ + 2) = m := div_mul_cancel₀ _ (by linarith)
    have h12 : (μ₂ + 1) * η < m := by
      have : η * (μ₂ + 1) < η * (μ₁ + μ₂ + 2) := mul_lt_mul_of_pos_left (by linarith) hη_pos
      linarith
    rw [abs_lt] at hd1 hd2
    nlinarith

private lemma shooting_high_open {n : ℕ} {μ₁ μ₂ δ₁ R : ℝ} {K : ℝ≥0}
    (hμ₂_pos : 0 < μ₂) (hμ₂_lt_μ₁ : μ₂ < μ₁) (hδ₁_pos : 0 < δ₁)
    {γ_fun : ℝ → ℝ → ℝ × ℝ}
    (hcont : ∀ θ ∈ Icc (0 : ℝ) 1, Continuous (γ_fun θ))
    (h_unif : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Icc 0 1 → θ₂ ∈ Icc 0 1 → ∀ {t s : ℝ},
      t ≤ s → s ≤ 0 →
      dist (γ_fun θ₁ s) (γ_fun θ₂ s) ≤
        |(θ₁ - θ₂)| * ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t))) :
    ∀ θ ∈ Icc (0 : ℝ) 1, InUpperExitRay n μ₁ μ₂ δ₁ R (γ_fun θ) →
      ∃ r > 0, ∀ θ' ∈ Icc (0 : ℝ) 1, |θ' - θ| < r →
        InUpperExitRay n μ₁ μ₂ δ₁ R (γ_fun θ') := by
  intro θ hθ ⟨t, ht0, hall, ht_high⟩
  have hcont_γ : Continuous (γ_fun θ) := hcont θ hθ
  let f1 : ℝ → ℝ := fun s ↦ 1 - (γ_fun θ s).1
  let f2 : ℝ → ℝ := fun s ↦ δ₁ + 1 / 4 - (1 - (γ_fun θ s).1)
  let f3 : ℝ → ℝ := fun s ↦ (minWaveSpeed n - (γ_fun θ s).2) - μ₂ * (1 - (γ_fun θ s).1)
  let f4 : ℝ → ℝ := fun s ↦ R - ‖γ_fun θ s‖
  have hne_Icc : (Icc t 0).Nonempty := ⟨0, ht0.le, le_rfl⟩
  obtain ⟨s1, hs1_mem, hs1_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
    (continuous_const.sub hcont_γ.fst).continuousOn
  obtain ⟨s2, hs2_mem, hs2_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
    (continuous_const.sub (continuous_const.sub hcont_γ.fst)).continuousOn
  obtain ⟨s3, hs3_mem, hs3_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
    ((continuous_const.sub hcont_γ.snd).sub
      (continuous_const.mul (continuous_const.sub hcont_γ.fst))).continuousOn
  obtain ⟨s4, hs4_mem, hs4_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
    (continuous_const.sub hcont_γ.norm).continuousOn
  have hm1 : 0 < f1 s1 := (hall s1 hs1_mem).1
  have hm2 : 0 < f2 s2 := sub_pos.mpr (hall s2 hs2_mem).2.1
  have hm3 : 0 < f3 s3 := sub_pos.mpr (hall s3 hs3_mem).2.2.1
  have hm4 : 0 < f4 s4 := by
    have hb := (hall s4 hs4_mem).2.2.2
    rw [mem_ball, dist_zero_right] at hb
    exact sub_pos.mpr hb
  let gap_t : ℝ := (minWaveSpeed n - (γ_fun θ t).2) - μ₁ * (1 - (γ_fun θ t).1)
  have hgap_t : 0 < gap_t := sub_pos.mpr ht_high
  let m : ℝ := min (min (f1 s1) (f2 s2)) (min (min (f3 s3) (f4 s4)) gap_t)
  have hm_pos : 0 < m := lt_min (lt_min hm1 hm2) (lt_min (lt_min hm3 hm4) hgap_t)
  let η : ℝ := m / (μ₁ + μ₂ + 2)
  have hη_pos : 0 < η := div_pos hm_pos (by linarith)
  let C : ℝ := ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t)) + 1
  have hC_pos : 0 < C := by
    dsimp only [C]; have : 0 ≤ ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t)) := by positivity
    linarith
  refine ⟨η / C, div_pos hη_pos hC_pos, fun θ' hθ' hdist ↦ ⟨t, ht0, fun s hs ↦ ?_, ?_⟩⟩
  · have hds : dist (γ_fun θ' s) (γ_fun θ s) < η := by
      have h1 := h_unif hθ' hθ hs.1 hs.2
      have h2 : |θ' - θ| * ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t)) ≤ |θ' - θ| * C := by
        dsimp only [C]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h3 : |θ' - θ| * C < η := by
        rw [mul_comm]; exact (lt_div_iff₀' hC_pos).mp hdist
      linarith
    have hd_max : max |(γ_fun θ' s).1 - (γ_fun θ s).1|
        |(γ_fun θ' s).2 - (γ_fun θ s).2| < η := by
      simpa only [Prod.dist_eq, Real.dist_eq] using hds
    have hd1 : |(γ_fun θ' s).1 - (γ_fun θ s).1| < η := lt_of_le_of_lt (le_max_left _ _) hd_max
    have hd2 : |(γ_fun θ' s).2 - (γ_fun θ s).2| < η := lt_of_le_of_lt (le_max_right _ _) hd_max
    have hnorm_diff : |‖γ_fun θ' s‖ - ‖γ_fun θ s‖| < η :=
      lt_of_le_of_lt (by rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _) hds
    have hf1 : m ≤ f1 s := ((min_le_left _ _).trans (min_le_left _ _)).trans (hs1_min hs)
    have hf2 : m ≤ f2 s := ((min_le_left _ _).trans (min_le_right _ _)).trans (hs2_min hs)
    have hf3 : m ≤ f3 s :=
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans (hs3_min hs)
    have hf4 : m ≤ f4 s :=
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans (hs4_min hs)
    have hm_eq : η * (μ₁ + μ₂ + 2) = m := div_mul_cancel₀ _ (by linarith)
    have hm_lt1 : η < m := by
      have : η * 1 < η * (μ₁ + μ₂ + 2) := mul_lt_mul_of_pos_left (by linarith) hη_pos
      linarith
    have h12 : (μ₂ + 1) * η < m := by
      have : η * (μ₂ + 1) < η * (μ₁ + μ₂ + 2) := mul_lt_mul_of_pos_left (by linarith) hη_pos
      linarith
    rw [abs_lt] at hd1 hd2 hnorm_diff
    refine ⟨by dsimp only [f1] at hf1; linarith, by dsimp only [f2] at hf2; linarith,
      by dsimp only [f3] at hf3; nlinarith, ?_⟩
    rw [mem_ball, dist_zero_right]
    dsimp only [f4] at hf4; linarith
  · have hds : dist (γ_fun θ' t) (γ_fun θ t) < η := by
      have h1 := h_unif hθ' hθ le_rfl ht0.le
      have h2 : |θ' - θ| * ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t)) ≤ |θ' - θ| * C := by
        dsimp only [C]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h3 : |θ' - θ| * C < η := by
        rw [mul_comm]; exact (lt_div_iff₀' hC_pos).mp hdist
      linarith
    have hd_max : max |(γ_fun θ' t).1 - (γ_fun θ t).1|
        |(γ_fun θ' t).2 - (γ_fun θ t).2| < η := by
      simpa only [Prod.dist_eq, Real.dist_eq] using hds
    have hd1 : |(γ_fun θ' t).1 - (γ_fun θ t).1| < η := lt_of_le_of_lt (le_max_left _ _) hd_max
    have hd2 : |(γ_fun θ' t).2 - (γ_fun θ t).2| < η := lt_of_le_of_lt (le_max_right _ _) hd_max
    have hm_le : m ≤ (minWaveSpeed n - (γ_fun θ t).2) - μ₁ * (1 - (γ_fun θ t).1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hm_eq : η * (μ₁ + μ₂ + 2) = m := div_mul_cancel₀ _ (by linarith)
    have h12 : (μ₁ + 1) * η < m := by
      have : η * (μ₁ + 1) < η * (μ₁ + μ₂ + 2) := mul_lt_mul_of_pos_left (by linarith) hη_pos
      linarith
    rw [abs_lt] at hd1 hd2
    nlinarith

private lemma exists_param_not_low_not_high {B_low B_high : Set ℝ}
    (hB_low_open : ∀ θ ∈ Icc (0 : ℝ) 1, θ ∈ B_low →
      ∃ r > 0, ∀ θ' ∈ Icc (0 : ℝ) 1, |θ' - θ| < r → θ' ∈ B_low)
    (hB_high_open : ∀ θ ∈ Icc (0 : ℝ) 1, θ ∈ B_high →
      ∃ r > 0, ∀ θ' ∈ Icc (0 : ℝ) 1, |θ' - θ| < r → θ' ∈ B_high)
    (hdisj : ∀ θ, ¬ (θ ∈ B_low ∧ θ ∈ B_high))
    (h0 : (0 : ℝ) ∈ B_low) (h1 : (1 : ℝ) ∈ B_high) :
    ∃ θStar ∈ Ioo (0 : ℝ) 1, θStar ∉ B_low ∧ θStar ∉ B_high := by
  have hex : ∃ θStar ∈ Icc (0 : ℝ) 1, θStar ∉ B_low ∧ θStar ∉ B_high := by
    by_contra hall
    push Not at hall
    let U_low : Set ℝ := { x : ℝ | ∃ θ ∈ Icc (0 : ℝ) 1 ∩ B_low, ∃ r > 0,
      (∀ θ' ∈ Icc (0 : ℝ) 1, |θ' - θ| < r → θ' ∈ B_low) ∧ x ∈ Metric.ball θ r }
    let U_high : Set ℝ := { x : ℝ | ∃ θ ∈ Icc (0 : ℝ) 1 ∩ B_high, ∃ r > 0,
      (∀ θ' ∈ Icc (0 : ℝ) 1, |θ' - θ| < r → θ' ∈ B_high) ∧ x ∈ Metric.ball θ r }
    have hU_low_open : IsOpen U_low := Metric.isOpen_iff.mpr fun _ ⟨θ, hθ, r, hr, hb, hx⟩ ↦ by
      obtain ⟨r', hr', hsub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx)
      exact ⟨r', hr', fun _ hy ↦ ⟨θ, hθ, r, hr, hb, hsub hy⟩⟩
    have hU_high_open : IsOpen U_high := Metric.isOpen_iff.mpr fun _ ⟨θ, hθ, r, hr, hb, hx⟩ ↦ by
      obtain ⟨r', hr', hsub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx)
      exact ⟨r', hr', fun _ hy ↦ ⟨θ, hθ, r, hr, hb, hsub hy⟩⟩
    have hU_low_mem : ∀ θ ∈ Icc (0 : ℝ) 1, θ ∈ U_low ↔ θ ∈ B_low := fun θ hθ ↦ by
      constructor
      · rintro ⟨θ₀, _, r, _, hb, hx⟩
        rw [Metric.mem_ball, Real.dist_eq] at hx
        exact hb θ hθ hx
      · intro hB
        obtain ⟨r, hr, hb⟩ := hB_low_open θ hθ hB
        exact ⟨θ, ⟨hθ, hB⟩, r, hr, hb, Metric.mem_ball_self hr⟩
    have hU_high_mem : ∀ θ ∈ Icc (0 : ℝ) 1, θ ∈ U_high ↔ θ ∈ B_high := fun θ hθ ↦ by
      constructor
      · rintro ⟨θ₀, _, r, _, hb, hx⟩
        rw [Metric.mem_ball, Real.dist_eq] at hx
        exact hb θ hθ hx
      · intro hB
        obtain ⟨r, hr, hb⟩ := hB_high_open θ hθ hB
        exact ⟨θ, ⟨hθ, hB⟩, r, hr, hb, Metric.mem_ball_self hr⟩
    have hcov : Icc (0 : ℝ) 1 ⊆ U_low ∪ U_high := fun θ hθ ↦ by
      by_cases hmem : θ ∈ B_low
      · exact Or.inl ((hU_low_mem θ hθ).mpr hmem)
      · exact Or.inr ((hU_high_mem θ hθ).mpr (hall θ hθ hmem))
    have hne1 : (Icc (0 : ℝ) 1 ∩ U_low).Nonempty :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, (hU_low_mem 0 ⟨le_rfl, zero_le_one⟩).mpr h0⟩
    have hne2 : (Icc (0 : ℝ) 1 ∩ U_high).Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, (hU_high_mem 1 ⟨zero_le_one, le_rfl⟩).mpr h1⟩
    obtain ⟨θ, hθ, h1', h2'⟩ :=
      isPreconnected_Icc U_low U_high hU_low_open hU_high_open hcov hne1 hne2
    exact hdisj θ ⟨(hU_low_mem θ hθ).mp h1', (hU_high_mem θ hθ).mp h2'⟩
  obtain ⟨θStar, hθStar, hnot_low, hnot_high⟩ := hex
  refine ⟨θStar, ⟨lt_of_le_of_ne hθStar.1 fun h0' ↦ ?_,
    lt_of_le_of_ne hθStar.2 fun h1' ↦ ?_⟩, hnot_low, hnot_high⟩
  · rw [← h0'] at hnot_low; exact hnot_low h0
  · rw [h1'] at hnot_high; exact hnot_high h1

private lemma isOpen_wedgeUpper (n : ℕ) (μ₁ δ₁ R : ℝ) {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) :
    IsOpen { s : ℝ | 0 < 1 - (γ s).1 ∧ 1 - (γ s).1 < δ₁ + 1 / 4 ∧
      minWaveSpeed n - (γ s).2 < μ₁ * (1 - (γ s).1) ∧ γ s ∈ ball (0 : ℝ × ℝ) R } :=
  (isOpen_lt continuous_const (continuous_const.sub hγ.fst)).inter
    ((isOpen_lt (continuous_const.sub hγ.fst) continuous_const).inter
      ((isOpen_lt (continuous_const.sub hγ.snd)
        (continuous_const.mul (continuous_const.sub hγ.fst))).inter
        (Metric.isOpen_ball.preimage hγ)))

private lemma isOpen_wedgeLower (n : ℕ) (μ₂ δ₁ R : ℝ) {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) :
    IsOpen { s : ℝ | 0 < 1 - (γ s).1 ∧ 1 - (γ s).1 < δ₁ + 1 / 4 ∧
      μ₂ * (1 - (γ s).1) < minWaveSpeed n - (γ s).2 ∧ γ s ∈ ball (0 : ℝ × ℝ) R } :=
  (isOpen_lt continuous_const (continuous_const.sub hγ.fst)).inter
    ((isOpen_lt (continuous_const.sub hγ.fst) continuous_const).inter
      ((isOpen_lt (continuous_const.mul (continuous_const.sub hγ.fst))
        (continuous_const.sub hγ.snd)).inter
        (Metric.isOpen_ball.preimage hγ)))

private lemma eq_equilQMinus_impossible {n : ℕ} {ε R δ₁ μ₁ μ₂ : ℝ} {K : ℝ≥0}
    {γ : ℝ → ℝ × ℝ} {u : ℝ} (hu : u ≤ 0) (hx0 : 1 - (γ u).1 = 0)
    (hW_low : μ₂ * (1 - (γ u).1) ≤ minWaveSpeed n - (γ u).2)
    (hW_high : minWaveSpeed n - (γ u).2 ≤ μ₁ * (1 - (γ u).1))
    (hcut_lip : LipschitzOnWith K (cutoffPertField n ε R) (closedBall (0 : ℝ × ℝ) (R + 1)))
    (hγ_ic : IsIntegralCurve γ (fun _ ↦ cutoffPertField n ε R))
    (hγ_ball : ∀ s : ℝ, γ s ∈ closedBall (0 : ℝ × ℝ) (R + 1))
    (hq_ball : equilQMinus n ∈ closedBall (0 : ℝ × ℝ) R)
    (hγ0 : (γ 0).1 = 1 - δ₁) (hδ₁ : 0 < δ₁) : False := by
  have hW_eq : (γ u).2 = minWaveSpeed n := by
    rw [hx0, mul_zero] at hW_low hW_high; linarith
  have hpt_eq : γ u = equilQMinus n := by
    rw [equilQMinus_def]; exact Prod.ext (by linarith) hW_eq
  have hconst_ic : ∀ s : ℝ,
      HasDerivAt (fun _ : ℝ ↦ equilQMinus n) (cutoffPertField n ε R (equilQMinus n)) s := fun s ↦ by
    rw [cutoffPertField_eq_of_mem_closedBall hq_ball, pertPhaseField2D_equilQMinus]
    exact hasDerivAt_const s (equilQMinus n)
  have heq := eqOn_Icc_of_isIntegralCurve hcut_lip
    hγ_ic.continuous.continuousOn (fun s _ ↦ (hγ_ic s).hasDerivWithinAt) (fun s _ ↦ hγ_ball s)
    continuousOn_const (fun s _ ↦ (hconst_ic s).hasDerivWithinAt)
    (fun _ _ ↦ closedBall_subset_closedBall (by linarith) hq_ball) hpt_eq ⟨hu, le_rfl⟩
  have h0_eq : (γ 0).1 = 1 := by simpa [equilQMinus_def] using congrArg Prod.fst heq
  linarith

private lemma backward_stays_in_wedge {n : ℕ} {ε R δ₁ μ₁ μ₂ : ℝ} {K : ℝ≥0}
    (hμ₂_pos : 0 < μ₂) (hμ₂_lt_μ₁ : μ₂ < μ₁) (hδ₁_pos : 0 < δ₁) (hδ₁_half : δ₁ < 1 / 2)
    (h_low : ∀ x : ℝ, 0 < x → x ≤ δ₁ →
      0 < -(μ₂ * x) * (minWaveSpeed n - μ₂ * x + ε) +
        (1 - x) ^ n * (1 - (1 - x) ^ n) - μ₂ * ((1 - x) * (μ₂ * x)))
    (h_high : ∀ x : ℝ, 0 < x → x ≤ δ₁ →
      -(μ₁ * x) * (minWaveSpeed n - μ₁ * x + ε) +
        (1 - x) ^ n * (1 - (1 - x) ^ n) - μ₁ * ((1 - x) * (μ₁ * x)) < 0)
    (hcut_lip : LipschitzOnWith K (cutoffPertField n ε R) (closedBall (0 : ℝ × ℝ) (R + 1)))
    (hq_ball : equilQMinus n ∈ closedBall (0 : ℝ × ℝ) R)
    {γ_bwd : ℝ → ℝ × ℝ}
    (hγ0 : γ_bwd 0 = (1 - δ₁, minWaveSpeed n - ((1 - (0 : ℝ)) * μ₂ + 0 * μ₁) * δ₁) ∨
      ∃ θStar ∈ Ioo (0 : ℝ) 1,
        γ_bwd 0 = (1 - δ₁, minWaveSpeed n - ((1 - θStar) * μ₂ + θStar * μ₁) * δ₁))
    (hγ_ball : ∀ s : ℝ, γ_bwd s ∈ closedBall (0 : ℝ × ℝ) (R + 1))
    (hγ_ic : IsIntegralCurve γ_bwd (fun _ ↦ cutoffPertField n ε R))
    (hW_ball : ∀ p ∈ { p : ℝ × ℝ | 0 ≤ 1 - p.1 ∧ 1 - p.1 ≤ δ₁ ∧
      μ₂ * (1 - p.1) ≤ minWaveSpeed n - p.2 ∧ minWaveSpeed n - p.2 ≤ μ₁ * (1 - p.1) },
      p ∈ ball (0 : ℝ × ℝ) R)
    (hW_closed : IsClosed { p : ℝ × ℝ | 0 ≤ 1 - p.1 ∧ 1 - p.1 ≤ δ₁ ∧
      μ₂ * (1 - p.1) ≤ minWaveSpeed n - p.2 ∧ minWaveSpeed n - p.2 ≤ μ₁ * (1 - p.1) })
    (hpStar_strict : μ₂ * (1 - (γ_bwd 0).1) < minWaveSpeed n - (γ_bwd 0).2 ∧
      minWaveSpeed n - (γ_bwd 0).2 < μ₁ * (1 - (γ_bwd 0).1))
    (hnot_low : ¬ InLowerExitRay n μ₁ μ₂ δ₁ R γ_bwd)
    (hnot_high : ¬ InUpperExitRay n μ₁ μ₂ δ₁ R γ_bwd) :
    ∀ t : ℝ, t ≤ 0 → γ_bwd t ∈ { p : ℝ × ℝ | 0 ≤ 1 - p.1 ∧ 1 - p.1 ≤ δ₁ ∧
      μ₂ * (1 - p.1) ≤ minWaveSpeed n - p.2 ∧ minWaveSpeed n - p.2 ≤ μ₁ * (1 - p.1) } := by
  let W_wedge : Set (ℝ × ℝ) := { p | 0 ≤ 1 - p.1 ∧ 1 - p.1 ≤ δ₁ ∧
    μ₂ * (1 - p.1) ≤ minWaveSpeed n - p.2 ∧ minWaveSpeed n - p.2 ≤ μ₁ * (1 - p.1) }
  have hγ0_1 : (γ_bwd 0).1 = 1 - δ₁ := by
    rcases hγ0 with h | ⟨_, _, h⟩ <;> simp [h]
  have hx0_eq : 1 - (γ_bwd 0).1 = δ₁ := by rw [hγ0_1]; ring
  have hy0_pos : 0 < minWaveSpeed n - (γ_bwd 0).2 := by
    have : 0 < μ₂ * (1 - (γ_bwd 0).1) := mul_pos hμ₂_pos (by linarith)
    linarith [hpStar_strict.1]
  have hpStar_in_W : γ_bwd 0 ∈ W_wedge :=
    ⟨by linarith, by linarith, hpStar_strict.1.le, hpStar_strict.2.le⟩
  have hloc_wedge : ∃ s_loc < (0 : ℝ), ∀ u ∈ Icc s_loc 0, γ_bwd u ∈ W_wedge := by
    have h0_deriv : HasDerivAt γ_bwd (pertPhaseField2D n ε (γ_bwd 0)) 0 := by
      have h1 := hγ_ic 0
      dsimp only at h1
      rwa [cutoffPertField_eq_of_mem_closedBall
        (ball_subset_closedBall (hW_ball _ hpStar_in_W))] at h1
    have hx_d0 : HasDerivAt (fun s ↦ 1 - (γ_bwd s).1)
        ((1 - δ₁) * (minWaveSpeed n - (γ_bwd 0).2)) 0 := by
      refine (hasDerivAt_one_sub_fst_pertPhaseField2D h0_deriv).congr_deriv ?_
      rw [hγ0_1]
    have hxd_pos : 0 < (1 - δ₁) * (minWaveSpeed n - (γ_bwd 0).2) :=
      mul_pos (by linarith [hδ₁_half]) hy0_pos
    have hopen : IsOpen { u : ℝ | 0 < 1 - (γ_bwd u).1 ∧
        μ₂ * (1 - (γ_bwd u).1) < minWaveSpeed n - (γ_bwd u).2 ∧
        minWaveSpeed n - (γ_bwd u).2 < μ₁ * (1 - (γ_bwd u).1) } := by
      have hc := hγ_ic.continuous
      exact (isOpen_lt continuous_const (continuous_const.sub hc.fst)).inter
        ((isOpen_lt (continuous_const.mul (continuous_const.sub hc.fst))
          (continuous_const.sub hc.snd)).inter
          (isOpen_lt (continuous_const.sub hc.snd)
            (continuous_const.mul (continuous_const.sub hc.fst))))
    have h0_mem : (0 : ℝ) ∈ { u : ℝ | 0 < 1 - (γ_bwd u).1 ∧
        μ₂ * (1 - (γ_bwd u).1) < minWaveSpeed n - (γ_bwd u).2 ∧
        minWaveSpeed n - (γ_bwd u).2 < μ₁ * (1 - (γ_bwd u).1) } :=
      ⟨by linarith, hpStar_strict.1, hpStar_strict.2⟩
    obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h0_mem)
    obtain ⟨s_loc, hs_loc_neg, hs_loc_ball, _⟩ := exists_left_neg_of_hasDerivAt_pos
      (g := fun s ↦ (1 - (γ_bwd s).1) - δ₁) hr1_pos
      (show (1 - (γ_bwd 0).1) - δ₁ = 0 by linarith) (hx_d0.sub_const δ₁) hxd_pos
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hx_d0.sub_const δ₁)).eventually
      (lt_mem_nhds hxd_pos)
    obtain ⟨r2, hr2_pos, hr2⟩ := Metric.mem_nhdsWithin_iff.mp hsl
    let s₀ : ℝ := -(min r1 r2 / 2)
    have hs₀_neg : s₀ < 0 := by dsimp only [s₀]; linarith [lt_min hr1_pos hr2_pos]
    refine ⟨s₀, hs₀_neg, fun u hu ↦ ?_⟩
    have hu_ball1 : u ∈ Metric.ball (0 : ℝ) r1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hu.2]
      dsimp only [s₀] at hu; linarith [min_le_left r1 r2, hu.1, lt_min hr1_pos hr2_pos]
    have hopen_u := hr1 hu_ball1
    refine ⟨hopen_u.1.le, ?_, hopen_u.2.1.le, hopen_u.2.2.le⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · linarith
    · have hu_mem2 : u ∈ Metric.ball (0 : ℝ) r2 ∩ {(0 : ℝ)}ᶜ := by
        refine ⟨?_, hu_lt.ne⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hu_lt]
        dsimp only [s₀] at hu; linarith [min_le_right r1 r2, hu.1, lt_min hr1_pos hr2_pos]
      have hsl_pos := hr2 hu_mem2
      change 0 < slope (fun s ↦ (1 - (γ_bwd s).1) - δ₁) 0 u at hsl_pos
      rw [slope_def_field, hx0_eq, sub_self, sub_zero, sub_zero, div_pos_iff] at hsl_pos
      rcases hsl_pos with ⟨_, hden⟩ | ⟨hnum, _⟩ <;> linarith
  intro t₀ ht₀
  by_contra hnot
  let S_bad : Set ℝ := { s ∈ Icc t₀ 0 | γ_bwd s ∉ W_wedge }
  have hS_ne : S_bad.Nonempty := ⟨t₀, ⟨le_rfl, ht₀⟩, hnot⟩
  have hS_bdd : BddAbove S_bad := ⟨0, fun _ hs ↦ hs.1.2⟩
  let t_exit : ℝ := sSup S_bad
  obtain ⟨s_loc, hs_loc_neg, hs_loc⟩ := hloc_wedge
  have ht_exit_lt : t_exit < 0 := by
    have hle : t_exit ≤ s_loc := csSup_le hS_ne fun s hs ↦ by
      by_contra hgt; push Not at hgt; exact hs.2 (hs_loc s ⟨hgt.le, hs.1.2⟩)
    linarith
  have hafter_mem : ∀ u ∈ Ioo t_exit 0, γ_bwd u ∈ W_wedge := fun u hu ↦ by
    by_contra hbad
    have hu_in : u ∈ S_bad :=
      ⟨⟨(le_csSup hS_bdd (⟨⟨le_rfl, ht₀⟩, hnot⟩ : t₀ ∈ S_bad)).trans hu.1.le, hu.2.le⟩, hbad⟩
    linarith [le_csSup hS_bdd hu_in, hu.1]
  have hIcc_mem : ∀ u ∈ Icc t_exit 0, γ_bwd u ∈ W_wedge := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · have hseq_lim : Tendsto (fun k : ℕ ↦ t_exit + (0 - t_exit) / ((k : ℝ) + 2))
          atTop (𝓝 t_exit) := by
        have h1 : Tendsto (fun k : ℕ ↦ (0 - t_exit) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.add h1
      have hseq_mem : ∀ k : ℕ, t_exit + (0 - t_exit) / ((k : ℝ) + 2) ∈ Ioo t_exit 0 :=
        fun k ↦ by
          have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h1 : 0 < (0 - t_exit) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
          have h2 : (0 - t_exit) / ((k : ℝ) + 2) < 0 - t_exit := div_lt_self (by linarith) hk
          exact ⟨by linarith, by linarith⟩
      exact hW_closed.mem_of_tendsto ((hγ_ic.continuous.tendsto t_exit).comp hseq_lim)
        (Eventually.of_forall fun k ↦ hafter_mem _ (hseq_mem k))
    · rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact hpStar_in_W
      · exact hafter_mem u ⟨hgt, hlt⟩
  have h_deriv_Icc : ∀ u ∈ Icc t_exit 0, HasDerivAt γ_bwd (pertPhaseField2D n ε (γ_bwd u)) u :=
    fun u hu ↦ by
      have h1 := hγ_ic u; dsimp only at h1
      rwa [cutoffPertField_eq_of_mem_closedBall
        (ball_subset_closedBall (hW_ball _ (hIcc_mem u hu)))] at h1
  have hx_pos_Icc : ∀ u ∈ Icc t_exit 0, 0 < 1 - (γ_bwd u).1 := fun u hu ↦
    lt_of_le_of_ne (hIcc_mem u hu).1 fun hx0 ↦
      eq_equilQMinus_impossible hu.2 hx0.symm (hIcc_mem u hu).2.2.1 (hIcc_mem u hu).2.2.2
        hcut_lip hγ_ic hγ_ball hq_ball hγ0_1 hδ₁_pos
  have hx_lt_delta : 1 - (γ_bwd t_exit).1 < δ₁ := by
    have hx_strict : StrictMonoOn (fun u ↦ 1 - (γ_bwd u).1) (Icc t_exit 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t_exit 0)
        (continuous_const.sub hγ_ic.continuous.fst).continuousOn fun u hu ↦ ?_
      rw [interior_Icc] at hu
      rw [(hasDerivAt_one_sub_fst_pertPhaseField2D (h_deriv_Icc u (Ioo_subset_Icc_self hu))).deriv]
      have hW := hIcc_mem u (Ioo_subset_Icc_self hu)
      have hx_u := hx_pos_Icc u (Ioo_subset_Icc_self hu)
      have hy_u : 0 < minWaveSpeed n - (γ_bwd u).2 :=
        lt_of_lt_of_le (mul_pos hμ₂_pos hx_u) hW.2.2.1
      exact mul_pos (by linarith [hW.2.1]) hy_u
    have hlt := hx_strict ⟨le_rfl, ht_exit_lt.le⟩ ⟨ht_exit_lt.le, le_rfl⟩ ht_exit_lt
    dsimp only at hlt; linarith
  have hafter_strict : ∀ u ∈ Ioc t_exit 0,
      μ₂ * (1 - (γ_bwd u).1) < minWaveSpeed n - (γ_bwd u).2 ∧
      minWaveSpeed n - (γ_bwd u).2 < μ₁ * (1 - (γ_bwd u).1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · exact hpStar_strict
    · have hW := hIcc_mem u ⟨hu.1.le, hu.2⟩
      have hx_u := hx_pos_Icc u ⟨hu.1.le, hu.2⟩
      have hd_u := h_deriv_Icc u ⟨hu.1.le, hu.2⟩
      let x_u : ℝ := 1 - (γ_bwd u).1
      refine ⟨lt_of_le_of_ne hW.2.2.1 fun heq ↦ ?_, lt_of_le_of_ne hW.2.2.2 fun heq ↦ ?_⟩
      · obtain ⟨s, hs_lt, hs_gt, hg_neg⟩ := exists_left_neg_of_hasDerivAt_pos
          (g := fun s ↦ (minWaveSpeed n - (γ_bwd s).2) - μ₂ * (1 - (γ_bwd s).1))
          (sub_pos.mpr hu.1)
          (show (minWaveSpeed n - (γ_bwd u).2) - μ₂ * (1 - (γ_bwd u).1) = 0 by linarith)
          (hasDerivAt_wedgeBoundary hd_u rfl heq.symm) (h_low x_u hx_u hW.2.1)
        have hWs := (hIcc_mem s ⟨(by linarith : t_exit ≤ s), hs_lt.le.trans hu.2⟩).2.2.1
        linarith
      · obtain ⟨s, hs_lt, hs_gt, hg_pos⟩ := exists_left_pos_of_hasDerivAt_neg
          (g := fun s ↦ (minWaveSpeed n - (γ_bwd s).2) - μ₁ * (1 - (γ_bwd s).1))
          (sub_pos.mpr hu.1)
          (show (minWaveSpeed n - (γ_bwd u).2) - μ₁ * (1 - (γ_bwd u).1) = 0 by linarith)
          (hasDerivAt_wedgeBoundary hd_u rfl heq) (h_high x_u hx_u hW.2.1)
        have hWs := (hIcc_mem s ⟨(by linarith : t_exit ≤ s), hs_lt.le.trans hu.2⟩).2.2.2
        linarith
  have hx_exit_pos : 0 < 1 - (γ_bwd t_exit).1 := hx_pos_Icc t_exit ⟨le_rfl, ht_exit_lt.le⟩
  have hW_exit := hIcc_mem t_exit ⟨le_rfl, ht_exit_lt.le⟩
  have h_either_eq : minWaveSpeed n - (γ_bwd t_exit).2 = μ₂ * (1 - (γ_bwd t_exit).1) ∨
      minWaveSpeed n - (γ_bwd t_exit).2 = μ₁ * (1 - (γ_bwd t_exit).1) := by
    by_contra hneither
    push Not at hneither
    have hst1 := lt_of_le_of_ne hW_exit.2.2.1 hneither.1.symm
    have hst2 := lt_of_le_of_ne hW_exit.2.2.2 hneither.2
    have hopen : IsOpen { s : ℝ | 0 < 1 - (γ_bwd s).1 ∧ 1 - (γ_bwd s).1 < δ₁ ∧
        μ₂ * (1 - (γ_bwd s).1) < minWaveSpeed n - (γ_bwd s).2 ∧
        minWaveSpeed n - (γ_bwd s).2 < μ₁ * (1 - (γ_bwd s).1) } := by
      have hc := hγ_ic.continuous
      exact (isOpen_lt continuous_const (continuous_const.sub hc.fst)).inter
        ((isOpen_lt (continuous_const.sub hc.fst) continuous_const).inter
          ((isOpen_lt (continuous_const.mul (continuous_const.sub hc.fst))
            (continuous_const.sub hc.snd)).inter
            (isOpen_lt (continuous_const.sub hc.snd)
              (continuous_const.mul (continuous_const.sub hc.fst)))))
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
      (hopen.mem_nhds ⟨hx_exit_pos, hx_lt_delta, hst1, hst2⟩)
    obtain ⟨s, hs_bad, hs_gt⟩ :=
      exists_lt_of_lt_csSup hS_ne (by linarith : t_exit - r < t_exit)
    have hs_le : s ≤ t_exit := le_csSup hS_bdd hs_bad
    have ho := hr (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_le)]; linarith)
    exact hs_bad.2 ⟨ho.1.le, ho.2.1.le, ho.2.2.1.le, ho.2.2.2.le⟩
  have hd_exit := h_deriv_Icc t_exit ⟨le_rfl, ht_exit_lt.le⟩
  let x_e : ℝ := 1 - (γ_bwd t_exit).1
  rcases h_either_eq with heq₂ | heq₁
  · apply hnot_low
    have hlt₁ : minWaveSpeed n - (γ_bwd t_exit).2 < μ₁ * (1 - (γ_bwd t_exit).1) := by
      rw [heq₂]; exact mul_lt_mul_of_pos_right hμ₂_lt_μ₁ hx_exit_pos
    obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_wedgeUpper n μ₁ δ₁ R hγ_ic.continuous).mem_nhds
        ⟨hx_exit_pos, by linarith, hlt₁, hW_ball _ hW_exit⟩)
    obtain ⟨s, hs_lt, hs_gt, hg_neg⟩ := exists_left_neg_of_hasDerivAt_pos
      (g := fun s ↦ (minWaveSpeed n - (γ_bwd s).2) - μ₂ * (1 - (γ_bwd s).1)) hr1_pos
      (show (minWaveSpeed n - (γ_bwd t_exit).2) - μ₂ * (1 - (γ_bwd t_exit).1) = 0 by linarith)
      (hasDerivAt_wedgeBoundary hd_exit rfl heq₂) (h_low x_e hx_exit_pos hW_exit.2.1)
    refine ⟨s, lt_trans hs_lt ht_exit_lt, fun u hu ↦ ?_, by linarith⟩
    rcases le_or_gt u t_exit with hle | hgt
    · refine hr1 ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [hu.1]
    · have hWu := hIcc_mem u ⟨hgt.le, hu.2⟩
      exact ⟨hx_pos_Icc u ⟨hgt.le, hu.2⟩, by linarith [hWu.2.1],
        (hafter_strict u ⟨hgt, hu.2⟩).2, hW_ball _ hWu⟩
  · apply hnot_high
    have hgt₂ : μ₂ * (1 - (γ_bwd t_exit).1) < minWaveSpeed n - (γ_bwd t_exit).2 := by
      rw [heq₁]; exact mul_lt_mul_of_pos_right hμ₂_lt_μ₁ hx_exit_pos
    obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_wedgeLower n μ₂ δ₁ R hγ_ic.continuous).mem_nhds
        ⟨hx_exit_pos, by linarith, hgt₂, hW_ball _ hW_exit⟩)
    obtain ⟨s, hs_lt, hs_gt, hg_pos⟩ := exists_left_pos_of_hasDerivAt_neg
      (g := fun s ↦ (minWaveSpeed n - (γ_bwd s).2) - μ₁ * (1 - (γ_bwd s).1)) hr1_pos
      (show (minWaveSpeed n - (γ_bwd t_exit).2) - μ₁ * (1 - (γ_bwd t_exit).1) = 0 by linarith)
      (hasDerivAt_wedgeBoundary hd_exit rfl heq₁) (h_high x_e hx_exit_pos hW_exit.2.1)
    refine ⟨s, lt_trans hs_lt ht_exit_lt, fun u hu ↦ ?_, by linarith⟩
    rcases le_or_gt u t_exit with hle | hgt
    · refine hr1 ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [hu.1]
    · have hWu := hIcc_mem u ⟨hgt.le, hu.2⟩
      exact ⟨hx_pos_Icc u ⟨hgt.le, hu.2⟩, by linarith [hWu.2.1],
        (hafter_strict u ⟨hgt, hu.2⟩).1, hW_ball _ hWu⟩

private lemma backward_wedge_tendsto_equilQMinus {n : ℕ} {ε μ₁ μ₂ δ₁ : ℝ}
    (hμ₂_pos : 0 < μ₂) (_hμ₂_lt_μ₁ : μ₂ < μ₁) (hδ₁_half : δ₁ < 1 / 2)
    {γ_bwd : ℝ → ℝ × ℝ}
    (hγ0_x : 1 - (γ_bwd 0).1 = δ₁)
    (hγ_deriv : ∀ t : ℝ, t ≤ 0 → HasDerivAt γ_bwd (pertPhaseField2D n ε (γ_bwd t)) t)
    (hγ_in_W : ∀ t : ℝ, t ≤ 0 → 0 < 1 - (γ_bwd t).1 ∧ 1 - (γ_bwd t).1 ≤ δ₁ ∧
      μ₂ * (1 - (γ_bwd t).1) ≤ minWaveSpeed n - (γ_bwd t).2 ∧
      minWaveSpeed n - (γ_bwd t).2 ≤ μ₁ * (1 - (γ_bwd t).1)) :
    Tendsto γ_bwd atBot (𝓝 (equilQMinus n)) := by
  let ψ : ℝ → ℝ := fun t ↦ (1 - (γ_bwd t).1) * Real.exp (-(μ₂ / 2) * t)
  have hcont_γ : ContinuousOn (fun t ↦ (γ_bwd t).1) (Iic 0) := fun t ht ↦
    (hγ_deriv t ht).continuousAt.continuousWithinAt.fst
  have hψ_mono : MonotoneOn ψ (Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) ?_ ?_ fun t ht ↦ ?_
    · exact (continuousOn_const.sub hcont_γ).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · exact fun t ht ↦ (((hasDerivAt_one_sub_fst_pertPhaseField2D
        (hγ_deriv t (interior_subset ht))).mul
        ((Real.hasDerivAt_exp _).comp t
          ((hasDerivAt_id t).const_mul (-(μ₂ / 2))))).differentiableAt).differentiableWithinAt
    · rw [interior_Iic] at ht
      have h1 := hasDerivAt_one_sub_fst_pertPhaseField2D (hγ_deriv t ht.le)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(μ₂ / 2) * s))
          (-(μ₂ / 2) * Real.exp (-(μ₂ / 2) * t)) t := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (-(μ₂ / 2) * t)).scomp t ((hasDerivAt_id t).const_mul (-(μ₂ / 2)))
      have hψd : HasDerivAt ψ
          ((γ_bwd t).1 * (minWaveSpeed n - (γ_bwd t).2) * Real.exp (-(μ₂ / 2) * t) +
            (1 - (γ_bwd t).1) * (-(μ₂ / 2) * Real.exp (-(μ₂ / 2) * t))) t := h1.mul h2
      dsimp only [ψ] at hψd ⊢
      rw [hψd.deriv]
      have hW := hγ_in_W t ht.le
      have hU_ge : 1 / 2 ≤ (γ_bwd t).1 := by linarith [hW.2.1, hδ₁_half]
      have hmul : (γ_bwd t).1 * (minWaveSpeed n - (γ_bwd t).2) ≥
          (μ₂ / 2) * (1 - (γ_bwd t).1) := calc
        (μ₂ / 2) * (1 - (γ_bwd t).1) = (1 / 2) * (μ₂ * (1 - (γ_bwd t).1)) := by ring
        _ ≤ (γ_bwd t).1 * (minWaveSpeed n - (γ_bwd t).2) :=
          mul_le_mul hU_ge hW.2.2.1 (mul_nonneg hμ₂_pos.le hW.1.le) (by linarith)
      have hexp_pos : 0 < Real.exp (-(μ₂ / 2) * t) := Real.exp_pos _
      nlinarith
  have hx_le_exp : ∀ t ≤ (0 : ℝ), 1 - (γ_bwd t).1 ≤ δ₁ * Real.exp ((μ₂ / 2) * t) := fun t ht ↦ by
    have hψ := hψ_mono ht le_rfl ht
    have hψ0 : ψ 0 = δ₁ := by dsimp only [ψ]; rw [hγ0_x]; simp
    rw [hψ0] at hψ
    have hexp_pos : 0 < Real.exp ((μ₂ / 2) * t) := Real.exp_pos _
    calc
      1 - (γ_bwd t).1 = ψ t * Real.exp ((μ₂ / 2) * t) := by
        dsimp only [ψ]
        rw [mul_assoc, ← Real.exp_add, show -(μ₂ / 2) * t + (μ₂ / 2) * t = 0 by ring,
          Real.exp_zero, mul_one]
      _ ≤ δ₁ * Real.exp ((μ₂ / 2) * t) := mul_le_mul_of_nonneg_right hψ hexp_pos.le
  have hexp_bot : Tendsto (fun t : ℝ ↦ δ₁ * Real.exp ((μ₂ / 2) * t)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (μ₂ / 2) * t) atBot atBot :=
      tendsto_id.const_mul_atBot (half_pos hμ₂_pos)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
  have hx_bot : Tendsto (fun t : ℝ ↦ 1 - (γ_bwd t).1) atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_bot
      (eventually_atBot.mpr ⟨0, fun t ht ↦ (hγ_in_W t ht).1.le⟩)
      (eventually_atBot.mpr ⟨0, fun t ht ↦ hx_le_exp t ht⟩)
  have hU_bot : Tendsto (fun t ↦ (γ_bwd t).1) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx_bot
  have hy_bot : Tendsto (fun t ↦ minWaveSpeed n - (γ_bwd t).2) atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hx_bot :
        Tendsto (fun t ↦ μ₁ * (1 - (γ_bwd t).1)) atBot (𝓝 0))
      (eventually_atBot.mpr ⟨0, fun t ht ↦
        le_trans (mul_nonneg hμ₂_pos.le (hγ_in_W t ht).1.le) (hγ_in_W t ht).2.2.1⟩)
      (eventually_atBot.mpr ⟨0, fun t ht ↦ (hγ_in_W t ht).2.2.2⟩)
  have hW_bot : Tendsto (fun t ↦ (γ_bwd t).2) atBot (𝓝 (minWaveSpeed n)) := by
    simpa using (tendsto_const_nhds (x := minWaveSpeed n)).sub hy_bot
  rw [equilQMinus_def]
  exact hU_bot.prodMk_nhds hW_bot

/-- Global existence of a perturbed heteroclinic orbit: for every $n \ge 1$ and $\varepsilon > 0$,
`pertPhaseField2D n ε` admits a heteroclinic orbit `γ` connecting $Q^- = (1, c_{\min})$ at
$-\infty$ to $Q^+ = (0, c_{\min})$ at $+\infty$ that stays inside `inRegionR n` for all
$\xi \in \mathbb{R}$. -/
theorem exists_perturbedHeteroclinicOrbit_of_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → ℝ × ℝ, IsHeteroclinicSolUW n ε γ ∧ ∀ ξ : ℝ, inRegionR n (γ ξ) := by
  obtain ⟨μ₂, μ₁, δ₁, hμ₂_pos, hμ₂_lt_μ₁, _, hδ₁_pos, hδ₁_half, h_wedge_R, h_low, h_high⟩ :=
    exists_unstable_wedge_params hn hε
  have hc : 0 < minWaveSpeed n := minWaveSpeed_pos n
  let R : ℝ := max 4 (2 + minWaveSpeed n + μ₁ * (δ₁ + 1) + 1)
  have hR_pos : 0 < R := by dsimp only [R]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨K, hcut_lip, hcut_sol⟩ := exists_global_cutoff_sol n ε R hR_pos
  let p₀ : ℝ → ℝ × ℝ := fun θ ↦ (1 - δ₁, minWaveSpeed n - ((1 - θ) * μ₂ + θ * μ₁) * δ₁)
  have hp₀_ball : ∀ θ ∈ Icc (0 : ℝ) 1, p₀ θ ∈ ball (0 : ℝ × ℝ) R := fun θ hθ ↦ by
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    have hmix_nn : 0 ≤ ((1 - θ) * μ₂ + θ * μ₁) * δ₁ :=
      mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hμ₂_pos.le)
        (mul_nonneg hθ.1 (le_trans hμ₂_pos.le hμ₂_lt_μ₁.le))) hδ₁_pos.le
    have hmix_le : ((1 - θ) * μ₂ + θ * μ₁) * δ₁ ≤ μ₁ * δ₁ :=
      mul_le_mul_of_nonneg_right (by nlinarith [hθ.1, hθ.2, hμ₂_lt_μ₁]) hδ₁_pos.le
    have hR1 : (1 : ℝ) < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hR2 : minWaveSpeed n + μ₁ * (δ₁ + 1) + 1 < R := by
      dsimp only [R]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hex_sol : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ γ : ℝ → ℝ × ℝ,
      γ 0 = p₀ θ ∧ (∀ t : ℝ, γ t ∈ closedBall (0 : ℝ × ℝ) (R + 1)) ∧
      IsIntegralCurve γ (fun _ ↦ cutoffPertField n ε R) :=
    fun θ hθ ↦ hcut_sol (p₀ θ) (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall (hp₀_ball θ hθ)))
  let γ_fun : ℝ → ℝ → ℝ × ℝ := fun θ ↦
    if hθ : θ ∈ Icc (0 : ℝ) 1 then (hex_sol θ hθ).choose else fun _ ↦ (0, 0)
  have hγ_prop : ∀ θ ∈ Icc (0 : ℝ) 1, γ_fun θ 0 = p₀ θ ∧
      (∀ t : ℝ, γ_fun θ t ∈ closedBall (0 : ℝ × ℝ) (R + 1)) ∧
      IsIntegralCurve (γ_fun θ) (fun _ ↦ cutoffPertField n ε R) := fun θ hθ ↦ by
    dsimp only [γ_fun]; split_ifs; exact (hex_sol θ hθ).choose_spec
  have h_unif : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Icc 0 1 → θ₂ ∈ Icc 0 1 → ∀ {t s : ℝ},
      t ≤ s → s ≤ 0 →
      dist (γ_fun θ₁ s) (γ_fun θ₂ s) ≤
        |(θ₁ - θ₂)| * ((μ₁ - μ₂) * δ₁) * Real.exp ((K : ℝ) * (-t)) := by
    intro θ₁ θ₂ hθ₁ hθ₂ t s hts hs0
    have hβ_ic : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ u : ℝ,
        HasDerivAt (fun w ↦ γ_fun θ (-w)) (-cutoffPertField n ε R (γ_fun θ (-u))) u :=
      fun θ hθ u ↦ by
        have hd := ((hγ_prop θ hθ).2.2 (-u)).scomp u (hasDerivAt_neg u)
        simpa [Function.comp_def, smul_eq_mul, neg_one_smul] using hd
    have hdist_u := dist_le_forward_of_isIntegralCurve hcut_lip.neg (neg_nonneg.mpr hs0)
      (fun u _ ↦ (hβ_ic θ₁ hθ₁ u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hβ_ic θ₁ hθ₁ u).hasDerivWithinAt)
      (fun u _ ↦ (hγ_prop θ₁ hθ₁).2.1 (-u))
      (fun u _ ↦ (hβ_ic θ₂ hθ₂ u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hβ_ic θ₂ hθ₂ u).hasDerivWithinAt)
      (fun u _ ↦ (hγ_prop θ₂ hθ₂).2.1 (-u))
    have hp_dist : dist (γ_fun θ₁ 0) (γ_fun θ₂ 0) = |θ₁ - θ₂| * ((μ₁ - μ₂) * δ₁) := by
      rw [(hγ_prop θ₁ hθ₁).1, (hγ_prop θ₂ hθ₂).1, Prod.dist_eq, dist_self, max_eq_right
        dist_nonneg, Real.dist_eq]
      have hdiff : (minWaveSpeed n - ((1 - θ₁) * μ₂ + θ₁ * μ₁) * δ₁) -
          (minWaveSpeed n - ((1 - θ₂) * μ₂ + θ₂ * μ₁) * δ₁) =
          -(θ₁ - θ₂) * ((μ₁ - μ₂) * δ₁) := by ring
      rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hδ₁_pos.le)]
    have hexp_le : Real.exp ((K : ℝ) * (-s)) ≤ Real.exp ((K : ℝ) * (-t)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hts) K.coe_nonneg)
    have h1 := hdist_u
    simp only [neg_zero, neg_neg] at h1
    rw [hp_dist] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  let B_low : Set ℝ := { θ | InLowerExitRay n μ₁ μ₂ δ₁ R (γ_fun θ) }
  let B_high : Set ℝ := { θ | InUpperExitRay n μ₁ μ₂ δ₁ R (γ_fun θ) }
  have h0_in_low : (0 : ℝ) ∈ B_low := by
    have hθ0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hγ0_ic := (hγ_prop 0 hθ0).2.2
    have hγ0_at0 : γ_fun 0 0 = p₀ 0 := (hγ_prop 0 hθ0).1
    have hball0 : γ_fun 0 0 ∈ ball (0 : ℝ × ℝ) R := by rw [hγ0_at0]; exact hp₀_ball 0 hθ0
    have h0_d : HasDerivAt (γ_fun 0) (pertPhaseField2D n ε (γ_fun 0 0)) 0 := by
      have h1 := hγ0_ic 0; dsimp only at h1
      rwa [cutoffPertField_eq_of_mem_closedBall (ball_subset_closedBall hball0)] at h1
    have hx0 : 1 - (γ_fun 0 0).1 = δ₁ := by rw [hγ0_at0]; dsimp only [p₀]; ring
    have hy0 : minWaveSpeed n - (γ_fun 0 0).2 = μ₂ * δ₁ := by
      rw [hγ0_at0]; dsimp only [p₀]; ring
    obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_wedgeUpper n μ₁ δ₁ R hγ0_ic.continuous).mem_nhds
        ⟨by linarith, by linarith,
          by rw [hx0, hy0]; exact mul_lt_mul_of_pos_right hμ₂_lt_μ₁ hδ₁_pos, hball0⟩)
    obtain ⟨t, ht_neg, ht_gt, hg_neg⟩ := exists_left_neg_of_hasDerivAt_pos
      (g := fun s ↦ (minWaveSpeed n - (γ_fun 0 s).2) - μ₂ * (1 - (γ_fun 0 s).1)) hr1_pos
      (by rw [hx0, hy0]; ring) (hasDerivAt_wedgeBoundary h0_d hx0 hy0)
      (h_low δ₁ hδ₁_pos le_rfl)
    refine ⟨t, ht_neg, fun s hs ↦ hr1 ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
    linarith [hs.1]
  have h1_in_high : (1 : ℝ) ∈ B_high := by
    have hθ1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hγ1_ic := (hγ_prop 1 hθ1).2.2
    have hγ1_at0 : γ_fun 1 0 = p₀ 1 := (hγ_prop 1 hθ1).1
    have hball1 : γ_fun 1 0 ∈ ball (0 : ℝ × ℝ) R := by rw [hγ1_at0]; exact hp₀_ball 1 hθ1
    have h1_d : HasDerivAt (γ_fun 1) (pertPhaseField2D n ε (γ_fun 1 0)) 0 := by
      have h1 := hγ1_ic 0; dsimp only at h1
      rwa [cutoffPertField_eq_of_mem_closedBall (ball_subset_closedBall hball1)] at h1
    have hx1 : 1 - (γ_fun 1 0).1 = δ₁ := by rw [hγ1_at0]; dsimp only [p₀]; ring
    have hy1 : minWaveSpeed n - (γ_fun 1 0).2 = μ₁ * δ₁ := by
      rw [hγ1_at0]; dsimp only [p₀]; ring
    obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_wedgeLower n μ₂ δ₁ R hγ1_ic.continuous).mem_nhds
        ⟨by linarith, by linarith,
          by rw [hx1, hy1]; exact mul_lt_mul_of_pos_right hμ₂_lt_μ₁ hδ₁_pos, hball1⟩)
    obtain ⟨t, ht_neg, ht_gt, hg_pos⟩ := exists_left_pos_of_hasDerivAt_neg
      (g := fun s ↦ (minWaveSpeed n - (γ_fun 1 s).2) - μ₁ * (1 - (γ_fun 1 s).1)) hr1_pos
      (by rw [hx1, hy1]; ring) (hasDerivAt_wedgeBoundary h1_d hx1 hy1)
      (h_high δ₁ hδ₁_pos le_rfl)
    refine ⟨t, ht_neg, fun s hs ↦ hr1 ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
    linarith [hs.1]
  obtain ⟨θStar, hθStar_oo, hnot_low, hnot_high⟩ := exists_param_not_low_not_high
    (shooting_low_open hμ₂_pos hμ₂_lt_μ₁ hδ₁_pos (fun θ hθ ↦ (hγ_prop θ hθ).2.2.continuous) h_unif)
    (shooting_high_open hμ₂_pos hμ₂_lt_μ₁ hδ₁_pos (fun θ hθ ↦ (hγ_prop θ hθ).2.2.continuous) h_unif)
    (fun _ ⟨h1, h2⟩ ↦ disjoint_exitRays h1 h2) h0_in_low h1_in_high
  have hθStar_mem : θStar ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθStar_oo
  let γ_bwd : ℝ → ℝ × ℝ := γ_fun θStar
  have hγ_bwd0 : γ_bwd 0 = p₀ θStar := (hγ_prop θStar hθStar_mem).1
  have hγ_bwd_ic : IsIntegralCurve γ_bwd (fun _ ↦ cutoffPertField n ε R) :=
    (hγ_prop θStar hθStar_mem).2.2
  let W_wedge : Set (ℝ × ℝ) := { p | 0 ≤ 1 - p.1 ∧ 1 - p.1 ≤ δ₁ ∧
    μ₂ * (1 - p.1) ≤ minWaveSpeed n - p.2 ∧ minWaveSpeed n - p.2 ≤ μ₁ * (1 - p.1) }
  have hW_ball : ∀ p ∈ W_wedge, p ∈ ball (0 : ℝ × ℝ) R := fun ⟨U, W⟩ ⟨hx0, hx1, hy2, hy1⟩ ↦ by
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    have hR1 : (1 : ℝ) < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hR2 : minWaveSpeed n + μ₁ * (δ₁ + 1) + 1 < R := by
      dsimp only [R]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hy0 : 0 ≤ minWaveSpeed n - W := le_trans (mul_nonneg hμ₂_pos.le hx0) hy2
    have hy_le : minWaveSpeed n - W ≤ μ₁ * δ₁ :=
      hy1.trans (mul_le_mul_of_nonneg_left hx1 (by linarith))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hW_closed : IsClosed W_wedge := by
    rw [show W_wedge = {p : ℝ × ℝ | 0 ≤ 1 - p.1} ∩ ({p | 1 - p.1 ≤ δ₁} ∩
        ({p | μ₂ * (1 - p.1) ≤ minWaveSpeed n - p.2} ∩
          {p | minWaveSpeed n - p.2 ≤ μ₁ * (1 - p.1)})) from by
      ext p; simp only [W_wedge, mem_inter_iff, mem_ofPred_eq]]
    exact (isClosed_le continuous_const (continuous_const.sub continuous_fst)).inter
      ((isClosed_le (continuous_const.sub continuous_fst) continuous_const).inter
        ((isClosed_le (continuous_const.mul (continuous_const.sub continuous_fst))
          (continuous_const.sub continuous_snd)).inter
          (isClosed_le (continuous_const.sub continuous_snd)
            (continuous_const.mul (continuous_const.sub continuous_fst)))))
  have hlt_mix1 : μ₂ < (1 - θStar) * μ₂ + θStar * μ₁ := by
    have h1 : 0 < θStar * (μ₁ - μ₂) := mul_pos hθStar_oo.1 (sub_pos.mpr hμ₂_lt_μ₁)
    linarith [show (1 - θStar) * μ₂ + θStar * μ₁ = μ₂ + θStar * (μ₁ - μ₂) by ring]
  have hlt_mix2 : (1 - θStar) * μ₂ + θStar * μ₁ < μ₁ := by
    have h1 : 0 < (1 - θStar) * (μ₁ - μ₂) :=
      mul_pos (sub_pos.mpr hθStar_oo.2) (sub_pos.mpr hμ₂_lt_μ₁)
    linarith [show (1 - θStar) * μ₂ + θStar * μ₁ = μ₁ - (1 - θStar) * (μ₁ - μ₂) by ring]
  have hpStar_strict : μ₂ * (1 - (γ_bwd 0).1) < minWaveSpeed n - (γ_bwd 0).2 ∧
      minWaveSpeed n - (γ_bwd 0).2 < μ₁ * (1 - (γ_bwd 0).1) := by
    have hx0 : 1 - (1 - δ₁) = δ₁ := by ring
    have hy0 : minWaveSpeed n - (minWaveSpeed n - ((1 - θStar) * μ₂ + θStar * μ₁) * δ₁) =
        ((1 - θStar) * μ₂ + θStar * μ₁) * δ₁ := by ring
    rw [hγ_bwd0]; dsimp only [p₀]; rw [hx0, hy0]
    exact ⟨mul_lt_mul_of_pos_right hlt_mix1 hδ₁_pos, mul_lt_mul_of_pos_right hlt_mix2 hδ₁_pos⟩
  have hpStar_mem_R : inRegionR n (γ_bwd 0) := by
    have hx0 : 1 - (γ_bwd 0).1 = δ₁ := by rw [hγ_bwd0]; dsimp only [p₀]; ring
    exact h_wedge_R (γ_bwd 0).1 (γ_bwd 0).2 (by linarith) (by linarith)
      hpStar_strict.1.le hpStar_strict.2.le
  have hq_ball : equilQMinus n ∈ closedBall (0 : ℝ × ℝ) R := by
    rw [mem_closedBall, dist_zero_right, equilQMinus_def, Prod.norm_def, max_le_iff]
    have hR1 : (1 : ℝ) ≤ R := le_trans (by norm_num) (le_max_left _ _)
    have hprod_nn : 0 ≤ μ₁ * (δ₁ + 1) := mul_nonneg (lt_trans hμ₂_pos hμ₂_lt_μ₁).le (by linarith)
    have hR2 : minWaveSpeed n ≤ R := le_trans (by linarith) (le_max_right _ _)
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg hc.le]
    exact ⟨hR1, hR2⟩
  have hγ_bwd_in_W : ∀ t : ℝ, t ≤ 0 → γ_bwd t ∈ W_wedge :=
    backward_stays_in_wedge hμ₂_pos hμ₂_lt_μ₁ hδ₁_pos hδ₁_half h_low h_high hcut_lip hq_ball
      (Or.inr ⟨θStar, hθStar_oo, hγ_bwd0⟩) (hγ_prop θStar hθStar_mem).2.1 hγ_bwd_ic
      hW_ball hW_closed hpStar_strict hnot_low hnot_high
  have hγ_bwd_deriv : ∀ t : ℝ, t ≤ 0 → HasDerivAt γ_bwd (pertPhaseField2D n ε (γ_bwd t)) t :=
    fun t ht ↦ by
      have h1 := hγ_bwd_ic t; dsimp only at h1
      rwa [cutoffPertField_eq_of_mem_closedBall (ball_subset_closedBall
        (hW_ball _ (hγ_bwd_in_W t ht)))] at h1
  have hγ_bwd_x_pos : ∀ t : ℝ, t ≤ 0 → 0 < 1 - (γ_bwd t).1 := fun t ht ↦
    lt_of_le_of_ne (hγ_bwd_in_W t ht).1 fun hx0 ↦
      eq_equilQMinus_impossible ht hx0.symm (hγ_bwd_in_W t ht).2.2.1 (hγ_bwd_in_W t ht).2.2.2
        hcut_lip hγ_bwd_ic (hγ_prop θStar hθStar_mem).2.1 hq_ball
        (by rw [hγ_bwd0]) hδ₁_pos
  have hγ_bwd_R : ∀ t : ℝ, t ≤ 0 → inRegionR n (γ_bwd t) := fun t ht ↦
    have hW := hγ_bwd_in_W t ht
    h_wedge_R _ _ (hγ_bwd_x_pos t ht) hW.2.1 hW.2.2.1 hW.2.2.2
  have hγ_bwd_bot : Tendsto γ_bwd atBot (𝓝 (equilQMinus n)) :=
    backward_wedge_tendsto_equilQMinus hμ₂_pos hμ₂_lt_μ₁ hδ₁_half
      (by rw [hγ_bwd0]; dsimp only [p₀]; ring) hγ_bwd_deriv
      (fun t ht ↦ ⟨hγ_bwd_x_pos t ht, (hγ_bwd_in_W t ht).2⟩)
  obtain ⟨γ_fwd, hfwd0, hfwdR, hfwd_d, hfwd_ic⟩ :=
    exists_forward_sol_inRegionR hn hε hpStar_mem_R
  have hfwd_top : Tendsto γ_fwd atTop (𝓝 (equilQPlus n)) :=
    tendsto_equilQPlus_of_forward_inRegionR hn hε hfwdR hfwd_ic
  let γ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ 0 then γ_bwd t else γ_fwd t
  obtain ⟨hγ_ic, hle, hge⟩ := glue_backward_forward hfwd0.symm
    (fun t (ht : t < 0) ↦ (hγ_bwd_deriv t ht.le).hasDerivWithinAt)
    (hγ_bwd_deriv 0 le_rfl).hasDerivWithinAt hfwd_ic (hfwd_d 0 le_rfl)
  refine ⟨γ, ⟨hγ_ic, ?_, ?_⟩, fun ξ ↦ ?_⟩
  · refine hγ_bwd_bot.congr' (eventually_atBot.mpr ⟨0, fun t ht ↦ (hle t ht).symm⟩)
  · refine hfwd_top.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hge t ht).symm⟩)
  · dsimp only [γ]
    split_ifs with ht
    · exact hγ_bwd_R ξ ht
    · exact hfwdR ξ (le_of_not_ge ht)

/-- Small-perturbation existence of a perturbed heteroclinic orbit: for every $n \ge 1$ there exists
$\varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$, `pertPhaseField2D n ε`
admits a heteroclinic orbit connecting $Q^-$ and $Q^+$ inside `inRegionR n`. -/
theorem exists_perturbedHeteroclinicOrbit {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ γ : ℝ → ℝ × ℝ, IsHeteroclinicSolUW n ε γ ∧ ∀ ξ : ℝ, inRegionR n (γ ξ) :=
  ⟨1, zero_lt_one, fun _ hε ↦ exists_perturbedHeteroclinicOrbit_of_pos hn hε.1⟩

end Papers.arxiv_2608_23489
