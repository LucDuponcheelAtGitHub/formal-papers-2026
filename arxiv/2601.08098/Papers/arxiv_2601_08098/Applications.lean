module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Philip Korman, "Generalized Pohozhaev's identity for radial solutions of
p-Laplace equations", arXiv:2601.08098 (v1), https://arxiv.org/abs/2601.08098
(Georgian Math. J. 30 (2023), no. 2, 263-267).
Original paper copyright (c) 2026 Philip Korman. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_08098.PLaplaceIdentity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2 Three-Dimensional Reduction and Non-Existence Theorems

This module formalizes the three-dimensional ($n = 3$) reduction of Theorem 1.1, Example 1,
and Remark 1 from Section 2 of `arXiv:2601.08098v1` (`p-Pohozhaev5.tex`):

1. For $n = 3$ and $\psi \in C^3[0, 1]$ with $\psi(0) = 0$, $L[\psi](0) = 0$ and
   $\frac{d}{dr} L[\psi](r) = r^2 \psi'''(r)$, simplifying equation `(1.5)` via integration
   by parts (`pohozhaev_laplace_dim3`).
2. **Example 1** (`p-Pohozhaev5.tex:140-167`): for $p \ge 5$ and $\lambda \in (0, \pi^2 / 4]$,
   choosing $\psi(r) = \sin(2 \sqrt{\lambda} r)$ proves that
   $u'' + \frac{2}{r} u' + \lambda u + u \lvert u \rvert^{p - 1} = 0$ on $(0, 1)$,
   $u'(0) = u(1) = 0$, has no non-trivial $C^2[0, 1]$ solutions
   (`eq_zero_of_radial_semilinear_dim3`).
3. **Remark 1** (`p-Pohozhaev5.tex:173`): the same non-existence conclusion holds for
   $f(u) = \lambda u + u \lvert u \rvert^{p - 1} + u \lvert u \rvert^{q - 1}$ with
   $q > p \ge 5$ (`eq_zero_of_radial_double_power_dim3`).

## Main declarations

* `Papers.arxiv_2601_08098.hasDerivAt_eulerOperatorLaplace_dim3`:
  $\frac{d}{dr} L[\psi](r) = r^2 \psi'''(r)$ on $(0, 1)$.
* `Papers.arxiv_2601_08098.neg_integral_mul_deriv_eulerOperatorLaplace_dim3`:
  $-\int_0^1 u u' L[\psi]\,dr = \frac{1}{2} \int_0^1 u^2 \psi''' r^2\,dr$.
* `Papers.arxiv_2601_08098.pohozhaev_laplace_dim3`: simplified $n = 3$ Pohozhaev identity.
* `Papers.arxiv_2601_08098.pohozhaev_semilinear_power_dim3`: Example 1 integral identity.
* `Papers.arxiv_2601_08098.sin_sub_gamma_mul_cos_pos`: trigonometric inequality
  $\sin \theta - \gamma \theta \cos \theta \ge \gamma (\sin \theta - \theta \cos \theta) > 0$.
* `Papers.arxiv_2601_08098.eq_zero_of_radial_semilinear_dim3`: Example 1 non-existence.
* `Papers.arxiv_2601_08098.eq_zero_of_radial_double_power_dim3`: Remark 1 non-existence.

## Source correspondence

* `p-Pohozhaev5.tex:130-137`: $n = 3$ simplification (`eulerOperatorLaplace_dim3_zero`,
  `hasDerivAt_eulerOperatorLaplace_dim3`, `neg_integral_mul_deriv_eulerOperatorLaplace_dim3`,
  `pohozhaev_laplace_dim3`).
* `p-Pohozhaev5.tex:140-167`: Example 1 (`primitiveF_semilinear_power`,
  `pohozhaev_semilinear_power_dim3`, `sin_sub_mul_cos_pos`, `sin_sub_gamma_mul_cos_pos`,
  `eq_zero_of_radial_semilinear_dim3`).
* `p-Pohozhaev5.tex:173`: Remark 1 (`eq_zero_of_radial_double_power_dim3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_08098

open Set Filter Topology intervalIntegral MeasureTheory

/-! ### Measure and Positivity Helpers on $[0, 1]$ -/

private theorem ae_restrict_Ioo_uIoc :
    ∀ᵐ r ∂(volume.restrict (uIoc (0 : ℝ) 1)), r ∈ Ioo (0 : ℝ) 1 := by
  rw [uIoc_of_le zero_le_one]
  have h1 : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [compl_mem_ae_iff, Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h1] with r hr1 hr2
  exact ⟨hr1.1, lt_of_le_of_ne hr1.2 hr2⟩

private theorem ae_imp_Ioo_uIoc :
    ∀ᵐ r ∂volume, r ∈ uIoc (0 : ℝ) 1 → r ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
    rw [compl_mem_ae_iff]
    simp
  filter_upwards [h1] with r hr_ne hmem
  rw [uIoc_of_le zero_le_one] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hr_ne⟩

/-- Strictly positive integral of a continuous non-negative function on $[0, 1]$ that is
strictly positive at an interior point $r_0 \in (0, 1)$. -/
theorem integral_pos_of_nonneg_of_pos_at {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ g r)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hg_pos : 0 < g r₀) :
    0 < ∫ r in (0 : ℝ)..1, g r := by
  have hg_at : ContinuousAt g r₀ := hg_cont.continuousAt (Icc_mem_nhds hr₀.1 hr₀.2)
  have hev : ∀ᶠ r in 𝓝 r₀, r ∈ Ioo (0 : ℝ) 1 ∧ g r₀ / 2 ≤ g r := by
    have hlt : g r₀ / 2 < g r₀ := half_lt_self hg_pos
    filter_upwards [Ioo_mem_nhds hr₀.1 hr₀.2, hg_at.eventually (le_mem_nhds hlt)] with r hr1 hr2
    exact ⟨hr1, hr2⟩
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set δ := min (ε / 2) (min (r₀ / 2) ((1 - r₀) / 2))
  have hδ_pos : 0 < δ := by
    refine lt_min (half_pos hε) (lt_min (half_pos hr₀.1) ?_)
    linarith [hr₀.2]
  set a := r₀ - δ
  set b := r₀ + δ
  have ha0 : 0 ≤ a := by
    have : δ ≤ r₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [hr₀.1]
  have hab : a < b := by linarith
  have hb1 : b ≤ 1 := by
    have : δ ≤ (1 - r₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [hr₀.2]
  have hint_0a : IntervalIntegrable g volume 0 a :=
    (hg_cont.mono (Icc_subset_Icc_right (le_trans (le_of_lt hab) hb1))).intervalIntegrable_of_Icc
      ha0
  have hint_ab : IntervalIntegrable g volume a b :=
    (hg_cont.mono (Icc_subset_Icc ha0 hb1)).intervalIntegrable_of_Icc (le_of_lt hab)
  have hint_b1 : IntervalIntegrable g volume b 1 :=
    (hg_cont.mono (Icc_subset_Icc_left (le_trans ha0 (le_of_lt hab)))).intervalIntegrable_of_Icc
      hb1
  have hint_0b : IntervalIntegrable g volume 0 b := hint_0a.trans hint_ab
  have hsplit1 : (∫ r in (0 : ℝ)..1, g r) = (∫ r in (0 : ℝ)..b, g r) + ∫ r in b..1, g r :=
    (integral_add_adjacent_intervals hint_0b hint_b1).symm
  have hsplit2 : (∫ r in (0 : ℝ)..b, g r) = (∫ r in (0 : ℝ)..a, g r) + ∫ r in a..b, g r :=
    (integral_add_adjacent_intervals hint_0a hint_ab).symm
  have hg_nn_icc : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ g r := by
    intro r hr
    by_cases hr_end : r = 0 ∨ r = 1
    · rcases hr_end with rfl | rfl
      · have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
          refine (hg_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_left ?_
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
          exact Ioo_subset_Icc_self hs
        exact ge_of_tendsto hlim (Eventually.mp (Ioo_mem_nhdsGT zero_lt_one)
          (Eventually.of_forall fun s hs ↦ hg_nn s hs))
      · have hlim : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := by
          refine (hg_cont 1 (right_mem_Icc.mpr zero_le_one)).mono_left ?_
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
          exact Ioo_subset_Icc_self hs
        exact ge_of_tendsto hlim (Eventually.mp (Ioo_mem_nhdsLT zero_lt_one)
          (Eventually.of_forall fun s hs ↦ hg_nn s hs))
    · push Not at hr_end
      exact hg_nn r ⟨lt_of_le_of_ne hr.1 hr_end.1.symm, lt_of_le_of_ne hr.2 hr_end.2⟩
  have h0a_nn : 0 ≤ ∫ r in (0 : ℝ)..a, g r :=
    integral_nonneg ha0 fun r hr ↦
      hg_nn_icc r ⟨hr.1, le_trans hr.2 (le_trans (le_of_lt hab) hb1)⟩
  have hb1_nn : 0 ≤ ∫ r in b..1, g r :=
    integral_nonneg hb1 fun r hr ↦
      hg_nn_icc r ⟨le_trans ha0 (le_trans (le_of_lt hab) hr.1), hr.2⟩
  have hab_lb : (b - a) * (g r₀ / 2) ≤ ∫ r in a..b, g r := by
    have hconst : (∫ _ in a..b, g r₀ / 2) = (b - a) * (g r₀ / 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine integral_mono_on (le_of_lt hab) intervalIntegrable_const hint_ab ?_
    intro r hr
    have hdist : dist r r₀ < ε := by
      rw [Real.dist_eq]
      have hδ_le : δ ≤ ε / 2 := min_le_left _ _
      have habs : |r - r₀| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      linarith
    exact (hball hdist).2
  have hab_pos : 0 < (b - a) * (g r₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hg_pos)
  linarith

/-! ### Three-Dimensional ($n = 3$) Simplification (`p-Pohozhaev5.tex:130-137`) -/

/-- For $n = 3$ and $\psi(0) = 0$, the Euler operator satisfies $L[\psi](0) = 0$. -/
theorem eulerOperatorLaplace_dim3_zero {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0) :
    eulerOperatorLaplace 3 ψ 0 = 0 := by
  simp [hψ0]

/-- Third-derivative identity $\frac{d}{dr} L[\psi](r) = r^2 \psi'''(r)$ on $(0, 1)$ in
dimension $n = 3$ for $\psi \in C^3[0, 1]$. -/
theorem hasDerivAt_eulerOperatorLaplace_dim3 {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 3 ψ (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (eulerOperatorLaplace 3 ψ) (r ^ 2 * deriv (deriv (deriv ψ)) r) r := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hψ2 : ContDiffOn ℝ 2 ψ (Icc 0 1) := hψ.of_le (by norm_num)
  have hg2 : ContDiffOn ℝ 2 (derivWithin ψ (Icc 0 1)) (Icc 0 1) :=
    hψ.derivWithin hs (by norm_num)
  have hg1 : ContDiffOn ℝ 1 (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
    hg2.derivWithin hs (by norm_num)
  have hd_psi : HasDerivAt ψ (deriv ψ r) r :=
    (differentiableAt_of_contDiffOn_Icc (by norm_num) hψ2 hr).hasDerivAt
  have hd_dpsi : HasDerivAt (deriv ψ) (deriv (deriv ψ) r) r := by
    have h := hasDerivAt_deriv_of_contDiffOn_two hψ2 hr
    exact h.congr_deriv h.deriv.symm
  have hd_ddpsi : HasDerivAt (deriv (deriv ψ)) (deriv (deriv (deriv ψ)) r) r := by
    have hev : derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) =ᶠ[𝓝 r] deriv (deriv ψ) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs_mem
      exact (hasDerivAt_deriv_of_contDiffOn_two hψ2 hs_mem).deriv.symm
    have hd_w : DifferentiableAt ℝ (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) r :=
      differentiableAt_of_contDiffOn_Icc le_rfl hg1 hr
    have h := hd_w.hasDerivAt.congr_of_eventuallyEq hev.symm
    exact h.congr_deriv h.deriv.symm
  have hd_term1 := (hasDerivAt_pow 2 r).mul hd_ddpsi
  have hd_term2 := ((hasDerivAt_id r).const_mul ((3 : ℝ) - 1)).mul hd_dpsi
  have hd_term3 := hd_psi.const_mul ((3 : ℝ) - 1)
  have hd_all := (hd_term1.sub hd_term2).add hd_term3
  change HasDerivAt (eulerOperatorLaplace 3 ψ) _ r at hd_all
  refine hd_all.congr_deriv ?_
  dsimp only [id]
  ring

/-- Integration-by-parts identity $-\int_0^1 u(r) u'(r) L[\psi](r)\,dr =
\frac{1}{2} \int_0^1 u(r)^2 \psi'''(r) r^2\,dr$ for $n = 3$, $u \in C^2[0, 1]$ with $u(1) = 0$,
and $\psi \in C^3[0, 1]$ with $\psi(0) = 0$. -/
theorem neg_integral_mul_deriv_eulerOperatorLaplace_dim3 {u ψ : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc 0 1)) (hu1 : u 1 = 0)
    (hψ : ContDiffOn ℝ 3 ψ (Icc 0 1)) (hψ0 : ψ 0 = 0) :
    -(∫ r in (0 : ℝ)..1, u r * deriv u r * eulerOperatorLaplace 3 ψ r) =
      (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2 := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hψ2 : ContDiffOn ℝ 2 ψ (Icc 0 1) := hψ.of_le (by norm_num)
  have hg2 : ContDiffOn ℝ 2 (derivWithin ψ (Icc 0 1)) (Icc 0 1) :=
    hψ.derivWithin hs (by norm_num)
  have hg1 : ContDiffOn ℝ 1 (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
    hg2.derivWithin hs (by norm_num)
  set D3w : ℝ → ℝ := derivWithin (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1)
  have hc_D3w : ContinuousOn D3w (Icc 0 1) := hg1.continuousOn_derivWithin hs le_rfl
  have hev_D3 : ∀ r ∈ Ioo (0 : ℝ) 1, deriv (deriv (deriv ψ)) r = D3w r := by
    intro r hr
    have hev : deriv (deriv ψ) =ᶠ[𝓝 r] derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs_mem
      exact (hasDerivAt_deriv_of_contDiffOn_two hψ2 hs_mem).deriv
    rw [hev.deriv_eq, ← derivWithin_Icc_eq_deriv_of_mem_Ioo _ hr]
  set E2w : ℝ → ℝ := fun r ↦
    r ^ 2 * derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) r -
      2 * r * derivWithin ψ (Icc 0 1) r + 2 * ψ r
  have hc_dψ : ContinuousOn (derivWithin ψ (Icc 0 1)) (Icc 0 1) :=
    hψ2.continuousOn_derivWithin hs (by norm_num)
  have hc_ddψ : ContinuousOn (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
    hg2.continuousOn_derivWithin hs (by norm_num)
  have hc_E2w : ContinuousOn E2w (Icc 0 1) := by
    have h := (((continuousOn_pow 2).mul hc_ddψ).sub
      (((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id).mul hc_dψ)).add
      ((continuousOn_const (c := (2 : ℝ))).mul hψ.continuousOn)
    exact h.congr (fun r _ ↦ rfl)
  have heq_E2 : ∀ r ∈ Ioo (0 : ℝ) 1, eulerOperatorLaplace 3 ψ r = E2w r := by
    intro r hr
    rw [eulerOperatorLaplace_def, (hasDerivAt_deriv_of_contDiffOn_two hψ2 hr).deriv,
      ← derivWithin_Icc_eq_deriv_of_mem_Ioo ψ hr]
    ring
  have hint_lhs : IntervalIntegrable
      (fun r ↦ u r * deriv u r * eulerOperatorLaplace 3 ψ r) volume 0 1 := by
    have hc_icc : ContinuousOn
        (fun r ↦ u r * derivWithin u (Icc 0 1) r * E2w r) (Icc 0 1) :=
      (hu.continuousOn.mul (hu.continuousOn_derivWithin hs (by norm_num))).mul hc_E2w
    refine (hc_icc.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    filter_upwards [ae_restrict_Ioo_uIoc] with r hr_ioo
    rw [derivWithin_Icc_eq_deriv_of_mem_Ioo u hr_ioo, heq_E2 r hr_ioo]
  have hint_rhs : IntervalIntegrable
      (fun r ↦ u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2) volume 0 1 := by
    have hc_icc : ContinuousOn (fun r ↦ u r ^ 2 * D3w r * r ^ 2) (Icc 0 1) :=
      ((hu.continuousOn.pow 2).mul hc_D3w).mul (continuousOn_pow 2)
    refine (hc_icc.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    filter_upwards [ae_restrict_Ioo_uIoc] with r hr_ioo
    rw [hev_D3 r hr_ioo]
  set A : ℝ → ℝ := fun r ↦ -(1 / 2 : ℝ) * u r ^ 2 * eulerOperatorLaplace 3 ψ r
  have hd_A : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt A
        (-(u r * deriv u r * eulerOperatorLaplace 3 ψ r) -
          (1 / 2 : ℝ) * (u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2)) r := by
    intro r hr
    have hd_u : HasDerivAt u (deriv u r) r :=
      (differentiableAt_of_contDiffOn_Icc (by norm_num) hu hr).hasDerivAt
    have hd_u2 : HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * u s ^ 2) (-(u r * deriv u r)) r := by
      have h := (hd_u.pow 2).const_mul (-(1 / 2 : ℝ))
      change HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * u s ^ 2) _ r at h
      refine h.congr_deriv ?_
      ring
    have hd_L := hasDerivAt_eulerOperatorLaplace_dim3 hψ hr
    have h := hd_u2.mul hd_L
    change HasDerivAt A _ r at h
    refine h.congr_deriv ?_
    ring
  have hA0 : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    have hgt_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs_mem
      exact Ioo_subset_Icc_self hs_mem
    have hc_A_w : ContinuousOn (fun r ↦ -(1 / 2 : ℝ) * u r ^ 2 * E2w r) (Icc 0 1) :=
      (continuousOn_const.mul (hu.continuousOn.pow 2)).mul hc_E2w
    have hlim_w : Tendsto (fun r ↦ -(1 / 2 : ℝ) * u r ^ 2 * E2w r) (𝓝[>] 0)
        (𝓝 (-(1 / 2 : ℝ) * u 0 ^ 2 * E2w 0)) :=
      (hc_A_w 0 (left_mem_Icc.mpr zero_le_one)).mono_left hgt_le
    have hval0 : -(1 / 2 : ℝ) * u 0 ^ 2 * E2w 0 = 0 := by
      simp [E2w, hψ0]
    rw [hval0] at hlim_w
    refine hlim_w.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs_mem
    dsimp only [A]
    rw [heq_E2 s hs_mem]
  have hA1 : Tendsto A (𝓝[<] 1) (𝓝 0) := by
    have hlt_le : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 := by
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs_mem
      exact Ioo_subset_Icc_self hs_mem
    have hc_A_w : ContinuousOn (fun r ↦ -(1 / 2 : ℝ) * u r ^ 2 * E2w r) (Icc 0 1) :=
      (continuousOn_const.mul (hu.continuousOn.pow 2)).mul hc_E2w
    have hlim_w : Tendsto (fun r ↦ -(1 / 2 : ℝ) * u r ^ 2 * E2w r) (𝓝[<] 1)
        (𝓝 (-(1 / 2 : ℝ) * u 1 ^ 2 * E2w 1)) :=
      (hc_A_w 1 (right_mem_Icc.mpr zero_le_one)).mono_left hlt_le
    have hval1 : -(1 / 2 : ℝ) * u 1 ^ 2 * E2w 1 = 0 := by
      simp [hu1]
    rw [hval1] at hlim_w
    refine hlim_w.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs_mem
    dsimp only [A]
    rw [heq_E2 s hs_mem]
  have hint_neg : IntervalIntegrable
      (fun r ↦ -(u r * deriv u r * eulerOperatorLaplace 3 ψ r)) volume 0 1 :=
    hint_lhs.neg
  have hint_half : IntervalIntegrable
      (fun r ↦ (1 / 2 : ℝ) * (u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2)) volume 0 1 :=
    hint_rhs.const_mul (1 / 2 : ℝ)
  have hint_A' : IntervalIntegrable
      (fun r ↦ -(u r * deriv u r * eulerOperatorLaplace 3 ψ r) -
        (1 / 2 : ℝ) * (u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2)) volume 0 1 :=
    hint_neg.sub hint_half
  have hftc := integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd_A hint_A' hA0 hA1
  have hsplit := intervalIntegral.integral_sub hint_neg hint_half
  change (∫ r in (0 : ℝ)..1,
      -(u r * deriv u r * eulerOperatorLaplace 3 ψ r) -
        (1 / 2 : ℝ) * (u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2)) = _ at hsplit
  rw [sub_zero, hsplit, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Simplified generalized Pohozhaev identity in dimension $n = 3$ for $\psi \in C^3[0, 1]$
with $\psi(0) = 0$. -/
theorem pohozhaev_laplace_dim3 {f u ψ : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialLaplaceSolution 3 f u)
    (hψ : ContDiffOn ℝ 3 ψ (Icc 0 1)) (hψ0 : ψ 0 = 0) :
    (∫ r in (0 : ℝ)..1,
        (2 * deriv (fun s ↦ ψ s * s ^ 2) r * primitiveF f (u r) +
          (2 * deriv ψ r * r ^ 2 - deriv (fun s ↦ ψ s * s ^ 2) r) * u r * f (u r) +
          (1 / 2 : ℝ) * u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2)) =
      ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 := by
  have hψ2 : ContDiffOn ℝ 2 ψ (Icc 0 1) := hψ.of_le (by norm_num)
  have hp3 := pohozhaev_laplace (by norm_num : 2 ≤ 3) hf hu hψ2
  have hibp := neg_integral_mul_deriv_eulerOperatorLaplace_dim3 hu.contDiffOn_u hu.eval_one hψ hψ0
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hint_main : IntervalIntegrable
      (fun r ↦ 2 * deriv (fun s ↦ ψ s * s ^ 2) r * primitiveF f (u r) +
        (2 * deriv ψ r * r ^ 2 - deriv (fun s ↦ ψ s * s ^ 2) r) * u r * f (u r)) volume 0 1 := by
    have hc_psipow : ContinuousOn
        (fun r ↦ derivWithin ψ (Icc 0 1) r * r ^ 2 + ψ r * (2 * r)) (Icc 0 1) :=
      ((hψ2.continuousOn_derivWithin hs (by norm_num)).mul (continuousOn_pow 2)).add
        (hψ2.continuousOn.mul (continuousOn_const.mul continuousOn_id))
    have hc_icc : ContinuousOn
        (fun r ↦ 2 * (derivWithin ψ (Icc 0 1) r * r ^ 2 + ψ r * (2 * r)) * primitiveF f (u r) +
          (2 * derivWithin ψ (Icc 0 1) r * r ^ 2 -
              (derivWithin ψ (Icc 0 1) r * r ^ 2 + ψ r * (2 * r))) * u r * f (u r))
        (Icc 0 1) :=
      ((continuousOn_const.mul hc_psipow).mul
        ((continuous_primitiveF hf).comp_continuousOn hu.contDiffOn_u.continuousOn)).add
        (((((continuousOn_const.mul (hψ2.continuousOn_derivWithin hs (by norm_num))).mul
          (continuousOn_pow 2)).sub hc_psipow).mul hu.contDiffOn_u.continuousOn).mul
          (hf.comp_continuousOn hu.contDiffOn_u.continuousOn))
    refine (hc_icc.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    filter_upwards [ae_restrict_Ioo_uIoc] with r hr_ioo
    have hd_psipow : deriv (fun s ↦ ψ s * s ^ 2) r = deriv ψ r * r ^ 2 + ψ r * (2 * r) := by
      have hd_m := (differentiableAt_of_contDiffOn_Icc (by norm_num) hψ2 hr_ioo).hasDerivAt.mul
        (hasDerivAt_pow 2 r)
      change HasDerivAt (fun s ↦ ψ s * s ^ 2) _ r at hd_m
      rw [hd_m.deriv]
      ring
    rw [derivWithin_Icc_eq_deriv_of_mem_Ioo ψ hr_ioo, hd_psipow]
  have hint_L : IntervalIntegrable
      (fun r ↦ u r * deriv u r * eulerOperatorLaplace 3 ψ r) volume 0 1 := by
    have hp_int := intervalIntegrable_pohozhaevIntegrandPLaplace (by norm_num : 1 ≤ 3) hf
      ((isRadialPLaplaceSolution_two_iff 3 f u).mpr hu) hψ2
    have heq_fn : (fun r ↦ u r * deriv u r * eulerOperatorLaplace 3 ψ r) =
        fun r ↦ (2 * deriv (fun s ↦ ψ s * s ^ 2) r * primitiveF f (u r) +
            (2 * deriv ψ r * r ^ 2 - deriv (fun s ↦ ψ s * s ^ 2) r) * u r * f (u r)) -
          pohozhaevIntegrandPLaplace 2 3 f u ψ r := by
      ext r
      rw [pohozhaevIntegrandPLaplace_def]
      simp
      ring
    rw [heq_fn]
    exact hint_main.sub hp_int
  have hint_D3 : IntervalIntegrable
      (fun r ↦ (1 / 2 : ℝ) * u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2) volume 0 1 := by
    set D3w : ℝ → ℝ := derivWithin (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1)
    have hg2 : ContDiffOn ℝ 2 (derivWithin ψ (Icc 0 1)) (Icc 0 1) :=
      hψ.derivWithin hs (by norm_num)
    have hg1 : ContDiffOn ℝ 1 (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
      hg2.derivWithin hs (by norm_num)
    have hc_icc : ContinuousOn (fun r ↦ (1 / 2 : ℝ) * u r ^ 2 * D3w r * r ^ 2) (Icc 0 1) :=
      (((continuousOn_const.mul (hu.contDiffOn_u.continuousOn.pow 2)).mul
        (hg1.continuousOn_derivWithin hs le_rfl)).mul (continuousOn_pow 2))
    refine (hc_icc.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    filter_upwards [ae_restrict_Ioo_uIoc] with r hr_ioo
    have hev : deriv (deriv ψ) =ᶠ[𝓝 r] derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) := by
      filter_upwards [Ioo_mem_nhds hr_ioo.1 hr_ioo.2] with s hs_mem
      exact (hasDerivAt_deriv_of_contDiffOn_two hψ2 hs_mem).deriv
    rw [hev.deriv_eq, ← derivWithin_Icc_eq_deriv_of_mem_Ioo _ hr_ioo]
  have hp3_clean :
      (∫ r in (0 : ℝ)..1,
          (2 * deriv (fun s ↦ ψ s * s ^ 2) r * primitiveF f (u r) +
            (2 * deriv ψ r * r ^ 2 - deriv (fun s ↦ ψ s * s ^ 2) r) * u r * f (u r) -
            u r * deriv u r * eulerOperatorLaplace 3 ψ r)) =
        ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 := by
    simpa using hp3
  rw [intervalIntegral.integral_sub hint_main hint_L] at hp3_clean
  have hD3_pull :
      (∫ r in (0 : ℝ)..1, (1 / 2 : ℝ) * u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2) =
        (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2 := by
    have hfn : (fun r ↦ (1 / 2 : ℝ) * u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2) =
        fun r ↦ (1 / 2 : ℝ) * (u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2) := by
      ext r
      ring
    rw [hfn, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add hint_main hint_D3, hD3_pull, ← hibp]
  linarith

/-! ### Example 1 and Remark 1 (`p-Pohozhaev5.tex:140-173`) -/

/-- Potential evaluation $F(u) = \frac{1}{2} \lambda u^2 + \frac{1}{p + 1} \lvert u \rvert^{p + 1}$
for $f(u) = \lambda u + u \lvert u \rvert^{p - 1}$ with $p > 0$. -/
theorem primitiveF_semilinear_power (lam : ℝ) {p : ℝ} (hp : 0 < p) (u : ℝ) :
    primitiveF (fun t ↦ lam * t + t * |t| ^ (p - 1)) u =
      (1 / 2 : ℝ) * lam * u ^ 2 + (1 / (p + 1)) * |u| ^ (p + 1) := by
  have hp1 : 1 < p + 1 := by linarith
  have hp1_ne : p + 1 ≠ 0 := by linarith
  set G : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * lam * t ^ 2 + (1 / (p + 1)) * |t| ^ (p + 1)
  have hd_G : ∀ t : ℝ, HasDerivAt G (lam * t + t * |t| ^ (p - 1)) t := by
    intro t
    have hd1 := (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * lam)
    have hd2 := (hasDerivAt_abs_rpow hp1 t).const_mul (1 / (p + 1))
    have hd := hd1.add hd2
    change HasDerivAt G _ t at hd
    refine hd.congr_deriv ?_
    rw [pLaplacePhi_def]
    have hexp : p + 1 - 2 = p - 1 := by ring
    rw [hexp]
    field_simp [hp1_ne]
    ring
  have hf_cont : Continuous (fun t ↦ lam * t + t * |t| ^ (p - 1)) := by
    have heq_phi : (fun t ↦ lam * t + t * |t| ^ (p - 1)) =
        fun t ↦ lam * t + pLaplacePhi (p + 1) t := by
      ext t
      rw [pLaplacePhi_def]
      have hexp : p + 1 - 2 = p - 1 := by ring
      rw [hexp]
    rw [heq_phi]
    exact (continuous_const.mul continuous_id).add (continuous_pLaplacePhi hp1)
  have hG0 : G 0 = 0 := by
    simp [G, Real.zero_rpow hp1_ne]
  have hftc := integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_G t) (hf_cont.intervalIntegrable 0 u)
  rw [primitiveF_def, hftc, hG0, sub_zero]

/-- Generalized Pohozhaev identity for three-dimensional radial solutions of
$u'' + \frac{2}{r} u' + \lambda u + u \lvert u \rvert^{p - 1} = 0$ on $(0, 1)$ ($p > 0$):
$\int_0^1 \left(\frac{p + 3}{p + 1} \psi' r^2 - \frac{2(p - 1)}{p + 1} \psi r\right)
\lvert u \rvert^{p + 1}\,dr + \frac{1}{2} \int_0^1 (\psi''' + 4\lambda \psi') u^2 r^2\,dr =
\psi(1) u'(1)^2$. -/
theorem pohozhaev_semilinear_power_dim3 {lam p : ℝ} (hp : 0 < p) {u ψ : ℝ → ℝ}
    (hu : IsRadialLaplaceSolution 3 (fun t ↦ lam * t + t * |t| ^ (p - 1)) u)
    (hψ : ContDiffOn ℝ 3 ψ (Icc 0 1)) (hψ0 : ψ 0 = 0) :
    (∫ r in (0 : ℝ)..1,
        (((p + 3) / (p + 1)) * deriv ψ r * r ^ 2 -
            (2 * (p - 1) / (p + 1)) * ψ r * r) * |u r| ^ (p + 1)) +
      (1 / 2 : ℝ) * (∫ r in (0 : ℝ)..1,
        (deriv (deriv (deriv ψ)) r + 4 * lam * deriv ψ r) * u r ^ 2 * r ^ 2) =
      ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 := by
  have hp1 : 1 < p + 1 := by linarith
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have hf_cont : Continuous (fun t ↦ lam * t + t * |t| ^ (p - 1)) := by
    have heq_phi : (fun t ↦ lam * t + t * |t| ^ (p - 1)) =
        fun t ↦ lam * t + pLaplacePhi (p + 1) t := by
      ext t
      rw [pLaplacePhi_def]
      have hexp : p + 1 - 2 = p - 1 := by ring
      rw [hexp]
    rw [heq_phi]
    exact (continuous_const.mul continuous_id).add (continuous_pLaplacePhi hp1)
  have hdim3 := pohozhaev_laplace_dim3 hf_cont hu hψ hψ0
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hψ2 : ContDiffOn ℝ 2 ψ (Icc 0 1) := hψ.of_le (by norm_num)
  have hint1 : IntervalIntegrable
      (fun r ↦ (((p + 3) / (p + 1)) * deriv ψ r * r ^ 2 -
          (2 * (p - 1) / (p + 1)) * ψ r * r) * |u r| ^ (p + 1)) volume 0 1 := by
    have hc_u_pow : ContinuousOn (fun r ↦ |u r| ^ (p + 1)) (Icc 0 1) := by
      have hc_rpow : Continuous (fun x : ℝ ↦ |x| ^ (p + 1)) :=
        continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_abs_rpow hp1 x).continuousAt
      exact hc_rpow.comp_continuousOn hu.contDiffOn_u.continuousOn
    have hc_icc : ContinuousOn
        (fun r ↦ (((p + 3) / (p + 1)) * derivWithin ψ (Icc 0 1) r * r ^ 2 -
            (2 * (p - 1) / (p + 1)) * ψ r * r) * |u r| ^ (p + 1)) (Icc 0 1) :=
      ((((continuousOn_const.mul (hψ2.continuousOn_derivWithin hs (by norm_num))).mul
        (continuousOn_pow 2)).sub
        ((continuousOn_const.mul hψ2.continuousOn).mul continuousOn_id)).mul hc_u_pow)
    refine (hc_icc.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    filter_upwards [ae_restrict_Ioo_uIoc] with r hr_ioo
    rw [derivWithin_Icc_eq_deriv_of_mem_Ioo ψ hr_ioo]
  have hint2 : IntervalIntegrable
      (fun r ↦ (deriv (deriv (deriv ψ)) r + 4 * lam * deriv ψ r) * u r ^ 2 * r ^ 2)
      volume 0 1 := by
    have hg2 : ContDiffOn ℝ 2 (derivWithin ψ (Icc 0 1)) (Icc 0 1) :=
      hψ.derivWithin hs (by norm_num)
    have hg1 : ContDiffOn ℝ 1 (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
      hg2.derivWithin hs (by norm_num)
    set D3w : ℝ → ℝ := derivWithin (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1)
    have hc_icc : ContinuousOn
        (fun r ↦ (D3w r + 4 * lam * derivWithin ψ (Icc 0 1) r) * u r ^ 2 * r ^ 2) (Icc 0 1) :=
      (((hg1.continuousOn_derivWithin hs le_rfl).add
        (continuousOn_const.mul (hψ2.continuousOn_derivWithin hs (by norm_num)))).mul
        (hu.contDiffOn_u.continuousOn.pow 2)).mul (continuousOn_pow 2)
    refine (hc_icc.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    filter_upwards [ae_restrict_Ioo_uIoc] with r hr_ioo
    have hev : deriv (deriv ψ) =ᶠ[𝓝 r] derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) := by
      filter_upwards [Ioo_mem_nhds hr_ioo.1 hr_ioo.2] with s hs_mem
      exact (hasDerivAt_deriv_of_contDiffOn_two hψ2 hs_mem).deriv
    rw [hev.deriv_eq, ← derivWithin_Icc_eq_deriv_of_mem_Ioo _ hr_ioo,
      ← derivWithin_Icc_eq_deriv_of_mem_Ioo ψ hr_ioo]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1
    (hint2.const_mul (1 / 2 : ℝ))]
  rw [← hdim3]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_imp_Ioo_uIoc] with r hr_imp
  intro hmem
  have hr_ioo : r ∈ Ioo (0 : ℝ) 1 := hr_imp hmem
  have hd_psipow : deriv (fun s ↦ ψ s * s ^ 2) r = deriv ψ r * r ^ 2 + 2 * ψ r * r := by
    have hd_m := (differentiableAt_of_contDiffOn_Icc (by norm_num) hψ2 hr_ioo).hasDerivAt.mul
      (hasDerivAt_pow 2 r)
    change HasDerivAt (fun s ↦ ψ s * s ^ 2) _ r at hd_m
    rw [hd_m.deriv]
    ring
  have hpow_u : u r * (u r * |u r| ^ (p - 1)) = |u r| ^ (p + 1) := by
    have hmul := pLaplacePhi_mul_self (by linarith : 0 < p + 1) (u r)
    rw [pLaplacePhi_def] at hmul
    have hexp : p + 1 - 2 = p - 1 := by ring
    rw [hexp] at hmul
    linarith [show u r * (u r * |u r| ^ (p - 1)) = u r * |u r| ^ (p - 1) * u r by ring]
  rw [primitiveF_semilinear_power lam hp (u r), hd_psipow]
  have huf : u r * (lam * u r + u r * |u r| ^ (p - 1)) = lam * u r ^ 2 + |u r| ^ (p + 1) := by
    calc
      u r * (lam * u r + u r * |u r| ^ (p - 1)) =
          lam * u r ^ 2 + u r * (u r * |u r| ^ (p - 1)) := by ring
      _ = lam * u r ^ 2 + |u r| ^ (p + 1) := by rw [hpow_u]
  have hmul_uf :
      (2 * deriv ψ r * r ^ 2 - (deriv ψ r * r ^ 2 + 2 * ψ r * r)) * u r *
          (lam * u r + u r * |u r| ^ (p - 1)) =
        (deriv ψ r * r ^ 2 - 2 * ψ r * r) * (lam * u r ^ 2 + |u r| ^ (p + 1)) := by
    calc
      (2 * deriv ψ r * r ^ 2 - (deriv ψ r * r ^ 2 + 2 * ψ r * r)) * u r *
          (lam * u r + u r * |u r| ^ (p - 1)) =
          (deriv ψ r * r ^ 2 - 2 * ψ r * r) *
            (u r * (lam * u r + u r * |u r| ^ (p - 1))) := by ring
      _ = (deriv ψ r * r ^ 2 - 2 * ψ r * r) * (lam * u r ^ 2 + |u r| ^ (p + 1)) := by
          rw [huf]
  rw [hmul_uf]
  field_simp [hp1_ne]
  ring

/-- Fundamental trigonometric inequality $\sin \theta - \theta \cos \theta > 0$ for all
$\theta \in (0, \pi)$. -/
theorem sin_sub_mul_cos_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < Real.sin θ - θ * Real.cos θ := by
  set G : ℝ → ℝ := fun t ↦ Real.sin (θ * t) - (θ * t) * Real.cos (θ * t)
  have hd_G : ∀ t : ℝ, HasDerivAt G (θ ^ 2 * t * Real.sin (θ * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ θ * s) θ t := by
      have h := (hasDerivAt_id t).const_mul θ
      change HasDerivAt (fun s : ℝ ↦ θ * s) _ t at h
      exact h.congr_deriv (mul_one θ)
    have hd1 := (Real.hasDerivAt_sin (θ * t)).comp t hlin
    have hd2 := hlin.mul ((Real.hasDerivAt_cos (θ * t)).comp t hlin)
    have hd := hd1.sub hd2
    change HasDerivAt G _ t at hd
    refine hd.congr_deriv ?_
    dsimp only [Function.comp]
    ring
  have hcont : Continuous (fun t : ℝ ↦ θ ^ 2 * t * Real.sin (θ * t)) :=
    ((continuous_const.mul continuous_id).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hftc := integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_G t) (hcont.intervalIntegrable 0 1)
  have hG0 : G 0 = 0 := by simp [G]
  have hG1 : G 1 = Real.sin θ - θ * Real.cos θ := by simp [G]
  rw [hG1, hG0, sub_zero] at hftc
  rw [← hftc]
  refine integral_pos_of_nonneg_of_pos_at hcont.continuousOn ?_
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) ?_
  · intro t ht
    have hθt_pos : 0 < θ * t := mul_pos hθ.1 ht.1
    have hθt_lt : θ * t < Real.pi := by
      calc
        θ * t < θ * 1 := mul_lt_mul_of_pos_left ht.2 hθ.1
        _ < Real.pi := by linarith [hθ.2]
    exact mul_nonneg (mul_nonneg (sq_nonneg θ) (le_of_lt ht.1))
      (le_of_lt (Real.sin_pos_of_pos_of_lt_pi hθt_pos hθt_lt))
  · have hθ_half_pos : 0 < θ * (1 / 2) := mul_pos hθ.1 (by norm_num)
    have hθ_half_lt : θ * (1 / 2) < Real.pi := by linarith [hθ.2]
    exact mul_pos (mul_pos (pow_pos hθ.1 2) (by norm_num))
      (Real.sin_pos_of_pos_of_lt_pi hθ_half_pos hθ_half_lt)

/-- Weighted trigonometric inequality
$\sin \theta - \gamma \theta \cos \theta \ge \gamma (\sin \theta - \theta \cos \theta) > 0$ for
$\gamma \in (0, 1]$ and $\theta \in (0, \pi)$. -/
theorem sin_sub_gamma_mul_cos_pos {γ θ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hθ : θ ∈ Ioo 0 Real.pi) :
    γ * (Real.sin θ - θ * Real.cos θ) ≤ Real.sin θ - γ * θ * Real.cos θ ∧
      0 < Real.sin θ - γ * θ * Real.cos θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hbase : 0 < Real.sin θ - θ * Real.cos θ := sin_sub_mul_cos_pos hθ
  have hle : γ * (Real.sin θ - θ * Real.cos θ) ≤ Real.sin θ - γ * θ * Real.cos θ := by
    have hdiff : (Real.sin θ - γ * θ * Real.cos θ) - γ * (Real.sin θ - θ * Real.cos θ) =
        (1 - γ) * Real.sin θ := by ring
    have hnn : 0 ≤ (1 - γ) * Real.sin θ := mul_nonneg (by linarith) (le_of_lt hsin)
    linarith
  exact ⟨hle, lt_of_lt_of_le (mul_pos hγ0 hbase) hle⟩

private theorem hasDerivAt_sin_linear (ω r : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (ω * s)) (ω * Real.cos (ω * r)) r := by
  have h := (Real.hasDerivAt_sin (ω * r)).comp r ((hasDerivAt_id r).const_mul ω)
  change HasDerivAt (fun s ↦ Real.sin (ω * s)) _ r at h
  refine h.congr_deriv ?_
  ring

private theorem deriv_sin_linear (ω : ℝ) :
    deriv (fun s ↦ Real.sin (ω * s)) = fun r ↦ ω * Real.cos (ω * r) := by
  ext r
  exact (hasDerivAt_sin_linear ω r).deriv

private theorem deriv3_sin_linear (ω : ℝ) :
    deriv (deriv (deriv (fun s ↦ Real.sin (ω * s)))) = fun r ↦ -(ω ^ 3) * Real.cos (ω * r) := by
  have hd2 : deriv (deriv (fun s ↦ Real.sin (ω * s))) = fun r ↦ -(ω ^ 2) * Real.sin (ω * r) := by
    rw [deriv_sin_linear]
    ext r
    have h := ((Real.hasDerivAt_cos (ω * r)).comp r
      ((hasDerivAt_id r).const_mul ω)).const_mul ω
    change HasDerivAt (fun s ↦ ω * Real.cos (ω * s)) _ r at h
    rw [h.deriv]
    ring
  rw [hd2]
  ext r
  have h := (hasDerivAt_sin_linear ω r).const_mul (-(ω ^ 2))
  change HasDerivAt (fun s ↦ -(ω ^ 2) * Real.sin (ω * s)) _ r at h
  rw [h.deriv]
  ring

private theorem kernel_sin_pos {lam p r : ℝ} (hp : 5 ≤ p)
    (hlam : lam ∈ Ioc 0 (Real.pi ^ 2 / 4)) (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < (2 * (p - 1) / (p + 1)) * Real.sin (2 * Real.sqrt lam * r) * r -
      ((p + 3) / (p + 1)) * (2 * Real.sqrt lam * Real.cos (2 * Real.sqrt lam * r)) * r ^ 2 := by
  set ω := 2 * Real.sqrt lam
  have hω_pos : 0 < ω := by
    dsimp only [ω]
    exact mul_pos zero_lt_two (Real.sqrt_pos.mpr hlam.1)
  have hω_le : ω ≤ Real.pi := by
    dsimp only [ω]
    have hsq : Real.sqrt lam ≤ Real.pi / 2 := by
      rw [← Real.sqrt_sq (le_of_lt (div_pos Real.pi_pos zero_lt_two))]
      exact Real.sqrt_le_sqrt (by linarith [hlam.2])
    linarith
  set θ := ω * r
  have hθ : θ ∈ Ioo 0 Real.pi := by
    refine ⟨mul_pos hω_pos hr.1, ?_⟩
    calc
      ω * r < ω * 1 := mul_lt_mul_of_pos_left hr.2 hω_pos
      _ ≤ Real.pi := by linarith
  set γ := (p + 3) / (2 * (p - 1))
  have hγ0 : 0 < γ := by
    dsimp only [γ]
    exact div_pos (by linarith) (by linarith)
  have hγ1 : γ ≤ 1 := by
    dsimp only [γ]
    rw [div_le_one (by linarith)]
    linarith
  have htrig := (sin_sub_gamma_mul_cos_pos hγ0 hγ1 hθ).2
  have hfac : (2 * (p - 1) / (p + 1)) * Real.sin θ * r -
      ((p + 3) / (p + 1)) * (ω * Real.cos θ) * r ^ 2 =
      (2 * (p - 1) / (p + 1)) * r * (Real.sin θ - γ * θ * Real.cos θ) := by
    have hωr : ((p + 3) / (p + 1)) * (ω * Real.cos θ) * r ^ 2 =
        ((p + 3) / (p + 1)) * Real.cos θ * θ * r := by
      dsimp only [θ]
      ring
    rw [hωr]
    dsimp only [γ]
    have hp1_ne : p + 1 ≠ 0 := by linarith
    have hp_m1_ne : p - 1 ≠ 0 := by linarith
    field_simp [hp1_ne, hp_m1_ne]
  rw [hfac]
  exact mul_pos (mul_pos (div_pos (by linarith) (by linarith)) hr.1) htrig

/-- For $p \ge 5$ and $\lambda \in (0, \pi^2 / 4]$, the three-dimensional radial problem
$u'' + \frac{2}{r} u' + \lambda u + u \lvert u \rvert^{p - 1} = 0$ on $(0, 1)$,
$u'(0) = u(1) = 0$, has no non-trivial $C^2[0, 1]$ solutions. -/
theorem eq_zero_of_radial_semilinear_dim3 {lam p : ℝ} (hp : 5 ≤ p)
    (hlam : lam ∈ Ioc 0 (Real.pi ^ 2 / 4)) {u : ℝ → ℝ}
    (hu : IsRadialLaplaceSolution 3 (fun t ↦ lam * t + t * |t| ^ (p - 1)) u) :
    ∀ r ∈ Icc (0 : ℝ) 1, u r = 0 := by
  set ω := 2 * Real.sqrt lam
  set ψ : ℝ → ℝ := fun r ↦ Real.sin (ω * r)
  have hψ3 : ContDiffOn ℝ 3 ψ (Icc 0 1) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hp_pos : 0 < p := by linarith
  have hid := pohozhaev_semilinear_power_dim3 hp_pos hu hψ3 hψ0
  have hode_ψ : ∀ r : ℝ, deriv (deriv (deriv ψ)) r + 4 * lam * deriv ψ r = 0 := by
    intro r
    dsimp only [ψ]
    rw [deriv3_sin_linear ω, deriv_sin_linear ω]
    have hω2 : ω ^ 2 = 4 * lam := by
      dsimp only [ω]
      calc
        (2 * Real.sqrt lam) ^ 2 = 4 * (Real.sqrt lam) ^ 2 := by ring
        _ = 4 * lam := by rw [Real.sq_sqrt (le_of_lt hlam.1)]
    calc
      -(ω ^ 3) * Real.cos (ω * r) + 4 * lam * (ω * Real.cos (ω * r)) =
          (-(ω ^ 2) + 4 * lam) * (ω * Real.cos (ω * r)) := by ring
      _ = 0 := by
        rw [hω2]
        ring
  have hint2_zero :
      (∫ r in (0 : ℝ)..1, (deriv (deriv (deriv ψ)) r + 4 * lam * deriv ψ r) * u r ^ 2 * r ^ 2) =
        0 := by
    simp [hode_ψ]
  rw [hint2_zero, mul_zero, add_zero] at hid
  have hψ1_nn : 0 ≤ ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    dsimp only [ψ, ω]
    rw [mul_one]
    have h0 : 0 ≤ 2 * Real.sqrt lam := mul_nonneg zero_le_two (Real.sqrt_nonneg lam)
    have hpi : 2 * Real.sqrt lam ≤ Real.pi := by
      have hsq : Real.sqrt lam ≤ Real.pi / 2 := by
        rw [← Real.sqrt_sq (le_of_lt (div_pos Real.pi_pos zero_lt_two))]
        exact Real.sqrt_le_sqrt (by linarith [hlam.2])
      linarith
    exact Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  set W : ℝ → ℝ := fun r ↦
    ((2 * (p - 1) / (p + 1)) * ψ r * r - ((p + 3) / (p + 1)) * deriv ψ r * r ^ 2) *
      |u r| ^ (p + 1)
  have hint_W : (∫ r in (0 : ℝ)..1, W r) ≤ 0 := by
    have hneg_eq : (fun r ↦ (((p + 3) / (p + 1)) * deriv ψ r * r ^ 2 -
        (2 * (p - 1) / (p + 1)) * ψ r * r) * |u r| ^ (p + 1)) = fun r ↦ -W r := by
      ext r
      dsimp only [W]
      ring
    rw [hneg_eq, intervalIntegral.integral_neg] at hid
    linarith
  have hW_cont : ContinuousOn W (Icc 0 1) := by
    have hd_eq : deriv ψ = fun r ↦ ω * Real.cos (ω * r) := deriv_sin_linear ω
    have hc_u_pow : ContinuousOn (fun r ↦ |u r| ^ (p + 1)) (Icc 0 1) := by
      have hp1 : 1 < p + 1 := by linarith
      have hc_rpow : Continuous (fun x : ℝ ↦ |x| ^ (p + 1)) :=
        continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_abs_rpow hp1 x).continuousAt
      exact hc_rpow.comp_continuousOn hu.contDiffOn_u.continuousOn
    have hc_cos : ContinuousOn (fun r ↦ ω * Real.cos (ω * r)) (Icc 0 1) :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).continuousOn
    have h := ((((continuousOn_const (c := 2 * (p - 1) / (p + 1))).mul hψ3.continuousOn).mul
      continuousOn_id).sub
      (((continuousOn_const (c := (p + 3) / (p + 1))).mul hc_cos).mul
        (continuousOn_pow 2))).mul hc_u_pow
    refine h.congr (fun r _ ↦ ?_)
    dsimp only [W]
    rw [hd_eq]
    rfl
  have hW_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ W r := by
    intro r hr
    dsimp only [W, ψ]
    rw [deriv_sin_linear ω]
    exact mul_nonneg (le_of_lt (kernel_sin_pos hp hlam hr)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hu_ioo : ∀ r ∈ Ioo (0 : ℝ) 1, u r = 0 := by
    intro r₀ hr₀
    by_contra hne
    have hW_pos : 0 < W r₀ := by
      dsimp only [W, ψ]
      rw [deriv_sin_linear ω]
      exact mul_pos (kernel_sin_pos hp hlam hr₀)
        (Real.rpow_pos_of_pos (abs_pos.mpr hne) (p + 1))
    have hint_pos := integral_pos_of_nonneg_of_pos_at hW_cont hW_nn hr₀ hW_pos
    linarith
  intro r hr
  by_cases hr_end : r = 0 ∨ r = 1
  · rcases hr_end with rfl | rfl
    · have hgt_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs_mem
        exact Ioo_subset_Icc_self hs_mem
      have hlim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
        (hu.contDiffOn_u.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_left hgt_le
      have hlim0 : Tendsto u (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (Eventually.mp (Ioo_mem_nhdsGT zero_lt_one)
          (Eventually.of_forall fun s hs_mem ↦ (hu_ioo s hs_mem).symm))
      exact tendsto_nhds_unique hlim hlim0
    · exact hu.eval_one
  · push Not at hr_end
    exact hu_ioo r ⟨lt_of_le_of_ne hr.1 hr_end.1.symm, lt_of_le_of_ne hr.2 hr_end.2⟩

/-- For $q > p \ge 5$ and $\lambda \in (0, \pi^2 / 4]$, the three-dimensional radial problem
with double-power nonlinearity
$f(u) = \lambda u + u \lvert u \rvert^{p - 1} + u \lvert u \rvert^{q - 1}$ on $(0, 1)$,
$u'(0) = u(1) = 0$, has no non-trivial $C^2[0, 1]$ solutions. -/
theorem eq_zero_of_radial_double_power_dim3 {lam p q : ℝ} (hp : 5 ≤ p) (hpq : p < q)
    (hlam : lam ∈ Ioc 0 (Real.pi ^ 2 / 4)) {u : ℝ → ℝ}
    (hu : IsRadialLaplaceSolution 3
      (fun t ↦ lam * t + t * |t| ^ (p - 1) + t * |t| ^ (q - 1)) u) :
    ∀ r ∈ Icc (0 : ℝ) 1, u r = 0 := by
  have hp1 : 1 < p + 1 := by linarith
  have hq1 : 1 < q + 1 := by linarith
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have hq1_ne : q + 1 ≠ 0 := by linarith
  set f : ℝ → ℝ := fun t ↦ lam * t + t * |t| ^ (p - 1) + t * |t| ^ (q - 1)
  have hf_cont : Continuous f := by
    have heq : f = fun t ↦ lam * t + pLaplacePhi (p + 1) t + pLaplacePhi (q + 1) t := by
      ext t
      dsimp only [f]
      rw [pLaplacePhi_def, pLaplacePhi_def]
      have hexp1 : p + 1 - 2 = p - 1 := by ring
      have hexp2 : q + 1 - 2 = q - 1 := by ring
      rw [hexp1, hexp2]
    rw [heq]
    exact ((continuous_const.mul continuous_id).add (continuous_pLaplacePhi hp1)).add
      (continuous_pLaplacePhi hq1)
  have hF_eval : ∀ t : ℝ, primitiveF f t =
      (1 / 2 : ℝ) * lam * t ^ 2 + (1 / (p + 1)) * |t| ^ (p + 1) +
        (1 / (q + 1)) * |t| ^ (q + 1) := by
    intro t
    set G : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * lam * s ^ 2 + (1 / (p + 1)) * |s| ^ (p + 1) +
      (1 / (q + 1)) * |s| ^ (q + 1)
    have hd_G : ∀ s : ℝ, HasDerivAt G (f s) s := by
      intro s
      have hd1 := (hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * lam)
      have hd2 := (hasDerivAt_abs_rpow hp1 s).const_mul (1 / (p + 1))
      have hd3 := (hasDerivAt_abs_rpow hq1 s).const_mul (1 / (q + 1))
      have hd := (hd1.add hd2).add hd3
      change HasDerivAt G _ s at hd
      refine hd.congr_deriv ?_
      dsimp only [f]
      rw [pLaplacePhi_def, pLaplacePhi_def]
      have hexp1 : p + 1 - 2 = p - 1 := by ring
      have hexp2 : q + 1 - 2 = q - 1 := by ring
      rw [hexp1, hexp2]
      field_simp [hp1_ne, hq1_ne]
      ring
    have hG0 : G 0 = 0 := by
      simp [G, Real.zero_rpow hp1_ne, Real.zero_rpow hq1_ne]
    have hftc := integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_G s) (hf_cont.intervalIntegrable 0 t)
    rw [primitiveF_def, hftc, hG0, sub_zero]
  set ω := 2 * Real.sqrt lam
  set ψ : ℝ → ℝ := fun r ↦ Real.sin (ω * r)
  have hψ3 : ContDiffOn ℝ 3 ψ (Icc 0 1) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hdim3 := pohozhaev_laplace_dim3 hf_cont hu hψ3 hψ0
  set W : ℝ → ℝ := fun r ↦
    ((2 * (p - 1) / (p + 1)) * ψ r * r - ((p + 3) / (p + 1)) * deriv ψ r * r ^ 2) *
        |u r| ^ (p + 1) +
      ((2 * (q - 1) / (q + 1)) * ψ r * r - ((q + 3) / (q + 1)) * deriv ψ r * r ^ 2) *
        |u r| ^ (q + 1)
  have hode_ψ : ∀ r : ℝ, deriv (deriv (deriv ψ)) r + 4 * lam * deriv ψ r = 0 := by
    intro r
    dsimp only [ψ]
    rw [deriv3_sin_linear ω, deriv_sin_linear ω]
    have hω2 : ω ^ 2 = 4 * lam := by
      dsimp only [ω]
      calc
        (2 * Real.sqrt lam) ^ 2 = 4 * (Real.sqrt lam) ^ 2 := by ring
        _ = 4 * lam := by rw [Real.sq_sqrt (le_of_lt hlam.1)]
    calc
      -(ω ^ 3) * Real.cos (ω * r) + 4 * lam * (ω * Real.cos (ω * r)) =
          (-(ω ^ 2) + 4 * lam) * (ω * Real.cos (ω * r)) := by ring
      _ = 0 := by
        rw [hω2]
        ring
  have hcongr :
      (∫ r in (0 : ℝ)..1,
          (2 * deriv (fun s ↦ ψ s * s ^ 2) r * primitiveF f (u r) +
            (2 * deriv ψ r * r ^ 2 - deriv (fun s ↦ ψ s * s ^ 2) r) * u r * f (u r) +
            (1 / 2 : ℝ) * u r ^ 2 * deriv (deriv (deriv ψ)) r * r ^ 2)) =
        ∫ r in (0 : ℝ)..1, -W r := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo_uIoc] with r hr_imp
    intro hmem
    have _hr_ioo : r ∈ Ioo (0 : ℝ) 1 := hr_imp hmem
    have hd_psipow : deriv (fun s ↦ ψ s * s ^ 2) r = deriv ψ r * r ^ 2 + 2 * ψ r * r := by
      have hd_m := (hasDerivAt_sin_linear ω r).mul (hasDerivAt_pow 2 r)
      change HasDerivAt (fun s ↦ ψ s * s ^ 2) _ r at hd_m
      rw [hd_m.deriv, deriv_sin_linear ω]
      ring
    have hpow_p : u r * (u r * |u r| ^ (p - 1)) = |u r| ^ (p + 1) := by
      have hmul := pLaplacePhi_mul_self (by linarith : 0 < p + 1) (u r)
      rw [pLaplacePhi_def] at hmul
      have hexp : p + 1 - 2 = p - 1 := by ring
      rw [hexp] at hmul
      linarith [show u r * (u r * |u r| ^ (p - 1)) = u r * |u r| ^ (p - 1) * u r by ring]
    have hpow_q : u r * (u r * |u r| ^ (q - 1)) = |u r| ^ (q + 1) := by
      have hmul := pLaplacePhi_mul_self (by linarith : 0 < q + 1) (u r)
      rw [pLaplacePhi_def] at hmul
      have hexp : q + 1 - 2 = q - 1 := by ring
      rw [hexp] at hmul
      linarith [show u r * (u r * |u r| ^ (q - 1)) = u r * |u r| ^ (q - 1) * u r by ring]
    have huf : u r * f (u r) = lam * u r ^ 2 + |u r| ^ (p + 1) + |u r| ^ (q + 1) := by
      dsimp only [f]
      calc
        u r * (lam * u r + u r * |u r| ^ (p - 1) + u r * |u r| ^ (q - 1)) =
            lam * u r ^ 2 + u r * (u r * |u r| ^ (p - 1)) +
              u r * (u r * |u r| ^ (q - 1)) := by ring
        _ = lam * u r ^ 2 + |u r| ^ (p + 1) + |u r| ^ (q + 1) := by rw [hpow_p, hpow_q]
    have hd3_sub : deriv (deriv (deriv ψ)) r = -(4 * lam * deriv ψ r) := by
      linarith [hode_ψ r]
    rw [hF_eval (u r), hd_psipow, mul_assoc (_ - _), huf, hd3_sub]
    dsimp only [W]
    field_simp [hp1_ne, hq1_ne]
    ring
  rw [hcongr, intervalIntegral.integral_neg] at hdim3
  have hψ1_nn : 0 ≤ ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    dsimp only [ψ, ω]
    rw [mul_one]
    have h0 : 0 ≤ 2 * Real.sqrt lam := mul_nonneg zero_le_two (Real.sqrt_nonneg lam)
    have hpi : 2 * Real.sqrt lam ≤ Real.pi := by
      have hsq : Real.sqrt lam ≤ Real.pi / 2 := by
        rw [← Real.sqrt_sq (le_of_lt (div_pos Real.pi_pos zero_lt_two))]
        exact Real.sqrt_le_sqrt (by linarith [hlam.2])
      linarith
    exact Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have hint_W : (∫ r in (0 : ℝ)..1, W r) ≤ 0 := by linarith
  have hW_cont : ContinuousOn W (Icc 0 1) := by
    have hd_eq : deriv ψ = fun r ↦ ω * Real.cos (ω * r) := deriv_sin_linear ω
    have hc_p : ContinuousOn (fun r ↦ |u r| ^ (p + 1)) (Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_abs_rpow hp1 x).continuousAt).comp_continuousOn hu.contDiffOn_u.continuousOn
    have hc_q : ContinuousOn (fun r ↦ |u r| ^ (q + 1)) (Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_abs_rpow hq1 x).continuousAt).comp_continuousOn hu.contDiffOn_u.continuousOn
    have hc_cos : ContinuousOn (fun r ↦ ω * Real.cos (ω * r)) (Icc 0 1) :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).continuousOn
    have h := (((((continuousOn_const (c := 2 * (p - 1) / (p + 1))).mul hψ3.continuousOn).mul
      continuousOn_id).sub
      (((continuousOn_const (c := (p + 3) / (p + 1))).mul hc_cos).mul
        (continuousOn_pow 2))).mul hc_p).add
      (((((continuousOn_const (c := 2 * (q - 1) / (q + 1))).mul hψ3.continuousOn).mul
        continuousOn_id).sub
        (((continuousOn_const (c := (q + 3) / (q + 1))).mul hc_cos).mul
          (continuousOn_pow 2))).mul hc_q)
    refine h.congr (fun r _ ↦ ?_)
    dsimp only [W]
    rw [hd_eq]
    rfl
  have hq5 : 5 ≤ q := le_of_lt (lt_of_le_of_lt hp hpq)
  have hW_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ W r := by
    intro r hr
    dsimp only [W, ψ]
    rw [deriv_sin_linear ω]
    exact add_nonneg
      (mul_nonneg (le_of_lt (kernel_sin_pos hp hlam hr)) (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg (le_of_lt (kernel_sin_pos hq5 hlam hr)) (Real.rpow_nonneg (abs_nonneg _) _))
  have hu_ioo : ∀ r ∈ Ioo (0 : ℝ) 1, u r = 0 := by
    intro r₀ hr₀
    by_contra hne
    have hW_pos : 0 < W r₀ := by
      dsimp only [W, ψ]
      rw [deriv_sin_linear ω]
      exact add_pos
        (mul_pos (kernel_sin_pos hp hlam hr₀) (Real.rpow_pos_of_pos (abs_pos.mpr hne) (p + 1)))
        (mul_pos (kernel_sin_pos hq5 hlam hr₀) (Real.rpow_pos_of_pos (abs_pos.mpr hne) (q + 1)))
    have hint_pos := integral_pos_of_nonneg_of_pos_at hW_cont hW_nn hr₀ hW_pos
    linarith
  intro r hr
  by_cases hr_end : r = 0 ∨ r = 1
  · rcases hr_end with rfl | rfl
    · have hgt_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs_mem
        exact Ioo_subset_Icc_self hs_mem
      have hlim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
        (hu.contDiffOn_u.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_left hgt_le
      have hlim0 : Tendsto u (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (Eventually.mp (Ioo_mem_nhdsGT zero_lt_one)
          (Eventually.of_forall fun s hs_mem ↦ (hu_ioo s hs_mem).symm))
      exact tendsto_nhds_unique hlim hlim0
    · exact hu.eval_one
  · push Not at hr_end
    exact hu_ioo r ⟨lt_of_le_of_ne hr.1 hr_end.1.symm, lt_of_le_of_ne hr.2 hr_end.2⟩

end Papers.arxiv_2601_08098

end
