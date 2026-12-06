/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frida Fejne, "On an evolutionary equation
   involving the nonlocal infinity Laplacian", arXiv:2609.11311,
   https://arxiv.org/abs/2609.11311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11311.BarriersAndExistence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Semibarriers at Regular Boundary Points

Formalization of Section 4.2 (Definition 4.5, Lemma 4.6) of Fejne
(`arXiv:2609.11311`):
* `IsSemibarrier`: semibarrier functions at boundary points (Definition 4.5).
* `exists_semibarrier_of_isRegularBoundaryPoint`: unconditional existence of a semibarrier at
  any boundary point $\xi_0 \in \partial \Omega$ regular for the localized quadratic-parabolic
  test function $\varphi$ (Lemma 4.6).
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2609_11311

section Semibarriers

variable {n : ℕ}

/-- Definition 4.5: A function $\psi$ is a semibarrier at
$\xi_0 \in \partial \Omega$ if $\psi \ge 0$, $\psi$ is a viscosity
supersolution of $\partial_t \psi - (\mathcal{L}_\infty)^\alpha \psi = 0$ in $\Omega$,
$\inf_{D_\Omega \setminus B_\delta(\xi_0)} \psi > 0$ for every $\delta > 0$, and
$\lim_{\xi \in D_\Omega, \xi \to \xi_0} \psi(\xi) = 0$. -/
@[expose, nolint defsWithUnderscore]
def IsSemibarrier (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ξ₀ ∈ frontier Ω ∧
    (∀ p ∈ parabolicDomain Ω, 0 ≤ ψ p) ∧
    IsViscositySupersol α Ω 0 ψ ∧
    (∀ δ > 0, ∃ c > 0, ∀ p ∈ parabolicDomain Ω, δ ≤ dist p ξ₀ → c ≤ ψ p) ∧
    Tendsto ψ (𝓝[parabolicDomain Ω] ξ₀) (𝓝 0)

theorem isSemibarrier_iff (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsSemibarrier α Ω ξ₀ ψ ↔
      ξ₀ ∈ frontier Ω ∧
        (∀ p ∈ parabolicDomain Ω, 0 ≤ ψ p) ∧
        IsViscositySupersol α Ω 0 ψ ∧
        (∀ δ > 0, ∃ c > 0, ∀ p ∈ parabolicDomain Ω, δ ≤ dist p ξ₀ → c ≤ ψ p) ∧
        Tendsto ψ (𝓝[parabolicDomain Ω] ξ₀) (𝓝 0) :=
  Iff.rfl

/-- Lemma 4.6: Let $0 < \alpha \le 1$ and $n \ge 1$. For
$\xi_0 = (x_0, t_0) \in \partial \Omega$, define the localized quadratic-parabolic test function
$\varphi(x, t) = \min(\|x - x_0\|^2, R^2) + \max(0, \min(1, R - \|x - x_0\|)) k_0 (t - t_0)^2$
(which coincides with $\min(\|x - x_0\|^2, R^2) + k_0(t - t_0)^2$ on $\overline{\Omega}$ and
equals $R^2$ outside $B_R(x_0)$). If $\xi_0$ is regular for $\varphi$, then there exists a
semibarrier $\psi$ at $\xi_0$ (specifically, the lower semicontinuous envelope of the upper Perron
solution $\overline{H}_\varphi$). -/
theorem exists_semibarrier_of_isRegularBoundaryPoint {α : ℝ} (hn : 0 < n)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hξ₀ : ξ₀ ∈ frontier Ω) :
    let Dx := Metric.diam (spatialProj Ω)
    let Dt := timeSup Ω - timeInf Ω
    let R := max (2 * Dx ^ (2 - α) + 3) (Dx + 2)
    let k₀ := 1 / (2 * (Dt + 1) ^ 2)
    let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun p ↦ min (‖p.1 - ξ₀.1‖ ^ 2) (R ^ 2) +
        max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) * k₀ * (p.2 - ξ₀.2) ^ 2
    IsRegularBoundaryPoint α Ω φ ξ₀ →
      ∃ ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsSemibarrier α Ω ξ₀ ψ := by
  intro Dx Dt R k₀ φ hreg
  have hDx_nonneg : 0 ≤ Dx := Metric.diam_nonneg
  have hDt_pos : 0 < Dt := sub_pos.2 (timeInf_lt_timeSup hne hopen hbdd)
  have hR_ge_two : 2 ≤ R :=
    le_trans (by linarith) (le_max_right (2 * Dx ^ (2 - α) + 3) (Dx + 2))
  have hR_pos : 0 < R := by linarith
  have hk₀_pos : 0 < k₀ := div_pos zero_lt_one (by positivity)
  have hχ_nonneg : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      0 ≤ max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) := fun _ ↦ le_max_left _ _
  have hχ_le_one : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) ≤ 1 := fun _ ↦
    max_le zero_le_one (min_le_left _ _)
  have hφ_nonneg : ∀ p, 0 ≤ φ p := fun p ↦ by
    dsimp [φ]
    refine add_nonneg (le_min (sq_nonneg _) ?_)
      (mul_nonneg (mul_nonneg (hχ_nonneg p) hk₀_pos.le) (sq_nonneg _))
    exact sq_nonneg R
  have hφ_zero : φ ξ₀ = 0 := by
    dsimp [φ]
    rw [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), min_eq_left (sq_nonneg R), sub_self]
    ring
  have hφ_cont : Continuous φ := by
    have hnorm : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖p.1 - ξ₀.1‖) :=
      Continuous.norm (Continuous.sub continuous_fst continuous_const)
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        min (‖p.1 - ξ₀.1‖ ^ 2) (R ^ 2)) :=
      Continuous.min (Continuous.pow hnorm 2) continuous_const
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) * k₀ * (p.2 - ξ₀.2) ^ 2) :=
      Continuous.mul
        (Continuous.mul
          (Continuous.max continuous_const
            (Continuous.min continuous_const (Continuous.sub continuous_const hnorm)))
          continuous_const)
        (Continuous.pow (Continuous.sub continuous_snd continuous_const) 2)
    exact Continuous.add h1 h2
  have hφ_lim : Tendsto φ (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 (R ^ 2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [atSpatialInf_def, Filter.eventually_prod_iff]
    refine ⟨fun x ↦ R + ‖ξ₀.1‖ < ‖x‖,
      Filter.eventually_comap.2 (Filter.Eventually.mono
        (Filter.Ioi_mem_atTop (R + ‖ξ₀.1‖)) fun _ hx _ hnorm_eq ↦ hnorm_eq ▸ hx),
      fun _ ↦ True, Filter.Eventually.of_forall fun _ ↦ trivial, ?_⟩
    intro x hx t _
    have hx' : R + ‖ξ₀.1‖ < ‖x‖ := hx
    have hnorm_ge : R ≤ ‖x - ξ₀.1‖ := by
      have htri : ‖x‖ ≤ ‖x - ξ₀.1‖ + ‖ξ₀.1‖ := by
        simpa using norm_add_le (x - ξ₀.1) ξ₀.1
      linarith
    have hχ0 : max 0 (min 1 (R - ‖x - ξ₀.1‖)) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (by linarith))
    have hval : φ (x, t) = R ^ 2 := by
      dsimp [φ]
      rw [min_eq_right (pow_le_pow_left₀ hR_pos.le hnorm_ge 2), hχ0]
      ring
    rw [hval, dist_self]
    exact hε
  let M := R ^ 2 + k₀ * Dt ^ 2
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hφ_bdd_slab : ∀ p ∈ parabolicDomain Ω, |φ p| ≤ M := by
    intro p hp
    rw [abs_of_nonneg (hφ_nonneg p)]
    dsimp [φ, M]
    have ht1 : |p.2 - ξ₀.2| ≤ Dt := by
      have hξ₀_t : ξ₀.2 ∈ Set.Icc (timeInf Ω) (timeSup Ω) :=
        (frontier_subset_parabolicDomain_diff hopen hbdd hξ₀).1.2
      rw [abs_le]
      constructor <;> linarith [hp.2.1, hp.2.2, hξ₀_t.1, hξ₀_t.2]
    have ht2 : (p.2 - ξ₀.2) ^ 2 ≤ Dt ^ 2 := by
      nlinarith [sq_abs (p.2 - ξ₀.2), abs_nonneg (p.2 - ξ₀.2)]
    have hterm2 : max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) * k₀ * (p.2 - ξ₀.2) ^ 2 ≤ k₀ * Dt ^ 2 := by
      calc max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) * k₀ * (p.2 - ξ₀.2) ^ 2
          ≤ 1 * k₀ * (p.2 - ξ₀.2) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hχ_le_one p) hk₀_pos.le)
              (sq_nonneg _)
        _ = k₀ * (p.2 - ξ₀.2) ^ 2 := by ring
        _ ≤ k₀ * Dt ^ 2 := mul_le_mul_of_nonneg_left ht2 hk₀_pos.le
    exact add_le_add (min_le_right _ _) hterm2
  have hproj_bdd : Bornology.IsBounded (spatialProj Ω) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbdd
    exact isBounded_iff_forall_norm_le.2
      ⟨C, by rintro x ⟨p, hp, rfl⟩; exact (norm_fst_le p).trans (hC p hp)⟩
  have hx₀_cl : ξ₀.1 ∈ closure (spatialProj Ω) := by
    have h1 : ξ₀.1 ∈ Prod.fst '' closure Ω := ⟨ξ₀, hξ₀.1, rfl⟩
    exact image_closure_subset_closure_image continuous_fst h1
  have hdist_le_Dx : ∀ x ∈ spatialProj Ω, ‖x - ξ₀.1‖ ≤ Dx := by
    intro x hx
    dsimp [Dx]
    rw [← dist_eq_norm, ← Metric.diam_closure]
    exact Metric.dist_le_diam_of_mem hproj_bdd.closure (subset_closure hx) hx₀_cl
  have hφ_cd : ContDiffOn ℝ 1 φ Ω := by
    intro p hp
    have hlt_R : ‖p.1 - ξ₀.1‖ < R - 1 := by
      have h1 := hdist_le_Dx p.1 (subset_spatialProj_prod_Ioo hopen hbdd hp).1
      have h2 : Dx + 2 ≤ R := le_max_right _ _
      linarith
    have hopen_ball : {q : EuclideanSpace ℝ (Fin n) × ℝ | ‖q.1 - ξ₀.1‖ < R - 1} ∈ 𝓝 p :=
      (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).mem_nhds hlt_R
    have heq_ball : ∀ q ∈ {q : EuclideanSpace ℝ (Fin n) × ℝ | ‖q.1 - ξ₀.1‖ < R - 1},
        φ q = ‖q.1 - ξ₀.1‖ ^ 2 + k₀ * (q.2 - ξ₀.2) ^ 2 := by
      intro q hq
      have hq1 : ‖q.1 - ξ₀.1‖ < R - 1 := hq
      dsimp [φ]
      have hqR : ‖q.1 - ξ₀.1‖ ≤ R := by linarith
      have hχ1 : max 0 (min 1 (R - ‖q.1 - ξ₀.1‖)) = 1 := by
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hqR 2), hχ1, one_mul]
    have hsmooth : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ‖q.1 - ξ₀.1‖ ^ 2 + k₀ * (q.2 - ξ₀.2) ^ 2) :=
      (ContDiff.norm_sq ℝ (contDiff_fst.sub contDiff_const)).add
        (contDiff_const.mul ((contDiff_snd.sub contDiff_const).pow 2))
    exact (hsmooth.contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.mono hopen_ball heq_ball)).contDiffWithinAt
  have hφ_strict_pde : ∀ x t, (x, t) ∈ Ω →
      deriv (fun s ↦ φ (x, s)) t - nonlocalInfLap α φ x t ≤ -1 / 2 := by
    intro x t hxt
    have hx_proj : x ∈ spatialProj Ω := (subset_spatialProj_prod_Ioo hopen hbdd hxt).1
    have hd_le : ‖x - ξ₀.1‖ ≤ Dx := hdist_le_Dx x hx_proj
    have hR_sub_ge2 : 2 ≤ R - ‖x - ξ₀.1‖ := by
      have : Dx + 2 ≤ R := le_max_right _ _
      linarith
    have hd_lt_R : ‖x - ξ₀.1‖ < R := by linarith
    have ht_slab := (subset_parabolicDomain hopen hbdd hxt).2
    have hξ₀_t := (frontier_subset_parabolicDomain_diff hopen hbdd hξ₀).1.2
    have hχ_x : max 0 (min 1 (R - ‖x - ξ₀.1‖)) = 1 := by
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hrad_ge2 : 3 ≤ nonlocalInfLap α (fun q ↦ min (‖q.1 - ξ₀.1‖ ^ 2) (R ^ 2)) x t := by
      rw [nonlocalInfLap_min_sq hn hα0 hα1 hR_pos ξ₀.1 x
        (Metric.mem_ball.2 (by rwa [dist_eq_norm])) t]
      have hcone := one_lt_coneAux_le_two hα0 hα1
      have hpow1 : 1 ≤ (R - ‖x - ξ₀.1‖) ^ (1 - α) :=
        Real.one_le_rpow (by linarith) (by linarith)
      have hpow2 : ‖x - ξ₀.1‖ ^ (2 - α) ≤ Dx ^ (2 - α) :=
        Real.rpow_le_rpow (norm_nonneg _) hd_le (by linarith)
      have h1 : R ≤ (R + ‖x - ξ₀.1‖) * (R - ‖x - ξ₀.1‖) ^ (1 - α) := by
        nlinarith [norm_nonneg (x - ξ₀.1)]
      have h2 : ‖x - ξ₀.1‖ ^ (2 - α) * coneAux α ≤ 2 * Dx ^ (2 - α) := by
        nlinarith [Real.rpow_nonneg (norm_nonneg (x - ξ₀.1)) (2 - α)]
      have h3 : 2 * Dx ^ (2 - α) + 3 ≤ R := le_max_left _ _
      linarith
    have hbnd_rad := bdd_diffQuot_patchTestFun_any hα0 hα1
      (hasSubAlphaGrowth_of_bdd (u := fun q ↦ min (‖q.1 - ξ₀.1‖ ^ 2) (R ^ 2)) hα0
        (fun _ _ _ ↦ by
          dsimp only
          rw [abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg R))]
          exact min_le_right _ _))
      (r := 1) zero_lt_one ht_slab
      (by
        intro q hq
        have hq_lt : ‖q.1 - ξ₀.1‖ < R := by
          rw [closure_nbhdCyl_eq x t zero_lt_one] at hq
          have hd_qx : ‖q.1 - x‖ ≤ 1 := by simpa [dist_eq_norm] using hq.1
          have htri : ‖q.1 - ξ₀.1‖ ≤ ‖q.1 - x‖ + ‖x - ξ₀.1‖ := by
            simpa using norm_add_le (q.1 - x) (x - ξ₀.1)
          linarith
        have heq_q : ∀ w ∈ {w : EuclideanSpace ℝ (Fin n) × ℝ | ‖w.1 - ξ₀.1‖ < R},
            min (‖w.1 - ξ₀.1‖ ^ 2) (R ^ 2) = ‖w.1 - ξ₀.1‖ ^ 2 := fun w hw ↦
          min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hw.le 2)
        have hs_q : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖w.1 - ξ₀.1‖ ^ 2) :=
          ContDiff.norm_sq ℝ (contDiff_fst.sub contDiff_const)
        exact (hs_q.contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.mono ((isOpen_lt (continuous_fst.sub continuous_const).norm
            continuous_const).mem_nhds hq_lt) heq_q)).contDiffWithinAt)
    have hpt_rad : ∀ y : EuclideanSpace ℝ (Fin n),
        patchTestFun (fun q ↦ min (‖q.1 - ξ₀.1‖ ^ 2) (R ^ 2))
          (Metric.ball x 1) (Set.Ioo (t - 1) (t + 1))
          (fun q ↦ min (‖q.1 - ξ₀.1‖ ^ 2) (R ^ 2)) (y, t) =
        min (‖y - ξ₀.1‖ ^ 2) (R ^ 2) := by
      intro y
      by_cases hy : (y, t) ∈ Metric.ball x 1 ×ˢ Set.Ioo (t - 1) (t + 1)
      · exact patchTestFun_of_mem hy
      · exact patchTestFun_of_notMem hy
    have hbnd_rad' : BddBelow ((fun y ↦
        (min (‖y - ξ₀.1‖ ^ 2) (R ^ 2) - min (‖x - ξ₀.1‖ ^ 2) (R ^ 2)) / ‖x - y‖ ^ α) ''
        {y | y ≠ x}) := by
      simpa only [hpt_rad] using hbnd_rad.2
    have hbnd_φ_above : BddAbove ((fun y ↦ (φ (y, t) - φ (x, t)) / ‖x - y‖ ^ α) ''
        {y | y ≠ x}) := by
      obtain ⟨Mb, hMb⟩ := hbnd_rad.1
      refine ⟨Mb, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hMb ⟨y, hy, rfl⟩
      dsimp only at h1 ⊢
      rw [hpt_rad, hpt_rad] at h1
      refine (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)).trans h1
      dsimp [φ]
      rw [hχ_x, one_mul]
      have h2 : max 0 (min 1 (R - ‖y - ξ₀.1‖)) * k₀ * (t - ξ₀.2) ^ 2 ≤ k₀ * (t - ξ₀.2) ^ 2 := by
        calc max 0 (min 1 (R - ‖y - ξ₀.1‖)) * k₀ * (t - ξ₀.2) ^ 2
            ≤ 1 * k₀ * (t - ξ₀.2) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hχ_le_one (y, t)) hk₀_pos.le)
                (sq_nonneg _)
          _ = k₀ * (t - ξ₀.2) ^ 2 := by ring
      linarith
    have hlap_φ_ge : 3 / 2 ≤ nonlocalInfLap α φ x t := by
      have hq_le : ∀ y ≠ x,
          (min (‖y - ξ₀.1‖ ^ 2) (R ^ 2) - min (‖x - ξ₀.1‖ ^ 2) (R ^ 2)) / ‖x - y‖ ^ α ≤
            (φ (y, t) - φ (x, t)) / ‖x - y‖ ^ α + (1 / 2) := by
        intro y _
        by_cases hy_in : ‖y - ξ₀.1‖ ≤ R - 1
        · have hχ_y : max 0 (min 1 (R - ‖y - ξ₀.1‖)) = 1 := by
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          have hdiff_eq : φ (y, t) - φ (x, t) =
              min (‖y - ξ₀.1‖ ^ 2) (R ^ 2) - min (‖x - ξ₀.1‖ ^ 2) (R ^ 2) := by
            dsimp [φ]; rw [hχ_y, hχ_x]; ring
          rw [hdiff_eq]
          linarith
        · push Not at hy_in
          have hxy_ge1 : 1 ≤ ‖x - y‖ := by
            have htri : ‖y - ξ₀.1‖ ≤ ‖y - x‖ + ‖x - ξ₀.1‖ := by
              simpa using norm_add_le (y - x) (x - ξ₀.1)
            rw [norm_sub_rev y x] at htri
            linarith
          have hxy_pow : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow hxy_ge1 hα0.le
          have hnum : (min (‖y - ξ₀.1‖ ^ 2) (R ^ 2) - min (‖x - ξ₀.1‖ ^ 2) (R ^ 2)) -
              (φ (y, t) - φ (x, t)) ≤ 1 / 2 := by
            have hχy_nonneg : 0 ≤ max 0 (min 1 (R - ‖y - ξ₀.1‖)) * k₀ * (t - ξ₀.2) ^ 2 :=
              mul_nonneg (mul_nonneg (hχ_nonneg (y, t)) hk₀_pos.le) (sq_nonneg _)
            have ht1 : |t - ξ₀.2| ≤ Dt := by
              rw [abs_le]
              constructor <;> linarith [ht_slab.1, ht_slab.2, hξ₀_t.1, hξ₀_t.2]
            have ht2 : (t - ξ₀.2) ^ 2 ≤ Dt ^ 2 := by
              nlinarith [sq_abs (t - ξ₀.2), abs_nonneg (t - ξ₀.2)]
            have hD_le : k₀ * (t - ξ₀.2) ^ 2 ≤ 1 / 2 := by
              calc k₀ * (t - ξ₀.2) ^ 2 ≤ k₀ * Dt ^ 2 :=
                    mul_le_mul_of_nonneg_left ht2 hk₀_pos.le
                _ = Dt ^ 2 / (2 * (Dt + 1) ^ 2) := by dsimp [k₀]; ring
                _ ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                    nlinarith
            dsimp [φ]
            rw [hχ_x, one_mul]
            linarith
          have hdiv1 : ((min (‖y - ξ₀.1‖ ^ 2) (R ^ 2) - min (‖x - ξ₀.1‖ ^ 2) (R ^ 2)) -
              (φ (y, t) - φ (x, t))) / ‖x - y‖ ^ α ≤ 1 / 2 := by
            calc ((min (‖y - ξ₀.1‖ ^ 2) (R ^ 2) - min (‖x - ξ₀.1‖ ^ 2) (R ^ 2)) -
                  (φ (y, t) - φ (x, t))) / ‖x - y‖ ^ α
                ≤ (1 / 2) / ‖x - y‖ ^ α :=
                  div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (norm_nonneg _) α)
              _ ≤ (1 / 2) / 1 :=
                  div_le_div_of_nonneg_left (by positivity) zero_lt_one hxy_pow
              _ = 1 / 2 := div_one _
          rw [sub_div] at hdiv1
          linarith
      have hmono := nonlocalInfLap_le_of_quot_add_le
        (w₁ := fun q ↦ min (‖q.1 - ξ₀.1‖ ^ 2) (R ^ 2)) (w₂ := φ) (c := 1 / 2)
        (by positivity) hq_le hbnd_rad' hbnd_φ_above
      linarith
    have hderiv_t : deriv (fun s ↦ φ (x, s)) t = 2 * k₀ * (t - ξ₀.2) := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ k₀ * (s - ξ₀.2) ^ 2)
          (k₀ * (2 * (t - ξ₀.2) ^ 1 * 1)) t :=
        (((hasDerivAt_id t).sub_const ξ₀.2).pow 2).const_mul k₀
      have hd2 := (hasDerivAt_const t (min (‖x - ξ₀.1‖ ^ 2) (R ^ 2))).add hd1
      have hderiv_eq : deriv (fun s ↦ φ (x, s)) t =
          deriv ((fun _ : ℝ ↦ min (‖x - ξ₀.1‖ ^ 2) (R ^ 2)) +
            fun s : ℝ ↦ k₀ * (s - ξ₀.2) ^ 2) t := by
        congr 1; ext s; dsimp [φ]; rw [hχ_x, one_mul]
      rw [hderiv_eq, hd2.deriv]; ring
    have hdt_le_one : deriv (fun s ↦ φ (x, s)) t ≤ 1 := by
      rw [hderiv_t]
      have h1 : 2 * k₀ * (t - ξ₀.2) ≤ 2 * k₀ * Dt :=
        mul_le_mul_of_nonneg_left (by linarith [ht_slab.2, hξ₀_t.1]) (by positivity)
      have h2 : 2 * k₀ * Dt ≤ 1 := by
        dsimp [k₀]
        rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]
        nlinarith
      linarith
    linarith
  have hφ_le_upp : ∀ v ∈ perronUpperClass α Ω φ, ∀ p ∈ parabolicDomain Ω, φ p ≤ v p := by
    intro v hv p hp
    by_contra hnot
    push Not at hnot
    have hp_in_Ω : p ∈ Ω := by
      by_contra hp_out
      exact not_le_of_gt hnot ((mem_perronUpperClass_iff.1 hv).2.2.2.2 p ⟨hp, hp_out⟩)
    let vMod := bdyModifyUpper Ω v φ
    have hcl_sub : closure Ω ⊆ parabolicDomain Ω :=
      (isClosed_univ.prod isClosed_Icc).closure_subset_iff.2 (subset_parabolicDomain hopen hbdd)
    have hvMod_lsc : LowerSemicontinuousOn vMod (parabolicDomain Ω) :=
      lowerSemicontinuousOn_bdyModifyUpper hopen hbdd hφ_cont.continuousOn hv
    have hdiff_usc : UpperSemicontinuousOn (fun q ↦ φ q - vMod q) (closure Ω) := by
      intro q hq b hb
      let η := (b - (φ q - vMod q)) / 2
      have hη : 0 < η := by dsimp [η]; linarith
      have h1 : ∀ᶠ r in 𝓝[closure Ω] q, φ r < φ q + η :=
        nhdsWithin_le_nhds ((hφ_cont.continuousAt (x := q)).eventually (Iio_mem_nhds (by linarith)))
      have h2 : ∀ᶠ r in 𝓝[closure Ω] q, vMod q - η < vMod r :=
        (hvMod_lsc.mono hcl_sub) q hq (vMod q - η) (by linarith)
      exact (h1.and h2).mono fun r ⟨hr1, hr2⟩ ↦ by
        dsimp [η] at hr1 hr2 ⊢; linarith
    obtain ⟨q₀, hq₀_cl, hq₀_max⟩ :=
      hdiff_usc.exists_isMaxOn ⟨p, subset_closure hp_in_Ω⟩ hbdd.isCompact_closure
    let c := φ q₀ - vMod q₀
    have hc_pos : 0 < c := by
      have h1 : φ p - vMod p ≤ c := hq₀_max (subset_closure hp_in_Ω)
      dsimp [vMod] at h1
      rw [bdyModifyUpper_of_mem hp_in_Ω] at h1
      linarith
    have hq₀_Ω : q₀ ∈ Ω := by
      by_contra hq₀_out
      have h0 : vMod q₀ = φ q₀ := bdyModifyUpper_of_notMem hq₀_out
      dsimp [c] at hc_pos
      linarith
    have hvMod_q₀ : vMod q₀ = v q₀ := bdyModifyUpper_of_mem hq₀_Ω
    have h_neg_v_le : ∀ q ∈ parabolicDomain Ω, (-v) q ≤ -φ q + c := by
      intro q hq
      by_cases hqΩ : q ∈ Ω
      · have h1 : φ q - vMod q ≤ c := hq₀_max (subset_closure hqΩ)
        dsimp [vMod] at h1
        rw [bdyModifyUpper_of_mem hqΩ] at h1
        simp only [Pi.neg_apply]; linarith
      · have h1 := (mem_perronUpperClass_iff.1 hv).2.2.2.2 q ⟨hq, hqΩ⟩
        simp only [Pi.neg_apply]; linarith
    have hsub_nv : IsViscositySubsol α Ω 0 (-v) := by
      have h1 := (mem_perronUpperClass_iff.1 hv).2.1
      rwa [isViscositySupersol_def, neg_zero] at h1
    obtain ⟨r_b, hr_b, hcb_b⟩ := exists_closed_nbhdCyl_subset_open hopen (q₀.eta.symm ▸ hq₀_Ω)
    let R_b := Metric.ball q₀.1 r_b
    let I_b := Set.Ioo (q₀.2 - r_b) (q₀.2 + r_b)
    have hcl_b : closure (nbhdCyl q₀.1 q₀.2 r_b) ⊆ Ω := by
      rw [closure_nbhdCyl_eq q₀.1 q₀.2 hr_b]; exact hcb_b
    have hRI_b : R_b ×ˢ I_b ⊆ Ω := subset_closure.trans hcl_b
    let ψ_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦ -φ q + c
    have hψ_t_cd : ContDiffOn ℝ 1 ψ_t (closure (nbhdCyl q₀.1 q₀.2 r_b)) :=
      (hφ_cd.mono hcl_b).neg.add contDiffOn_const
    have ht₀_slab : q₀.2 ∈ Set.Icc (timeInf Ω) (timeSup Ω) :=
      (subset_parabolicDomain hopen hbdd hq₀_Ω).2
    have hbnd_nv := bdd_diffQuot_patchTestFun_any hα0 hα1 hsub_nv.2.1 hr_b ht₀_slab hψ_t_cd
    have hψ_t_gr : HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) ψ_t :=
      hasSubAlphaGrowth_of_bdd (M := M + |c|) hα0 fun x t ht ↦ by
        dsimp [ψ_t]
        have h1 := hφ_bdd_slab (x, t) ⟨trivial, ht⟩
        have h2 := abs_add_le (-φ (x, t)) c
        rw [abs_neg] at h2
        linarith
    have hbnd_ψt := bdd_diffQuot_patchTestFun_any hα0 hα1 hψ_t_gr hr_b ht₀_slab hψ_t_cd
    have hpt_ψt : ∀ y, patchTestFun ψ_t (Metric.ball q₀.1 r_b)
        (Set.Ioo (q₀.2 - r_b) (q₀.2 + r_b)) ψ_t (y, q₀.2) = ψ_t (y, q₀.2) := by
      intro y
      by_cases hy : (y, q₀.2) ∈ Metric.ball q₀.1 r_b ×ˢ Set.Ioo (q₀.2 - r_b) (q₀.2 + r_b)
      · exact patchTestFun_of_mem hy
      · exact patchTestFun_of_notMem hy
    have hsub_visc := hsub_nv.2.2 q₀.1 q₀.2 (q₀.eta.symm ▸ hq₀_Ω) R_b I_b
      Metric.isOpen_ball isOpen_Ioo (mem_nbhdCyl_self q₀.1 q₀.2 hr_b) hRI_b ψ_t
      (hψ_t_cd.mono subset_closure)
      (by dsimp [ψ_t, c, Pi.neg_apply]; rw [q₀.eta, hvMod_q₀]; ring)
      (fun q hq ↦ h_neg_v_le q (subset_parabolicDomain hopen hbdd (hRI_b hq))) hbnd_nv.1
    have hbnd_ψt_above : BddAbove ((fun y ↦ (ψ_t (y, q₀.2) - ψ_t (q₀.1, q₀.2)) /
        ‖q₀.1 - y‖ ^ α) '' {y | y ≠ q₀.1}) := by
      simpa only [hpt_ψt] using hbnd_ψt.1
    have hlap_le : nonlocalInfLap α (patchTestFun (-v) R_b I_b ψ_t) q₀.1 q₀.2 ≤
        nonlocalInfLap α ψ_t q₀.1 q₀.2 := by
      refine nonlocalInfLap_le_of_pointwise_le
        (patchTestFun_of_mem (mem_nbhdCyl_self q₀.1 q₀.2 hr_b)) (fun y ↦ ?_)
        hbnd_nv.2 hbnd_ψt_above
      by_cases hyR : y ∈ R_b
      · rw [patchTestFun_of_mem ⟨hyR, (mem_nbhdCyl_self q₀.1 q₀.2 hr_b).2⟩]
      · rw [patchTestFun_of_notMem (fun h ↦ hyR h.1)]
        exact h_neg_v_le (y, q₀.2) ⟨trivial, ht₀_slab⟩
    have hlap_ψt : nonlocalInfLap α ψ_t q₀.1 q₀.2 = -nonlocalInfLap α φ q₀.1 q₀.2 := by
      have heq_lap : nonlocalInfLap α ψ_t q₀.1 q₀.2 = nonlocalInfLap α (-φ) q₀.1 q₀.2 := by
        rw [nonlocalInfLap_def, nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapPos_def,
          nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
        have hdiff : ∀ y, ψ_t (y, q₀.2) - ψ_t (q₀.1, q₀.2) =
            (-φ) (y, q₀.2) - (-φ) (q₀.1, q₀.2) := fun y ↦ by dsimp [ψ_t]; ring
        simp only [hdiff]
      rw [heq_lap, nonlocalInfLap_neg]
    have hd_φ : DifferentiableAt ℝ (fun s ↦ φ (q₀.1, s)) q₀.2 :=
      differentiableAt_snd_of_contDiffOn isOpen_Ioo (hφ_cd.mono hRI_b)
        (mem_nbhdCyl_self q₀.1 q₀.2 hr_b)
    have hderiv_ψt : deriv (fun s ↦ ψ_t (q₀.1, s)) q₀.2 = -deriv (fun s ↦ φ (q₀.1, s)) q₀.2 :=
      (hd_φ.hasDerivAt.neg.add_const c).deriv
    have hpde := hφ_strict_pde q₀.1 q₀.2 (q₀.eta.symm ▸ hq₀_Ω)
    linarith
  let A_upp : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
    {v ∈ perronUpperClass α Ω φ | ∀ p ∈ parabolicDomain Ω, v p ≤ M}
  have hconst_upp : (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ M) ∈ perronUpperClass α Ω φ :=
    const_mem_perronUpperClass hα0 hopen hbdd (fun q hq ↦ hφ_bdd_slab q hq.1)
  have hconst_A : (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ M) ∈ A_upp :=
    ⟨hconst_upp, fun _ _ ↦ le_rfl⟩
  let v_M : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := bdyModifyUpper Ω (fun _ ↦ M) φ
  have hv_M_bnd : ∀ p ∈ parabolicDomain Ω, |v_M p| ≤ M := fun p hp ↦ by
    dsimp [v_M]
    by_cases hpΩ : p ∈ Ω
    · rw [bdyModifyUpper_of_mem hpΩ, abs_of_nonneg hM_nonneg]
    · rw [bdyModifyUpper_of_notMem hpΩ]; exact hφ_bdd_slab p hp
  have hv_M_A : v_M ∈ A_upp := by
    refine ⟨mem_perronUpperClass_iff.2 ⟨⟨M, hv_M_bnd⟩, ?_,
      continuousOn_const.congr (fun p hp ↦ bdyModifyUpper_of_mem hp), fun ζ hζ ↦ ?_,
      fun p hp ↦ (bdyModifyUpper_of_notMem hp.2).ge⟩,
      fun p hp ↦ (le_abs_self _).trans (hv_M_bnd p hp)⟩
    · rw [isViscositySupersol_def, neg_zero]
      refine ⟨upperSemicontinuousOn_congr upperSemicontinuousOn_const (fun p hp ↦ by
          simp only [Pi.neg_apply]; dsimp [v_M]; rw [bdyModifyUpper_of_mem hp]),
        hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ by
          simpa [abs_neg] using hv_M_bnd (x, t) ⟨trivial, ht⟩), ?_⟩
      intro x₀ t₀ hΩ N I _ hI hxI hsubΩ ψ_c _ heq hle hSN
      have hmin_t : IsLocalMin (fun t ↦ ψ_c (x₀, t)) t₀ := by
        refine Filter.eventually_of_mem (hI.mem_nhds hxI.2) fun t ht ↦ ?_
        have h1 := hle (x₀, t) ⟨hxI.1, ht⟩
        have hxIt : (x₀, t) ∈ Ω := hsubΩ ⟨hxI.1, ht⟩
        have h2 : (-v_M) (x₀, t) = -M := by
          simp only [Pi.neg_apply]; dsimp [v_M]; rw [bdyModifyUpper_of_mem hxIt]
        have h3 : (-v_M) (x₀, t₀) = -M := by
          simp only [Pi.neg_apply]; dsimp [v_M]; rw [bdyModifyUpper_of_mem hΩ]
        linarith [heq]
      have hderiv : deriv (fun t ↦ ψ_c (x₀, t)) t₀ = 0 := IsLocalMin.deriv_eq_zero hmin_t
      obtain ⟨y₀, hy₀⟩ := nonempty_ne_point hn x₀
      have h0 : patchTestFun (-v_M) N I ψ_c (x₀, t₀) = -M := by
        rw [patchTestFun_of_mem hxI, heq]; simp only [Pi.neg_apply]; dsimp [v_M]
        rw [bdyModifyUpper_of_mem hΩ]
      have hnonneg : ∀ y,
          0 ≤ (patchTestFun (-v_M) N I ψ_c (y, t₀) -
            patchTestFun (-v_M) N I ψ_c (x₀, t₀)) / ‖x₀ - y‖ ^ α := by
        intro y; rw [h0]; refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) α)
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
          have h1 := hle (y, t₀) ⟨hyN, hxI.2⟩
          have hy_in : (y, t₀) ∈ Ω := hsubΩ ⟨hyN, hxI.2⟩
          simp only [Pi.neg_apply] at h1; dsimp [v_M] at h1
          rw [bdyModifyUpper_of_mem hy_in] at h1
          linarith
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
          have ht₀_slab := (subset_parabolicDomain hopen hbdd hΩ).2
          have hb := (abs_le.1 (hv_M_bnd (y, t₀) ⟨trivial, ht₀_slab⟩)).2
          simp only [Pi.neg_apply]; linarith
      rw [nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapNeg_def]
      have hpos : 0 ≤ sSup ((fun y ↦ (patchTestFun (-v_M) N I ψ_c (y, t₀) -
          patchTestFun (-v_M) N I ψ_c (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) :=
        (hnonneg y₀).trans (le_csSup hSN ⟨y₀, hy₀, rfl⟩)
      have hneg : 0 ≤ sInf ((fun y ↦ (patchTestFun (-v_M) N I ψ_c (y, t₀) -
          patchTestFun (-v_M) N I ψ_c (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
        refine le_csInf ⟨_, y₀, hy₀, rfl⟩ ?_; rintro _ ⟨y, _, rfl⟩; exact hnonneg y
      linarith
    · have : (𝓝[Ω] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
      have hev : v_M =ᶠ[𝓝[Ω] ζ] fun _ ↦ M :=
        eventually_nhdsWithin_of_forall fun p hp ↦ bdyModifyUpper_of_mem hp
      rw [Filter.liminf_congr hev, Filter.liminf_const]
      exact (abs_le.1 (hφ_bdd_slab ζ (frontier_subset_parabolicDomain_diff hopen hbdd hζ).1)).2
  have hA_ne : A_upp.Nonempty := ⟨_, hconst_A⟩
  have hA_bnd : ∀ v ∈ A_upp, ∀ p ∈ parabolicDomain Ω, |v p| ≤ M :=
    fun v hv p hp ↦ abs_le.2
      ⟨(neg_nonpos.2 hM_nonneg).trans ((hφ_nonneg p).trans (hφ_le_upp v hv.1 p hp)), hv.2 p hp⟩
  let w₀ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := pointwiseInfFun A_upp
  have hw₀_bnd : ∀ p ∈ parabolicDomain Ω, |w₀ p| ≤ M := by
    intro p hp; dsimp [w₀]; rw [pointwiseInfFun_def, abs_le]; refine ⟨?_, ?_⟩
    · refine le_csInf ⟨M, _, hconst_A, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩; exact (abs_le.1 (hA_bnd v hv p hp)).1
    · exact csInf_le ⟨-M, by rintro _ ⟨v, hv, rfl⟩; exact (abs_le.1 (hA_bnd v hv p hp)).1⟩
        ⟨_, hconst_A, rfl⟩
  let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := lscEnv Ω w₀
  have hA_gr : ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧
      ∀ v ∈ A_upp, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc (timeInf Ω) (timeSup Ω),
        |v (x, t)| ≤ C * (1 + ‖x‖ ^ β) :=
    ⟨M + 1, by linarith, 0, le_rfl, hα0, fun v hv x t ht ↦ by
      have h1 := hA_bnd v hv (x, t) ⟨trivial, ht⟩
      rw [Real.rpow_zero]
      linarith⟩
  have hψ_sup : IsViscositySupersol α Ω 0 ψ :=
    isViscositySupersol_lscEnv_sInf hα0 hα1 hopen hbdd hA_ne hA_gr
      (fun v hv ↦ (mem_perronUpperClass_iff.1 hv.1).2.1)
  have hw₀_eq_upp : ∀ p ∈ parabolicDomain Ω, w₀ p = upperPerronSol α Ω φ p := by
    intro p hp; dsimp [w₀]; rw [upperPerronSol_def, pointwiseInfFun_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨M, _, hconst_upp, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      let v' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦ min (v q) M
      obtain ⟨⟨Mv, hMv⟩, hv_sup, hv_lsc, hv_bdy, hv_compl⟩ := mem_perronUpperClass_iff.1 hv
      have hv'_mem : v' ∈ A_upp := by
        refine ⟨mem_perronUpperClass_iff.2 ⟨⟨max Mv M, fun q hq ↦ abs_le.2
            ⟨le_min ((neg_le_neg (le_max_left Mv M)).trans (abs_le.1 (hMv q hq)).1)
              (by linarith [le_max_right Mv M]),
             (min_le_right _ _).trans (le_max_right _ _)⟩⟩, ?_,
          ContinuousOn.inf hv_lsc continuousOn_const, fun ζ hζ ↦ ?_,
          fun q hq ↦ le_min (hv_compl q hq) (abs_le.1 (hφ_bdd_slab q hq.1)).2⟩,
          fun _ _ ↦ min_le_right _ _⟩
        · rw [isViscositySupersol_def, neg_zero] at hv_sup ⊢
          have heq_neg : -v' = fun q ↦ max (-v q) (-M) := by
            ext q; dsimp [v', Pi.neg_apply]
            rcases le_total (v q) M with h | h
            · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
            · rw [min_eq_right h, max_eq_right (neg_le_neg h)]
          rw [heq_neg]
          exact isViscositySubsol_sup_of_le_one hα0 hα1 hopen hbdd hv_sup
            (isViscositySubsol_const hα0 Ω (-M))
        · rw [Filter.liminf_eq]
          refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
          have hbM : b < M :=
            hb.trans_le (abs_le.1 (hφ_bdd_slab ζ
              (frontier_subset_parabolicDomain_diff hopen hbdd hζ).1)).2
          have hev_v : ∀ᶠ q in 𝓝[Ω] ζ, b < v q :=
            Filter.eventually_lt_of_lt_liminf (hb.trans_le (hv_bdy ζ hζ))
              ⟨-(Mv + 1), Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hqΩ ↦ by
                linarith [(abs_le.1 (hMv q (subset_parabolicDomain hopen hbdd hqΩ))).1])⟩
          refine le_csSup ⟨max Mv M + 1, ?_⟩ (hev_v.mono fun q hqv ↦ (lt_min hqv hbM).le)
          rintro a ha
          have : (𝓝[Ω] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
          obtain ⟨q, hqa, hqΩ⟩ := (ha.and self_mem_nhdsWithin).exists
          have h1 := (abs_le.1 (hMv q (subset_parabolicDomain hopen hbdd hqΩ))).2
          exact hqa.trans ((min_le_left _ _).trans (h1.trans (by linarith [le_max_left Mv M])))
      have hle_v' : sInf {val : ℝ | ∃ w ∈ A_upp, w p = val} ≤ v' p :=
        csInf_le ⟨-M, by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.1 (hA_bnd u hu p hp)).1⟩
          ⟨v', hv'_mem, rfl⟩
      exact hle_v'.trans (min_le_left _ _)
    · refine le_csInf ⟨M, _, hconst_A, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact csInf_le ⟨-M, by
        rintro _ ⟨u, hu, rfl⟩
        exact (neg_nonpos.2 hM_nonneg).trans ((hφ_nonneg p).trans (hφ_le_upp u hu p hp))⟩
        ⟨v, hv.1, rfl⟩
  have hφ_le_w₀ : ∀ p ∈ parabolicDomain Ω, φ p ≤ w₀ p := fun p hp ↦ by
    dsimp [w₀]; rw [pointwiseInfFun_def]
    refine le_csInf ⟨M, _, hconst_A, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hφ_le_upp v hv.1 p hp
  have hw₀_le_φ_compl : ∀ p ∈ parabolicDomain Ω \ Ω, w₀ p ≤ φ p := fun p hp ↦ by
    dsimp [w₀]; rw [pointwiseInfFun_def]
    have hle : sInf {val : ℝ | ∃ w ∈ A_upp, w p = val} ≤ v_M p :=
      csInf_le ⟨-M, by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.1 (hA_bnd u hu p hp.1)).1⟩
        ⟨v_M, hv_M_A, rfl⟩
    exact hle.trans_eq (bdyModifyUpper_of_notMem hp.2)
  have hφ_le_ψ : ∀ p ∈ parabolicDomain Ω, φ p ≤ ψ p := by
    intro p hp
    have : (𝓝[parabolicDomain Ω] p).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hp)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont_p := Metric.tendsto_nhds.1 (hφ_cont.continuousAt.tendsto (x := p)) ε hε
    rw [Metric.eventually_nhds_iff_ball] at hcont_p
    obtain ⟨r, hr, hball⟩ := hcont_p
    have hinf_ge : φ p - ε ≤ ψ p := by
      dsimp [ψ]
      rw [lscEnv_def, PDE.lscEnvelopeOn_def]
      refine Filter.le_liminf_of_le
        (Filter.IsBoundedUnder.isCoboundedUnder_ge
          ⟨M, Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hq ↦
            (abs_le.1 (hw₀_bnd q hq)).2)⟩)
        (eventually_nhdsWithin_iff.2 (Filter.Eventually.mono (Metric.ball_mem_nhds p hr)
          fun q hq_b hq_s ↦ ?_))
      have h1 := abs_lt.1 (by simpa [Real.dist_eq] using hball q hq_b)
      linarith [hφ_le_w₀ q hq_s]
    linarith
  refine ⟨ψ, hξ₀, fun p hp ↦ (hφ_nonneg p).trans (hφ_le_ψ p hp),
    hψ_sup, fun δ hδ ↦ ?_, ?_⟩
  · let δ₁ := min (δ / 2) (1 / 2)
    have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ) (by positivity)
    refine ⟨min (δ₁ ^ 2) ((1 / 2) * k₀ * δ₁ ^ 2), by positivity, fun p hp hdist ↦ ?_⟩
    refine le_trans ?_ (hφ_le_ψ p hp)
    by_cases hx_far : δ₁ ≤ ‖p.1 - ξ₀.1‖
    · have hδ₁_le_R : δ₁ ≤ R := by
        have h1 : δ₁ ≤ 1 / 2 := min_le_right _ _
        dsimp [δ₁]; linarith
      have hsq : δ₁ ^ 2 ≤ min (‖p.1 - ξ₀.1‖ ^ 2) (R ^ 2) :=
        le_min (pow_le_pow_left₀ hδ₁.le hx_far 2) (pow_le_pow_left₀ hδ₁.le hδ₁_le_R 2)
      have hterm2_nonneg : 0 ≤ max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) * k₀ * (p.2 - ξ₀.2) ^ 2 :=
        mul_nonneg (mul_nonneg (hχ_nonneg p) hk₀_pos.le) (sq_nonneg _)
      exact (min_le_left _ _).trans (by dsimp [φ]; linarith)
    · push Not at hx_far
      have hδ₁_lt : δ₁ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have ht_far : δ₁ ≤ |p.2 - ξ₀.2| := by
        rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hdist
        rcases le_max_iff.1 hdist with hx | ht
        · linarith
        · linarith
      have hχ_ge : 1 / 2 ≤ max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) := by
        have h1 : 1 / 2 ≤ R - ‖p.1 - ξ₀.1‖ := by linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]
        exact le_trans (le_min (by norm_num) h1) (le_max_right _ _)
      have htsq : δ₁ ^ 2 ≤ (p.2 - ξ₀.2) ^ 2 := by
        nlinarith [sq_abs (p.2 - ξ₀.2), abs_nonneg (p.2 - ξ₀.2)]
      have hprod : (1 / 2) * k₀ * δ₁ ^ 2 ≤
          max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) * k₀ * (p.2 - ξ₀.2) ^ 2 := by
        calc (1 / 2) * k₀ * δ₁ ^ 2
            ≤ max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) * k₀ * δ₁ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ_ge hk₀_pos.le)
                (sq_nonneg _)
          _ ≤ max 0 (min 1 (R - ‖p.1 - ξ₀.1‖)) * k₀ * (p.2 - ξ₀.2) ^ 2 :=
              mul_le_mul_of_nonneg_left htsq (mul_nonneg (hχ_nonneg p) hk₀_pos.le)
      exact (min_le_right _ _).trans
        (by dsimp [φ]; linarith [le_min (sq_nonneg ‖p.1 - ξ₀.1‖) (sq_nonneg R)])
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hlim_φ : ∀ᶠ p in 𝓝[parabolicDomain Ω] ξ₀, dist (φ p) 0 < ε :=
      Metric.tendsto_nhds.1 (show Tendsto φ (𝓝[parabolicDomain Ω] ξ₀) (𝓝 0) by
        rw [← hφ_zero]; exact hφ_cont.continuousAt.continuousWithinAt) ε hε
    have hlim_upp : ∀ᶠ p in 𝓝[Ω] ξ₀, dist (upperPerronSol α Ω φ p) 0 < ε :=
      Metric.tendsto_nhds.1 (by
        simpa [hφ_zero] using ((isRegularBoundaryPoint_iff α Ω φ ξ₀).1 hreg).2.1) ε hε
    rw [eventually_nhdsWithin_iff] at hlim_φ hlim_upp ⊢
    refine (hlim_φ.and hlim_upp).mono fun p ⟨hp_φ, hp_upp⟩ hp_slab ↦ ?_
    have hlow : 0 ≤ ψ p := (hφ_nonneg p).trans (hφ_le_ψ p hp_slab)
    have hψ_le_w₀ : ψ p ≤ w₀ p := PDE.lscEnvelopeOn_le hw₀_bnd hp_slab
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlow]
    by_cases hpΩ : p ∈ Ω
    · have h1 : upperPerronSol α Ω φ p < ε := by
        have hd := hp_upp hpΩ
        rw [Real.dist_eq, sub_zero] at hd
        exact (le_abs_self _).trans_lt hd
      linarith [hw₀_eq_upp p hp_slab]
    · have h1 : φ p < ε := by
        have hd := hp_φ hp_slab
        rw [Real.dist_eq, sub_zero] at hd
        exact (le_abs_self _).trans_lt hd
      linarith [hw₀_le_φ_compl p ⟨hp_slab, hpΩ⟩]

end Semibarriers

end Papers.arxiv_2609_11311
