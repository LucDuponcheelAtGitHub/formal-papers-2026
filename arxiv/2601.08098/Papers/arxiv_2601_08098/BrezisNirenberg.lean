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

public import Papers.arxiv_2601_08098.TalentiComparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Radial Brezis–Nirenberg Problem on the Unit Ball in $\mathbb{R}^3$

This module formalizes the complete radial existence and non-existence characterization for
positive $C^2[0, 1]$ solutions of the three-dimensional critical Brezis–Nirenberg Dirichlet
problem
$$u''(r) + \frac{2}{r} u'(r) + \lambda u(r) + u(r)^5 = 0 \quad \text{on } (0, 1), \qquad
  u'(0) = u(1) = 0,$$
together with Korman's shoot-and-scale amplitude transformation $u(r) = \lambda^{1/4} z(r)$
(`arXiv:2601.08098v1`, `p-Pohozhaev5.tex:180-198`), under standard Lean axioms alone.

## Main declarations

* `Papers.arxiv_2601_08098.IsPositiveBrezisNirenbergSolution`: predicate for positive radial
  $C^2[0, 1]$ solutions of $u'' + \frac{2}{r} u' + \lambda u + u^5 = 0$ on $(0, 1)$,
  $u'(0) = u(1) = 0$, $u > 0$ on $[0, 1)$.
* `Papers.arxiv_2601_08098.isRadialLaplaceSolution_brezisNirenberg_scale_iff`: shoot-and-scale
  equivalence $u(r) = \lambda^{1/4} z(r)$ between $f(u) = \lambda u + u^5$ and
  $g(z) = \lambda (z + z^5)$ for $\lambda > 0$.
* `Papers.arxiv_2601_08098.brezisNirenberg_lambda_mem_Ioo`: necessity
  $(\exists u, \text{IsPositiveBrezisNirenbergSolution } \lambda\, u) \implies
  \lambda \in (\pi^2 / 4, \pi^2)$.
* `Papers.arxiv_2601_08098.firstZeroShoot`: first positive zero $R(a) \in (\pi / 2, \pi)$ of
  `shootSol a` for $a > 0$, proved continuous on $(0, \infty)$ with
  $\lim_{a \to 0^+} R(a) = \pi$ and $\lim_{a \to \infty} R(a) = \pi / 2$.
* `Papers.arxiv_2601_08098.exists_positiveBrezisNirenbergSolution_of_mem_Ioo`: sufficiency
  $\lambda \in (\pi^2 / 4, \pi^2) \implies \exists u,
  \text{IsPositiveBrezisNirenbergSolution } \lambda\, u$.
* `Papers.arxiv_2601_08098.brezisNirenberg_positive_solution_iff`: sharp necessary and
  sufficient criterion $\lambda \in (\pi^2 / 4, \pi^2)$.
* `Papers.arxiv_2601_08098.witness_positiveBrezisNirenbergSolution_half_pi_sq`: concrete
  positive radial Brezis–Nirenberg witness at $\lambda = \pi^2 / 2$.

## Source correspondence

* `p-Pohozhaev5.tex:180-187` (`\label{p3a}`, Theorem 2.1): sharp interval
  $\pi^2 / 4 < \lambda < \pi^2$ for positive radial solutions of
  $u'' + \frac{2}{r} u' + \lambda u + u^5 = 0$, $u'(0) = u(1) = 0$
  (`brezisNirenberg_lambda_mem_Ioo`, `exists_positiveBrezisNirenbergSolution_of_mem_Ioo`,
  `brezisNirenberg_positive_solution_iff`).
* `p-Pohozhaev5.tex:193-198`: shoot-and-scale reduction $u = \lambda^{1/4} z$ solving
  $z'' + \frac{2}{r} z' + \lambda (z + z^5) = 0$
  (`isRadialLaplaceSolution_brezisNirenberg_scale_iff`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_08098

open Set Filter Topology intervalIntegral MeasureTheory

/-! ### Positive Radial Brezis–Nirenberg Solutions and Shoot-and-Scale Equivalence -/

/-- Predicate stating that $u \in C^2[0, 1]$ is a positive radial solution of the
three-dimensional critical Brezis–Nirenberg Dirichlet problem
$u''(r) + \frac{2}{r} u'(r) + \lambda u(r) + u(r)^5 = 0$ on $(0, 1)$ with $u'(0) = u(1) = 0$
and $u(r) > 0$ for all $r \in [0, 1)$. -/
def IsPositiveBrezisNirenbergSolution (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  IsRadialLaplaceSolution 3 (fun t ↦ lam * t + t ^ 5) u ∧
    ∀ r ∈ Ico (0 : ℝ) 1, 0 < u r

theorem isPositiveBrezisNirenbergSolution_def (lam : ℝ) (u : ℝ → ℝ) :
    IsPositiveBrezisNirenbergSolution lam u =
      (IsRadialLaplaceSolution 3 (fun t ↦ lam * t + t ^ 5) u ∧
        ∀ r ∈ Ico (0 : ℝ) 1, 0 < u r) := rfl

@[simp]
theorem isPositiveBrezisNirenbergSolution_iff (lam : ℝ) (u : ℝ → ℝ) :
    IsPositiveBrezisNirenbergSolution lam u ↔
      IsRadialLaplaceSolution 3 (fun t ↦ lam * t + t ^ 5) u ∧
        ∀ r ∈ Ico (0 : ℝ) 1, 0 < u r := Iff.rfl

private theorem integral_pos_on_unit {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ g r) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hg_pos : 0 < g r₀) :
    0 < ∫ r in (0 : ℝ)..1, g r := by
  rw [integral_of_le zero_le_one]
  refine (MeasureTheory.integral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
  · have h_ioo : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)), r ∈ Ioo (0 : ℝ) 1 := by
      have h1 : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ioc (0 : ℝ) 1)) := by
        rw [compl_mem_ae_iff, Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
        simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h1] with r hr1 hr2
      exact ⟨hr1.1, lt_of_le_of_ne hr1.2 hr2⟩
    filter_upwards [h_ioo] with r hr
    exact hg_nn r hr
  · exact hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hopen : IsOpen ((Ioo (0 : ℝ) 1) ∩ g ⁻¹' Ioi 0) :=
      (hg_cont.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    have hne : ((Ioo (0 : ℝ) 1) ∩ g ⁻¹' Ioi 0).Nonempty := ⟨r₀, hr₀, hg_pos⟩
    have hsub : (Ioo (0 : ℝ) 1) ∩ g ⁻¹' Ioi 0 ⊆ Function.support g ∩ Ioc 0 1 := by
      intro r hr
      exact ⟨ne_of_gt hr.2, Ioo_subset_Ioc_self hr.1⟩
    rw [Measure.restrict_apply' measurableSet_Ioc]
    exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub)

private theorem isRadialLaplaceSolution_const_mul {c : ℝ} {f g z : ℝ → ℝ}
    (hf : ∀ t : ℝ, f (c * t) = c * g t) (hz : IsRadialLaplaceSolution 3 g z) :
    IsRadialLaplaceSolution 3 f (fun r ↦ c * z r) := by
  have hs_ud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine
    { contDiffOn_u := contDiffOn_const.mul hz.contDiffOn_u
      radial_eq := ?_
      deriv_zero := ?_
      eval_one := by simp [hz.eval_one] }
  · intro r hr
    have hd1_u : deriv (fun s ↦ c * z s) =ᶠ[𝓝 r] fun s ↦ c * deriv z s := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs_mem
      exact ((differentiableAt_of_contDiffOn_Icc (by norm_num) hz.contDiffOn_u
        hs_mem).hasDerivAt.const_mul c).deriv
    have hd2_u : deriv (deriv (fun s ↦ c * z s)) r = c * deriv (deriv z) r := by
      rw [hd1_u.deriv_eq]
      have hddz := hasDerivAt_deriv_of_contDiffOn_two hz.contDiffOn_u hr
      exact ((hddz.congr_deriv hddz.deriv.symm).const_mul c).deriv
    rw [hd2_u, hd1_u.self_of_nhds, hf (z r)]
    have hzr := hz.radial_eq r hr
    push_cast at hzr ⊢
    calc
      c * deriv (deriv z) r + ((3 : ℝ) - 1) / r * (c * deriv z r) + c * g (z r) =
          c * (deriv (deriv z) r + ((3 : ℝ) - 1) / r * deriv z r + g (z r)) := by ring
      _ = 0 := by rw [hzr, mul_zero]
  · have hd_z0 : DifferentiableWithinAt ℝ z (Icc 0 1) 0 :=
      hz.contDiffOn_u.differentiableOn (by norm_num) 0 (left_mem_Icc.mpr zero_le_one)
    have h := (hd_z0.hasDerivWithinAt.const_mul c).derivWithin
      (hs_ud 0 (left_mem_Icc.mpr zero_le_one))
    change derivWithin (fun r ↦ c * z r) (Icc 0 1) 0 = _ at h
    rw [h, hz.deriv_zero, mul_zero]

/-- Shoot-and-scale amplitude transformation: for $\lambda > 0$, $u(r) = \lambda^{1/4} z(r)$
solves $u'' + \frac{2}{r} u' + \lambda u + u^5 = 0$ on $(0, 1)$ with $u'(0) = u(1) = 0$ if and
only if $z$ solves $z'' + \frac{2}{r} z' + \lambda (z + z^5) = 0$ on $(0, 1)$ with
$z'(0) = z(1) = 0$. -/
theorem isRadialLaplaceSolution_brezisNirenberg_scale_iff {lam : ℝ} (hlam : 0 < lam)
    (z : ℝ → ℝ) :
    IsRadialLaplaceSolution 3 (fun t ↦ lam * t + t ^ 5)
      (fun r ↦ lam ^ (1 / 4 : ℝ) * z r) ↔
      IsRadialLaplaceSolution 3 (fun t ↦ lam * (t + t ^ 5)) z := by
  set c := lam ^ (1 / 4 : ℝ)
  have hc_ne : c ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlam (1 / 4 : ℝ))
  have hc4 : c ^ 4 = lam := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlam)]
    norm_num
  have hnl : ∀ t : ℝ, lam * (c * t) + (c * t) ^ 5 = c * (lam * (t + t ^ 5)) := fun t ↦ by
    calc
      lam * (c * t) + (c * t) ^ 5 = lam * c * t + c ^ 4 * c * t ^ 5 := by ring
      _ = lam * c * t + lam * c * t ^ 5 := by rw [hc4]
      _ = c * (lam * (t + t ^ 5)) := by ring
  constructor
  · intro hu
    have hinv := isRadialLaplaceSolution_const_mul (c := c⁻¹)
      (f := fun t ↦ lam * (t + t ^ 5)) (g := fun s ↦ lam * s + s ^ 5)
      (fun s ↦ by
        have h := hnl (c⁻¹ * s)
        rw [mul_inv_cancel_left₀ hc_ne] at h
        field_simp [hc_ne] at h ⊢
        linarith) hu
    simpa [inv_mul_cancel_left₀ hc_ne] using hinv
  · exact isRadialLaplaceSolution_const_mul hnl

/-! ### Necessity of $\lambda \in (\pi^2 / 4, \pi^2)$ -/

private theorem primitiveF_brezisNirenberg (lam t : ℝ) :
    primitiveF (fun s ↦ lam * s + s ^ 5) t = (1 / 2 : ℝ) * lam * t ^ 2 + (1 / 6 : ℝ) * t ^ 6 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ (1 / 2 : ℝ) * lam * x ^ 2 + (1 / 6 : ℝ) * x ^ 6)
      (lam * s + s ^ 5) s := by
    intro s
    have h := ((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * lam)).add
      ((hasDerivAt_pow 6 s).const_mul (1 / 6 : ℝ))
    change HasDerivAt (fun x ↦ (1 / 2 : ℝ) * lam * x ^ 2 + (1 / 6 : ℝ) * x ^ 6) _ s at h
    exact h.congr_deriv (by ring)
  have hf_cont : Continuous (fun s : ℝ ↦ lam * s + s ^ 5) :=
    (continuous_const.mul continuous_id).add (continuous_pow 5)
  rw [primitiveF_def,
    integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hf_cont.intervalIntegrable 0 t)]
  ring

private theorem tendsto_endpoints_radial {n : ℕ} {f u : ℝ → ℝ}
    (hu : IsRadialLaplaceSolution n f u) :
    Tendsto u (𝓝[>] 0) (𝓝 (u 0)) ∧
      Tendsto u (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (deriv u) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (deriv u) (𝓝[<] 1) (𝓝 (derivWithin u (Icc 0 1) 1)) := by
  have hs_ud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hgt_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs_mem
    exact Ioo_subset_Icc_self hs_mem
  have hlt_le : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs_mem
    exact Ioo_subset_Icc_self hs_mem
  refine ⟨(hu.contDiffOn_u.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_left hgt_le, ?_,
    ?_, ?_⟩
  · have h := (hu.contDiffOn_u.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).mono_left hlt_le
    rwa [hu.eval_one] at h
  · have hc := (hu.contDiffOn_u.continuousOn_derivWithin hs_ud (by norm_num) 0
      (left_mem_Icc.mpr zero_le_one)).mono_left hgt_le
    rw [hu.deriv_zero] at hc
    exact hc.congr' (Eventually.mp (Ioo_mem_nhdsGT zero_lt_one)
      (Eventually.of_forall fun s hs_mem ↦ derivWithin_Icc_eq_deriv_of_mem_Ioo u hs_mem))
  · have hc := (hu.contDiffOn_u.continuousOn_derivWithin hs_ud (by norm_num) 1
      (right_mem_Icc.mpr zero_le_one)).mono_left hlt_le
    exact hc.congr' (Eventually.mp (Ioo_mem_nhdsLT zero_lt_one)
      (Eventually.of_forall fun s hs_mem ↦ derivWithin_Icc_eq_deriv_of_mem_Ioo u hs_mem))

private theorem boundary_deriv_eq_neg_integral_dim3 {f u : ℝ → ℝ} (hf : Continuous f)
    (hu : IsRadialLaplaceSolution 3 f u) :
    derivWithin u (Icc 0 1) 1 = -∫ r in (0 : ℝ)..1, r ^ 2 * f (u r) := by
  have hp2 : IsRadialPLaplaceSolution 2 3 f u := (isRadialPLaplaceSolution_two_iff 3 f u).mpr hu
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ s ^ 2 * deriv u s) (-(r ^ 2 * f (u r))) r := by
    intro r hr
    simpa only [Nat.add_sub_cancel, pLaplacePhi_two] using
      hasDerivAt_radial_flux (by norm_num : 1 ≤ 3) hp2 hr
  obtain ⟨_, _, hdu0, hdu1⟩ := tendsto_endpoints_radial hu
  have hlim0 : Tendsto (fun s ↦ s ^ 2 * deriv u s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_pow 2).continuousAt).tendsto.mono_left nhdsWithin_le_nhds).mul hdu0
  have hlim1 : Tendsto (fun s ↦ s ^ 2 * deriv u s) (𝓝[<] 1) (𝓝 (derivWithin u (Icc 0 1) 1)) := by
    simpa using (((continuous_pow 2).continuousAt).tendsto.mono_left nhdsWithin_le_nhds).mul hdu1
  have hint : IntervalIntegrable (fun r ↦ -(r ^ 2 * f (u r))) volume 0 1 :=
    (((continuousOn_pow 2).mul (hf.comp_continuousOn hu.contDiffOn_u.continuousOn)).neg
      ).intervalIntegrable_of_Icc zero_le_one
  have hftc := integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hint hlim0 hlim1
  rw [intervalIntegral.integral_neg, sub_zero] at hftc
  exact hftc.symm

/-- Any positive radial $C^2[0, 1]$ solution of
$u'' + \frac{2}{r} u' + \lambda u + u^5 = 0$ on $(0, 1)$ with $u'(0) = u(1) = 0$ satisfies
$\pi^2 / 4 < \lambda < \pi^2$. -/
theorem brezisNirenberg_lambda_mem_Ioo {lam : ℝ} {u : ℝ → ℝ}
    (hu_pos : IsPositiveBrezisNirenbergSolution lam u) :
    lam ∈ Ioo (Real.pi ^ 2 / 4) (Real.pi ^ 2) := by
  rcases hu_pos with ⟨hu, hpos⟩
  have hu0_pos : 0 < u 0 := hpos 0 ⟨le_rfl, zero_lt_one⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hu_half_pos : 0 < u (1 / 2) := hpos (1 / 2) ⟨by norm_num, by norm_num⟩
  have hlam_pos : 0 < lam := by
    by_contra hle0
    push Not at hle0
    have hf_cont : Continuous (fun t : ℝ ↦ lam * t + t ^ 5) :=
      (continuous_const.mul continuous_id).add (continuous_pow 5)
    have hcl := pohozhaev_laplace_classical (by norm_num : 1 ≤ 3) hf_cont hu
    have hcongr : (∫ r in (0 : ℝ)..1,
        (2 * ((3 : ℕ) : ℝ) * primitiveF (fun t ↦ lam * t + t ^ 5) (u r) +
          (2 - ((3 : ℕ) : ℝ)) * u r * (lam * u r + (u r) ^ 5)) * r ^ (3 - 1)) =
        2 * lam * ∫ r in (0 : ℝ)..1, (u r) ^ 2 * r ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r _ ↦ ?_)
      rw [primitiveF_brezisNirenberg]
      push_cast
      ring
    rw [hcongr] at hcl
    have hint_u2_pos : 0 < ∫ r in (0 : ℝ)..1, (u r) ^ 2 * r ^ 2 :=
      integral_pos_on_unit ((hu.contDiffOn_u.continuousOn.pow 2).mul (continuousOn_pow 2))
        (fun r _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hhalf_mem
        (mul_pos (sq_pos_of_pos hu_half_pos) (by norm_num))
    rcases lt_or_eq_of_le hle0 with hneg | rfl
    · have hlhs_neg : 2 * lam * (∫ r in (0 : ℝ)..1, (u r) ^ 2 * r ^ 2) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hint_u2_pos
      nlinarith [sq_nonneg (derivWithin u (Icc 0 1) 1)]
    · have hsq0 : (derivWithin u (Icc 0 1) 1) ^ 2 = 0 := by linarith
      have hdu1_zero : derivWithin u (Icc 0 1) 1 = 0 := sq_eq_zero_iff.mp hsq0
      have hflux := boundary_deriv_eq_neg_integral_dim3 hf_cont hu
      have hint_u5_pos : 0 < ∫ r in (0 : ℝ)..1, r ^ 2 * (0 * u r + (u r) ^ 5) :=
        integral_pos_on_unit
          ((continuousOn_pow 2).mul
            ((continuousOn_const.mul hu.contDiffOn_u.continuousOn).add
              (hu.contDiffOn_u.continuousOn.pow 5)))
          (fun r hr ↦ by
            have hur := hpos r (Ioo_subset_Ico_self hr)
            positivity)
          hhalf_mem
          (by
            have h5 : 0 < (u (1 / 2)) ^ 5 := pow_pos hu_half_pos 5
            positivity)
      linarith
  have hlam_gt_quarter : Real.pi ^ 2 / 4 < lam := by
    by_contra hle_q
    push Not at hle_q
    have hu_abs : IsRadialLaplaceSolution 3 (fun t ↦ lam * t + t * |t| ^ ((5 : ℝ) - 1)) u := by
      refine
        { contDiffOn_u := hu.contDiffOn_u
          radial_eq := ?_
          deriv_zero := hu.deriv_zero
          eval_one := hu.eval_one }
      intro r hr
      have hur : 0 < u r := hpos r (Ioo_subset_Ico_self hr)
      have hp5 : u r * |u r| ^ ((5 : ℝ) - 1) = (u r) ^ 5 := by
        rw [abs_of_pos hur, show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [hp5]
      exact hu.radial_eq r hr
    have hu_zero := eq_zero_of_radial_semilinear_dim3 (le_rfl : (5 : ℝ) ≤ 5)
      ⟨hlam_pos, hle_q⟩ hu_abs 0 (left_mem_Icc.mpr zero_le_one)
    linarith
  refine ⟨hlam_gt_quarter, ?_⟩
  by_contra hge_pi2
  push Not at hge_pi2
  -- First-eigenfunction comparison with sin(pi * r) for w(r) = r * u(r)
  set B : ℝ → ℝ := fun r ↦
    (u r + r * deriv u r) * Real.sin (Real.pi * r) -
      Real.pi * r * u r * Real.cos (Real.pi * r)
  have hd_B : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt B
        (((Real.pi ^ 2 - lam) * r * u r - r * (u r) ^ 5) * Real.sin (Real.pi * r)) r := by
    intro r hr
    have hd_u := (differentiableAt_of_contDiffOn_Icc (by norm_num) hu.contDiffOn_u hr).hasDerivAt
    have hd_du_w := hasDerivAt_deriv_of_contDiffOn_two hu.contDiffOn_u hr
    have hd_du := hd_du_w.congr_deriv hd_du_w.deriv.symm
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi r := by
      have h := (hasDerivAt_id r).const_mul Real.pi
      change HasDerivAt (fun s : ℝ ↦ Real.pi * s) _ r at h
      exact h.congr_deriv (mul_one _)
    have hd_sin := (Real.hasDerivAt_sin (Real.pi * r)).comp r hlin
    have hd_cos := (Real.hasDerivAt_cos (Real.pi * r)).comp r hlin
    have hd1 := (hd_u.add ((hasDerivAt_id r).mul hd_du)).mul hd_sin
    have hd2 := (((hasDerivAt_id r).const_mul Real.pi).mul hd_u).mul hd_cos
    have hd := hd1.sub hd2
    change HasDerivAt B _ r at hd
    refine hd.congr_deriv ?_
    dsimp only [id, Function.comp]
    have heq := hu.radial_eq r hr
    push_cast at heq
    have hd2_r : r * deriv (deriv u) r = -2 * deriv u r - lam * r * u r - r * (u r) ^ 5 := by
      have hmul : r * (deriv (deriv u) r + ((3 : ℝ) - 1) / r * deriv u r +
          (lam * u r + (u r) ^ 5)) = 0 := by
        rw [heq, mul_zero]
      have hdiv : r * (((3 : ℝ) - 1) / r * deriv u r) = 2 * deriv u r := by
        field_simp [ne_of_gt hr.1]
        ring
      linarith
    calc
      (deriv u r + (1 * deriv u r + r * deriv (deriv u) r)) * Real.sin (Real.pi * r) +
          (u r + r * deriv u r) * (Real.cos (Real.pi * r) * Real.pi) -
        ((Real.pi * 1 * u r + Real.pi * r * deriv u r) * Real.cos (Real.pi * r) +
          Real.pi * r * u r * (-Real.sin (Real.pi * r) * Real.pi)) =
        (2 * deriv u r + r * deriv (deriv u) r + Real.pi ^ 2 * r * u r) *
          Real.sin (Real.pi * r) := by ring
      _ = (((Real.pi ^ 2 - lam) * r * u r - r * (u r) ^ 5) * Real.sin (Real.pi * r)) := by
        rw [hd2_r]
        ring
  obtain ⟨hu0_lim, hu1_lim, hdu0, hdu1⟩ := tendsto_endpoints_radial hu
  have hc_sin_pi : Continuous fun r : ℝ ↦ Real.sin (Real.pi * r) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hc_cos_pi : Continuous fun r : ℝ ↦ Real.cos (Real.pi * r) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hB0 : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hr0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hs0 := (hc_sin_pi.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    have hc0 := (hc_cos_pi.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    have h := ((hu0_lim.add (hr0.mul hdu0)).mul hs0).sub
      ((((tendsto_const_nhds (x := Real.pi)).mul hr0).mul hu0_lim).mul hc0)
    have hval : (u 0 + 0 * 0) * Real.sin (Real.pi * 0) -
        Real.pi * 0 * u 0 * Real.cos (Real.pi * 0) = 0 := by simp
    rw [hval] at h
    exact h.congr (fun _ ↦ rfl)
  have hB1 : Tendsto B (𝓝[<] 1) (𝓝 0) := by
    have hr1 : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hs1 := (hc_sin_pi.continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    have hc1 := (hc_cos_pi.continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    have h := ((hu1_lim.add (hr1.mul hdu1)).mul hs1).sub
      ((((tendsto_const_nhds (x := Real.pi)).mul hr1).mul hu1_lim).mul hc1)
    have hval : (0 + 1 * derivWithin u (Icc 0 1) 1) * Real.sin (Real.pi * 1) -
        Real.pi * 1 * 0 * Real.cos (Real.pi * 1) = 0 := by simp
    rw [hval] at h
    exact h.congr (fun _ ↦ rfl)
  set dB : ℝ → ℝ := fun r ↦
    ((Real.pi ^ 2 - lam) * r * u r - r * (u r) ^ 5) * Real.sin (Real.pi * r)
  have hdB_cont : ContinuousOn dB (Icc 0 1) :=
    ((((continuousOn_const.mul continuousOn_id).mul hu.contDiffOn_u.continuousOn).sub
      (continuousOn_id.mul (hu.contDiffOn_u.continuousOn.pow 5))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
  have hftc := integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd_B
    (hdB_cont.intervalIntegrable_of_Icc zero_le_one) hB0 hB1
  have hint_neg_pos : 0 < ∫ r in (0 : ℝ)..1, -dB r := by
    refine integral_pos_on_unit hdB_cont.neg ?_ hhalf_mem ?_
    · intro r hr
      dsimp only [dB, Pi.neg_apply]
      have hur : 0 < u r := hpos r (Ioo_subset_Ico_self hr)
      have hsin_r : 0 < Real.sin (Real.pi * r) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr.1)
          (by nlinarith [Real.pi_pos, hr.2])
      have h1 : (Real.pi ^ 2 - lam) * r * u r ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hr.1)) (le_of_lt hur)
      have h2 : 0 < r * (u r) ^ 5 := mul_pos hr.1 (pow_pos hur 5)
      nlinarith
    · dsimp only [dB, Pi.neg_apply]
      have hsin_half : 0 < Real.sin (Real.pi * (1 / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by norm_num))
          (by linarith [Real.pi_pos])
      have h1 : (Real.pi ^ 2 - lam) * (1 / 2) * u (1 / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)) (le_of_lt hu_half_pos)
      have h2 : 0 < (1 / 2 : ℝ) * (u (1 / 2)) ^ 5 := mul_pos (by norm_num) (pow_pos hu_half_pos 5)
      nlinarith
  rw [intervalIntegral.integral_neg] at hint_neg_pos
  linarith

/-! ### Rescaling `shootSol a` from a First Zero $R \in (0, 7/2)$ -/

/-- If `shootSol a` ($a > 0$) has a first zero at $R \in (0, 7/2)$, then the rescaled profile
$u(r) = \sqrt{R} \, v_a(R r)$ is a positive radial Brezis–Nirenberg solution on $[0, 1]$ with
parameter $\lambda = R^2$. -/
theorem isPositiveBrezisNirenbergSolution_of_shootSol_zero {a R : ℝ} (ha : 0 < a)
    (hR : R ∈ Ioo (0 : ℝ) (7 / 2)) (hvR : shootSol a R = 0)
    (hv_pos : ∀ s ∈ Ico 0 R, 0 < shootSol a s) :
    IsPositiveBrezisNirenbergSolution (R ^ 2) (fun r ↦ Real.sqrt R * shootSol a (R * r)) := by
  set u : ℝ → ℝ := fun r ↦ Real.sqrt R * shootSol a (R * r)
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR.1
  have hsqrt4 : (Real.sqrt R) ^ 4 = R ^ 2 := by
    calc
      (Real.sqrt R) ^ 4 = ((Real.sqrt R) ^ 2) ^ 2 := by ring
      _ = R ^ 2 := by rw [Real.sq_sqrt (le_of_lt hR.1)]
  have hc2_v := contDiff_shootSol a
  have hc1_v : ContDiff ℝ 1 (shootSol a) := hc2_v.of_le (by norm_num)
  have hc1_dv : ContDiff ℝ 1 (deriv (shootSol a)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hc2_v
    exact hc2_v.2.2
  have hc2_u : ContDiff ℝ 2 u :=
    contDiff_const.mul ((contDiff_shootSol a).comp (contDiff_const.mul contDiff_id))
  have hd_u : ∀ r : ℝ, HasDerivAt u (R * Real.sqrt R * deriv (shootSol a) (R * r)) r := by
    intro r
    have hlin : HasDerivAt (fun s : ℝ ↦ R * s) R r := by
      have h := (hasDerivAt_id r).const_mul R
      change HasDerivAt (fun s : ℝ ↦ R * s) _ r at h
      exact h.congr_deriv (mul_one R)
    have hd := (((hc1_v.differentiable one_ne_zero (R * r)).hasDerivAt).comp r hlin).const_mul
      (Real.sqrt R)
    change HasDerivAt u _ r at hd
    exact hd.congr_deriv (by ring)
  have hdu_fn : deriv u = fun r ↦ R * Real.sqrt R * deriv (shootSol a) (R * r) :=
    funext fun r ↦ (hd_u r).deriv
  have hd2_u : ∀ r : ℝ,
      HasDerivAt (deriv u) (R ^ 2 * Real.sqrt R * deriv (deriv (shootSol a)) (R * r)) r := by
    intro r
    rw [hdu_fn]
    have hlin : HasDerivAt (fun s : ℝ ↦ R * s) R r := by
      have h := (hasDerivAt_id r).const_mul R
      change HasDerivAt (fun s : ℝ ↦ R * s) _ r at h
      exact h.congr_deriv (mul_one R)
    have hd := (((hc1_dv.differentiable one_ne_zero (R * r)).hasDerivAt).comp r hlin).const_mul
      (R * Real.sqrt R)
    change HasDerivAt (fun s ↦ R * Real.sqrt R * deriv (shootSol a) (R * s)) _ r at hd
    exact hd.congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · refine
      { contDiffOn_u := hc2_u.contDiffOn
        radial_eq := ?_
        deriv_zero := ?_
        eval_one := by simp [u, hvR] }
    · intro r hr
      have hs_mem : R * r ∈ Ioo (0 : ℝ) (7 / 2) :=
        ⟨mul_pos hR.1 hr.1, lt_trans (mul_lt_of_lt_one_right hR.1 hr.2) hR.2⟩
      have hode := shootSol_ode ha hs_mem
      rw [(hd2_u r).deriv, (hd_u r).deriv]
      have hu5 : (u r) ^ 5 = R ^ 2 * Real.sqrt R * (shootSol a (R * r)) ^ 5 := by
        dsimp only [u]
        calc
          (Real.sqrt R * shootSol a (R * r)) ^ 5 =
              (Real.sqrt R) ^ 4 * Real.sqrt R * (shootSol a (R * r)) ^ 5 := by ring
          _ = R ^ 2 * Real.sqrt R * (shootSol a (R * r)) ^ 5 := by rw [hsqrt4]
      rw [hu5]
      dsimp only [u]
      have hdiv : ((3 : ℝ) - 1) / r * (R * Real.sqrt R * deriv (shootSol a) (R * r)) =
          R ^ 2 * Real.sqrt R * (2 / (R * r) * deriv (shootSol a) (R * r)) := by
        field_simp [ne_of_gt hr.1, ne_of_gt hR.1]
        ring
      push_cast
      rw [hdiv]
      calc
        R ^ 2 * Real.sqrt R * deriv (deriv (shootSol a)) (R * r) +
            R ^ 2 * Real.sqrt R * (2 / (R * r) * deriv (shootSol a) (R * r)) +
            (R ^ 2 * (Real.sqrt R * shootSol a (R * r)) +
              R ^ 2 * Real.sqrt R * (shootSol a (R * r)) ^ 5) =
          R ^ 2 * Real.sqrt R *
            (deriv (deriv (shootSol a)) (R * r) + 2 / (R * r) * deriv (shootSol a) (R * r) +
              shootSol a (R * r) + (shootSol a (R * r)) ^ 5) := by ring
        _ = 0 := by rw [hode, mul_zero]
    · have hs_ud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
        uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)
      rw [(hd_u 0).hasDerivWithinAt.derivWithin hs_ud]
      simp
  · intro r hr
    exact mul_pos hsqrt_pos (hv_pos (R * r)
      ⟨mul_nonneg (le_of_lt hR.1) hr.1, mul_lt_of_lt_one_right hR.1 hr.2⟩)

/-! ### Properties, Continuity, and Asymptotics of the First Zero $R(a)$ -/

private theorem exists_nonpos_shootSol_on_Icc_pi {a : ℝ} (ha : 0 < a) :
    {s ∈ Icc 0 Real.pi | shootSol a s ≤ 0}.Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hv_pos_all : ∀ s ∈ Icc 0 Real.pi, 0 < shootSol a s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hmem : s ∈ {t ∈ Icc 0 Real.pi | shootSol a t ≤ 0} := ⟨hs, hle⟩
    rw [h_empty] at hmem
    exact hmem
  have hcd := contDiff_shootSol a
  have hc1 : ContDiff ℝ 1 (shootSol a) := hcd.of_le (by norm_num)
  have hc1_d : ContDiff ℝ 1 (deriv (shootSol a)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hcd
    exact hcd.2.2
  set B : ℝ → ℝ := fun s ↦
    (shootSol a s + s * deriv (shootSol a) s) * Real.sin s - (s * shootSol a s) * Real.cos s
  have hd_B : ∀ s ∈ Ioo 0 Real.pi,
      HasDerivAt B (-(s * Real.sin s * (shootSol a s) ^ 5)) s := by
    intro s hs
    have hd_v := (hc1.differentiable one_ne_zero s).hasDerivAt
    have hd_dv := (hc1_d.differentiable one_ne_zero s).hasDerivAt
    have hd := ((hd_v.add ((hasDerivAt_id s).mul hd_dv)).mul (Real.hasDerivAt_sin s)).sub
      (((hasDerivAt_id s).mul hd_v).mul (Real.hasDerivAt_cos s))
    change HasDerivAt B _ s at hd
    refine hd.congr_deriv ?_
    dsimp only [id]
    have hode := shootSol_ode ha ⟨hs.1, lt_trans hs.2 pi_mem_Ioo_two_seven_halves.2⟩
    have hd2_eq : s * deriv (deriv (shootSol a)) s =
        -2 * deriv (shootSol a) s - s * shootSol a s - s * (shootSol a s) ^ 5 := by
      have hmul : s * (deriv (deriv (shootSol a)) s + 2 / s * deriv (shootSol a) s +
          shootSol a s + (shootSol a s) ^ 5) = 0 := by
        rw [hode, mul_zero]
      have hdiv : s * (2 / s * deriv (shootSol a) s) = 2 * deriv (shootSol a) s := by
        field_simp [ne_of_gt hs.1]
      linarith
    calc
      (deriv (shootSol a) s + (1 * deriv (shootSol a) s + s * deriv (deriv (shootSol a)) s)) *
          Real.sin s +
        (shootSol a s + s * deriv (shootSol a) s) * Real.cos s -
        ((1 * shootSol a s + s * deriv (shootSol a) s) * Real.cos s +
          s * shootSol a s * -Real.sin s) =
        (2 * deriv (shootSol a) s + s * deriv (deriv (shootSol a)) s + s * shootSol a s) *
          Real.sin s := by ring
      _ = -(s * Real.sin s * (shootSol a s) ^ 5) := by
        rw [hd2_eq]
        ring
  have hc_B : Continuous B :=
    (((hc1.continuous.add (continuous_id.mul hc1_d.continuous)).mul Real.continuous_sin).sub
      ((continuous_id.mul hc1.continuous).mul Real.continuous_cos))
  have hc_rhs : Continuous (fun s ↦ s * Real.sin s * (shootSol a s) ^ 5) :=
    (continuous_id.mul Real.continuous_sin).mul (hc1.continuous.pow 5)
  have hftc := integral_eq_sub_of_hasDerivAt_of_le (le_of_lt Real.pi_pos) hc_B.continuousOn
    hd_B (hc_rhs.neg.intervalIntegrable 0 Real.pi)
  have hB0 : B 0 = 0 := by simp [B]
  have hBpi : B Real.pi = Real.pi * shootSol a Real.pi := by simp [B]
  rw [intervalIntegral.integral_neg, hBpi, hB0, sub_zero] at hftc
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..Real.pi, s * Real.sin s * (shootSol a s) ^ 5 := by
    refine intervalIntegral.integral_nonneg (le_of_lt Real.pi_pos) fun s hs ↦ ?_
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
    exact mul_nonneg (mul_nonneg hs.1 hsin_nn) (le_of_lt (pow_pos (hv_pos_all s hs) 5))
  have hBpi_pos : 0 < Real.pi * shootSol a Real.pi :=
    mul_pos Real.pi_pos (hv_pos_all Real.pi ⟨le_of_lt Real.pi_pos, le_rfl⟩)
  linarith

/-- First zero $R(a) = \inf \{s \in [0, \pi] \mid v_a(s) \le 0\}$ of `shootSol a`. -/
noncomputable def firstZeroShoot (a : ℝ) : ℝ :=
  sInf {s ∈ Icc 0 Real.pi | shootSol a s ≤ 0}

theorem firstZeroShoot_def (a : ℝ) :
    firstZeroShoot a = sInf {s ∈ Icc 0 Real.pi | shootSol a s ≤ 0} := rfl

/-- For every $a > 0$, `firstZeroShoot a` lies strictly inside $(\pi / 2, \pi)$, vanishes
`shootSol a`, keeps `shootSol a > 0` on $[0, R(a))$, and crosses zero transversely
($v_a'(R(a)) < 0$). -/
theorem firstZeroShoot_props {a : ℝ} (ha : 0 < a) :
    firstZeroShoot a ∈ Ioo (Real.pi / 2) Real.pi ∧
      shootSol a (firstZeroShoot a) = 0 ∧
      (∀ s ∈ Ico 0 (firstZeroShoot a), 0 < shootSol a s) ∧
      deriv (shootSol a) (firstZeroShoot a) < 0 := by
  set S := {s ∈ Icc 0 Real.pi | shootSol a s ≤ 0}
  have hS_ne : S.Nonempty := exists_nonpos_shootSol_on_Icc_pi ha
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  set R := firstZeroShoot a
  have hR_ge0 : 0 ≤ R := le_csInf hS_ne fun s hs ↦ hs.1.1
  obtain ⟨s₀, hs₀⟩ := exists_nonpos_shootSol_on_Icc_pi ha
  have hR_le_pi : R ≤ Real.pi := le_trans (csInf_le hS_bdd hs₀) hs₀.1.2
  have hv_pos : ∀ s ∈ Ico 0 R, 0 < shootSol a s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hmem : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hs.2) hR_le_pi⟩, hle⟩
    exact not_le_of_gt hs.2 (csInf_le hS_bdd hmem)
  have hc_v : Continuous (shootSol a) := (contDiff_shootSol a).continuous
  have hvR_le0 : shootSol a R ≤ 0 := by
    by_contra hgt0
    push Not at hgt0
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hc_v) R hgt0
    obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right R hδ_pos)
    have hs₁_ge : R ≤ s₁ := csInf_le hS_bdd hs₁_mem
    have hdist : dist s₁ R < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hpos1 : 0 < shootSol a s₁ := hball hdist
    linarith [hs₁_mem.2]
  have hR_pos : 0 < R := by
    rcases eq_or_lt_of_le hR_ge0 with h0 | hpos
    · exfalso
      rw [← h0, shootSol_zero] at hvR_le0
      linarith
    · exact hpos
  have hvR_ge0 : 0 ≤ shootSol a R := by
    have hlim : Tendsto (shootSol a) (𝓝[<] R) (𝓝 (shootSol a R)) :=
      (hc_v.continuousAt (x := R)).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hR_pos] with s hs
    exact le_of_lt (hv_pos s ⟨le_of_lt hs.1, hs.2⟩)
  have hvR : shootSol a R = 0 := le_antisymm hvR_le0 hvR_ge0
  have hR_ioo7 : R ∈ Ioo (0 : ℝ) (7 / 2) :=
    ⟨hR_pos, lt_of_le_of_lt hR_le_pi pi_mem_Ioo_two_seven_halves.2⟩
  have hsol := isPositiveBrezisNirenbergSolution_of_shootSol_zero ha hR_ioo7 hvR hv_pos
  have hR2_mem := brezisNirenberg_lambda_mem_Ioo hsol
  have hR_mem : R ∈ Ioo (Real.pi / 2) Real.pi := by
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hsq : R ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ (le_of_lt hR_pos) hle 2
      linarith [hR2_mem.1]
    · by_contra hge
      push Not at hge
      have hsq : Real.pi ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (le_of_lt Real.pi_pos) hge 2
      linarith [hR2_mem.2]
  have hdR_neg : deriv (shootSol a) R < 0 := by
    have hflux := sq_mul_deriv_shootSol ha ⟨le_of_lt hR_pos, le_of_lt hR_ioo7.2⟩
    have hv_half : 0 < shootSol a (R / 2) :=
      hv_pos (R / 2) ⟨le_of_lt (half_pos hR_pos), half_lt_self hR_pos⟩
    have ht1_le_t2 : R / 4 ≤ R / 2 := by linarith
    have hc_int : Continuous (fun t ↦ t ^ 2 * (shootSol a t + (shootSol a t) ^ 5)) :=
      (continuous_pow 2).mul (hc_v.add (hc_v.pow 5))
    have hnn_int : ∀ t ∈ Icc 0 R, 0 ≤ t ^ 2 * (shootSol a t + (shootSol a t) ^ 5) := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp [hvR]
      · have hvt := hv_pos t ⟨ht.1, hlt⟩
        positivity
    have hmono_v : ∀ t ∈ Icc (R / 4) (R / 2), shootSol a (R / 2) ≤ shootSol a t := by
      intro t ht
      have hc1 : ContDiff ℝ 1 (shootSol a) := (contDiff_shootSol a).of_le (by norm_num)
      have hd_le : ∀ u ∈ Icc 0 R, deriv (shootSol a) u ≤ 0 := by
        intro u hu
        rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
        · simp
        · have hfu := sq_mul_deriv_shootSol ha ⟨hu.1, le_trans hu.2 (le_of_lt hR_ioo7.2)⟩
          have hinu : 0 ≤ ∫ x in (0 : ℝ)..u, x ^ 2 * (shootSol a x + (shootSol a x) ^ 5) :=
            intervalIntegral.integral_nonneg hu.1 fun x hx ↦
              hnn_int x ⟨hx.1, le_trans hx.2 hu.2⟩
          nlinarith [sq_pos_of_pos hu_pos]
      have hftc := integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hc1.differentiable one_ne_zero u).hasDerivAt)
        ((hc1.continuous_deriv le_rfl).intervalIntegrable t (R / 2))
      have hint_le0 : (∫ u in t..(R / 2), deriv (shootSol a) u) ≤ 0 := by
        have h := intervalIntegral.integral_nonneg (μ := volume) ht.2 fun u hu ↦
          neg_nonneg.mpr (hd_le u ⟨by linarith [ht.1, hu.1], by linarith [hu.2]⟩)
        rw [intervalIntegral.integral_neg] at h
        linarith
      linarith
    have hsp1 := (integral_add_adjacent_intervals (μ := volume)
      (hc_int.intervalIntegrable 0 (R / 4)) (hc_int.intervalIntegrable (R / 4) R)).symm
    have hsp2 := (integral_add_adjacent_intervals (μ := volume)
      (hc_int.intervalIntegrable (R / 4) (R / 2)) (hc_int.intervalIntegrable (R / 2) R)).symm
    have hi1 : 0 ≤ ∫ t in (0 : ℝ)..(R / 4), t ^ 2 * (shootSol a t + (shootSol a t) ^ 5) :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
        hnn_int t ⟨ht.1, by linarith [ht.2]⟩
    have hi3 : 0 ≤ ∫ t in (R / 2)..R, t ^ 2 * (shootSol a t + (shootSol a t) ^ 5) :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
        hnn_int t ⟨by linarith [ht.1], ht.2⟩
    set c0 := (R / 4) ^ 2 * shootSol a (R / 2)
    have hc0_pos : 0 < c0 := mul_pos (sq_pos_of_pos (by linarith)) hv_half
    have hi2 : (R / 4) * c0 ≤
        ∫ t in (R / 4)..(R / 2), t ^ 2 * (shootSol a t + (shootSol a t) ^ 5) := by
      have hconst : (∫ _ in (R / 4)..(R / 2), c0) = (R / 4) * c0 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on ht1_le_t2 intervalIntegrable_const
        (hc_int.intervalIntegrable (R / 4) (R / 2)) fun t ht ↦ ?_
      have hvt_ge := hmono_v t ht
      have h5_nn : 0 ≤ (shootSol a t) ^ 5 := pow_nonneg (le_trans (le_of_lt hv_half) hvt_ge) 5
      exact mul_le_mul (pow_le_pow_left₀ (by linarith) ht.1 2) (by linarith)
        (le_of_lt hv_half) (sq_nonneg t)
    have hint_pos : 0 < ∫ t in (0 : ℝ)..R, t ^ 2 * (shootSol a t + (shootSol a t) ^ 5) := by
      have hprod_pos : 0 < (R / 4) * c0 := mul_pos (by linarith) hc0_pos
      rw [hsp1, hsp2]
      linarith
    nlinarith [sq_pos_of_pos hR_pos]
  exact ⟨hR_mem, hvR, hv_pos, hdR_neg⟩

/-- Continuity of the first-zero map `firstZeroShoot` on $(0, \infty)$. -/
theorem continuousOn_firstZeroShoot : ContinuousOn firstZeroShoot (Ioi 0) := by
  intro a ha
  have ha_pos : 0 < a := ha
  obtain ⟨hR_mem, hvR, hv_pos, hdR_neg⟩ := firstZeroShoot_props ha_pos
  set R := firstZeroShoot a
  have hR_pos : 0 < R := lt_trans (half_pos Real.pi_pos) hR_mem.1
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ := min (ε / 2) (min (R / 2) ((Real.pi - R) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hε) (lt_min (half_pos hR_pos) (half_pos (by linarith [hR_mem.2])))
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hR_sub_nn : 0 ≤ R - δ := by
    have hle : δ ≤ R / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  -- Uniform positive lower bound of v_a on [0, R - δ] via compactness of 1 / v_a
  have hc_inv : ContinuousOn (fun s ↦ (shootSol a s)⁻¹) (Icc 0 (R - δ)) :=
    (contDiff_shootSol a).continuous.continuousOn.inv₀ fun s hs ↦
      ne_of_gt (hv_pos s ⟨hs.1, by linarith [hs.2]⟩)
  obtain ⟨Binv, hBinv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R - δ)).bddAbove_image hc_inv
  have hB_pos : 0 < Binv + 1 := by
    have h0_mem : (0 : ℝ) ∈ Icc 0 (R - δ) := ⟨le_rfl, hR_sub_nn⟩
    have ha_inv_le : a⁻¹ ≤ Binv := by
      have h := hBinv ⟨0, h0_mem, rfl⟩
      simpa using h
    have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
    linarith
  set m := (Binv + 1)⁻¹
  have hm_pos : 0 < m := inv_pos.mpr hB_pos
  have hv_ge_m : ∀ s ∈ Icc 0 (R - δ), m ≤ shootSol a s := by
    intro s hs
    have hvs_pos : 0 < shootSol a s := hv_pos s ⟨hs.1, by linarith [hs.2]⟩
    have hinv_le : (shootSol a s)⁻¹ ≤ Binv + 1 := by
      linarith [hBinv ⟨s, hs, rfl⟩]
    have hm_le := (inv_le_inv₀ hB_pos (inv_pos.mpr hvs_pos)).mpr hinv_le
    rwa [inv_inv] at hm_le
  -- Negative value of v_a at some R + t₁ with 0 < t₁ ≤ δ via v_a(R) = 0, v_a'(R) < 0
  have hdR_at : HasDerivAt (shootSol a) (deriv (shootSol a) R) R :=
    (((contDiff_shootSol a).of_le (by norm_num)).differentiable one_ne_zero R).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdR_at
  rw [Metric.tendsto_nhds] at hslope
  have hhalf_d_pos : 0 < -deriv (shootSol a) R / 2 := by linarith
  have hev_neg := hslope (-deriv (shootSol a) R / 2) hhalf_d_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨η₀, hη₀_pos, hη₀_spec⟩ := hev_neg
  set t₁ := min δ (η₀ / 2)
  have ht₁_pos : 0 < t₁ := lt_min hδ_pos (half_pos hη₀_pos)
  have ht₁_le_δ : t₁ ≤ δ := min_le_left _ _
  have hv_neg_t₁ : shootSol a (R + t₁) < 0 := by
    have ht₁_lt_η₀ : dist t₁ 0 < η₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₀_pos)
    have hsl := hη₀_spec ht₁_lt_η₀ (Set.mem_compl_singleton_iff.mpr (ne_of_gt ht₁_pos))
    rw [Real.dist_eq, hvR, sub_zero, smul_eq_mul] at hsl
    have hupper := (abs_lt.mp hsl).2
    have hdiv_lt : t₁⁻¹ * shootSol a (R + t₁) < deriv (shootSol a) R / 2 := by linarith
    have hmul_t₁ := mul_lt_mul_of_pos_left hdiv_lt ht₁_pos
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht₁_pos), one_mul] at hmul_t₁
    nlinarith
  -- Apply uniform Lipschitz continuous dependence of shootSol on Ioc 0 (a + 1)
  obtain ⟨K, hK_pos, hK_lip⟩ := shootSol_lipschitz_on_Icc (show 0 < 2 * a by linarith)
  set vneg := -shootSol a (R + t₁)
  have hvneg_pos : 0 < vneg := by
    dsimp only [vneg]
    linarith
  set η := min (a / 2) (min (m / (2 * K)) (vneg / (2 * K)))
  have hη_pos : 0 < η :=
    lt_min (half_pos ha_pos) (lt_min (div_pos hm_pos (by positivity))
      (div_pos hvneg_pos (by positivity)))
  refine ⟨η, hη_pos, fun b hb_dist ↦ ?_⟩
  rw [Real.dist_eq] at hb_dist ⊢
  have hab_lt_a2 : |b - a| < a / 2 := lt_of_lt_of_le hb_dist (min_le_left _ _)
  have hb_pos : 0 < b := by linarith [(abs_lt.mp hab_lt_a2).1]
  have hb_le_A : b ≤ 2 * a := by linarith [ha_pos, (abs_lt.mp hab_lt_a2).2]
  have ha_mem : a ∈ Ioc 0 (2 * a) := ⟨ha_pos, by linarith⟩
  have hb_mem : b ∈ Ioc 0 (2 * a) := ⟨hb_pos, hb_le_A⟩
  have hKab_m : K * |a - b| < m / 2 := by
    rw [abs_sub_comm]
    have hlt : |b - a| < m / (2 * K) :=
      lt_of_lt_of_le hb_dist (le_trans (min_le_right _ _) (min_le_left _ _))
    have hm2 := mul_lt_mul_of_pos_left hlt hK_pos
    have hrhs : K * (m / (2 * K)) = m / 2 := by
      field_simp [ne_of_gt hK_pos]
    rwa [hrhs] at hm2
  have hKab_v : K * |a - b| < vneg / 2 := by
    rw [abs_sub_comm]
    have hlt : |b - a| < vneg / (2 * K) :=
      lt_of_lt_of_le hb_dist (le_trans (min_le_right _ _) (min_le_right _ _))
    have hm2 := mul_lt_mul_of_pos_left hlt hK_pos
    have hrhs : K * (vneg / (2 * K)) = vneg / 2 := by
      field_simp [ne_of_gt hK_pos]
    rwa [hrhs] at hm2
  obtain ⟨hRb_mem, hvRb, hv_b_pos, _⟩ := firstZeroShoot_props hb_pos
  have hRb_ge : R - δ ≤ firstZeroShoot b := by
    by_contra hlt_Rb
    push Not at hlt_Rb
    have hRb_in : firstZeroShoot b ∈ Icc 0 (R - δ) :=
      ⟨by linarith [Real.pi_pos, hRb_mem.1], le_of_lt hlt_Rb⟩
    have hva_ge := hv_ge_m (firstZeroShoot b) hRb_in
    have hlip := hK_lip a ha_mem b hb_mem (firstZeroShoot b)
      ⟨hRb_in.1, le_trans hRb_in.2 (by linarith [hR_mem.2, pi_mem_Ioo_two_seven_halves.2])⟩
    have hvb_pos : 0 < shootSol b (firstZeroShoot b) := by
      linarith [(abs_le.mp hlip).2]
    linarith [hvRb]
  have hRb_le : firstZeroShoot b ≤ R + t₁ := by
    have hRt1_le_pi : R + t₁ ≤ Real.pi := by
      have hδ_pi : δ ≤ (Real.pi - R) / 2 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    have hRt1_in7 : R + t₁ ∈ Icc (0 : ℝ) (7 / 2) :=
      ⟨by linarith, le_trans hRt1_le_pi (le_of_lt pi_mem_Ioo_two_seven_halves.2)⟩
    have hlip := hK_lip a ha_mem b hb_mem (R + t₁) hRt1_in7
    have hvb_neg : shootSol b (R + t₁) ≤ 0 := by
      have hd_ab : shootSol b (R + t₁) - shootSol a (R + t₁) ≤ K * |a - b| := by
        linarith [(abs_le.mp hlip).1]
      dsimp only [vneg] at hKab_v
      linarith
    have hmem_Sb : R + t₁ ∈ {s ∈ Icc 0 Real.pi | shootSol b s ≤ 0} :=
      ⟨⟨by linarith, hRt1_le_pi⟩, hvb_neg⟩
    exact csInf_le ⟨0, fun s hs ↦ hs.1.1⟩ hmem_Sb
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Small-amplitude limit $\lim_{a \to 0^+} R(a) = \pi$. -/
theorem tendsto_firstZeroShoot_zero_right :
    Tendsto firstZeroShoot (𝓝[>] 0) (𝓝 Real.pi) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  -- Choose η > 0 so that 2 * pi^2 * η^4 < min ε (1/2)
  set c := min (ε / 2) (1 / 4 : ℝ)
  have hc_pos : 0 < c := lt_min (half_pos hε) (by norm_num)
  set η := (c / (2 * Real.pi ^ 2)) ^ (1 / 4 : ℝ)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hc_pos (by positivity)) _
  refine ⟨η, hη_pos, fun a ha_dist ha_pos_mem ↦ ?_⟩
  have ha : 0 < a := ha_pos_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos ha] at ha_dist
  have ha4_lt : a ^ 4 < c / (2 * Real.pi ^ 2) := by
    have hp := Real.rpow_lt_rpow (le_of_lt ha) ha_dist (by norm_num : (0 : ℝ) < 4)
    rw [Real.rpow_ofNat] at hp
    dsimp only [η] at hp
    rw [← Real.rpow_mul (le_of_lt (div_pos hc_pos (by positivity)))] at hp
    norm_num at hp
    exact hp
  have h2pi_a4 : 2 * Real.pi ^ 2 * a ^ 4 < c := by
    have hmul := mul_lt_mul_of_pos_left ha4_lt (show 0 < 2 * Real.pi ^ 2 by positivity)
    have hrhs : 2 * Real.pi ^ 2 * (c / (2 * Real.pi ^ 2)) = c := by
      field_simp [ne_of_gt Real.pi_pos]
    rwa [hrhs] at hmul
  obtain ⟨hR_mem, hvR, hv_pos, _⟩ := firstZeroShoot_props ha
  set R := firstZeroShoot a
  have hR_pos : 0 < R := lt_trans (half_pos Real.pi_pos) hR_mem.1
  have hR_ioo7 : R ∈ Ioo (0 : ℝ) (7 / 2) :=
    ⟨hR_pos, lt_trans hR_mem.2 pi_mem_Ioo_two_seven_halves.2⟩
  -- Variation of parameters for w(t) = t * v_a(t):
  -- H(t) = (v_a(t) + t * v_a'(t)) * sin(R - t) + t * v_a(t) * cos(R - t)
  have hcd := contDiff_shootSol a
  have hc1 : ContDiff ℝ 1 (shootSol a) := hcd.of_le (by norm_num)
  have hc1_d : ContDiff ℝ 1 (deriv (shootSol a)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hcd
    exact hcd.2.2
  set H : ℝ → ℝ := fun t ↦
    (shootSol a t + t * deriv (shootSol a) t) * Real.sin (R - t) +
      (t * shootSol a t) * Real.cos (R - t)
  have hd_H : ∀ t ∈ Ioo 0 R,
      HasDerivAt H (-(t * (shootSol a t) ^ 5 * Real.sin (R - t))) t := by
    intro t ht
    have hd_v := (hc1.differentiable one_ne_zero t).hasDerivAt
    have hd_dv := (hc1_d.differentiable one_ne_zero t).hasDerivAt
    have hsub' : HasDerivAt (fun u : ℝ ↦ R - u) (-1) t := by
      have h := (hasDerivAt_const t R).sub (hasDerivAt_id t)
      change HasDerivAt (fun u : ℝ ↦ R - u) _ t at h
      exact h.congr_deriv (by ring)
    have hd_sin := (Real.hasDerivAt_sin (R - t)).comp t hsub'
    have hd_cos := (Real.hasDerivAt_cos (R - t)).comp t hsub'
    have hd := ((hd_v.add ((hasDerivAt_id t).mul hd_dv)).mul hd_sin).add
      (((hasDerivAt_id t).mul hd_v).mul hd_cos)
    change HasDerivAt H _ t at hd
    refine hd.congr_deriv ?_
    dsimp only [id, Function.comp]
    have hode := shootSol_ode ha ⟨ht.1, lt_trans ht.2 hR_ioo7.2⟩
    have hd2_eq : t * deriv (deriv (shootSol a)) t =
        -2 * deriv (shootSol a) t - t * shootSol a t - t * (shootSol a t) ^ 5 := by
      have hmul : t * (deriv (deriv (shootSol a)) t + 2 / t * deriv (shootSol a) t +
          shootSol a t + (shootSol a t) ^ 5) = 0 := by
        rw [hode, mul_zero]
      have hdiv : t * (2 / t * deriv (shootSol a) t) = 2 * deriv (shootSol a) t := by
        field_simp [ne_of_gt ht.1]
      linarith
    calc
      (deriv (shootSol a) t + (1 * deriv (shootSol a) t + t * deriv (deriv (shootSol a)) t)) *
          Real.sin (R - t) +
        (shootSol a t + t * deriv (shootSol a) t) * (Real.cos (R - t) * -1) +
        ((1 * shootSol a t + t * deriv (shootSol a) t) * Real.cos (R - t) +
          t * shootSol a t * (-Real.sin (R - t) * -1)) =
        (2 * deriv (shootSol a) t + t * deriv (deriv (shootSol a)) t + t * shootSol a t) *
          Real.sin (R - t) := by ring
      _ = -(t * (shootSol a t) ^ 5 * Real.sin (R - t)) := by
        rw [hd2_eq]
        ring
  have hc_H : Continuous H :=
    (((hc1.continuous.add (continuous_id.mul hc1_d.continuous)).mul
      (Real.continuous_sin.comp (continuous_const.sub continuous_id))).add
      ((continuous_id.mul hc1.continuous).mul
        (Real.continuous_cos.comp (continuous_const.sub continuous_id))))
  have hc_rhs : Continuous (fun t ↦ t * (shootSol a t) ^ 5 * Real.sin (R - t)) :=
    ((continuous_id.mul (hc1.continuous.pow 5)).mul
      (Real.continuous_sin.comp (continuous_const.sub continuous_id)))
  have hftc := integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hR_pos) hc_H.continuousOn
    hd_H (hc_rhs.neg.intervalIntegrable 0 R)
  have hH0 : H 0 = a * Real.sin R := by simp [H]
  have hHR : H R = 0 := by simp [H, hvR]
  rw [intervalIntegral.integral_neg, hHR, hH0] at hftc
  have hasin : a * Real.sin R = ∫ t in (0 : ℝ)..R, t * (shootSol a t) ^ 5 * Real.sin (R - t) := by
    linarith
  -- Bound v_a(t) ≤ a on [0, R]
  have hv_le_a : ∀ t ∈ Icc 0 R, 0 ≤ shootSol a t ∧ shootSol a t ≤ a := by
    intro t ht
    have hnn_t : 0 ≤ shootSol a t := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp [hvR]
      · exact le_of_lt (hv_pos t ⟨ht.1, hlt⟩)
    refine ⟨hnn_t, ?_⟩
    have hle_T := (shootSol_le_scaledTalenti_on_Icc ha hR_ioo7 hvR hv_pos).1 t ht
    have hT_le_a : scaledTalenti a t ≤ a := by
      have hsq := sq_scaledTalenti_mul a t
      have h1 : (scaledTalenti a t) ^ 2 ≤ a ^ 2 := by
        have hex : 0 ≤ (scaledTalenti a t) ^ 2 * (a ^ 4 * t ^ 2 / 3) := by positivity
        linarith
      have hT_pos := scaledTalenti_pos ha t
      nlinarith
    exact le_trans hle_T hT_le_a
  have hint_le : (∫ t in (0 : ℝ)..R, t * (shootSol a t) ^ 5 * Real.sin (R - t)) ≤
      Real.pi ^ 2 * a ^ 5 := by
    have hconst : (∫ _ in (0 : ℝ)..R, R * a ^ 5) = R ^ 2 * a ^ 5 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hmono : (∫ t in (0 : ℝ)..R, t * (shootSol a t) ^ 5 * Real.sin (R - t)) ≤
        ∫ _ in (0 : ℝ)..R, R * a ^ 5 := by
      refine intervalIntegral.integral_mono_on (le_of_lt hR_pos) (hc_rhs.intervalIntegrable 0 R)
        intervalIntegrable_const fun t ht ↦ ?_
      obtain ⟨hnn_t, hle_t⟩ := hv_le_a t ht
      have hv5 : (shootSol a t) ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ hnn_t hle_t 5
      have hsin_le1 : Real.sin (R - t) ≤ 1 := Real.sin_le_one (R - t)
      have hsin_nn : 0 ≤ Real.sin (R - t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1, hR_mem.2])
      calc
        t * (shootSol a t) ^ 5 * Real.sin (R - t) ≤ t * (shootSol a t) ^ 5 * 1 :=
          mul_le_mul_of_nonneg_left hsin_le1 (mul_nonneg ht.1 (pow_nonneg hnn_t 5))
        _ ≤ R * a ^ 5 := by
          rw [mul_one]
          exact mul_le_mul ht.2 hv5 (pow_nonneg hnn_t 5) (le_of_lt hR_pos)
    have hR2_le : R ^ 2 * a ^ 5 ≤ Real.pi ^ 2 * a ^ 5 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hR_pos) (le_of_lt hR_mem.2) 2)
        (by positivity)
    linarith
  have hsin_le : Real.sin R ≤ Real.pi ^ 2 * a ^ 4 := by
    have hmul_le : a * Real.sin R ≤ a * (Real.pi ^ 2 * a ^ 4) := by linarith
    exact le_of_mul_le_mul_left hmul_le ha
  have hsin_sub : Real.sin (Real.pi - R) = Real.sin R := Real.sin_pi_sub R
  have hgap_pos : 0 < Real.pi - R := by linarith [hR_mem.2]
  have hgap_lt_half_pi : Real.pi - R < Real.pi / 2 := by linarith [hR_mem.1]
  have hgap_le1 : Real.pi - R ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    have hsin1_lt : Real.sin 1 < Real.sin (Real.pi - R) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (le_of_lt hgap_lt_half_pi) hgt1
    have hsin1_ge : (1 / 2 : ℝ) ≤ Real.sin 1 := by
      have h := sin_ge_half_of_mem_Icc_one ⟨zero_le_one, le_rfl⟩
      linarith
    have hc_le_q : c ≤ 1 / 4 := min_le_right _ _
    linarith
  have hgap_sin := sin_ge_half_of_mem_Icc_one ⟨le_of_lt hgap_pos, hgap_le1⟩
  rw [hsin_sub] at hgap_sin
  have hgap_lt_c : Real.pi - R < c := by linarith
  have hc_le_eps : c ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos hgap_pos]
  linarith

/-- Large-amplitude limit $\lim_{a \to \infty} R(a) = \pi / 2$, proved by combining the
generalized Pohozhaev identity (`pohozhaev_semilinear_power_dim3` with $\psi(r) = \sin(2 R(a) r)$)
with the Talenti Wronskian estimates. -/
theorem tendsto_firstZeroShoot_atTop :
    Tendsto firstZeroShoot atTop (𝓝 (Real.pi / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Cbig : ℝ := 2 * (112 * 384 * 65536 : ℝ)
  have hC_pos : 0 < Cbig := by positivity
  set c := min (ε / 2) (1 / 2 : ℝ)
  have hc_pos : 0 < c := lt_min (half_pos hε) (by norm_num)
  set A := max 2 (Real.sqrt (Cbig / c) + 1)
  refine ⟨A, fun a haA ↦ ?_⟩
  have ha2 : 2 ≤ a := le_trans (le_max_left _ _) haA
  have ha : 0 < a := by linarith
  have ha_gt_sq : Real.sqrt (Cbig / c) < a := by
    linarith [le_trans (le_max_right _ _) haA]
  have ha2_gt : Cbig / c < a ^ 2 := by
    have hsq := pow_lt_pow_left₀ ha_gt_sq (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (le_of_lt (div_pos hC_pos hc_pos))] at hsq
  have hC_div_lt : Cbig / a ^ 2 < c :=
    (div_lt_iff₀ (sq_pos_of_pos ha)).mpr ((div_lt_iff₀ hc_pos).mp ha2_gt |> fun h ↦ by linarith)
  obtain ⟨hR_mem, hvR, hv_pos, _⟩ := firstZeroShoot_props ha
  set R := firstZeroShoot a
  have hR_pos : 0 < R := lt_trans (half_pos Real.pi_pos) hR_mem.1
  have hR_gt1 : 1 < R := by linarith [pi_mem_Ioo_two_seven_halves.1, hR_mem.1]
  have hR_lt4 : R < 4 := by linarith [hR_mem.2, pi_mem_Ioo_two_seven_halves.2]
  have hR_ioo7 : R ∈ Ioo (0 : ℝ) (7 / 2) :=
    ⟨hR_pos, lt_trans hR_mem.2 pi_mem_Ioo_two_seven_halves.2⟩
  set u : ℝ → ℝ := fun r ↦ Real.sqrt R * shootSol a (R * r)
  have hsol_pos := isPositiveBrezisNirenbergSolution_of_shootSol_zero ha hR_ioo7 hvR hv_pos
  have hu_abs : IsRadialLaplaceSolution 3 (fun t ↦ R ^ 2 * t + t * |t| ^ ((5 : ℝ) - 1)) u := by
    refine { contDiffOn_u := hsol_pos.1.contDiffOn_u, radial_eq := ?_,
             deriv_zero := hsol_pos.1.deriv_zero, eval_one := hsol_pos.1.eval_one }
    intro r hr
    have hur : 0 < u r := hsol_pos.2 r (Ioo_subset_Ico_self hr)
    have hp5 : u r * |u r| ^ ((5 : ℝ) - 1) = (u r) ^ 5 := by
      rw [abs_of_pos hur, show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hp5]
    exact hsol_pos.1.radial_eq r hr
  set ψ : ℝ → ℝ := fun r ↦ Real.sin (2 * R * r)
  have hψ3 : ContDiffOn ℝ 3 ψ (Icc 0 1) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hlin_2R : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * R * s) (2 * R) r := fun r ↦ by
    have h := (hasDerivAt_id r).const_mul (2 * R)
    change HasDerivAt (fun s : ℝ ↦ 2 * R * s) _ r at h
    exact h.congr_deriv (mul_one _)
  have hd1_ψ : ∀ r : ℝ, HasDerivAt ψ (2 * R * Real.cos (2 * R * r)) r := fun r ↦ by
    have hd := (Real.hasDerivAt_sin (2 * R * r)).comp r (hlin_2R r)
    change HasDerivAt ψ _ r at hd
    exact hd.congr_deriv (by ring)
  have hd1_ψ_fn : deriv ψ = fun r ↦ 2 * R * Real.cos (2 * R * r) :=
    funext fun r ↦ (hd1_ψ r).deriv
  have hd2_ψ_fn : deriv (deriv ψ) = fun r ↦ -(4 * R ^ 2) * Real.sin (2 * R * r) := by
    rw [hd1_ψ_fn]
    ext r
    have hd := ((Real.hasDerivAt_cos (2 * R * r)).comp r (hlin_2R r)).const_mul (2 * R)
    change HasDerivAt (fun s ↦ 2 * R * Real.cos (2 * R * s)) _ r at hd
    rw [hd.deriv]
    ring
  have hd3_ψ_fn : deriv (deriv (deriv ψ)) = fun r ↦ -(8 * R ^ 3) * Real.cos (2 * R * r) := by
    rw [hd2_ψ_fn]
    ext r
    have hd := (hd1_ψ r).const_mul (-(4 * R ^ 2))
    change HasDerivAt (fun s ↦ -(4 * R ^ 2) * Real.sin (2 * R * s)) _ r at hd
    rw [hd.deriv]
    ring
  have hode_ψ : ∀ r : ℝ, deriv (deriv (deriv ψ)) r + 4 * R ^ 2 * deriv ψ r = 0 := by
    intro r
    rw [hd3_ψ_fn, hd1_ψ_fn]
    ring
  have hpoh := pohozhaev_semilinear_power_dim3 (by norm_num : (0 : ℝ) < 5) hu_abs hψ3 hψ0
  have hint2_0 : (∫ r in (0 : ℝ)..1,
      (deriv (deriv (deriv ψ)) r + 4 * R ^ 2 * deriv ψ r) * u r ^ 2 * r ^ 2) = 0 := by
    simp [hode_ψ]
  rw [hint2_0, mul_zero, add_zero] at hpoh
  -- Evaluate u'(1) = R * sqrt R * v_a'(R)
  have hdu1_val : derivWithin u (Icc 0 1) 1 = R * Real.sqrt R * deriv (shootSol a) R := by
    have hc1_v : ContDiff ℝ 1 (shootSol a) := (contDiff_shootSol a).of_le (by norm_num)
    have hlin : HasDerivAt (fun s : ℝ ↦ R * s) R 1 := by
      have h := (hasDerivAt_id (1 : ℝ)).const_mul R
      change HasDerivAt (fun s : ℝ ↦ R * s) _ 1 at h
      exact h.congr_deriv (mul_one R)
    have hd1 := (((hc1_v.differentiable one_ne_zero (R * 1)).hasDerivAt).comp 1 hlin).const_mul
      (Real.sqrt R)
    change HasDerivAt u _ 1 at hd1
    have hs_ud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 1 :=
      uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)
    rw [hd1.hasDerivWithinAt.derivWithin hs_ud, mul_one]
    ring
  have hrhs_val : ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 =
      Real.sin (2 * R) * R ^ 3 * (deriv (shootSol a) R) ^ 2 := by
    rw [hdu1_val]
    dsimp only [ψ]
    rw [mul_one]
    calc
      Real.sin (2 * R) * (R * Real.sqrt R * deriv (shootSol a) R) ^ 2 =
          Real.sin (2 * R) * (R ^ 2 * (Real.sqrt R) ^ 2) * (deriv (shootSol a) R) ^ 2 := by ring
      _ = Real.sin (2 * R) * R ^ 3 * (deriv (shootSol a) R) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hR_pos)]
        ring
  -- Substitute s = R * r in the LHS of hpoh
  have hlhs_val :
      (∫ r in (0 : ℝ)..1,
        (((5 + 3) / (5 + 1) : ℝ) * deriv ψ r * r ^ 2 -
          (2 * (5 - 1) / (5 + 1) : ℝ) * ψ r * r) * |u r| ^ ((5 : ℝ) + 1)) =
      (4 / 3 : ℝ) * R * ∫ s in (0 : ℝ)..R,
        s * (2 * s * Real.cos (2 * s) - Real.sin (2 * s)) * (shootSol a s) ^ 6 := by
    have hsqrt6 : (Real.sqrt R) ^ 6 = R ^ 3 := by
      calc
        (Real.sqrt R) ^ 6 = ((Real.sqrt R) ^ 2) ^ 3 := by ring
        _ = R ^ 3 := by rw [Real.sq_sqrt (le_of_lt hR_pos)]
    have hmul_c := intervalIntegral.smul_integral_comp_mul_left R
      (f := fun s ↦ s * (2 * s * Real.cos (2 * s) - Real.sin (2 * s)) * (shootSol a s) ^ 6)
      (a := (0 : ℝ)) (b := 1)
    simp only [smul_eq_mul, mul_zero, mul_one] at hmul_c
    rw [← hmul_c, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r _ ↦ ?_)
    rw [hd1_ψ_fn, show (5 : ℝ) + 1 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [ψ, u]
    have habs6 : |Real.sqrt R * shootSol a (R * r)| ^ 6 = R ^ 3 * (shootSol a (R * r)) ^ 6 := by
      rw [← abs_pow, show ((Real.sqrt R * shootSol a (R * r)) ^ 6) =
        ((Real.sqrt R * shootSol a (R * r)) ^ 3) ^ 2 by ring, abs_sq]
      calc
        ((Real.sqrt R * shootSol a (R * r)) ^ 3) ^ 2 =
            (Real.sqrt R) ^ 6 * (shootSol a (R * r)) ^ 6 := by ring
        _ = R ^ 3 * (shootSol a (R * r)) ^ 6 := by rw [hsqrt6]
    rw [habs6, show 2 * (R * r) = 2 * R * r by ring]
    push_cast
    ring
  rw [hlhs_val, hrhs_val] at hpoh
  -- Bound |sin(2R)| * v_a'(R)^2 ≤ 112 / a^4
  have habs_poh : |Real.sin (2 * R)| * R ^ 3 * (deriv (shootSol a) R) ^ 2 ≤
      (4 / 3 : ℝ) * R * (84 / a ^ 4) := by
    have hlhs_abs : |Real.sin (2 * R) * R ^ 3 * (deriv (shootSol a) R) ^ 2| =
        |Real.sin (2 * R)| * R ^ 3 * (deriv (shootSol a) R) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hR_pos 3),
        abs_of_nonneg (sq_nonneg (deriv (shootSol a) R))]
    rw [← hlhs_abs, ← hpoh, abs_mul, abs_of_pos (mul_pos (by norm_num) hR_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc_ker : Continuous (fun s ↦
        s * |2 * s * Real.cos (2 * s) - Real.sin (2 * s)| * (shootSol a s) ^ 6) :=
      (continuous_id.mul
        ((((continuous_const.mul continuous_id).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).abs)).mul
        (((contDiff_shootSol a).continuous).pow 6)
    have hnorm_le :
        |∫ s in (0 : ℝ)..R, s * (2 * s * Real.cos (2 * s) - Real.sin (2 * s)) *
            (shootSol a s) ^ 6| ≤
          ∫ s in (0 : ℝ)..R,
            s * |2 * s * Real.cos (2 * s) - Real.sin (2 * s)| * (shootSol a s) ^ 6 := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le (le_of_lt hR_pos)
        (Eventually.of_forall fun s hs ↦ ?_) (hc_ker.intervalIntegrable 0 R)
      have hs_nn : 0 ≤ s := le_of_lt hs.1
      have h6_nn : 0 ≤ (shootSol a s) ^ 6 := by
        have h : (shootSol a s) ^ 6 = ((shootSol a s) ^ 3) ^ 2 := by ring
        rw [h]
        exact sq_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs_nn, abs_of_nonneg h6_nn]
    exact le_trans hnorm_le (pohozhaev_quintic_integral_le ha2 hR_mem hvR hv_pos)
  have hsin2R_v2 : |Real.sin (2 * R)| * (deriv (shootSol a) R) ^ 2 ≤ 112 / a ^ 4 := by
    have hR2_gt1 : 1 < R ^ 2 := by nlinarith
    have hdiv_R : |Real.sin (2 * R)| * (deriv (shootSol a) R) ^ 2 * R ^ 2 ≤ 112 / a ^ 4 := by
      have h1 : (|Real.sin (2 * R)| * (deriv (shootSol a) R) ^ 2 * R ^ 2) * R =
          |Real.sin (2 * R)| * R ^ 3 * (deriv (shootSol a) R) ^ 2 := by ring
      have h2 : (112 / a ^ 4) * R = (4 / 3 : ℝ) * R * (84 / a ^ 4) := by ring
      exact le_of_mul_le_mul_right (by linarith) hR_pos
    have h1_le_R2 : |Real.sin (2 * R)| * (deriv (shootSol a) R) ^ 2 * 1 ≤
        |Real.sin (2 * R)| * (deriv (shootSol a) R) ^ 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hR2_gt1) (by positivity)
    linarith
  -- Combine with lower bounds on sin R and -v_a'(R)
  have hd_upper := neg_deriv_shootSol_le_three_div ha hR_mem hvR hv_pos
  have hprod_lower := mul_sin_mul_neg_deriv_shootSol_ge ha2 hR_mem hvR hv_pos
  have hsinR_pos : 0 < Real.sin R :=
    Real.sin_pos_of_pos_of_lt_pi hR_pos hR_mem.2
  have hsinR_le1 : Real.sin R ≤ 1 := Real.sin_le_one R
  have hnd_pos : 0 < -deriv (shootSol a) R := by
    have hpos_lhs : 0 < 1 / (64 * a) := by positivity
    have hpos_prod : 0 < R * Real.sin R * (-deriv (shootSol a) R) :=
      lt_of_lt_of_le hpos_lhs hprod_lower
    exact pos_of_mul_pos_right hpos_prod (le_of_lt (mul_pos hR_pos hsinR_pos))
  have hnd_ge : 1 / (256 * a) ≤ -deriv (shootSol a) R := by
    have hle4 : R * Real.sin R * (-deriv (shootSol a) R) ≤ 4 * (-deriv (shootSol a) R) := by
      have hRsin : R * Real.sin R ≤ 4 * 1 :=
        mul_le_mul (le_of_lt hR_lt4) hsinR_le1 (le_of_lt hsinR_pos) (by norm_num)
      calc
        R * Real.sin R * (-deriv (shootSol a) R) ≤ 4 * 1 * (-deriv (shootSol a) R) :=
          mul_le_mul_of_nonneg_right hRsin (le_of_lt hnd_pos)
        _ = 4 * (-deriv (shootSol a) R) := by ring
    have h4 : 1 / (64 * a) ≤ 4 * (-deriv (shootSol a) R) := le_trans hprod_lower hle4
    have hdiv4 : (1 / (64 * a)) / 4 = 1 / (256 * a) := by ring
    linarith
  have hsinR_ge : (1 / 768 : ℝ) ≤ Real.sin R := by
    have hle12 : R * Real.sin R * (-deriv (shootSol a) R) ≤ (12 / a) * Real.sin R := by
      calc
        R * Real.sin R * (-deriv (shootSol a) R) ≤ 4 * Real.sin R * (3 / a) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (le_of_lt hR_lt4) (le_of_lt hsinR_pos))
            hd_upper (le_of_lt hnd_pos) (by positivity)
        _ = (12 / a) * Real.sin R := by ring
    have h12 : 1 / (64 * a) ≤ (12 / a) * Real.sin R := le_trans hprod_lower hle12
    have hmul_a := mul_le_mul_of_nonneg_left h12 (le_of_lt ha)
    have hl : a * (1 / (64 * a)) = 1 / 64 := by field_simp [ne_of_gt ha]
    have hr : a * ((12 / a) * Real.sin R) = 12 * Real.sin R := by
      field_simp [ne_of_gt ha]
    rw [hl, hr] at hmul_a
    linarith
  have hd2_ge : 1 / (65536 * a ^ 2) ≤ (deriv (shootSol a) R) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hnd_ge 2
    have hl : (1 / (256 * a)) ^ 2 = 1 / (65536 * a ^ 2) := by ring
    have hr : (-deriv (shootSol a) R) ^ 2 = (deriv (shootSol a) R) ^ 2 := neg_sq _
    rwa [hl, hr] at hsq
  have hcos_le : |Real.cos R| ≤ (Cbig / 2) / a ^ 2 := by
    have hsin2 : |Real.sin (2 * R)| = 2 * Real.sin R * |Real.cos R| := by
      rw [Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hsinR_pos]
    rw [hsin2] at hsin2R_v2
    have hlow : (2 * (1 / 768 : ℝ)) * |Real.cos R| * (1 / (65536 * a ^ 2)) ≤
        (2 * Real.sin R * |Real.cos R|) * (deriv (shootSol a) R) ^ 2 := by
      refine mul_le_mul ?_ hd2_ge (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hcomb : (1 / (384 * 65536 * a ^ 2) : ℝ) * |Real.cos R| ≤ 112 / a ^ 4 := by
      have hl : (2 * (1 / 768 : ℝ)) * |Real.cos R| * (1 / (65536 * a ^ 2)) =
          (1 / (384 * 65536 * a ^ 2) : ℝ) * |Real.cos R| := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (show 0 ≤ (384 * 65536 : ℝ) * a ^ 2 by positivity)
    have hl : ((384 * 65536 : ℝ) * a ^ 2) * ((1 / (384 * 65536 * a ^ 2) : ℝ) * |Real.cos R|) =
        |Real.cos R| := by
      field_simp [ne_of_gt ha]
    have hr : ((384 * 65536 : ℝ) * a ^ 2) * (112 / a ^ 4) = (Cbig / 2) / a ^ 2 := by
      dsimp only [Cbig]
      field_simp [ne_of_gt ha]
    rwa [hl, hr] at hmul
  have hshift_pos : 0 < R - Real.pi / 2 := by linarith [hR_mem.1]
  have hshift_lt_half_pi : R - Real.pi / 2 < Real.pi / 2 := by linarith [hR_mem.2]
  have hcos_eq : |Real.cos R| = Real.sin (R - Real.pi / 2) := by
    have hcos_add := Real.cos_add_pi_div_two (R - Real.pi / 2)
    rw [show R - Real.pi / 2 + Real.pi / 2 = R by ring] at hcos_add
    rw [hcos_add, abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hshift_pos
      (lt_trans hshift_lt_half_pi (half_lt_self Real.pi_pos)))]
  rw [hcos_eq] at hcos_le
  have hsin_lt_half_c : Real.sin (R - Real.pi / 2) < c / 2 := by
    have hhalf_C : (Cbig / 2) / a ^ 2 = (Cbig / a ^ 2) / 2 := by ring
    linarith
  have hshift_le1 : R - Real.pi / 2 ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    have hsin1_lt : Real.sin 1 < Real.sin (R - Real.pi / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (le_of_lt hshift_lt_half_pi) hgt1
    have hsin1_ge := sin_ge_half_of_mem_Icc_one ⟨zero_le_one, le_rfl⟩
    have hc_le_half : c ≤ 1 / 2 := min_le_right _ _
    linarith
  have hsin_ge := sin_ge_half_of_mem_Icc_one ⟨le_of_lt hshift_pos, hshift_le1⟩
  have hshift_lt_c : R - Real.pi / 2 < c := by linarith
  have hc_le_eps : c ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_of_pos hshift_pos]
  linarith

/-! ### Sufficiency, Main Brezis–Nirenberg Characterization, and Concrete Witness -/

/-- For every $\lambda \in (\pi^2 / 4, \pi^2)$, there exists a positive radial $C^2[0, 1]$
solution of $u'' + \frac{2}{r} u' + \lambda u + u^5 = 0$ on $(0, 1)$ with $u'(0) = u(1) = 0$. -/
theorem exists_positiveBrezisNirenbergSolution_of_mem_Ioo {lam : ℝ}
    (hlam : lam ∈ Ioo (Real.pi ^ 2 / 4) (Real.pi ^ 2)) :
    ∃ u : ℝ → ℝ, IsPositiveBrezisNirenbergSolution lam u := by
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam.1
  set ρ := Real.sqrt lam
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hlam_pos
  have hρ_gt : Real.pi / 2 < ρ := by
    have hsq := Real.sqrt_lt_sqrt (by positivity) hlam.1
    rwa [show Real.pi ^ 2 / 4 = (Real.pi / 2) ^ 2 by ring,
      Real.sqrt_sq (le_of_lt (half_pos Real.pi_pos))] at hsq
  have hρ_lt : ρ < Real.pi := by
    have hsq := Real.sqrt_lt_sqrt (le_of_lt hlam_pos) hlam.2
    rwa [Real.sqrt_sq (le_of_lt Real.pi_pos)] at hsq
  obtain ⟨A₂, hA₂⟩ := (Metric.tendsto_atTop.mp tendsto_firstZeroShoot_atTop)
    (ρ - Real.pi / 2) (by linarith)
  set a₂ := max 1 A₂
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_a₂_lt : firstZeroShoot a₂ < ρ := by
    have hd := hA₂ a₂ (le_max_right _ _)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hlim_zero := (Metric.tendsto_nhds.mp tendsto_firstZeroShoot_zero_right)
    (Real.pi - ρ) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim_zero
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlim_zero
  set a₁ := min (a₂ / 2) (δ₁ / 2)
  have ha₁_pos : 0 < a₁ := lt_min (half_pos ha₂_pos) (half_pos hδ₁_pos)
  have ha₁_le_a₂ : a₁ ≤ a₂ := le_trans (min_le_left _ _) (le_of_lt (half_lt_self ha₂_pos))
  have hR_a₁_gt : ρ < firstZeroShoot a₁ := by
    have hd_a₁ : dist a₁ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha₁_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
    have hd := hδ₁ hd_a₁ ha₁_pos
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hcont_sub : ContinuousOn firstZeroShoot (Icc a₁ a₂) :=
    continuousOn_firstZeroShoot.mono fun x hx ↦ lt_of_lt_of_le ha₁_pos hx.1
  obtain ⟨aStar, haStar_mem, haStar_eq⟩ := intermediate_value_Icc' ha₁_le_a₂ hcont_sub
    ⟨le_of_lt hR_a₂_lt, le_of_lt hR_a₁_gt⟩
  have haStar_pos : 0 < aStar := lt_of_lt_of_le ha₁_pos haStar_mem.1
  obtain ⟨hR_mem, hvR, hv_pos, _⟩ := firstZeroShoot_props haStar_pos
  have hR_ioo7 : firstZeroShoot aStar ∈ Ioo (0 : ℝ) (7 / 2) :=
    ⟨lt_trans (half_pos Real.pi_pos) hR_mem.1, lt_trans hR_mem.2 pi_mem_Ioo_two_seven_halves.2⟩
  have hsol := isPositiveBrezisNirenbergSolution_of_shootSol_zero haStar_pos hR_ioo7 hvR hv_pos
  have hsq_eq : (firstZeroShoot aStar) ^ 2 = lam := by
    rw [haStar_eq]
    exact Real.sq_sqrt (le_of_lt hlam_pos)
  rw [hsq_eq] at hsol
  exact ⟨_, hsol⟩

/-- The three-dimensional critical radial Brezis–Nirenberg problem
$u''(r) + \frac{2}{r} u'(r) + \lambda u(r) + u(r)^5 = 0$ on $(0, 1)$, $u'(0) = u(1) = 0$, admits
a positive $C^2[0, 1]$ solution if and only if $\lambda \in (\pi^2 / 4, \pi^2)$. -/
theorem brezisNirenberg_positive_solution_iff (lam : ℝ) :
    (∃ u : ℝ → ℝ, IsPositiveBrezisNirenbergSolution lam u) ↔
      lam ∈ Ioo (Real.pi ^ 2 / 4) (Real.pi ^ 2) :=
  ⟨fun ⟨_, hu⟩ ↦ brezisNirenberg_lambda_mem_Ioo hu,
    exists_positiveBrezisNirenbergSolution_of_mem_Ioo⟩

/-- Concrete positive radial Brezis–Nirenberg witness at $\lambda = \pi^2 / 2 \in
(\pi^2 / 4, \pi^2)$, instantiating `IsPositiveBrezisNirenbergSolution` unconditionally. -/
theorem witness_positiveBrezisNirenbergSolution_half_pi_sq :
    ∃ u : ℝ → ℝ, IsPositiveBrezisNirenbergSolution (Real.pi ^ 2 / 2) u := by
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  exact exists_positiveBrezisNirenbergSolution_of_mem_Ioo ⟨by linarith, by linarith⟩

end Papers.arxiv_2601_08098

end
