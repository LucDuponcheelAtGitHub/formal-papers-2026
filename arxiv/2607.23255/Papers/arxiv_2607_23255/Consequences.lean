module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Li-Chang Hung, "A Variance Representation Formula for Hölder's Inequality", arXiv:2607.23255v1,
https://arxiv.org/abs/2607.23255v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_23255.Defs
public import Papers.arxiv_2607_23255.Representation
public import Papers.arxiv_2607_23255.VarianceIdentity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2607_23255.Green

/-!
# Consequences of the Variance Representation Formula

This module formalizes the four corollaries derived in Section 3 of Li-Chang Hung,
*A Variance Representation Formula for Hölder's Inequality* (`arXiv:2607.23255`), from the exact
variance representation formula in `Papers.«arxiv-2607.23255».Representation`:

1. Recovery of Hölder's inequality
   (`Papers.«arxiv-2607.23255».holder_inequality_of_variance_representation`) from the nonnegativity
   of the boundary log-ratios, Green kernel, and variances.
2. Exact equality characterization (`Papers.«arxiv-2607.23255».holder_equality_iff`): equality holds
   in Hölder's inequality if and only if $g^q = C f^p$ $\mu$-a.e. for some constant $C > 0$,
   proved under the paper's exact standing assumptions (no extra support-compatibility assumption is
   needed, since equality forces the split-support boundary terms in
   `holderDeficit_eq_split_log_add_integral_variance` to vanish).
3. Quantitative strict Hölder estimate
   (`Papers.«arxiv-2607.23255».holder_quantitative_le_of_variance_ge`): if
   $\mathrm{Var}_{\mu_s}(\log G - \log F) \ge c > 0$ on $[0, 1]$, then
   $\int f g\,d\mu \le e^{-c/(2pq)} \|f\|_p \|g\|_q$.
4. Convexity and second-derivative curvature identity for $\theta \mapsto \log Z(\theta)$
   (`Papers.«arxiv-2607.23255».convexOn_log_holderPartitionZ_and_second_deriv`).

## Main declarations

- `Papers.«arxiv-2607.23255».holder_inequality_of_variance_representation`: recovery of Hölder's
  inequality.
- `Papers.«arxiv-2607.23255».holder_equality_iff`: exact $\mu$-a.e. proportionality criterion
  $g^q = C f^p$ for equality in Hölder's inequality.
- `Papers.«arxiv-2607.23255».holder_quantitative_le_of_variance_ge`: quantitative strict Hölder
  inequality from a uniform positive variance lower bound along $[0, 1]$.
- `Papers.«arxiv-2607.23255».convexOn_log_holderPartitionZ_and_second_deriv`: joint convexity on
  $[0, 1]$ and interior second-derivative variance identity on $(0, 1)$.

## Source correspondence

- `A_Variance_Representation_Formula_for_Ho__lder_s_Inequality.tex`,
  Section 3 (`lines 931–1330`):
  - Recovery of Hölder's Inequality (`lines 943–1013`):
    `holder_inequality_of_variance_representation`.
  - Equality Characterization (`lines 1020–1138`): `holder_equality_iff`.
  - Quantitative Strict Hölder Inequality (`lines 1150–1282`):
    `holder_quantitative_le_of_variance_ge`.
  - Convexity Interpretation (`lines 1289–1320`):
    `convexOn_log_holderPartitionZ_and_second_deriv`.

## Formalization notes

- On `lines 1289–1309` (`arXiv:2607.23255`), the second-derivative identity
  $(\log Z)''(\theta) = \mathrm{Var}_{\mu_\theta}(\log G - \log F)$ holds on the interior $(0, 1)$
  (`not_differentiableWithinAt_log_holderPartitionZ_zero` shows right-differentiability at
  $\theta = 0$ can fail even when $f, g > 0$ everywhere), while convexity of $\log Z$ holds on the
  full closed interval $[0, 1]$ whenever $\int f g\,d\mu > 0$.
-/

public section

namespace Papers.arxiv_2607_23255

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

section Consequences

variable {α : Type*} [MeasurableSpace α]

private lemma integral_pos_pair_of_integral_mul_pos {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    0 < ∫ x, f x ^ p ∂μ ∧ 0 < ∫ x, g x ^ q ∂μ := by
  have hpos_end :=
    integral_pos_set_pos_of_integral_mul_pos hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hfp_le : ∫ x in {x | 0 < g x}, f x ^ p ∂μ ≤ ∫ x, f x ^ p ∂μ :=
    setIntegral_le_integral hfp_int
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf_nn x) p)
  have hgq_le : ∫ x in {x | 0 < f x}, g x ^ q ∂μ ≤ ∫ x, g x ^ q ∂μ :=
    setIntegral_le_integral hgq_int
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hg_nn x) q)
  exact ⟨hpos_end.1.trans_le hfp_le, hpos_end.2.trans_le hgq_le⟩

private lemma holder_boundary_terms_nonneg {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    0 ≤ (1 / p) * Real.log ((∫ x, f x ^ p ∂μ) / ∫ x in {x | 0 < g x}, f x ^ p ∂μ) ∧
      0 ≤ (1 / q) * Real.log ((∫ x, g x ^ q ∂μ) / ∫ x in {x | 0 < f x}, g x ^ q ∂μ) := by
  have hpos_end :=
    integral_pos_set_pos_of_integral_mul_pos hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hfp_le : ∫ x in {x | 0 < g x}, f x ^ p ∂μ ≤ ∫ x, f x ^ p ∂μ :=
    setIntegral_le_integral hfp_int
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf_nn x) p)
  have hgq_le : ∫ x in {x | 0 < f x}, g x ^ q ∂μ ≤ ∫ x, g x ^ q ∂μ :=
    setIntegral_le_integral hgq_int
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hg_nn x) q)
  refine ⟨?_, ?_⟩
  · exact mul_nonneg (one_div_nonneg.mpr hpq.pos.le)
      (Real.log_nonneg ((one_le_div hpos_end.1).mpr hfp_le))
  · exact mul_nonneg (one_div_nonneg.mpr hpq.symm.pos.le)
      (Real.log_nonneg ((one_le_div hpos_end.2).mpr hgq_le))

private lemma holderDeficit_nonneg_of_integral_mul_pos {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    0 ≤ holderDeficit μ f g p q := by
  have hsplit :=
    holderDeficit_eq_split_log_add_integral_variance hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hbnd :=
    holder_boundary_terms_nonneg hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hint_nn :
      0 ≤ ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
        Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    have h1q : 1 / q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hpq.symm.one_div_nonneg, (div_le_one hpq.symm.pos).mpr hpq.symm.lt.le⟩
    exact mul_nonneg (holderGreenKernel_nonneg h1q ⟨hs.1.le, hs.2⟩) (variance_nonneg _ _)
  linarith

private lemma exp_sub_log_le_mul_of_holderDeficit_ge {μ : Measure α} {f g : α → ℝ} {p q c : ℝ}
    (hfp_pos : 0 < ∫ x, f x ^ p ∂μ) (hgq_pos : 0 < ∫ x, g x ^ q ∂μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) (hge : c ≤ holderDeficit μ f g p q) :
    ∫ x, f x * g x ∂μ ≤
      Real.exp (-c) * ((∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q)) := by
  have hnorm_pos : 0 < (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) :=
    mul_pos (Real.rpow_pos_of_pos hfp_pos _) (Real.rpow_pos_of_pos hgq_pos _)
  have hratio_ge : Real.exp c ≤
      ((∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q)) / ∫ x, f x * g x ∂μ := by
    rw [holderDeficit_def] at hge
    have hexp := Real.exp_le_exp.mpr hge
    rwa [Real.exp_log (div_pos hnorm_pos hfg_pos)] at hexp
  have hmul : Real.exp c * ∫ x, f x * g x ∂μ ≤
      (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) :=
    (le_div_iff₀ hfg_pos).mp hratio_ge
  calc ∫ x, f x * g x ∂μ
      = Real.exp (-c) * (Real.exp c * ∫ x, f x * g x ∂μ) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-c) * ((∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le

/-- Recovery of Hölder's inequality from the variance representation formula: for Hölder conjugate
exponents $p, q$ and $f, g \ge 0$ with $f^p, g^q \in L^1(\mu)$,
$\int f g\,d\mu \le (\int f^p\,d\mu)^{1/p} (\int g^q\,d\mu)^{1/q}$. -/
theorem holder_inequality_of_variance_representation {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    ∫ x, f x * g x ∂μ ≤
      (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) := by
  have hfp_nn : 0 ≤ ∫ x, f x ^ p ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) p
  have hgq_nn : 0 ≤ ∫ x, g x ^ q ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hg_nn x) q
  have hfg_nn : 0 ≤ ∫ x, f x * g x ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (hg_nn x)
  rcases hfg_nn.eq_or_lt with hfg_zero | hfg_pos
  · rw [← hfg_zero]
    exact mul_nonneg (Real.rpow_nonneg hfp_nn _) (Real.rpow_nonneg hgq_nn _)
  have hpos_full := integral_pos_pair_of_integral_mul_pos hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hdef_nn := holderDeficit_nonneg_of_integral_mul_pos hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  simpa only [neg_zero, Real.exp_zero, one_mul] using
    exp_sub_log_le_mul_of_holderDeficit_ge hpos_full.1 hpos_full.2 hfg_pos hdef_nn

private lemma aestronglyMeasurable_of_integrable_rpow {μ : Measure α} {h : α → ℝ} {r : ℝ}
    (hr_ne : r ≠ 0) (hh_nn : ∀ x, 0 ≤ h x) (hhr_int : Integrable (fun x ↦ h x ^ r) μ) :
    AEStronglyMeasurable h μ :=
  (hhr_int.aestronglyMeasurable.aemeasurable.pow_const (1 / r)).congr
    (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [← Real.rpow_mul (hh_nn x), mul_one_div_cancel hr_ne, Real.rpow_one])
    |>.aestronglyMeasurable

/-- Characterization of equality in Hölder's inequality: under Hölder conjugate exponents
$p, q$ and $f, g \ge 0$ with $0 < \int f^p\,d\mu < \infty$ and $0 < \int g^q\,d\mu < \infty$,
$$\int f g\,d\mu = \left(\int f^p\,d\mu\right)^{1/p} \left(\int g^q\,d\mu\right)^{1/q}$$
if and only if there exists $C > 0$ such that $g(x)^q = C\,f(x)^p$ for $\mu$-a.e. $x$. -/
theorem holder_equality_iff {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfp_pos : 0 < ∫ x, f x ^ p ∂μ) (hgq_pos : 0 < ∫ x, g x ^ q ∂μ) :
    ∫ x, f x * g x ∂μ =
        (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ, g x ^ q = C * f x ^ p := by
  have hf_meas : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_integrable_rpow hpq.ne_zero hf_nn hfp_int
  have hg_meas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_integrable_rpow hpq.symm.ne_zero hg_nn hgq_int
  constructor
  · intro heq
    have hnorm_pos : 0 < (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) :=
      mul_pos (Real.rpow_pos_of_pos hfp_pos _) (Real.rpow_pos_of_pos hgq_pos _)
    have hfg_pos : 0 < ∫ x, f x * g x ∂μ := heq.symm ▸ hnorm_pos
    have hdef_zero : holderDeficit μ f g p q = 0 := by
      rw [holderDeficit_def, heq, div_self hnorm_pos.ne', Real.log_one]
    have hsplit :=
      holderDeficit_eq_split_log_add_integral_variance hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
    have hbnd :=
      holder_boundary_terms_nonneg hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
    have hI_nn :
        0 ≤ ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
      have h1q : 1 / q ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hpq.symm.one_div_nonneg, (div_le_one hpq.symm.pos).mpr hpq.symm.lt.le⟩
      exact mul_nonneg (holderGreenKernel_nonneg h1q ⟨hs.1.le, hs.2⟩) (variance_nonneg _ _)
    have hI_zero :
        ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] = 0 := by
      linarith
    have hpure : holderDeficit μ f g p q =
        ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] := by
      rw [hdef_zero, hI_zero]
    have hsupp : ∀ᵐ x ∂μ, 0 < f x ↔ 0 < g x :=
      (holderDeficit_eq_integral_variance_iff_ae_pos_iff hpq hf_nn hg_nn hfp_int hgq_int
        hfg_pos).mp hpure
    let θ₀ : ℝ := 1 / q
    have hθ₀_Ioo : θ₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨one_div_pos.mpr hpq.symm.pos, (div_lt_one hpq.symm.pos).mpr hpq.symm.lt⟩
    let φ : ℝ → ℝ := fun s ↦
      holderGreenKernel (1 / q) s * Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s]
    have hφ_int := intervalIntegrable_holderGreenKernel_mul_variance hpq hf_nn hg_nn hfp_int
      hgq_int hfg_pos (Set.Ioo_subset_Icc_self hθ₀_Ioo)
    have hφ_cont : ContinuousAt φ θ₀ := by
      have hvar_cont : ContinuousAt
          (fun s ↦ Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s]) θ₀ := by
        have hsub :=
          Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
        have hOn : AnalyticOnNhd ℝ (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p))
            (Set.Ioo 0 1) := fun t ht ↦ analyticAt_cgf (hsub ht)
        have hderiv_ana : AnalyticOnNhd ℝ
            (deriv (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p))) (Set.Ioo 0 1) :=
          hOn.deriv_of_isOpen isOpen_Ioo
        have hvar_eq :
            (fun s ↦ Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s]) =ᶠ[𝓝 θ₀]
            deriv (deriv (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p))) := by
          filter_upwards [isOpen_Ioo.mem_nhds hθ₀_Ioo] with s hs
          have h2 : deriv (deriv (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p))) s =
              iteratedDeriv 2 (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)) s := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [h2, ← variance_tilted_mul (hsub hs),
            tilted_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hs]
        exact ((hderiv_ana.deriv_of_isOpen isOpen_Ioo) θ₀ hθ₀_Ioo).continuousAt.congr
          hvar_eq.symm
      exact ((continuous_holderGreenKernel (1 / q)).continuousAt).mul hvar_cont
    have hφ_ae_zero : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), φ s = 0 := by
      have hI_on : IntegrableOn φ (Set.Ioo 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hφ_int
      have hI_oo : ∫ s in Set.Ioo (0 : ℝ) 1, φ s = 0 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        exact hI_zero
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hI_on).mp hI_oo
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg
        (holderGreenKernel_nonneg (Set.Ioo_subset_Icc_self hθ₀_Ioo) (Set.Ioo_subset_Icc_self hs))
        (variance_nonneg _ _)
    have hφ_zero : φ θ₀ = 0 := by
      have hnot : ¬ (0 < φ θ₀) := by
        intro hpos
        have hev_pos : ∀ᶠ s in 𝓝 θ₀, 0 < φ s := hφ_cont.eventually (Ioi_mem_nhds hpos)
        have hIoo_mem : ∀ᶠ s in 𝓝 θ₀, s ∈ Set.Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hθ₀_Ioo
        have hcomb : ∀ᶠ s in 𝓝 θ₀, s ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < φ s := hIoo_mem.and hev_pos
        obtain ⟨U, hU_sub, hU_open, hθ₀_U⟩ := mem_nhds_iff.mp hcomb
        have hU_meas : 0 < volume U := hU_open.measure_pos _ ⟨θ₀, hθ₀_U⟩
        have hae_U : ∀ᵐ s ∂(volume.restrict U), φ s = 0 :=
          ae_mono (Measure.restrict_mono (fun s hs ↦ (hU_sub hs).1) le_rfl) hφ_ae_zero
        have hev_ex : ∃ s ∈ U, φ s = 0 := by
          have hae_u : ∀ᵐ s ∂volume, s ∈ U → φ s = 0 :=
            (ae_restrict_iff' hU_open.measurableSet).mp hae_U
          have hnot_all : ¬ (∀ s ∈ U, φ s ≠ 0) := by
            intro hne
            have hae_false : ∀ᵐ s ∂volume, s ∉ U := by
              filter_upwards [hae_u] with s hs hsu
              exact hne s hsu (hs hsu)
            have hU_zero : volume U = 0 := by
              simpa [not_not] using ae_iff.mp hae_false
            exact hU_meas.ne' hU_zero
          push Not at hnot_all
          exact hnot_all
        obtain ⟨s, hsU, hs0⟩ := hev_ex
        exact (hU_sub hsU).2.ne' hs0
      have hφ_nn : 0 ≤ φ θ₀ :=
        mul_nonneg (holderGreenKernel_nonneg (Set.Ioo_subset_Icc_self hθ₀_Ioo)
          (Set.Ioo_subset_Icc_self hθ₀_Ioo)) (variance_nonneg _ _)
      exact le_antisymm (not_lt.mp hnot) hφ_nn
    have hK_pos : 0 < holderGreenKernel (1 / q) θ₀ := by
      rw [holderGreenKernel_one_div_of_le hpq le_rfl]
      exact div_pos hθ₀_Ioo.1 hpq.pos
    have hvar_zero : Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q θ₀] = 0 :=
      (mul_eq_zero.mp hφ_zero).resolve_left hK_pos.ne'
    have hZ_pos : 0 < holderPartitionZ μ f g p q θ₀ :=
      holderPartitionZ_pos_of_integral_mul_pos hf_nn hg_nn hfp_int hgq_int hfg_pos
        (Set.Ioo_subset_Icc_self hθ₀_Ioo)
    have _inst_prob := isProbabilityMeasure_holderInterpMeasure hf_nn hg_nn hZ_pos
      (integrable_holderInterpDensity hf_nn hg_nn hfp_int hgq_int
        (Set.Ioo_subset_Icc_self hθ₀_Ioo))
    have hL2 := memLp_holderLogRatio_holderInterpMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ₀_Ioo 2
    let c₀ : ℝ := ∫ x, holderLogRatio f g p q x ∂(holderInterpMeasure μ f g p q θ₀)
    have hae_const : ∀ᵐ x ∂(holderInterpMeasure μ f g p q θ₀),
        holderLogRatio f g p q x = c₀ :=
      ae_eq_integral_of_variance_eq_zero hL2 hvar_zero
    have hae_μ_pos : ∀ᵐ x ∂μ, 0 < f x * g x → holderLogRatio f g p q x = c₀ := by
      have hd_meas : AEMeasurable
          (fun x ↦ ENNReal.ofReal (holderInterpDensity f g p q θ₀ x /
            holderPartitionZ μ f g p q θ₀)) μ :=
        ((aestronglyMeasurable_holderInterpDensity hf_meas hg_meas p q θ₀).aemeasurable.div_const
          _).ennreal_ofReal
      rw [holderInterpMeasure_def, ae_withDensity_iff' hd_meas] at hae_const
      filter_upwards [hae_const] with x hx hfgx
      refine hx ?_
      rw [holderInterpDensity_one_div hpq (hf_nn x) (hg_nn x),
        holderPartitionZ_one_div μ hpq hf_nn hg_nn]
      exact (ENNReal.ofReal_pos.mpr (div_pos hfgx hfg_pos)).ne'
    refine ⟨Real.exp c₀, Real.exp_pos c₀, ?_⟩
    filter_upwards [hae_μ_pos, hsupp] with x hratio hx_iff
    by_cases hfx : 0 < f x
    · have hgx : 0 < g x := hx_iff.mp hfx
      have hlog : Real.log (g x ^ q) - Real.log (f x ^ p) = c₀ := hratio (mul_pos hfx hgx)
      have hfp : 0 < f x ^ p := Real.rpow_pos_of_pos hfx p
      have hgq : 0 < g x ^ q := Real.rpow_pos_of_pos hgx q
      have hexp := congrArg Real.exp hlog
      rw [Real.exp_sub, Real.exp_log hgq, Real.exp_log hfp] at hexp
      exact (div_eq_iff hfp.ne').mp hexp
    · have hf0 : f x = 0 := le_antisymm (not_lt.mp hfx) (hf_nn x)
      have hgx_not : ¬ 0 < g x := fun hgx ↦ hfx (hx_iff.mpr hgx)
      have hg0 : g x = 0 := le_antisymm (not_lt.mp hgx_not) (hg_nn x)
      rw [hf0, hg0, Real.zero_rpow hpq.ne_zero, Real.zero_rpow hpq.symm.ne_zero, mul_zero]
  · rintro ⟨C, hC_pos, hae_eq⟩
    have hsupp : ∀ᵐ x ∂μ, 0 < f x ↔ 0 < g x := by
      filter_upwards [hae_eq] with x hx
      constructor
      · intro hfx
        have hgq_pos : 0 < g x ^ q := by
          rw [hx]
          exact mul_pos hC_pos (Real.rpow_pos_of_pos hfx p)
        rcases (hg_nn x).eq_or_lt with hg0 | hg_pos
        · rw [← hg0, Real.zero_rpow hpq.symm.ne_zero] at hgq_pos
          exact (lt_irrefl 0 hgq_pos).elim
        · exact hg_pos
      · intro hgx
        have hfp_pos : 0 < C * f x ^ p := by
          rw [← hx]
          exact Real.rpow_pos_of_pos hgx q
        have hfp_pos' : 0 < f x ^ p := (mul_pos_iff_of_pos_left hC_pos).mp hfp_pos
        rcases (hf_nn x).eq_or_lt with hf0 | hf_pos
        · rw [← hf0, Real.zero_rpow hpq.ne_zero] at hfp_pos'
          exact (lt_irrefl 0 hfp_pos').elim
        · exact hf_pos
    have hrep := holderDeficit_eq_integral_variance hpq hf_nn hg_nn hfp_int hgq_int hfp_pos hsupp
    have hfg_pos : 0 < ∫ x, f x * g x ∂μ :=
      integral_mul_pos_of_ae_pos_iff hpq hf_nn hg_nn hfp_int hgq_int hfp_pos hsupp
    have hvar_zero :
        ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] = 0 := by
      intro s hs
      have hZ_pos : 0 < holderPartitionZ μ f g p q s :=
        holderPartitionZ_pos_of_integral_mul_pos hf_nn hg_nn hfp_int hgq_int hfg_pos
          (Set.Ioo_subset_Icc_self hs)
      have hsupp_s := holderInterpMeasure_support_ae hpq hf_meas hg_meas hf_nn hg_nn hs hZ_pos
      have hae_s : ∀ᵐ x ∂(holderInterpMeasure μ f g p q s), g x ^ q = C * f x ^ p :=
        (holderInterpMeasure_absolutelyContinuous μ f g p q s).ae_le hae_eq
      have hae_const :
          holderLogRatio f g p q =ᵐ[holderInterpMeasure μ f g p q s]
            fun _ ↦ Real.log C := by
        filter_upwards [hsupp_s, hae_s] with x ⟨hfx, _⟩ hgx
        rw [holderLogRatio_apply, hgx,
          Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hfx p).ne', add_sub_cancel_right]
      have _inst_prob := isProbabilityMeasure_holderInterpMeasure hf_nn hg_nn hZ_pos
        (integrable_holderInterpDensity hf_nn hg_nn hfp_int hgq_int (Set.Ioo_subset_Icc_self hs))
      have hae_add :
          holderLogRatio f g p q =ᵐ[holderInterpMeasure μ f g p q s]
            fun x ↦ (0 : α → ℝ) x + Real.log C :=
        hae_const.mono fun x hx ↦ by simpa using hx
      rw [variance_congr hae_add, variance_add_const aestronglyMeasurable_zero (Real.log C),
        variance_zero]
    have hrhs_zero :
        ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] = 0 := by
      have hcongr :
          ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
            Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] =
          ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hcompl : ({1} : Set ℝ)ᶜ ∈ ae volume := by
          rw [compl_mem_ae_iff]
          exact measure_singleton (1 : ℝ)
        filter_upwards [hcompl] with s hs_ne1 hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 (by simpa using hs_ne1)
        rw [hvar_zero s ⟨hs.1, hs_lt1⟩, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hrhs_zero] at hrep
    have hnorm_pos : 0 < (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) :=
      mul_pos (Real.rpow_pos_of_pos hfp_pos _) (Real.rpow_pos_of_pos hgq_pos _)
    have hdiv : ((∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q)) /
        ∫ x, f x * g x ∂μ = 1 := by
      rw [holderDeficit_def] at hrep
      exact ((Real.log_eq_zero.mp hrep).resolve_left (div_pos hnorm_pos hfg_pos).ne').resolve_right
        (by linarith [div_pos hnorm_pos hfg_pos])
    exact ((div_eq_one_iff_eq hfg_pos.ne').mp hdiv).symm

/-- Quantitative strict Hölder inequality: under the standing hypotheses of Hölder's inequality,
if there exists $c > 0$ such that
$\mathrm{Var}_{\mu_s}(\log G - \log F) \ge c$ for every $s \in [0, 1]$, then
$$\int f g\,d\mu \le \exp\left(-\frac{c}{2 p q}\right)
  \left(\int f^p\,d\mu\right)^{1/p} \left(\int g^q\,d\mu\right)^{1/q}.$$ -/
theorem holder_quantitative_le_of_variance_ge {μ : Measure α} {f g : α → ℝ} {p q c : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hc : 0 < c)
    (hvar : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      c ≤ Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s]) :
    ∫ x, f x * g x ∂μ ≤
      Real.exp (-c / (2 * p * q)) *
        ((∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q)) := by
  have h1q : 1 / q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hpq.symm.one_div_nonneg, (div_le_one hpq.symm.pos).mpr hpq.symm.lt.le⟩
  have hfg_nn : 0 ≤ ∫ x, f x * g x ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (hg_nn x)
  have hfg_pos : 0 < ∫ x, f x * g x ∂μ := by
    refine lt_of_le_of_ne hfg_nn fun hfg_zero ↦ ?_
    have hZ_zero : holderPartitionZ μ f g p q (1 / q) = 0 := by
      rw [holderPartitionZ_one_div μ hpq hf_nn hg_nn, ← hfg_zero]
    have hμ_zero : holderInterpMeasure μ f g p q (1 / q) = 0 := by
      rw [holderInterpMeasure_def, hZ_zero]
      simp [div_zero]
    have hc_le : c ≤ 0 := by
      have hv := hvar (1 / q) h1q
      rwa [hμ_zero, variance_zero_measure] at hv
    linarith
  have hpos_full := integral_pos_pair_of_integral_mul_pos hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hsplit :=
    holderDeficit_eq_split_log_add_integral_variance hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hbnd :=
    holder_boundary_terms_nonneg hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hK_int : IntervalIntegrable (fun s ↦ holderGreenKernel (1 / q) s) volume 0 1 :=
    (continuous_holderGreenKernel (1 / q)).intervalIntegrable 0 1
  have hK_c_int : IntervalIntegrable (fun s ↦ holderGreenKernel (1 / q) s * c) volume 0 1 :=
    hK_int.mul_const c
  have hK_v_int := intervalIntegrable_holderGreenKernel_mul_variance hpq hf_nn hg_nn hfp_int
    hgq_int hfg_pos h1q
  have hmono :
      ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s * c ≤
        ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] := by
    refine intervalIntegral.integral_mono_on zero_le_one hK_c_int hK_v_int fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left (hvar s hs) (holderGreenKernel_nonneg h1q hs)
  have hlhs : ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s * c = c / (2 * p * q) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral_holderGreenKernel_one_div hpq]
    ring
  have hdef_ge : c / (2 * p * q) ≤ holderDeficit μ f g p q := by linarith
  have hexp := exp_sub_log_le_mul_of_holderDeficit_ge hpos_full.1 hpos_full.2 hfg_pos hdef_ge
  have hneg : -(c / (2 * p * q)) = -c / (2 * p * q) := by ring
  rwa [hneg] at hexp

/-- Convexity and second-derivative curvature interpretation: when $\int f g\,d\mu > 0$,
$\theta \mapsto \log Z(\theta)$ is convex on $[0, 1]$ and satisfies
$(\log Z)''(\theta) = \mathrm{Var}_{\mu_\theta}(\log G - \log F)$ for every $\theta \in (0, 1)$. -/
theorem convexOn_log_holderPartitionZ_and_second_deriv {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    ConvexOn ℝ (Set.Icc 0 1) (fun θ ↦ Real.log (holderPartitionZ μ f g p q θ)) ∧
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        iteratedDeriv 2 (fun t ↦ Real.log (holderPartitionZ μ f g p q t)) θ =
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q θ] :=
  ⟨convexOn_log_holderPartitionZ hpq hf_nn hg_nn hfp_int hgq_int hfg_pos,
    fun _ hθ ↦ iteratedDeriv_two_log_holderPartitionZ hpq hf_nn hg_nn hfp_int hgq_int hθ⟩

end Consequences

end Papers.arxiv_2607_23255
