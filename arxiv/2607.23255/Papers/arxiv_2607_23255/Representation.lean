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
public import Papers.arxiv_2607_23255.Green
public import Papers.arxiv_2607_23255.VarianceIdentity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.Moments.Variance

/-!
# Global Variance Representation Formula for the Logarithmic Hölder Deficit

This module proves the global variance representation formula for the logarithmic Hölder deficit by
combining the local variance identity
(`Papers.«arxiv-2607.23255».iteratedDeriv_two_log_holderPartitionZ`) and Green representation
(`Papers.«arxiv-2607.23255».holderGreenKernel_representation_of_convexOn`) applied to the
cumulant-generating function of `holderLogRatio f g p q` under `holderSupportMeasure μ f g p`.

In full generality (whenever $\int f g\,d\mu > 0$, even if $\{0 < f\}$ and $\{0 < g\}$ differ),
applying Green's formula to the continuous convex function
$\theta \mapsto \log \mathrm{mgf}(\log G - \log F, \nu, \theta)$ on $[0, 1]$ yields the exact
split-support representation:
$$\mathrm{holderDeficit}\,\mu\,f\,g\,p\,q =
  \frac{1}{p}\log\frac{\int f^p\,d\mu}{\int_{\{0 < g\}} f^p\,d\mu}
  + \frac{1}{q}\log\frac{\int g^q\,d\mu}{\int_{\{0 < f\}} g^q\,d\mu}
  + \int_0^1 K_{1/q}(s)\,\mathrm{Var}_{\mu_s}(\log G - \log F)\,ds.$$
Whenever $\{0 < f\} = \{0 < g\}$ holds $\mu$-a.e. (and $\int f^p\,d\mu, \int g^q\,d\mu > 0$), both
boundary jump terms vanish and $\int f g\,d\mu > 0$ holds automatically, yielding the boxed identity
$$\log\frac{\|f\|_p \|g\|_q}{\int f g\,d\mu} =
  \int_0^1 K_{1/q}(s)\,\mathrm{Var}_{\mu_s}(\log G - \log F)\,ds.$$
We also formalize the exact support-compatibility equivalence and commit a counterexample showing
that the boundary jump terms are necessary when $\{0 < f\}$ and $\{0 < g\}$ disagree on a set of
positive measure, as well as a counterexample showing that $\log Z$ need not be right-differentiable
at $\theta = 0$.

## Main declarations

- `Papers.«arxiv-2607.23255».intervalIntegrable_holderGreenKernel_mul_variance`: automatic interval
  integrability of $s \mapsto K_\theta(s)\,\mathrm{Var}_{\mu_s}(\log G - \log F)$ on $[0, 1]$.
- `Papers.«arxiv-2607.23255».holderDeficit_eq_split_log_add_integral_variance`: general
  split-support exact variance representation whenever $\int f g\,d\mu > 0$.
- `Papers.«arxiv-2607.23255».holderDeficit_eq_integral_variance`: sharp variance representation
  formula under $\mu$-a.e. support compatibility $\{0 < f\} = \{0 < g\}$.
- `Papers.«arxiv-2607.23255».holderDeficit_eq_integral_variance_iff_ae_pos_iff`: characterization of
  when the pure-variance identity holds among pairs with $\int f g\,d\mu > 0$.
- `Papers.«arxiv-2607.23255».not_holderDeficit_eq_integral_variance_without_support`: compiling
  counterexample on $(\mathbb{R}, \mathrm{volume})$ with $0 < \int f^2 < \infty$,
  $0 < \int g^2 < \infty$, $0 < \int f g$, and strict disagreement between `holderDeficit` and the
  variance integral.
- `Papers.arxiv_2607_23255.not_differentiableWithinAt_log_holderPartitionZ_zero`: compiling
  counterexample showing $\theta \mapsto \log Z(\theta)$ can fail to be right-differentiable at
  $\theta = 0$ even when $f, g > 0$ everywhere and $f^p, g^q \in L^1$.
- `Papers.arxiv_2607_23255.holderPartitionZ_eq_zero_Ioo_without_integral_mul_pos`: compiling
  counterexample showing that $Z(\theta)$ can vanish identically on $(0, 1)$ under the standing
  assumptions of Theorem 3.1 when $\int f g\,d\mu = 0$, making real-valued $\log Z$ and $\mu_\theta$
  undefined on $(0, 1)$.

## Source correspondence

- `A_Variance_Representation_Formula_for_Ho__lder_s_Inequality.tex`,
  Section 3 (prose: Section 2; `lines 431–524`, `711–928`):
  - Exact variance representation (`lines 431–524`, `792–928`):
    `holderDeficit_eq_split_log_add_integral_variance`, `holderDeficit_eq_integral_variance`,
    `holderDeficit_eq_integral_variance_iff_ae_pos_iff`.

## Formalization notes

- On `lines 431–524` (`arXiv:2607.23255v1`), the boxed representation omits the compatibility
  hypothesis that $\{0 < f\} = \{0 < g\}$ holds $\mu$-a.e. (and fails both when supports are
  disjoint, where $\int f g\,d\mu = 0$, and when supports overlap strictly on a proper subset with
  $\int f g\,d\mu > 0$, as witnessed by `not_holderDeficit_eq_integral_variance_without_support`).
- On `lines 713–725` (`arXiv:2607.23255v1`), the Green formula is invoked under differentiability
  on $[0, 1]$, which can fail at endpoints $\theta = 0, 1$ (witnessed by
  `not_differentiableWithinAt_log_holderPartitionZ_zero`); using
  `holderGreenKernel_representation_of_convexOn` on the continuous convex cumulant-generating
  function avoids endpoint differentiability.
- Without $\int f g\,d\mu > 0$, $Z(\theta)$ can vanish on all of $(0, 1)$ while $Z(0), Z(1) > 0$,
  leaving real-valued $\log Z(\theta)$ (avoiding $\log 0 = -\infty$) and the normalized probability
  measure $d\mu_\theta = Z(\theta)^{-1} F^{1-\theta} G^\theta\,d\mu$ undefined on $(0, 1)$
  (witnessed by `holderPartitionZ_eq_zero_Ioo_without_integral_mul_pos`).
-/

public section

namespace Papers.arxiv_2607_23255

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

section Representation

variable {α : Type*} [MeasurableSpace α]

private lemma cgf_holderSupportMeasure_continuousOn {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    ContinuousOn (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)) (Set.Icc 0 1) := by
  let ψ := cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)
  have hpos_end :=
    integral_pos_set_pos_of_integral_mul_pos hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hIoo : ContinuousOn ψ (Set.Ioo 0 1) := fun θ hθ ↦
    (analyticAt_cgf
      (Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
        hθ)).continuousAt.continuousWithinAt
  have heq_Ioo : Set.EqOn ψ (fun θ ↦ Real.log (holderPartitionZ μ f g p q θ)) (Set.Ioo 0 1) :=
    fun θ hθ ↦ by
      dsimp only [ψ]
      rw [cgf, mgf_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ]
  intro θ hθ
  rcases hθ.1.eq_or_lt with rfl | h0
  · have hlimZ : Tendsto (fun t ↦ Real.log (holderPartitionZ μ f g p q t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (∫ x in {x | 0 < g x}, f x ^ p ∂μ))) :=
      (Real.continuousAt_log hpos_end.1.ne').tendsto.comp
        (tendsto_holderPartitionZ_nhdsWithin_zero hpq hf_nn hg_nn hfp_int hgq_int)
    have hψ0 : ψ 0 = Real.log (∫ x in {x | 0 < g x}, f x ^ p ∂μ) := by
      dsimp only [ψ]
      rw [cgf, mgf_holderSupportMeasure_zero hpq hf_nn hg_nn hfp_int hgq_int]
    have hlimψ : Tendsto ψ (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ 0)) := by
      rw [hψ0]
      refine hlimZ.congr' ?_
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
        eventually_inf_principal.mpr
          (Filter.mem_of_superset (Iio_mem_nhds zero_lt_one) fun t ht1 ht0 ↦ ⟨ht0, ht1⟩)
      filter_upwards [hev] with t ht
      exact (heq_Ioo ht).symm
    have hIci : ContinuousWithinAt ψ (Set.Ici 0) 0 := by
      have hins : insert (0 : ℝ) (Set.Ioi 0) = Set.Ici 0 := by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_Ioi, Set.mem_Ici]
        exact ⟨fun h ↦ h.elim (fun ht ↦ ht.ge) le_of_lt, fun h ↦ h.eq_or_lt.imp Eq.symm id⟩
      rw [← hins, continuousWithinAt_insert_self]
      exact hlimψ
    exact hIci.mono Set.Icc_subset_Ici_self
  rcases hθ.2.eq_or_lt with rfl | h1
  · have hlimZ : Tendsto (fun t ↦ Real.log (holderPartitionZ μ f g p q t))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log (∫ x in {x | 0 < f x}, g x ^ q ∂μ))) :=
      (Real.continuousAt_log hpos_end.2.ne').tendsto.comp
        (tendsto_holderPartitionZ_nhdsWithin_one hpq hf_nn hg_nn hfp_int hgq_int)
    have hψ1 : ψ 1 = Real.log (∫ x in {x | 0 < f x}, g x ^ q ∂μ) := by
      dsimp only [ψ]
      rw [cgf, mgf_holderSupportMeasure_one hpq hf_nn hg_nn hfp_int hgq_int]
    have hlimψ : Tendsto ψ (nhdsWithin 1 (Set.Iio 1)) (nhds (ψ 1)) := by
      rw [hψ1]
      refine hlimZ.congr' ?_
      have hev : ∀ᶠ t : ℝ in nhdsWithin 1 (Set.Iio 1), t ∈ Set.Ioo (0 : ℝ) 1 :=
        eventually_inf_principal.mpr
          (Filter.mem_of_superset (Ioi_mem_nhds zero_lt_one) fun t ht0 ht1 ↦ ⟨ht0, ht1⟩)
      filter_upwards [hev] with t ht
      exact (heq_Ioo ht).symm
    have hIic : ContinuousWithinAt ψ (Set.Iic 1) 1 := by
      have hins : insert (1 : ℝ) (Set.Iio 1) = Set.Iic 1 := by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_Iio, Set.mem_Iic]
        exact ⟨fun h ↦ h.elim le_of_eq le_of_lt, fun h ↦ h.lt_or_eq.symm⟩
      rw [← hins, continuousWithinAt_insert_self]
      exact hlimψ
    exact hIic.mono Set.Icc_subset_Iic_self
  · exact ((hIoo θ ⟨h0, h1⟩).continuousAt (Ioo_mem_nhds h0 h1)).continuousWithinAt

private lemma cgf_holderSupportMeasure_convexOn {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    ConvexOn ℝ (Set.Icc 0 1) (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)) := by
  let ψ := cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)
  have hcont : ContinuousOn ψ (Set.Icc 0 1) :=
    cgf_holderSupportMeasure_continuousOn hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hsub := Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
  have hdiff1 : DifferentiableOn ℝ ψ (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    exact fun θ hθ ↦ (analyticAt_cgf (hsub hθ)).differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv ψ) (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    have hana : AnalyticOnNhd ℝ ψ (Set.Ioo 0 1) := fun θ hθ ↦ analyticAt_cgf (hsub hθ)
    exact (hana.deriv_of_isOpen isOpen_Ioo).differentiableOn
  refine convexOn_of_deriv2_nonneg (convex_Icc (0 : ℝ) 1) hcont hdiff1 hdiff2 fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have h2 : deriv^[2] ψ θ = iteratedDeriv 2 ψ θ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, ← variance_tilted_mul (hsub hθ),
    tilted_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ]
  exact variance_nonneg _ _

private lemma integral_pos_of_integral_mul_pos_pair {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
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

private lemma one_sub_one_div_eq {p q : ℝ} (hpq : p.HolderConjugate q) : 1 - 1 / q = 1 / p := by
  have h := hpq.one_div_add_one_div
  rw [div_one] at h
  linarith

private lemma one_div_mem_Ioo {p q : ℝ} (hpq : p.HolderConjugate q) : 1 / q ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨one_div_pos.mpr hpq.symm.pos, (div_lt_one hpq.symm.pos).mpr hpq.symm.lt⟩

private lemma hasDerivAt_deriv_cgf_holderSupportMeasure {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)))
        Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] s := by
  let ψ := cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)
  have hsub := Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
  intro s hs
  have hana : AnalyticAt ℝ (deriv ψ) s := by
    have hOn : AnalyticOnNhd ℝ ψ (Set.Ioo 0 1) := fun t ht ↦ analyticAt_cgf (hsub ht)
    exact (hOn.deriv_of_isOpen isOpen_Ioo) s hs
  have hd := hana.differentiableAt.hasDerivAt
  have heq : deriv (deriv ψ) s =
      Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] := by
    have h2 : deriv (deriv ψ) s = iteratedDeriv 2 ψ s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2, ← variance_tilted_mul (hsub hs),
      tilted_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hs]
  exact heq ▸ hd

/-- Automatic interval integrability of $s \mapsto K_\theta(s)\,\mathrm{Var}_{\mu_s}(\log G-\log F)$
on $[0, 1]$ for any $\theta \in [0, 1]$, Hölder conjugates $p, q$, and $f, g \ge 0$ with
$f^p, g^q \in L^1(\mu)$ and $\int f g\,d\mu > 0$. -/
theorem intervalIntegrable_holderGreenKernel_mul_variance {μ : Measure α} {f g : α → ℝ}
    {p q θ : ℝ} (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) (hθ : θ ∈ Set.Icc 0 1) :
    IntervalIntegrable (fun s ↦ holderGreenKernel θ s *
        Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s]) volume 0 1 := by
  have hsub := Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
  have hcont := cgf_holderSupportMeasure_continuousOn hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hconv := cgf_holderSupportMeasure_convexOn hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p))
        (deriv (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)) s) s :=
    fun s hs ↦ (analyticAt_cgf (hsub hs)).differentiableAt.hasDerivAt
  have h2 := hasDerivAt_deriv_cgf_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int
  exact intervalIntegrable_holderGreenKernel_mul_of_convexOn hθ hcont hconv h1 h2

/-- General split-support variance representation formula: whenever $p, q$ are Hölder conjugates,
$f, g \ge 0$ with $f^p, g^q \in L^1(\mu)$, and $\int f g\,d\mu > 0$,
$$\mathrm{holderDeficit}\,\mu\,f\,g\,p\,q =
  \frac{1}{p}\log\frac{\int f^p\,d\mu}{\int_{\{0 < g\}} f^p\,d\mu}
  + \frac{1}{q}\log\frac{\int g^q\,d\mu}{\int_{\{0 < f\}} g^q\,d\mu}
  + \int_0^1 K_{1/q}(s)\,\mathrm{Var}_{\mu_s}(\log G - \log F)\,ds.$$ -/
theorem holderDeficit_eq_split_log_add_integral_variance {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    holderDeficit μ f g p q =
      (1 / p) * Real.log ((∫ x, f x ^ p ∂μ) / ∫ x in {x | 0 < g x}, f x ^ p ∂μ) +
        (1 / q) * Real.log ((∫ x, g x ^ q ∂μ) / ∫ x in {x | 0 < f x}, g x ^ q ∂μ) +
        ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] := by
  let ψ := cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)
  have hsub := Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
  have hcont := cgf_holderSupportMeasure_continuousOn hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hconv := cgf_holderSupportMeasure_convexOn hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (deriv ψ s) s := fun s hs ↦
    (analyticAt_cgf (hsub hs)).differentiableAt.hasDerivAt
  have h2 := hasDerivAt_deriv_cgf_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int
  have h1q_Ioo := one_div_mem_Ioo hpq
  have hgreen := holderGreenKernel_representation_of_convexOn (Set.Ioo_subset_Icc_self h1q_Ioo)
    hcont hconv h1 h2
  have hψ1q : ψ (1 / q) = Real.log (∫ x, f x * g x ∂μ) := by
    dsimp only [ψ]
    rw [cgf, mgf_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int h1q_Ioo,
      holderPartitionZ_one_div μ hpq hf_nn hg_nn]
  have hψ0 : ψ 0 = Real.log (∫ x in {x | 0 < g x}, f x ^ p ∂μ) := by
    dsimp only [ψ]
    rw [cgf, mgf_holderSupportMeasure_zero hpq hf_nn hg_nn hfp_int hgq_int]
  have hψ1 : ψ 1 = Real.log (∫ x in {x | 0 < f x}, g x ^ q ∂μ) := by
    dsimp only [ψ]
    rw [cgf, mgf_holderSupportMeasure_one hpq hf_nn hg_nn hfp_int hgq_int]
  have h1p : 1 - 1 / q = 1 / p := one_sub_one_div_eq hpq
  have hpos_end :=
    integral_pos_set_pos_of_integral_mul_pos hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hpos_full := integral_pos_of_integral_mul_pos_pair hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hdef := holderDeficit_eq_log_sub hpos_full.1 hpos_full.2 hfg_pos
  dsimp only [ψ] at hgreen hψ1q hψ0 hψ1
  rw [hψ1q, hψ0, hψ1, h1p] at hgreen
  rw [hdef, hgreen, Real.log_div hpos_full.1.ne' hpos_end.1.ne',
    Real.log_div hpos_full.2.ne' hpos_end.2.ne']
  ring

/-- Sharp variance representation formula under $\mu$-a.e. support compatibility
$\{0 < f\} = \{0 < g\}$:
$$\mathrm{holderDeficit}\,\mu\,f\,g\,p\,q =
  \int_0^1 K_{1/q}(s)\,\mathrm{Var}_{\mu_s}(\log G - \log F)\,ds.$$ -/
theorem holderDeficit_eq_integral_variance {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfp_pos : 0 < ∫ x, f x ^ p ∂μ)
    (hsupp : ∀ᵐ x ∂μ, 0 < f x ↔ 0 < g x) :
    holderDeficit μ f g p q =
      ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
        Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] := by
  have hfg_pos : 0 < ∫ x, f x * g x ∂μ :=
    integral_mul_pos_of_ae_pos_iff hpq hf_nn hg_nn hfp_int hgq_int hfp_pos hsupp
  have hsplit :=
    holderDeficit_eq_split_log_add_integral_variance hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hset_g : ({x | 0 < g x} : Set α) =ᵐ[μ] {x | 0 < f x} := by
    filter_upwards [hsupp] with x hx
    exact hx.symm
  have hset_f : ({x | 0 < f x} : Set α) =ᵐ[μ] {x | 0 < g x} := by
    filter_upwards [hsupp] with x hx
    exact hx
  have hint_f : ∫ x in {x | 0 < g x}, f x ^ p ∂μ = ∫ x, f x ^ p ∂μ := by
    rw [setIntegral_congr_set hset_g,
      setIntegral_pos_self_rpow_eq_integral hpq.pos hf_nn hfp_int]
  have hint_g : ∫ x in {x | 0 < f x}, g x ^ q ∂μ = ∫ x, g x ^ q ∂μ := by
    rw [setIntegral_congr_set hset_f,
      setIntegral_pos_self_rpow_eq_integral hpq.symm.pos hg_nn hgq_int]
  have hpos_full := integral_pos_of_integral_mul_pos_pair hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  rw [hsplit, hint_f, hint_g, div_self hpos_full.1.ne', div_self hpos_full.2.ne',
    Real.log_one, mul_zero, mul_zero, zero_add, zero_add]

private lemma ae_of_setIntegral_pos_eq_integral {μ : Measure α} {h : α → ℝ} {s : Set α}
    (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h μ) (hs : NullMeasurableSet s μ)
    (heq : ∫ x in s, h x ∂μ = ∫ x, h x ∂μ) :
    ∀ᵐ x ∂μ, x ∉ s → h x = 0 := by
  let sc : Set α := sᶜ
  have hsc : NullMeasurableSet sc μ := hs.compl
  have hadd := integral_add_compl₀ (f := h) hs hint
  have hzero : ∫ x in sc, h x ∂μ = 0 := by linarith
  have hae_rest : ∀ᵐ x ∂(μ.restrict sc), h x = 0 :=
    (integral_eq_zero_iff_of_nonneg hnn hint.integrableOn).mp hzero
  exact (ae_restrict_iff'₀ hsc).mp hae_rest

private lemma nullMeasurableSet_rpow_pos {μ : Measure α} {h : α → ℝ} {r : ℝ}
    (hr : 0 < r) (hh_nn : ∀ x, 0 ≤ h x) (hhr_int : Integrable (fun x ↦ h x ^ r) μ) :
    NullMeasurableSet {x | 0 < h x} μ := by
  have heq : {x | 0 < h x} = {x | 0 < h x ^ r} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ Real.rpow_pos_of_pos hx r, fun hx ↦ ?_⟩
    rcases (hh_nn x).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hr.ne'] at hx
      exact (lt_irrefl 0 hx).elim
    · exact hpos
  rw [heq]
  exact hhr_int.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ioi

/-- When $\int f g\,d\mu > 0$, the boundary jump terms vanish (so the pure variance formula holds)
if and only if $\{0 < f\} = \{0 < g\}$ holds $\mu$-a.e. -/
theorem holderDeficit_eq_integral_variance_iff_ae_pos_iff {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    (holderDeficit μ f g p q =
        ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s]) ↔
      ∀ᵐ x ∂μ, 0 < f x ↔ 0 < g x := by
  have hpos_full := integral_pos_of_integral_mul_pos_pair hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  constructor
  · intro heq
    have hsplit :=
      holderDeficit_eq_split_log_add_integral_variance hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
    have hpos_end :=
      integral_pos_set_pos_of_integral_mul_pos hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
    have hfp_le : ∫ x in {x | 0 < g x}, f x ^ p ∂μ ≤ ∫ x, f x ^ p ∂μ :=
      setIntegral_le_integral hfp_int
        (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf_nn x) p)
    have hgq_le : ∫ x in {x | 0 < f x}, g x ^ q ∂μ ≤ ∫ x, g x ^ q ∂μ :=
      setIntegral_le_integral hgq_int
        (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hg_nn x) q)
    have h1_nn : 0 ≤ (1 / p) * Real.log ((∫ x, f x ^ p ∂μ) /
        ∫ x in {x | 0 < g x}, f x ^ p ∂μ) := by
      refine mul_nonneg (one_div_nonneg.mpr hpq.pos.le) (Real.log_nonneg ?_)
      exact (one_le_div hpos_end.1).mpr hfp_le
    have h2_nn : 0 ≤ (1 / q) * Real.log ((∫ x, g x ^ q ∂μ) /
        ∫ x in {x | 0 < f x}, g x ^ q ∂μ) := by
      refine mul_nonneg (one_div_nonneg.mpr hpq.symm.pos.le) (Real.log_nonneg ?_)
      exact (one_le_div hpos_end.2).mpr hgq_le
    have hsum0 :
        (1 / p) * Real.log ((∫ x, f x ^ p ∂μ) / ∫ x in {x | 0 < g x}, f x ^ p ∂μ) +
          (1 / q) * Real.log ((∫ x, g x ^ q ∂μ) / ∫ x in {x | 0 < f x}, g x ^ q ∂μ) = 0 := by
      linarith
    have h1_zero :
        (1 / p) * Real.log ((∫ x, f x ^ p ∂μ) / ∫ x in {x | 0 < g x}, f x ^ p ∂μ) = 0 := by
      linarith
    have h2_zero :
        (1 / q) * Real.log ((∫ x, g x ^ q ∂μ) / ∫ x in {x | 0 < f x}, g x ^ q ∂μ) = 0 := by
      linarith
    have hlog1 : Real.log ((∫ x, f x ^ p ∂μ) / ∫ x in {x | 0 < g x}, f x ^ p ∂μ) = 0 :=
      (mul_eq_zero.mp h1_zero).resolve_left (one_div_ne_zero hpq.ne_zero)
    have hlog2 : Real.log ((∫ x, g x ^ q ∂μ) / ∫ x in {x | 0 < f x}, g x ^ q ∂μ) = 0 :=
      (mul_eq_zero.mp h2_zero).resolve_left (one_div_ne_zero hpq.symm.ne_zero)
    have hdiv1_pos : 0 < (∫ x, f x ^ p ∂μ) / ∫ x in {x | 0 < g x}, f x ^ p ∂μ :=
      div_pos hpos_full.1 hpos_end.1
    have hdiv2_pos : 0 < (∫ x, g x ^ q ∂μ) / ∫ x in {x | 0 < f x}, g x ^ q ∂μ :=
      div_pos hpos_full.2 hpos_end.2
    have hdiv1 : (∫ x, f x ^ p ∂μ) / ∫ x in {x | 0 < g x}, f x ^ p ∂μ = 1 :=
      ((Real.log_eq_zero.mp hlog1).resolve_left hdiv1_pos.ne').resolve_right (by linarith)
    have hdiv2 : (∫ x, g x ^ q ∂μ) / ∫ x in {x | 0 < f x}, g x ^ q ∂μ = 1 :=
      ((Real.log_eq_zero.mp hlog2).resolve_left hdiv2_pos.ne').resolve_right (by linarith)
    have hfp_eq : ∫ x in {x | 0 < g x}, f x ^ p ∂μ = ∫ x, f x ^ p ∂μ :=
      ((div_eq_one_iff_eq hpos_end.1.ne').mp hdiv1).symm
    have hgq_eq : ∫ x in {x | 0 < f x}, g x ^ q ∂μ = ∫ x, g x ^ q ∂μ :=
      ((div_eq_one_iff_eq hpos_end.2.ne').mp hdiv2).symm
    have hae1 := ae_of_setIntegral_pos_eq_integral (fun x ↦ Real.rpow_nonneg (hf_nn x) p)
      hfp_int (nullMeasurableSet_rpow_pos hpq.symm.pos hg_nn hgq_int) hfp_eq
    have hae2 := ae_of_setIntegral_pos_eq_integral (fun x ↦ Real.rpow_nonneg (hg_nn x) q)
      hgq_int (nullMeasurableSet_rpow_pos hpq.pos hf_nn hfp_int) hgq_eq
    filter_upwards [hae1, hae2] with x hx1 hx2
    constructor
    · intro hfx
      by_contra hgx
      have h0 : f x ^ p = 0 := hx1 hgx
      exact (Real.rpow_pos_of_pos hfx p).ne' h0
    · intro hgx
      by_contra hfx
      have h0 : g x ^ q = 0 := hx2 hfx
      exact (Real.rpow_pos_of_pos hgx q).ne' h0
  · intro hsupp
    exact holderDeficit_eq_integral_variance hpq hf_nn hg_nn hfp_int hgq_int hpos_full.1 hsupp

end Representation

/-! ### Sharpness and endpoint counterexamples -/

section Counterexamples

/-- Counterexample showing that without a.e. support compatibility (`0 < f x ↔ 0 < g x`), the
pure-variance identity can fail even when $f, g \ge 0$, $0 < \int f^2 < \infty$,
$0 < \int g^2 < \infty$, and $0 < \int f g$: take $p = q = 2$, $f = \mathbf{1}_{[0, 2]}$, and
$g = \mathbf{1}_{[0, 1]}$ on $(\mathbb{R}, \mathrm{volume})$. Then `holderDeficit = (1/2) log 2`,
while the variance integral vanishes identically. -/
theorem not_holderDeficit_eq_integral_variance_without_support :
    let μ : Measure ℝ := volume
    let f : ℝ → ℝ := Set.indicator (Set.Icc 0 2) (fun _ ↦ 1)
    let g : ℝ → ℝ := Set.indicator (Set.Icc 0 1) (fun _ ↦ 1)
    let p : ℝ := 2
    let q : ℝ := 2
    p.HolderConjugate q ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      Integrable (fun x ↦ f x ^ p) μ ∧ Integrable (fun x ↦ g x ^ q) μ ∧
      (0 < ∫ x, f x ^ p ∂μ) ∧ (0 < ∫ x, g x ^ q ∂μ) ∧ (0 < ∫ x, f x * g x ∂μ) ∧
      holderDeficit μ f g p q ≠
        ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] := by
  let μ : Measure ℝ := volume
  let f : ℝ → ℝ := Set.indicator (Set.Icc 0 2) (fun _ ↦ 1)
  let g : ℝ → ℝ := Set.indicator (Set.Icc 0 1) (fun _ ↦ 1)
  let p : ℝ := 2
  let q : ℝ := 2
  have hpq : p.HolderConjugate q := by norm_num [p, q, Real.holderConjugate_iff]
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hfp_eq : (fun x ↦ f x ^ p) = Set.indicator (Set.Icc 0 2) (fun _ ↦ 1) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 2 <;> simp [f, p, hx]
  have hgq_eq : (fun x ↦ g x ^ q) = Set.indicator (Set.Icc 0 1) (fun _ ↦ 1) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, q, hx]
  have hfg_eq : (fun x ↦ f x * g x) = Set.indicator (Set.Icc 0 1) (fun _ ↦ 1) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hx2 : x ∈ Set.Icc (0 : ℝ) 2 := ⟨hx.1, hx.2.trans (by norm_num)⟩
      simp [f, g, hx, hx2]
    · simp [g, hx]
  have hfp_int : Integrable (fun x ↦ f x ^ p) μ := by
    rw [hfp_eq]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne) |>.integrable_indicator measurableSet_Icc
  have hgq_int : Integrable (fun x ↦ g x ^ q) μ := by
    rw [hgq_eq]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne) |>.integrable_indicator measurableSet_Icc
  have hint_fp : ∫ x, f x ^ p ∂μ = 2 := by
    rw [hfp_eq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hint_gq : ∫ x, g x ^ q ∂μ = 1 := by
    rw [hgq_eq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hint_fg : ∫ x, f x * g x ∂μ = 1 := by
    rw [hfg_eq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hdef_ne : holderDeficit μ f g p q ≠ 0 := by
    rw [holderDeficit_eq_log_sub (by linarith) (by linarith) (by linarith), hint_fp, hint_gq,
      hint_fg, Real.log_one, mul_zero, add_zero, sub_zero]
    exact mul_ne_zero (by norm_num [p])
      (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
  have hvar_zero :
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] = 0 := by
    intro s hs
    have hfg_pos : 0 < ∫ x, f x * g x ∂μ := by linarith
    have hZ_pos : 0 < holderPartitionZ μ f g p q s :=
      holderPartitionZ_pos_of_integral_mul_pos hf_nn hg_nn hfp_int hgq_int hfg_pos
        (Set.Ioo_subset_Icc_self hs)
    have hf_meas : AEStronglyMeasurable f μ :=
      aestronglyMeasurable_const.indicator measurableSet_Icc
    have hg_meas : AEStronglyMeasurable g μ :=
      aestronglyMeasurable_const.indicator measurableSet_Icc
    have hsupp := holderInterpMeasure_support_ae hpq hf_meas hg_meas hf_nn hg_nn hs hZ_pos
    have hae_zero :
        holderLogRatio f g p q =ᵐ[holderInterpMeasure μ f g p q s] (0 : ℝ → ℝ) := by
      filter_upwards [hsupp] with x hx
      have hgx : x ∈ Set.Icc (0 : ℝ) 1 := by
        by_contra hnot
        have hg0 : g x = 0 := Set.indicator_of_notMem hnot _
        linarith [hx.2]
      have hfx : x ∈ Set.Icc (0 : ℝ) 2 := ⟨hgx.1, hgx.2.trans (by norm_num)⟩
      simp [holderLogRatio_apply, f, g, p, q, hfx, hgx]
    rw [variance_congr hae_zero, variance_zero]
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
  refine ⟨hpq, hf_nn, hg_nn, hfp_int, hgq_int, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · rw [hrhs_zero]
    exact hdef_ne

/-- Counterexample showing $\theta \mapsto \log Z(\theta)$ need not be differentiable at
$\theta = 0$ even when $f, g > 0$ everywhere on $\mathbb{R}$ and
$f^p, g^q \in L^1(\mathrm{volume})$: for $p = q = 2$, $f(x) = (1 + x^2)^{-1/2}$, and
$g(x) = (1 + x^2)^{-1/2} e^{-|x|/2}$, the densities are $F(x) = (1 + x^2)^{-1}$ and
$G(x) = (1 + x^2)^{-1} e^{-|x|}$, so
$Z'(\theta) = -\int_{\mathbb{R}} |x| (1 + x^2)^{-1} e^{-\theta |x|}\,dx \to -\infty$ as
$\theta \to 0^+$ and $\log Z$ cannot be right-differentiable at $\theta = 0$. -/
theorem not_differentiableWithinAt_log_holderPartitionZ_zero :
    let μ : Measure ℝ := volume
    let f : ℝ → ℝ := fun x ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))
    let g : ℝ → ℝ := fun x ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-|x| / 2)
    let p : ℝ := 2
    let q : ℝ := 2
    p.HolderConjugate q ∧
      (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧
      Integrable (fun x ↦ f x ^ p) μ ∧ Integrable (fun x ↦ g x ^ q) μ ∧
      ¬ DifferentiableWithinAt ℝ (fun θ ↦ Real.log (holderPartitionZ μ f g p q θ))
          (Set.Ici 0) 0 := by
  let μ : Measure ℝ := volume
  let f : ℝ → ℝ := fun x ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ))
  let g : ℝ → ℝ := fun x ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-|x| / 2)
  let p : ℝ := 2
  let q : ℝ := 2
  have hpq : p.HolderConjugate q := by norm_num [p, q, Real.holderConjugate_iff]
  have h1sq_pos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hf_pos : ∀ x, 0 < f x := fun x ↦ Real.rpow_pos_of_pos (h1sq_pos x) _
  have hg_pos : ∀ x, 0 < g x := fun x ↦ mul_pos (hf_pos x) (Real.exp_pos _)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ (hf_pos x).le
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ (hg_pos x).le
  have hfp_eq : (fun x ↦ f x ^ p) = fun x ↦ (1 + x ^ 2)⁻¹ := by
    ext x
    dsimp only [f, p]
    rw [← Real.rpow_mul (h1sq_pos x).le]
    have hexp : -(1 / 2 : ℝ) * 2 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hgq_eq : (fun x ↦ g x ^ q) = fun x ↦ (1 + x ^ 2)⁻¹ * Real.exp (-|x|) := by
    ext x
    dsimp only [g, q]
    rw [Real.mul_rpow (Real.rpow_nonneg (h1sq_pos x).le _) (Real.exp_pos _).le,
      ← Real.rpow_mul (h1sq_pos x).le, Real.rpow_two, ← Real.exp_nat_mul]
    have hexp : -(1 / 2 : ℝ) * 2 = -1 := by norm_num
    have hmul : (2 : ℕ) * (-|x| / 2) = -|x| := by push_cast; ring
    rw [hexp, Real.rpow_neg_one, hmul]
  have hfp_int : Integrable (fun x ↦ f x ^ p) μ := by
    rw [hfp_eq]
    exact integrable_inv_one_add_sq
  have hgq_int : Integrable (fun x ↦ g x ^ q) μ := by
    rw [hgq_eq]
    refine integrable_inv_one_add_sq.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact ((continuous_const.add (continuous_id.pow 2)).inv₀ fun y ↦ (h1sq_pos y).ne').mul
        (Real.continuous_exp.comp continuous_abs.neg) |>.aestronglyMeasurable
    · have hexp_le : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (h1sq_pos x).le) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (h1sq_pos x).le) hexp_le
  have hratio_eq : ∀ x, holderLogRatio f g p q x = -|x| := fun x ↦ by
    have hx_fp : f x ^ p = (1 + x ^ 2)⁻¹ := congrFun hfp_eq x
    have hx_gq : g x ^ q = (1 + x ^ 2)⁻¹ * Real.exp (-|x|) := congrFun hgq_eq x
    rw [holderLogRatio_apply, hx_fp, hx_gq,
      Real.log_mul (inv_ne_zero (h1sq_pos x).ne') (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  refine ⟨hpq, hf_pos, hg_pos, hfp_int, hgq_int, fun hdiff_0 ↦ ?_⟩
  let h : ℝ → ℝ := fun θ ↦ Real.log (holderPartitionZ μ f g p q θ)
  have hfg_pos : 0 < ∫ x, f x * g x ∂μ := by
    refine integral_mul_pos_of_ae_pos_iff hpq hf_nn hg_nn hfp_int hgq_int ?_
      (Filter.Eventually.of_forall fun x ↦ ⟨fun _ ↦ hg_pos x, fun _ ↦ hf_pos x⟩)
    rw [hfp_eq, integral_univ_inv_one_add_sq]
    exact Real.pi_pos
  have hconv_h : ConvexOn ℝ (Set.Icc 0 1) h :=
    convexOn_log_holderPartitionZ hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hf_cont : Continuous f :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const fun y ↦ Or.inl (h1sq_pos y).ne'
  have hf_meas : AEStronglyMeasurable f μ := hf_cont.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g μ :=
    (hf_cont.mul (Real.continuous_exp.comp (continuous_abs.neg.div_const 2))).aestronglyMeasurable
  let L : ℝ := derivWithin h (Set.Ici 0) 0
  have hslope_tend : Tendsto (slope h 0) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
    have ht : Tendsto (slope h 0) (nhdsWithin 0 (Set.Ici 0 \ {0})) (𝓝 L) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hdiff_0.hasDerivWithinAt
    refine ht.mono_left (nhdsWithin_mono 0 fun t ht_pos ↦ ?_)
    have ht_gt : 0 < t := ht_pos
    exact ⟨ht_gt.le, fun ht0 ↦ ht_gt.ne' ht0⟩
  have hZ_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < holderPartitionZ μ f g p q θ :=
    fun _ hθ ↦ holderPartitionZ_pos_of_integral_mul_pos hf_nn hg_nn hfp_int hgq_int hfg_pos hθ
  have hZ_le : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, holderPartitionZ μ f g p q θ ≤ Real.pi := by
    intro θ hθ
    have hZ0 : holderPartitionZ μ f g p q 0 = Real.pi := by
      rw [holderPartitionZ_zero, hfp_eq, integral_univ_inv_one_add_sq]
    rw [← hZ0, holderPartitionZ_zero, holderPartitionZ_apply]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x ↦ holderInterpDensity_nonneg (hf_nn x) (hg_nn x))
      hfp_int (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [holderInterpDensity_eq_mul_exp (hf_pos x) (hg_pos x), hratio_eq x]
    have hexp_le : Real.exp (θ * -|x|) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hθ.1.le (neg_nonpos.mpr (abs_nonneg x)))
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hf_nn x) p) hexp_le
  have hslope_le : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      slope h 0 θ ≤ ∫ x, (-|x|) ∂(holderInterpMeasure μ f g p q θ) := by
    intro θ hθ
    have hd : HasDerivAt h (∫ x, (-|x|) ∂(holderInterpMeasure μ f g p q θ)) θ := by
      have hd0 := hasDerivAt_log_holderPartitionZ hpq hf_nn hg_nn hfp_int hgq_int hθ
      refine hd0.congr_deriv ?_
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hratio_eq x)
    exact hconv_h.slope_le_of_hasDerivAt (left_mem_Icc.mpr zero_le_one) (Set.Ioo_subset_Icc_self hθ)
      hθ.1 hd
  let N : ℝ := Real.exp (2 * Real.pi * Real.exp 1 * (1 - L) + 1) + 1
  have hN_ge_one : 1 ≤ N := by
    have hexp : 0 < Real.exp (2 * Real.pi * Real.exp 1 * (1 - L) + 1) := Real.exp_pos _
    linarith
  have hN_pos : 0 < N := by linarith
  have hint_c : IntervalIntegrable (fun x : ℝ ↦ x / (1 + x ^ 2)) volume 1 N := by
    refine Continuous.intervalIntegrable ?_ 1 N
    exact continuous_id.div (continuous_const.add (continuous_id.pow 2))
      fun y ↦ (h1sq_pos y).ne'
  have hint_val : ∫ x in (1 : ℝ)..N, x / (1 + x ^ 2) = Real.log ((1 + N ^ 2) / 2) / 2 := by
    have hderiv_1add : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2) / 2)
        (x / (1 + x ^ 2)) x := by
      intro x
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_id x).pow 2).const_add (1 : ℝ)
      have hlog := hsq.log (h1sq_pos x).ne'
      refine (hlog.div_const 2).congr_deriv ?_
      field_simp [(h1sq_pos x).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_1add x) hint_c,
      ← sub_div, ← Real.log_div (h1sq_pos N).ne' (by norm_num : (1 + (1 : ℝ) ^ 2) ≠ 0)]
    norm_num
  have hlog_gt : 2 * Real.pi * Real.exp 1 * (1 - L) < Real.log ((1 + N ^ 2) / 2) := by
    have h1N2 : Real.exp (2 * Real.pi * Real.exp 1 * (1 - L) + 1) < (1 + N ^ 2) / 2 := by
      let u : ℝ := Real.exp (2 * Real.pi * Real.exp 1 * (1 - L) + 1)
      have hu : 0 < u := Real.exp_pos _
      have hN_eq : N = u + 1 := rfl
      rw [hN_eq]
      nlinarith
    have hmono := Real.log_lt_log (Real.exp_pos _) h1N2
    rw [Real.log_exp] at hmono
    linarith
  let c : ℝ := Real.exp (-1) / (2 * Real.pi) * Real.log ((1 + N ^ 2) / 2)
  have hc_gt : 1 - L < c := by
    have hc_eq : c = (Real.log ((1 + N ^ 2) / 2)) / (2 * Real.pi * Real.exp 1) := by
      dsimp only [c]
      rw [Real.exp_neg]
      field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
    rw [hc_eq, lt_div_iff₀ (by positivity)]
    linarith
  have hbound_near : ∀ θ ∈ Set.Ioo (0 : ℝ) (min (1 : ℝ) (1 / N)),
      slope h 0 θ ≤ -c := by
    intro θ hθ
    have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
    have hθ_N : θ < 1 / N := hθ.2.trans_le (min_le_right _ _)
    have _inst_prob := isProbabilityMeasure_holderInterpMeasure hf_nn hg_nn
      (hZ_pos θ (Set.Ioo_subset_Icc_self hθ_Ioo))
      (integrable_holderInterpDensity hf_nn hg_nn hfp_int hgq_int
        (Set.Ioo_subset_Icc_self hθ_Ioo))
    have hθ_int : Integrable (fun x ↦ holderInterpDensity f g p q θ x /
        holderPartitionZ μ f g p q θ * (-|x|)) μ := by
      have hint_mem : Integrable (holderLogRatio f g p q) (holderInterpMeasure μ f g p q θ) :=
        (memLp_holderLogRatio_holderInterpMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ_Ioo 1
          |>.integrable le_rfl)
      rw [integrable_holderInterpMeasure_iff hf_meas hg_meas hf_nn hg_nn] at hint_mem
      refine hint_mem.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [smul_eq_mul]
      rw [hratio_eq x]
    have hneg_int : Integrable (fun x ↦ holderInterpDensity f g p q θ x /
        holderPartitionZ μ f g p q θ * |x|) μ := by
      simpa [mul_neg] using hθ_int.neg
    have hint_eq : ∫ x, (-|x|) ∂(holderInterpMeasure μ f g p q θ) =
        -∫ x, holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ * |x| ∂μ := by
      rw [integral_holderInterpMeasure hf_meas hg_meas hf_nn hg_nn]
      simp_rw [smul_eq_mul, mul_neg, integral_neg]
    have hset_ge : (∫ x in Set.Icc (1 : ℝ) N,
        holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ * |x| ∂μ) ≤
        ∫ x, holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ * |x| ∂μ :=
      setIntegral_le_integral hneg_int (Filter.Eventually.of_forall fun x ↦ mul_nonneg
        (div_nonneg (holderInterpDensity_nonneg (hf_nn x) (hg_nn x))
          (hZ_pos θ (Set.Ioo_subset_Icc_self hθ_Ioo)).le)
        (abs_nonneg x))
    have hlow : (Real.exp (-1) / Real.pi) * (∫ x in (1 : ℝ)..N, x / (1 + x ^ 2)) ≤
        ∫ x in Set.Icc (1 : ℝ) N,
          holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ * |x| ∂μ := by
      rw [intervalIntegral.integral_of_le hN_ge_one, ← integral_Icc_eq_integral_Ioc,
        ← integral_const_mul]
      refine setIntegral_mono_on ?_ hneg_int.integrableOn measurableSet_Icc fun x hx ↦ ?_
      · have hint_on : IntegrableOn (fun x : ℝ ↦ x / (1 + x ^ 2)) (Set.Icc 1 N) volume := by
          rw [integrableOn_Icc_iff_integrableOn_Ioc]
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hN_ge_one).mp hint_c
        exact hint_on.const_mul (Real.exp (-1) / Real.pi)
      · have hx_pos : 0 < x := by linarith [hx.1]
        have hx_abs : |x| = x := abs_of_pos hx_pos
        have hθx_le : -1 ≤ θ * -|x| := by
          have hmul : θ * x ≤ 1 := by
            calc θ * x ≤ (1 / N) * N := mul_le_mul hθ_N.le hx.2 hx_pos.le (by positivity)
              _ = 1 := one_div_mul_cancel hN_pos.ne'
          rw [hx_abs]
          linarith
        have hexp_ge : Real.exp (-1) ≤ Real.exp (θ * -|x|) := Real.exp_le_exp.mpr hθx_le
        have hdens_ge : (1 + x ^ 2)⁻¹ * Real.exp (-1) ≤ holderInterpDensity f g p q θ x := by
          rw [holderInterpDensity_eq_mul_exp (hf_pos x) (hg_pos x), hratio_eq x,
            congrFun hfp_eq x]
          exact mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr (h1sq_pos x).le)
        have hZ_inv : 1 / Real.pi ≤ 1 / holderPartitionZ μ f g p q θ :=
          one_div_le_one_div_of_le (hZ_pos θ (Set.Ioo_subset_Icc_self hθ_Ioo)) (hZ_le θ hθ_Ioo)
        have hdiv_ge : (1 + x ^ 2)⁻¹ * Real.exp (-1) / Real.pi ≤
            holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ := by
          rw [div_eq_mul_one_div ((1 + x ^ 2)⁻¹ * Real.exp (-1)),
            div_eq_mul_one_div (holderInterpDensity f g p q θ x)]
          exact mul_le_mul hdens_ge hZ_inv (by positivity)
            (holderInterpDensity_nonneg (hf_nn x) (hg_nn x))
        have hmul_ge : ((1 + x ^ 2)⁻¹ * Real.exp (-1) / Real.pi) * x ≤
            (holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ) * |x| := by
          rw [hx_abs]
          exact mul_le_mul_of_nonneg_right hdiv_ge hx_pos.le
        refine le_trans (le_of_eq ?_) hmul_ge
        ring
    have hc_eq : c = (Real.exp (-1) / Real.pi) * ∫ x in (1 : ℝ)..N, x / (1 + x ^ 2) := by
      rw [hint_val]
      dsimp only [c]
      ring
    linarith [hslope_le θ hθ_Ioo, hint_eq, hset_ge, hlow, hc_eq]
  have hgt_ev : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0), L - 1 / 2 < slope h 0 θ :=
    hslope_tend.eventually (Ioi_mem_nhds (by linarith))
  have hmem_Ioo : Set.Ioo (0 : ℝ) (min (1 : ℝ) (1 / N)) ∈ nhdsWithin 0 (Set.Ioi 0) :=
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one (one_div_pos.mpr hN_pos))))
  have hboth : ∃ θ, θ ∈ Set.Ioo (0 : ℝ) (min (1 : ℝ) (1 / N)) ∧
      (L - 1 / 2 < slope h 0 θ ∧ slope h 0 θ ≤ -c) := by
    have hev : ∀ᶠ θ in nhdsWithin 0 (Set.Ioi 0),
        θ ∈ Set.Ioo (0 : ℝ) (min (1 : ℝ) (1 / N)) ∧
          L - 1 / 2 < slope h 0 θ ∧ slope h 0 θ ≤ -c := by
      filter_upwards [hmem_Ioo, hgt_ev] with θ hθ hgt
      exact ⟨hθ, hgt, hbound_near θ hθ⟩
    exact hev.exists
  obtain ⟨θ, _, hgt, hle⟩ := hboth
  linarith

/-- Counterexample showing that without $\int f g\,d\mu > 0$, the partition function $Z(\theta)$
can vanish identically on the open interval $(0, 1)$ even under all standing assumptions of
Theorem 3.1 ($1 < p, q < \infty$, $1/p + 1/q = 1$, $f, g \ge 0$, $0 < \int f^p < \infty$,
$0 < \int g^q < \infty$): take $p = q = 2$, $f = \mathbf{1}_{[0, 1)}$, and
$g = \mathbf{1}_{[1, 2)}$ on $(\mathbb{R}, \mathrm{volume})$. Then
$Z(0) = \int f^2 = 1 > 0$ and $Z(1) = \int g^2 = 1 > 0$, while $\int f g = 0$ and
$Z(\theta) = 0$ for every $\theta \in (0, 1)$, so real-valued $\log Z$ and the normalized
probability measure $\mu_\theta$ are undefined on $(0, 1)$. -/
theorem holderPartitionZ_eq_zero_Ioo_without_integral_mul_pos :
    let μ : Measure ℝ := volume
    let f : ℝ → ℝ := Set.indicator (Set.Ico 0 1) (fun _ ↦ 1)
    let g : ℝ → ℝ := Set.indicator (Set.Ico 1 2) (fun _ ↦ 1)
    let p : ℝ := 2
    let q : ℝ := 2
    p.HolderConjugate q ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      Integrable (fun x ↦ f x ^ p) μ ∧ Integrable (fun x ↦ g x ^ q) μ ∧
      (0 < ∫ x, f x ^ p ∂μ) ∧ (0 < ∫ x, g x ^ q ∂μ) ∧
      (∫ x, f x * g x ∂μ = 0) ∧
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1, holderPartitionZ μ f g p q θ = 0 := by
  let μ : Measure ℝ := volume
  let f : ℝ → ℝ := Set.indicator (Set.Ico 0 1) (fun _ ↦ 1)
  let g : ℝ → ℝ := Set.indicator (Set.Ico 1 2) (fun _ ↦ 1)
  let p : ℝ := 2
  let q : ℝ := 2
  have hpq : p.HolderConjugate q := by norm_num [p, q, Real.holderConjugate_iff]
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hfp_eq : (fun x ↦ f x ^ p) = Set.indicator (Set.Ico 0 1) (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · simp [f, p, hx]
    · simp [f, p, hx]
  have hgq_eq : (fun x ↦ g x ^ q) = Set.indicator (Set.Ico 1 2) (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ Set.Ico (1 : ℝ) 2
    · simp [g, q, hx]
    · simp [g, q, hx]
  have hfg_eq : (fun x ↦ f x * g x) = 0 := by
    ext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · have hx' : x ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ absurd (hx.2.trans_le h.1) (lt_irrefl x)
      simp [g, hx']
    · simp [f, hx]
  have hfp_int : Integrable (fun x ↦ f x ^ p) μ := by
    rw [hfp_eq]
    exact integrableOn_const (hs := measure_Ico_lt_top.ne) |>.integrable_indicator measurableSet_Ico
  have hgq_int : Integrable (fun x ↦ g x ^ q) μ := by
    rw [hgq_eq]
    exact integrableOn_const (hs := measure_Ico_lt_top.ne) |>.integrable_indicator measurableSet_Ico
  have hint_fp : ∫ x, f x ^ p ∂μ = 1 := by
    rw [hfp_eq, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le (by norm_num)]
    norm_num
  have hint_gq : ∫ x, g x ^ q ∂μ = 1 := by
    rw [hgq_eq, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le (by norm_num)]
    norm_num
  have hint_fg : ∫ x, f x * g x ∂μ = 0 := by simp [hfg_eq]
  refine ⟨hpq, hf_nn, hg_nn, hfp_int, hgq_int, ?_, ?_, hint_fg, fun θ hθ ↦ ?_⟩
  · linarith
  · linarith
  · have hθ_pos : 0 < θ := hθ.1
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
    have hdens_zero : holderInterpDensity f g p q θ = 0 := by
      ext x
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
      · have hx' : x ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ absurd (hx.2.trans_le h.1) (lt_irrefl x)
        simp [holderInterpDensity_apply, g, q, hx', hθ_pos.ne']
      · simp [holderInterpDensity_apply, f, p, hx, h1θ_pos.ne']
    rw [holderPartitionZ_apply, hdens_zero]
    simp

end Counterexamples

end Papers.arxiv_2607_23255

