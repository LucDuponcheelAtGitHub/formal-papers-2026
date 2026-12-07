module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2610_05804.Moments

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Sub-Critical Quasi-Stationary Moments and Stationary-Founder Limits

This module formalizes Section 5.1 and Appendix E of Conrad J. Burden, *Multi-type branching
diffusions with small
mutation rates* (`arXiv:2610.05804`), under standard Lean axioms.

## Main declarations

* `unperturbedQSDensity`, `unperturbedQSMeasure`, `isProbabilityMeasure_unperturbedQSMeasure`,
  `integral_unperturbedQSMeasure`, `integral_unperturbedQSMeasure_pow`,
  `integral_unperturbedQSMeasure_coord`, `integral_unperturbedQSMeasure_cross`:
  the unperturbed ($\theta \to 0$) sub-critical quasi-stationary boundary measure supported on the
  coordinate axes of $(\mathbb{R}_{>0})^d$ with exponential rate $2|\alpha|$ and stationary weights
  $\pi_i$, its probability-measure normalization, exact single-type moments
  $\pi_i m! / (2|\alpha|)^m$, asymptotic mean $\pi_i / (2|\alpha|)$, and vanishing cross moments.
* `qsSingleMomentAtTime`, `qsCrossMomentAtTime`, `qsSingleMomentLimit`, `qsCrossMomentLimit`,
  `qsSingleMomentLimit_eq_harmonic`, `qsSingleMomentLimit_one`,
  `qsSingleMomentLimit_neg_half`, `qsCrossMomentLimit_neg_half`:
  stationary-founder finite-time mixture moments and their exact
  sub-critical $t \to \infty$ limits.
* `isBigO_sum_oneAncestorXMoment_single_sub_qsSingleMomentAtTime`,
  `isBigO_sum_oneAncestorXMoment_cross_sub_qsCrossMomentAtTime`,
  `sum_oneAncestorXMoment_eq_zero_of_three_ne_zero`:
  first-order $\mathcal{O}(\theta^2)$ connection between the stationary mixture of
  `oneAncestorXBoundaryMoment` and `qsSingleMomentAtTime` / `qsCrossMomentAtTime`, together with
  exact vanishing of all multi-index moments supported on three or more distinct types.
* `tendsto_qsSingleMomentAtTime_atTop`, `tendsto_qsCrossMomentAtTime_atTop`,
  `qsCrossMomentLimit_pos`:
  repaired sub-critical ($t \to \infty$, $\alpha < 0$) quasi-stationary moment limit theorems
  and strict positivity of the first-order cross-moment limit.
* `appendixE_singleMoment_ne_paper_formula`, `appendixE_crossMoment_ne_paper_formula`,
  `appendixE_crossMoment_sign_ne_at_neg_half`:
  concrete counterexamples on `finTwoAsymmGenerator` with stationary distribution `(2/3, 1/3)`
  witnessing the printed Appendix E discrepancies.

## Source correspondence

`Multitype_branching_paper_ArXiv.tex`:
* Section 1 (line 132) & Section 5.1 (lines 575–580):
  `unperturbedQSDensity`, `unperturbedQSMeasure`, `isProbabilityMeasure_unperturbedQSMeasure`,
  `integral_unperturbedQSMeasure_pow`, `integral_unperturbedQSMeasure_coord`,
  `integral_unperturbedQSMeasure_cross`.
* Section 5.1 (Eq. (24), lines 590–595):
  `qsSingleMomentAtTime`, `qsCrossMomentAtTime`,
  `isBigO_sum_oneAncestorXMoment_single_sub_qsSingleMomentAtTime`,
  `isBigO_sum_oneAncestorXMoment_cross_sub_qsCrossMomentAtTime`,
  `sum_oneAncestorXMoment_eq_zero_of_three_ne_zero`.
* Appendix E (lines 1118–1144):
  `qsSingleMomentLimit`, `qsCrossMomentLimit`, `tendsto_qsSingleMomentAtTime_atTop`,
  `qsSingleMomentLimit_one`, `tendsto_qsCrossMomentAtTime_atTop`, `qsCrossMomentLimit_pos`,
  `qsSingleMomentLimit_neg_half`, `qsCrossMomentLimit_neg_half`.

## Formalization Notes

In `arXiv:2610.05804`, Appendix E (lines 1121–1143) contains two
algebraic discrepancies in the printed sub-critical ($t \to \infty$) quasi-stationary moment
formulas (together with minor typographical slips: $U_i(t)^n$ and $Q_{ij}$ in lines 1122/1125
instead of $U_i(t)^m$ and $Q_{ji}$, $H_m = \sum_{l=1}^m l^{-m}$ in line 1132 instead of
$\sum_{l=1}^m l^{-1}$, and $\alpha = \tfrac{1}{2}$ in line 1143 instead of
$\alpha = -\tfrac{1}{2}$):

1. **Single-type moment scaling (lines 1121–1130)**:
   Line 1121 drops the exponent $m$ on $\beta(t; -|\alpha|)^m$,
   producing prefactors $(2|\alpha|)^{-1}$ and $\theta / (4|\alpha|^2)$ in line 1130 instead of
   $(2|\alpha|)^{-m}$ and $\theta / (2|\alpha|)^{m+1}$. The two formulas agree when $m = 1$ or
   $2|\alpha| = 1$ (i.e. $\alpha = -1/2$), but disagree in general; see
   `appendixE_singleMoment_ne_paper_formula` for a witness on `finTwoAsymmGenerator` at
   $\alpha = -1$, $\theta = 1/10$, $i = 0$, $m = 2$ ($29/90$ versus $29/45$).
2. **Cross-moment scaling, missing $\theta$, sign flip, and redundant side condition
   (lines 1135–1140)**:
   Line 1135 replaces $\beta(t; -|\alpha|)^{n_i + n_j}$ by $\beta(t; -|\alpha|)^2$, and line 1140
   omits the mutation-rate scale $\theta$, replaces $(2|\alpha|)^{-(n_i + n_j + 1)}$ by
   $(8|\alpha|^3)^{-1}$, flips $(n_i + 2n_j + 1)$ to $(n_i - 2n_j - 1)$, and states an unneeded
   restriction $n_i \ne n_j$. Because of the sign flip, the printed expression becomes strictly
   negative for $(n_i, n_j) = (1, 2)$ even at $\alpha = -1/2$, $\theta = 1$, whereas the true
   limit `qsCrossMomentLimit` is strictly positive; see `appendixE_crossMoment_ne_paper_formula`
   and `appendixE_crossMoment_sign_ne_at_neg_half`.
-/

public section

namespace Papers.arxiv_2610_05804

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Nat Topology

/-! ## Section 1: Unperturbed Sub-Critical Quasi-Stationary Distribution -/

section UnperturbedQSDistribution

/-- One-dimensional exponential density $2|\alpha| e^{-2|\alpha| x}$ of the unperturbed
($\theta \to 0$) sub-critical quasi-stationary distribution. -/
noncomputable def unperturbedQSDensity (α x : ℝ) : ℝ :=
  2 * |α| * Real.exp (-2 * |α| * x)

/-- Definitional expansion of `unperturbedQSDensity`. -/
theorem unperturbedQSDensity_def (α : ℝ) :
    unperturbedQSDensity α = fun x ↦ 2 * |α| * Real.exp (-2 * |α| * x) := by rfl

/-- Pointwise evaluation of `unperturbedQSDensity`. -/
@[simp, grind =] theorem unperturbedQSDensity_apply (α x : ℝ) :
    unperturbedQSDensity α x = 2 * |α| * Real.exp (-2 * |α| * x) := by rfl

/-- Nonnegativity of `unperturbedQSDensity`. -/
theorem unperturbedQSDensity_nonneg (α x : ℝ) : 0 ≤ unperturbedQSDensity α x := by
  rw [unperturbedQSDensity_apply]
  positivity

private lemma measurable_unperturbedQSDensity (α : ℝ) : Measurable (unperturbedQSDensity α) := by
  rw [unperturbedQSDensity_def]
  fun_prop

/-- Integrability of $u^m \cdot 2|\alpha| e^{-2|\alpha| u}$ on $(0, \infty)$ for $\alpha < 0$. -/
theorem integrableOn_pow_mul_unperturbedQSDensity {α : ℝ} (hα : α < 0) (m : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ m * unperturbedQSDensity α u) (Set.Ioi 0) := by
  have hc : 0 < 2 * |α| := mul_pos zero_lt_two (abs_pos.mpr hα.ne)
  have h := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (m : ℝ) + 1)
    (by positivity) hc le_rfl).const_mul (2 * |α|)
  refine IntegrableOn.congr_fun h (fun u _ ↦ ?_) measurableSet_Ioi
  rw [unperturbedQSDensity_apply, add_sub_cancel_right, Real.rpow_natCast]
  ring_nf

/-- Exact raw moment of the one-dimensional unperturbed quasi-stationary density:
$\int_0^\infty u^m \cdot 2|\alpha| e^{-2|\alpha| u}\,\mathrm{d}u = m! / (2|\alpha|)^m$ for
$\alpha < 0$. -/
theorem integral_Ioi_pow_mul_unperturbedQSDensity {α : ℝ} (hα : α < 0) (m : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ m * unperturbedQSDensity α u = (m ! : ℝ) / (2 * |α|) ^ m := by
  have hc : 0 < 2 * |α| := mul_pos zero_lt_two (abs_pos.mpr hα.ne)
  have hgam := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (s := (m : ℝ) + 1) (c := 2 * |α|)
    (by positivity) hc
  rw [Real.Gamma_nat_eq_factorial] at hgam
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), u ^ m * unperturbedQSDensity α u =
      (2 * |α|) * ∫ u in Set.Ioi (0 : ℝ),
        u ^ (((m : ℝ) + 1) - 1) * Real.exp (-((2 * |α|) * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [unperturbedQSDensity_apply, add_sub_cancel_right, Real.rpow_natCast]
    ring_nf
  rw [hcongr, hgam, Real.rpow_neg hc.le, Real.rpow_add hc, Real.rpow_natCast, Real.rpow_one,
    mul_inv, div_eq_mul_inv]
  field_simp [hc.ne', abs_ne_zero.mpr hα.ne]

/-- Unit-mass normalization of `unperturbedQSDensity` on `(0, ∞)` for `α < 0`. -/
theorem integral_Ioi_unperturbedQSDensity {α : ℝ} (hα : α < 0) :
    ∫ u in Set.Ioi (0 : ℝ), unperturbedQSDensity α u = 1 := by
  simpa using integral_Ioi_pow_mul_unperturbedQSDensity hα 0

/-- Unperturbed ($\theta \to 0$) sub-critical quasi-stationary boundary measure on `Fin d → ℝ`,
supported on the coordinate axes with stationary weights `π i` and exponential rate `2 * |α|`. -/
noncomputable def unperturbedQSMeasure {d : ℕ} (α : ℝ) (π : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  ∑ i : Fin d, ENNReal.ofReal (π i) •
    ((coordAxisMeasure i).withDensity (fun x ↦ ENNReal.ofReal (unperturbedQSDensity α (x i))))

/-- Definitional expansion of `unperturbedQSMeasure`. -/
theorem unperturbedQSMeasure_def {d : ℕ} (α : ℝ) (π : Fin d → ℝ) :
    unperturbedQSMeasure α π =
      ∑ i : Fin d, ENNReal.ofReal (π i) •
        ((coordAxisMeasure i).withDensity
          (fun x ↦ ENNReal.ofReal (unperturbedQSDensity α (x i)))) := by rfl

private lemma continuous_piSingle_qs {d : ℕ} (i : Fin d) :
    Continuous (fun u : ℝ ↦ (Pi.single i u : Fin d → ℝ)) :=
  continuous_pi fun k ↦ by
    by_cases hki : k = i
    · subst hki; simpa using continuous_id'
    · simpa [Pi.single_eq_of_ne hki] using continuous_const

private lemma measurableEmbedding_piSingle_qs {d : ℕ} (i : Fin d) :
    MeasurableEmbedding (fun u : ℝ ↦ (Pi.single i u : Fin d → ℝ)) := by
  have hli : Function.LeftInverse (fun v : Fin d → ℝ ↦ v i) (fun u : ℝ ↦ Pi.single i u) :=
    fun u ↦ by simp
  exact (hli.isClosedEmbedding (continuous_apply i) (continuous_piSingle_qs i)).measurableEmbedding

private lemma measure_finset_sum_apply_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) :
    ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure_aux s ν fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_axis_withDensity_iff {d : ℕ} (α : ℝ) (i : Fin d) (g : (Fin d → ℝ) → ℝ) :
    Integrable g ((coordAxisMeasure i).withDensity
        (fun x ↦ ENNReal.ofReal (unperturbedQSDensity α (x i)))) ↔
      IntegrableOn (fun u : ℝ ↦ unperturbedQSDensity α u * g (Pi.single i u)) (Set.Ioi 0) := by
  have hmeas_f : Measurable (fun x : Fin d → ℝ ↦
      ENNReal.ofReal (unperturbedQSDensity α (x i))) :=
    ((measurable_unperturbedQSDensity α).comp (measurable_pi_apply i)).ennreal_ofReal
  have hlt : ∀ᵐ x ∂(coordAxisMeasure i),
      ENNReal.ofReal (unperturbedQSDensity α (x i)) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hmeas_f hlt, coordAxisMeasure_def,
    (measurableEmbedding_piSingle_qs i).integrable_map_iff]
  refine integrable_congr (Eventually.of_forall fun u ↦ ?_)
  simp only [Function.comp_apply, Pi.single_eq_same,
    ENNReal.toReal_ofReal (unperturbedQSDensity_nonneg α u)]
  ring

private lemma integral_axis_withDensity_eq {d : ℕ} (α : ℝ) (i : Fin d) (g : (Fin d → ℝ) → ℝ) :
    ∫ x, g x ∂((coordAxisMeasure i).withDensity
        (fun x ↦ ENNReal.ofReal (unperturbedQSDensity α (x i)))) =
      ∫ u in Set.Ioi (0 : ℝ), unperturbedQSDensity α u * g (Pi.single i u) := by
  have hmeas_f : Measurable (fun x : Fin d → ℝ ↦
      ENNReal.ofReal (unperturbedQSDensity α (x i))) :=
    ((measurable_unperturbedQSDensity α).comp (measurable_pi_apply i)).ennreal_ofReal
  have hlt : ∀ᵐ x ∂(coordAxisMeasure i),
      ENNReal.ofReal (unperturbedQSDensity α (x i)) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_f hlt, integral_coordAxisMeasure_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [Pi.single_eq_same, smul_eq_mul,
    ENNReal.toReal_ofReal (unperturbedQSDensity_nonneg α u)]

/-- For `α < 0` and any probability vector `π` on `Fin d`, `unperturbedQSMeasure α π` is a
probability measure on `Fin d → ℝ`. -/
theorem isProbabilityMeasure_unperturbedQSMeasure {d : ℕ} {α : ℝ} (hα : α < 0)
    {π : Fin d → ℝ} (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) :
    IsProbabilityMeasure (unperturbedQSMeasure α π) := by
  refine ⟨?_⟩
  rw [unperturbedQSMeasure_def, measure_finset_sum_apply_aux]
  have hcomp : ∀ i : Fin d,
      ((coordAxisMeasure i).withDensity
        (fun x ↦ ENNReal.ofReal (unperturbedQSDensity α (x i)))) Set.univ = 1 := fun i ↦ by
    have hmeas_fn : Measurable (fun x : Fin d → ℝ ↦
        ENNReal.ofReal (unperturbedQSDensity α (x i))) :=
      ((measurable_unperturbedQSDensity α).comp (measurable_pi_apply i)).ennreal_ofReal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, coordAxisMeasure_def,
      lintegral_map hmeas_fn (continuous_piSingle_qs i).measurable]
    simp only [Pi.single_eq_same]
    have hint : IntegrableOn (unperturbedQSDensity α) (Set.Ioi 0) := by
      simpa only [pow_zero, one_mul] using integrableOn_pow_mul_unperturbedQSDensity hα 0
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun u ↦ unperturbedQSDensity_nonneg α u),
      integral_Ioi_unperturbedQSDensity hα, ENNReal.ofReal_one]
  simp_rw [smul_apply, smul_eq_mul, hcomp, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hπ_nn i), hπ_sum, ENNReal.ofReal_one]

/-- Integration formula against `unperturbedQSMeasure α π` reducing to coordinate-axis integrals
over `(0, ∞)`. -/
theorem integral_unperturbedQSMeasure {d : ℕ} {α : ℝ} {π : Fin d → ℝ} (hπ_nn : ∀ i, 0 ≤ π i)
    {g : (Fin d → ℝ) → ℝ}
    (hg : ∀ i : Fin d,
      IntegrableOn (fun u : ℝ ↦ unperturbedQSDensity α u * g (Pi.single i u)) (Set.Ioi 0)) :
    ∫ x, g x ∂(unperturbedQSMeasure α π) =
      ∑ i : Fin d, π i * ∫ u in Set.Ioi (0 : ℝ), unperturbedQSDensity α u * g (Pi.single i u) := by
  have hint : ∀ i : Fin d,
      Integrable g (ENNReal.ofReal (π i) • ((coordAxisMeasure i).withDensity
        (fun x ↦ ENNReal.ofReal (unperturbedQSDensity α (x i))))) := fun i ↦
    ((integrable_axis_withDensity_iff α i g).mpr (hg i)).smul_measure ENNReal.ofReal_ne_top
  rw [unperturbedQSMeasure_def,
    integral_finset_sum_measure_aux Finset.univ _ (fun i _ ↦ hint i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hπ_nn i), smul_eq_mul,
    integral_axis_withDensity_eq]

/-- Exact single-type moments of the unperturbed sub-critical quasi-stationary distribution:
$\int x_i^m\,\mathrm{d}\mu_{\mathrm{QS}}^{(0)}(x) = \pi_i m! / (2|\alpha|)^m$ for $\alpha < 0$
and $m \ge 1$. -/
theorem integral_unperturbedQSMeasure_pow {d : ℕ} {α : ℝ} (hα : α < 0)
    {π : Fin d → ℝ} (hπ_nn : ∀ j, 0 ≤ π j) (i : Fin d) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x, (x i) ^ m ∂(unperturbedQSMeasure α π) = π i * (m ! : ℝ) / (2 * |α|) ^ m := by
  have hm0 : m ≠ 0 := by omega
  have hg : ∀ k : Fin d,
      IntegrableOn (fun u : ℝ ↦ unperturbedQSDensity α u * ((Pi.single k u : Fin d → ℝ) i) ^ m)
        (Set.Ioi 0) := fun k ↦ by
    by_cases hki : k = i
    · subst hki
      refine (integrableOn_pow_mul_unperturbedQSDensity hα m).congr_fun (fun u _ ↦ ?_)
        measurableSet_Ioi
      simp [mul_comm]
    · have hzero : (fun u : ℝ ↦
          unperturbedQSDensity α u * ((Pi.single k u : Fin d → ℝ) i) ^ m) = 0 := by
        ext u; simp [Pi.single_eq_of_ne (Ne.symm hki), zero_pow hm0]
      rw [hzero]; exact integrableOn_zero
  rw [integral_unperturbedQSMeasure hπ_nn hg,
    Finset.sum_eq_single i (fun k _ hki ↦ ?_) (by simp)]
  · have hcongr : ∫ u in Set.Ioi (0 : ℝ),
        unperturbedQSDensity α u * ((Pi.single i u : Fin d → ℝ) i) ^ m =
        ∫ u in Set.Ioi (0 : ℝ), u ^ m * unperturbedQSDensity α u :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [mul_comm]
    rw [hcongr, integral_Ioi_pow_mul_unperturbedQSDensity hα m, mul_div_assoc]
  · have hzero : ∀ u : ℝ,
        unperturbedQSDensity α u * ((Pi.single k u : Fin d → ℝ) i) ^ m = 0 := fun u ↦ by
      simp [Pi.single_eq_of_ne (Ne.symm hki), zero_pow hm0]
    simp_rw [hzero]
    simp

/-- Asymptotic mean of the unperturbed sub-critical quasi-stationary distribution:
$\int x_i\,\mathrm{d}\mu_{\mathrm{QS}}^{(0)}(x) = \pi_i / (2|\alpha|)$. -/
theorem integral_unperturbedQSMeasure_coord {d : ℕ} {α : ℝ} (hα : α < 0)
    {π : Fin d → ℝ} (hπ_nn : ∀ j, 0 ≤ π j) (i : Fin d) :
    ∫ x, x i ∂(unperturbedQSMeasure α π) = π i / (2 * |α|) := by
  simpa using integral_unperturbedQSMeasure_pow hα hπ_nn i le_rfl

/-- Exact vanishing of cross moments of `unperturbedQSMeasure α π` for `i ≠ j` and `m, n ≥ 1`. -/
theorem integral_unperturbedQSMeasure_cross {d : ℕ} (α : ℝ) (π : Fin d → ℝ)
    {i j : Fin d} (hij : i ≠ j) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x, (x i) ^ m * (x j) ^ n ∂(unperturbedQSMeasure α π) = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hzero_on : ∀ k : Fin d, ∀ u : ℝ,
      ((Pi.single k u : Fin d → ℝ) i) ^ m * ((Pi.single k u : Fin d → ℝ) j) ^ n = 0 := fun k u ↦ by
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij.symm, zero_pow hn0]
    · simp [Pi.single_eq_of_ne (Ne.symm hki), zero_pow hm0]
  have hint_k : ∀ k : Fin d,
      Integrable (fun x : Fin d → ℝ ↦ (x i) ^ m * (x j) ^ n)
        (ENNReal.ofReal (π k) • ((coordAxisMeasure k).withDensity
          (fun x ↦ ENNReal.ofReal (unperturbedQSDensity α (x k))))) := fun k ↦ by
    refine ((integrable_axis_withDensity_iff α k _).mpr ?_).smul_measure ENNReal.ofReal_ne_top
    have hz : (fun u : ℝ ↦ unperturbedQSDensity α u *
        (((Pi.single k u : Fin d → ℝ) i) ^ m * ((Pi.single k u : Fin d → ℝ) j) ^ n)) = 0 := by
      ext u; simp [hzero_on k u]
    rw [hz]; exact integrableOn_zero
  rw [unperturbedQSMeasure_def,
    integral_finset_sum_measure_aux Finset.univ _ (fun k _ ↦ hint_k k)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_smul_measure, integral_axis_withDensity_eq]
  simp_rw [hzero_on k]
  simp

end UnperturbedQSDistribution

/-! ## Section 2: Stationary-Founder Mixture Formulas and First-Order Asymptotics -/

section StationaryMixture

/-- Finite-time stationary-founder mixture for the single-type $m$-th moment
$\beta(t)^m \sum_{k=1}^d \pi_k \mathbb{E}[U_i(t)^m \mid \mathcal{E}_k]$. -/
noncomputable def qsSingleMomentAtTime {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i : Fin d) (m : ℕ) : ℝ :=
  (fellerBeta α t) ^ m *
    (π i * momentUii α t θ (Q i i) m +
      ∑ j ∈ Finset.univ.erase i, π j * momentUij α t θ (Q j i) m)

/-- Definitional expansion of `qsSingleMomentAtTime`. -/
theorem qsSingleMomentAtTime_def {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i : Fin d) (m : ℕ) :
    qsSingleMomentAtTime α t θ Q π i m =
      (fellerBeta α t) ^ m *
        (π i * momentUii α t θ (Q i i) m +
          ∑ j ∈ Finset.univ.erase i, π j * momentUij α t θ (Q j i) m) := by rfl

/-- Finite-time stationary-founder mixture for the two-type cross moment
$\beta(t)^{n_i + n_j} (\pi_i \mathbb{E}[U_i(t)^{n_i} U_j(t)^{n_j} \mid \mathcal{E}_i] +
\pi_j \mathbb{E}[U_i(t)^{n_i} U_j(t)^{n_j} \mid \mathcal{E}_j])$. -/
noncomputable def qsCrossMomentAtTime {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i j : Fin d) (ni nj : ℕ) : ℝ :=
  (fellerBeta α t) ^ (ni + nj) *
    (π i * momentUiij α t θ (Q i j) ni nj + π j * momentUiij α t θ (Q j i) nj ni)

/-- Definitional expansion of `qsCrossMomentAtTime`. -/
theorem qsCrossMomentAtTime_def {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i j : Fin d) (ni nj : ℕ) :
    qsCrossMomentAtTime α t θ Q π i j ni nj =
      (fellerBeta α t) ^ (ni + nj) *
        (π i * momentUiij α t θ (Q i j) ni nj + π j * momentUiij α t θ (Q j i) nj ni) := by rfl

/-- Exact sub-critical ($t \to \infty$, $\alpha < 0$) first-order quasi-stationary single-type
moment limit. -/
noncomputable def qsSingleMomentLimit {d : ℕ} (α θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i : Fin d) (m : ℕ) : ℝ :=
  π i * (m ! : ℝ) / (2 * |α|) ^ m +
    θ * π i * Q i i * ((m - 1)! : ℝ) / (2 * |α|) ^ (m + 1) *
      ((m : ℝ) ^ 2 - (m : ℝ) - 1 + (m : ℝ) * ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / (l : ℝ))

/-- Definitional expansion of `qsSingleMomentLimit`. -/
theorem qsSingleMomentLimit_def {d : ℕ} (α θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i : Fin d) (m : ℕ) :
    qsSingleMomentLimit α θ Q π i m =
      π i * (m ! : ℝ) / (2 * |α|) ^ m +
        θ * π i * Q i i * ((m - 1)! : ℝ) / (2 * |α|) ^ (m + 1) *
          ((m : ℝ) ^ 2 - (m : ℝ) - 1 + (m : ℝ) * ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / (l : ℝ)) := by rfl

/-- Exact sub-critical ($t \to \infty$, $\alpha < 0$) first-order quasi-stationary two-type
cross-moment limit. -/
noncomputable def qsCrossMomentLimit {d : ℕ} (α θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i j : Fin d) (ni nj : ℕ) : ℝ :=
  (θ / (2 * |α|) ^ (ni + nj + 1)) *
    (π i * Q i j * (((nj - 1)! : ℝ) * (ni ! : ℝ) / ((nj : ℝ) + 1)) *
        ((ni : ℝ) + 2 * (nj : ℝ) + 1) +
      π j * Q j i * (((ni - 1)! : ℝ) * (nj ! : ℝ) / ((ni : ℝ) + 1)) *
        ((nj : ℝ) + 2 * (ni : ℝ) + 1))

/-- Definitional expansion of `qsCrossMomentLimit`. -/
theorem qsCrossMomentLimit_def {d : ℕ} (α θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i j : Fin d) (ni nj : ℕ) :
    qsCrossMomentLimit α θ Q π i j ni nj =
      (θ / (2 * |α|) ^ (ni + nj + 1)) *
        (π i * Q i j * (((nj - 1)! : ℝ) * (ni ! : ℝ) / ((nj : ℝ) + 1)) *
            ((ni : ℝ) + 2 * (nj : ℝ) + 1) +
          π j * Q j i * (((ni - 1)! : ℝ) * (nj ! : ℝ) / ((ni : ℝ) + 1)) *
            ((nj : ℝ) + 2 * (ni : ℝ) + 1)) := by rfl

/-- Bridge expressing the harmonic sum in `qsSingleMomentLimit` via Mathlib's `harmonic m`. -/
theorem qsSingleMomentLimit_eq_harmonic {d : ℕ} (α θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i : Fin d) (m : ℕ) :
    qsSingleMomentLimit α θ Q π i m =
      π i * (m ! : ℝ) / (2 * |α|) ^ m +
        θ * π i * Q i i * ((m - 1)! : ℝ) / (2 * |α|) ^ (m + 1) *
          ((m : ℝ) ^ 2 - (m : ℝ) - 1 + (m : ℝ) * (harmonic m : ℝ)) := by
  have hharm : (harmonic m : ℝ) = ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / (l : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact Finset.sum_congr rfl fun l _ ↦ by rw [one_div]
  rw [qsSingleMomentLimit_def, hharm]

private lemma isBigO_finset_sum {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : α → ℝ} (hf : ∀ j ∈ s, f j =O[l] g) :
    (fun x ↦ ∑ j ∈ s, f j x) =O[l] g := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isBigO_zero g l
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- First-order $\mathcal{O}(\theta^2)$ connection between the stationary-founder mixture of
single-ancestor single-type moments and `qsSingleMomentAtTime`. -/
theorem isBigO_sum_oneAncestorXMoment_single_sub_qsSingleMomentAtTime {d : ℕ} {α t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator)
    {lam : Fin d → Fin d → ℝ → ℝ} (hlam : ∀ k, IsUniformPosBounded lam k) (π : Fin d → ℝ)
    (i : Fin d) {m : ℕ} (hm : 1 ≤ m) :
    (fun θ : ℝ ↦
        (∑ k : Fin d, π k * oneAncestorXBoundaryMoment α t θ Q lam k (Pi.single i m)) -
          qsSingleMomentAtTime α t θ Q π i m) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have hself :=
    (isBigO_oneAncestorXMoment_self hα ht hQ (hlam i) hm).const_mul_left (π i)
  have hother : (fun θ : ℝ ↦ ∑ j ∈ Finset.univ.erase i,
      π j * (oneAncestorXBoundaryMoment α t θ Q lam j (Pi.single i m) -
        (fellerBeta α t) ^ m * momentUij α t θ (Q j i) m)) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) :=
    isBigO_finset_sum (Finset.univ.erase i) fun j hj ↦
      (isBigO_oneAncestorXMoment_other hα ht Q (Finset.ne_of_mem_erase hj).symm
        (hlam j) hm).const_mul_left (π j)
  refine (hself.add hother).congr' (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
  dsimp only [Pi.add_apply]
  rw [qsSingleMomentAtTime_def,
    ← Finset.add_sum_erase Finset.univ
      (fun k ↦ π k * oneAncestorXBoundaryMoment α t θ Q lam k (Pi.single i m)) (Finset.mem_univ i),
    mul_add, Finset.mul_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hswap :
      (∑ j ∈ Finset.univ.erase i, π j * ((fellerBeta α t) ^ m * momentUij α t θ (Q j i) m)) =
      ∑ j ∈ Finset.univ.erase i, (fellerBeta α t) ^ m * (π j * momentUij α t θ (Q j i) m) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap]
  ring

/-- First-order $\mathcal{O}(\theta^2)$ connection between the stationary-founder mixture of
single-ancestor cross moments and `qsCrossMomentAtTime`. All ancestral types `k ∉ {i, j}` vanish
identically. -/
theorem isBigO_sum_oneAncestorXMoment_cross_sub_qsCrossMomentAtTime {d : ℕ} {α t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (Q : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → Fin d → ℝ → ℝ} (hlam : ∀ k, IsUniformPosBounded lam k) (π : Fin d → ℝ)
    {i j : Fin d} (hij : i ≠ j) {ni nj : ℕ} (hni : 1 ≤ ni) (hnj : 1 ≤ nj) :
    (fun θ : ℝ ↦
        (∑ k : Fin d,
            π k * oneAncestorXBoundaryMoment α t θ Q lam k (Pi.single i ni + Pi.single j nj)) -
          qsCrossMomentAtTime α t θ Q π i j ni nj) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have hni0 : ni ≠ 0 := by omega
  have hnj0 : nj ≠ 0 := by omega
  have h1 :=
    (isBigO_oneAncestorXMoment_cross hα ht Q hij.symm (hlam i) hni hnj).const_mul_left (π i)
  have h2 :=
    (isBigO_oneAncestorXMoment_cross hα ht Q hij (hlam j) hnj hni).const_mul_left (π j)
  refine (h1.add h2).congr' (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
  dsimp only [Pi.add_apply]
  have hsum_pair :
      (∑ k : Fin d,
          π k * oneAncestorXBoundaryMoment α t θ Q lam k (Pi.single i ni + Pi.single j nj)) =
        π i * oneAncestorXBoundaryMoment α t θ Q lam i (Pi.single i ni + Pi.single j nj) +
          π j * oneAncestorXBoundaryMoment α t θ Q lam j (Pi.single i ni + Pi.single j nj) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin d))) (fun k _ hk ↦ ?_),
      Finset.sum_pair hij]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hzero : oneAncestorXBoundaryMoment α t θ Q lam k (Pi.single i ni + Pi.single j nj) = 0 :=
      oneAncestorXBoundaryMoment_eq_zero_of_two_off_diag α ht θ Q lam k _
        ⟨i, j, Ne.symm hk.1, Ne.symm hk.2, hij, by simp [hni0], by simp [hnj0]⟩
    rw [hzero, mul_zero]
  have hcomm : (Pi.single j nj + Pi.single i ni : Fin d → ℕ) = Pi.single i ni + Pi.single j nj :=
    add_comm _ _
  rw [hsum_pair, qsCrossMomentAtTime_def, hcomm, add_comm nj ni]
  ring

/-- Exact vanishing of the stationary-founder mixture of `oneAncestorXBoundaryMoment` whenever the
multi-index `n` is nonzero on three pairwise distinct types. -/
theorem sum_oneAncestorXMoment_eq_zero_of_three_ne_zero {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    (θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (π : Fin d → ℝ)
    (n : Fin d → ℕ)
    (h : ∃ k₁ k₂ k₃ : Fin d, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧
      n k₁ ≠ 0 ∧ n k₂ ≠ 0 ∧ n k₃ ≠ 0) :
    (∑ k : Fin d, π k * oneAncestorXBoundaryMoment α t θ Q lam k n) = 0 := by
  obtain ⟨k₁, k₂, k₃, h12, h13, h23, hn1, hn2, hn3⟩ := h
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hmom : oneAncestorXBoundaryMoment α t θ Q lam k n = 0 := by
    by_cases hk1 : k₁ = k
    · exact oneAncestorXBoundaryMoment_eq_zero_of_two_off_diag α ht θ Q lam k n
        ⟨k₂, k₃, hk1 ▸ h12.symm, hk1 ▸ h13.symm, h23, hn2, hn3⟩
    · by_cases hk2 : k₂ = k
      · exact oneAncestorXBoundaryMoment_eq_zero_of_two_off_diag α ht θ Q lam k n
          ⟨k₁, k₃, hk1, hk2 ▸ h23.symm, h13, hn1, hn3⟩
      · exact oneAncestorXBoundaryMoment_eq_zero_of_two_off_diag α ht θ Q lam k n
          ⟨k₁, k₂, hk1, hk2, h12, hn1, hn2⟩
  rw [hmom, mul_zero]

end StationaryMixture

/-! ## Section 3: Repaired Sub-Critical Quasi-Stationary Moment Limit Theorems -/

section SubCriticalLimits

private lemma tendsto_finset_sum_aux {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (c j))) :
    Tendsto (fun x ↦ ∑ j ∈ s, f j x) l (𝓝 (∑ j ∈ s, c j)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_exp_mul_atTop_of_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (α * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hα)

private lemma tendsto_mul_exp_mul_atTop_of_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fun t : ℝ ↦ α * t * Real.exp (α * t)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (-α) (neg_pos.mpr hα)).const_mul α
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  rw [Real.rpow_one, neg_neg]
  ring

private lemma tendsto_harmonic_poly_atTop_of_neg {α : ℝ} (hα : α < 0) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ ∑ l ∈ Finset.Icc 1 n, (1 - Real.exp (α * t)) ^ l / (l : ℝ))
      atTop (𝓝 (∑ l ∈ Finset.Icc 1 n, (1 : ℝ) / (l : ℝ))) := by
  have hu : Tendsto (fun t : ℝ ↦ 1 - Real.exp (α * t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_exp_mul_atTop_of_neg hα)
  refine tendsto_finset_sum_aux (Finset.Icc 1 n) fun l _ ↦ ?_
  simpa using (hu.pow l).div_const (l : ℝ)

private lemma singleMoment_bracket_eq {α t : ℝ} (hu_ne : 1 - Real.exp (α * t) ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ((1 - (m : ℝ) * Real.exp (α * t)) / (1 - Real.exp (α * t)) * (α * t) -
        (m : ℝ) + 1) -
      (Real.exp (α * t) - 1) *
        (1 - (m : ℝ) / (1 - Real.exp (α * t)) ^ m *
          (α * t + ∑ l ∈ Finset.Icc 1 m, (1 - Real.exp (α * t)) ^ l / (l : ℝ))) =
    -((m : ℝ) * ((m : ℝ) - 1) / (1 - Real.exp (α * t))) * (α * t * Real.exp (α * t)) -
      ((m : ℝ) * (∑ k ∈ Finset.range (m - 1), (1 - Real.exp (α * t)) ^ k) /
        (1 - Real.exp (α * t)) ^ (m - 1)) * (α * t * Real.exp (α * t)) +
      (m : ℝ) * (-(m : ℝ) + 1) + (1 - Real.exp (α * t)) -
      (m : ℝ) / (1 - Real.exp (α * t)) ^ (m - 1) *
        ∑ l ∈ Finset.Icc 1 m, (1 - Real.exp (α * t)) ^ l / (l : ℝ) := by
  have hpow_m : (1 - Real.exp (α * t)) ^ m =
      (1 - Real.exp (α * t)) * (1 - Real.exp (α * t)) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hpow_pred_ne : (1 - Real.exp (α * t)) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hu_ne
  have hgeom : (∑ k ∈ Finset.range (m - 1), (1 - Real.exp (α * t)) ^ k) * Real.exp (α * t) =
      1 - (1 - Real.exp (α * t)) ^ (m - 1) := by
    have hgm := geom_sum_mul (1 - Real.exp (α * t)) (m - 1)
    linarith
  have hS : (∑ k ∈ Finset.range (m - 1), (1 - Real.exp (α * t)) ^ k) =
      (1 - (1 - Real.exp (α * t)) ^ (m - 1)) / Real.exp (α * t) :=
    eq_div_of_mul_eq (Real.exp_pos _).ne' hgeom
  have hcancel :
      (m : ℝ) * ((1 - (m : ℝ) * Real.exp (α * t)) / (1 - Real.exp (α * t)) * (α * t)) -
        (m : ℝ) / (1 - Real.exp (α * t)) ^ (m - 1) * (α * t) =
      -((m : ℝ) * ((m : ℝ) - 1) / (1 - Real.exp (α * t))) * (α * t * Real.exp (α * t)) -
        ((m : ℝ) * (∑ k ∈ Finset.range (m - 1), (1 - Real.exp (α * t)) ^ k) /
          (1 - Real.exp (α * t)) ^ (m - 1)) * (α * t * Real.exp (α * t)) := by
    rw [hS]
    field_simp [hu_ne, hpow_pred_ne, (Real.exp_pos (α * t)).ne']
    ring
  have hsplit :
      -(Real.exp (α * t) - 1) *
          (1 - (m : ℝ) / (1 - Real.exp (α * t)) ^ m *
            (α * t + ∑ l ∈ Finset.Icc 1 m, (1 - Real.exp (α * t)) ^ l / (l : ℝ))) =
        (1 - Real.exp (α * t)) - (m : ℝ) / (1 - Real.exp (α * t)) ^ (m - 1) * (α * t) -
          (m : ℝ) / (1 - Real.exp (α * t)) ^ (m - 1) *
            ∑ l ∈ Finset.Icc 1 m, (1 - Real.exp (α * t)) ^ l / (l : ℝ) := by
    rw [hpow_m]
    field_simp [hu_ne, hpow_pred_ne]
    ring
  linarith [hcancel, hsplit]

/-- Repaired sub-critical ($t \to \infty$, $\alpha < 0$) single-type quasi-stationary moment limit
theorem: the linearly growing $\alpha t$ terms from the ancestral self-type and mutant-type
contributions cancel identically under the left-stationary balance
$\sum_{j \ne i} \pi_j Q_{ji} = -\pi_i Q_{ii}$, leaving `qsSingleMomentLimit α θ Q π i m`. -/
theorem tendsto_qsSingleMomentAtTime_atTop {d : ℕ} {α : ℝ} (hα : α < 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} {π : Fin d → ℝ} (hπ : IsLeftStationaryDist Q π)
    (i : Fin d) {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    Tendsto (fun t ↦ qsSingleMomentAtTime α t θ Q π i m) atTop
      (𝓝 (qsSingleMomentLimit α θ Q π i m)) := by
  have hm0 : m ≠ 0 := by omega
  have hfac : (m ! : ℝ) = (m : ℝ) * ((m - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hm0).symm
  have hbal : (∑ j ∈ Finset.univ.erase i, π j * Q j i) = -π i * Q i i :=
    hπ.sum_erase_mul_eq_neg_mul_diag i
  have he0 := tendsto_exp_mul_atTop_of_neg hα
  have hu1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (α * t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub he0
  have hte0 := tendsto_mul_exp_mul_atTop_of_neg hα
  have hgeom_lim :
      Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.range (m - 1), (1 - Real.exp (α * t)) ^ k)
        atTop (𝓝 (∑ _k ∈ Finset.range (m - 1), (1 : ℝ))) :=
    tendsto_finset_sum_aux (Finset.range (m - 1)) fun k _ ↦ by simpa using hu1.pow k
  have hterm1 :
      Tendsto (fun t : ℝ ↦ -((m : ℝ) * ((m : ℝ) - 1) / (1 - Real.exp (α * t))) *
        (α * t * Real.exp (α * t))) atTop (𝓝 0) := by
    have hq := ((tendsto_const_nhds (x := (m : ℝ) * ((m : ℝ) - 1))).div hu1 one_ne_zero).neg
    simpa using hq.mul hte0
  have hterm2 :
      Tendsto (fun t : ℝ ↦
        -((m : ℝ) * (∑ k ∈ Finset.range (m - 1), (1 - Real.exp (α * t)) ^ k) /
          (1 - Real.exp (α * t)) ^ (m - 1)) * (α * t * Real.exp (α * t))) atTop (𝓝 0) := by
    have hq := ((hgeom_lim.const_mul (m : ℝ)).div (by simpa using hu1.pow (m - 1)) one_ne_zero).neg
    simpa using hq.mul hte0
  have hharm :
      Tendsto (fun t : ℝ ↦
        (m : ℝ) / (1 - Real.exp (α * t)) ^ (m - 1) *
          ∑ l ∈ Finset.Icc 1 m, (1 - Real.exp (α * t)) ^ l / (l : ℝ))
        atTop (𝓝 ((m : ℝ) * ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / (l : ℝ))) := by
    have hq : Tendsto (fun t : ℝ ↦ (m : ℝ) / (1 - Real.exp (α * t)) ^ (m - 1)) atTop
        (𝓝 (m : ℝ)) := by
      have hinv : Tendsto (fun t : ℝ ↦ ((1 - Real.exp (α * t)) ^ (m - 1))⁻¹) atTop (𝓝 1) := by
        simpa using (hu1.pow (m - 1)).inv₀ (by norm_num)
      simpa only [div_eq_mul_inv, mul_one] using hinv.const_mul (m : ℝ)
    exact hq.mul (tendsto_harmonic_poly_atTop_of_neg hα m)
  let B : ℝ → ℝ := fun t ↦
    -((m : ℝ) * ((m : ℝ) - 1) / (1 - Real.exp (α * t))) * (α * t * Real.exp (α * t)) -
      ((m : ℝ) * (∑ k ∈ Finset.range (m - 1), (1 - Real.exp (α * t)) ^ k) /
        (1 - Real.exp (α * t)) ^ (m - 1)) * (α * t * Real.exp (α * t)) +
      (m : ℝ) * (-(m : ℝ) + 1) + (1 - Real.exp (α * t)) -
      (m : ℝ) / (1 - Real.exp (α * t)) ^ (m - 1) *
        ∑ l ∈ Finset.Icc 1 m, (1 - Real.exp (α * t)) ^ l / (l : ℝ)
  have hbracket : Tendsto B atTop
      (𝓝 (-((m : ℝ) ^ 2 - (m : ℝ) - 1 + (m : ℝ) * ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / (l : ℝ)))) := by
    have hcomb := (((hterm1.add hterm2).add
      (tendsto_const_nhds (x := (m : ℝ) * (-(m : ℝ) + 1)))).add hu1).sub hharm
    refine (hcomb.congr' (Eventually.of_forall fun t ↦ by dsimp only [B]; ring)).trans (le_of_eq ?_)
    congr 1; ring
  have hfull := ((tendsto_fellerBeta_atTop_of_neg hα).pow m).mul
    (tendsto_const_nhds (x := π i * (m ! : ℝ)) |>.add
      (hbracket.const_mul ((θ / (2 * α)) * π i * Q i i * ((m - 1)! : ℝ))))
  have hlim_eq :
      (1 / (2 * |α|)) ^ m *
        (π i * (m ! : ℝ) + (θ / (2 * α)) * π i * Q i i * ((m - 1)! : ℝ) *
          (-((m : ℝ) ^ 2 - (m : ℝ) - 1 +
            (m : ℝ) * ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / (l : ℝ)))) =
        qsSingleMomentLimit α θ Q π i m := by
    rw [qsSingleMomentLimit_def, one_div_pow, abs_of_neg hα, pow_succ]
    have h2a : 2 * -α ≠ 0 := by linarith
    field_simp [hα.ne, h2a, pow_ne_zero m h2a]
    ring
  rw [hlim_eq] at hfull
  refine hfull.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
  have hu_ne : 1 - Real.exp (α * t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hα ht))).ne'
  have hsum_Uij :
      (∑ j ∈ Finset.univ.erase i, π j * momentUij α t θ (Q j i) m) =
        (-π i * Q i i) *
          ((θ / (2 * α)) * (Real.exp (α * t) - 1) * ((m - 1)! : ℝ) *
            (1 - (m : ℝ) / (1 - Real.exp (α * t)) ^ m *
              (α * t + ∑ l ∈ Finset.Icc 1 m, (1 - Real.exp (α * t)) ^ l / (l : ℝ)))) := by
    have hlin : ∀ j ∈ Finset.univ.erase i,
        π j * momentUij α t θ (Q j i) m =
          (π j * Q j i) *
            ((θ / (2 * α)) * (Real.exp (α * t) - 1) * ((m - 1)! : ℝ) *
              (1 - (m : ℝ) / (1 - Real.exp (α * t)) ^ m *
                (α * t + ∑ l ∈ Finset.Icc 1 m, (1 - Real.exp (α * t)) ^ l / (l : ℝ)))) := by
      intro j _; rw [momentUij_def]; ring
    rw [Finset.sum_congr rfl hlin, ← Finset.sum_mul, hbal]
  rw [qsSingleMomentAtTime_def, hsum_Uij, momentUii_def]
  congr 1
  have hB := singleMoment_bracket_eq hu_ne hm
  change π i * (m ! : ℝ) + (θ / (2 * α)) * π i * Q i i * ((m - 1)! : ℝ) * B t = _
  dsimp only [B]
  rw [← hB, hfac]
  ring

/-- At `m = 1`, the first-order $\theta$ correction to `qsSingleMomentLimit` vanishes identically,
recovering the exact sub-critical quasi-stationary mean $\pi_i / (2|\alpha|)$. -/
theorem qsSingleMomentLimit_one {d : ℕ} (α θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i : Fin d) :
    qsSingleMomentLimit α θ Q π i 1 = π i / (2 * |α|) := by
  rw [qsSingleMomentLimit_def]
  norm_num

private lemma tendsto_momentUiij_atTop_of_neg {α : ℝ} (hα : α < 0) (θ Qij : ℝ) (m n : ℕ) :
    Tendsto (fun t ↦ momentUiij α t θ Qij m n) atTop
      (𝓝 ((θ / (2 * |α|)) * Qij *
        (((n - 1)! : ℝ) * (m ! : ℝ) / ((n : ℝ) + 1)) * ((m : ℝ) + 2 * (n : ℝ) + 1))) := by
  have he0 := tendsto_exp_mul_atTop_of_neg hα
  have hu1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (α * t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub he0
  have hlead : Tendsto (fun t : ℝ ↦ ((m : ℝ) + 1) * Real.exp (α * t)) atTop (𝓝 0) := by
    simpa using he0.const_mul ((m : ℝ) + 1)
  have hcoef : Tendsto (fun t : ℝ ↦
      (2 - ((m : ℝ) + 1) * Real.exp (α * t)) * ((n : ℝ) / (1 - Real.exp (α * t)) ^ (n + 1)))
      atTop (𝓝 (2 * (n : ℝ))) := by
    have h1 : Tendsto (fun t : ℝ ↦ 2 - ((m : ℝ) + 1) * Real.exp (α * t)) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub hlead
    have h2 : Tendsto (fun t : ℝ ↦ (n : ℝ) / (1 - Real.exp (α * t)) ^ (n + 1)) atTop
        (𝓝 (n : ℝ)) := by
      have hinv : Tendsto (fun t : ℝ ↦ ((1 - Real.exp (α * t)) ^ (n + 1))⁻¹) atTop (𝓝 1) := by
        simpa using (hu1.pow (n + 1)).inv₀ (by norm_num)
      simpa only [div_eq_mul_inv, mul_one] using hinv.const_mul (n : ℝ)
    exact h1.mul h2
  have htail : Tendsto (fun t : ℝ ↦
      α * t * Real.exp (α * t) +
        Real.exp (α * t) * ∑ l ∈ Finset.Icc 1 n, (1 - Real.exp (α * t)) ^ l / (l : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_mul_exp_mul_atTop_of_neg hα).add
      (he0.mul (tendsto_harmonic_poly_atTop_of_neg hα n))
  have hprod0 : Tendsto (fun t : ℝ ↦
      (2 - ((m : ℝ) + 1) * Real.exp (α * t)) * ((n : ℝ) / (1 - Real.exp (α * t)) ^ (n + 1)) *
        (α * t * Real.exp (α * t) +
          Real.exp (α * t) * ∑ l ∈ Finset.Icc 1 n, (1 - Real.exp (α * t)) ^ l / (l : ℝ)))
      atTop (𝓝 0) := by
    simpa using hcoef.mul htail
  have hbr : Tendsto (fun t : ℝ ↦
      ((m : ℝ) + 1) * Real.exp (α * t) - ((m : ℝ) + 2 * (n : ℝ) + 1) / ((n : ℝ) + 1) -
        (2 - ((m : ℝ) + 1) * Real.exp (α * t)) * ((n : ℝ) / (1 - Real.exp (α * t)) ^ (n + 1)) *
          (α * t * Real.exp (α * t) +
            Real.exp (α * t) * ∑ l ∈ Finset.Icc 1 n, (1 - Real.exp (α * t)) ^ l / (l : ℝ)))
      atTop (𝓝 (-(((m : ℝ) + 2 * (n : ℝ) + 1) / ((n : ℝ) + 1)))) := by
    simpa using (hlead.sub tendsto_const_nhds).sub hprod0
  have hfull := hbr.const_mul ((θ / (2 * α)) * Qij * ((n - 1)! : ℝ) * (m ! : ℝ))
  have hlim_eq :
      (θ / (2 * α)) * Qij * ((n - 1)! : ℝ) * (m ! : ℝ) *
        (-(((m : ℝ) + 2 * (n : ℝ) + 1) / ((n : ℝ) + 1))) =
      (θ / (2 * |α|)) * Qij *
        (((n - 1)! : ℝ) * (m ! : ℝ) / ((n : ℝ) + 1)) * ((m : ℝ) + 2 * (n : ℝ) + 1) := by
    rw [abs_of_neg hα]
    field_simp [hα.ne, show 2 * -α ≠ 0 by linarith, show (n : ℝ) + 1 ≠ 0 by positivity]
  rw [hlim_eq] at hfull
  refine hfull.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [momentUiij_def]
  ring

/-- Repaired sub-critical ($t \to \infty$, $\alpha < 0$) two-type cross-moment quasi-stationary
limit theorem. Holds for all `1 ≤ ni` and `1 ≤ nj`, including `ni = nj`. -/
theorem tendsto_qsCrossMomentAtTime_atTop {d : ℕ} {α : ℝ} (hα : α < 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (π : Fin d → ℝ) (i j : Fin d) {ni nj : ℕ}
    (hni : 1 ≤ ni) (hnj : 1 ≤ nj) (θ : ℝ) :
    Tendsto (fun t ↦ qsCrossMomentAtTime α t θ Q π i j ni nj) atTop
      (𝓝 (qsCrossMomentLimit α θ Q π i j ni nj)) := by
  obtain ⟨ki, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hni)
  obtain ⟨kj, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hnj)
  have hfull := ((tendsto_fellerBeta_atTop_of_neg hα).pow (ki + 1 + (kj + 1))).mul
    (((tendsto_momentUiij_atTop_of_neg hα θ (Q i j) (ki + 1) (kj + 1)).const_mul (π i)).add
      ((tendsto_momentUiij_atTop_of_neg hα θ (Q j i) (kj + 1) (ki + 1)).const_mul (π j)))
  have hlim_eq :
      (1 / (2 * |α|)) ^ (ki + 1 + (kj + 1)) *
        (π i * ((θ / (2 * |α|)) * Q i j *
            ((((kj + 1) - 1)! : ℝ) * ((ki + 1)! : ℝ) / (((kj + 1 : ℕ) : ℝ) + 1)) *
              (((ki + 1 : ℕ) : ℝ) + 2 * ((kj + 1 : ℕ) : ℝ) + 1)) +
          π j * ((θ / (2 * |α|)) * Q j i *
            ((((ki + 1) - 1)! : ℝ) * ((kj + 1)! : ℝ) / (((ki + 1 : ℕ) : ℝ) + 1)) *
              (((kj + 1 : ℕ) : ℝ) + 2 * ((ki + 1 : ℕ) : ℝ) + 1))) =
        qsCrossMomentLimit α θ Q π i j (ki + 1) (kj + 1) := by
    rw [qsCrossMomentLimit_def, one_div_pow, pow_succ]
    have h2a : 2 * |α| ≠ 0 := (mul_pos zero_lt_two (abs_pos.mpr hα.ne)).ne'
    field_simp [h2a, pow_ne_zero (ki + 1 + (kj + 1)) h2a]
  rw [hlim_eq] at hfull
  exact hfull.congr fun t ↦ (qsCrossMomentAtTime_def α t θ Q π i j (ki + 1) (kj + 1)).symm

/-- Strict positivity of the first-order sub-critical cross-moment limit `qsCrossMomentLimit`
whenever `α < 0`, `θ > 0`, `Q` is a Markov generator, `π` is a stationary left distribution,
`i ≠ j`, `1 ≤ ni`, `1 ≤ nj`, and the two-way stationary flux `π i * Q i j + π j * Q j i` is
positive. -/
theorem qsCrossMomentLimit_pos {d : ℕ} {α θ : ℝ} (hα : α < 0) (hθ : 0 < θ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {π : Fin d → ℝ}
    (hπ : IsLeftStationaryDist Q π) {i j : Fin d} (hij : i ≠ j) {ni nj : ℕ}
    (hni : 1 ≤ ni) (hnj : 1 ≤ nj) (hflux : 0 < π i * Q i j + π j * Q j i) :
    0 < qsCrossMomentLimit α θ Q π i j ni nj := by
  obtain ⟨ki, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hni)
  obtain ⟨kj, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hnj)
  rw [qsCrossMomentLimit_def]
  have h2a : 0 < 2 * |α| := mul_pos zero_lt_two (abs_pos.mpr hα.ne)
  have hpref : 0 < θ / (2 * |α|) ^ (ki + 1 + (kj + 1) + 1) := div_pos hθ (pow_pos h2a _)
  have hπ_nn : ∀ k, 0 ≤ π k := (isLeftStationaryDist_iff.mp hπ).1
  have ha_nn : 0 ≤ π i * Q i j := mul_nonneg (hπ_nn i) (Matrix.isMetzler_iff.mp hQ.1 i j hij)
  have hb_nn : 0 ≤ π j * Q j i := mul_nonneg (hπ_nn j) (Matrix.isMetzler_iff.mp hQ.1 j i hij.symm)
  have hc1 : 0 < ((((kj + 1) - 1)! : ℝ) * ((ki + 1)! : ℝ) / (((kj + 1 : ℕ) : ℝ) + 1)) *
      (((ki + 1 : ℕ) : ℝ) + 2 * ((kj + 1 : ℕ) : ℝ) + 1) := by
    have : (0 : ℝ) < (((kj + 1) - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos kj
    have : (0 : ℝ) < ((ki + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (ki + 1)
    positivity
  have hc2 : 0 < ((((ki + 1) - 1)! : ℝ) * ((kj + 1)! : ℝ) / (((ki + 1 : ℕ) : ℝ) + 1)) *
      (((kj + 1 : ℕ) : ℝ) + 2 * ((ki + 1 : ℕ) : ℝ) + 1) := by
    have : (0 : ℝ) < (((ki + 1) - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos ki
    have : (0 : ℝ) < ((kj + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (kj + 1)
    positivity
  refine mul_pos hpref ?_
  rw [mul_assoc (π i * Q i j), mul_assoc (π j * Q j i)]
  rcases lt_or_eq_of_le ha_nn with ha_pos | ha_zero
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hc1) (mul_nonneg hb_nn hc2.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha_nn hc1.le) (mul_pos (by linarith) hc2)

/-- Specialization of `qsSingleMomentLimit` at $\alpha = -1/2$ (where $2|\alpha| = 1$) for
`1 ≤ m`, matching the normalization of Burden & Griffiths (2023). -/
theorem qsSingleMomentLimit_neg_half {d : ℕ} (θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i : Fin d) {m : ℕ} (hm : 1 ≤ m) :
    qsSingleMomentLimit (-1 / 2) θ Q π i m =
      π i * (m ! : ℝ) +
        θ * π i * Q i i * ((m - 1)! : ℝ) *
          ((m : ℝ) ^ 2 - (m : ℝ) - 1 + (m : ℝ) * ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / (l : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [qsSingleMomentLimit_def, show 2 * |(-1 / 2 : ℝ)| = 1 by norm_num, one_pow, one_pow,
    div_one, div_one]

/-- Specialization of `qsCrossMomentLimit` at $\alpha = -1/2$ (where $2|\alpha| = 1$) for
`1 ≤ ni` and `1 ≤ nj`. -/
theorem qsCrossMomentLimit_neg_half {d : ℕ} (θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (π : Fin d → ℝ) (i j : Fin d) {ni nj : ℕ} (hni : 1 ≤ ni) (hnj : 1 ≤ nj) :
    qsCrossMomentLimit (-1 / 2) θ Q π i j ni nj =
      θ * (π i * Q i j * (((nj - 1)! : ℝ) * (ni ! : ℝ) / ((nj : ℝ) + 1)) *
            ((ni : ℝ) + 2 * (nj : ℝ) + 1) +
          π j * Q j i * (((ni - 1)! : ℝ) * (nj ! : ℝ) / ((ni : ℝ) + 1)) *
            ((nj : ℝ) + 2 * (ni : ℝ) + 1)) := by
  obtain ⟨ki, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hni)
  obtain ⟨kj, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hnj)
  rw [qsCrossMomentLimit_def, show 2 * |(-1 / 2 : ℝ)| = 1 by norm_num, one_pow, div_one]

end SubCriticalLimits

/-! ## Section 4: Counterexamples to Printed Appendix E Formulas and Non-Vacuity -/

section CounterexamplesAndNonVacuity

/-- Witness on `finTwoAsymmGenerator` with stationary left distribution `(2/3, 1/3)` at `α = -1`,
`θ = 1/10`, `i = 0`, `m = 2` showing that the true sub-critical single-type quasi-stationary
moment limit `qsSingleMomentLimit` equals `29 / 90`, whereas the printed formula omitting the
exponent `m` on `β(t)^m` yields `29 / 45 ≠ 29 / 90`. -/
theorem appendixE_singleMoment_ne_paper_formula :
    IsNormalizedMutationGenerator finTwoAsymmGenerator ∧
      IsLeftStationaryDist finTwoAsymmGenerator ![2 / 3, 1 / 3] ∧
      qsSingleMomentLimit (-1) (1 / 10) finTwoAsymmGenerator ![2 / 3, 1 / 3] 0 2 = 29 / 90 ∧
      ((1 / (2 * |(-1 : ℝ)|)) * (![2 / 3, 1 / 3] (0 : Fin 2)) * ((2 : ℕ)! : ℝ) +
        ((1 / 10 : ℝ) / (4 * |(-1 : ℝ)| ^ 2)) * (![2 / 3, 1 / 3] (0 : Fin 2)) *
          finTwoAsymmGenerator 0 0 * (((2 - 1 : ℕ)! : ℝ)) *
          (((2 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) - 1 +
            ((2 : ℕ) : ℝ) * ∑ l ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (l : ℝ))) = 29 / 45 ∧
      qsSingleMomentLimit (-1) (1 / 10) finTwoAsymmGenerator ![2 / 3, 1 / 3] 0 2 ≠
        ((1 / (2 * |(-1 : ℝ)|)) * (![2 / 3, 1 / 3] (0 : Fin 2)) * ((2 : ℕ)! : ℝ) +
          ((1 / 10 : ℝ) / (4 * |(-1 : ℝ)| ^ 2)) * (![2 / 3, 1 / 3] (0 : Fin 2)) *
            finTwoAsymmGenerator 0 0 * (((2 - 1 : ℕ)! : ℝ)) *
            (((2 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) - 1 +
              ((2 : ℕ) : ℝ) * ∑ l ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (l : ℝ))) := by
  have hsum2 : (∑ l ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (l : ℝ)) = 3 / 2 := by
    rw [show Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) by decide]
    norm_num
  have htrue :
      qsSingleMomentLimit (-1) (1 / 10) finTwoAsymmGenerator ![2 / 3, 1 / 3] 0 2 = 29 / 90 := by
    rw [qsSingleMomentLimit_def, hsum2, finTwoAsymmGenerator_apply]
    norm_num [Nat.factorial]
  refine ⟨finTwoAsymmGenerator_witness.1, finTwoAsymmGenerator_witness.2, htrue, ?_, ?_⟩
  · rw [hsum2, finTwoAsymmGenerator_apply]; norm_num [Nat.factorial]
  · rw [htrue, hsum2, finTwoAsymmGenerator_apply]; norm_num [Nat.factorial]

/-- Witness on `finTwoAsymmGenerator` with stationary left distribution `(2/3, 1/3)` at `α = -1`,
`θ = 1/10`, `i = 0`, `j = 1`, `ni = 1`, `nj = 2` (satisfying `ni ≠ nj`) showing that the true
cross-moment limit `qsCrossMomentLimit` is strictly positive (`7 / 720 > 0`), whereas the printed
cross-moment formula is strictly negative (`-7 / 108 < 0`) and therefore unequal to the true
limit. -/
theorem appendixE_crossMoment_ne_paper_formula :
    IsNormalizedMutationGenerator finTwoAsymmGenerator ∧
      IsLeftStationaryDist finTwoAsymmGenerator ![2 / 3, 1 / 3] ∧
      qsCrossMomentLimit (-1) (1 / 10) finTwoAsymmGenerator ![2 / 3, 1 / 3] 0 1 1 2 = 7 / 720 ∧
      0 < qsCrossMomentLimit (-1) (1 / 10) finTwoAsymmGenerator ![2 / 3, 1 / 3] 0 1 1 2 ∧
      ((1 / (8 * |(-1 : ℝ)| ^ 3)) *
        ((![2 / 3, 1 / 3] (0 : Fin 2)) * finTwoAsymmGenerator 0 1 *
            ((((2 - 1 : ℕ)! : ℝ) * ((1 : ℕ)! : ℝ) / (((2 : ℕ) : ℝ) + 1)) *
              (((1 : ℕ) : ℝ) - 2 * ((2 : ℕ) : ℝ) - 1)) +
          (![2 / 3, 1 / 3] (1 : Fin 2)) * finTwoAsymmGenerator 1 0 *
            ((((1 - 1 : ℕ)! : ℝ) * ((2 : ℕ)! : ℝ) / (((1 : ℕ) : ℝ) + 1)) *
              (((2 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ) - 1)))) < 0 ∧
      qsCrossMomentLimit (-1) (1 / 10) finTwoAsymmGenerator ![2 / 3, 1 / 3] 0 1 1 2 ≠
        ((1 / (8 * |(-1 : ℝ)| ^ 3)) *
          ((![2 / 3, 1 / 3] (0 : Fin 2)) * finTwoAsymmGenerator 0 1 *
              ((((2 - 1 : ℕ)! : ℝ) * ((1 : ℕ)! : ℝ) / (((2 : ℕ) : ℝ) + 1)) *
                (((1 : ℕ) : ℝ) - 2 * ((2 : ℕ) : ℝ) - 1)) +
            (![2 / 3, 1 / 3] (1 : Fin 2)) * finTwoAsymmGenerator 1 0 *
              ((((1 - 1 : ℕ)! : ℝ) * ((2 : ℕ)! : ℝ) / (((1 : ℕ) : ℝ) + 1)) *
                (((2 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ) - 1)))) := by
  have htrue :
      qsCrossMomentLimit (-1) (1 / 10) finTwoAsymmGenerator ![2 / 3, 1 / 3] 0 1 1 2 = 7 / 720 := by
    rw [qsCrossMomentLimit_def, finTwoAsymmGenerator_apply, finTwoAsymmGenerator_apply]
    norm_num [Nat.factorial]
  refine ⟨finTwoAsymmGenerator_witness.1, finTwoAsymmGenerator_witness.2, htrue,
    by rw [htrue]; norm_num, ?_, ?_⟩
  · rw [finTwoAsymmGenerator_apply, finTwoAsymmGenerator_apply]; norm_num [Nat.factorial]
  · rw [htrue, finTwoAsymmGenerator_apply, finTwoAsymmGenerator_apply]; norm_num [Nat.factorial]

/-- Isolating the sign discrepancy in the printed cross-moment formula: even at `α = -1/2` and
`θ = 1` (where `2 * |α| = 1` and `θ = 1`), the `(ni - 2 * nj - 1)` expression evaluates to
`-14 / 27` (`< 0`) on `finTwoAsymmGenerator` with `(ni, nj) = (1, 2)`, whereas `qsCrossMomentLimit`
equals `14 / 9 > 0`. -/
theorem appendixE_crossMoment_sign_ne_at_neg_half :
    IsNormalizedMutationGenerator finTwoAsymmGenerator ∧
      IsLeftStationaryDist finTwoAsymmGenerator ![2 / 3, 1 / 3] ∧
      0 < qsCrossMomentLimit (-1 / 2) 1 finTwoAsymmGenerator ![2 / 3, 1 / 3] 0 1 1 2 ∧
      ((1 / (8 * |(-1 / 2 : ℝ)| ^ 3)) *
        ((![2 / 3, 1 / 3] (0 : Fin 2)) * finTwoAsymmGenerator 0 1 *
            ((((2 - 1 : ℕ)! : ℝ) * ((1 : ℕ)! : ℝ) / (((2 : ℕ) : ℝ) + 1)) *
              (((1 : ℕ) : ℝ) - 2 * ((2 : ℕ) : ℝ) - 1)) +
          (![2 / 3, 1 / 3] (1 : Fin 2)) * finTwoAsymmGenerator 1 0 *
            ((((1 - 1 : ℕ)! : ℝ) * ((2 : ℕ)! : ℝ) / (((1 : ℕ) : ℝ) + 1)) *
              (((2 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ) - 1)))) < 0 ∧
      qsCrossMomentLimit (-1 / 2) 1 finTwoAsymmGenerator ![2 / 3, 1 / 3] 0 1 1 2 ≠
        ((1 / (8 * |(-1 / 2 : ℝ)| ^ 3)) *
          ((![2 / 3, 1 / 3] (0 : Fin 2)) * finTwoAsymmGenerator 0 1 *
              ((((2 - 1 : ℕ)! : ℝ) * ((1 : ℕ)! : ℝ) / (((2 : ℕ) : ℝ) + 1)) *
                (((1 : ℕ) : ℝ) - 2 * ((2 : ℕ) : ℝ) - 1)) +
            (![2 / 3, 1 / 3] (1 : Fin 2)) * finTwoAsymmGenerator 1 0 *
              ((((1 - 1 : ℕ)! : ℝ) * ((2 : ℕ)! : ℝ) / (((1 : ℕ) : ℝ) + 1)) *
                (((2 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ) - 1)))) := by
  have htrue :
      qsCrossMomentLimit (-1 / 2) 1 finTwoAsymmGenerator ![2 / 3, 1 / 3] 0 1 1 2 = 14 / 9 := by
    rw [qsCrossMomentLimit_neg_half _ _ _ _ _ (by decide) (by decide),
      finTwoAsymmGenerator_apply, finTwoAsymmGenerator_apply]
    norm_num [Nat.factorial]
  refine ⟨finTwoAsymmGenerator_witness.1, finTwoAsymmGenerator_witness.2,
    by rw [htrue]; norm_num, ?_, ?_⟩
  · rw [finTwoAsymmGenerator_apply, finTwoAsymmGenerator_apply]; norm_num [Nat.factorial]
  · rw [htrue, finTwoAsymmGenerator_apply, finTwoAsymmGenerator_apply]; norm_num [Nat.factorial]

/-- Concrete non-vacuity instantiation of the unperturbed quasi-stationary measure, finite-time
mixture asymptotics, and sub-critical $t \to \infty$ moment limits on `finTwoAsymmGenerator`
with stationary distribution `(2/3, 1/3)` and `α = -1`. -/
theorem qsMoments_finTwoAsymmGenerator_nonvacuity :
    IsProbabilityMeasure (unperturbedQSMeasure (-1) ![2 / 3, 1 / 3]) ∧
      (∫ x, x (0 : Fin 2) ∂(unperturbedQSMeasure (-1) ![2 / 3, 1 / 3]) = 1 / 3) ∧
      Tendsto (fun t ↦ qsSingleMomentAtTime (-1) t (1 / 10) finTwoAsymmGenerator
        ![2 / 3, 1 / 3] 0 2) atTop (𝓝 (29 / 90)) ∧
      Tendsto (fun t ↦ qsCrossMomentAtTime (-1) t (1 / 10) finTwoAsymmGenerator
        ![2 / 3, 1 / 3] 0 1 1 2) atTop (𝓝 (7 / 720)) := by
  have hπ_dist : IsLeftStationaryDist finTwoAsymmGenerator ![2 / 3, 1 / 3] :=
    finTwoAsymmGenerator_witness.2
  have hπ := isLeftStationaryDist_iff.mp hπ_dist
  refine ⟨isProbabilityMeasure_unperturbedQSMeasure (by norm_num) hπ.1 hπ.2.1, ?_, ?_, ?_⟩
  · rw [integral_unperturbedQSMeasure_coord (by norm_num) hπ.1 (0 : Fin 2)]
    norm_num
  · have hlim := tendsto_qsSingleMomentAtTime_atTop (α := (-1 : ℝ)) (by norm_num) hπ_dist
      (0 : Fin 2) (m := 2) (by decide) (1 / 10)
    rwa [appendixE_singleMoment_ne_paper_formula.2.2.1] at hlim
  · have hlim := tendsto_qsCrossMomentAtTime_atTop (α := (-1 : ℝ)) (by norm_num)
      finTwoAsymmGenerator ![2 / 3, 1 / 3] (0 : Fin 2) (1 : Fin 2) (ni := 1) (nj := 2)
      (by decide) (by decide) (1 / 10)
    rwa [appendixE_crossMoment_ne_paper_formula.2.2.1] at hlim

end CounterexamplesAndNonVacuity

end Papers.arxiv_2610_05804
