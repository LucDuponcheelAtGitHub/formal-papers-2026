module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Li-Chang Hung, "A Variance Representation Formula for Hölder's Inequality", arXiv:2607.23255v1,
https://arxiv.org/abs/2607.23255v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_23255.Consequences
public import Papers.arxiv_2607_23255.Defs
public import Papers.arxiv_2607_23255.Representation
public import Papers.arxiv_2607_23255.VarianceIdentity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2607_23255.Green

/-!
# Gaussian Example Verifying the Variance Identity and Representation

This module formalizes Section 4 (`lines 1333–1505`) of Li-Chang Hung,
*A Variance Representation Formula for Hölder's Inequality* (`arXiv:2607.23255`), evaluating every
quantity explicitly on the Gaussian pair $f(x) = e^{-a x^2}$ and $g(x) = e^{-b x^2}$ ($a, b > 0$)
over $(\mathbb{R}, \mathrm{volume})$:

- $A(\theta) = a p (1 - \theta) + b q \theta > 0$ on $[0, 1]$,
- $Z(\theta) = \sqrt{\pi / A(\theta)}$ for $\theta \in [0, 1]$,
- $(\log Z)''(\theta) = \frac{(b q - a p)^2}{2 A(\theta)^2}$ on $(0, 1)$,
- $\mu_\theta = \mathcal{N}(0, 1 / (2 A(\theta)))$,
- $\mathrm{Var}_{\mu_\theta}(x^2) = \frac{1}{2 A(\theta)^2}$ and
  $\mathrm{Var}_{\mu_\theta}(\log G - \log F) = \frac{(b q - a p)^2}{2 A(\theta)^2}$, confirming
  $(\log Z)''(\theta) = \mathrm{Var}_{\mu_\theta}(\log G - \log F)$ directly.

It also provides a joint non-degenerate intended-domain witness ($a = 1$, $b = 2$, $p = q = 2$)
simultaneously instantiating the main variance representation and all Section 3 consequences.

## Main declarations

- `Papers.«arxiv-2607.23255».gaussianHolderRate`: $A(\theta) = a p (1 - \theta) + b q \theta$.
- `Papers.«arxiv-2607.23255».gaussianHolderPartitionZ_eq`: closed-form formula
  $Z(\theta) = \sqrt{\pi / A(\theta)}$ for $\theta \in [0, 1]$.
- `Papers.«arxiv-2607.23255».gaussianHolderIteratedDeriv_two_log_Z`: explicit second derivative
  $(\log Z)''(\theta) = (b q - a p)^2 / (2 A(\theta)^2)$ on $(0, 1)$.
- `Papers.«arxiv-2607.23255».gaussianHolderInterpMeasure_eq`: identification
  $\mu_\theta = \mathrm{gaussianReal}\;0\;(1 / (2 A(\theta)))$.
- `Papers.«arxiv-2607.23255».variance_sq_gaussianReal_zero`: explicit fourth-moment variance
  $\mathrm{Var}_{\mathcal{N}(0, v)}(x^2) = 2 v^2$.
- `Papers.«arxiv-2607.23255».gaussianHolderVariance_eq`: explicit identity
  $\mathrm{Var}_{\mu_\theta}(\log G - \log F) = (b q - a p)^2 / (2 A(\theta)^2)$ and
  agreement with $(\log Z)''(\theta)$.
- `Papers.«arxiv-2607.23255».gaussianHolder_joint_nonvacuity_example`: non-degenerate witness
  ($a = 1$, $b = 2$, $p = q = 2$) verifying every hypothesis and conclusion of the main theorems
  jointly.

## Source correspondence

- `A_Variance_Representation_Formula_for_Ho__lder_s_Inequality.tex`,
  Section 4 (`lines 1333–1505`):
  - Partition function $Z(\theta) = \sqrt{\pi / A(\theta)}$ (`lines 1342–1416`):
    `gaussianHolderRate`, `gaussianHolderPartitionZ_eq`.
  - Second derivative $(\log Z)''(\theta)$ (`lines 1417–1441`):
    `gaussianHolderIteratedDeriv_two_log_Z`.
  - Interpolated Gaussian law $\mu_\theta = \mathcal{N}(0, 1 / (2 A(\theta)))$ and
    $\mathrm{Var}_{\mu_\theta}(\log G - \log F)$ (`lines 1442–1504`):
    `gaussianHolderInterpMeasure_eq`, `variance_sq_gaussianReal_zero`, `gaussianHolderVariance_eq`.
-/

public section

namespace Papers.arxiv_2607_23255

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Real Topology

section GaussianExample

/-- Convex-combination rate $A(\theta) = a p (1 - \theta) + b q \theta$ along the Gaussian
exponential interpolation between $f(x) = e^{-a x^2}$ and $g(x) = e^{-b x^2}$. -/
@[expose, nolint defsWithUnderscore]
def gaussianHolderRate (a b p q θ : ℝ) : ℝ :=
  a * p * (1 - θ) + b * q * θ

theorem gaussianHolderRate_def (a b p q θ : ℝ) :
    gaussianHolderRate a b p q θ = a * p * (1 - θ) + b * q * θ :=
  rfl

@[simp, grind =]
theorem gaussianHolderRate_apply (a b p q θ : ℝ) :
    gaussianHolderRate a b p q θ = a * p * (1 - θ) + b * q * θ :=
  rfl

/-- Strict positivity of $A(\theta)$ on $[0, 1]$ when $a, b, p, q > 0$. -/
theorem gaussianHolderRate_pos {a b p q θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < gaussianHolderRate a b p q θ := by
  rw [gaussianHolderRate_apply]
  have hap : 0 < a * p := mul_pos ha hp
  have hbq : 0 < b * q := mul_pos hb hq
  rcases hθ.1.eq_or_lt with rfl | h0
  · linarith
  · have h1 : 0 ≤ a * p * (1 - θ) := mul_nonneg hap.le (sub_nonneg.mpr hθ.2)
    have h2 : 0 < b * q * θ := mul_pos hbq h0
    linarith

private lemma gaussian_rpow_eq {c r x : ℝ} :
    Real.exp (-c * x ^ 2) ^ r = Real.exp (-(c * r) * x ^ 2) := by
  rw [← Real.exp_mul]
  congr 1
  ring

private lemma gaussian_interp_density_eq {a b p q θ x : ℝ} :
    holderInterpDensity (fun t ↦ Real.exp (-a * t ^ 2)) (fun t ↦ Real.exp (-b * t ^ 2)) p q θ x =
      Real.exp (-(gaussianHolderRate a b p q θ) * x ^ 2) := by
  rw [holderInterpDensity_apply, gaussian_rpow_eq, gaussian_rpow_eq, gaussian_rpow_eq,
    gaussian_rpow_eq, ← Real.exp_add, gaussianHolderRate_apply]
  congr 1
  ring

private lemma gaussian_log_ratio_eq {a b p q x : ℝ} :
    holderLogRatio (fun t ↦ Real.exp (-a * t ^ 2)) (fun t ↦ Real.exp (-b * t ^ 2)) p q x =
      -(b * q - a * p) * x ^ 2 := by
  rw [holderLogRatio_apply, gaussian_rpow_eq, gaussian_rpow_eq, Real.log_exp, Real.log_exp]
  ring

private lemma gaussian_integrable_rpow {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * x ^ 2) ^ r) volume := by
  have heq : (fun x : ℝ ↦ Real.exp (-c * x ^ 2) ^ r) =
      fun x : ℝ ↦ Real.exp (-(c * r) * x ^ 2) :=
    funext fun _ ↦ gaussian_rpow_eq
  rw [heq]
  exact integrable_exp_neg_mul_sq (mul_pos hc hr)

/-- Closed-form partition function $Z(\theta) = \sqrt{\pi / A(\theta)}$ for the Gaussian pair
$f(x) = e^{-a x^2}$ and $g(x) = e^{-b x^2}$. -/
theorem gaussianHolderPartitionZ_eq {a b p q θ : ℝ} :
    holderPartitionZ volume (fun x ↦ Real.exp (-a * x ^ 2)) (fun x ↦ Real.exp (-b * x ^ 2)) p q θ =
      √(Real.pi / gaussianHolderRate a b p q θ) := by
  rw [holderPartitionZ_apply]
  have hfun : holderInterpDensity (fun t ↦ Real.exp (-a * t ^ 2))
        (fun t ↦ Real.exp (-b * t ^ 2)) p q θ =
      fun x : ℝ ↦ Real.exp (-(gaussianHolderRate a b p q θ) * x ^ 2) :=
    funext fun _ ↦ gaussian_interp_density_eq
  rw [hfun, integral_gaussian (gaussianHolderRate a b p q θ)]

/-- Explicit second derivative of $\theta \mapsto \log Z(\theta)$ on $(0, 1)$ for the Gaussian
pair:
$$(\log Z)''(\theta) = \frac{(b q - a p)^2}{2 A(\theta)^2}.$$ -/
theorem gaussianHolderIteratedDeriv_two_log_Z {a b p q θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (fun t ↦ Real.log (holderPartitionZ volume
        (fun x ↦ Real.exp (-a * x ^ 2)) (fun x ↦ Real.exp (-b * x ^ 2)) p q t)) θ =
      (b * q - a * p) ^ 2 / (2 * gaussianHolderRate a b p q θ ^ 2) := by
  let A : ℝ → ℝ := fun t ↦ gaussianHolderRate a b p q t
  let Δ : ℝ := b * q - a * p
  let ψ : ℝ → ℝ := fun t ↦ Real.log (√Real.pi) - Real.log (A t) / 2
  have hA_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < A t := fun t ht ↦
    gaussianHolderRate_pos ha hb hp hq (Set.Ioo_subset_Icc_self ht)
  have h_eq : (fun t ↦ Real.log (holderPartitionZ volume
        (fun x ↦ Real.exp (-a * x ^ 2)) (fun x ↦ Real.exp (-b * x ^ 2)) p q t)) =ᶠ[𝓝 θ] ψ := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    rw [gaussianHolderPartitionZ_eq]
    have hAt : 0 < A t := hA_pos t ht
    rw [Real.sqrt_div Real.pi_pos.le,
      Real.log_div (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.sqrt_pos.mpr hAt).ne',
      Real.sqrt_eq_rpow (A t), Real.log_rpow hAt]
    dsimp only [ψ, A]
    ring
  have hA_deriv : ∀ t : ℝ, HasDerivAt A Δ t := fun t ↦ by
    have heq : A = fun s : ℝ ↦ a * p + Δ * s := by
      ext s
      dsimp only [A, Δ, gaussianHolderRate_apply]
      ring
    rw [heq]
    simpa [Δ] using ((hasDerivAt_id t).const_mul Δ).const_add (a * p)
  have hψ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (-Δ / (2 * A t)) t := by
    intro t ht
    have hlog := (hA_deriv t).log (hA_pos t ht).ne'
    refine ((hasDerivAt_const t (Real.log √Real.pi)).sub (hlog.div_const 2)).congr_deriv ?_
    ring
  have hψ_deriv2 : HasDerivAt (fun t ↦ -Δ / (2 * A t)) (Δ ^ 2 / (2 * A θ ^ 2)) θ := by
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * A t) (2 * Δ) θ := (hA_deriv θ).const_mul 2
    have h2A : 2 * A θ ≠ 0 := (mul_pos two_pos (hA_pos θ hθ)).ne'
    have hinv := hmul.inv h2A
    refine ((hasDerivAt_const θ (-Δ)).mul hinv).congr_deriv ?_
    have hA_ne : A θ ≠ 0 := (hA_pos θ hθ).ne'
    field_simp [hA_ne]
    ring
  have h_d1 : deriv ψ =ᶠ[𝓝 θ] fun t ↦ -Δ / (2 * A t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact (hψ_deriv t ht).deriv
  have h_d2 : iteratedDeriv 2 ψ θ = Δ ^ 2 / (2 * A θ ^ 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h_d1.deriv_eq]
    exact hψ_deriv2.deriv
  rw [h_eq.iteratedDeriv_eq 2, h_d2]

/-- Identification of the Gaussian interpolating measure: for $a, b, p, q > 0$ and
$\theta \in [0, 1]$, `holderInterpMeasure` equals the centered Gaussian distribution with variance
$1 / (2 A(\theta))$. -/
theorem gaussianHolderInterpMeasure_eq {a b p q θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    holderInterpMeasure volume (fun x ↦ Real.exp (-a * x ^ 2))
        (fun x ↦ Real.exp (-b * x ^ 2)) p q θ =
      gaussianReal 0 ⟨(2 * gaussianHolderRate a b p q θ)⁻¹,
        inv_nonneg.mpr (mul_nonneg two_pos.le
          (gaussianHolderRate_pos ha hb hp hq hθ).le)⟩ := by
  let Aθ : ℝ := gaussianHolderRate a b p q θ
  have hA_pos : 0 < Aθ := gaussianHolderRate_pos ha hb hp hq hθ
  let v : ℝ≥0 := ⟨(2 * Aθ)⁻¹, inv_nonneg.mpr (mul_nonneg two_pos.le hA_pos.le)⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoe : (2 * Aθ)⁻¹ = 0 := congrArg NNReal.toReal h0
    have hpos : 0 < (2 * Aθ)⁻¹ := inv_pos.mpr (mul_pos two_pos hA_pos)
    linarith
  rw [gaussianReal_of_var_ne_zero 0 hv_ne, holderInterpMeasure_def]
  congr 1
  ext x
  rw [gaussianPDF_def, gaussianPDFReal_def, gaussian_interp_density_eq, gaussianHolderPartitionZ_eq]
  dsimp only
  congr 1
  have hv_coe : (v : ℝ) = (2 * Aθ)⁻¹ := rfl
  have h2pv : 2 * Real.pi * (v : ℝ) = Real.pi / Aθ := by
    rw [hv_coe]
    field_simp [hA_pos.ne']
  have hexp_arg : -((x - 0) ^ 2) / (2 * (v : ℝ)) = -Aθ * x ^ 2 := by
    rw [hv_coe]
    field_simp [hA_pos.ne']
    ring
  have hA_eq : gaussianHolderRate a b p q θ = Aθ := rfl
  rw [h2pv, hexp_arg, hA_eq, div_eq_inv_mul, mul_comm]

private lemma hasDerivAt_gaussian_mgf_arg (v t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ v * s ^ 2 / 2) (v * t) t := by
  have hsq := ((hasDerivAt_id t).pow 2).const_mul (v / 2)
  simpa [id, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hsq

/-- Variance of $x^2$ under a centered real Gaussian distribution $\mathcal{N}(0, v)$:
$\mathrm{Var}_{\mathcal{N}(0, v)}(x^2) = 2 v^2$. -/
theorem variance_sq_gaussianReal_zero (v : ℝ≥0) :
    Var[fun x : ℝ ↦ x ^ 2; gaussianReal 0 v] = 2 * (v : ℝ) ^ 2 := by
  let μg : Measure ℝ := gaussianReal 0 v
  have hmem_int : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ ↦ x) μg) := by
    have huniv : integrableExpSet (fun x : ℝ ↦ x) μg = Set.univ := by
      ext t
      simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq]
      exact integrable_exp_mul_gaussianReal t
    rw [huniv, interior_univ]
    trivial
  have hmgf : mgf (fun x : ℝ ↦ x) μg = fun t ↦ Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    simpa using mgf_fun_id_gaussianReal (μ := 0) (v := v)
  have hd1 : deriv (fun t : ℝ ↦ Real.exp ((v : ℝ) * t ^ 2 / 2)) =
      fun t : ℝ ↦ (v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    ext t
    exact (hasDerivAt_gaussian_mgf_arg (v : ℝ) t).exp.deriv.trans (by ring)
  have hm2 : ∫ x : ℝ, x ^ 2 ∂μg = (v : ℝ) := by
    have h := iteratedDeriv_mgf_zero hmem_int 2
    have hd2 : HasDerivAt (fun t : ℝ ↦ (v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2)) (v : ℝ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (v : ℝ) * t) (v : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (v : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp ((v : ℝ) * t ^ 2 / 2)) 0 0 := by
        simpa using (hasDerivAt_gaussian_mgf_arg (v : ℝ) 0).exp
      exact (h1.fun_mul h2).congr_deriv (by simp)
    rw [hmgf, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv] at h
    exact h.symm
  have hm4 : ∫ x : ℝ, x ^ 4 ∂μg = 3 * (v : ℝ) ^ 2 := by
    have h := iteratedDeriv_mgf_zero hmem_int 4
    have hd2 : deriv (fun t : ℝ ↦ (v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2)) =
        fun t : ℝ ↦ ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ ↦ (v : ℝ) * s) (v : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (v : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp ((v : ℝ) * s ^ 2 / 2))
          ((v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2)) t :=
        (hasDerivAt_gaussian_mgf_arg (v : ℝ) t).exp.congr_deriv (by ring)
      refine (h1.fun_mul h2).deriv.trans ?_
      ring
    have hd3 : deriv (fun t : ℝ ↦ ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) *
          Real.exp ((v : ℝ) * t ^ 2 / 2)) =
        fun t : ℝ ↦ (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) *
          Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ ↦ (v : ℝ) + (v : ℝ) ^ 2 * s ^ 2) (2 * (v : ℝ) ^ 2 * t) t := by
        have hsq := (((hasDerivAt_id t).pow 2).const_mul ((v : ℝ) ^ 2)).const_add (v : ℝ)
        simpa [id, mul_assoc, mul_left_comm, mul_comm] using hsq
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp ((v : ℝ) * s ^ 2 / 2))
          ((v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2)) t :=
        (hasDerivAt_gaussian_mgf_arg (v : ℝ) t).exp.congr_deriv (by ring)
      refine (h1.fun_mul h2).deriv.trans ?_
      ring
    have hd4 : HasDerivAt
        (fun t : ℝ ↦ (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) *
          Real.exp ((v : ℝ) * t ^ 2 / 2))
        (3 * (v : ℝ) ^ 2) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 3 * (v : ℝ) ^ 2 * s + (v : ℝ) ^ 3 * s ^ 3)
          (3 * (v : ℝ) ^ 2) 0 := by
        have ha : HasDerivAt (fun s : ℝ ↦ 3 * (v : ℝ) ^ 2 * s) (3 * (v : ℝ) ^ 2) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (3 * (v : ℝ) ^ 2)
        have hb : HasDerivAt (fun s : ℝ ↦ (v : ℝ) ^ 3 * s ^ 3) 0 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).pow 3).const_mul ((v : ℝ) ^ 3)
        simpa using ha.fun_add hb
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp ((v : ℝ) * s ^ 2 / 2)) 0 0 := by
        simpa using (hasDerivAt_gaussian_mgf_arg (v : ℝ) 0).exp
      exact (h1.fun_mul h2).congr_deriv (by simp)
    rw [hmgf, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hd1, hd2, hd3, hd4.deriv] at h
    exact h.symm
  have hmemLp_sq : MemLp (fun x : ℝ ↦ x ^ 2) 2 μg := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h4 : MemLp (fun x : ℝ ↦ x) 4 μg := memLp_id_gaussianReal 4
    have hint4 := h4.integrable_norm_rpow (by norm_num) (by norm_num)
    refine hint4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h4nat : ENNReal.toReal (4 : ℝ≥0∞) = ((4 : ℕ) : ℝ) := by norm_num
    rw [Real.norm_eq_abs, h4nat, Real.rpow_natCast]
    nlinarith [sq_abs x]
  rw [variance_eq_sub hmemLp_sq]
  have hsq_eq : (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x : ℝ ↦ x ^ 4 := by
    ext x
    ring
  rw [Pi.pow_def, hsq_eq, hm4, hm2]
  ring

/-- Explicit variance formula and exact identity verification for the Gaussian pair: for $a, b, p, q
> 0$ with $1/p + 1/q = 1$ and $\theta \in (0, 1)$,
$$\mathrm{Var}_{\mu_\theta}(\log G - \log F) = \frac{(b q - a p)^2}{2 A(\theta)^2}
  = (\log Z)''(\theta).$$ -/
theorem gaussianHolderVariance_eq {a b p q θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Var[holderLogRatio (fun x ↦ Real.exp (-a * x ^ 2)) (fun x ↦ Real.exp (-b * x ^ 2)) p q;
        holderInterpMeasure volume (fun x ↦ Real.exp (-a * x ^ 2))
          (fun x ↦ Real.exp (-b * x ^ 2)) p q θ] =
      (b * q - a * p) ^ 2 / (2 * gaussianHolderRate a b p q θ ^ 2) ∧
    Var[holderLogRatio (fun x ↦ Real.exp (-a * x ^ 2)) (fun x ↦ Real.exp (-b * x ^ 2)) p q;
        holderInterpMeasure volume (fun x ↦ Real.exp (-a * x ^ 2))
          (fun x ↦ Real.exp (-b * x ^ 2)) p q θ] =
      iteratedDeriv 2 (fun t ↦ Real.log (holderPartitionZ volume
        (fun x ↦ Real.exp (-a * x ^ 2)) (fun x ↦ Real.exp (-b * x ^ 2)) p q t)) θ := by
  have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ
  have hA_pos : 0 < gaussianHolderRate a b p q θ := gaussianHolderRate_pos ha hb hp hq hθ_Icc
  have hμ_eq := gaussianHolderInterpMeasure_eq ha hb hp hq hθ_Icc
  have hvar : Var[holderLogRatio (fun x ↦ Real.exp (-a * x ^ 2))
        (fun x ↦ Real.exp (-b * x ^ 2)) p q;
      holderInterpMeasure volume (fun x ↦ Real.exp (-a * x ^ 2))
        (fun x ↦ Real.exp (-b * x ^ 2)) p q θ] =
      (b * q - a * p) ^ 2 / (2 * gaussianHolderRate a b p q θ ^ 2) := by
    have hratio : holderLogRatio (fun x ↦ Real.exp (-a * x ^ 2))
          (fun x ↦ Real.exp (-b * x ^ 2)) p q =
        fun x : ℝ ↦ (-(b * q - a * p)) * x ^ 2 :=
      funext fun _ ↦ gaussian_log_ratio_eq
    rw [hratio, hμ_eq, variance_const_mul,
      variance_sq_gaussianReal_zero ⟨(2 * gaussianHolderRate a b p q θ)⁻¹, _⟩]
    change (-(b * q - a * p)) ^ 2 * (2 * ((2 * gaussianHolderRate a b p q θ)⁻¹) ^ 2) = _
    field_simp [hA_pos.ne']
  refine ⟨hvar, ?_⟩
  rw [hvar, gaussianHolderIteratedDeriv_two_log_Z ha hb hp hq hθ]

/-- Joint non-degenerate intended-domain witness verifying all hypotheses and conclusions of the
main variance representation and Section 3 consequences simultaneously on $(\mathbb{R},
\mathrm{volume})$ with $p = q = 2$, $f(x) = e^{-x^2}$, and $g(x) = e^{-2 x^2}$. -/
theorem gaussianHolder_joint_nonvacuity_example :
    let μ : Measure ℝ := volume
    let f : ℝ → ℝ := fun x ↦ Real.exp (-1 * x ^ 2)
    let g : ℝ → ℝ := fun x ↦ Real.exp (-2 * x ^ 2)
    let p : ℝ := 2
    let q : ℝ := 2
    p.HolderConjugate q ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      Integrable (fun x ↦ f x ^ p) μ ∧ Integrable (fun x ↦ g x ^ q) μ ∧
      (0 < ∫ x, f x ^ p ∂μ) ∧ (0 < ∫ x, g x ^ q ∂μ) ∧ (0 < ∫ x, f x * g x ∂μ) ∧
      (∀ᵐ x ∂μ, 0 < f x ↔ 0 < g x) ∧
      holderDeficit μ f g p q =
        ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s *
          Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] ∧
      ∫ x, f x * g x ∂μ ≤
        Real.exp (-(1 / 9 : ℝ) / (2 * p * q)) *
          ((∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q)) := by
  let μ : Measure ℝ := volume
  let f : ℝ → ℝ := fun x ↦ Real.exp (-1 * x ^ 2)
  let g : ℝ → ℝ := fun x ↦ Real.exp (-2 * x ^ 2)
  let p : ℝ := 2
  let q : ℝ := 2
  have hpq : p.HolderConjugate q := by norm_num [p, q, Real.holderConjugate_iff]
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ (Real.exp_pos _).le
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ (Real.exp_pos _).le
  have hfp_int : Integrable (fun x ↦ f x ^ p) μ :=
    gaussian_integrable_rpow zero_lt_one hpq.pos
  have hgq_int : Integrable (fun x ↦ g x ^ q) μ :=
    gaussian_integrable_rpow two_pos hpq.symm.pos
  have hsupp : ∀ᵐ x ∂μ, 0 < f x ↔ 0 < g x :=
    Filter.Eventually.of_forall fun _ ↦ ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _⟩
  have hfp_pos : 0 < ∫ x, f x ^ p ∂μ := by
    rw [← holderPartitionZ_zero μ f g p q, gaussianHolderPartitionZ_eq]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos
      (gaussianHolderRate_pos zero_lt_one two_pos hpq.pos hpq.symm.pos
        (left_mem_Icc.mpr zero_le_one)))
  have hgq_pos : 0 < ∫ x, g x ^ q ∂μ := by
    rw [← holderPartitionZ_one μ f g p q, gaussianHolderPartitionZ_eq]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos
      (gaussianHolderRate_pos zero_lt_one two_pos hpq.pos hpq.symm.pos
        (right_mem_Icc.mpr zero_le_one)))
  have hfg_pos : 0 < ∫ x, f x * g x ∂μ :=
    integral_mul_pos_of_ae_pos_iff hpq hf_nn hg_nn hfp_int hgq_int hfp_pos hsupp
  have hrep := holderDeficit_eq_integral_variance hpq hf_nn hg_nn hfp_int hgq_int hfp_pos hsupp
  have hvar_ge : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 / 9 : ℝ) ≤ Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] := by
    intro s hs
    set A := gaussianHolderRate 1 2 2 2 s
    have hA_le : A ≤ 4 := by
      dsimp only [A]
      rw [gaussianHolderRate_apply]
      nlinarith [hs.1, hs.2]
    have hA_pos : 0 < A :=
      gaussianHolderRate_pos zero_lt_one two_pos hpq.pos hpq.symm.pos hs
    have hvar_s : Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q s] =
        (2 * 2 - 1 * 2 : ℝ) ^ 2 / (2 * A ^ 2) := by
      have hratio : holderLogRatio f g p q = fun x : ℝ ↦ (-(2 * 2 - 1 * 2 : ℝ)) * x ^ 2 :=
        funext fun _ ↦ gaussian_log_ratio_eq
      have hμ_eq := gaussianHolderInterpMeasure_eq zero_lt_one two_pos hpq.pos hpq.symm.pos hs
      rw [hratio, hμ_eq, variance_const_mul,
        variance_sq_gaussianReal_zero ⟨(2 * gaussianHolderRate 1 2 p q s)⁻¹, _⟩]
      change (-(2 * 2 - 1 * 2 : ℝ)) ^ 2 * (2 * ((2 * A)⁻¹) ^ 2) = _
      field_simp [hA_pos.ne']
    rw [hvar_s]
    have hden : 2 * A ^ 2 ≤ 36 := by nlinarith [hA_pos.le, hA_le]
    have hnum : (2 * 2 - 1 * 2 : ℝ) ^ 2 = 4 := by norm_num
    rw [hnum, le_div_iff₀ (by positivity)]
    linarith
  have hquant := holder_quantitative_le_of_variance_ge hpq hf_nn hg_nn hfp_int hgq_int
    (by norm_num : (0 : ℝ) < 1 / 9) hvar_ge
  exact ⟨hpq, hf_nn, hg_nn, hfp_int, hgq_int, hfp_pos, hgq_pos, hfg_pos, hsupp, hrep, hquant⟩

end GaussianExample

end Papers.arxiv_2607_23255
