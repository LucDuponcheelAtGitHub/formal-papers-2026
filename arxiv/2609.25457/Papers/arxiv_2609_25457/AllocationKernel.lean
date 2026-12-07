module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2609_25457.Constants

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.BetaPrime.Basic

/-!
# Allocation Kernels, Euler–Beta Moments, and Kernel Integral Asymptotics

Formalizes the allocation kernels $h_s(v) = (1 + v^s)^{-1}$ and $g_s(v) = \log(1 + v^{-s})$,
their pointwise bounds, derivatives, integrability, exact zeroth and first logarithmic moments via
Euler's beta integral, Euler's reflection formula, differentiation under the integral sign, and
integration by parts, together with the unified regularity predicate `KernelSpec` and the
asymptotic expansion of $\int_{\sqrt{T}}^\infty f(x / T) / \log x\,dx$, from Section 4.2 of
Francesco Cellarosi, *Density of large holes among power-free lattice points*
(`arXiv:2609.25457v2`, `power_free_lattice_holes_v56.tex`),
under standard Lean axioms.

## Main declarations

- **Kernels**: `allocKernelH`, `allocKernelH_def`, `allocKernelG`, `allocKernelG_def`,
  `allocKernelH_div_eq`, `allocKernelG_div_eq`, `allocKernelH_pos`, `allocKernelH_le_one`,
  `allocKernelH_le_rpow_neg`, `allocKernelG_pos`, `allocKernelG_le_rpow_neg`,
  `allocKernelG_le_log_two_sub_mul_log`, `hasDerivAt_allocKernelH`, `hasDerivAt_allocKernelG`.
- **Integrability**: `integrableOn_allocKernelH`, `integrableOn_allocKernelH_mul_log`,
  `integrableOn_allocKernelH_mul_log_sq`, `integrableOn_allocKernelG`,
  `integrableOn_allocKernelG_mul_log`, `integrableOn_allocKernelG_mul_log_sq`.
- **Moments**: `setIntegral_allocKernelH`, `setIntegral_allocKernelH_mul_log`,
  `setIntegral_allocKernelG`, `setIntegral_allocKernelG_mul_log`.
- **Regularity & integral asymptotic**: `KernelSpec`, `kernelSpec_allocKernelH`,
  `kernelSpec_allocKernelG`, `kernelSpec_antitoneOn`, `setIntegral_div_log_main_asymp`.

## Source correspondence

`power_free_lattice_holes_v56.tex`, Section 4.2 (lines 1872–2102):
- Kernel definitions and `\label{eq:allocation-kernel-integrability}`: `allocKernelH`,
  `allocKernelG`, `integrableOn_allocKernelH*`, `integrableOn_allocKernelG*`.
- `\label{eq:allocation-kernel-moments-h}` and `\label{eq:allocation-kernel-moments-g}`:
  `setIntegral_allocKernelH`, `setIntegral_allocKernelH_mul_log`, `setIntegral_allocKernelG`,
  `setIntegral_allocKernelG_mul_log`.
- Main integral expansion inside `\label{eq:allocation-prime-kernel}`:
  `setIntegral_div_log_main_asymp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter MeasureTheory Set
open scoped BigOperators Topology

section KernelDefs

/-- The mean-allocation kernel $h_s(v) = (1 + v^s)^{-1}$ for $v > 0$. -/
noncomputable def allocKernelH (s v : ℝ) : ℝ := (1 + v ^ s)⁻¹

/-- Unfolding lemma for `allocKernelH`. -/
theorem allocKernelH_def (s v : ℝ) : allocKernelH s v = (1 + v ^ s)⁻¹ := by rfl

/-- The log-partition allocation kernel $g_s(v) = \log(1 + v^{-s})$ for $v > 0$. -/
noncomputable def allocKernelG (s v : ℝ) : ℝ := Real.log (1 + v ^ (-s))

/-- Unfolding lemma for `allocKernelG`. -/
theorem allocKernelG_def (s v : ℝ) : allocKernelG s v = Real.log (1 + v ^ (-s)) := by rfl

/-- Algebraic rewriting of `allocKernelH s (p / T)` as `T ^ s / (p ^ s + T ^ s)`. -/
theorem allocKernelH_div_eq {s T p : ℝ} (hT : 0 < T) (hp : 0 < p) :
    allocKernelH s (p / T) = T ^ s / (p ^ s + T ^ s) := by
  rw [allocKernelH_def, Real.div_rpow hp.le hT.le]
  have hTs : 0 < T ^ s := Real.rpow_pos_of_pos hT s
  have hden : 0 < p ^ s + T ^ s := add_pos (Real.rpow_pos_of_pos hp s) hTs
  field_simp [hTs.ne', hden.ne']; ring

/-- Algebraic rewriting of `allocKernelG s (p / T)` as `log(1 + (T / p) ^ s)`. -/
theorem allocKernelG_div_eq {s T p : ℝ} (hT : 0 < T) (hp : 0 < p) :
    allocKernelG s (p / T) = Real.log (1 + (T / p) ^ s) := by
  rw [allocKernelG_def, Real.rpow_neg (div_nonneg hp.le hT.le),
    Real.div_rpow hp.le hT.le, inv_div, Real.div_rpow hT.le hp.le]

end KernelDefs

section KernelIntegrability

private lemma log_le_rpow_div {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) : Real.log v ≤ v ^ ε / ε := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv ε)
  rw [Real.log_rpow hv] at h1; exact (le_div_iff₀ hε).mpr (by linarith)

private lemma abs_log_le_rpow_inv_div {v ε : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (hε : 0 < ε) :
    |Real.log v| ≤ v ^ (-ε) / ε := by
  rw [abs_of_nonpos (Real.log_nonpos hv0.le hv1)]
  have h := log_le_rpow_div (inv_pos.mpr hv0) hε
  rwa [Real.log_inv, Real.inv_rpow hv0.le, ← Real.rpow_neg hv0.le] at h

private lemma abs_log_le_rpow_div_of_one_le {v ε : ℝ} (hv1 : 1 ≤ v) (hε : 0 < ε) :
    |Real.log v| ≤ v ^ ε / ε := by
  rw [abs_of_nonneg (Real.log_nonneg hv1)]
  exact log_le_rpow_div (zero_lt_one.trans_le hv1) hε

/-- Strict positivity of `allocKernelH s v` for `v > 0`. -/
theorem allocKernelH_pos {s v : ℝ} (hv : 0 < v) : 0 < allocKernelH s v := by
  rw [allocKernelH_def]; positivity [Real.rpow_pos_of_pos hv s]

/-- Upper bound `allocKernelH s v ≤ 1` for `v > 0`. -/
theorem allocKernelH_le_one {s v : ℝ} (hv : 0 < v) : allocKernelH s v ≤ 1 := by
  rw [allocKernelH_def]; exact inv_le_one_of_one_le₀ (by linarith [Real.rpow_pos_of_pos hv s])

/-- Power-decay bound `allocKernelH s v ≤ v ^ (-s)` for `v > 0`. -/
theorem allocKernelH_le_rpow_neg {s v : ℝ} (hv : 0 < v) : allocKernelH s v ≤ v ^ (-s) := by
  rw [allocKernelH_def, Real.rpow_neg hv.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hv s) (by linarith)

/-- Strict positivity of `allocKernelG s v` for `v > 0`. -/
theorem allocKernelG_pos {s v : ℝ} (hv : 0 < v) : 0 < allocKernelG s v := by
  rw [allocKernelG_def]; exact Real.log_pos (by linarith [Real.rpow_pos_of_pos hv (-s)])

/-- Power-decay bound `allocKernelG s v ≤ v ^ (-s)` for `v > 0`. -/
theorem allocKernelG_le_rpow_neg {s v : ℝ} (hv : 0 < v) : allocKernelG s v ≤ v ^ (-s) := by
  rw [allocKernelG_def]; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + v ^ (-s))]

/-- Logarithmic growth bound `allocKernelG s v ≤ log 2 + s * |log v|` on `(0, 1]`. -/
theorem allocKernelG_le_log_two_sub_mul_log {s v : ℝ} (hs : 0 < s) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    allocKernelG s v ≤ Real.log 2 + s * |Real.log v| := by
  rw [allocKernelG_def]
  have h1 : (1 : ℝ) ≤ v ^ (-s) := by
    rw [Real.rpow_neg hv0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hv0 s)).mpr (Real.rpow_le_one hv0.le hv1 hs.le)
  have h3 := Real.log_le_log (by positivity : 0 < 1 + v ^ (-s))
    (by linarith : 1 + v ^ (-s) ≤ 2 * v ^ (-s))
  rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hv0 (-s)).ne', Real.log_rpow hv0] at h3
  rw [abs_of_nonpos (Real.log_nonpos hv0.le hv1)]; linarith

/-- Pointwise derivative of `allocKernelH s` on `(0, ∞)`. -/
theorem hasDerivAt_allocKernelH {s v : ℝ} (hv : 0 < v) :
    HasDerivAt (allocKernelH s) (-s * v ^ (s - 1) / (1 + v ^ s) ^ 2) v := by
  have hpow : HasDerivAt (fun x : ℝ ↦ 1 + x ^ s) (0 + s * v ^ (s - 1)) v :=
    (hasDerivAt_const v (1 : ℝ)).add (Real.hasDerivAt_rpow_const (p := s) (Or.inl hv.ne'))
  have hinv := hpow.inv (by positivity : 0 < 1 + v ^ s).ne'
  rw [show ((fun x : ℝ ↦ 1 + x ^ s)⁻¹) = allocKernelH s from
    funext fun x ↦ (allocKernelH_def s x).symm] at hinv
  exact hinv.congr_deriv (by ring)

/-- Pointwise derivative `g_s'(v) = -s h_s(v) / v` of `allocKernelG s` on `(0, ∞)`. -/
theorem hasDerivAt_allocKernelG {s v : ℝ} (hv : 0 < v) :
    HasDerivAt (allocKernelG s) (-s * allocKernelH s v / v) v := by
  have hpow : HasDerivAt (fun x : ℝ ↦ 1 + x ^ (-s)) (0 + -s * v ^ (-s - 1)) v :=
    (hasDerivAt_const v (1 : ℝ)).add (Real.hasDerivAt_rpow_const (p := -s) (Or.inl hv.ne'))
  have hlog := hpow.log (by positivity [Real.rpow_pos_of_pos hv (-s)] : 0 < 1 + v ^ (-s)).ne'
  rw [show (fun x : ℝ ↦ Real.log (1 + x ^ (-s))) = allocKernelG s from
    funext fun x ↦ (allocKernelG_def s x).symm] at hlog
  refine hlog.congr_deriv ?_
  rw [allocKernelH_def, show -s - 1 = -(s + 1) by ring, Real.rpow_neg hv.le,
    Real.rpow_add hv, Real.rpow_one, Real.rpow_neg hv.le]
  have hvs : (0 : ℝ) < v ^ s := Real.rpow_pos_of_pos hv s
  field_simp [hv.ne', hvs.ne', (by linarith : (0 : ℝ) < 1 + v ^ s).ne']; ring

private lemma continuousOn_allocKernelH (s : ℝ) : ContinuousOn (allocKernelH s) (Ioi 0) :=
  fun _ hv ↦ (hasDerivAt_allocKernelH hv).continuousAt.continuousWithinAt

private lemma continuousOn_allocKernelG (s : ℝ) : ContinuousOn (allocKernelG s) (Ioi 0) :=
  fun _ hv ↦ (hasDerivAt_allocKernelG hv).continuousAt.continuousWithinAt

private lemma integrableOn_Ioi_of_bounds {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0))
    {α β C₁ C₂ : ℝ} (hα : -1 < α) (hβ : β < -1)
    (h_small : ∀ v ∈ Ioc (0 : ℝ) 1, |f v| ≤ C₁ * v ^ α)
    (h_large : ∀ v ∈ Ioi (1 : ℝ), |f v| ≤ C₂ * v ^ β) : IntegrableOn f (Ioi 0) := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]; refine IntegrableOn.union ?_ ?_
  · refine (((intervalIntegral.intervalIntegrable_rpow' hα).1).const_mul C₁).mono'
      ((hf_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    simpa [Real.norm_eq_abs] using h_small v hv
  · refine ((integrableOn_Ioi_rpow_of_lt hβ zero_lt_one).const_mul C₂).mono'
      ((hf_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simpa [Real.norm_eq_abs] using h_large v hv

private lemma integrableOn_rpow_mul_allocKernelH_mul_abs_log_pow {s a : ℝ}
    (ha0 : 0 < a) (has : a < s) (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ (a - 1) * allocKernelH s v * |Real.log v| ^ k) (Ioi 0) := by
  set ε : ℝ := min (a / (2 * (k + 1 : ℝ))) ((s - a) / (2 * (k + 1 : ℝ)))
  have hk : (0 : ℝ) < 2 * (k + 1 : ℝ) := by positivity
  have hε_pos : 0 < ε := lt_min (div_pos ha0 hk) (div_pos (sub_pos.mpr has) hk)
  have hkε_a : (k : ℝ) * ε < a := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg k)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hk]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hkε_sa : (k : ℝ) * ε < s - a := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg k)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hk]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hcont : ContinuousOn (fun v : ℝ ↦ v ^ (a - 1) * allocKernelH s v * |Real.log v| ^ k)
      (Ioi 0) :=
    ((continuousOn_id.rpow_const fun _ hv ↦ Or.inl (mem_Ioi.mp hv).ne').mul
      (continuousOn_allocKernelH s)).mul
      (((Real.continuousOn_log.mono fun _ hv ↦ (mem_Ioi.mp hv).ne').abs).pow k)
  refine integrableOn_Ioi_of_bounds hcont (α := a - 1 - (k : ℝ) * ε)
    (β := a - 1 - s + (k : ℝ) * ε) (C₁ := ε⁻¹ ^ k) (C₂ := ε⁻¹ ^ k)
    (by linarith) (by linarith) ?_ ?_
  · intro v hv
    have hv0 : 0 < v := hv.1
    rw [abs_of_nonneg
      (by positivity [Real.rpow_pos_of_pos hv0 (a - 1), allocKernelH_pos (s := s) hv0])]
    have hlog := pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_rpow_inv_div hv0 hv.2 hε_pos) k
    calc v ^ (a - 1) * allocKernelH s v * |Real.log v| ^ k
        ≤ v ^ (a - 1) * 1 * (v ^ (-ε) / ε) ^ k := by gcongr; exact allocKernelH_le_one hv0
      _ = ε⁻¹ ^ k * (v ^ (a - 1) * (v ^ (-ε)) ^ k) := by simp only [div_eq_mul_inv, mul_pow]; ring
      _ = ε⁻¹ ^ k * v ^ (a - 1 - (k : ℝ) * ε) := by
          rw [← Real.rpow_natCast (v ^ (-ε)) k, ← Real.rpow_mul hv0.le, ← Real.rpow_add hv0]
          congr 2; ring
  · intro v hv
    have hv0 : 0 < v := zero_lt_one.trans hv
    rw [abs_of_nonneg
      (by positivity [Real.rpow_pos_of_pos hv0 (a - 1), allocKernelH_pos (s := s) hv0])]
    have hlog := pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_rpow_div_of_one_le hv.le hε_pos) k
    calc v ^ (a - 1) * allocKernelH s v * |Real.log v| ^ k
        ≤ v ^ (a - 1) * v ^ (-s) * (v ^ ε / ε) ^ k := by
          gcongr; exact allocKernelH_le_rpow_neg hv0
      _ = ε⁻¹ ^ k * (v ^ (a - 1) * v ^ (-s) * (v ^ ε) ^ k) := by
          simp only [div_eq_mul_inv, mul_pow]; ring
      _ = ε⁻¹ ^ k * v ^ (a - 1 - s + (k : ℝ) * ε) := by
          rw [← Real.rpow_natCast (v ^ ε) k, ← Real.rpow_mul hv0.le, ← Real.rpow_add hv0,
            ← Real.rpow_add hv0]; congr 2; ring

private lemma integrableOn_allocKernelH_mul_log_pow {s : ℝ} (hs : 1 < s) (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ allocKernelH s v * (Real.log v) ^ k) (Ioi 0) := by
  have habs := integrableOn_rpow_mul_allocKernelH_mul_abs_log_pow zero_lt_one hs k
  have hcont : ContinuousOn (fun v : ℝ ↦ allocKernelH s v * (Real.log v) ^ k) (Ioi 0) :=
    (continuousOn_allocKernelH s).mul
      ((Real.continuousOn_log.mono fun _ hv ↦ (mem_Ioi.mp hv).ne').pow k)
  refine habs.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (allocKernelH_pos hv), abs_pow,
    show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, one_mul]

private lemma integrableOn_allocKernelG_mul_log_pow {s : ℝ} (hs : 1 < s) (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ allocKernelG s v * (Real.log v) ^ k) (Ioi 0) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  set ε : ℝ := min (1 / (2 * (k + 2 : ℝ))) ((s - 1) / (2 * (k + 2 : ℝ)))
  have hk : (0 : ℝ) < 2 * (k + 2 : ℝ) := by positivity
  have hε_pos : 0 < ε := lt_min (div_pos one_pos hk) (div_pos (sub_pos.mpr hs) hk)
  have hk1ε_lt1 : ((k + 1 : ℕ) : ℝ) * ε < 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hk]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hkε_s1 : (k : ℝ) * ε < s - 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg k)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hk]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hcont : ContinuousOn (fun v : ℝ ↦ allocKernelG s v * (Real.log v) ^ k) (Ioi 0) :=
    (continuousOn_allocKernelG s).mul
      ((Real.continuousOn_log.mono fun _ hv ↦ (mem_Ioi.mp hv).ne').pow k)
  refine integrableOn_Ioi_of_bounds hcont (α := -((k + 1 : ℕ) : ℝ) * ε)
    (β := -s + (k : ℝ) * ε) (C₁ := (Real.log 2 + s / ε) * ε⁻¹ ^ k) (C₂ := ε⁻¹ ^ k)
    (by linarith) (by linarith) ?_ ?_
  · intro v hv
    have hv0 : 0 < v := hv.1
    rw [abs_mul, abs_of_pos (allocKernelG_pos hv0), abs_pow]
    have hlog1 := abs_log_le_rpow_inv_div hv0 hv.2 hε_pos
    have hlogk := pow_le_pow_left₀ (abs_nonneg _) hlog1 k
    have h1le : (1 : ℝ) ≤ v ^ (-ε) := by
      rw [Real.rpow_neg hv0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hv0 ε)).mpr
        (Real.rpow_le_one hv0.le hv.2 hε_pos.le)
    have hg : allocKernelG s v ≤ (Real.log 2 + s / ε) * v ^ (-ε) := by
      have h0 := allocKernelG_le_log_two_sub_mul_log hs0 hv0 hv.2
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc allocKernelG s v
          ≤ Real.log 2 + s * (v ^ (-ε) / ε) := by
            linarith [mul_le_mul_of_nonneg_left hlog1 hs0.le]
        _ = Real.log 2 * 1 + (s / ε) * v ^ (-ε) := by ring
        _ ≤ Real.log 2 * v ^ (-ε) + (s / ε) * v ^ (-ε) := by gcongr
        _ = (Real.log 2 + s / ε) * v ^ (-ε) := by ring
    calc allocKernelG s v * |Real.log v| ^ k
        ≤ ((Real.log 2 + s / ε) * v ^ (-ε)) * (v ^ (-ε) / ε) ^ k := by gcongr
      _ = ((Real.log 2 + s / ε) * ε⁻¹ ^ k) * (v ^ (-ε) * (v ^ (-ε)) ^ k) := by
          simp only [div_eq_mul_inv, mul_pow]; ring
      _ = ((Real.log 2 + s / ε) * ε⁻¹ ^ k) * v ^ (-((k + 1 : ℕ) : ℝ) * ε) := by
          rw [← pow_succ', ← Real.rpow_natCast (v ^ (-ε)) (k + 1), ← Real.rpow_mul hv0.le]
          congr 2; ring
  · intro v hv
    have hv0 : 0 < v := zero_lt_one.trans hv
    rw [abs_mul, abs_of_pos (allocKernelG_pos hv0), abs_pow]
    have hlogk := pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_rpow_div_of_one_le hv.le hε_pos) k
    calc allocKernelG s v * |Real.log v| ^ k
        ≤ v ^ (-s) * (v ^ ε / ε) ^ k := by gcongr; exact allocKernelG_le_rpow_neg hv0
      _ = ε⁻¹ ^ k * (v ^ (-s) * (v ^ ε) ^ k) := by simp only [div_eq_mul_inv, mul_pow]; ring
      _ = ε⁻¹ ^ k * v ^ (-s + (k : ℝ) * ε) := by
          rw [← Real.rpow_natCast (v ^ ε) k, ← Real.rpow_mul hv0.le, ← Real.rpow_add hv0]
          congr 2; ring

/-- Integrability of `allocKernelH s` on `(0, ∞)` for `s > 1`. -/
theorem integrableOn_allocKernelH {s : ℝ} (hs : 1 < s) : IntegrableOn (allocKernelH s) (Ioi 0) := by
  simpa using integrableOn_allocKernelH_mul_log_pow hs 0

/-- Integrability of `v ↦ allocKernelH s v * log v` on `(0, ∞)` for `s > 1`. -/
theorem integrableOn_allocKernelH_mul_log {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun v : ℝ ↦ allocKernelH s v * Real.log v) (Ioi 0) := by
  simpa using integrableOn_allocKernelH_mul_log_pow hs 1

/-- Integrability of `v ↦ allocKernelH s v * (log v)^2` on `(0, ∞)` for `s > 1`. -/
theorem integrableOn_allocKernelH_mul_log_sq {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun v : ℝ ↦ allocKernelH s v * (Real.log v) ^ 2) (Ioi 0) :=
  integrableOn_allocKernelH_mul_log_pow hs 2

/-- Integrability of `allocKernelG s` on `(0, ∞)` for `s > 1`. -/
theorem integrableOn_allocKernelG {s : ℝ} (hs : 1 < s) : IntegrableOn (allocKernelG s) (Ioi 0) := by
  simpa using integrableOn_allocKernelG_mul_log_pow hs 0

/-- Integrability of `v ↦ allocKernelG s v * log v` on `(0, ∞)` for `s > 1`. -/
theorem integrableOn_allocKernelG_mul_log {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun v : ℝ ↦ allocKernelG s v * Real.log v) (Ioi 0) := by
  simpa using integrableOn_allocKernelG_mul_log_pow hs 1

/-- Integrability of `v ↦ allocKernelG s v * (log v)^2` on `(0, ∞)` for `s > 1`. -/
theorem integrableOn_allocKernelG_mul_log_sq {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun v : ℝ ↦ allocKernelG s v * (Real.log v) ^ 2) (Ioi 0) :=
  integrableOn_allocKernelG_mul_log_pow hs 2

end KernelIntegrability

section KernelMoments

private lemma setIntegral_betaPrime_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (1 + t) ^ (-α - β) = ProbabilityTheory.beta α β := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure hα hβ
  have hlint : ∫⁻ t, TauCeti.Probability.betaPrimePDF α β t = 1 := by
    have h1 := hprob.measure_univ
    rwa [TauCeti.Probability.betaPrimeMeasure_eq_withDensity,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hlint_Ioi : ∫⁻ t in Ioi (0 : ℝ), TauCeti.Probability.betaPrimePDF α β t = 1 := by
    have hsplit := lintegral_add_compl (μ := volume) (TauCeti.Probability.betaPrimePDF α β)
      (measurableSet_Iic (a := (0 : ℝ)))
    have hzero : ∫⁻ t in Iic (0 : ℝ), TauCeti.Probability.betaPrimePDF α β t = 0 :=
      setLIntegral_eq_zero measurableSet_Iic fun _ ht ↦ by
        simp [TauCeti.Probability.betaPrimePDF_eq_ofReal,
          TauCeti.Probability.betaPrimePDFReal_of_nonpos ht]
    rw [hzero, zero_add, compl_Iic] at hsplit; exact hsplit.trans hlint
  have hint_real : ∫ t in Ioi (0 : ℝ), TauCeti.Probability.betaPrimePDFReal α β t = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t ↦ TauCeti.Probability.betaPrimePDFReal_nonneg α β t)
      (TauCeti.Probability.measurable_betaPrimePDFReal α β).aestronglyMeasurable,
      setLIntegral_congr_fun measurableSet_Ioi
        (fun t _ ↦ (TauCeti.Probability.betaPrimePDF_eq_ofReal α β t).symm),
      hlint_Ioi, ENNReal.toReal_one]
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun _ ht ↦ TauCeti.Probability.betaPrimePDFReal_of_pos hα hβ ht), integral_div] at hint_real
  exact (div_eq_one_iff_eq (ProbabilityTheory.beta_pos hα hβ).ne').mp hint_real

private lemma setIntegral_rpow_mul_allocKernelH {s a : ℝ} (ha0 : 0 < a) (has : a < s) :
    ∫ v in Ioi (0 : ℝ), v ^ (a - 1) * allocKernelH s v =
      Real.pi / (s * Real.sin (Real.pi * a / s)) := by
  have hs0 : 0 < s := ha0.trans has
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ ↦ t ^ (a / s - 1) * (1 + t) ^ (-(1 : ℝ))) hs0
  have hbeta : ∫ t in Ioi (0 : ℝ), t ^ (a / s - 1) * (1 + t) ^ (-(1 : ℝ)) =
      Real.pi / Real.sin (Real.pi * (a / s)) := by
    have hbp := setIntegral_betaPrime_rpow (div_pos ha0 hs0)
      (sub_pos.mpr ((div_lt_one hs0).mpr has))
    rwa [show -(a / s) - (1 - a / s) = -1 by ring, ProbabilityTheory.beta, add_sub_cancel,
      Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub] at hbp
  have hlhs : ∫ v in Ioi (0 : ℝ),
      (s * v ^ (s - 1)) • ((v ^ s) ^ (a / s - 1) * (1 + v ^ s) ^ (-(1 : ℝ))) =
      s * ∫ v in Ioi (0 : ℝ), v ^ (a - 1) * allocKernelH s v := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv
    simp only [smul_eq_mul, allocKernelH_def, Real.rpow_neg_one]
    rw [← Real.rpow_mul hv0.le, show s * (a / s - 1) = a - s by field_simp [hs0.ne'],
      mul_assoc, ← mul_assoc (v ^ (s - 1)), ← Real.rpow_add hv0,
      show s - 1 + (a - s) = a - 1 by ring]
  rw [hlhs, hbeta, show Real.pi * (a / s) = Real.pi * a / s by ring] at hsub
  calc ∫ v in Ioi (0 : ℝ), v ^ (a - 1) * allocKernelH s v
      = (s * ∫ v in Ioi (0 : ℝ), v ^ (a - 1) * allocKernelH s v) / s :=
        (mul_div_cancel_left₀ _ hs0.ne').symm
    _ = (Real.pi / Real.sin (Real.pi * a / s)) / s := by rw [hsub]
    _ = Real.pi / (s * Real.sin (Real.pi * a / s)) := by rw [div_div, mul_comm s]

/-- Exact zero-th moment of `allocKernelH`: $\int_0^\infty (1 + v^s)^{-1}\,dv = I_s$. -/
theorem setIntegral_allocKernelH {s : ℝ} (hs : 1 < s) :
    ∫ v in Ioi (0 : ℝ), allocKernelH s v = Iconst s := by
  rw [Iconst_def]; simpa [mul_one] using setIntegral_rpow_mul_allocKernelH zero_lt_one hs

private lemma hasDerivAt_pi_div_mul_sin {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun a : ℝ ↦ Real.pi / (s * Real.sin (Real.pi * a / s)))
      (-Iconst s * bconst s) 1 := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsin_pos : 0 < Real.sin (Real.pi / s) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hs0) (div_lt_self Real.pi_pos hs)
  have hlin : HasDerivAt (fun a : ℝ ↦ Real.pi * a / s) (Real.pi / s) 1 := by
    simpa [mul_div_assoc'] using ((hasDerivAt_id' (1 : ℝ)).const_mul
      (Real.pi / s)).congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by ring)
  have hden_ne : s * Real.sin (Real.pi * 1 / s) ≠ 0 := by
    rw [mul_one]; exact (mul_pos hs0 hsin_pos).ne'
  refine ((hasDerivAt_const (1 : ℝ) Real.pi).div (hlin.sin.const_mul s) hden_ne).congr_deriv ?_
  rw [mul_one, Iconst_def, bconst_def, Real.cot_eq_cos_div_sin]
  field_simp [hs0.ne', hsin_pos.ne']; ring

/-- Exact first logarithmic moment of `allocKernelH`:
$\int_0^\infty (1 + v^s)^{-1} \log v\,dv = -I_s b_s$. -/
theorem setIntegral_allocKernelH_mul_log {s : ℝ} (hs : 1 < s) :
    ∫ v in Ioi (0 : ℝ), allocKernelH s v * Real.log v = -Iconst s * bconst s := by
  set δ : ℝ := min (1 / 2) ((s - 1) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_lts : δ < s - 1 := (min_le_right _ _).trans_lt (by linarith)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun a v ↦ v ^ (a - 1) * allocKernelH s v
  let F' : ℝ → ℝ → ℝ := fun a v ↦ v ^ (a - 1) * allocKernelH s v * Real.log v
  let bound : ℝ → ℝ := fun v ↦
    (v ^ ((1 - δ) - 1) * allocKernelH s v + v ^ ((1 + δ) - 1) * allocKernelH s v) * |Real.log v|
  have hbound_int : Integrable bound μ := by
    have h1 := integrableOn_rpow_mul_allocKernelH_mul_abs_log_pow (s := s)
      (by linarith) (by linarith : 1 - δ < s) 1
    have h2 := integrableOn_rpow_mul_allocKernelH_mul_abs_log_pow (s := s)
      (by linarith) (by linarith : 1 + δ < s) 1
    exact (h1.add h2).congr (ae_of_all _ fun _ ↦ by simp only [bound, Pi.add_apply, pow_one]; ring)
  have hF_meas : ∀ᶠ a in 𝓝 (1 : ℝ), AEStronglyMeasurable (F a) μ :=
    Eventually.of_forall fun _ ↦
      ((continuousOn_id.rpow_const fun _ hv ↦ Or.inl (mem_Ioi.mp hv).ne').mul
        (continuousOn_allocKernelH s)).aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F 1) μ :=
    (integrableOn_allocKernelH hs).congr_fun (fun _ _ ↦ by simp [F]) measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' 1) μ :=
    (((continuousOn_id.rpow_const fun _ hv ↦ Or.inl (mem_Ioi.mp hv).ne').mul
      (continuousOn_allocKernelH s)).mul
      (Real.continuousOn_log.mono fun _ hv ↦ (mem_Ioi.mp hv).ne')).aestronglyMeasurable
      measurableSet_Ioi
  have h_bound : ∀ᵐ v ∂μ, ∀ a ∈ Ioo (1 - δ) (1 + δ), ‖F' a v‖ ≤ bound v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv a ha
    have hv0 : 0 < v := hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv0 _),
      abs_of_pos (allocKernelH_pos hv0)]
    have hrpow : v ^ (a - 1) ≤ v ^ (1 - δ - 1) + v ^ (1 + δ - 1) := by
      rcases le_or_gt v 1 with hv1 | hv1
      · linarith [Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (by linarith [ha.1] : 1 - δ - 1 ≤ a - 1),
          Real.rpow_pos_of_pos hv0 (1 + δ - 1)]
      · linarith [Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith [ha.2] : a - 1 ≤ 1 + δ - 1),
          Real.rpow_pos_of_pos hv0 (1 - δ - 1)]
    dsimp only [bound]
    nlinarith [mul_nonneg (allocKernelH_pos (s := s) hv0).le (abs_nonneg (Real.log v))]
  have h_diff : ∀ᵐ v ∂μ, ∀ a ∈ Ioo (1 - δ) (1 + δ), HasDerivAt (F · v) (F' a v) a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv a _
    have hexp : HasDerivAt (fun x : ℝ ↦ v ^ (x - 1)) (v ^ (a - 1) * Real.log v) a := by
      simpa [Function.comp_def] using (Real.hasStrictDerivAt_const_rpow hv (a - 1)).hasDerivAt.comp
        a ((hasDerivAt_id' a).sub_const 1)
    exact (hexp.mul_const (allocKernelH s v)).congr_deriv (by dsimp only [F']; ring)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ))
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hcongr : (fun a : ℝ ↦ ∫ v, F a v ∂μ) =ᶠ[𝓝 (1 : ℝ)]
      fun a : ℝ ↦ Real.pi / (s * Real.sin (Real.pi * a / s)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ)] with a ha
    exact setIntegral_rpow_mul_allocKernelH (by linarith [ha.1]) (by linarith [ha.2])
  simpa [F', μ] using
    (hderiv.congr_of_eventuallyEq hcongr.symm).unique (hasDerivAt_pi_div_mul_sin hs)

private lemma tendsto_rpow_half_nhdsGT_zero :
    Tendsto (fun v : ℝ ↦ v ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Real.continuousAt_rpow_const 0 (1 / 2)
    (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_allocKernelG_nhdsGT_zero {s : ℝ} (hs : 1 < s) :
    Tendsto (fun v : ℝ ↦ v * allocKernelG s v) (𝓝[>] 0) (𝓝 0) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using
    tendsto_rpow_half_nhdsGT_zero.const_mul (Real.log 2 + 2 * s))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
  have hv0 : 0 < v := hv.1
  have hlog : |Real.log v| ≤ 2 * v ^ (-(1 / 2 : ℝ)) := by
    linarith [abs_log_le_rpow_inv_div hv0 hv.2.le (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1le : (1 : ℝ) ≤ v ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hv0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hv0 _)).mpr
      (Real.rpow_le_one hv0.le hv.2.le (by norm_num))
  have hg : allocKernelG s v ≤ (Real.log 2 + 2 * s) * v ^ (-(1 / 2 : ℝ)) := by
    calc allocKernelG s v ≤ Real.log 2 * 1 + 2 * s * v ^ (-(1 / 2 : ℝ)) := by
          linarith [allocKernelG_le_log_two_sub_mul_log hs0 hv0 hv.2.le,
            mul_le_mul_of_nonneg_left hlog hs0.le]
      _ ≤ Real.log 2 * v ^ (-(1 / 2 : ℝ)) + 2 * s * v ^ (-(1 / 2 : ℝ)) := by
          have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two; gcongr
      _ = (Real.log 2 + 2 * s) * v ^ (-(1 / 2 : ℝ)) := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hv0, abs_of_pos (allocKernelG_pos hv0)]
  calc v * allocKernelG s v ≤ v ^ (1 : ℝ) * ((Real.log 2 + 2 * s) * v ^ (-(1 / 2 : ℝ))) := by
        rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hg hv0.le
    _ = (Real.log 2 + 2 * s) * (v ^ (1 : ℝ) * v ^ (-(1 / 2 : ℝ))) := by ring
    _ = (Real.log 2 + 2 * s) * v ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hv0]; norm_num

private lemma tendsto_mul_allocKernelG_atTop {s : ℝ} (hs : 1 < s) :
    Tendsto (fun v : ℝ ↦ v * allocKernelG s v) atTop (𝓝 0) := by
  have hpow : Tendsto (fun v : ℝ ↦ v ^ (1 - s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < s - 1)).congr fun v ↦ by congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    exact (mul_pos hv (allocKernelG_pos hv)).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    calc v * allocKernelG s v ≤ v ^ (1 : ℝ) * v ^ (-s) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (allocKernelG_le_rpow_neg hv) hv.le
      _ = v ^ (1 - s) := by rw [← Real.rpow_add hv, sub_eq_add_neg]

private lemma tendsto_mul_log_sub_mul_allocKernelG_nhdsGT_zero {s : ℝ} (hs : 1 < s) :
    Tendsto (fun v : ℝ ↦ (v * Real.log v - v) * allocKernelG s v) (𝓝[>] 0) (𝓝 0) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using
    tendsto_rpow_half_nhdsGT_zero.const_mul (5 * (Real.log 2 + 4 * s)))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
  have hv0 : 0 < v := hv.1
  have hlog : |Real.log v| ≤ 4 * v ^ (-(1 / 4 : ℝ)) := by
    linarith [abs_log_le_rpow_inv_div hv0 hv.2.le (by norm_num : (0 : ℝ) < 1 / 4)]
  have h1le : (1 : ℝ) ≤ v ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hv0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hv0 _)).mpr
      (Real.rpow_le_one hv0.le hv.2.le (by norm_num))
  have h1 : |v * Real.log v - v| ≤ 5 * v ^ (3 / 4 : ℝ) := by
    calc |v * Real.log v - v| ≤ |v * Real.log v| + |v| := abs_sub _ _
      _ = v * |Real.log v| + v := by rw [abs_mul, abs_of_pos hv0]
      _ ≤ v * (4 * v ^ (-(1 / 4 : ℝ))) + v * v ^ (-(1 / 4 : ℝ)) := by
          gcongr; exact le_mul_of_one_le_right hv0.le h1le
      _ = 5 * (v ^ (1 : ℝ) * v ^ (-(1 / 4 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 5 * v ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hv0]; norm_num
  have h2 : allocKernelG s v ≤ (Real.log 2 + 4 * s) * v ^ (-(1 / 4 : ℝ)) := by
    calc allocKernelG s v ≤ Real.log 2 * 1 + 4 * s * v ^ (-(1 / 4 : ℝ)) := by
          linarith [allocKernelG_le_log_two_sub_mul_log hs0 hv0 hv.2.le,
            mul_le_mul_of_nonneg_left hlog hs0.le]
      _ ≤ Real.log 2 * v ^ (-(1 / 4 : ℝ)) + 4 * s * v ^ (-(1 / 4 : ℝ)) := by
          have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two; gcongr
      _ = (Real.log 2 + 4 * s) * v ^ (-(1 / 4 : ℝ)) := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (allocKernelG_pos hv0)]
  calc |v * Real.log v - v| * allocKernelG s v
      ≤ (5 * v ^ (3 / 4 : ℝ)) * ((Real.log 2 + 4 * s) * v ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul h1 h2 (allocKernelG_pos hv0).le (by positivity)
    _ = (5 * (Real.log 2 + 4 * s)) * (v ^ (3 / 4 : ℝ) * v ^ (-(1 / 4 : ℝ))) := by ring
    _ = (5 * (Real.log 2 + 4 * s)) * v ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hv0]; norm_num

private lemma tendsto_mul_log_sub_mul_allocKernelG_atTop {s : ℝ} (hs : 1 < s) :
    Tendsto (fun v : ℝ ↦ (v * Real.log v - v) * allocKernelG s v) atTop (𝓝 0) := by
  set ε : ℝ := (s - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  refine squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop hε).const_mul (ε⁻¹ + 1))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv1
  have hv0 : 0 < v := zero_lt_one.trans_le hv1
  have hlog : |Real.log v| ≤ v ^ ε / ε := abs_log_le_rpow_div_of_one_le hv1 hε
  have h1le : (1 : ℝ) ≤ v ^ ε := Real.one_le_rpow hv1 hε.le
  have h1 : |v * Real.log v - v| ≤ (ε⁻¹ + 1) * v ^ (1 + ε) := by
    calc |v * Real.log v - v| ≤ |v * Real.log v| + |v| := abs_sub _ _
      _ = v * |Real.log v| + v := by rw [abs_mul, abs_of_pos hv0]
      _ ≤ v * (v ^ ε / ε) + v * v ^ ε := by gcongr; exact le_mul_of_one_le_right hv0.le h1le
      _ = (ε⁻¹ + 1) * (v ^ (1 : ℝ) * v ^ ε) := by rw [Real.rpow_one, div_eq_mul_inv]; ring
      _ = (ε⁻¹ + 1) * v ^ (1 + ε) := by rw [← Real.rpow_add hv0]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (allocKernelG_pos hv0)]
  calc |v * Real.log v - v| * allocKernelG s v
      ≤ ((ε⁻¹ + 1) * v ^ (1 + ε)) * v ^ (-s) :=
        mul_le_mul h1 (allocKernelG_le_rpow_neg hv0) (allocKernelG_pos hv0).le (by positivity)
    _ = (ε⁻¹ + 1) * (v ^ (1 + ε) * v ^ (-s)) := by ring
    _ = (ε⁻¹ + 1) * v ^ (-ε) := by rw [← Real.rpow_add hv0]; congr 2; dsimp only [ε]; ring

/-- Exact zero-th moment of `allocKernelG`: $\int_0^\infty \log(1 + v^{-s})\,dv = s I_s$. -/
theorem setIntegral_allocKernelG {s : ℝ} (hs : 1 < s) :
    ∫ v in Ioi (0 : ℝ), allocKernelG s v = s * Iconst s := by
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (u := fun v : ℝ ↦ allocKernelG s v) (u' := fun v : ℝ ↦ -s * allocKernelH s v / v)
    (v := fun v : ℝ ↦ v) (v' := fun _ : ℝ ↦ (1 : ℝ)) (a' := 0) (b' := 0)
    (fun _ hv ↦ hasDerivAt_allocKernelG hv) (fun v _ ↦ hasDerivAt_id v)
    (by simpa [Pi.mul_def] using integrableOn_allocKernelG hs)
    (IntegrableOn.congr_fun ((integrableOn_allocKernelH hs).const_mul (-s))
      (fun v hv ↦ by simp only [Pi.mul_def]; field_simp [(mem_Ioi.mp hv).ne']) measurableSet_Ioi)
    (by simpa [Pi.mul_def, mul_comm] using tendsto_mul_allocKernelG_nhdsGT_zero hs)
    (by simpa [Pi.mul_def, mul_comm] using tendsto_mul_allocKernelG_atTop hs)
  have hrhs : ∫ v in Ioi (0 : ℝ), (-s * allocKernelH s v / v) * v =
      -(s * ∫ v in Ioi (0 : ℝ), allocKernelH s v) := by
    rw [← integral_const_mul, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hv ↦ by field_simp [(mem_Ioi.mp hv).ne']
  simp only [mul_one, sub_zero, zero_sub] at hibp
  rw [hibp, hrhs, neg_neg, setIntegral_allocKernelH hs]

/-- Exact first logarithmic moment of `allocKernelG`:
$\int_0^\infty \log(1 + v^{-s}) \log v\,dv = -s I_s (1 + b_s)$. -/
theorem setIntegral_allocKernelG_mul_log {s : ℝ} (hs : 1 < s) :
    ∫ v in Ioi (0 : ℝ), allocKernelG s v * Real.log v = -s * Iconst s * (1 + bconst s) := by
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (u := fun v : ℝ ↦ allocKernelG s v) (u' := fun v : ℝ ↦ -s * allocKernelH s v / v)
    (v := fun v : ℝ ↦ v * Real.log v - v) (v' := fun v : ℝ ↦ Real.log v) (a' := 0) (b' := 0)
    (fun _ hv ↦ hasDerivAt_allocKernelG hv)
    (fun v hv ↦ by
      have hv0 : v ≠ 0 := (mem_Ioi.mp hv).ne'
      exact (((hasDerivAt_id v).mul (Real.hasDerivAt_log hv0)).sub
        (hasDerivAt_id v)).congr_deriv (by dsimp only [id_eq]; field_simp [hv0]; ring))
    (by simpa [Pi.mul_def] using integrableOn_allocKernelG_mul_log hs)
    (IntegrableOn.congr_fun (((integrableOn_allocKernelH_mul_log hs).sub
      (integrableOn_allocKernelH hs)).const_mul (-s))
      (fun v hv ↦ by simp only [Pi.mul_def, Pi.sub_apply]; field_simp [(mem_Ioi.mp hv).ne'])
      measurableSet_Ioi)
    (by simpa [Pi.mul_def, mul_comm] using tendsto_mul_log_sub_mul_allocKernelG_nhdsGT_zero hs)
    (by simpa [Pi.mul_def, mul_comm] using tendsto_mul_log_sub_mul_allocKernelG_atTop hs)
  have hrhs : ∫ v in Ioi (0 : ℝ), (-s * allocKernelH s v / v) * (v * Real.log v - v) =
      -(s * ((∫ v in Ioi (0 : ℝ), allocKernelH s v * Real.log v) -
        ∫ v in Ioi (0 : ℝ), allocKernelH s v)) := by
    rw [← integral_sub (integrableOn_allocKernelH_mul_log hs) (integrableOn_allocKernelH hs),
      ← integral_const_mul, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hv ↦ by field_simp [(mem_Ioi.mp hv).ne']
  simp only [sub_zero, zero_sub] at hibp
  rw [hibp, hrhs, neg_neg, setIntegral_allocKernelH_mul_log hs, setIntegral_allocKernelH hs]; ring

end KernelMoments

section KernelRegularity

/-- Unified regularity, monotonicity, decay, and integrability predicate satisfied by both
allocation kernels `allocKernelH s` and `allocKernelG s`. -/
structure KernelSpec (s : ℝ) (f f' : ℝ → ℝ) : Prop where
  /-- Nonnegativity on `(0, ∞)`. -/
  nonneg : ∀ {v : ℝ}, 0 < v → 0 ≤ f v
  /-- Pointwise derivative on `(0, ∞)`. -/
  hasDeriv : ∀ {v : ℝ}, 0 < v → HasDerivAt f (f' v) v
  /-- Nonpositivity of the derivative on `(0, ∞)`. -/
  deriv_nonpos : ∀ {v : ℝ}, 0 < v → f' v ≤ 0
  /-- Logarithmic growth bound near `0`. -/
  bound_small : ∃ A > 0, ∀ {v : ℝ}, 0 < v → v ≤ 1 → f v ≤ A * (1 + |Real.log v|)
  /-- Power decay bound near `∞`. -/
  bound_large : ∃ B > 0, ∀ {v : ℝ}, 1 ≤ v → f v ≤ B * v ^ (-s)
  /-- Derivative domination by `v⁻¹ * allocKernelH s v`. -/
  deriv_bound : ∃ D > 0, ∀ {v : ℝ}, 0 < v → |f' v| ≤ D * (v⁻¹ * allocKernelH s v)
  /-- Integrability of `f` on `(0, ∞)`. -/
  int_f : IntegrableOn f (Ioi 0)
  /-- Integrability of `v ↦ f v * log v` on `(0, ∞)`. -/
  int_f_log : IntegrableOn (fun v : ℝ ↦ f v * Real.log v) (Ioi 0)
  /-- Integrability of `v ↦ f v * (log v)^2` on `(0, ∞)`. -/
  int_f_log_sq : IntegrableOn (fun v : ℝ ↦ f v * (Real.log v) ^ 2) (Ioi 0)

/-- The mean-allocation kernel `allocKernelH s` satisfies `KernelSpec`. -/
theorem kernelSpec_allocKernelH {s : ℝ} (hs : 1 < s) :
    KernelSpec s (allocKernelH s) (fun v ↦ -s * v ^ (s - 1) / (1 + v ^ s) ^ 2) where
  nonneg hv := (allocKernelH_pos hv).le
  hasDeriv hv := hasDerivAt_allocKernelH hv
  deriv_nonpos := fun {v} hv ↦ by
    have hs0 : 0 < s := zero_lt_one.trans hs
    have h1 : 0 ≤ s * v ^ (s - 1) := by positivity [Real.rpow_pos_of_pos hv (s - 1)]
    rw [show -s * v ^ (s - 1) / (1 + v ^ s) ^ 2 = -(s * v ^ (s - 1) / (1 + v ^ s) ^ 2) by ring]
    exact neg_nonpos.mpr (div_nonneg h1 (sq_nonneg _))
  bound_small := ⟨1, one_pos, fun {v} hv _ ↦ by
    linarith [allocKernelH_le_one (s := s) hv, abs_nonneg (Real.log v)]⟩
  bound_large := ⟨1, one_pos, fun hv1 ↦ by
    simpa using allocKernelH_le_rpow_neg (s := s) (zero_lt_one.trans_le hv1)⟩
  deriv_bound := ⟨s, zero_lt_one.trans hs, fun {v} hv ↦ by
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hvs : 0 < v ^ s := Real.rpow_pos_of_pos hv s
    have h1vs : 0 < 1 + v ^ s := by linarith
    have hv_split : v ^ (s - 1) = v⁻¹ * v ^ s := by
      rw [sub_eq_add_neg, Real.rpow_add hv, Real.rpow_neg_one]; ring
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hs0, abs_of_pos (Real.rpow_pos_of_pos hv _),
      abs_of_pos (sq_pos_of_pos h1vs), allocKernelH_def, hv_split]
    have hfrac : v ^ s / (1 + v ^ s) ^ 2 ≤ (1 + v ^ s)⁻¹ := by
      rw [div_le_iff₀ (sq_pos_of_pos h1vs)]
      have : (1 + v ^ s)⁻¹ * (1 + v ^ s) ^ 2 = 1 + v ^ s := by field_simp [h1vs.ne']
      linarith
    calc s * (v⁻¹ * v ^ s) / (1 + v ^ s) ^ 2 = s * v⁻¹ * (v ^ s / (1 + v ^ s) ^ 2) := by ring
      _ ≤ s * v⁻¹ * (1 + v ^ s)⁻¹ := by gcongr
      _ = s * (v⁻¹ * (1 + v ^ s)⁻¹) := by ring⟩
  int_f := integrableOn_allocKernelH hs
  int_f_log := integrableOn_allocKernelH_mul_log hs
  int_f_log_sq := integrableOn_allocKernelH_mul_log_sq hs

/-- The log-partition allocation kernel `allocKernelG s` satisfies `KernelSpec`. -/
theorem kernelSpec_allocKernelG {s : ℝ} (hs : 1 < s) :
    KernelSpec s (allocKernelG s) (fun v ↦ -s * allocKernelH s v / v) where
  nonneg hv := (allocKernelG_pos hv).le
  hasDeriv hv := hasDerivAt_allocKernelG hv
  deriv_nonpos := fun {v} hv ↦ by
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [show -s * allocKernelH s v / v = -(s * allocKernelH s v / v) by ring]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hs0.le (allocKernelH_pos hv).le) hv.le)
  bound_small := ⟨s + Real.log 2, by positivity [zero_lt_one.trans hs, Real.log_nonneg one_le_two],
    fun {v} hv0 hv1 ↦ by
      have hg := allocKernelG_le_log_two_sub_mul_log (zero_lt_one.trans hs) hv0 hv1
      nlinarith [abs_nonneg (Real.log v), Real.log_nonneg one_le_two, zero_lt_one.trans hs]⟩
  bound_large := ⟨1, one_pos, fun hv1 ↦ by
    simpa using allocKernelG_le_rpow_neg (s := s) (zero_lt_one.trans_le hv1)⟩
  deriv_bound := ⟨s, zero_lt_one.trans hs, fun {v} hv ↦ by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (zero_lt_one.trans hs),
      abs_of_pos (allocKernelH_pos hv), abs_of_pos hv, div_eq_mul_inv]; exact le_of_eq (by ring)⟩
  int_f := integrableOn_allocKernelG hs
  int_f_log := integrableOn_allocKernelG_mul_log hs
  int_f_log_sq := integrableOn_allocKernelG_mul_log_sq hs

/-- Any kernel satisfying `KernelSpec` is antitone on `(0, ∞)`. -/
theorem kernelSpec_antitoneOn {s : ℝ} {f f' : ℝ → ℝ} (hf : KernelSpec s f f') :
    AntitoneOn f (Ioi 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun _ hv ↦ (hf.hasDeriv hv).continuousAt.continuousWithinAt)
    (fun _ hv ↦ (hf.hasDeriv (by simpa [interior_Ioi] using hv)).hasDerivWithinAt)
    (fun _ hv ↦ hf.deriv_nonpos (by simpa [interior_Ioi] using hv))

private lemma four_le_sqrt_of_sixteen_le {T : ℝ} (hT : 16 ≤ T) : 4 ≤ √T := by
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

private lemma one_le_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h4 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma log_pow_le_const_mul_sqrt {T : ℝ} (hT : 1 ≤ T) (k : ℕ) (hk : 1 ≤ k) :
    (Real.log T) ^ k ≤ (2 * (k : ℝ)) ^ k * √T := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hx0 : 0 ≤ Real.log T / (2 * (k : ℝ)) := div_nonneg (Real.log_nonneg hT) (by positivity)
  have hexp : Real.log T / (2 * (k : ℝ)) ≤ Real.exp (Real.log T / (2 * (k : ℝ))) := by
    linarith [Real.add_one_le_exp (Real.log T / (2 * (k : ℝ)))]
  have hpow := pow_le_pow_left₀ hx0 hexp k
  rw [div_pow, ← Real.exp_nat_mul] at hpow
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (k : ℝ) * (Real.log T / (2 * (k : ℝ))) = Real.log (√T) by
      rw [Real.log_sqrt hT0.le]; field_simp [hk0],
    Real.exp_log (Real.sqrt_pos.mpr hT0)] at hpow
  linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (2 * (k : ℝ)) ^ k)).mp hpow]

/-- Two-term asymptotic expansion of the main kernel integral
$\int_{\sqrt{T}}^\infty f(x / T) / \log x\,dx$ in terms of the zeroth and first logarithmic
moments of `f`. -/
theorem setIntegral_div_log_main_asymp {s : ℝ} {f f' : ℝ → ℝ} (hf : KernelSpec s f f') :
    ∃ T₁ C₁ : ℝ, 16 ≤ T₁ ∧ 0 < C₁ ∧ ∀ {T : ℝ}, T₁ ≤ T →
      |(∫ x in Ioi (√T), f (x / T) / Real.log x) -
        ((T / Real.log T) * (∫ v in Ioi (0 : ℝ), f v) -
          (T / (Real.log T) ^ 2) * (∫ v in Ioi (0 : ℝ), f v * Real.log v))| ≤
        C₁ * T / (Real.log T) ^ 3 := by
  obtain ⟨A, hA, hsmall⟩ := hf.bound_small
  set I2 : ℝ := ∫ v in Ioi (0 : ℝ), f v * (Real.log v) ^ 2
  have hI2_nn : 0 ≤ I2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ hv ↦ mul_nonneg (hf.nonneg hv) (sq_nonneg _)
  set C₁ : ℝ := 2 * I2 + 3208 * A + 1
  refine ⟨16, C₁, le_rfl, by positivity, fun {T} hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hsqrt_pos : 0 < √T := Real.sqrt_pos.mpr hT_pos
  have hsqrt_ge4 : 4 ≤ √T := four_le_sqrt_of_sixteen_le hT
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogT_ge1 : 1 ≤ Real.log T := one_le_log_of_four_le (by linarith)
  have hinv_sqrt_le1 : (√T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hinv_sqrt_pos : 0 < (√T)⁻¹ := inv_pos.mpr hsqrt_pos
  have hsub : ∫ x in Ioi (√T), f (x / T) / Real.log x =
      T * ∫ v in Ioi (√T)⁻¹, f v / (Real.log T + Real.log v) := by
    have hch := MeasureTheory.integral_comp_mul_right_Ioi'
      (g := fun x : ℝ ↦ f (x / T) / Real.log x) ((√T)⁻¹) hT_pos
    have hmul : (√T)⁻¹ * T = √T := by
      rw [inv_mul_eq_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hT_pos.le]
    rw [hmul] at hch; rw [← hch, smul_eq_mul]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hinv_sqrt_pos.trans hv
    rw [mul_div_cancel_right₀ v hT_pos.ne', Real.log_mul hv0.ne' hT_pos.ne', add_comm]
  have hden_ge : ∀ v ∈ Ioi (√T)⁻¹, (1 / 2 : ℝ) * Real.log T ≤ Real.log T + Real.log v := by
    intro v hv; have h1 := Real.log_le_log hinv_sqrt_pos hv.le
    rw [Real.log_inv, Real.log_sqrt hT_pos.le] at h1; linarith
  have hint_f_tail : IntegrableOn f (Ioi (√T)⁻¹) :=
    hf.int_f.mono_set (Ioi_subset_Ioi hinv_sqrt_pos.le)
  have hint_fl_tail : IntegrableOn (fun v ↦ f v * Real.log v) (Ioi (√T)⁻¹) :=
    hf.int_f_log.mono_set (Ioi_subset_Ioi hinv_sqrt_pos.le)
  have hint_fl2_tail : IntegrableOn (fun v ↦ f v * (Real.log v) ^ 2) (Ioi (√T)⁻¹) :=
    hf.int_f_log_sq.mono_set (Ioi_subset_Ioi hinv_sqrt_pos.le)
  have hrem_pt : ∀ v ∈ Ioi (√T)⁻¹,
      f v * (Real.log v) ^ 2 / ((Real.log T) ^ 2 * (Real.log T + Real.log v)) ≤
        (2 / (Real.log T) ^ 3) * (f v * (Real.log v) ^ 2) := fun v hv ↦ by
    have hv0 : 0 < v := hinv_sqrt_pos.trans hv
    have hd := hden_ge v hv
    calc f v * (Real.log v) ^ 2 / ((Real.log T) ^ 2 * (Real.log T + Real.log v))
        ≤ f v * (Real.log v) ^ 2 / ((1 / 2 : ℝ) * (Real.log T) ^ 3) :=
          div_le_div_of_nonneg_left (mul_nonneg (hf.nonneg hv0) (sq_nonneg _))
            (by positivity) (by nlinarith [sq_pos_of_pos hlogT_pos])
      _ = (2 / (Real.log T) ^ 3) * (f v * (Real.log v) ^ 2) := by ring
  have hint_rem : IntegrableOn (fun v ↦ f v * (Real.log v) ^ 2 /
      ((Real.log T) ^ 2 * (Real.log T + Real.log v))) (Ioi (√T)⁻¹) := by
    refine (hint_fl2_tail.const_mul (2 / (Real.log T) ^ 3)).mono' ?_ ?_
    · refine (ContinuousOn.div ?_ ?_ fun v hv ↦ ?_).aestronglyMeasurable measurableSet_Ioi
      · have hf_c : ContinuousOn f (Ioi (√T)⁻¹) := fun _ hv ↦
          (hf.hasDeriv (hinv_sqrt_pos.trans hv)).continuousAt.continuousWithinAt
        exact hf_c.mul
          ((Real.continuousOn_log.mono fun _ hv ↦ (hinv_sqrt_pos.trans hv).ne').pow 2)
      · exact continuousOn_const.mul (continuousOn_const.add
          (Real.continuousOn_log.mono fun _ hv ↦ (hinv_sqrt_pos.trans hv).ne'))
      · exact mul_ne_zero (pow_ne_zero 2 hlogT_pos.ne') (by linarith [hden_ge v hv])
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hd_pos : 0 < Real.log T + Real.log v := by linarith [hden_ge v hv]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (mul_nonneg (hf.nonneg (hinv_sqrt_pos.trans hv)) (sq_nonneg _))
        (mul_pos (sq_pos_of_pos hlogT_pos) hd_pos).le)]; exact hrem_pt v hv
  have hdecomp : ∫ v in Ioi (√T)⁻¹, f v / (Real.log T + Real.log v) =
      (Real.log T)⁻¹ * (∫ v in Ioi (√T)⁻¹, f v) -
      ((Real.log T) ^ 2)⁻¹ * (∫ v in Ioi (√T)⁻¹, f v * Real.log v) +
      ∫ v in Ioi (√T)⁻¹, f v * (Real.log v) ^ 2 /
        ((Real.log T) ^ 2 * (Real.log T + Real.log v)) := by
    have hcongr : EqOn (fun v ↦ f v / (Real.log T + Real.log v))
        (fun v ↦ ((Real.log T)⁻¹ * f v - ((Real.log T) ^ 2)⁻¹ * (f v * Real.log v)) +
          f v * (Real.log v) ^ 2 / ((Real.log T) ^ 2 * (Real.log T + Real.log v)))
        (Ioi (√T)⁻¹) := fun v hv ↦ by
      have hd : Real.log T + Real.log v ≠ 0 := by linarith [hden_ge v hv]
      field_simp [hlogT_pos.ne', hd]; ring
    have hint_diff : IntegrableOn
        (fun v ↦ (Real.log T)⁻¹ * f v - ((Real.log T) ^ 2)⁻¹ * (f v * Real.log v))
        (Ioi (√T)⁻¹) := (hint_f_tail.const_mul _).sub (hint_fl_tail.const_mul _)
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add hint_diff hint_rem,
      integral_sub (hint_f_tail.const_mul _) (hint_fl_tail.const_mul _),
      integral_const_mul, integral_const_mul]
  have hrem_bd : |∫ v in Ioi (√T)⁻¹, f v * (Real.log v) ^ 2 /
      ((Real.log T) ^ 2 * (Real.log T + Real.log v))| ≤ 2 * I2 / (Real.log T) ^ 3 := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun v hv ↦
      div_nonneg (mul_nonneg (hf.nonneg (hinv_sqrt_pos.trans hv)) (sq_nonneg _))
        (mul_pos (sq_pos_of_pos hlogT_pos) (by linarith [hden_ge v hv])).le)]
    calc ∫ v in Ioi (√T)⁻¹, f v * (Real.log v) ^ 2 /
          ((Real.log T) ^ 2 * (Real.log T + Real.log v))
        ≤ ∫ v in Ioi (√T)⁻¹, (2 / (Real.log T) ^ 3) * (f v * (Real.log v) ^ 2) :=
          setIntegral_mono_on hint_rem (hint_fl2_tail.const_mul _) measurableSet_Ioi hrem_pt
      _ = (2 / (Real.log T) ^ 3) * ∫ v in Ioi (√T)⁻¹, f v * (Real.log v) ^ 2 :=
          integral_const_mul _ _
      _ ≤ (2 / (Real.log T) ^ 3) * I2 := by
          gcongr; refine setIntegral_mono_set hf.int_f_log_sq ?_
            (Eventually.of_forall (Ioi_subset_Ioi hinv_sqrt_pos.le))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          exact mul_nonneg (hf.nonneg hv) (sq_nonneg _)
      _ = 2 * I2 / (Real.log T) ^ 3 := by ring
  have hsplit_set : Ioi (0 : ℝ) = Ioc 0 (√T)⁻¹ ∪ Ioi (√T)⁻¹ :=
    (Ioc_union_Ioi_eq_Ioi hinv_sqrt_pos.le).symm
  have htail0_eq : (∫ v in Ioi (√T)⁻¹, f v) =
      (∫ v in Ioi (0 : ℝ), f v) - ∫ v in Ioc (0 : ℝ) (√T)⁻¹, f v := by
    rw [hsplit_set, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.int_f.mono_set Ioc_subset_Ioi_self) hint_f_tail]; ring
  have htail1_eq : (∫ v in Ioi (√T)⁻¹, f v * Real.log v) =
      (∫ v in Ioi (0 : ℝ), f v * Real.log v) - ∫ v in Ioc (0 : ℝ) (√T)⁻¹, f v * Real.log v := by
    rw [hsplit_set, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.int_f_log.mono_set Ioc_subset_Ioi_self) hint_fl_tail]; ring
  have hlow0 : |∫ v in Ioc (0 : ℝ) (√T)⁻¹, f v| ≤ 648 * A / (Real.log T) ^ 2 := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ hv ↦ hf.nonneg hv.1)]
    have hint_dom : IntegrableOn (fun v : ℝ ↦ A * (1 - Real.log v)) (Ioc 0 (√T)⁻¹) :=
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub
        (intervalIntegral.intervalIntegrable_log'.1)).const_mul A
    have hle : ∫ v in Ioc (0 : ℝ) (√T)⁻¹, f v ≤
        ∫ v in Ioc (0 : ℝ) (√T)⁻¹, A * (1 - Real.log v) :=
      setIntegral_mono_on (hf.int_f.mono_set Ioc_subset_Ioi_self) hint_dom measurableSet_Ioc
        fun v hv ↦ by
          have hv1 : v ≤ 1 := hv.2.trans hinv_sqrt_le1
          have h1 := hsmall hv.1 hv1
          rw [abs_of_nonpos (Real.log_nonpos hv.1.le hv1)] at h1; linarith
    have heval : ∫ v in Ioc (0 : ℝ) (√T)⁻¹, A * (1 - Real.log v) =
        A * ((√T)⁻¹ * (2 + Real.log (√T))) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hinv_sqrt_pos.le,
        intervalIntegral.integral_sub intervalIntegrable_const
          intervalIntegral.intervalIntegrable_log',
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
        integral_log, Real.log_inv]; ring
    have h2log : 2 + Real.log (√T) ≤ 3 * Real.log T := by rw [Real.log_sqrt hT_pos.le]; linarith
    have h3 := log_pow_le_const_mul_sqrt (by linarith : 1 ≤ T) 3 (by omega); norm_num at h3
    have hinv_bd : (√T)⁻¹ ≤ 216 / (Real.log T) ^ 3 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hsqrt_pos (pow_pos hlogT_pos 3)]; linarith
    have h2log_nn : 0 ≤ 2 + Real.log (√T) := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ √T)]
    calc ∫ v in Ioc (0 : ℝ) (√T)⁻¹, f v
        ≤ A * ((√T)⁻¹ * (2 + Real.log (√T))) := hle.trans_eq heval
      _ ≤ A * ((216 / (Real.log T) ^ 3) * (3 * Real.log T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hinv_bd h2log h2log_nn (by positivity)) hA.le
      _ = 648 * A / (Real.log T) ^ 2 := by field_simp [hlogT_pos.ne']; ring
  have hlow1 : |∫ v in Ioc (0 : ℝ) (√T)⁻¹, f v * Real.log v| ≤ 2560 * A / Real.log T := by
    have hint_dom : IntegrableOn (fun v : ℝ ↦ 20 * A * v ^ (-(1 / 2 : ℝ))) (Ioc 0 (√T)⁻¹) :=
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul (20 * A)
    have hnorm_le : |∫ v in Ioc (0 : ℝ) (√T)⁻¹, f v * Real.log v| ≤
        ∫ v in Ioc (0 : ℝ) (√T)⁻¹, 20 * A * v ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hf.int_f_log.mono_set Ioc_subset_Ioi_self).norm hint_dom
          measurableSet_Ioc fun v hv ↦ ?_)
      have hv0 : 0 < v := hv.1
      have hv1 : v ≤ 1 := hv.2.trans hinv_sqrt_le1
      have hlog_v : |Real.log v| ≤ 4 * v ^ (-(1 / 4 : ℝ)) := by
        linarith [abs_log_le_rpow_inv_div hv0 hv1 (by norm_num : (0 : ℝ) < 1 / 4)]
      have h1le_v : (1 : ℝ) ≤ v ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hv0.le]; exact (one_le_inv₀ (Real.rpow_pos_of_pos hv0 _)).mpr
          (Real.rpow_le_one hv0.le hv1 (by norm_num))
      have hf_v : f v ≤ 5 * A * v ^ (-(1 / 4 : ℝ)) := by nlinarith [hsmall hv0 hv1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg hv0)]
      calc f v * |Real.log v|
          ≤ (5 * A * v ^ (-(1 / 4 : ℝ))) * (4 * v ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul hf_v hlog_v (abs_nonneg _) (by positivity)
        _ = 20 * A * (v ^ (-(1 / 4 : ℝ)) * v ^ (-(1 / 4 : ℝ))) := by ring
        _ = 20 * A * v ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hv0]; norm_num
    have heval1 : ∫ v in Ioc (0 : ℝ) (√T)⁻¹, 20 * A * v ^ (-(1 / 2 : ℝ)) =
        40 * A * (√(√T))⁻¹ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hinv_sqrt_pos.le,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
        show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num, Real.zero_rpow (by norm_num),
        sub_zero, Real.inv_rpow hsqrt_pos.le, ← Real.sqrt_eq_rpow]; ring
    have h2 := log_pow_le_const_mul_sqrt (by linarith : (1 : ℝ) ≤ √T) 2 (by omega)
    norm_num at h2
    rw [Real.log_sqrt hT_pos.le] at h2
    have hssqrt_pos : 0 < √(√T) := Real.sqrt_pos.mpr hsqrt_pos
    have hinv_ssqrt : (√(√T))⁻¹ ≤ 64 / Real.log T := by
      rw [inv_eq_one_div, div_le_div_iff₀ hssqrt_pos hlogT_pos]; nlinarith
    calc |∫ v in Ioc (0 : ℝ) (√T)⁻¹, f v * Real.log v|
        ≤ 40 * A * (√(√T))⁻¹ := hnorm_le.trans_eq heval1
      _ ≤ 40 * A * (64 / Real.log T) := mul_le_mul_of_nonneg_left hinv_ssqrt (by positivity)
      _ = 2560 * A / Real.log T := by ring
  set J0 : ℝ := ∫ v in Ioc (0 : ℝ) (√T)⁻¹, f v
  set J1 : ℝ := ∫ v in Ioc (0 : ℝ) (√T)⁻¹, f v * Real.log v
  set Rem : ℝ := ∫ v in Ioi (√T)⁻¹, f v * (Real.log v) ^ 2 /
    ((Real.log T) ^ 2 * (Real.log T + Real.log v))
  have hdiff : (∫ x in Ioi (√T), f (x / T) / Real.log x) -
      ((T / Real.log T) * (∫ v in Ioi (0 : ℝ), f v) -
        (T / (Real.log T) ^ 2) * (∫ v in Ioi (0 : ℝ), f v * Real.log v)) =
      -(T / Real.log T) * J0 + (T / (Real.log T) ^ 2) * J1 + T * Rem := by
    rw [hsub, hdecomp, htail0_eq, htail1_eq]; field_simp [hlogT_pos.ne']; ring
  rw [hdiff]
  calc |-(T / Real.log T) * J0 + (T / (Real.log T) ^ 2) * J1 + T * Rem|
      ≤ |-(T / Real.log T) * J0| + |(T / (Real.log T) ^ 2) * J1| + |T * Rem| := by
        linarith [abs_add_le (-(T / Real.log T) * J0 + (T / (Real.log T) ^ 2) * J1) (T * Rem),
          abs_add_le (-(T / Real.log T) * J0) ((T / (Real.log T) ^ 2) * J1)]
    _ = (T / Real.log T) * |J0| + (T / (Real.log T) ^ 2) * |J1| + T * |Rem| := by
        rw [neg_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hT_pos hlogT_pos),
          abs_of_pos (div_pos hT_pos (sq_pos_of_pos hlogT_pos)), abs_of_pos hT_pos]
    _ ≤ (T / Real.log T) * (648 * A / (Real.log T) ^ 2) +
          (T / (Real.log T) ^ 2) * (2560 * A / Real.log T) +
          T * (2 * I2 / (Real.log T) ^ 3) := by gcongr
    _ = (2 * I2 + 3208 * A) * T / (Real.log T) ^ 3 := by field_simp [hlogT_pos.ne']; ring
    _ ≤ C₁ * T / (Real.log T) ^ 3 := by
        dsimp only [C₁]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

end KernelRegularity

end Papers.arxiv_2609_25457
