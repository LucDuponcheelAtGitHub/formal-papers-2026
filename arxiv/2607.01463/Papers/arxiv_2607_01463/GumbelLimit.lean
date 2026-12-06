module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor, "Two
   Multi--Draw Coupon Collector models with different retention rules", arXiv:2607.01463,
   https://arxiv.org/abs/2607.01463. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Papers.arxiv_2607_01463.ProblemIExact
public import TauCeti.Probability.Distributions.Gumbel.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gumbel.Transforms

/-!
# Standard Gumbel Law and Problem I Gumbel Weak Limit

Formalization of the standard Gumbel distribution identities and the Problem I Gumbel weak
limit theorem (`\label{thm:gumbel}`, `\label{L1}`) from Doumas and Spektor (*Two Multi--Draw
Coupon Collector models with different retention rules*, `arXiv:2607.01463`, Section 4):

1. **Standard Gumbel distribution (`TauCeti.Probability.gumbelMeasure 0 1`)**: closed-form CDF
   $\exp(-e^{-x})$, characteristic function $\Gamma(1 - it)$, and global $1$-Lipschitz
   continuity of the standard Gumbel CDF.
2. **Problem I Gumbel convergence (`\label{thm:gumbel}`, `\label{L1}`)**: pointwise CDF
   convergence via dominated convergence on the alternating binomial sum (`\label{dix}`) and weak
   convergence in `ProbabilityMeasure ℝ` and `MeasureTheory.TendstoInDistribution`.

## Main declarations

- **Standard Gumbel law**:
  `Papers.«arxiv-2607.01463».cdf_gumbelMeasure_zero_one`,
  `Papers.«arxiv-2607.01463».charFun_gumbelMeasure_zero_one`,
  `Papers.«arxiv-2607.01463».hasDerivAt_gumbelCDF`,
  `Papers.«arxiv-2607.01463».deriv_gumbelCDF_le_one`,
  `Papers.«arxiv-2607.01463».abs_cdf_gumbelMeasure_sub_le`.
- **Problem I weak limit**:
  `Papers.«arxiv-2607.01463».keepAllNormalizedLaw`,
  `Papers.«arxiv-2607.01463».keepAllNormalizedLaw_def`,
  `Papers.«arxiv-2607.01463».isProbabilityMeasure_keepAllNormalizedLaw`,
  `Papers.«arxiv-2607.01463».tendsto_cdf_keepAllNormalizedLaw`,
  `Papers.«arxiv-2607.01463».tendsto_probabilityMeasure_keepAllNormalizedLaw`,
  `Papers.«arxiv-2607.01463».tendstoInDistribution_keepAllNormalized`.

## Source correspondence

- `d_CCP_03.tex`:
  - Section 4 (`\label{thm:gumbel}`, `\label{L1}`, lines 1191–1310): standard Gumbel limit law
    for the normalized Problem I completion time $(T_{N,d} - \frac{N}{d}\ln N)/(N/d)$.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2607_01463

/-! ### 1. Standard Gumbel Law (`TauCeti.Probability.gumbelMeasure 0 1`) -/

/-- The cumulative distribution function of the standard Gumbel law
`TauCeti.Probability.gumbelMeasure 0 1` is `x ↦ Real.exp (-Real.exp (-x))`. -/
theorem cdf_gumbelMeasure_zero_one (x : ℝ) :
    ProbabilityTheory.cdf (TauCeti.Probability.gumbelMeasure 0 1) x =
      Real.exp (-Real.exp (-x)) := by
  simp [TauCeti.Probability.cdf_gumbelMeasure_eq one_pos]

/-- The characteristic function of the standard Gumbel law
`TauCeti.Probability.gumbelMeasure 0 1` is `t ↦ Complex.Gamma (1 - Complex.I * t)`. -/
theorem charFun_gumbelMeasure_zero_one (t : ℝ) :
    MeasureTheory.charFun (TauCeti.Probability.gumbelMeasure 0 1) t =
      Complex.Gamma (1 - Complex.I * t) := by
  simp [TauCeti.Probability.charFun_gumbelMeasure one_pos]

/-- Derivative of `x ↦ Real.exp (-Real.exp (-x))` at `x`. -/
theorem hasDerivAt_gumbelCDF (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-Real.exp (-y)))
      (Real.exp (-x - Real.exp (-x))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -Real.exp (-y)) (Real.exp (-x)) x := by
    simpa [neg_one_mul] using ((hasDerivAt_neg x).exp).const_mul (-1 : ℝ)
  refine h1.exp.congr_deriv ?_; rw [← Real.exp_add]; congr 1; ring

/-- The standard Gumbel CDF has derivative `Real.exp (-x - Real.exp (-x)) ≤ 1` everywhere. -/
theorem deriv_gumbelCDF_le_one (x : ℝ) :
    deriv (fun y : ℝ ↦ Real.exp (-Real.exp (-y))) x = Real.exp (-x - Real.exp (-x)) ∧
      Real.exp (-x - Real.exp (-x)) ≤ 1 :=
  ⟨(hasDerivAt_gumbelCDF x).deriv,
    Real.exp_le_one_iff.mpr (by linarith [Real.add_one_le_exp (-x)])⟩

/-- The standard Gumbel CDF is globally $1$-Lipschitz on `ℝ`. -/
theorem abs_cdf_gumbelMeasure_sub_le (u v : ℝ) :
    |ProbabilityTheory.cdf (TauCeti.Probability.gumbelMeasure 0 1) u -
      ProbabilityTheory.cdf (TauCeti.Probability.gumbelMeasure 0 1) v| ≤ |u - v| := by
  rw [cdf_gumbelMeasure_zero_one u, cdf_gumbelMeasure_zero_one v]
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hasDerivAt_gumbelCDF x).hasDerivWithinAt)
      (fun x _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact (deriv_gumbelCDF_le_one x).2)
      convex_univ (Set.mem_univ v) (Set.mem_univ u)).trans_eq (one_mul _)

/-! ### 2. Problem I Gumbel Weak Limit (`\label{thm:gumbel}`, `\label{L1}`) -/

/-- Scoped probability-measure instance for `drawProcessMeasure (k + d) d`. -/
scoped instance instIsProbabilityMeasureDrawProcessMeasure (k d : ℕ) :
    IsProbabilityMeasure (drawProcessMeasure (k + d) d) :=
  isProbabilityMeasure_drawProcessMeasure (Nat.le_add_left d k)

/-- Law of the normalized Problem I completion time
$\frac{T_{N,d} - \frac{N}{d}\log N}{N/d}$ under `drawProcessMeasure N d`. -/
@[expose] def keepAllNormalizedLaw (N d : ℕ) : Measure ℝ :=
  (drawProcessMeasure N d).map
    (fun ω ↦ ((keepAllTime N ω : ℝ) - (N : ℝ) / d * Real.log N) / ((N : ℝ) / d))

/-- Definitional unfolding of `keepAllNormalizedLaw`. -/
theorem keepAllNormalizedLaw_def (N d : ℕ) :
    keepAllNormalizedLaw N d =
      (drawProcessMeasure N d).map
        (fun ω ↦ ((keepAllTime N ω : ℝ) - (N : ℝ) / d * Real.log N) / ((N : ℝ) / d)) :=
  rfl

/-- For `d ≤ N`, `keepAllNormalizedLaw N d` is a probability measure. -/
theorem isProbabilityMeasure_keepAllNormalizedLaw {N d : ℕ} (hdN : d ≤ N) :
    IsProbabilityMeasure (keepAllNormalizedLaw N d) := by
  have := isProbabilityMeasure_drawProcessMeasure hdN
  have : Measurable
      (fun ω ↦ ((keepAllTime N ω : ℝ) - (N : ℝ) / d * Real.log N) / ((N : ℝ) / d)) := by
    fun_prop
  rw [keepAllNormalizedLaw_def]; infer_instance

private lemma preimage_keepAllNormalized_Iic {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (x : ℝ) :
    (fun ω ↦ ((keepAllTime N ω : ℝ) - (N : ℝ) / d * Real.log N) / ((N : ℝ) / d)) ⁻¹'
      Set.Iic x = {ω | (keepAllTime N ω : ℝ) ≤ (N : ℝ) / (d : ℝ) * (Real.log N + x)} := by
  have hscale : (0 : ℝ) < (N : ℝ) / (d : ℝ) :=
    div_pos (by exact_mod_cast (hd.trans hdN)) (by exact_mod_cast hd)
  ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, div_le_iff₀ hscale]
  constructor <;> intro h <;> linarith

private lemma cdf_keepAllNormalizedLaw_eq_of_nonneg {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {x : ℝ} (hx : 0 ≤ (N : ℝ) / (d : ℝ) * (Real.log N + x)) :
    ProbabilityTheory.cdf (keepAllNormalizedLaw N d) x =
      (drawProcessMeasure N d).real
        {ω | keepAllTime N ω ≤ ⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊} := by
  have := isProbabilityMeasure_keepAllNormalizedLaw hdN
  rw [cdf_eq_real, keepAllNormalizedLaw_def, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic, preimage_keepAllNormalized_Iic hd hdN x]
  congr 2; ext ω; simp only [Set.mem_ofPred_eq, Nat.le_floor_iff hx]

private lemma choose_sub_div_choose_le_exp {N d r : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hrN : r ≤ N) :
    ((N - r).choose d : ℝ) / (N.choose d : ℝ) ≤ Real.exp (-((r : ℝ) * (d : ℝ) / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (hd.trans hdN))
  by_cases hNr : N - r < d
  · rw [Nat.choose_eq_zero_of_lt hNr, Nat.cast_zero, zero_div]; exact Real.exp_nonneg _
  · push Not at hNr; rw [choose_sub_div_choose_eq_prod hrN hdN hNr]
    have hNj_pos : ∀ j < d, (0 : ℝ) < (N : ℝ) - (j : ℝ) := fun j hj ↦ by
      have : (j : ℝ) < (N : ℝ) := (by exact_mod_cast hj.trans_le hdN); linarith
    refine (Finset.prod_le_prod₀ (g := fun _ ↦ Real.exp (-((r : ℝ) / (N : ℝ))))
      (fun j hj ↦ ?_) (fun j hj ↦ ?_)).trans_eq ?_
    · have hj_lt := Finset.mem_range.mp hj
      rw [sub_nonneg, div_le_one (hNj_pos j hj_lt), ← Nat.cast_sub (hj_lt.le.trans hdN)]
      exact_mod_cast (by omega : r ≤ N - j)
    · have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) r)
        (hNj_pos j (Finset.mem_range.mp hj))
        (show (N : ℝ) - (j : ℝ) ≤ (N : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith [Real.add_one_le_exp (-((r : ℝ) / (N : ℝ)))]
    · rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]; congr 1; ring

private lemma nat_choose_le_pow_div_factorial (N r : ℕ) :
    (N.choose r : ℝ) ≤ (N : ℝ) ^ r / (r.factorial : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast r.factorial_pos)]
  exact_mod_cast (show N.choose r * r.factorial ≤ N ^ r by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow N r)

private lemma tendsto_finset_range_prod {α : Type*} [CommMonoidWithZero α] [TopologicalSpace α]
    [ContinuousMul α] (r : ℕ) (f : ℕ → ℕ → α) (l : ℕ → α)
    (hf : ∀ k < r, Tendsto (fun N ↦ f N k) atTop (𝓝 (l k))) :
    Tendsto (fun N ↦ ∏ k ∈ Finset.range r, f N k) atTop (𝓝 (∏ k ∈ Finset.range r, l k)) := by
  induction r with
  | zero => simpa using tendsto_const_nhds
  | succ r ih =>
    simp only [Finset.prod_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).mul (hf r (Nat.lt_succ_self r))

private lemma tendsto_choose_div_pow_atTop (r : ℕ) :
    Tendsto (fun N : ℕ ↦ (N.choose r : ℝ) / ((N : ℝ) ^ r / (r.factorial : ℝ))) atTop (𝓝 1) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      (N.choose r : ℝ) / ((N : ℝ) ^ r / (r.factorial : ℝ)) =
        ∏ k ∈ Finset.range r, (1 - (k : ℝ) / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max r 1)] with N hN
    have hrN : r ≤ N := (le_max_left r 1).trans hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0 : ((N.choose r * r.factorial : ℕ) : ℝ) =
        ((∏ k ∈ Finset.range r, (N - k) : ℕ) : ℝ) := by
      congr 1; rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range]
    push_cast at h0
    rw [div_div_eq_mul_div, h0, show (N : ℝ) ^ r = ∏ _k ∈ Finset.range r, (N : ℝ) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k hk ↦ by
      rw [Nat.cast_sub ((Finset.mem_range.mp hk).le.trans hrN)]; field_simp [hN_ne]
  rw [tendsto_congr' heq]
  simpa using tendsto_finset_range_prod r (fun N k ↦ 1 - (k : ℝ) / (N : ℝ)) (fun _ ↦ (1 : ℝ))
    fun k _ ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (k : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))

private lemma abs_nat_mul_log_one_sub_div_add_le {N d r j : ℕ}
    (hN : 2 * (r + d + 1) ≤ N) (hj : j < d) :
    |(N : ℝ) * Real.log (1 - (r : ℝ) / ((N : ℝ) - (j : ℝ))) + (r : ℝ)| ≤
      8 * ((r : ℝ) * (d : ℝ) + (r : ℝ) ^ 2) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N))
  have hNj_pos : (0 : ℝ) < (N : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega); linarith
  have hNj_ge : (N : ℝ) / 2 ≤ (N : ℝ) - (j : ℝ) := by
    have : ((2 * j : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at this; linarith
  set u : ℝ := (r : ℝ) / ((N : ℝ) - (j : ℝ))
  have hu_half : u ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNj_pos zero_lt_two]
    have : ((2 * r + j : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at this; linarith
  have h1u : 0 < 1 - u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u); rw [Real.log_inv] at hinv
  have hdiv : u / (1 - u) ≤ u + 2 * u ^ 2 := by
    rw [div_le_iff₀ h1u]
    nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (by linarith : 0 ≤ 1 - 2 * u)]
  have hsub : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
  have habs_log : |Real.log (1 - u) + u| ≤ 2 * u ^ 2 :=
    abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos h1u]⟩
  have hu_le : u ≤ 2 * (r : ℝ) / (N : ℝ) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hNj_ge).trans_eq (by ring)
  have h_abs_u : |(N : ℝ) * u - (r : ℝ)| ≤ 2 * ((r : ℝ) * (d : ℝ)) / (N : ℝ) := by
    rw [show (N : ℝ) * u - (r : ℝ) = (r : ℝ) * (j : ℝ) / ((N : ℝ) - (j : ℝ)) by
      simp only [u]; field_simp [hNj_pos.ne']; ring, abs_of_nonneg (by positivity)]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hj.le : (j : ℝ) ≤ (d : ℝ)) (Nat.cast_nonneg _))
      (by positivity) hNj_ge).trans_eq (by ring)
  have h_sq_u : (N : ℝ) * (2 * u ^ 2) ≤ 8 * (r : ℝ) ^ 2 / (N : ℝ) := by
    have hsq : u ^ 2 ≤ (2 * (r : ℝ) / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hu_le 2
    exact (mul_le_mul_of_nonneg_left (by linarith : 2 * u ^ 2 ≤ 2 * (2 * (r : ℝ) / (N : ℝ)) ^ 2)
      hN_pos.le).trans_eq (by field_simp [hN_pos.ne']; ring)
  have h1 : |(N : ℝ) * (Real.log (1 - u) + u)| ≤ 8 * (r : ℝ) ^ 2 / (N : ℝ) := by
    rw [abs_mul, abs_of_pos hN_pos]
    exact (mul_le_mul_of_nonneg_left habs_log hN_pos.le).trans h_sq_u
  rw [show (N : ℝ) * Real.log (1 - u) + (r : ℝ) =
      (N : ℝ) * (Real.log (1 - u) + u) - ((N : ℝ) * u - (r : ℝ)) by ring]
  refine (abs_sub _ _).trans ((add_le_add h1 h_abs_u).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by nlinarith [show 0 ≤ (r : ℝ) * (d : ℝ) by positivity]) hN_pos.le

private lemma log_ge_neg_of_ceil_le {N : ℕ} {x : ℝ} (hN : ⌈Real.exp (-x)⌉₊ + 1 ≤ N) :
    -x ≤ Real.log (N : ℝ) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < N))]
  linarith [Nat.le_ceil (Real.exp (-x)), (by exact_mod_cast (by omega : ⌈Real.exp (-x)⌉₊ ≤ N) :
    (⌈Real.exp (-x)⌉₊ : ℝ) ≤ N)]

private lemma tendsto_choose_ratio_pow_mul_pow_atTop {d : ℕ} (hd : 1 ≤ d) (r : ℕ) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
      (((N - r).choose d : ℝ) / (N.choose d : ℝ)) ^ ⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊ *
        (N : ℝ) ^ r) atTop (𝓝 (Real.exp (-(r : ℝ) * x))) := by
  have hd_pos : (0 : ℝ) < d := (by exact_mod_cast hd)
  let M₀ := max (2 * (r + d + 1)) (⌈Real.exp (-x)⌉₊ + 1)
  have hlog_div : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_one] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  set C₀ : ℝ := 8 * (d : ℝ) * ((r : ℝ) * (d : ℝ) + (r : ℝ) ^ 2)
  have hrem1 : Tendsto (fun N : ℕ ↦
      ((⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊ : ℝ) / (N : ℝ)) *
        ((N : ℝ) * ∑ j ∈ Finset.range d, Real.log (1 - (r : ℝ) / ((N : ℝ) - (j : ℝ))) +
          (r : ℝ) * (d : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using
      ((hlog_div.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul |x|)).mul_const C₀))
    filter_upwards [eventually_ge_atTop M₀] with N hN
    have hN1 : 2 * (r + d + 1) ≤ N := (le_max_left _ _).trans hN
    have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N))
    have hlog_ge : -x ≤ Real.log (N : ℝ) := log_ge_neg_of_ceil_le ((le_max_right _ _).trans hN)
    have ht_le :
        (⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊ : ℝ) / (N : ℝ) ≤ Real.log N + |x| := by
      rw [div_le_iff₀ hN_pos]
      have hdiv_le : (N : ℝ) / (d : ℝ) * (Real.log N + x) ≤ (N : ℝ) * (Real.log N + |x|) :=
        mul_le_mul (div_le_self hN_pos.le (by exact_mod_cast hd))
          (by linarith [le_abs_self x]) (by linarith [le_abs_self x, hlog_ge]) hN_pos.le
      nlinarith [Nat.floor_le (mul_nonneg (by positivity) (by linarith) :
        0 ≤ (N : ℝ) / (d : ℝ) * (Real.log N + x)), mul_comm (Real.log (N : ℝ) + |x|) (N : ℝ)]
    have hsum_le :
        |(N : ℝ) * ∑ j ∈ Finset.range d, Real.log (1 - (r : ℝ) / ((N : ℝ) - (j : ℝ))) +
          (r : ℝ) * (d : ℝ)| ≤ C₀ / (N : ℝ) := by
      rw [show (N : ℝ) * ∑ j ∈ Finset.range d, Real.log (1 - (r : ℝ) / ((N : ℝ) - (j : ℝ))) +
          (r : ℝ) * (d : ℝ) = ∑ j ∈ Finset.range d,
            ((N : ℝ) * Real.log (1 - (r : ℝ) / ((N : ℝ) - (j : ℝ))) + (r : ℝ)) by
        rw [Finset.mul_sum, show (r : ℝ) * (d : ℝ) = ∑ _j ∈ Finset.range d, (r : ℝ) by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring,
          ← Finset.sum_add_distrib]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦
        abs_nat_mul_log_one_sub_div_add_le hN1 (Finset.mem_range.mp hj)).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp only [C₀]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul ht_le hsum_le (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [hN_pos.ne'])
  have hrem2 : Tendsto (fun N : ℕ ↦
      (r : ℝ) * (d : ℝ) * ((⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊ : ℝ) / (N : ℝ) -
        (Real.log N + x) / (d : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul ((r : ℝ) * (d : ℝ)))
    filter_upwards [eventually_ge_atTop M₀] with N hN
    have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N))
    have hlog_ge : -x ≤ Real.log (N : ℝ) := log_ge_neg_of_ceil_le ((le_max_right _ _).trans hN)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      show (⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊ : ℝ) / (N : ℝ) - (Real.log N + x) / (d : ℝ) =
        ((⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊ : ℝ) - (N : ℝ) / (d : ℝ) * (Real.log N + x)) /
          (N : ℝ) by field_simp [hN_pos.ne', hd_pos.ne'], abs_div, abs_of_pos hN_pos]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [Nat.lt_floor_add_one ((N : ℝ) / (d : ℝ) * (Real.log N + x))],
        by linarith [Nat.floor_le (mul_nonneg (by positivity) (by linarith) :
          0 ≤ (N : ℝ) / (d : ℝ) * (Real.log N + x))]⟩) hN_pos.le).trans_eq (one_div _))
      (by positivity)
  have hlim : Tendsto (fun N : ℕ ↦
      (⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊ : ℝ) *
        (∑ j ∈ Finset.range d, Real.log (1 - (r : ℝ) / ((N : ℝ) - (j : ℝ)))) +
          (r : ℝ) * Real.log N) atTop (𝓝 (-(r : ℝ) * x)) := by
    have h0 := (hrem1.sub hrem2).sub_const ((r : ℝ) * x)
    simp only [sub_zero, zero_sub] at h0
    rw [← neg_mul] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (max (r + d + 1) 1)] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne, hd_pos.ne']; ring
  refine ((Real.continuous_exp.tendsto _).comp hlim).congr' ?_
  filter_upwards [eventually_ge_atTop (max (r + d + 1) 1)] with N hN
  have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N))
  simp only [Function.comp_apply]
  rw [choose_sub_div_choose_eq_prod (by omega) (by omega) (by omega), Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hN_pos, Real.exp_sum]
  congr 2; refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt := Finset.mem_range.mp hj
  have hNj_pos : (0 : ℝ) < (N : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega); linarith
  rw [Real.exp_log (by rw [sub_pos, div_lt_one hNj_pos, ← Nat.cast_sub (by omega : j ≤ N)]
                       exact_mod_cast (by omega : r < N - j))]

/-- **Pointwise CDF convergence for Problem I (`\label{thm:gumbel}`, `\label{L1}`)**: for fixed
`1 ≤ d` and every `x : ℝ`, the CDF of `keepAllNormalizedLaw N d` converges as `N → ∞` to the
standard Gumbel CDF `Real.exp (-Real.exp (-x))`. -/
theorem tendsto_cdf_keepAllNormalizedLaw {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ ProbabilityTheory.cdf (keepAllNormalizedLaw N d) x)
      atTop (𝓝 (Real.exp (-Real.exp (-x)))) := by
  have hd_pos : (0 : ℝ) < d := (by exact_mod_cast hd)
  let term : ℕ → ℕ → ℝ := fun N r ↦ if r ≤ N then (-1 : ℝ) ^ r * (N.choose r : ℝ) *
    (((N - r).choose d : ℝ) / (N.choose d : ℝ)) ^ ⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊ else 0
  let limTerm : ℕ → ℝ := fun r ↦ (-Real.exp (-x)) ^ r / (r.factorial : ℝ)
  let bound : ℕ → ℝ := fun r ↦ (Real.exp (1 - x)) ^ r / (r.factorial : ℝ)
  have hlim_term : ∀ r : ℕ, Tendsto (fun N : ℕ ↦ term N r) atTop (𝓝 (limTerm r)) := fun r ↦ by
    have hmul := ((tendsto_choose_div_pow_atTop r).mul
      (tendsto_choose_ratio_pow_mul_pow_atTop hd r x)).const_mul ((-1 : ℝ) ^ r / (r.factorial : ℝ))
    rw [show (-1 : ℝ) ^ r / (r.factorial : ℝ) * (1 * Real.exp (-(r : ℝ) * x)) = limTerm r by
      dsimp only [limTerm]; rw [show (-Real.exp (-x)) ^ r = (-1 : ℝ) ^ r * (Real.exp (-x)) ^ r by
        ring, ← Real.exp_nat_mul, show (r : ℝ) * -x = -(r : ℝ) * x by ring]; ring] at hmul
    refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (max r 1)] with N hN
    have hrN : r ≤ N := (le_max_left r 1).trans hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    simp only [term, hrN, ↓reduceIte]; field_simp [hN_ne, hfac_ne]
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ‖term N r‖ ≤ bound r := by
    filter_upwards [eventually_ge_atTop (max d (⌈Real.exp (-x)⌉₊ + d + 1))] with N hN r
    have hdN : d ≤ N := (le_max_left _ _).trans hN
    have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N))
    by_cases hrN : r ≤ N
    · simp only [term, hrN, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N.choose r)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N - r).choose d : ℝ) / (N.choose d : ℝ))]
      set t := ⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊
      have htd_ge : Real.log N + x - 1 ≤ (t : ℝ) * (d : ℝ) / (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right
          (Nat.sub_one_lt_floor ((N : ℝ) / (d : ℝ) * (Real.log N + x))).le
          (div_nonneg hd_pos.le hN_pos.le)
        rw [show ((N : ℝ) / (d : ℝ) * (Real.log N + x) - 1) * ((d : ℝ) / (N : ℝ)) =
          Real.log N + x - (d : ℝ) / (N : ℝ) by field_simp [hN_pos.ne', hd_pos.ne'],
          show (⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊ : ℝ) * ((d : ℝ) / (N : ℝ)) =
            (t : ℝ) * (d : ℝ) / (N : ℝ) by simp only [t]; ring] at hmul
        linarith [(div_le_one hN_pos).mpr (by exact_mod_cast hdN : (d : ℝ) ≤ N)]
      have hpow_le : (((N - r).choose d : ℝ) / (N.choose d : ℝ)) ^ t ≤
          (N : ℝ)⁻¹ ^ r * (Real.exp (1 - x)) ^ r := by
        calc (((N - r).choose d : ℝ) / (N.choose d : ℝ)) ^ t
            ≤ (Real.exp (-((r : ℝ) * (d : ℝ) / (N : ℝ)))) ^ t :=
              pow_le_pow_left₀ (by positivity) (choose_sub_div_choose_le_exp hd hdN hrN) t
          _ = Real.exp (-(r : ℝ) * ((t : ℝ) * (d : ℝ) / (N : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(r : ℝ) * (Real.log N + x - 1)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htd_ge (by linarith))
          _ = (N : ℝ)⁻¹ ^ r * (Real.exp (1 - x)) ^ r := by
              rw [show -(r : ℝ) * (Real.log N + x - 1) = (r : ℝ) * (-Real.log N) +
                (r : ℝ) * (1 - x) by ring, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
                Real.exp_neg, Real.exp_log hN_pos]
      have hinv_pow : (N : ℝ) ^ r * (N : ℝ)⁻¹ ^ r = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hN_pos.ne', one_pow]
      calc (N.choose r : ℝ) * (((N - r).choose d : ℝ) / (N.choose d : ℝ)) ^ t
          ≤ ((N : ℝ) ^ r / (r.factorial : ℝ)) * ((N : ℝ)⁻¹ ^ r * (Real.exp (1 - x)) ^ r) :=
            mul_le_mul (nat_choose_le_pow_div_factorial N r) hpow_le (by positivity) (by positivity)
        _ = (N : ℝ) ^ r * (N : ℝ)⁻¹ ^ r * ((Real.exp (1 - x)) ^ r / (r.factorial : ℝ)) := by ring
        _ = bound r := by rw [hinv_pow, one_mul]
    · simp only [term, hrN, ↓reduceIte, norm_zero, bound]; positivity
  have htsum := tendsto_tsum_of_dominated_convergence
    (NormedSpace.expSeries_div_hasSum_exp (Real.exp (1 - x))).summable hlim_term hdom
  rw [show (∑' r, limTerm r) = Real.exp (-Real.exp (-x)) by
    simpa [limTerm, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (-Real.exp (-x))).tsum_eq] at htsum
  refine htsum.congr' ?_
  filter_upwards [eventually_ge_atTop (max d (⌈Real.exp (-x)⌉₊ + 1))] with N hN
  have hlog_ge : -x ≤ Real.log (N : ℝ) := log_ge_neg_of_ceil_le ((le_max_right _ _).trans hN)
  rw [cdf_keepAllNormalizedLaw_eq_of_nonneg hd ((le_max_left _ _).trans hN)
        (mul_nonneg (by positivity) (by linarith)),
      measureReal_keepAllTime_le hd ((le_max_left _ _).trans hN),
      tsum_eq_sum (s := Finset.range (N + 1))]
  · exact Finset.sum_congr rfl fun r hr ↦ by
      simp [term, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)]
  · intro r hr
    have hr' : ¬(r ≤ N) := by have := Finset.mem_range.not.mp hr; omega
    simp [term, hr']

/-- **Weak convergence for Problem I (`\label{thm:gumbel}`, `\label{L1}`)**: for fixed `1 ≤ d`,
the normalized Problem I laws converge weakly in `ProbabilityMeasure ℝ` to
`TauCeti.Probability.gumbelMeasure 0 1`. -/
theorem tendsto_probabilityMeasure_keepAllNormalizedLaw {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun k : ℕ ↦ @Measure.toProbabilityMeasure ℝ _ (keepAllNormalizedLaw (k + d) d)
        (isProbabilityMeasure_keepAllNormalizedLaw (Nat.le_add_left d k)))
      atTop (𝓝 (@Measure.toProbabilityMeasure ℝ _ (TauCeti.Probability.gumbelMeasure 0 1)
        (TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]; intro x _
  simpa [Measure.toProbabilityMeasure, Function.comp_def, cdf_gumbelMeasure_zero_one] using
    (tendsto_cdf_keepAllNormalizedLaw hd x).comp (tendsto_add_atTop_nat d)

/-- **Convergence in distribution for Problem I (`\label{thm:gumbel}`, `\label{L1}`)**:
for fixed `1 ≤ d` and any standard Gumbel random variable `G`, the normalized Problem I waiting
times converge in distribution to `G`. -/
theorem tendstoInDistribution_keepAllNormalized {d : ℕ} (hd : 1 ≤ d)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (TauCeti.Probability.gumbelMeasure 0 1) P') :
    TendstoInDistribution
      (fun (k : ℕ) (ω : ℕ → Finset (Fin (k + d))) ↦
        ((keepAllTime (k + d) ω : ℝ) - ((k + d : ℕ) : ℝ) / d * Real.log (k + d : ℕ)) /
          (((k + d : ℕ) : ℝ) / d))
      atTop G (fun k : ℕ ↦ drawProcessMeasure (k + d) d) P' := by
  refine ⟨fun k ↦ by fun_prop, hG.aemeasurable, ?_⟩
  rw [(Subtype.ext hG.map_eq : (⟨P'.map G, inferInstance⟩ : ProbabilityMeasure ℝ) =
    @Measure.toProbabilityMeasure ℝ _ (TauCeti.Probability.gumbelMeasure 0 1)
      (TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0))]
  exact tendsto_probabilityMeasure_keepAllNormalizedLaw hd

end Papers.arxiv_2607_01463
