module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, I. V. Korenev, "Quasi-local
   probability averaging in the context of cutoff regularization", arXiv:2603.28235 (v1),
   https://arxiv.org/abs/2603.28235. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_28235.AveragedGreenBasic
public import Papers.arxiv_2603_28235.SphereKernel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Extremal Spherical Shell Kernel and Limit Transition (`s = t = 1/2`)

Formalizes Section 4.1 of `35-eng.tex` (`arXiv:2603.28235v1`,
lines 461–516):

* The double spherical average at `s = t = 1/2` (Eq. (38), Eq. (39), repaired `n = 1`
  gap formula, and auxiliary radial deformation Eq. (42)).
* The approximating spherical-shell kernel sequence `ω̂_k` (Eq. (40)), its representation via
  `kernelOfWeight n 1 (shellWeight n k)`, `L¹` normalization on `ℝⁿ`, and weak convergence against
  continuous radial test functions to evaluation at `r = 1/2`.
* Pointwise convergence of the regularized fundamental solutions `G_{n, ω̂_k}(r)` to
  `k_n(r, 1/2, 1/2)` (Eq. (41)) and of `radialDeformAux n (shellKernel n k)` to the
  extremal radial deformation (Eq. (42)).
* The repaired explicit origin formula for `G_{n, ω̂_k}(0)` (including the missing `k^2` factor from
  line 512), its `O(1/k)` convergence to `G_n(1/2)`, and the exact infimum (`IsGLB`) theorem for
  `G_{n, ω}(0)` over all normalized radial weights.

All proofs in this module use only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.28235».sphereKernel_half_half_piecewise`,
  `Papers.«arxiv-2603.28235».sphereKernelGap_half_half`,
  `Papers.«arxiv-2603.28235».sphereKernelGap_one_half_half`,
  `Papers.«arxiv-2603.28235».sphereKernel_half_half_zero`,
  `Papers.«arxiv-2603.28235».radialDeformAux_half_half`:
  specialization of `k_n` and `g_n` to `s = t = 1/2` (Eq. (38), Eq. (39),
  Eq. (42)).
* `Papers.«arxiv-2603.28235».shellKernel`, `Papers.«arxiv-2603.28235».shellWeight`,
  `Papers.«arxiv-2603.28235».shellKernel_eq_kernelOfWeight`,
  `Papers.«arxiv-2603.28235».isNormalizedRadialWeight_shellWeight`,
  `Papers.«arxiv-2603.28235».integral_shellKernel_norm_eq_one`,
  `Papers.«arxiv-2603.28235».integral_shellKernel_mul_eq`,
  `Papers.«arxiv-2603.28235».tendsto_integral_shellKernel_mul`:
  approximating shell kernel sequence `ω̂_k` (Eq. (40)), normalization, and convergence on
  continuous radial test functions.
* `Papers.«arxiv-2603.28235».tendsto_deformedGreenRadial_shellKernel`,
  `Papers.«arxiv-2603.28235».tendsto_deformedGreen_shellKernel`,
  `Papers.«arxiv-2603.28235».tendsto_radialDeformAux_shellKernel`,
  `Papers.«arxiv-2603.28235».deformedGreenRadial_shellKernel_zero_eq`,
  `Papers.«arxiv-2603.28235».deformedGreenRadial_shellKernel_zero_le`,
  `Papers.«arxiv-2603.28235».tendsto_deformedGreenRadial_shellKernel_zero`,
  `Papers.«arxiv-2603.28235».isGLB_deformedGreenRadial_zero`:
  limit transition (Eq. (41)), repaired origin expansion, and exact infimum `G_n(1/2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### Section 1: Double spherical average at `s = t = 1/2` (Eq. (38), Eq. (39)) -/

/-- Piecewise formula for `k_n(r, 1/2, 1/2)` (Eq. (38)): for `n ≥ 1` and `0 ≤ r`,
`k_n(r, 1/2, 1/2) = G_n(1) + g_n(r, 1/2, 1/2)` if `r ≤ 1` and `G_n(r)` if `r > 1`. -/
theorem sphereKernel_half_half_piecewise {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    sphereKernel n r (1 / 2) (1 / 2) =
      if r ≤ 1 then fundamentalSolution n 1 + sphereKernelGap n r (1 / 2) (1 / 2)
      else fundamentalSolution n r := by
  have hp : (r, (1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ nonnegTripleDomain :=
    mem_nonnegTripleDomain.mpr ⟨hr, by norm_num, by norm_num, Or.inr (Or.inl (by norm_num))⟩
  rw [sphereKernel_piecewise hn hp]
  have hsub : |(1 / 2 : ℝ) - 1 / 2| = 0 := by norm_num
  have hadd : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [hsub, hadd, ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hr h).elim]

/-- Integral formula for `g_n(r, 1/2, 1/2)` (Eq. (39)) when `n ≥ 2`. -/
theorem sphereKernelGap_half_half {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    sphereKernelGap n r (1 / 2) (1 / 2) =
      ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / (sphereArea n) ^ 2) *
        ∫ u in r..1, u ^ (1 - (n : ℝ)) *
          ∫ p in (0 : ℝ)..(u ^ 2),
            p ^ (((n : ℝ) - 3) / 2) * (1 - p) ^ (((n : ℝ) - 3) / 2) := by
  rw [sphereKernelGap_of_two_le hn]
  have hadd : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have harg : ∀ u : ℝ, (u ^ 2 - (1 / 2 - 1 / 2 : ℝ) ^ 2) / (4 * (1 / 2) * (1 / 2)) = u ^ 2 :=
    fun u ↦ by ring
  simp_rw [hadd, harg]

/-- One-dimensional gap at `s = t = 1/2` (repaired line 479): `g_1(r, 1/2, 1/2) = (1 - r) / 4`. -/
theorem sphereKernelGap_one_half_half (r : ℝ) :
    sphereKernelGap 1 r (1 / 2) (1 / 2) = (1 - r) / 4 := by
  rw [sphereKernelGap_one]; ring

/-- Value at the origin for `s = t = 1/2`: `k_n(0, 1/2, 1/2) = G_n(1/2)` for `n ≥ 1`. -/
theorem sphereKernel_half_half_zero {n : ℕ} (hn : 1 ≤ n) :
    sphereKernel n 0 (1 / 2) (1 / 2) = fundamentalSolution n (1 / 2) := by
  have hp : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ nonnegPairDomain :=
    mem_nonnegPairDomain.mpr ⟨by norm_num, by norm_num, Or.inl (by norm_num)⟩
  rw [sphereKernel_zero_eq_max hn hp, max_self]

/-- Auxiliary radial deformation at `s = t = 1/2` (Eq. (42)): for `n ≥ 1` and `u : ℝ`,
`k_n(√u, 1/2, 1/2) - (if u ≤ 1 then G_n(1) else G_n(√u)) = if u ≤ 1 then g_n(√u, 1/2, 1/2) else 0`.
-/
theorem radialDeformAux_half_half {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    sphereKernel n (√u) (1 / 2) (1 / 2) -
        (if u ≤ 1 then fundamentalSolution n 1 else fundamentalSolution n (√u)) =
      if u ≤ 1 then sphereKernelGap n (√u) (1 / 2) (1 / 2) else 0 := by
  rw [sphereKernel_half_half_piecewise hn (Real.sqrt_nonneg u)]
  by_cases hu1 : u ≤ 1
  · have hsq : √u ≤ 1 := Real.sqrt_le_one.mpr hu1
    simp only [hsq, hu1, ↓reduceIte]; ring
  · have hsq : ¬ √u ≤ 1 := fun h ↦ hu1 (Real.sqrt_le_one.mp h)
    simp only [hsq, hu1, ↓reduceIte, sub_self]

/-! ### Section 2: Approximating shell kernel sequence `ω̂_k` (Eq. (40)) -/

/-- Shell-approximating radial kernel `ω̂_k(r)` (Eq. (40)): supported on `[1/2 - 1/k, 1/2)`
with density `k * r^(1 - n) / S_{n-1}`. Using the half-open interval `[1/2 - 1/k, 1/2)` differs
from `[1/2 - 1/k, 1/2]` only at the measure-zero singleton `{1/2}` and gives exact pointwise
agreement with `kernelOfWeight n 1 (shellWeight n k)` for `k ≥ 3`. -/
def shellKernel (n k : ℕ) (r : ℝ) : ℝ :=
  if (1 / 2 : ℝ) - (k : ℝ)⁻¹ ≤ r ∧ r < 1 / 2 then (k : ℝ) * r ^ (1 - (n : ℝ)) / sphereArea n
  else 0

/-- Defining equation for `shellKernel`. -/
theorem shellKernel_def (n k : ℕ) (r : ℝ) :
    shellKernel n k r =
      if (1 / 2 : ℝ) - (k : ℝ)⁻¹ ≤ r ∧ r < 1 / 2 then (k : ℝ) * r ^ (1 - (n : ℝ)) / sphereArea n
      else 0 := by
  rw [shellKernel]

/-- Radial `L_{1,+}(0, 1/2)` weight `w_k` whose `ν = 1` kernel `kernelOfWeight n 1 w_k` reproduces
`shellKernel n k` pointwise for all `k ≥ 3`. -/
def shellWeight (n k : ℕ) (r : ℝ) : ℝ :=
  if (1 / 2 : ℝ) - (k : ℝ)⁻¹ ≤ r ∧ r < 1 / 2 then
    (k : ℝ) / sphereArea n * r ^ (-(((n : ℝ) + kroneckerOne n) / 2))
  else 0

/-- Defining equation for `shellWeight`. -/
theorem shellWeight_def (n k : ℕ) (r : ℝ) :
    shellWeight n k r =
      if (1 / 2 : ℝ) - (k : ℝ)⁻¹ ≤ r ∧ r < 1 / 2 then
        (k : ℝ) / sphereArea n * r ^ (-(((n : ℝ) + kroneckerOne n) / 2))
      else 0 := by
  rw [shellWeight]

private lemma half_sub_inv_ge_sixth {k : ℕ} (hk : 3 ≤ k) :
    (1 / 6 : ℝ) ≤ (1 / 2 : ℝ) - (k : ℝ)⁻¹ := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hinv : (k : ℝ)⁻¹ ≤ 1 / 3 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk'
  linarith

private lemma half_sub_inv_pos {k : ℕ} (hk : 3 ≤ k) : 0 < (1 / 2 : ℝ) - (k : ℝ)⁻¹ :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 6) (half_sub_inv_ge_sixth hk)

private lemma half_sub_inv_lt_half {k : ℕ} (hk : 3 ≤ k) : (1 / 2 : ℝ) - (k : ℝ)⁻¹ < 1 / 2 := by
  have hk' : (0 : ℝ) < k := by positivity
  linarith [inv_pos.mpr hk']

private lemma Ico_shell_subset_radialDomain {k : ℕ} (hk : 3 ≤ k) :
    Ico ((1 / 2 : ℝ) - (k : ℝ)⁻¹) (1 / 2) ⊆ radialDomain := fun _ ht ↦
  mem_radialDomain.mpr ⟨lt_of_lt_of_le (half_sub_inv_pos hk) ht.1, ht.2⟩

private lemma shellKernel_eq_zero_of_notMem {n k : ℕ} (hk : 3 ≤ k) {r : ℝ}
    (hr : r ∉ radialDomain) : shellKernel n k r = 0 := by
  rw [shellKernel_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hr (Ico_shell_subset_radialDomain hk h)).elim

private lemma pow_mul_shellKernel_eq_indicator {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (r : ℝ) :
    r ^ (n - 1) * shellKernel n k r =
      (Ico ((1 / 2 : ℝ) - (k : ℝ)⁻¹) (1 / 2)).indicator (fun _ ↦ (k : ℝ) / sphereArea n) r := by
  rw [shellKernel_def]
  by_cases h : (1 / 2 : ℝ) - (k : ℝ)⁻¹ ≤ r ∧ r < 1 / 2
  · have hr0 : 0 < r := lt_of_lt_of_le (half_sub_inv_pos hk) h.1
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
      Set.indicator_of_mem (show r ∈ Ico ((1 / 2 : ℝ) - (k : ℝ)⁻¹) (1 / 2) from h),
      ← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one,
      show r ^ ((n : ℝ) - 1) * ((k : ℝ) * r ^ (1 - (n : ℝ)) / sphereArea n) =
        ((k : ℝ) / sphereArea n) * (r ^ ((n : ℝ) - 1) * r ^ (1 - (n : ℝ))) by ring,
      ← Real.rpow_add hr0, show ((n : ℝ) - 1) + (1 - (n : ℝ)) = 0 by ring,
      Real.rpow_zero, mul_one]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, mul_zero,
      Set.indicator_of_notMem (show r ∉ Ico ((1 / 2 : ℝ) - (k : ℝ)⁻¹) (1 / 2) from h)]

/-- Pointwise identification of `shellKernel n k` with `kernelOfWeight n 1 (shellWeight n k)` for
all `k ≥ 3`. -/
theorem shellKernel_eq_kernelOfWeight {n k : ℕ} (hk : 3 ≤ k) (r : ℝ) :
    shellKernel n k r = kernelOfWeight n 1 (shellWeight n k) r := by
  rw [shellKernel_def]
  by_cases h : (1 / 2 : ℝ) - (k : ℝ)⁻¹ ≤ r ∧ r < 1 / 2
  · have hmem : r ∈ radialDomain := Ico_shell_subset_radialDomain hk h
    have hr0 : 0 < r := (mem_radialDomain.mp hmem).1
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, kernelOfWeight_of_mem hmem, shellWeight_def,
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
      show r ^ (-(((n : ℝ) - kroneckerOne n) / 2) + 1) *
          ((k : ℝ) / sphereArea n * r ^ (-(((n : ℝ) + kroneckerOne n) / 2))) =
        ((k : ℝ) / sphereArea n) *
          (r ^ (-(((n : ℝ) - kroneckerOne n) / 2) + 1) *
            r ^ (-(((n : ℝ) + kroneckerOne n) / 2))) by ring,
      ← Real.rpow_add hr0,
      show (-(((n : ℝ) - kroneckerOne n) / 2) + 1) + -(((n : ℝ) + kroneckerOne n) / 2) =
        1 - (n : ℝ) by ring]
    ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    by_cases hmem : r ∈ radialDomain
    · rw [kernelOfWeight_of_mem hmem, shellWeight_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
        mul_zero]
    · rw [kernelOfWeight_of_notMem hmem]

/-- For `n ≥ 1` and `k ≥ 3`, `shellWeight n k` is a normalized radial weight at `ν = 1`. -/
theorem isNormalizedRadialWeight_shellWeight {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    IsNormalizedRadialWeight n 1 (shellWeight n k) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  set a : ℝ := (1 / 2 : ℝ) - (k : ℝ)⁻¹
  have ha_pos : 0 < a := half_sub_inv_pos hk
  have ha_le : a ≤ 1 / 2 := (half_sub_inv_lt_half hk).le
  refine isNormalizedRadialWeight_iff.mpr ⟨?_, ?_, ?_⟩
  · have hcont : ContinuousOn
        (fun r : ℝ ↦ (k : ℝ) / sphereArea n * r ^ (-(((n : ℝ) + kroneckerOne n) / 2)))
        (Icc a (1 / 2)) := fun r hr ↦
      (continuousAt_const.mul (continuousAt_id.rpow_const
        (Or.inl (lt_of_lt_of_le ha_pos hr.1).ne'))).continuousWithinAt
    have hind : shellWeight n k = (Ico a (1 / 2)).indicator
        (fun r : ℝ ↦ (k : ℝ) / sphereArea n * r ^ (-(((n : ℝ) + kroneckerOne n) / 2))) := by
      ext r; rw [shellWeight_def]
      by_cases h : a ≤ r ∧ r < 1 / 2
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, Set.indicator_of_mem h]
      · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, Set.indicator_of_notMem h]
    rw [hind]
    exact (((hcont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
      ).integrable_indicator measurableSet_Ico).integrableOn
  · refine Eventually.of_forall fun r ↦ ?_
    rw [shellWeight_def]
    split_ifs with h
    · exact mul_nonneg (div_nonneg hk_pos.le (sphereArea_pos n).le)
        (Real.rpow_nonneg (le_trans ha_pos.le h.1) _)
    · exact le_rfl
  · simp_rw [← shellKernel_eq_kernelOfWeight hk, pow_mul_shellKernel_eq_indicator hn hk]
    rw [setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr (Ico_shell_subset_radialDomain hk), setIntegral_const,
      Real.volume_real_Ico_of_le ha_le, smul_eq_mul]
    have hlen : (1 / 2 : ℝ) - a = (k : ℝ)⁻¹ := by dsimp only [a]; ring
    rw [hlen]; field_simp [sphereArea_ne_zero n, hk_pos.ne']

/-- `L¹` normalization of the shell kernel on `ℝⁿ` (line 492): for `n ≥ 1` and `k ≥ 3`,
`∫_{ℝⁿ} ω̂_k(‖x‖) dx = 1`. -/
theorem integral_shellKernel_norm_eq_one {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    ∫ x : EuclideanSpace ℝ (Fin n), shellKernel n k ‖x‖ = 1 := by
  simp_rw [shellKernel_eq_kernelOfWeight hk]
  exact integral_kernelOfWeight_norm_eq_one hn zero_le_one
    (isNormalizedRadialWeight_shellWeight hn hk)

/-- Reduction of the radial pairing `∫_{ℝⁿ} ω̂_k(‖x‖) φ(‖x‖) dx` to the uniform average of `φ`
on `[1/2 - 1/k, 1/2]` for `n ≥ 1`, `k ≥ 3`, and `φ` continuous on `[0, 1/2]`. -/
theorem integral_shellKernel_mul_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) (1 / 2))) :
    ∫ x : EuclideanSpace ℝ (Fin n), shellKernel n k ‖x‖ * φ ‖x‖ =
      (k : ℝ) * ∫ r in ((1 / 2 : ℝ) - (k : ℝ)⁻¹)..(1 / 2), φ r := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  set a : ℝ := (1 / 2 : ℝ) - (k : ℝ)⁻¹
  have ha_pos : 0 < a := half_sub_inv_pos hk
  have ha_le : a ≤ 1 / 2 := (half_sub_inv_lt_half hk).le
  set f : ℝ → ℝ := fun r ↦ shellKernel n k r * φ r
  have hprod : (fun r : ℝ ↦ r ^ (n - 1) * f r) =
      (Ico a (1 / 2)).indicator (fun r ↦ ((k : ℝ) / sphereArea n) * φ r) := by
    ext r
    have hrew : r ^ (n - 1) * f r = (r ^ (n - 1) * shellKernel n k r) * φ r := by
      dsimp only [f]; ring
    rw [hrew, pow_mul_shellKernel_eq_indicator hn hk]
    by_cases h : r ∈ Ico a (1 / 2)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  have hf_rad_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * f r) radialDomain volume := by
    rw [hprod]
    have hsub_Icc : Icc a (1 / 2) ⊆ Icc (0 : ℝ) (1 / 2) := fun _ hr ↦ ⟨ha_pos.le.trans hr.1, hr.2⟩
    have hcont : ContinuousOn (fun r ↦ ((k : ℝ) / sphereArea n) * φ r) (Icc a (1 / 2)) :=
      continuousOn_const.mul (hφ.mono hsub_Icc)
    exact (((hcont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
      ).integrable_indicator measurableSet_Ico).integrableOn
  have hf_supp : ∀ t, t ∉ radialDomain → f t = 0 := fun t ht ↦ by
    dsimp only [f]; rw [shellKernel_eq_zero_of_notMem hk ht, zero_mul]
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) := by
    have hsub := (TauCeti.integrableOn_fun_norm_sub_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (f := f) (c := 0) (r := 1 / 2)).mpr
    simp only [sub_zero, finrank_euclideanSpace_fin, smul_eq_mul, ← radialDomain_eq_Ioo] at hsub
    refine ((hsub hf_rad_int).integrable_indicator measurableSet_ball).congr
      (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy]
      exact (hf_supp ‖y‖ fun hm ↦ hy (mem_ball_zero_iff.mpr (mem_radialDomain.mp hm).2)).symm
  change ∫ x : EuclideanSpace ℝ (Fin n), f ‖x‖ = _
  rw [integral_radial_eq_sphereArea_mul_radialDomain hn hf_int hf_supp, hprod,
    setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (Ico_shell_subset_radialDomain hk), integral_const_mul,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha_le,
    ← mul_assoc, mul_div_cancel₀ _ (sphereArea_ne_zero n)]

/-- Weak convergence of `ω̂_k(‖·‖)` to the spherical shell measure at radius `1/2` (line 490):
for `n ≥ 1` and any radial test function `φ` continuous on `[0, 1/2]` (in particular any
`φ ∈ C(ℝ_+)`), `∫_{ℝⁿ} ω̂_k(‖x‖) φ(‖x‖) dx → φ(1/2)` as `k → ∞`. -/
theorem tendsto_integral_shellKernel_mul {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) (1 / 2))) :
    Tendsto (fun k : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin n), shellKernel n k ‖x‖ * φ ‖x‖)
      atTop (𝓝 (φ (1 / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hφ (1 / 2) ⟨by norm_num, le_rfl⟩) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt δ⁻¹
  refine ⟨max 3 N₀, fun k hk ↦ ?_⟩
  have hk3 : 3 ≤ k := le_trans (le_max_left 3 N₀) hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hinv_lt : (k : ℝ)⁻¹ < δ := by
    have hgt : δ⁻¹ < (k : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right 3 N₀) hk)
    exact (inv_lt_comm₀ hk_pos hδ_pos).mpr hgt
  set a : ℝ := (1 / 2 : ℝ) - (k : ℝ)⁻¹
  have ha_pos : 0 < a := half_sub_inv_pos hk3
  have ha_le : a ≤ 1 / 2 := (half_sub_inv_lt_half hk3).le
  have hsub_Icc : Icc a (1 / 2) ⊆ Icc (0 : ℝ) (1 / 2) := fun _ hr ↦ ⟨ha_pos.le.trans hr.1, hr.2⟩
  have hφ_int : IntervalIntegrable φ volume a (1 / 2) :=
    (hφ.mono hsub_Icc).intervalIntegrable_of_Icc ha_le
  have hlen : (1 / 2 : ℝ) - a = (k : ℝ)⁻¹ := by dsimp only [a]; ring
  have hconst : (k : ℝ) * ∫ _ in a..(1 / 2), φ (1 / 2) = φ (1 / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen, ← mul_assoc,
      mul_inv_cancel₀ hk_pos.ne', one_mul]
  rw [integral_shellKernel_mul_eq hn hk3 hφ, Real.dist_eq]
  have hdiff : (k : ℝ) * (∫ r in a..(1 / 2), φ r) - φ (1 / 2) =
      (k : ℝ) * ∫ r in a..(1 / 2), (φ r - φ (1 / 2)) := by
    conv_lhs => rw [← hconst]
    rw [← mul_sub, ← intervalIntegral.integral_sub hφ_int intervalIntegrable_const]
  rw [hdiff, abs_mul, abs_of_pos hk_pos]
  have hbd : ‖∫ r in a..(1 / 2), (φ r - φ (1 / 2))‖ ≤ (ε / 2) * |(1 / 2 : ℝ) - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r ↦ φ r - φ (1 / 2))
      (C := ε / 2) (a := a) (b := 1 / 2) fun r hr ↦ by
        rw [uIoc_of_le ha_le] at hr
        have hr_mem : r ∈ Icc (0 : ℝ) (1 / 2) := hsub_Icc ⟨hr.1.le, hr.2⟩
        have hdist : dist r (1 / 2) < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
          have : (1 / 2 : ℝ) - r ≤ (k : ℝ)⁻¹ := by dsimp only [a] at hr; linarith [hr.1]
          linarith
        exact le_of_lt (by simpa only [Real.dist_eq, Real.norm_eq_abs] using hδ hr_mem hdist)
  rw [Real.norm_eq_abs, hlen, abs_of_pos (inv_pos.mpr hk_pos)] at hbd
  calc (k : ℝ) * |∫ r in a..(1 / 2), (φ r - φ (1 / 2))|
      ≤ (k : ℝ) * ((ε / 2) * (k : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hbd hk_pos.le
    _ = ε / 2 := by field_simp [hk_pos.ne']
    _ < ε := half_lt_self hε

/-! ### Section 3: Limit transition (Eq. (41)) and exact infimum at the origin -/

private lemma deformedGreenRadial_shellKernel_eq_prod {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    {r : ℝ} (hr : 0 ≤ r) :
    deformedGreenRadial n (shellKernel n k) r =
      (k : ℝ) ^ 2 *
        ∫ p : ℝ × ℝ in Ioc ((1 / 2 : ℝ) - (k : ℝ)⁻¹) (1 / 2) ×ˢ
            Ioc ((1 / 2 : ℝ) - (k : ℝ)⁻¹) (1 / 2),
          sphereKernel n r p.1 p.2 ∂(volume.prod volume) := by
  set a : ℝ := (1 / 2 : ℝ) - (k : ℝ)⁻¹
  have ha_pos : 0 < a := half_sub_inv_pos hk
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp
    (isNormalizedRadialWeight_shellWeight hn hk)
  have hfun : shellKernel n k = kernelOfWeight n 1 (shellWeight n k) :=
    funext (shellKernel_eq_kernelOfWeight hk)
  rw [hfun, deformedGreenRadial_eq_double_integral hn (Or.inl zero_lt_one) hw_int hw_nn hr]
  simp_rw [← hfun]
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (r, p.1, p.2))
      (Icc a (1 / 2) ×ˢ Icc a (1 / 2)) nonnegTripleDomain := fun p hp ↦
    mem_nonnegTripleDomain.mpr ⟨hr, (ha_pos.le.trans hp.1.1), (ha_pos.le.trans hp.2.1),
      Or.inr (Or.inl (lt_of_lt_of_le ha_pos hp.1.1).ne')⟩
  have hcont_k : ContinuousOn (fun p : ℝ × ℝ ↦ sphereKernel n r p.1 p.2)
      (Icc a (1 / 2) ×ˢ Icc a (1 / 2)) :=
    (continuousOn_sphereKernel hn).comp (by fun_prop : Continuous _).continuousOn hmaps
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ sphereKernel n r p.1 p.2)
      (Ioc a (1 / 2) ×ˢ Ioc a (1 / 2)) (volume.prod volume) :=
    (hcont_k.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hinner : ∀ s : ℝ,
      ∫ t in (0 : ℝ)..(1 / 2),
          s ^ (n - 1) * t ^ (n - 1) * shellKernel n k s * shellKernel n k t *
            sphereKernel n r s t =
        (s ^ (n - 1) * shellKernel n k s) * ((k : ℝ) / sphereArea n) *
          ∫ t in Ioc a (1 / 2), sphereKernel n r s t := fun s ↦ by
    rw [intervalIntegral_half_eq_radialDomain]
    have hrew : (fun t : ℝ ↦ s ^ (n - 1) * t ^ (n - 1) * shellKernel n k s *
          shellKernel n k t * sphereKernel n r s t) =
        fun t ↦ (s ^ (n - 1) * shellKernel n k s) *
          ((Ico a (1 / 2)).indicator (fun t ↦ ((k : ℝ) / sphereArea n) *
            sphereKernel n r s t) t) := by
      ext t
      have hmul : s ^ (n - 1) * t ^ (n - 1) * shellKernel n k s * shellKernel n k t *
          sphereKernel n r s t =
          (s ^ (n - 1) * shellKernel n k s) * ((t ^ (n - 1) * shellKernel n k t) *
            sphereKernel n r s t) := by ring
      rw [hmul, pow_mul_shellKernel_eq_indicator hn hk t]
      by_cases ht : t ∈ Ico a (1 / 2)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
    rw [hrew, integral_const_mul, setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr (Ico_shell_subset_radialDomain hk), integral_const_mul,
      MeasureTheory.integral_Ico_eq_integral_Ioc]
    ring
  simp_rw [hinner]
  rw [intervalIntegral_half_eq_radialDomain]
  have houter : (fun s : ℝ ↦ (s ^ (n - 1) * shellKernel n k s) * ((k : ℝ) / sphereArea n) *
        ∫ t in Ioc a (1 / 2), sphereKernel n r s t) =
      (Ico a (1 / 2)).indicator (fun s ↦ (((k : ℝ) / sphereArea n) * ((k : ℝ) / sphereArea n)) *
        ∫ t in Ioc a (1 / 2), sphereKernel n r s t) := by
    ext s
    rw [pow_mul_shellKernel_eq_indicator hn hk]
    by_cases hs : s ∈ Ico a (1 / 2)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, zero_mul, zero_mul]
  rw [houter, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (Ico_shell_subset_radialDomain hk), integral_const_mul,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← Measure.prod_restrict]
  have hint_prod' : Integrable (fun p : ℝ × ℝ ↦ sphereKernel n r p.1 p.2)
      ((volume.restrict (Ioc a (1 / 2))).prod (volume.restrict (Ioc a (1 / 2)))) := by
    rw [Measure.prod_restrict]; exact hint_prod
  have hfub : ∫ s in Ioc a (1 / 2), ∫ t in Ioc a (1 / 2), sphereKernel n r s t =
      ∫ p : ℝ × ℝ, sphereKernel n r p.1 p.2
        ∂((volume.restrict (Ioc a (1 / 2))).prod (volume.restrict (Ioc a (1 / 2)))) :=
    (integral_prod _ hint_prod').symm
  rw [hfub, ← mul_assoc]
  have hcoeff : (sphereArea n) ^ 2 * (((k : ℝ) / sphereArea n) * ((k : ℝ) / sphereArea n)) =
      (k : ℝ) ^ 2 := by
    field_simp [sphereArea_ne_zero n]
  rw [hcoeff]

/-- **Limit transition for `G_{n, ω̂_k}` (Eq. (41))**: for `n ≥ 1` and `r ≥ 0`,
`G_{n, ω̂_k}(r) → k_n(r, 1/2, 1/2)` as `k → ∞`. -/
theorem tendsto_deformedGreenRadial_shellKernel {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun k : ℕ ↦ deformedGreenRadial n (shellKernel n k) r) atTop
      (𝓝 (sphereKernel n r (1 / 2) (1 / 2))) := by
  set S : Set (ℝ × ℝ) := Icc (1 / 6 : ℝ) (1 / 2) ×ˢ Icc (1 / 6 : ℝ) (1 / 2)
  set F : ℝ × ℝ → ℝ := fun p ↦ sphereKernel n r p.1 p.2
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (r, p.1, p.2)) S nonnegTripleDomain := fun p hp ↦
    mem_nonnegTripleDomain.mpr ⟨hr, (by linarith [hp.1.1]), (by linarith [hp.2.1]),
      Or.inr (Or.inl (by linarith [hp.1.1]))⟩
  have hF_cont : ContinuousOn F S :=
    (continuousOn_sphereKernel hn).comp (by fun_prop : Continuous _).continuousOn hmaps
  have hhalf_mem : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ S :=
    ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hF_cont ((1 / 2 : ℝ), (1 / 2 : ℝ)) hhalf_mem) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt δ⁻¹
  refine ⟨max 3 N₀, fun k hk ↦ ?_⟩
  have hk3 : 3 ≤ k := le_trans (le_max_left 3 N₀) hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hinv_lt : (k : ℝ)⁻¹ < δ := by
    have hgt : δ⁻¹ < (k : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right 3 N₀) hk)
    exact (inv_lt_comm₀ hk_pos hδ_pos).mpr hgt
  set a : ℝ := (1 / 2 : ℝ) - (k : ℝ)⁻¹
  have ha_sixth : (1 / 6 : ℝ) ≤ a := half_sub_inv_ge_sixth hk3
  have ha_le : a ≤ 1 / 2 := (half_sub_inv_lt_half hk3).le
  set Q : Set (ℝ × ℝ) := Ioc a (1 / 2) ×ˢ Ioc a (1 / 2)
  have hQ_sub : Q ⊆ S := prod_mono
    (fun _ hx ↦ ⟨ha_sixth.trans hx.1.le, hx.2⟩) (fun _ hx ↦ ⟨ha_sixth.trans hx.1.le, hx.2⟩)
  have hlen : (1 / 2 : ℝ) - a = (k : ℝ)⁻¹ := by dsimp only [a]; ring
  have hvolQ : (volume.prod volume).real Q = ((k : ℝ)⁻¹) ^ 2 := by
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
      Real.volume_real_Ioc_of_le ha_le, hlen, sq]
  have hQ_fin : (volume.prod volume) Q < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have hF_intQ : IntegrableOn F Q (volume.prod volume) :=
    (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hQ_sub
  have hc_intQ : IntegrableOn (fun _ : ℝ × ℝ ↦ F (1 / 2, 1 / 2)) Q (volume.prod volume) :=
    integrableOn_const hQ_fin.ne
  have hconst : (k : ℝ) ^ 2 * ∫ _ in Q, F (1 / 2, 1 / 2) ∂(volume.prod volume) =
      F (1 / 2, 1 / 2) := by
    rw [setIntegral_const, smul_eq_mul, hvolQ]
    field_simp [hk_pos.ne']
  rw [deformedGreenRadial_shellKernel_eq_prod hn hk3 hr, Real.dist_eq]
  have hdiff : (k : ℝ) ^ 2 * (∫ p in Q, F p ∂(volume.prod volume)) - F (1 / 2, 1 / 2) =
      (k : ℝ) ^ 2 * ∫ p in Q, (F p - F (1 / 2, 1 / 2)) ∂(volume.prod volume) := by
    conv_lhs => rw [← hconst]
    rw [← mul_sub, ← integral_sub hF_intQ hc_intQ]
  rw [hdiff, abs_mul, abs_of_pos (sq_pos_of_pos hk_pos)]
  have hbd : ‖∫ p in Q, (F p - F (1 / 2, 1 / 2)) ∂(volume.prod volume)‖ ≤
      (ε / 2) * (volume.prod volume).real Q :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const hQ_fin fun p hp ↦ by
      have hpS : p ∈ S := hQ_sub hp
      have hp1 : a < p.1 := hp.1.1
      have hp2 : a < p.2 := hp.2.1
      have hdist1 : dist p.1 (1 / 2) < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hp.1.2)]
        have : (1 / 2 : ℝ) - p.1 ≤ (k : ℝ)⁻¹ := by dsimp only [a] at hp1; linarith
        linarith
      have hdist2 : dist p.2 (1 / 2) < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hp.2.2)]
        have : (1 / 2 : ℝ) - p.2 ≤ (k : ℝ)⁻¹ := by dsimp only [a] at hp2; linarith
        linarith
      have hdist : dist p ((1 / 2 : ℝ), (1 / 2 : ℝ)) < δ := by
        rw [Prod.dist_eq]; exact max_lt hdist1 hdist2
      exact le_of_lt (by simpa only [Real.dist_eq, Real.norm_eq_abs] using hδ hpS hdist)
  rw [Real.norm_eq_abs, hvolQ] at hbd
  calc (k : ℝ) ^ 2 * |∫ p in Q, (F p - F (1 / 2, 1 / 2)) ∂(volume.prod volume)|
      ≤ (k : ℝ) ^ 2 * ((ε / 2) * ((k : ℝ)⁻¹) ^ 2) := mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
    _ = ε / 2 := by field_simp [hk_pos.ne']
    _ < ε := half_lt_self hε

/-- Vector-argument limit transition (Eq. (41)): for `n ≥ 1` and `x ∈ ℝⁿ`,
`G_{n, ω̂_k}(x) → k_n(‖x‖, 1/2, 1/2)` as `k → ∞`. -/
theorem tendsto_deformedGreen_shellKernel {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ deformedGreen n (shellKernel n k) x) atTop
      (𝓝 (sphereKernel n ‖x‖ (1 / 2) (1 / 2))) := by
  refine (tendsto_deformedGreenRadial_shellKernel hn (norm_nonneg x)).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp
    (isNormalizedRadialWeight_shellWeight hn hk)
  have hfun : shellKernel n k = kernelOfWeight n 1 (shellWeight n k) :=
    funext (shellKernel_eq_kernelOfWeight hk)
  rw [hfun, deformedGreen_eq_radial hn (Or.inl zero_lt_one) hw_int hw_nn x]

/-- Limit transition for the auxiliary radial deformation (Eq. (42)): for `n ≥ 1` and
`u : ℝ`, `radialDeformAux n (shellKernel n k) u → if u ≤ 1 then g_n(√u, 1/2, 1/2) else 0`. -/
theorem tendsto_radialDeformAux_shellKernel {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    Tendsto (fun k : ℕ ↦ radialDeformAux n (shellKernel n k) u) atTop
      (𝓝 (if u ≤ 1 then sphereKernelGap n (√u) (1 / 2) (1 / 2) else 0)) := by
  by_cases hu1 : u ≤ 1
  · simp_rw [radialDeformAux_def, ite_eq_left_iff.mpr fun h ↦ (h hu1).elim]
    have hlim : sphereKernel n (√u) (1 / 2) (1 / 2) - fundamentalSolution n 1 =
        sphereKernelGap n (√u) (1 / 2) (1 / 2) := by
      rw [sphereKernel_half_half_piecewise hn (Real.sqrt_nonneg u),
        ite_eq_left_iff.mpr fun h ↦ (h (Real.sqrt_le_one.mpr hu1)).elim]; ring
    rw [← hlim]
    exact (tendsto_deformedGreenRadial_shellKernel hn (Real.sqrt_nonneg u)).sub tendsto_const_nhds
  · simp_rw [radialDeformAux_def, ite_eq_right_iff.mpr fun h ↦ (hu1 h).elim]
    exact tendsto_const_nhds

/-- Explicit origin value for the shell kernel `ω̂_k` (repaired line 512, restoring the missing
`k^2` factor): for `n ≥ 1` and `k ≥ 3`,
`G_{n, ω̂_k}(0) = G_n(1/2) + (k^2 / S_{n-1}) ∫_{1/2 - 1/k}^{1/2} s^(1 - n) (s - 1/2 + 1/k)^2 ds`.
-/
theorem deformedGreenRadial_shellKernel_zero_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    deformedGreenRadial n (shellKernel n k) 0 =
      fundamentalSolution n (1 / 2) +
        ((k : ℝ) ^ 2 / sphereArea n) *
          ∫ s in ((1 / 2 : ℝ) - (k : ℝ)⁻¹)..(1 / 2),
            s ^ (1 - (n : ℝ)) * (s - 1 / 2 + (k : ℝ)⁻¹) ^ 2 := by
  set a : ℝ := (1 / 2 : ℝ) - (k : ℝ)⁻¹
  have ha_pos : 0 < a := half_sub_inv_pos hk
  have ha_le : a ≤ 1 / 2 := (half_sub_inv_lt_half hk).le
  have hfun : shellKernel n k = kernelOfWeight n 1 (shellWeight n k) :=
    funext (shellKernel_eq_kernelOfWeight hk)
  rw [hfun, deformedGreenRadial_zero_eq_greenZeroVal2 hn (Or.inl zero_lt_one)
    (isNormalizedRadialWeight_shellWeight hn hk), greenZeroVal2_def]
  simp_rw [← hfun]
  congr 1
  have hinner : ∀ s ∈ radialDomain,
      ∫ t in (0 : ℝ)..s, t ^ (n - 1) * shellKernel n k t =
        if a ≤ s then ((k : ℝ) / sphereArea n) * (s - a) else 0 := fun s hs ↦ by
    obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs
    simp_rw [pow_mul_shellKernel_eq_indicator hn hk]
    rw [intervalIntegral.integral_of_le hs0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Ico]
    by_cases hsa : a ≤ s
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hsa).elim]
      have hset : Ioo 0 s ∩ Ico a (1 / 2) = Ico a s := by
        ext t; simp only [mem_inter_iff, mem_Ico, mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩,
          fun h ↦ ⟨⟨lt_of_lt_of_le ha_pos h.1, h.2⟩, ⟨h.1, lt_trans h.2 hs2⟩⟩⟩
      rw [hset, setIntegral_const, Real.volume_real_Ico_of_le hsa, smul_eq_mul, mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hsa h).elim]
      have hset : Ioo 0 s ∩ Ico a (1 / 2) = ∅ := by
        ext t; simp only [mem_inter_iff, mem_Ico, mem_Ioo, mem_empty_iff_false, iff_false]
        intro h; exact hsa (le_trans h.2.1 h.1.2.le)
      rw [hset, setIntegral_empty]
  rw [intervalIntegral_half_eq_radialDomain]
  have houter : ∀ s ∈ radialDomain,
      s ^ (1 - (n : ℝ)) * (∫ t in (0 : ℝ)..s, t ^ (n - 1) * shellKernel n k t) ^ 2 =
        (Ico a (1 / 2)).indicator
          (fun s ↦ ((k : ℝ) ^ 2 / (sphereArea n) ^ 2) *
            (s ^ (1 - (n : ℝ)) * (s - 1 / 2 + (k : ℝ)⁻¹) ^ 2)) s := fun s hs ↦ by
    rw [hinner s hs]
    by_cases hsa : a ≤ s
    · have hmem : s ∈ Ico a (1 / 2) := ⟨hsa, (mem_radialDomain.mp hs).2⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h hsa).elim, Set.indicator_of_mem hmem]
      have hsub : s - a = s - 1 / 2 + (k : ℝ)⁻¹ := by dsimp only [a]; ring
      rw [hsub]; ring
    · have hnot : s ∉ Ico a (1 / 2) := fun h ↦ hsa h.1
      rw [ite_eq_right_iff.mpr fun h ↦ (hsa h).elim, Set.indicator_of_notMem hnot,
        zero_pow two_ne_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_radialDomain houter,
    setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (Ico_shell_subset_radialDomain hk), integral_const_mul,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha_le,
    ← mul_assoc]
  have hcoeff : sphereArea n * ((k : ℝ) ^ 2 / (sphereArea n) ^ 2) = (k : ℝ) ^ 2 / sphereArea n := by
    field_simp [sphereArea_ne_zero n]
  rw [hcoeff]

/-- Explicit `O(1/k)` upper bound on the origin excess `G_{n, ω̂_k}(0) - G_n(1/2)` for `n ≥ 1`
and `k ≥ 3`. -/
theorem deformedGreenRadial_shellKernel_zero_le {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    deformedGreenRadial n (shellKernel n k) 0 ≤
      fundamentalSolution n (1 / 2) + ((6 : ℝ) ^ (n - 1) / sphereArea n) * (k : ℝ)⁻¹ := by
  set a : ℝ := (1 / 2 : ℝ) - (k : ℝ)⁻¹
  have hk_pos : (0 : ℝ) < k := by positivity
  have ha_sixth : (1 / 6 : ℝ) ≤ a := half_sub_inv_ge_sixth hk
  have ha_le : a ≤ 1 / 2 := (half_sub_inv_lt_half hk).le
  have hlen : (1 / 2 : ℝ) - a = (k : ℝ)⁻¹ := by dsimp only [a]; ring
  have hbd : ∫ s in a..(1 / 2), s ^ (1 - (n : ℝ)) * (s - 1 / 2 + (k : ℝ)⁻¹) ^ 2 ≤
      (6 : ℝ) ^ (n - 1) * ((k : ℝ)⁻¹) ^ 3 := by
    have hnorm : ‖∫ s in a..(1 / 2), s ^ (1 - (n : ℝ)) * (s - 1 / 2 + (k : ℝ)⁻¹) ^ 2‖ ≤
        ((6 : ℝ) ^ (n - 1) * ((k : ℝ)⁻¹) ^ 2) * |(1 / 2 : ℝ) - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s : ℝ ↦ s ^ (1 - (n : ℝ)) * (s - 1 / 2 + (k : ℝ)⁻¹) ^ 2)
        (C := (6 : ℝ) ^ (n - 1) * ((k : ℝ)⁻¹) ^ 2) (a := a) (b := 1 / 2) fun s hs ↦ by
          rw [uIoc_of_le ha_le] at hs
          have hs_sixth : (1 / 6 : ℝ) ≤ s := ha_sixth.trans hs.1.le
          have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) hs_sixth
          have hpow_le : s ^ (1 - (n : ℝ)) ≤ (6 : ℝ) ^ (n - 1) := by
            rw [show (1 : ℝ) - (n : ℝ) = -(((n - 1 : ℕ) : ℝ)) by
                  rw [Nat.cast_sub hn, Nat.cast_one]; ring,
              Real.rpow_neg hs_pos.le, Real.rpow_natCast]
            have hle : (1 / 6 : ℝ) ^ (n - 1) ≤ s ^ (n - 1) :=
              pow_le_pow_left₀ (by norm_num) hs_sixth (n - 1)
            have hinv : (s ^ (n - 1))⁻¹ ≤ ((1 / 6 : ℝ) ^ (n - 1))⁻¹ :=
              inv_anti₀ (by positivity) hle
            rwa [one_div, inv_pow, inv_inv] at hinv
          have hsq_nn : 0 ≤ s - 1 / 2 + (k : ℝ)⁻¹ := by dsimp only [a] at hs; linarith [hs.1]
          have hsq_hi : s - 1 / 2 + (k : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := by linarith [hs.2]
          have hsq_le : (s - 1 / 2 + (k : ℝ)⁻¹) ^ 2 ≤ ((k : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_left₀ hsq_nn hsq_hi 2
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs_pos.le _)
            (sq_nonneg _))]
          exact mul_le_mul hpow_le hsq_le (sq_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, hlen, abs_of_pos (inv_pos.mpr hk_pos)] at hnorm
    exact (le_abs_self _).trans (hnorm.trans_eq (by ring))
  rw [deformedGreenRadial_shellKernel_zero_eq hn hk]
  dsimp only [a] at hbd
  have hmul := mul_le_mul_of_nonneg_left hbd (div_nonneg (sq_nonneg (k : ℝ)) (sphereArea_pos n).le)
  have hsimp : ((k : ℝ) ^ 2 / sphereArea n) * ((6 : ℝ) ^ (n - 1) * ((k : ℝ)⁻¹) ^ 3) =
      ((6 : ℝ) ^ (n - 1) / sphereArea n) * (k : ℝ)⁻¹ := by
    field_simp [hk_pos.ne', sphereArea_ne_zero n]
  linarith

/-- Convergence at the origin (lines 511–515): for `n ≥ 1`,
`G_{n, ω̂_k}(0) → G_n(1/2)` as `k → ∞`. -/
theorem tendsto_deformedGreenRadial_shellKernel_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ ↦ deformedGreenRadial n (shellKernel n k) 0) atTop
      (𝓝 (fundamentalSolution n (1 / 2))) :=
  sphereKernel_half_half_zero hn ▸ tendsto_deformedGreenRadial_shellKernel hn le_rfl

/-- **Exact infimum at the origin**: for `n ≥ 1`, `G_n(1/2)` is the exact greatest lower bound
of `{G_{n, ω}(0)}` over all normalized radial kernels `ω = kernelOfWeight n ν w` satisfying the
standing condition `ν > 0` (or `n ≠ 2` and `ν = 0`). -/
theorem isGLB_deformedGreenRadial_zero {n : ℕ} (hn : 1 ≤ n) :
    IsGLB
      {y : ℝ | ∃ (ν : ℝ) (w : ℝ → ℝ),
        (0 < ν ∨ (n ≠ 2 ∧ ν = 0)) ∧ IsNormalizedRadialWeight n ν w ∧
          y = deformedGreenRadial n (kernelOfWeight n ν w) 0}
      (fundamentalSolution n (1 / 2)) := by
  refine ⟨?_, ?_⟩
  · rintro y ⟨ν, w, hν, hw, rfl⟩
    exact fundamentalSolution_half_le_deformedGreenRadial_zero hn hν hw
  · intro b hb
    refine ge_of_tendsto (tendsto_deformedGreenRadial_shellKernel_zero hn) ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hmem : deformedGreenRadial n (shellKernel n k) 0 ∈
        {y : ℝ | ∃ (ν : ℝ) (w : ℝ → ℝ),
          (0 < ν ∨ (n ≠ 2 ∧ ν = 0)) ∧ IsNormalizedRadialWeight n ν w ∧
            y = deformedGreenRadial n (kernelOfWeight n ν w) 0} :=
      ⟨1, shellWeight n k, Or.inl zero_lt_one, isNormalizedRadialWeight_shellWeight hn hk,
        by rw [funext (shellKernel_eq_kernelOfWeight hk)]⟩
    exact hb hmem

end Papers.arxiv_2603_28235
