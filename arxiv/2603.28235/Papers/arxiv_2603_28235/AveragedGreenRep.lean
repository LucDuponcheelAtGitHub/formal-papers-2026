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

public import Papers.arxiv_2603_28235.SphereKernel
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Quasi-Locally Averaged Fundamental Solution: Double-Integral Representation

Formalizes radial `L¹` integrability and normalization (Eq. (2)), joint integrability of
the double-averaging integrand, and the double-integral representation (Eq. (16)) from
`35-eng.tex` (`arXiv:2603.28235v1`), together with shared radial
weight and kernel bounds reused by `AveragedGreenBasic.lean`.

All proofs in this module use only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.28235».integrable_kernelOfWeight_norm`,
  `Papers.«arxiv-2603.28235».integral_kernelOfWeight_norm_eq_one`,
  `Papers.«arxiv-2603.28235».integral_radial_eq_sphereArea_mul`,
  `Papers.«arxiv-2603.28235».integral_radial_eq_sphereArea_mul_radialDomain`:
  radial `L¹` integrability, normalization (Eq. (2)), and polar-coordinate formulas.
* `Papers.«arxiv-2603.28235».integrable_deformedGreen_prod`,
  `Papers.«arxiv-2603.28235».deformedGreen_eq_radial`,
  `Papers.«arxiv-2603.28235».deformedGreen_eq_double_integral`,
  `Papers.«arxiv-2603.28235».deformedGreenRadial_eq_double_integral`,
  `Papers.«arxiv-2603.28235».deformedGreenRadial_even`:
  joint integrability and double-integral representation (Eq. (16)).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal Real

/-! ### Shared helpers for `radialDomain`, spherical measure, and radial weights -/

/-- `radialDomain` equals the open interval `(0, 1 / 2)`. -/
lemma radialDomain_eq_Ioo : radialDomain = Ioo (0 : ℝ) (1 / 2) := by
  ext t; exact mem_radialDomain

/-- `radialDomain` is Lebesgue measurable. -/
lemma measurableSet_radialDomain : MeasurableSet radialDomain :=
  radialDomain_eq_Ioo ▸ measurableSet_Ioo

/-- Interval integrals over `0 .. 1 / 2` coincide with set integrals over `radialDomain`. -/
lemma intervalIntegral_half_eq_radialDomain (f : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..(1 / 2), f s = ∫ s in radialDomain, f s := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← radialDomain_eq_Ioo]

private lemma nontrivial_euclideanSpace_fin {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)

private lemma toSphere_volume_univ_eq {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ENNReal.ofReal (sphereArea n) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, sphereArea_eq_gamma hn]

private lemma toSphere_volume_eq_smul_uniform {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ENNReal.ofReal (sphereArea n) • uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [uniformSphereMeasure_def, smul_smul, toSphere_volume_univ_eq hn,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sphereArea_pos n)).ne' ENNReal.ofReal_ne_top,
    one_smul]

private lemma norm_smul_sphere {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖s • (u : EuclideanSpace ℝ (Fin n))‖ = s := by
  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs]

private lemma measurable_fundamentalSolution_local (n : ℕ) :
    Measurable (fundamentalSolution n) := by
  rw [show fundamentalSolution n = fun r ↦ if n = 2 then -(Real.log r) / (2 * Real.pi)
      else r ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * sphereArea n) from
    funext (fundamentalSolution_def n)]
  split_ifs <;> fun_prop

private lemma abs_le_abs_add_abs_of_le_le {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    |b| ≤ |c| + |a| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg c], by linarith [le_abs_self c, abs_nonneg a]⟩

/-- Monotonicity bound `|G_n(b)| ≤ |G_n(a)| + |G_n(c)|` for `0 < a ≤ b ≤ c`. -/
lemma fundamentalSolution_abs_between {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    |fundamentalSolution n b| ≤ |fundamentalSolution n a| + |fundamentalSolution n c| :=
  abs_le_abs_add_abs_of_le_le
    ((strictAntiOn_fundamentalSolution hn).antitoneOn (lt_of_lt_of_le ha hab)
      (lt_of_lt_of_le ha (hab.trans hbc)) hbc)
    ((strictAntiOn_fundamentalSolution hn).antitoneOn ha (lt_of_lt_of_le ha hab) hab)

private lemma radial_exponent_nonneg {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : 0 ≤ ν) :
    0 ≤ ((n : ℝ) + kroneckerOne n) / 2 - 1 + ν := by
  by_cases hn1 : n = 1
  · subst hn1; simp only [kroneckerOne_one, Nat.cast_one]; linarith
  · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    rw [kroneckerOne_of_ne_one hn1]; linarith

/-- Rewriting `t^(n - 1) * ω(t)` as `t^((n + δ_{1n})/2 - 1 + ν) * w(t)` on `radialDomain`. -/
lemma pow_mul_kernelOfWeight_eq {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} {w : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ radialDomain) :
    t ^ (n - 1) * kernelOfWeight n ν w t =
      t ^ (((n : ℝ) + kroneckerOne n) / 2 - 1 + ν) * w t := by
  rw [kernelOfWeight_of_mem ht, ← mul_assoc, ← Real.rpow_natCast t (n - 1),
    ← Real.rpow_add (mem_radialDomain.mp ht).1, Nat.cast_sub hn, Nat.cast_one]
  congr 2; ring

/-- Nonnegativity and domination `0 ≤ t^(n - 1) * ω(t) ≤ w(t)` on `radialDomain`. -/
lemma pow_mul_kernelOfWeight_bound {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : 0 ≤ ν) {w : ℝ → ℝ}
    {t : ℝ} (ht : t ∈ radialDomain) (hwt : 0 ≤ w t) :
    0 ≤ t ^ (n - 1) * kernelOfWeight n ν w t ∧ t ^ (n - 1) * kernelOfWeight n ν w t ≤ w t := by
  obtain ⟨ht0, ht2⟩ := mem_radialDomain.mp ht
  rw [pow_mul_kernelOfWeight_eq hn ht]
  exact ⟨mul_nonneg (Real.rpow_nonneg ht0.le _) hwt,
    mul_le_of_le_one_left hwt
      (Real.rpow_le_one ht0.le (by linarith) (radial_exponent_nonneg hn hν))⟩

/-- Integrability of `t ↦ t^(n - 1) * ω(t)` on `radialDomain` when `w ∈ L_{1,+}(0, 1/2)`. -/
lemma integrableOn_pow_mul_kernelOfWeight {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : 0 ≤ ν)
    {w : ℝ → ℝ} (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) :
    IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * kernelOfWeight n ν w t) radialDomain volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (((n : ℝ) + kroneckerOne n) / 2 - 1 + ν))
      radialDomain := fun t ht ↦
    (continuousAt_id.rpow_const (Or.inl (mem_radialDomain.mp ht).1.ne')).continuousWithinAt
  refine Integrable.mono' hw
    (((hcont.aestronglyMeasurable measurableSet_radialDomain).mul hw.aestronglyMeasurable).congr
      (by filter_upwards [ae_restrict_mem measurableSet_radialDomain] with t ht
          exact (pow_mul_kernelOfWeight_eq hn ht).symm)) ?_
  filter_upwards [ae_restrict_mem measurableSet_radialDomain, hw_nn] with t ht hwt
  rw [Real.norm_of_nonneg (pow_mul_kernelOfWeight_bound hn hν ht hwt).1]
  exact (pow_mul_kernelOfWeight_bound hn hν ht hwt).2

/-- Almost-everywhere membership and nonnegativity of `w` on `radialDomain × radialDomain`. -/
lemma ae_prod_radialDomain {w : ℝ → ℝ}
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)),
      p.1 ∈ radialDomain ∧ p.2 ∈ radialDomain ∧ 0 ≤ w p.1 ∧ 0 ≤ w p.2 := by
  have q1 := Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict radialDomain) (ν := volume.restrict radialDomain)
  have q2 := Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict radialDomain) (ν := volume.restrict radialDomain)
  filter_upwards [q1.ae (ae_restrict_mem measurableSet_radialDomain),
    q2.ae (ae_restrict_mem measurableSet_radialDomain), q1.ae hw_nn, q2.ae hw_nn]
    with p h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Replaces a nonnegative `L¹` function on `s` by a measurable everywhere-nonnegative a.e.
representative. -/
lemma exists_measurable_nonneg_ae {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s volume) (hf_nn : ∀ᵐ t ∂volume.restrict s, 0 ≤ f t) :
    ∃ f₀ : ℝ → ℝ, Measurable f₀ ∧ (∀ t, 0 ≤ f₀ t) ∧ f =ᵐ[volume.restrict s] f₀ ∧
      IntegrableOn f₀ s volume := by
  obtain ⟨f', hf'_sm, hf'_ae⟩ := hf.aestronglyMeasurable
  have hae : f =ᵐ[volume.restrict s] fun t ↦ max (f' t) 0 := by
    filter_upwards [hf'_ae, hf_nn] with t ht hnn; rw [← ht, max_eq_left hnn]
  exact ⟨_, hf'_sm.measurable.max measurable_const, fun _ ↦ le_max_right _ _, hae,
    hf.congr_fun_ae hae⟩

/-- Normalization of a constant on `radialDomain × radialDomain` against `S_{n - 1}^2 ω(s) ω(t)`.
-/
lemma sphereArea_sq_mul_prod_weight {n : ℕ} {ν : ℝ} {w : ℝ → ℝ}
    (hnorm : sphereArea n * ∫ t in radialDomain, t ^ (n - 1) * kernelOfWeight n ν w t = 1)
    (c : ℝ) :
    (sphereArea n) ^ 2 *
        ∫ p : ℝ × ℝ,
          (p.1 ^ (n - 1) * kernelOfWeight n ν w p.1) *
            (p.2 ^ (n - 1) * kernelOfWeight n ν w p.2) * c
          ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)) = c := by
  set ρ : ℝ → ℝ := fun t ↦ t ^ (n - 1) * kernelOfWeight n ν w t
  change (sphereArea n) ^ 2 * ∫ p : ℝ × ℝ, (ρ p.1 * ρ p.2) * c
    ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)) = c
  rw [integral_mul_const, integral_prod_mul ρ ρ, ← mul_assoc,
    show (sphereArea n) ^ 2 * ((∫ s in radialDomain, ρ s) * (∫ t in radialDomain, ρ t)) =
      (sphereArea n * ∫ s in radialDomain, ρ s) ^ 2 by ring,
    hnorm, one_pow, one_mul]

/-! ### Section 1: Radial integrability & `L¹` normalization (Eq. (2)) -/

/-- General polar-coordinate formula for an integrable radial function on `ℝⁿ` (`n ≥ 1`):
`∫_{ℝⁿ} f(‖y‖) dy = S_{n - 1} * ∫_{0}^{∞} s^(n - 1) f(s) ds`. -/
theorem integral_radial_eq_sphereArea_mul {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ f ‖y‖)) :
    ∫ y : EuclideanSpace ℝ (Fin n), f ‖y‖ =
      sphereArea n * ∫ s in Ioi (0 : ℝ), s ^ (n - 1) * f s := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hf, finrank_euclideanSpace_fin]
  have hinner : ∀ s ∈ Ioi (0 : ℝ),
      s ^ (n - 1) • ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f ‖s • (u : EuclideanSpace ℝ (Fin n))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        sphereArea n * (s ^ (n - 1) * f s) := fun s hs ↦ by
    simp_rw [norm_smul_sphere (mem_Ioi.mp hs).le, integral_const, measureReal_def,
      toSphere_volume_univ_eq hn, ENNReal.toReal_ofReal (sphereArea_pos n).le, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]

/-- Polar-coordinate formula for an integrable radial function supported on `Ω = (0, 1/2)`:
`∫_{ℝⁿ} f(‖y‖) dy = S_{n - 1} * ∫_{0}^{1/2} s^(n - 1) f(s) ds`. -/
theorem integral_radial_eq_sphereArea_mul_radialDomain {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ f ‖y‖))
    (hsupp : ∀ t, t ∉ radialDomain → f t = 0) :
    ∫ y : EuclideanSpace ℝ (Fin n), f ‖y‖ =
      sphereArea n * ∫ s in radialDomain, s ^ (n - 1) * f s := by
  rw [integral_radial_eq_sphereArea_mul hn hf, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_radialDomain]
  congr 2; ext s
  by_cases hmem : s ∈ radialDomain
  · rw [Set.indicator_of_mem (mem_radialDomain.mp hmem).1, Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem]
    by_cases hpos : s ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hpos, hsupp s hmem, mul_zero]
    · rw [Set.indicator_of_notMem hpos]

/-- Radial `L¹` integrability on `ℝⁿ`: for `n ≥ 1`, `ν ≥ 0`, and `w ∈ L_{1,+}(0, 1/2)`,
`y ↦ kernelOfWeight n ν w ‖y‖` is integrable on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_kernelOfWeight_norm {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : 0 ≤ ν)
    {w : ℝ → ℝ} (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ kernelOfWeight n ν w ‖y‖) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  have hsub := (TauCeti.integrableOn_fun_norm_sub_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f := kernelOfWeight n ν w) (c := 0) (r := 1 / 2)).mpr
  simp only [sub_zero, finrank_euclideanSpace_fin, smul_eq_mul, ← radialDomain_eq_Ioo] at hsub
  refine ((hsub (integrableOn_pow_mul_kernelOfWeight hn hν hw hw_nn)).integrable_indicator
    measurableSet_ball).congr (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
  · exact Set.indicator_of_mem hy _
  · rw [Set.indicator_of_notMem hy]
    exact (kernelOfWeight_of_notMem fun hm ↦
      hy (mem_ball_zero_iff.mpr (mem_radialDomain.mp hm).2)).symm

/-- `L¹` normalization on `ℝⁿ` (Eq. (2)): for `n ≥ 1`, `ν ≥ 0`, and a normalized radial
weight `w`, `∫_{ℝⁿ} ω(‖y‖) dy = 1`. -/
theorem integral_kernelOfWeight_norm_eq_one {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : 0 ≤ ν)
    {w : ℝ → ℝ} (hw : IsNormalizedRadialWeight n ν w) :
    ∫ y : EuclideanSpace ℝ (Fin n), kernelOfWeight n ν w ‖y‖ = 1 := by
  obtain ⟨hw_int, hw_nn, hnorm⟩ := isNormalizedRadialWeight_iff.mp hw
  rwa [integral_radial_eq_sphereArea_mul_radialDomain hn
    (integrable_kernelOfWeight_norm hn hν hw_int hw_nn) (fun _ ht ↦ kernelOfWeight_of_notMem ht)]

/-! ### Section 2: Joint integrability & double-integral representation (Eq. (16)) -/

/-- Extracts `0 ≤ ν` from the standing condition `0 < ν ∨ (n ≠ 2 ∧ ν = 0)`. -/
lemma hnu_nonneg {n : ℕ} {ν : ℝ} (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) : 0 ≤ ν :=
  hν.elim le_of_lt fun h ↦ h.2.ge

private lemma exists_bound_rpow_mul_abs_fundamentalSolution {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ radialDomain,
      s ^ ((n : ℝ) + kroneckerOne n - 2 + 2 * ν) * |fundamentalSolution n s| ≤ C := by
  by_cases hn1 : n = 1
  · subst hn1; have hν0 := hnu_nonneg hν
    refine ⟨1 / 4, by norm_num, fun s hs ↦ ?_⟩
    obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs
    rw [kroneckerOne_one, Nat.cast_one, fundamentalSolution_one,
      show (1 : ℝ) + 1 - 2 + 2 * ν = 2 * ν by ring,
      abs_div, abs_neg, abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.rpow_nonneg hs0.le (2 * ν),
      Real.rpow_le_one hs0.le (by linarith : s ≤ 1) (by linarith : 0 ≤ 2 * ν)]
  · by_cases hn2 : n = 2
    · subst hn2; have hν_pos : 0 < ν := hν.elim id fun h ↦ (h.1 rfl).elim
      refine ⟨1 / (4 * Real.pi * ν), by positivity, fun s hs ↦ ?_⟩
      obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs
      rw [kroneckerOne_of_ne_one (by decide), Nat.cast_ofNat, fundamentalSolution_two,
        show (2 : ℝ) + 0 - 2 + 2 * ν = 2 * ν by ring, abs_div, abs_neg,
        abs_of_neg (Real.log_neg hs0 (by linarith)), abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hs0 (2 * ν)))
      rw [Real.log_inv, Real.log_rpow hs0] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hs0.le (2 * ν))
      rw [mul_sub, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs0 _).ne', mul_one] at hmul
      have hprod : s ^ (2 * ν) * (-Real.log s) ≤ 1 / (2 * ν) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [Real.rpow_nonneg hs0.le (2 * ν)]
      calc s ^ (2 * ν) * (-Real.log s / (2 * π))
          = (s ^ (2 * ν) * (-Real.log s)) / (2 * π) := by ring
        _ ≤ (1 / (2 * ν)) / (2 * π) := div_le_div_of_nonneg_right hprod (by positivity)
        _ = 1 / (4 * π * ν) := by ring
    · have hν0 := hnu_nonneg hν
      have hden_pos : 0 < ((n : ℝ) - 2) * sphereArea n :=
        mul_pos (sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))) (sphereArea_pos n)
      refine ⟨(((n : ℝ) - 2) * sphereArea n)⁻¹, inv_nonneg.mpr hden_pos.le, fun s hs ↦ ?_⟩
      obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs
      rw [kroneckerOne_of_ne_one hn1, add_zero, fundamentalSolution_of_ne_two hn2,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos hs0 _) hden_pos), mul_div_assoc',
        ← Real.rpow_add hs0, show ((n : ℝ) - 2 + 2 * ν) + (2 - (n : ℝ)) = 2 * ν by ring,
        div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hden_pos.le)
        (Real.rpow_le_one hs0.le (by linarith) (by linarith))

/-- Uniform weighted bound for `s^(n-1) ω(s) t^(n-1) ω(t) |G_n(max s t)|` on `radialDomain²`. -/
lemma prod_weight_mul_abs_G_max_le {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ radialDomain, ∀ t ∈ radialDomain, 0 ≤ w s → 0 ≤ w t →
      s ^ (n - 1) * kernelOfWeight n ν w s * (t ^ (n - 1) * kernelOfWeight n ν w t) *
          |fundamentalSolution n (max s t)| ≤ C * (w s * w t) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_rpow_mul_abs_fundamentalSolution hn hν
  refine ⟨C, hC_nn, fun s hs t ht hws hwt ↦ ?_⟩
  obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, ht2⟩ := mem_radialDomain.mp ht
  have hα := radial_exponent_nonneg hn (hnu_nonneg hν)
  set α : ℝ := ((n : ℝ) + kroneckerOne n) / 2 - 1 + ν
  have hm_pos : 0 < max s t := lt_of_lt_of_le hs0 (le_max_left s t)
  have hpow_le : s ^ α * t ^ α ≤ (max s t) ^ (2 * α) :=
    (mul_le_mul (Real.rpow_le_rpow hs0.le (le_max_left _ _) hα)
      (Real.rpow_le_rpow ht0.le (le_max_right _ _) hα)
      (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg hm_pos.le _)).trans_eq
      (by rw [← Real.rpow_add hm_pos, two_mul])
  have h2α : 2 * α = (n : ℝ) + kroneckerOne n - 2 + 2 * ν := by dsimp only [α]; ring
  have hprod_le : s ^ α * t ^ α * |fundamentalSolution n (max s t)| ≤ C :=
    (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)).trans
      (h2α ▸ hC (max s t) (mem_radialDomain.mpr ⟨hm_pos, max_lt hs2 ht2⟩))
  rw [pow_mul_kernelOfWeight_eq hn hs, pow_mul_kernelOfWeight_eq hn ht,
    show s ^ α * w s * (t ^ α * w t) * |fundamentalSolution n (max s t)| =
      (s ^ α * t ^ α * |fundamentalSolution n (max s t)|) * (w s * w t) by ring]
  exact mul_le_mul_of_nonneg_right hprod_le (mul_nonneg hws hwt)

/-- Absolute-value bound `|k_n(r, s, t)| ≤ |G_n(max s t)| + |G_n(r + 1)|` on `radialDomain`. -/
lemma sphereKernel_abs_bound {n : ℕ} (hn : 1 ≤ n) {r s t : ℝ} (hr : 0 ≤ r)
    (hs : s ∈ radialDomain) (ht : t ∈ radialDomain) :
    |sphereKernel n r s t| ≤
      |fundamentalSolution n (max s t)| + |fundamentalSolution n (r + 1)| := by
  obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, ht2⟩ := mem_radialDomain.mp ht
  have hp_pair : (s, t) ∈ nonnegPairDomain :=
    mem_nonnegPairDomain.mpr ⟨hs0.le, ht0.le, Or.inl hs0.ne'⟩
  have hupper : sphereKernel n r s t ≤ fundamentalSolution n (max s t) := by
    simpa [sphereKernel_zero_eq_max hn hp_pair, max_comm] using sphereKernel_le_zero hn hp_pair hr
  have hlower : fundamentalSolution n (r + 1) ≤ sphereKernel n r s t := by
    have h1 := sphereKernel_antitone_left hn
      (mem_nonnegTripleDomain.mpr ⟨hr, hs0.le, ht0.le, Or.inr (Or.inl hs0.ne')⟩)
      (by linarith : r ≤ r + 1)
    rwa [sphereKernel_eq_of_add_lt hn hs0.le ht0.le (by linarith)] at h1
  exact abs_le_abs_add_abs_of_le_le hlower hupper

private lemma fundamentalSolution_zero_eq {n : ℕ} (hn : 1 ≤ n) : fundamentalSolution n 0 = 0 := by
  rw [fundamentalSolution_def]; split_ifs with h2
  · simp [Real.log_zero]
  · by_cases h1 : n = 1
    · subst h1; simp [show (2 : ℝ) - 1 = 1 by norm_num]
    · have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
      rw [Real.zero_rpow (by linarith), zero_div]

private lemma lintegral_enorm_sphereDoubleAvg_le {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {s t : ℝ} (hs : s ∈ radialDomain) (ht : t ∈ radialDomain) :
    ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
          t • (v : EuclideanSpace ℝ (Fin n))‖‖ₑ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
      ENNReal.ofReal (|fundamentalSolution n (max s t)| +
        2 * |fundamentalSolution n (‖x‖ + 1)|) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, ht2⟩ := mem_radialDomain.mp ht
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  set M : ℝ := ‖x‖ + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [norm_nonneg x]
  have hnorm_su : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖x + s • (u : EuclideanSpace ℝ (Fin n))‖ ≤ ‖x‖ + s := fun u ↦ by
    simpa [norm_smul_sphere hs0.le] using norm_add_le x (s • (u : EuclideanSpace ℝ (Fin n)))
  have hpt : ∀ u v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
        t • (v : EuclideanSpace ℝ (Fin n))‖| ≤
        fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
          t • (v : EuclideanSpace ℝ (Fin n))‖ + 2 * |fundamentalSolution n M| := fun u v ↦ by
    set ρ := ‖x + s • (u : EuclideanSpace ℝ (Fin n)) + t • (v : EuclideanSpace ℝ (Fin n))‖
    by_cases h0 : ρ = 0
    · rw [h0, fundamentalSolution_zero_eq hn, abs_zero, zero_add]; positivity
    · have hle_M : ρ ≤ M := by
        have h := norm_add_le (x + s • (u : EuclideanSpace ℝ (Fin n)))
          (t • (v : EuclideanSpace ℝ (Fin n)))
        rw [norm_smul_sphere ht0.le] at h; dsimp only [ρ, M]; linarith [hnorm_su u]
      have hge := (strictAntiOn_fundamentalSolution hn).antitoneOn
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hM_pos hle_M
      have hGM := neg_abs_le (fundamentalSolution n M)
      have hGM_nn := abs_nonneg (fundamentalSolution n M)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hinner_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫⁻ v, ‖fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
          t • (v : EuclideanSpace ℝ (Fin n))‖‖ₑ ∂μ ≤
        ENNReal.ofReal ((∫ v, fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
          t • (v : EuclideanSpace ℝ (Fin n))‖ ∂μ) + 2 * |fundamentalSolution n M|) := fun u ↦ by
    have hint := integrable_fundamentalSolution_sphere hn
      (x + s • (u : EuclideanSpace ℝ (Fin n))) ht0.le (Or.inr ht0)
    have heq := ofReal_integral_eq_lintegral_ofReal (hint.add (integrable_const _))
      (Eventually.of_forall fun v ↦ le_trans (abs_nonneg _) (hpt u v))
    simp only [Pi.add_apply] at heq
    rw [integral_add hint (integrable_const _), integral_const, probReal_univ, one_smul] at heq
    exact heq ▸ lintegral_mono fun v ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hpt u v)
  have hmax_hi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      max ‖x + s • (u : EuclideanSpace ℝ (Fin n))‖ t ≤ M := fun u ↦
    max_le (by dsimp only [M]; linarith [hnorm_su u]) (by dsimp only [M]; linarith [norm_nonneg x])
  have houter_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∫ v, fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
        t • (v : EuclideanSpace ℝ (Fin n))‖ ∂μ) μ := by
    rw [show (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ∫ v, fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
          t • (v : EuclideanSpace ℝ (Fin n))‖ ∂μ) =
        fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          fundamentalSolution n (max ‖x + s • (u : EuclideanSpace ℝ (Fin n))‖ t) from
      funext fun u ↦ integral_fundamentalSolution_sphere_eq hn _ ht0.le (Or.inr ht0)]
    exact Integrable.of_bound
      ((measurable_fundamentalSolution_local n).comp (by fun_prop)).aestronglyMeasurable
      (|fundamentalSolution n t| + |fundamentalSolution n M|)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]
        exact fundamentalSolution_abs_between hn ht0 (le_max_right _ _) (hmax_hi u))
  have houter_eq := ofReal_integral_eq_lintegral_ofReal (houter_int.add (integrable_const _))
    (Eventually.of_forall fun u ↦ by
      have h1 : fundamentalSolution n M ≤ ∫ v, fundamentalSolution n ‖x +
          s • (u : EuclideanSpace ℝ (Fin n)) + t • (v : EuclideanSpace ℝ (Fin n))‖ ∂μ := by
        rw [integral_fundamentalSolution_sphere_eq hn _ ht0.le (Or.inr ht0)]
        exact (strictAntiOn_fundamentalSolution hn).antitoneOn
          (lt_of_lt_of_le ht0 (le_max_right _ _)) hM_pos (hmax_hi u)
      change 0 ≤ _ + 2 * |fundamentalSolution n M|
      linarith [neg_abs_le (fundamentalSolution n M), abs_nonneg (fundamentalSolution n M)])
  simp only [Pi.add_apply] at houter_eq
  rw [integral_add houter_int (integrable_const _), integral_const, probReal_univ, one_smul,
    ← sphereDoubleAvg_def, sphereDoubleAvg_eq_sphereKernel hn] at houter_eq
  have hp_pair : (s, t) ∈ nonnegPairDomain :=
    mem_nonnegPairDomain.mpr ⟨hs0.le, ht0.le, Or.inl hs0.ne'⟩
  have hle_k : sphereKernel n ‖x‖ s t ≤ |fundamentalSolution n (max s t)| := by
    have h1 := sphereKernel_le_zero hn hp_pair (norm_nonneg x)
    rw [sphereKernel_zero_eq_max hn hp_pair, max_comm] at h1
    exact h1.trans (le_abs_self _)
  exact (lintegral_mono hinner_eq).trans
    (houter_eq.symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))

private lemma integral_mul_radial_eq {n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ g y * f ‖y‖))
    (hsupp : ∀ t, t ∉ radialDomain → f t = 0) :
    ∫ y : EuclideanSpace ℝ (Fin n), g y * f ‖y‖ =
      sphereArea n * ∫ s in radialDomain, s ^ (n - 1) * f s *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g (s • (u : EuclideanSpace ℝ (Fin n)))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin]
  have hs_eq : ∀ s ∈ Ioi (0 : ℝ),
      s ^ (n - 1) • ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g (s • (u : EuclideanSpace ℝ (Fin n))) * f ‖s • (u : EuclideanSpace ℝ (Fin n))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        radialDomain.indicator (fun s ↦ sphereArea n * (s ^ (n - 1) * f s *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            g (s • (u : EuclideanSpace ℝ (Fin n)))
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) s := fun s hs ↦ by
    simp_rw [norm_smul_sphere (mem_Ioi.mp hs).le]
    by_cases hsm : s ∈ radialDomain
    · rw [Set.indicator_of_mem hsm, toSphere_volume_eq_smul_uniform hn, integral_smul_measure,
        ENNReal.toReal_ofReal (sphereArea_pos n).le, integral_mul_const, smul_eq_mul, smul_eq_mul]
      ring
    · rw [Set.indicator_of_notMem hsm, hsupp s hsm]; simp
  rw [setIntegral_congr_fun measurableSet_Ioi hs_eq,
    setIntegral_indicator measurableSet_radialDomain,
    show Ioi (0 : ℝ) ∩ radialDomain = radialDomain from
      inter_eq_right.mpr (fun _ h ↦ (mem_radialDomain.mp h).1),
    integral_const_mul]

private lemma lintegral_mul_radial_ofReal_eq {n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {f : ℝ → ℝ}
    (hg : Measurable g) (hf : Measurable f) (hsupp : ∀ t, t ∉ radialDomain → f t = 0) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), g y * ENNReal.ofReal (f ‖y‖) =
      ENNReal.ofReal (sphereArea n) * ∫⁻ s in radialDomain,
        ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal (f s) *
          ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            g (s • (u : EuclideanSpace ℝ (Fin n)))
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  have hprod_m : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ g y * ENNReal.ofReal (f ‖y‖)) :=
    hg.mul ((ENNReal.measurable_ofReal.comp hf).comp continuous_norm.measurable)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hprod_m, finrank_euclideanSpace_fin,
    toSphere_volume_eq_smul_uniform hn, lintegral_smul_measure]
  set μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hsmul_m : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
      p.2 • (p.1 : EuclideanSpace ℝ (Fin n))) :=
    measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst)
  rw [lintegral_lintegral_swap ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
    ((hg.comp hsmul_m).mul ((ENNReal.measurable_ofReal.comp hf).comp
      (continuous_norm.measurable.comp hsmul_m)))).aemeasurable]
  congr 1
  have hs_eq : ∀ s ∈ Ioi (0 : ℝ),
      (∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ENNReal.ofReal (s ^ (n - 1)) *
            (g (s • (u : EuclideanSpace ℝ (Fin n))) *
              ENNReal.ofReal (f ‖s • (u : EuclideanSpace ℝ (Fin n))‖)) ∂μ) =
        radialDomain.indicator (fun s ↦ ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal (f s) *
          ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            g (s • (u : EuclideanSpace ℝ (Fin n))) ∂μ) s := fun s hs ↦ by
    simp_rw [norm_smul_sphere (mem_Ioi.mp hs).le]
    by_cases hsm : s ∈ radialDomain
    · rw [Set.indicator_of_mem hsm]
      simp_rw [show ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (s ^ (n - 1)) *
            (g (s • (u : EuclideanSpace ℝ (Fin n))) * ENNReal.ofReal (f s)) =
          (ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal (f s)) *
            g (s • (u : EuclideanSpace ℝ (Fin n))) from fun _ ↦ by ring]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    · rw [Set.indicator_of_notMem hsm, hsupp s hsm, ENNReal.ofReal_zero]; simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hs_eq,
    setLIntegral_indicator measurableSet_radialDomain,
    show radialDomain ∩ Ioi (0 : ℝ) = radialDomain from
      inter_eq_left.mpr (fun _ h ↦ (mem_radialDomain.mp h).1)]

private lemma measurable_lintegral_enorm_G_sphere {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖fundamentalSolution n ‖x + p.1 + p.2 • (v : EuclideanSpace ℝ (Fin n))‖‖ₑ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖x + q.1.1 + q.1.2 • (q.2 : EuclideanSpace ℝ (Fin n))‖) := by fun_prop
  exact ((measurable_fundamentalSolution_local n).comp hc.measurable).eNorm.lintegral_prod_right'

/-- Joint integrability of the double-averaging integrand on `ℝⁿ × ℝⁿ`:
for `n ≥ 1`, `w ∈ L_{1,+}(0, 1/2)`, and `ν > 0` (or `n ≠ 2` and `ν = 0`), the function
`(y, z) ↦ G_n(‖x + y + z‖) ω(‖y‖) ω(‖z‖)` is integrable on `ℝⁿ × ℝⁿ` for every `x ∈ ℝⁿ`. -/
theorem integrable_deformedGreen_prod {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fundamentalSolution n ‖x + p.1 + p.2‖ *
        kernelOfWeight n ν w ‖p.1‖ * kernelOfWeight n ν w ‖p.2‖) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  have hν0 : 0 ≤ ν := hnu_nonneg hν
  set ω := kernelOfWeight n ν w
  have hω_aem := (integrable_kernelOfWeight_norm hn hν0 hw hw_nn).aestronglyMeasurable
  have hmeas_G : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fundamentalSolution n ‖x + p.1 + p.2‖) :=
    (measurable_fundamentalSolution_local n).comp (by fun_prop)
  refine ⟨(hmeas_G.aestronglyMeasurable.mul hω_aem.comp_fst).mul hω_aem.comp_snd, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  obtain ⟨w₀, hw₀_meas, hw₀_nn, hw₀_ae, hw₀_int⟩ := exists_measurable_nonneg_ae hw hw_nn
  set ω₀ := kernelOfWeight n ν w₀
  have hω₀_nn : ∀ t, 0 ≤ ω₀ t := fun t ↦ by
    dsimp only [ω₀]
    by_cases hmem : t ∈ radialDomain
    · rw [kernelOfWeight_of_mem hmem]
      exact mul_nonneg (Real.rpow_nonneg (mem_radialDomain.mp hmem).1.le _) (hw₀_nn t)
    · rw [kernelOfWeight_of_notMem hmem]
  have hω₀_meas : Measurable ω₀ := by
    rw [show ω₀ = radialDomain.indicator
        (fun u ↦ u ^ (-(((n : ℝ) - kroneckerOne n) / 2) + ν) * w₀ u) from
      funext (kernelOfWeight_def n ν w₀)]
    exact ((measurable_id.pow_const _).mul hw₀_meas).indicator measurableSet_radialDomain
  have hω₀_ae_eucl : (fun y : EuclideanSpace ℝ (Fin n) ↦ ω ‖y‖) =ᵐ[volume]
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ω₀ ‖y‖) := by
    have hω₀_ae_real : ω =ᵐ[volume] ω₀ := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_radialDomain] at hw₀_ae
      filter_upwards [hw₀_ae] with t ht
      dsimp only [ω, ω₀]
      by_cases hmem : t ∈ radialDomain
      · rw [kernelOfWeight_of_mem hmem, kernelOfWeight_of_mem hmem, ht hmem]
      · rw [kernelOfWeight_of_notMem hmem, kernelOfWeight_of_notMem hmem]
    obtain ⟨A, hA_sub, hA_meas, hA_zero⟩ := exists_measurable_superset_of_null
      (ae_iff.mp hω₀_ae_real)
    have hpre_zero : (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ((fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ⁻¹' A) = 0 :=
      Measure.addHaar_eq_zero_of_ae_ray_notMem _
        (hA_meas.preimage continuous_norm.measurable) (Eventually.of_forall fun u ↦
          measure_mono_null (fun t ht ↦ by
            have hmem := ht.2; rwa [mem_preimage, norm_smul_sphere ht.1.le] at hmem) hA_zero)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hpre_zero] with y hy
    by_contra hne; exact hy (hA_sub hne)
  have hprod_ae :
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖fundamentalSolution n ‖x + p.1 + p.2‖ * ω ‖p.1‖ * ω ‖p.2‖‖ₑ) =ᵐ[volume]
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖fundamentalSolution n ‖x + p.1 + p.2‖ * ω₀ ‖p.1‖ * ω₀ ‖p.2‖‖ₑ) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hω₀_ae_eucl,
      Measure.quasiMeasurePreserving_snd.ae hω₀_ae_eucl] with p hp1 hp2
    rw [hp1, hp2]
  have hF_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖fundamentalSolution n ‖x + p.1 + p.2‖ * ω₀ ‖p.1‖ * ω₀ ‖p.2‖‖ₑ) :=
    ((hmeas_G.mul (hω₀_meas.comp (continuous_norm.measurable.comp measurable_fst))).mul
      (hω₀_meas.comp (continuous_norm.measurable.comp measurable_snd))).eNorm
  rw [lintegral_congr_ae hprod_ae, Measure.volume_eq_prod, lintegral_prod _ hF_meas.aemeasurable]
  set μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  set innerY : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦
    ∫⁻ t in radialDomain, ENNReal.ofReal (t ^ (n - 1) * ω₀ t) *
      ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖fundamentalSolution n ‖x + y + t • (v : EuclideanSpace ℝ (Fin n))‖‖ₑ ∂μ
  have hinnerY_meas : Measurable innerY :=
    ((ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const _).mul
      (hω₀_meas.comp measurable_snd))).mul
      (measurable_lintegral_enorm_G_sphere x)).lintegral_prod_right'
  have hinner_z : ∀ y : EuclideanSpace ℝ (Fin n),
      (∫⁻ z : EuclideanSpace ℝ (Fin n),
          ‖fundamentalSolution n ‖x + y + z‖ * ω₀ ‖y‖ * ω₀ ‖z‖‖ₑ) =
        ENNReal.ofReal (sphereArea n) * (innerY y * ENNReal.ofReal (ω₀ ‖y‖)) := fun y ↦ by
    have hmz : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
        ‖fundamentalSolution n ‖x + y + z‖‖ₑ) :=
      ((measurable_fundamentalSolution_local n).comp
        ((continuous_const.add continuous_id).norm.measurable)).eNorm
    rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦
          ‖fundamentalSolution n ‖x + y + z‖ * ω₀ ‖y‖ * ω₀ ‖z‖‖ₑ) =
        fun z ↦ ENNReal.ofReal (ω₀ ‖y‖) *
          (‖fundamentalSolution n ‖x + y + z‖‖ₑ * ENNReal.ofReal (ω₀ ‖z‖)) from funext fun z ↦ by
        rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal (hω₀_nn ‖y‖),
          Real.eNorm_eq_ofReal (hω₀_nn ‖z‖)]; ring,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_radial_ofReal_eq hn hmz hω₀_meas (fun _ ht ↦ kernelOfWeight_of_notMem ht),
      ← mul_assoc, mul_comm (ENNReal.ofReal (ω₀ ‖y‖)), mul_assoc]
    congr 1; rw [mul_comm (ENNReal.ofReal (ω₀ ‖y‖))]; congr 1
    exact setLIntegral_congr_fun measurableSet_radialDomain fun t ht ↦ by
      rw [ENNReal.ofReal_mul (pow_nonneg (mem_radialDomain.mp ht).1.le _)]
  simp_rw [hinner_z]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_radial_ofReal_eq hn hinnerY_meas hω₀_meas
      (fun _ ht ↦ kernelOfWeight_of_notMem ht)]
  have houter_y : ∀ s ∈ radialDomain,
      ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal (ω₀ s) *
          ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            innerY (s • (u : EuclideanSpace ℝ (Fin n))) ∂μ =
        ∫⁻ t in radialDomain, ENNReal.ofReal ((s ^ (n - 1) * ω₀ s) * (t ^ (n - 1) * ω₀ t)) *
          ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
                t • (v : EuclideanSpace ℝ (Fin n))‖‖ₑ ∂μ ∂μ := fun s hs ↦ by
    have hs0 := (mem_radialDomain.mp hs).1
    have hmap : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
        (s • (p.1 : EuclideanSpace ℝ (Fin n)), p.2)) :=
      (by fun_prop : Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
        (s • (p.1 : EuclideanSpace ℝ (Fin n)), p.2))).measurable
    rw [lintegral_lintegral_swap ((ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const _).mul
        (hω₀_meas.comp measurable_snd))).mul
        ((measurable_lintegral_enorm_G_sphere x).comp hmap)).aemeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_radialDomain fun t _ ↦ ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (pow_nonneg hs0.le _), ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs0.le _) (hω₀_nn s))]
  rw [setLIntegral_congr_fun measurableSet_radialDomain houter_y]
  obtain ⟨C, _, hC⟩ := prod_weight_mul_abs_G_max_le hn hν (w := w₀)
  set K : ℝ := C + 2 * |fundamentalSolution n (‖x‖ + 1)|
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hw₀_lt : ∫⁻ s in radialDomain, ENNReal.ofReal (w₀ s) < ⊤ :=
    (ofReal_integral_eq_lintegral_ofReal hw₀_int (Eventually.of_forall hw₀_nn)) ▸
      ENNReal.ofReal_lt_top
  have hmono : ∫⁻ s in radialDomain, ∫⁻ t in radialDomain,
      ENNReal.ofReal ((s ^ (n - 1) * ω₀ s) * (t ^ (n - 1) * ω₀ t)) *
        ∫⁻ u, ∫⁻ v, ‖fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
          t • (v : EuclideanSpace ℝ (Fin n))‖‖ₑ ∂μ ∂μ ≤
      ∫⁻ s in radialDomain, ∫⁻ t in radialDomain,
        ENNReal.ofReal K * (ENNReal.ofReal (w₀ s) * ENNReal.ofReal (w₀ t)) := by
    refine setLIntegral_mono' measurableSet_radialDomain fun s hs ↦
      setLIntegral_mono' measurableSet_radialDomain fun t ht ↦ ?_
    have hb1 := pow_mul_kernelOfWeight_bound hn hν0 hs (hw₀_nn s)
    have hb2 := pow_mul_kernelOfWeight_bound hn hν0 ht (hw₀_nn t)
    calc _ ≤ ENNReal.ofReal ((s ^ (n - 1) * ω₀ s) * (t ^ (n - 1) * ω₀ t)) *
            ENNReal.ofReal (|fundamentalSolution n (max s t)| +
              2 * |fundamentalSolution n (‖x‖ + 1)|) := by
          gcongr; exact lintegral_enorm_sphereDoubleAvg_le hn x hs ht
      _ = ENNReal.ofReal ((s ^ (n - 1) * ω₀ s) * (t ^ (n - 1) * ω₀ t) *
            (|fundamentalSolution n (max s t)| + 2 * |fundamentalSolution n (‖x‖ + 1)|)) :=
          (ENNReal.ofReal_mul (mul_nonneg hb1.1 hb2.1)).symm
      _ ≤ ENNReal.ofReal (K * (w₀ s * w₀ t)) := ENNReal.ofReal_le_ofReal (by
          have h1 := hC s hs t ht (hw₀_nn s) (hw₀_nn t)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hb1.2 hb2.2 hb2.1 (hw₀_nn s))
            (by positivity : 0 ≤ 2 * |fundamentalSolution n (‖x‖ + 1)|)
          dsimp only [K]; linarith)
      _ = ENNReal.ofReal K * (ENNReal.ofReal (w₀ s) * ENNReal.ofReal (w₀ t)) := by
          rw [ENNReal.ofReal_mul hK_nn, ENNReal.ofReal_mul (hw₀_nn s)]
  have h1 : ∀ s : ℝ, ∫⁻ t in radialDomain,
      ENNReal.ofReal K * (ENNReal.ofReal (w₀ s) * ENNReal.ofReal (w₀ t)) =
      (ENNReal.ofReal K * ENNReal.ofReal (w₀ s)) *
        ∫⁻ t in radialDomain, ENNReal.ofReal (w₀ t) := fun s ↦ by
    simp_rw [← mul_assoc]
    exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hbd : ∫⁻ s in radialDomain, ∫⁻ t in radialDomain,
      ENNReal.ofReal ((s ^ (n - 1) * ω₀ s) * (t ^ (n - 1) * ω₀ t)) *
        ∫⁻ u, ∫⁻ v, ‖fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
          t • (v : EuclideanSpace ℝ (Fin n))‖‖ₑ ∂μ ∂μ ≤
      ENNReal.ofReal K * (∫⁻ s in radialDomain, ENNReal.ofReal (w₀ s)) *
        (∫⁻ t in radialDomain, ENNReal.ofReal (w₀ t)) :=
    hmono.trans_eq (by
      simp_rw [h1, lintegral_mul_const' _ _ hw₀_lt.ne]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top])
  refine lt_of_le_of_lt (by gcongr : _ ≤ ENNReal.ofReal (sphereArea n) *
    (ENNReal.ofReal (sphereArea n) * (ENNReal.ofReal K *
      (∫⁻ s in radialDomain, ENNReal.ofReal (w₀ s)) *
      (∫⁻ t in radialDomain, ENNReal.ofReal (w₀ t))))) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw₀_lt) hw₀_lt))

/-- **Double-integral representation (Eq. (16))**: for `n ≥ 1`, `w ∈ L_{1,+}(0, 1/2)`,
and `ν > 0` (or `n ≠ 2` and `ν = 0`),
`G_{n, ω}(x) = S_{n - 1}^2 ∫_0^{1/2} ∫_0^{1/2} s^(n - 1) t^(n - 1) ω(s) ω(t) k_n(‖x‖, s, t) dt ds`.
-/
theorem deformedGreen_eq_double_integral {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t)
    (x : EuclideanSpace ℝ (Fin n)) :
    deformedGreen n (kernelOfWeight n ν w) x =
      (sphereArea n) ^ 2 *
        ∫ s in (0 : ℝ)..(1 / 2), ∫ t in (0 : ℝ)..(1 / 2),
          s ^ (n - 1) * t ^ (n - 1) * kernelOfWeight n ν w s * kernelOfWeight n ν w t *
            sphereKernel n ‖x‖ s t := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  have hν0 : 0 ≤ ν := hnu_nonneg hν
  set ω := kernelOfWeight n ν w
  set μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hprod := integrable_deformedGreen_prod hn hν hw hw_nn x
  have hpull_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫ z : EuclideanSpace ℝ (Fin n), fundamentalSolution n ‖x + y + z‖ * ω ‖y‖ * ω ‖z‖) =
      fun y ↦ (∫ z : EuclideanSpace ℝ (Fin n),
        fundamentalSolution n ‖x + y + z‖ * ω ‖z‖) * ω ‖y‖ := funext fun y ↦ by
    simp_rw [show ∀ z : EuclideanSpace ℝ (Fin n),
      fundamentalSolution n ‖x + y + z‖ * ω ‖y‖ * ω ‖z‖ =
        ω ‖y‖ * (fundamentalSolution n ‖x + y + z‖ * ω ‖z‖) from fun _ ↦ by ring]
    rw [integral_const_mul]; ring
  rw [deformedGreen_def, hpull_y,
    integral_mul_radial_eq hn (hpull_y ▸ hprod.integral_prod_left)
      (fun _ ht ↦ kernelOfWeight_of_notMem ht)]
  have hray_ae : ∀ᵐ s ∂volume.restrict radialDomain,
      ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂μ,
        Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) + z‖ *
            ω ‖s • (u : EuclideanSpace ℝ (Fin n))‖ * ω ‖z‖) := by
    set P : ℝ → Prop := fun s ↦
      ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) + z‖ *
          ω ‖s • (u : EuclideanSpace ℝ (Fin n))‖ * ω ‖z‖)
    have hpa := (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_toSphere_prod_volumeIoiPow_of_ae
      hprod.prod_right_ae
    have hsw : ∀ᵐ s : Ioi (0 : ℝ) ∂Measure.volumeIoiPow
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1), P s := by
      filter_upwards [Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hpa)] with s hs
      filter_upwards [hs] with u hu; exact hu
    have hIoi := (ae_restrict_iff' measurableSet_Ioi).mpr ((TauCeti.ae_volumeIoiPow_iff _ P).mp hsw)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (fun _ h ↦ (mem_radialDomain.mp h).1) hIoi] with s hs
    exact (Measure.ae_ennreal_smul_measure_iff
      (ENNReal.ofReal_pos.mpr (sphereArea_pos n)).ne').mp
      (toSphere_volume_eq_smul_uniform hn ▸ hs)
  have hpow_int := integrableOn_pow_mul_kernelOfWeight hn hν0 hw hw_nn
  have hfor_s : ∀ᵐ s ∂volume.restrict radialDomain,
      s ^ (n - 1) * ω s * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∫ z : EuclideanSpace ℝ (Fin n),
            fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) + z‖ * ω ‖z‖) ∂μ =
        sphereArea n * ∫ t in radialDomain,
          s ^ (n - 1) * t ^ (n - 1) * ω s * ω t * sphereKernel n ‖x‖ s t := by
    filter_upwards [ae_restrict_mem measurableSet_radialDomain, hray_ae] with s hsm hu_int
    obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hsm
    by_cases hωs : ω s = 0
    · simp [hωs]
    · have hinner_u : ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂μ,
          (∫ z : EuclideanSpace ℝ (Fin n),
            fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) + z‖ * ω ‖z‖) =
          sphereArea n * ∫ t in radialDomain, t ^ (n - 1) * ω t *
            ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
                t • (v : EuclideanSpace ℝ (Fin n))‖ ∂μ := by
        filter_upwards [hu_int] with u hu
        exact integral_mul_radial_eq hn ((hu.const_mul (ω s)⁻¹).congr (Eventually.of_forall fun z ↦
          by dsimp only; rw [norm_smul_sphere hs0.le]; field_simp [hωs]))
          (fun _ ht ↦ kernelOfWeight_of_notMem ht)
      rw [integral_congr_ae hinner_u, integral_const_mul]
      set φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ := fun p ↦
        p.2 ^ (n - 1) * ω p.2 *
          ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            fundamentalSolution n ‖x + s • (p.1 : EuclideanSpace ℝ (Fin n)) +
              p.2 • (v : EuclideanSpace ℝ (Fin n))‖ ∂μ
      have hφ_int : Integrable φ (μ.prod (volume.restrict radialDomain)) := by
        have hφ_eq : φ =ᵐ[μ.prod (volume.restrict radialDomain)]
            fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦ p.2 ^ (n - 1) * ω p.2 *
              fundamentalSolution n (max ‖x + s • (p.1 : EuclideanSpace ℝ (Fin n))‖ p.2) := by
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae
            (ae_restrict_mem measurableSet_radialDomain)] with p hp
          obtain ⟨ht0, _⟩ := mem_radialDomain.mp hp
          exact congrArg _ (integral_fundamentalSolution_sphere_eq hn _ ht0.le (Or.inr ht0))
        have hφ_aem : AEStronglyMeasurable φ (μ.prod (volume.restrict radialDomain)) :=
          ((hpow_int.aestronglyMeasurable.comp_snd).mul
            (((measurable_fundamentalSolution_local n).comp
              (by fun_prop)).aestronglyMeasurable)).congr hφ_eq.symm
        refine ⟨hφ_aem, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hφ_aem.eNorm]
        set B : ℝ := |fundamentalSolution n s| + |fundamentalSolution n (1 / 2)| +
          2 * |fundamentalSolution n (‖x‖ + 1)|
        have hlt_t : ∀ᵐ t ∂volume.restrict radialDomain,
            ∫⁻ u, ‖φ (u, t)‖ₑ ∂μ ≤ ENNReal.ofReal B * ‖t ^ (n - 1) * ω t‖ₑ := by
          filter_upwards [ae_restrict_mem measurableSet_radialDomain] with t htm
          obtain ⟨_, ht2⟩ := mem_radialDomain.mp htm
          calc ∫⁻ u, ‖φ (u, t)‖ₑ ∂μ
              ≤ ∫⁻ u, ‖t ^ (n - 1) * ω t‖ₑ *
                  ∫⁻ v, ‖fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
                    t • (v : EuclideanSpace ℝ (Fin n))‖‖ₑ ∂μ ∂μ := lintegral_mono fun u ↦ by
                dsimp only [φ]; rw [eNorm_mul]; gcongr; exact eNorm_integral_le_lintegral_eNorm _
            _ = ‖t ^ (n - 1) * ω t‖ₑ *
                  ∫⁻ u, ∫⁻ v, ‖fundamentalSolution n ‖x + s • (u : EuclideanSpace ℝ (Fin n)) +
                    t • (v : EuclideanSpace ℝ (Fin n))‖‖ₑ ∂μ ∂μ :=
                lintegral_const_mul' _ _ eNorm_ne_top
            _ ≤ ‖t ^ (n - 1) * ω t‖ₑ * ENNReal.ofReal B := by
                refine mul_le_mul_right ((lintegral_enorm_sphereDoubleAvg_le hn x hsm htm).trans
                  (ENNReal.ofReal_le_ofReal ?_)) _
                have habs := fundamentalSolution_abs_between hn hs0 (le_max_left s t)
                  (max_le hs2.le ht2.le)
                dsimp only [B]; linarith
            _ = ENNReal.ofReal B * ‖t ^ (n - 1) * ω t‖ₑ := mul_comm _ _
        calc ∫⁻ t in radialDomain, ∫⁻ u, ‖φ (u, t)‖ₑ ∂μ
            ≤ ∫⁻ t in radialDomain, ENNReal.ofReal B * ‖t ^ (n - 1) * ω t‖ₑ :=
              lintegral_mono_ae hlt_t
          _ = ENNReal.ofReal B * ∫⁻ t in radialDomain, ‖t ^ (n - 1) * ω t‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (hasFiniteIntegral_iff_eNorm.mp hpow_int.hasFiniteIntegral)
      change s ^ (n - 1) * ω s * (sphereArea n * ∫ u, (∫ t in radialDomain, φ (u, t)) ∂μ) = _
      rw [← integral_prod φ hφ_int, integral_prod_symm φ hφ_int]
      have ht_pull : ∀ t ∈ radialDomain,
          s ^ (n - 1) * t ^ (n - 1) * ω s * ω t * sphereKernel n ‖x‖ s t =
            (s ^ (n - 1) * ω s) * (∫ u, φ (u, t) ∂μ) := fun t _ ↦ by
        dsimp only [φ]
        rw [integral_const_mul, ← sphereDoubleAvg_def, sphereDoubleAvg_eq_sphereKernel hn]; ring
      rw [setIntegral_congr_fun measurableSet_radialDomain ht_pull, integral_const_mul]; ring
  rw [integral_congr_ae hfor_s, integral_const_mul, ← mul_assoc, ← sq,
    intervalIntegral_half_eq_radialDomain]
  congr 1
  exact setIntegral_congr_fun measurableSet_radialDomain fun s _ ↦
    (intervalIntegral_half_eq_radialDomain _).symm

/-- Rotational invariance of the deformed fundamental solution:
`G_{n, ω}(x) = deformedGreenRadial n ω ‖x‖`. -/
theorem deformedGreen_eq_radial {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t)
    (x : EuclideanSpace ℝ (Fin n)) :
    deformedGreen n (kernelOfWeight n ν w) x =
      deformedGreenRadial n (kernelOfWeight n ν w) ‖x‖ := by
  rw [deformedGreenRadial_def hn, deformedGreen_eq_double_integral hn hν hw hw_nn x,
    deformedGreen_eq_double_integral hn hν hw hw_nn (‖x‖ • firstBasisVec n hn),
    norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg (norm_nonneg x)]

/-- Double-integral representation of `deformedGreenRadial` for `r ≥ 0` (Eq. (16)). -/
theorem deformedGreenRadial_eq_double_integral {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) {r : ℝ} (hr : 0 ≤ r) :
    deformedGreenRadial n (kernelOfWeight n ν w) r =
      (sphereArea n) ^ 2 *
        ∫ s in (0 : ℝ)..(1 / 2), ∫ t in (0 : ℝ)..(1 / 2),
          s ^ (n - 1) * t ^ (n - 1) * kernelOfWeight n ν w s * kernelOfWeight n ν w t *
            sphereKernel n r s t := by
  rw [deformedGreenRadial_def hn,
    deformedGreen_eq_double_integral hn hν hw hw_nn (r • firstBasisVec n hn),
    norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg hr]

/-- Evenness of `deformedGreenRadial`: `deformedGreenRadial n ω (-r) = deformedGreenRadial n ω r`.
-/
theorem deformedGreenRadial_even {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) (r : ℝ) :
    deformedGreenRadial n (kernelOfWeight n ν w) (-r) =
      deformedGreenRadial n (kernelOfWeight n ν w) r := by
  rw [deformedGreenRadial_def hn, deformedGreenRadial_def hn,
    deformedGreen_eq_double_integral hn hν hw hw_nn ((-r) • firstBasisVec n hn),
    deformedGreen_eq_double_integral hn hν hw hw_nn (r • firstBasisVec n hn),
    norm_smul, norm_smul, norm_firstBasisVec, mul_one, mul_one, norm_neg]

end Papers.arxiv_2603_28235
