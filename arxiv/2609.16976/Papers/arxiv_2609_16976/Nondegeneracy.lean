module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afrah Al-Harby, Ezzedine Mliki, "Exact
   finite-sample inference for multi-mixed fractional Brownian motion with drift",
   arXiv:2609.16976v1, https://arxiv.org/abs/2609.16976v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16976.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Harmonic Representation and Covariance Matrix Nondegeneracy

Harmonic spectral representation of the fractional Brownian motion covariance quadratic form,
Vandermonde-based proof of positive definiteness of `Γ_H` and `C_N` for all `H_r ∈ (0, 1)`, and
the cumulative-sum factorization `Γ_H = A C_N Aᵀ` (`arXiv:2609.16976`).

## Main declarations

* `Papers.arxiv_2609_16976.fbmHarmonicWeight`: positive harmonic normalization constant `w_H`.
* `Papers.arxiv_2609_16976.harmonic_singleFbmCov_quadForm`: spectral integral identity for
  `cᵀ Γ_{H_r} c`.
* `Papers.arxiv_2609_16976.posDef_singleFbmCovMatrix`, `posDef_mmfbmCovMatrix`,
  `infoScalar_pos`, `thetaVariance_pos`: positive definiteness of `Γ_{H_r}`, `Γ_H`, and `d_N > 0`.
* `Papers.arxiv_2609_16976.mmfbmCovMatrix_eq_cumSum_mul_incrCov`,
  `incrCovMatrix_eq_firstDiff_mul_mmfbmCov`, `posDef_incrCovMatrix`: Toeplitz increment covariance
  factorization and positive definiteness of `C_N`.

## Source correspondence

* Lemma 2.3 (`manuscript.tex:290`): `posDef_mmfbmCovMatrix`, `infoScalar_pos`,
  `posDef_incrCovMatrix`.
* Remark 2.2 (`manuscript.tex:261`): holds for all `H_r ∈ (0, 1)`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section HarmonicAndNondegeneracy

private lemma integrableOn_one_sub_cos_mul_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable fun y : ℝ ↦ (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H)) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
    have hdom : IntegrableOn (fun y : ℝ ↦ (a ^ 2 / 2) * y ^ (1 - 2 * H)) (Ioo (0 : ℝ) 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1 - 2 * H) (t := 1) zero_lt_one).mpr
        (by linarith)).const_mul (a ^ 2 / 2)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    have hcos : 0 ≤ 1 - Real.cos (a * y) := sub_nonneg.mpr (Real.cos_le_one _)
    have hcos_le : 1 - Real.cos (a * y) ≤ (a * y) ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := a * y)]
    rw [Real.norm_of_nonneg (mul_nonneg hcos (Real.rpow_nonneg hy0.le _))]
    calc (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))
        ≤ ((a * y) ^ 2 / 2) * y ^ (-(1 + 2 * H)) :=
          mul_le_mul_of_nonneg_right hcos_le (Real.rpow_nonneg hy0.le _)
      _ = (a ^ 2 / 2) * (y ^ (2 : ℝ) * y ^ (-(1 + 2 * H))) := by rw [Real.rpow_two]; ring
      _ = (a ^ 2 / 2) * y ^ (1 - 2 * H) := by rw [← Real.rpow_add hy0]; congr 2; ring
  · have hdom : IntegrableOn (fun y : ℝ ↦ 2 * y ^ (-(1 + 2 * H))) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 2
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hcos : 0 ≤ 1 - Real.cos (a * y) := sub_nonneg.mpr (Real.cos_le_one _)
    have hcos_le : 1 - Real.cos (a * y) ≤ 2 := by linarith [Real.neg_one_le_cos (a * y)]
    rw [Real.norm_of_nonneg (mul_nonneg hcos (Real.rpow_nonneg hy0.le _))]
    exact mul_le_mul_of_nonneg_right hcos_le (Real.rpow_nonneg hy0.le _)

/-- Harmonic normalization weight `w_H = ∫_{(0,∞)} (1 - cos y) y^{-(1+2H)} dy > 0`. -/
noncomputable def fbmHarmonicWeight (H : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))

lemma fbmHarmonicWeight_def (H : ℝ) :
    fbmHarmonicWeight H = ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H)) := by rfl

lemma fbmHarmonicWeight_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < fbmHarmonicWeight H := by
  rw [fbmHarmonicWeight_def]
  have hint : IntegrableOn (fun y : ℝ ↦ (1 - Real.cos y) * y ^ (-(1 + 2 * H))) (Ioi (0 : ℝ)) := by
    simpa [one_mul] using integrableOn_one_sub_cos_mul_rpow hH0 hH1 1
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun y hy ↦ zero_lt_one.trans_le hy.1
  have hlow : ∀ y ∈ Icc (1 : ℝ) 2,
      (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) ≤ (1 - Real.cos y) * y ^ (-(1 + 2 * H)) := by
    intro y hy
    have hcos_le : Real.cos y ≤ Real.cos 1 := by
      have h2pi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨zero_le_one, by linarith⟩
        ⟨by linarith [hy.1], hy.2.trans h2pi⟩ hy.1
    have hpow_le : (2 : ℝ) ^ (-(1 + 2 * H)) ≤ y ^ (-(1 + 2 * H)) := by
      have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
      rw [Real.rpow_neg zero_le_two, Real.rpow_neg hy_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos _)
        (Real.rpow_le_rpow hy_pos.le hy.2 (by linarith))
    exact mul_le_mul (by linarith) hpow_le (Real.rpow_nonneg zero_le_two _)
      (sub_nonneg.mpr (Real.cos_le_one y))
  have hconst_pos : 0 < (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) := by
    have hcos1_lt : Real.cos 1 < 1 := by
      have h1pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hlt :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨zero_le_one, h1pi⟩ zero_lt_one
      simpa [Real.cos_zero] using hlt
    exact mul_pos (sub_pos.mpr hcos1_lt) (Real.rpow_pos_of_pos two_pos _)
  have hIcc : (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) ≤
      ∫ y in Icc (1 : ℝ) 2, (1 - Real.cos y) * y ^ (-(1 + 2 * H)) := by
    calc (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H))
        = ∫ _ in Icc (1 : ℝ) 2, (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) := by
            simp; ring
      _ ≤ ∫ y in Icc (1 : ℝ) 2, (1 - Real.cos y) * y ^ (-(1 + 2 * H)) :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (hint.mono_set hsub) measurableSet_Icc hlow
  have hmono : (∫ y in Icc (1 : ℝ) 2, (1 - Real.cos y) * y ^ (-(1 + 2 * H))) ≤
      ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H)) :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (Real.cos_le_one y)) (Real.rpow_nonneg (le_of_lt hy) _))
      (.of_forall hsub)
  exact hconst_pos.trans_le (hIcc.trans hmono)

private lemma harmonic_integral_scaling {H : ℝ} (hH0 : 0 < H) {a : ℝ} (ha : 0 ≤ a) :
    (∫ y in Ioi (0 : ℝ), (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))) =
      fbmHarmonicWeight H * a ^ (2 * H) := by
  rw [fbmHarmonicWeight_def]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne')]
  · have hscale : EqOn (fun y : ℝ ↦ (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H)))
        (fun y : ℝ ↦ a ^ (1 + 2 * H) * ((1 - Real.cos (a * y)) * (a * y) ^ (-(1 + 2 * H))))
        (Ioi (0 : ℝ)) := fun y hy ↦ by
      dsimp only
      rw [Real.mul_rpow ha_pos.le (le_of_lt hy), Real.rpow_neg ha_pos.le]
      have ha_pow : a ^ (1 + 2 * H) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
      field_simp [ha_pow]
    rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-(1 + 2 * H))) 0 ha_pos
    rw [mul_zero, smul_eq_mul] at hchg
    rw [hchg, ← mul_assoc, mul_comm (a ^ (1 + 2 * H)) a⁻¹,
      ← Real.rpow_neg_one a, ← Real.rpow_add ha_pos,
      show (-1 : ℝ) + (1 + 2 * H) = 2 * H by ring, mul_comm]

private lemma harmonic_trig_ident (H s t y : ℝ) :
    ((1 - Real.cos (s * y)) * (1 - Real.cos (t * y)) +
        Real.sin (s * y) * Real.sin (t * y)) * y ^ (-(1 + 2 * H)) =
      (1 - Real.cos (s * y)) * y ^ (-(1 + 2 * H)) +
        (1 - Real.cos (t * y)) * y ^ (-(1 + 2 * H)) -
        (1 - Real.cos (|t - s| * y)) * y ^ (-(1 + 2 * H)) := by
  have hcos_abs : Real.cos (|t - s| * y) = Real.cos ((t - s) * y) := by
    rcases le_or_gt 0 (t - s) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.cos_neg]
  have hsub : Real.cos ((t - s) * y) =
      Real.cos (t * y) * Real.cos (s * y) + Real.sin (t * y) * Real.sin (s * y) := by
    rw [sub_mul, Real.cos_sub]
  rw [hcos_abs, hsub]; ring

private lemma integrableOn_harmonic_cos_sin_term {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (s t : ℝ) :
    IntegrableOn
      (fun y : ℝ ↦ ((1 - Real.cos (s * y)) * (1 - Real.cos (t * y)) +
        Real.sin (s * y) * Real.sin (t * y)) * y ^ (-(1 + 2 * H)))
      (Ioi (0 : ℝ)) := by
  rw [funext (harmonic_trig_ident H s t)]
  exact ((integrableOn_one_sub_cos_mul_rpow hH0 hH1 s).add
    (integrableOn_one_sub_cos_mul_rpow hH0 hH1 t)).sub
    (integrableOn_one_sub_cos_mul_rpow hH0 hH1 |t - s|)

private lemma harmonic_fbmCov_entry {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2 * fbmHarmonicWeight H *
        ((1 / 2 : ℝ) * (s ^ (2 * H) + t ^ (2 * H) - |t - s| ^ (2 * H))) =
      ∫ y in Ioi (0 : ℝ),
        ((1 - Real.cos (s * y)) * (1 - Real.cos (t * y)) +
          Real.sin (s * y) * Real.sin (t * y)) * y ^ (-(1 + 2 * H)) := by
  have hs_int := integrableOn_one_sub_cos_mul_rpow hH0 hH1 s
  have ht_int := integrableOn_one_sub_cos_mul_rpow hH0 hH1 t
  have hst_int := integrableOn_one_sub_cos_mul_rpow hH0 hH1 |t - s|
  have hsplit :
      (∫ y in Ioi (0 : ℝ),
        ((1 - Real.cos (s * y)) * (1 - Real.cos (t * y)) +
          Real.sin (s * y) * Real.sin (t * y)) * y ^ (-(1 + 2 * H))) =
      (∫ y in Ioi (0 : ℝ), (1 - Real.cos (s * y)) * y ^ (-(1 + 2 * H))) +
        (∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * y)) * y ^ (-(1 + 2 * H))) -
        (∫ y in Ioi (0 : ℝ), (1 - Real.cos (|t - s| * y)) * y ^ (-(1 + 2 * H))) := by
    rw [funext (harmonic_trig_ident H s t)]
    exact (integral_sub (hs_int.add ht_int) hst_int).trans (by
      dsimp only [Pi.add_apply]; rw [integral_add hs_int ht_int])
  rw [hsplit, harmonic_integral_scaling hH0 hs, harmonic_integral_scaling hH0 ht,
    harmonic_integral_scaling hH0 (abs_nonneg _)]
  ring

/-- Harmonic representation of the quadratic form `cᵀ Γ_{H_r} c` (`0 ≤ h`, `H_r ∈ (0, 1)`). -/
theorem harmonic_singleFbmCov_quadForm {h H_r : ℝ} (hh : 0 ≤ h) (hH0 : 0 < H_r) (hH1 : H_r < 1)
    (N : ℕ) (c : Fin N → ℝ) :
    2 * fbmHarmonicWeight H_r * (c ⬝ᵥ (singleFbmCovMatrix h H_r N *ᵥ c)) =
      ∫ y in Ioi (0 : ℝ),
        ((∑ i : Fin N, c i * (1 - Real.cos (obsTime h (i.1 + 1) * y))) ^ 2 +
          (∑ i : Fin N, c i * Real.sin (obsTime h (i.1 + 1) * y)) ^ 2) *
          y ^ (-(1 + 2 * H_r)) := by
  let f (i j : Fin N) (y : ℝ) : ℝ :=
    c i * c j *
      (((1 - Real.cos (obsTime h (i.1 + 1) * y)) * (1 - Real.cos (obsTime h (j.1 + 1) * y)) +
        Real.sin (obsTime h (i.1 + 1) * y) * Real.sin (obsTime h (j.1 + 1) * y)) *
        y ^ (-(1 + 2 * H_r)))
  have hf_int (i j : Fin N) : IntegrableOn (f i j) (Ioi (0 : ℝ)) :=
    (integrableOn_harmonic_cos_sin_term hH0 hH1 (obsTime h (i.1 + 1))
      (obsTime h (j.1 + 1))).const_mul (c i * c j)
  have hsum_eq :
      2 * fbmHarmonicWeight H_r * (c ⬝ᵥ (singleFbmCovMatrix h H_r N *ᵥ c)) =
        ∫ y in Ioi (0 : ℝ), ∑ i : Fin N, ∑ j : Fin N, f i j y := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hf_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : 0 ≤ obsTime h (i.1 + 1) := by
      rw [obsTime_apply]; exact mul_nonneg (Nat.cast_nonneg _) hh
    have hj : 0 ≤ obsTime h (j.1 + 1) := by
      rw [obsTime_apply]; exact mul_nonneg (Nat.cast_nonneg _) hh
    have hterm : ∫ y in Ioi (0 : ℝ), f i j y =
        c i * c j * (2 * fbmHarmonicWeight H_r * singleFbmCovMatrix h H_r N i j) := by
      dsimp only [f]
      rw [integral_const_mul, singleFbmCovMatrix_apply, harmonic_fbmCov_entry hH0 hH1 hi hj]
    rw [hterm]; ring
  rw [hsum_eq]
  congr 1 with y
  simp only [f, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma harmonic_sin_iteratedDeriv_even (j : ℕ) (x : ℝ) :
    iteratedDeriv (2 * j) Real.sin x = (-1 : ℝ) ^ j * Real.sin x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hstep : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
    have h1 : iteratedDeriv (2 * j + 1) Real.sin = fun y ↦ (-1 : ℝ) ^ j * Real.cos y := by
      ext y
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv (2 * j) Real.sin = fun z ↦ (-1 : ℝ) ^ j * Real.sin z :=
        funext (ih ·)
      rw [hfn, deriv_const_mul _ Real.differentiableAt_sin, Real.deriv_sin]
    rw [hstep, iteratedDeriv_succ, h1, deriv_const_mul _ Real.differentiableAt_cos,
      Real.deriv_cos]
    ring

private lemma harmonic_sin_iteratedDeriv_odd (j : ℕ) (x : ℝ) :
    iteratedDeriv (2 * j + 1) Real.sin x = (-1 : ℝ) ^ j * Real.cos x := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv (2 * j) Real.sin = fun z ↦ (-1 : ℝ) ^ j * Real.sin z :=
    funext (harmonic_sin_iteratedDeriv_even j)
  rw [hfn, deriv_const_mul _ Real.differentiableAt_sin, Real.deriv_sin]

/-- For `h > 0` and `H_r ∈ (0, 1)`, the single-component covariance matrix `Γ_{H_r}` is
symmetric positive definite (Lemma 2.3). -/
theorem posDef_singleFbmCovMatrix {h H_r : ℝ} (hh : 0 < h) (hH0 : 0 < H_r) (hH1 : H_r < 1)
    (N : ℕ) : (singleFbmCovMatrix h H_r N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_singleFbmCovMatrix h H_r N
  have hw_pos : 0 < fbmHarmonicWeight H_r := fbmHarmonicWeight_pos hH0 hH1
  have hquad := harmonic_singleFbmCov_quadForm hh.le hH0 hH1 N c
  have hnonneg_integrand : ∀ y ∈ Ioi (0 : ℝ),
      0 ≤ ((∑ i : Fin N, c i * (1 - Real.cos (obsTime h (i.1 + 1) * y))) ^ 2 +
        (∑ i : Fin N, c i * Real.sin (obsTime h (i.1 + 1) * y)) ^ 2) *
        y ^ (-(1 + 2 * H_r)) := fun y hy ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hy) _)
  have hquad_nonneg : 0 ≤ c ⬝ᵥ (singleFbmCovMatrix h H_r N *ᵥ c) := by
    have hmul : 0 ≤ 2 * fbmHarmonicWeight H_r * (c ⬝ᵥ (singleFbmCovMatrix h H_r N *ᵥ c)) := by
      rw [hquad]
      exact setIntegral_nonneg measurableSet_Ioi hnonneg_integrand
    exact nonneg_of_mul_nonneg_right hmul (by positivity)
  rcases hquad_nonneg.eq_or_lt with heq | hlt
  · exfalso
    have hint_zero :
        ∫ y in Ioi (0 : ℝ),
          ((∑ i : Fin N, c i * (1 - Real.cos (obsTime h (i.1 + 1) * y))) ^ 2 +
            (∑ i : Fin N, c i * Real.sin (obsTime h (i.1 + 1) * y)) ^ 2) *
            y ^ (-(1 + 2 * H_r)) = 0 := by
      rw [← hquad, ← heq, mul_zero]
    have hint_on : IntegrableOn
        (fun y : ℝ ↦
          ((∑ i : Fin N, c i * (1 - Real.cos (obsTime h (i.1 + 1) * y))) ^ 2 +
            (∑ i : Fin N, c i * Real.sin (obsTime h (i.1 + 1) * y)) ^ 2) *
            y ^ (-(1 + 2 * H_r)))
        (Ioi (0 : ℝ)) := by
      have heq_f :
          (fun y : ℝ ↦
            ((∑ i : Fin N, c i * (1 - Real.cos (obsTime h (i.1 + 1) * y))) ^ 2 +
              (∑ i : Fin N, c i * Real.sin (obsTime h (i.1 + 1) * y)) ^ 2) *
              y ^ (-(1 + 2 * H_r))) =
          fun y ↦ ∑ i : Fin N, ∑ j : Fin N,
            c i * c j *
              (((1 - Real.cos (obsTime h (i.1 + 1) * y)) *
                (1 - Real.cos (obsTime h (j.1 + 1) * y)) +
                Real.sin (obsTime h (i.1 + 1) * y) *
                Real.sin (obsTime h (j.1 + 1) * y)) * y ^ (-(1 + 2 * H_r))) := by
        ext y; simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq_f]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          (integrableOn_harmonic_cos_sin_term hH0 hH1 (obsTime h (i.1 + 1))
            (obsTime h (j.1 + 1))).const_mul (c i * c j)
    have hae_zero := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg_integrand) hint_on).mp hint_zero
    let g (y : ℝ) : ℝ := ∑ i : Fin N, c i * Real.sin (obsTime h (i.1 + 1) * y)
    have hg_cont : Continuous g := by fun_prop
    have hg_pos : ∀ y ∈ Ioi (0 : ℝ), g y = 0 := by
      intro y hy
      by_contra hgy
      have hU_open : IsOpen {z ∈ Ioi (0 : ℝ) | g z ≠ 0} :=
        isOpen_Ioi.inter (hg_cont.isOpen_preimage _ isOpen_compl_singleton)
      have hU_pos : 0 < volume {z ∈ Ioi (0 : ℝ) | g z ≠ 0} :=
        hU_open.measure_pos volume ⟨y, hy, hgy⟩
      have hsub : {z ∈ Ioi (0 : ℝ) | g z ≠ 0} ⊆
          {z : ℝ |
            ((∑ i : Fin N, c i * (1 - Real.cos (obsTime h (i.1 + 1) * z))) ^ 2 +
              (g z) ^ 2) * z ^ (-(1 + 2 * H_r)) ≠ 0} ∩ Ioi (0 : ℝ) := by
        intro z hz
        refine ⟨fun hprod ↦ ?_, hz.1⟩
        have hz_rpow : 0 < z ^ (-(1 + 2 * H_r)) := Real.rpow_pos_of_pos hz.1 _
        rcases mul_eq_zero.mp hprod with hsq | hrpow
        · have hgz2 : (g z) ^ 2 = 0 := by
            nlinarith [sq_nonneg (∑ i : Fin N, c i * (1 - Real.cos (obsTime h (i.1 + 1) * z)))]
          exact hz.2 (sq_eq_zero_iff.mp hgz2)
        · linarith
      have hae_meas : (volume.restrict (Ioi (0 : ℝ)))
          {z : ℝ |
            ((∑ i : Fin N, c i * (1 - Real.cos (obsTime h (i.1 + 1) * z))) ^ 2 +
              (g z) ^ 2) * z ^ (-(1 + 2 * H_r)) ≠ 0} = 0 := by
        simpa only [g, Pi.zero_apply] using ae_iff.mp hae_zero
      rw [Measure.restrict_apply' measurableSet_Ioi] at hae_meas
      exact hU_pos.ne' (measure_mono_null hsub hae_meas)
    have hg_all : ∀ y : ℝ, g y = 0 := by
      intro y
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · have hneg := hg_pos (-y) (neg_pos.mpr hy)
        have hgneg : g (-y) = -g y := by
          simp [g, mul_neg, Real.sin_neg, Finset.sum_neg_distrib]
        linarith
      · simp [g]
      · exact hg_pos y hy
    have hvan (j : Fin N) :
        ∑ i : Fin N, (c i * obsTime h (i.1 + 1)) * (obsTime h (i.1 + 1) ^ 2) ^ j.1 = 0 := by
      have hderiv0 : iteratedDeriv (2 * j.1 + 1) g 0 = 0 := by
        rw [show g = fun _ ↦ (0 : ℝ) from funext hg_all]; simp
      have hderiv_sum : iteratedDeriv (2 * j.1 + 1) g 0 =
          ∑ i : Fin N, iteratedDeriv (2 * j.1 + 1)
            (fun y ↦ c i * Real.sin (obsTime h (i.1 + 1) * y)) 0 :=
        iteratedDeriv_fun_sum fun i _ ↦ (by fun_prop : ContDiff ℝ (2 * j.1 + 1) _).contDiffAt
      have hterm (i : Fin N) :
          iteratedDeriv (2 * j.1 + 1) (fun y ↦ c i * Real.sin (obsTime h (i.1 + 1) * y)) 0 =
            (-1 : ℝ) ^ j.1 *
              ((c i * obsTime h (i.1 + 1)) * (obsTime h (i.1 + 1) ^ 2) ^ j.1) := by
        rw [iteratedDeriv_const_mul (c i) (by fun_prop : ContDiff ℝ (2 * j.1 + 1) _).contDiffAt,
          iteratedDeriv_comp_const_mul Real.contDiff_sin (obsTime h (i.1 + 1))]
        dsimp only
        rw [mul_zero, harmonic_sin_iteratedDeriv_odd j.1, Real.cos_zero, mul_one,
          pow_add, pow_one, pow_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum] at hderiv_sum
      rw [hderiv_sum] at hderiv0
      exact (mul_eq_zero.mp hderiv0).resolve_left (pow_ne_zero j.1 (by norm_num))
    let tSq : Fin N → ℝ := fun i ↦ obsTime h (i.1 + 1) ^ 2
    have htSq_inj : Function.Injective tSq := by
      intro i₁ i₂ hij
      have hi1 : 0 < obsTime h (i₁.1 + 1) := by
        rw [obsTime_apply]; exact mul_pos (by positivity) hh
      have hi2 : 0 < obsTime h (i₂.1 + 1) := by
        rw [obsTime_apply]; exact mul_pos (by positivity) hh
      have hsq : obsTime h (i₁.1 + 1) = obsTime h (i₂.1 + 1) :=
        (sq_eq_sq₀ hi1.le hi2.le).mp hij
      rw [obsTime_apply, obsTime_apply] at hsq
      have hnat : ((i₁.1 : ℝ) + 1) = ((i₂.1 : ℝ) + 1) := by
        exact_mod_cast mul_right_cancel₀ hh.ne' hsq
      exact Fin.ext (by exact_mod_cast add_right_cancel hnat)
    have hv_zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero htSq_inj hvan
    apply hc
    ext i
    have hi0 := congrFun hv_zero i
    have hti : obsTime h (i.1 + 1) ≠ 0 := by
      rw [obsTime_apply]; exact (mul_pos (by positivity) hh).ne'
    exact (mul_eq_zero.mp hi0).resolve_right hti
  · simpa only [Pi.star_apply, star_trivial] using hlt

/-- **Lemma 2.3**: Under `h > 0`, `m > 0`, and `H_r ∈ (0, 1)`, `Γ_H` is symmetric
positive definite, hence invertible and `d_N = Tᵀ Γ_H⁻¹ T > 0` for `N ≥ 1`. -/
theorem posDef_mmfbmCovMatrix {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) :
    (mmfbmCovMatrix h H N).PosDef := by
  rw [isValidHurstVector_iff] at hH
  rw [mmfbmCovMatrix_def]
  have hr₀ : Fin m := ⟨0, hm⟩
  have hsingle (r : Fin m) : (singleFbmCovMatrix h (H r) N).PosDef :=
    posDef_singleFbmCovMatrix hh (hH r).1 (hH r).2 N
  have hrest : (∑ r ∈ Finset.univ.erase hr₀, singleFbmCovMatrix h (H r) N).PosSemidef :=
    Finset.sum_induction _ (fun (M : Matrix (Fin N) (Fin N) ℝ) ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun r _ ↦ (hsingle r).posSemidef
  have hsplit : ∑ r : Fin m, singleFbmCovMatrix h (H r) N =
      singleFbmCovMatrix h (H hr₀) N +
        ∑ r ∈ Finset.univ.erase hr₀, singleFbmCovMatrix h (H r) N := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ hr₀)]
  rw [hsplit]
  exact (hsingle hr₀).add_posSemidef hrest

/-- Positivity of the information scalar `d_N = Tᵀ Γ_H⁻¹ T > 0` (Lemma 2.3). -/
theorem infoScalar_pos {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    0 < infoScalar h H N := by
  rw [infoScalar_def]
  simpa using (posDef_mmfbmCovMatrix hh hm hH N).inv.dotProduct_mulVec_pos
    (obsTimeVec_ne_zero hh.ne' hN)

/-- Positivity of `v_N = α² / d_N > 0` when `α > 0`. -/
theorem thetaVariance_pos {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    {α : ℝ} (hα : 0 < α) : 0 < thetaVariance h H N α := by
  rw [thetaVariance_def]
  exact div_pos (sq_pos_of_pos hα) (infoScalar_pos hh hm hH hN)

/-- Exact factorization `Γ_H = A C_N Aᵀ` (`0 ≤ h`, `H_r > 0`). -/
theorem mmfbmCovMatrix_eq_cumSum_mul_incrCov {h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    {H : Fin m → ℝ} (hH : ∀ r, 0 < H r) (N : ℕ) :
    mmfbmCovMatrix h H N = cumSumMatrix N * incrCovMatrix h H N * (cumSumMatrix N)ᵀ := by
  let g (r : Fin m) (a b : ℕ) : ℝ :=
    (1 / 2 : ℝ) *
      (obsTime h a ^ (2 * H r) + obsTime h b ^ (2 * H r) -
        |obsTime h b - obsTime h a| ^ (2 * H r))
  have hg0_left (r : Fin m) (b : ℕ) : g r 0 b = 0 := by
    have hr : 2 * H r ≠ 0 := (mul_pos two_pos (hH r)).ne'
    have hb : 0 ≤ (b : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
    simp only [g, obsTime_apply, Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg hb,
      Real.zero_rpow hr]
    ring
  have hg0_right (r : Fin m) (a : ℕ) : g r a 0 = 0 := by
    have hr : 2 * H r ≠ 0 := (mul_pos two_pos (hH r)).ne'
    have ha : 0 ≤ (a : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
    simp only [g, obsTime_apply, Nat.cast_zero, zero_mul, zero_sub, abs_neg, abs_of_nonneg ha,
      Real.zero_rpow hr]
    ring
  have hg_diff (r : Fin m) (i j : ℕ) :
      g r (i + 1) (j + 1) - g r i (j + 1) - g r (i + 1) j + g r i j =
        (1 / 2 : ℝ) * (h ^ (2 * H r) *
          (((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) + 1) ^ (2 * H r) +
            |((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) - 1)| ^ (2 * H r) -
            2 * (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) ^ (2 * H r))) := by
    have hpow (a b : ℕ) :
        |obsTime h b - obsTime h a| ^ (2 * H r) =
          h ^ (2 * H r) * |(a : ℝ) - (b : ℝ)| ^ (2 * H r) := by
      have hsub : |obsTime h b - obsTime h a| = |(a : ℝ) - (b : ℝ)| * h := by
        simp only [obsTime_apply]
        rw [show (b : ℝ) * h - (a : ℝ) * h = -(((a : ℝ) - (b : ℝ)) * h) by ring, abs_neg,
          abs_mul, abs_of_nonneg hh]
      rw [hsub, mul_comm _ h, Real.mul_rpow hh (abs_nonneg _)]
    have hnat : (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) = |(i : ℝ) - (j : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
        Int.cast_natCast]
    let d : ℝ := (i : ℝ) - (j : ℝ)
    have h1 : |((i + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)| = |d| := by
      push_cast; simp only [d]; ring_nf
    have h2 : |((i : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)| = |d - 1| := by
      push_cast; simp only [d]; ring_nf
    have h3 : |((i + 1 : ℕ) : ℝ) - ((j : ℕ) : ℝ)| = |d + 1| := by
      push_cast; simp only [d]; ring_nf
    have hsymm : |d + 1| ^ (2 * H r) + |d - 1| ^ (2 * H r) =
        (|d| + 1) ^ (2 * H r) + abs (|d| - 1) ^ (2 * H r) := by
      rcases le_total 0 d with hd | hd
      · rw [abs_of_nonneg hd, abs_of_nonneg (by linarith)]
      · rw [abs_of_nonpos hd]
        have heq1 : |d + 1| = |-d - 1| := by rw [← abs_neg]; congr 1; ring
        have heq2 : |d - 1| = |-d + 1| := by rw [← abs_neg]; congr 1; ring
        rw [heq1, heq2, abs_of_nonneg (by linarith : 0 ≤ -d + 1), add_comm]
    have hcombine :
        g r (i + 1) (j + 1) - g r i (j + 1) - g r (i + 1) j + g r i j =
          (1 / 2 : ℝ) * (-|obsTime h (j + 1) - obsTime h (i + 1)| ^ (2 * H r) +
            |obsTime h (j + 1) - obsTime h i| ^ (2 * H r) +
            |obsTime h j - obsTime h (i + 1)| ^ (2 * H r) -
            |obsTime h j - obsTime h i| ^ (2 * H r)) := by
      dsimp only [g]; ring
    rw [hcombine, hpow (i + 1) (j + 1), hpow i (j + 1), hpow (i + 1) j, hpow i j,
      h1, h2, h3, hnat]
    change (1 / 2 : ℝ) * (-(h ^ (2 * H r) * |d| ^ (2 * H r)) +
        h ^ (2 * H r) * |d - 1| ^ (2 * H r) + h ^ (2 * H r) * |d + 1| ^ (2 * H r) -
        h ^ (2 * H r) * |d| ^ (2 * H r)) =
      (1 / 2 : ℝ) * (h ^ (2 * H r) *
        ((|d| + 1) ^ (2 * H r) + abs (|d| - 1) ^ (2 * H r) - 2 * |d| ^ (2 * H r)))
    linear_combination (1 / 2 : ℝ) * h ^ (2 * H r) * hsymm
  ext a b
  rw [mmfbmCovMatrix_apply, Matrix.mul_apply]
  have hmul :
      ∑ j : Fin N, (cumSumMatrix N * incrCovMatrix h H N) a j * (cumSumMatrix N)ᵀ j b =
        ∑ i ∈ Finset.Iic a, ∑ j ∈ Finset.Iic b, incrCovMatrix h H N i j := by
    have hrow (j : Fin N) :
        (cumSumMatrix N * incrCovMatrix h H N) a j =
          ∑ i ∈ Finset.Iic a, incrCovMatrix h H N i j := by
      rw [Matrix.mul_apply]
      simp only [cumSumMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      congr 1; ext i; simp
    simp_rw [hrow, Matrix.transpose_apply, cumSumMatrix_apply, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun j : Fin N ↦ j ≤ b) = Finset.Iic b by ext; simp]
    rw [Finset.sum_comm]
  rw [hmul]
  have hincr_sum (i j : Fin N) :
      incrCovMatrix h H N i j =
        ∑ r : Fin m, (g r (i.1 + 1) (j.1 + 1) - g r i.1 (j.1 + 1) -
          g r (i.1 + 1) j.1 + g r i.1 j.1) := by
    rw [incrCovMatrix_apply, incrCovCoeff_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (hg_diff r i.1 j.1).symm
  simp_rw [hincr_sum]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [singleFbmCovMatrix_apply]
  change g r (a.1 + 1) (b.1 + 1) =
    ∑ i ∈ Finset.Iic a, ∑ j ∈ Finset.Iic b,
      (g r (i.1 + 1) (j.1 + 1) - g r i.1 (j.1 + 1) - g r (i.1 + 1) j.1 + g r i.1 j.1)
  have htel_col (p : ℕ) (hp : p < N) (i : Fin N) :
      (∑ j ∈ Finset.Iic (⟨p, hp⟩ : Fin N),
        (g r (i.1 + 1) (j.1 + 1) - g r i.1 (j.1 + 1) - g r (i.1 + 1) j.1 + g r i.1 j.1)) =
        (g r (i.1 + 1) (p + 1) - g r i.1 (p + 1)) - (g r (i.1 + 1) 0 - g r i.1 0) := by
    induction p with
    | zero =>
      have hset : Finset.Iic (⟨0, hp⟩ : Fin N) = {⟨0, hp⟩} := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [hset, Finset.sum_singleton]; simp; ring
    | succ p ih =>
      have hp' : p < N := Nat.lt_of_succ_lt hp
      have hset : Finset.Iic (⟨p + 1, hp⟩ : Fin N) =
          insert ⟨p + 1, hp⟩ (Finset.Iic (⟨p, hp'⟩ : Fin N)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
      have hnot : (⟨p + 1, hp⟩ : Fin N) ∉ Finset.Iic (⟨p, hp'⟩ : Fin N) := by
        simp only [Finset.mem_Iic, Fin.le_def]; omega
      rw [hset, Finset.sum_insert hnot, ih hp']
      ring
  have hcol_sim (i : Fin N) :
      (∑ j ∈ Finset.Iic b,
        (g r (i.1 + 1) (j.1 + 1) - g r i.1 (j.1 + 1) - g r (i.1 + 1) j.1 + g r i.1 j.1)) =
        g r (i.1 + 1) (b.1 + 1) - g r i.1 (b.1 + 1) := by
    have := htel_col b.1 b.2 i
    simp only [Fin.eta, hg0_right] at this
    linarith
  simp_rw [hcol_sim]
  have htel_row (q : ℕ) (hq : q < N) :
      (∑ i ∈ Finset.Iic (⟨q, hq⟩ : Fin N),
        (g r (i.1 + 1) (b.1 + 1) - g r i.1 (b.1 + 1))) =
        g r (q + 1) (b.1 + 1) - g r 0 (b.1 + 1) := by
    induction q with
    | zero =>
      have hset : Finset.Iic (⟨0, hq⟩ : Fin N) = {⟨0, hq⟩} := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [hset, Finset.sum_singleton]
    | succ q ih =>
      have hq' : q < N := Nat.lt_of_succ_lt hq
      have hset : Finset.Iic (⟨q + 1, hq⟩ : Fin N) =
          insert ⟨q + 1, hq⟩ (Finset.Iic (⟨q, hq'⟩ : Fin N)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
      have hnot : (⟨q + 1, hq⟩ : Fin N) ∉ Finset.Iic (⟨q, hq'⟩ : Fin N) := by
        simp only [Finset.mem_Iic, Fin.le_def]; omega
      rw [hset, Finset.sum_insert hnot, ih hq']
      ring
  have hrow_sim := htel_row a.1 a.2
  simp only [Fin.eta, hg0_left, sub_zero] at hrow_sim
  exact hrow_sim.symm

/-- `incrCovMatrix h H N = firstDiffMatrix N * mmfbmCovMatrix h H N * (firstDiffMatrix N)ᵀ`. -/
theorem incrCovMatrix_eq_firstDiff_mul_mmfbmCov {h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    {H : Fin m → ℝ} (hH : ∀ r, 0 < H r) (N : ℕ) :
    incrCovMatrix h H N =
      firstDiffMatrix N * mmfbmCovMatrix h H N * (firstDiffMatrix N)ᵀ := by
  rw [mmfbmCovMatrix_eq_cumSum_mul_incrCov hh hH N]
  have hL : firstDiffMatrix N * cumSumMatrix N = 1 := firstDiffMatrix_mul_cumSumMatrix N
  have hR : (cumSumMatrix N)ᵀ * (firstDiffMatrix N)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  calc incrCovMatrix h H N
      = 1 * incrCovMatrix h H N * 1 := by simp
    _ = (firstDiffMatrix N * cumSumMatrix N) * incrCovMatrix h H N *
          ((cumSumMatrix N)ᵀ * (firstDiffMatrix N)ᵀ) := by rw [hL, hR]
    _ = firstDiffMatrix N * (cumSumMatrix N * incrCovMatrix h H N * (cumSumMatrix N)ᵀ) *
          (firstDiffMatrix N)ᵀ := by simp only [Matrix.mul_assoc]

/-- The Toeplitz increment covariance matrix `C_N` is symmetric positive definite (Lemma 2.3). -/
theorem posDef_incrCovMatrix {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) :
    (incrCovMatrix h H N).PosDef := by
  have hH' : ∀ r, 0 < H r := fun r ↦ (isValidHurstVector_iff.mp hH r).1
  rw [incrCovMatrix_eq_firstDiff_mul_mmfbmCov hh.le hH' N]
  have hinj : Function.Injective (fun v : Fin N → ℝ ↦ v ᵥ* firstDiffMatrix N) := by
    intro u v huv
    have hmul := congrArg (· ᵥ* cumSumMatrix N) huv
    simpa [Matrix.vecMul_vecMul, firstDiffMatrix_mul_cumSumMatrix] using hmul
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_mmfbmCovMatrix hh hm hH N).mul_mul_conjTranspose_same hinj

end HarmonicAndNondegeneracy

end Papers.arxiv_2609_16976
