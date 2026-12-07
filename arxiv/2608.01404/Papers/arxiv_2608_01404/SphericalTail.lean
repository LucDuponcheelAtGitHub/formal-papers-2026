module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, "A proof of the Szegő
   conjecture on Jacobi extrema", arXiv:2608.01404v1, https://arxiv.org/abs/2608.01404. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Sphere.SphericalDistanceGraph.HarmonicFormula

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import PaperLib.Geometry.Sphere.SphericalDistanceGraph.SliceFunkHecke

/-!
# Laplace Integral, Mehler–Heine Limit, and Gegenbauer Tail Bound (`d ≥ 4`)

Establishes the analytic ingredients for the small-distance limit `lim_{t ↑ 1} ϑ_σ(G(S^{d-1}, t))`
in every ambient dimension `4 ≤ d`:

1. **General-dimension Laplace slice integral**: for every `3 ≤ d`, `k : ℕ`, and `t ∈ [-1, 1]`,
   `(sphericalLegendrePoly d k).eval t` equals the integral over `S^{d-2}` of
   `Re((t + i √(1 - t²) u₀)^k)` against `uniformSphereMeasure`.
2. **Quantitative Mehler–Heine convergence**: for `3 ≤ d`, `1 ≤ k`, and `w : ℝ`,
   `|(sphericalLegendrePoly d k).eval (cos (w / k)) - sphericalMehlerLimit d w| ≤ 2 w² / k`,
   where `sphericalMehlerLimit d w = ∫_{S^{d-2}} cos(w u₀) dσ`.
3. **Uniform Gegenbauer tail bound**: for `4 ≤ d`, `1 ≤ k`, and `θ ∈ (0, π / 2]`,
   `|(sphericalLegendrePoly d k).eval (cos θ)| ≤ 6 π exp((d - 4) / 2) / (k θ)`, proved via
   unimodality of the Gegenbauer trigonometric coefficients and Abel summation by parts.

## Main declarations

* `eval_sphericalLegendrePoly_eq_integral_sphere`,
  `eval_cos_sphericalLegendrePoly_eq_integral_sphere`.
* `sphericalMehlerLimit`, `sphericalMehlerLimit_def`, `sphericalMehlerLimit_zero`,
  `abs_sphericalMehlerLimit_le_one`, `continuous_sphericalMehlerLimit`.
* `abs_eval_cos_div_sphericalLegendrePoly_sub_sphericalMehlerLimit_le`.
* `abs_eval_cos_sphericalLegendrePoly_le_of_four_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_01404

open Filter Finset MeasureTheory Metric Set TauCeti.Probability Topology
open PaperLib PaperLib.SimpleGraph
open scoped ENNReal InnerProductSpace Nat

/-! ### 1. General-Dimension Laplace Integral on `S^{d-2}` -/

section LaplaceIntegral

private def laplaceHarmonicPairD (d : ℕ) (hd : 3 ≤ d) :
    ℕ → _root_.MvPolynomial (Fin d) ℝ × _root_.MvPolynomial (Fin d) ℝ
  | 0 => (1, 0)
  | k + 1 =>
      let pq := laplaceHarmonicPairD d hd k
      (_root_.MvPolynomial.X ⟨d - 1, by omega⟩ * pq.1 -
          _root_.MvPolynomial.X ⟨0, by omega⟩ * pq.2,
        _root_.MvPolynomial.X ⟨d - 1, by omega⟩ * pq.2 +
          _root_.MvPolynomial.X ⟨0, by omega⟩ * pq.1)

private lemma laplaceHarmonicPairD_eval {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (x : Fin d → ℝ) :
    _root_.MvPolynomial.eval x (laplaceHarmonicPairD d hd k).1 =
        (((x ⟨d - 1, by omega⟩ : ℂ) + Complex.I * (x ⟨0, by omega⟩ : ℂ)) ^ k).re ∧
      _root_.MvPolynomial.eval x (laplaceHarmonicPairD d hd k).2 =
        (((x ⟨d - 1, by omega⟩ : ℂ) + Complex.I * (x ⟨0, by omega⟩ : ℂ)) ^ k).im := by
  induction k with
  | zero => simp [laplaceHarmonicPairD]
  | succ k ih =>
    simp only [laplaceHarmonicPairD, map_sub, map_add, map_mul, _root_.MvPolynomial.eval_X, ih.1,
      ih.2, pow_succ', Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> ring

private lemma laplaceHarmonicPairD_isHomogeneous {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    (laplaceHarmonicPairD d hd k).1.IsHomogeneous k ∧
      (laplaceHarmonicPairD d hd k).2.IsHomogeneous k := by
  induction k with
  | zero =>
    exact ⟨_root_.MvPolynomial.isHomogeneous_one (Fin d) ℝ,
      _root_.MvPolynomial.isHomogeneous_zero (Fin d) ℝ 0⟩
  | succ k ih =>
    have hxLast : (_root_.MvPolynomial.X (R := ℝ) (⟨d - 1, by omega⟩ : Fin d)).IsHomogeneous 1 :=
      _root_.MvPolynomial.isHomogeneous_X ℝ (⟨d - 1, by omega⟩ : Fin d)
    have hxZero : (_root_.MvPolynomial.X (R := ℝ) (⟨0, by omega⟩ : Fin d)).IsHomogeneous 1 :=
      _root_.MvPolynomial.isHomogeneous_X ℝ (⟨0, by omega⟩ : Fin d)
    have hk_eq : k + 1 = 1 + k := by omega
    rw [laplaceHarmonicPairD, hk_eq]
    exact ⟨(hxLast.mul ih.1).sub (hxZero.mul ih.2), (hxLast.mul ih.2).add (hxZero.mul ih.1)⟩

private lemma laplaceHarmonicPairD_cauchyRiemann {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    (∀ i : Fin d, i ≠ ⟨0, by omega⟩ → i ≠ ⟨d - 1, by omega⟩ →
        _root_.MvPolynomial.pderiv i (laplaceHarmonicPairD d hd k).1 = 0 ∧
          _root_.MvPolynomial.pderiv i (laplaceHarmonicPairD d hd k).2 = 0) ∧
      _root_.MvPolynomial.pderiv ⟨d - 1, by omega⟩ (laplaceHarmonicPairD d hd k).1 =
        _root_.MvPolynomial.pderiv ⟨0, by omega⟩ (laplaceHarmonicPairD d hd k).2 ∧
      _root_.MvPolynomial.pderiv ⟨0, by omega⟩ (laplaceHarmonicPairD d hd k).1 =
        -_root_.MvPolynomial.pderiv ⟨d - 1, by omega⟩ (laplaceHarmonicPairD d hd k).2 := by
  have hne : (⟨d - 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  induction k with
  | zero =>
    simp [laplaceHarmonicPairD]
  | succ k ih =>
    obtain ⟨hother, hcr1, hcr2⟩ := ih
    refine ⟨fun i hi0 hiLast ↦ ?_, ?_, ?_⟩
    · obtain ⟨hi1, hi2⟩ := hother i hi0 hiLast
      simp only [laplaceHarmonicPairD, map_sub, map_add, _root_.MvPolynomial.pderiv_mul,
        _root_.MvPolynomial.pderiv_X_of_ne hiLast.symm,
        _root_.MvPolynomial.pderiv_X_of_ne hi0.symm, hi1, hi2]
      constructor <;> ring
    · simp only [laplaceHarmonicPairD, map_sub, map_add, _root_.MvPolynomial.pderiv_mul,
        _root_.MvPolynomial.pderiv_X_self, _root_.MvPolynomial.pderiv_X_of_ne hne,
        _root_.MvPolynomial.pderiv_X_of_ne hne.symm, hcr1, hcr2]
      ring
    · simp only [laplaceHarmonicPairD, map_sub, map_add, _root_.MvPolynomial.pderiv_mul,
        _root_.MvPolynomial.pderiv_X_self, _root_.MvPolynomial.pderiv_X_of_ne hne,
        _root_.MvPolynomial.pderiv_X_of_ne hne.symm, hcr1, hcr2]
      ring

private lemma laplaceHarmonicD_mem {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    (laplaceHarmonicPairD d hd k).1 ∈
      _root_.MvPolynomial.harmonicSubmodule (Fin d) ℝ k := by
  obtain ⟨hother, hcr1, hcr2⟩ := laplaceHarmonicPairD_cauchyRiemann hd k
  refine _root_.MvPolynomial.mem_harmonicSubmodule_iff.mpr
    ⟨(laplaceHarmonicPairD_isHomogeneous hd k).1, ?_⟩
  rw [_root_.MvPolynomial.laplacian_apply]
  let i0 : Fin d := ⟨0, by omega⟩
  let iLast : Fin d := ⟨d - 1, by omega⟩
  have hne : iLast ≠ i0 := by
    intro h; have := congrArg Fin.val h; simp [iLast, i0] at this; omega
  have hsum : ∑ i : Fin d, _root_.MvPolynomial.pderiv i
        (_root_.MvPolynomial.pderiv i (laplaceHarmonicPairD d hd k).1) =
      _root_.MvPolynomial.pderiv i0
          (_root_.MvPolynomial.pderiv i0 (laplaceHarmonicPairD d hd k).1) +
        _root_.MvPolynomial.pderiv iLast
          (_root_.MvPolynomial.pderiv iLast (laplaceHarmonicPairD d hd k).1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hiLast_mem : iLast ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hiLast_mem]
    have hzero : ∑ i ∈ (Finset.univ.erase i0).erase iLast, _root_.MvPolynomial.pderiv i
        (_root_.MvPolynomial.pderiv i (laplaceHarmonicPairD d hd k).1) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ iLast := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [(hother i hi0 hi1).1, map_zero]
    rw [hzero, add_zero]
  rw [hsum, hcr1, hcr2, map_neg, _root_.MvPolynomial.pderiv_comm i0 iLast]
  abel

/-- **General-dimension Laplace slice integral** on `[-1, 1]`: for `3 ≤ d`, `k : ℕ`, and
`t ∈ [-1, 1]`, `(sphericalLegendrePoly d k).eval t` equals the integral of
`Re((t + i √(1 - t²) u₀)^k)` against `uniformSphereMeasure` on `S^{d-2}`. -/
theorem eval_sphericalLegendrePoly_eq_integral_sphere {d : ℕ} (hd : 3 ≤ d) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (MvPolynomial.sphericalLegendrePoly d k).eval t =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        (((t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) *
          ((u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩ : ℝ))) ^ k).re
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) := by
  have : NeZero d := ⟨by omega⟩
  let H : _root_.MvPolynomial.sphericalHarmonicSubmodule (Fin d) k :=
    ⟨_root_.MvPolynomial.sphereEval (laplaceHarmonicPairD d hd k).1,
      _root_.MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule (laplaceHarmonicD_mem hd k)⟩
  have hfh := MvPolynomial.integral_sphericalSliceSphere_harmonic hd k H
    (MvPolynomial.sphereNorthPole d) ht
  have hnorth : (H : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
      (MvPolynomial.sphereNorthPole d) = 1 := by
    change _root_.MvPolynomial.sphereEval (laplaceHarmonicPairD d hd k).1
      (MvPolynomial.sphereNorthPole d) = 1
    rw [_root_.MvPolynomial.sphereEval_apply, (laplaceHarmonicPairD_eval hd k _).1]
    simp [MvPolynomial.coe_sphereNorthPole, show d - 1 ≠ 0 by omega]
  rw [hnorth, mul_one] at hfh
  rw [← hfh]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  change _root_.MvPolynomial.sphereEval (laplaceHarmonicPairD d hd k).1
    (MvPolynomial.sphericalSliceSphere (MvPolynomial.sphereNorthPole d) ht u) = _
  rw [_root_.MvPolynomial.sphereEval_apply, (laplaceHarmonicPairD_eval hd k _).1]
  have hslice := MvPolynomial.coe_sphericalSliceSphere (MvPolynomial.sphereNorthPole d) ht u
  rw [MvPolynomial.sphereHouseholder_self, LinearIsometryEquiv.coe_refl, id_eq] at hslice
  have hcLast : (MvPolynomial.sphericalSliceSphere (MvPolynomial.sphereNorthPole d) ht u :
      EuclideanSpace ℝ (Fin d)) ⟨d - 1, by omega⟩ = t := by
    have hlast : (MvPolynomial.sphereEquatorialEmb d (u : EuclideanSpace ℝ (Fin (d - 1))))
        ⟨d - 1, by omega⟩ = 0 := MvPolynomial.sphereEquatorialEmb_apply_last d _
    rw [hslice, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hlast, smul_zero, add_zero,
      MvPolynomial.coe_sphereNorthPole]
    simp
  have hcZero : (MvPolynomial.sphericalSliceSphere (MvPolynomial.sphereNorthPole d) ht u :
      EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩ =
      Real.sqrt (1 - t ^ 2) * (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩ := by
    have hemb : (MvPolynomial.sphereEquatorialEmb d (u : EuclideanSpace ℝ (Fin (d - 1))))
        ⟨0, by omega⟩ = (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩ := by
      rw [show (⟨0, by omega⟩ : Fin d) = Fin.castLE (Nat.sub_le d 1) ⟨0, by omega⟩ from rfl,
        MvPolynomial.sphereEquatorialEmb_apply_castLE]
    have hnp : (MvPolynomial.sphereNorthPole d : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩ = 0 := by
      rw [MvPolynomial.coe_sphereNorthPole]
      simp [show d - 1 ≠ 0 by omega]
    rw [hslice, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hemb, hnp, smul_zero, zero_add]
    simp
  change ((((MvPolynomial.sphericalSliceSphere (MvPolynomial.sphereNorthPole d) ht u :
      EuclideanSpace ℝ (Fin d)).ofLp ⟨d - 1, by omega⟩ : ℂ) +
      Complex.I * ((MvPolynomial.sphericalSliceSphere (MvPolynomial.sphereNorthPole d) ht u :
      EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ : ℝ)) ^ k).re = _
  rw [show (MvPolynomial.sphericalSliceSphere (MvPolynomial.sphereNorthPole d) ht u :
      EuclideanSpace ℝ (Fin d)).ofLp ⟨d - 1, by omega⟩ = t from hcLast,
    show (MvPolynomial.sphericalSliceSphere (MvPolynomial.sphereNorthPole d) ht u :
      EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ =
      Real.sqrt (1 - t ^ 2) * (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩ from hcZero]
  push_cast
  rfl

/-- **Cosine form of the Laplace slice integral** (`3 ≤ d`): for every `k : ℕ` and `θ : ℝ`,
`(sphericalLegendrePoly d k).eval (Real.cos θ) = ∫ u : S^{d-2}, Re((cos θ + i sin θ u₀)^k) dσ`.
-/
theorem eval_cos_sphericalLegendrePoly_eq_integral_sphere {d : ℕ} (hd : 3 ≤ d) (k : ℕ)
    (θ : ℝ) :
    (MvPolynomial.sphericalLegendrePoly d k).eval (Real.cos θ) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ *
          ((u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩ : ℝ))) ^ k).re
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) := by
  have hcos_mem : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  rw [eval_sphericalLegendrePoly_eq_integral_sphere hd k hcos_mem,
    show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
    Real.sqrt_sq_eq_abs]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  rcases le_total 0 (Real.sin θ) with hsin | hsin
  · rw [abs_of_nonneg hsin]
  · rw [abs_of_nonpos hsin]
    set u0 : ℝ := (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩
    have hconj : ((Real.cos θ : ℂ) + Complex.I * ((-Real.sin θ : ℝ) * (u0 : ℝ))) =
        starRingEnd ℂ ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ * (u0 : ℝ))) := by
      simp only [map_add, map_mul, Complex.ofReal_neg, Complex.conj_ofReal, Complex.conj_I]; ring
    push_cast at hconj ⊢
    rw [hconj, ← map_pow, Complex.conj_re]

end LaplaceIntegral

/-! ### 2. Quantitative Mehler–Heine Convergence to `sphericalMehlerLimit` -/

section MehlerLimit

/-- The Mehler–Heine limit profile `Φ_d(w) = ∫_{S^{d-2}} cos(w u₀) dσ(u)` for `2 ≤ d` (`0`
otherwise). -/
def sphericalMehlerLimit (d : ℕ) (w : ℝ) : ℝ :=
  if h : 2 ≤ d then
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      Real.cos (w * (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))
  else 0

theorem sphericalMehlerLimit_def {d : ℕ} (hd : 2 ≤ d) (w : ℝ) :
    sphericalMehlerLimit d w =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        Real.cos (w * (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) := by
  simp [sphericalMehlerLimit, hd]

/-- At `w = 0`, `sphericalMehlerLimit d 0 = 1` for `2 ≤ d`. -/
theorem sphericalMehlerLimit_zero {d : ℕ} (hd : 2 ≤ d) : sphericalMehlerLimit d 0 = 1 := by
  have : NeZero (d - 1) := ⟨by omega⟩
  rw [sphericalMehlerLimit_def hd]
  simp

/-- Uniform bound `|sphericalMehlerLimit d w| ≤ 1`. -/
theorem abs_sphericalMehlerLimit_le_one (d : ℕ) (w : ℝ) :
    |sphericalMehlerLimit d w| ≤ 1 := by
  by_cases hd : 2 ≤ d
  · have : NeZero (d - 1) := ⟨by omega⟩
    rw [sphericalMehlerLimit_def hd, ← Real.norm_eq_abs]
    calc ‖∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          Real.cos (w * (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))‖
        ≤ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
            ‖Real.cos (w * (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩)‖
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1, (1 : ℝ)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const 1) (ae_of_all _ fun u ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs]
          exact Real.abs_cos_le_one _
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  · simp [sphericalMehlerLimit, hd]

/-- Continuity of `sphericalMehlerLimit d` on `ℝ`. -/
theorem continuous_sphericalMehlerLimit (d : ℕ) : Continuous (sphericalMehlerLimit d) := by
  by_cases hd : 2 ≤ d
  · have : NeZero (d - 1) := ⟨by omega⟩
    rw [show sphericalMehlerLimit d = fun w ↦
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          Real.cos (w * (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) from
      funext (sphericalMehlerLimit_def hd)]
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · intro w
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · intro w
      exact ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
    · exact ae_of_all _ fun u ↦ by fun_prop
  · have hzero : sphericalMehlerLimit d = fun _ ↦ 0 :=
      funext fun w ↦ by simp [sphericalMehlerLimit, hd]
    rw [hzero]
    exact continuous_const

private lemma abs_sin_sub_self_le_half_sq (x : ℝ) : |Real.sin x - x| ≤ x ^ 2 / 2 := by
  rcases le_or_gt |x| 3 with hx | hx
  · calc |Real.sin x - x| = |x - Real.sin x| := abs_sub_comm _ _
      _ ≤ |x| ^ 3 / 6 := Real.abs_sub_sin_le x
      _ ≤ 3 * |x| ^ 2 / 6 := by
          have : |x| ^ 3 = |x| * |x| ^ 2 := by ring
          rw [this]; gcongr
      _ = x ^ 2 / 2 := by rw [sq_abs]; ring
  · calc |Real.sin x - x| ≤ |Real.sin x| + |x| := by
          simpa [sub_eq_add_neg] using abs_add_le (Real.sin x) (-x)
      _ ≤ 1 + |x| := by linarith [Real.abs_sin_le_one x]
      _ ≤ x ^ 2 / 2 := by rw [← sq_abs]; nlinarith

private lemma norm_pow_sub_pow_le_of_norm_le_one {z ζ : ℂ} (hz : ‖z‖ ≤ 1) (hζ : ‖ζ‖ ≤ 1)
    (k : ℕ) : ‖z ^ k - ζ ^ k‖ ≤ (k : ℝ) * ‖z - ζ‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : z ^ (k + 1) - ζ ^ (k + 1) = (z - ζ) * z ^ k + ζ * (z ^ k - ζ ^ k) := by ring
    calc ‖z ^ (k + 1) - ζ ^ (k + 1)‖
        ≤ ‖(z - ζ) * z ^ k‖ + ‖ζ * (z ^ k - ζ ^ k)‖ := hsplit ▸ norm_add_le _ _
      _ = ‖z - ζ‖ * ‖z‖ ^ k + ‖ζ‖ * ‖z ^ k - ζ ^ k‖ := by rw [norm_mul, norm_pow, norm_mul]
      _ ≤ ‖z - ζ‖ * 1 + 1 * ((k : ℝ) * ‖z - ζ‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _))
            (mul_le_mul hζ ih (norm_nonneg _) zero_le_one)
      _ = ((k + 1 : ℕ) : ℝ) * ‖z - ζ‖ := by push_cast; ring

/-- **Quantitative Mehler–Heine error bound** for general dimension `3 ≤ d`: for every `1 ≤ k` and
`w : ℝ`, `|(sphericalLegendrePoly d k).eval (cos (w / k)) - sphericalMehlerLimit d w| ≤ 2 w² / k`.
-/
theorem abs_eval_cos_div_sphericalLegendrePoly_sub_sphericalMehlerLimit_le {d : ℕ} (hd : 3 ≤ d)
    {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    |(MvPolynomial.sphericalLegendrePoly d k).eval (Real.cos (w / (k : ℝ))) -
        sphericalMehlerLimit d w| ≤ 2 * w ^ 2 / (k : ℝ) := by
  have hd2 : 2 ≤ d := by omega
  have : NeZero (d - 1) := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ : ℝ := w / (k : ℝ)
  let f : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 → ℝ := fun u ↦
    (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ *
        ((u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩ : ℝ))) ^ k).re -
      Real.cos (w * (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩)
  have hf_bound (u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
      |f u| ≤ 2 * w ^ 2 / (k : ℝ) := by
    set c : ℝ := (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩
    have hc_le : |c| ≤ 1 := by
      have hnorm : ‖(u : EuclideanSpace ℝ (Fin (d - 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      exact (PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩).trans_eq hnorm
    have hc_sq : c ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc_le]
    let z : ℂ := (Real.cos θ : ℂ) + Complex.I * ((Real.sin θ * c : ℝ) : ℂ)
    let ζ : ℂ := Complex.exp (((θ * c : ℝ) : ℂ) * Complex.I)
    have hzre : z.re = Real.cos θ := by
      dsimp only [z]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hzim : z.im = Real.sin θ * c := by
      dsimp only [z]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hz_norm : ‖z‖ ≤ 1 := by
      have hsq : ‖z‖ ^ 2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ), hc_sq]
      nlinarith [norm_nonneg z]
    have hζ_norm : ‖ζ‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I (θ * c)).le
    have hζ_pow_re : (ζ ^ k).re = Real.cos (w * c) := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, show (k : ℂ) * (((θ * c : ℝ) : ℂ) * Complex.I) =
          ((w * c : ℝ) : ℂ) * Complex.I by
        dsimp only [θ]; push_cast; field_simp [hkC], Complex.exp_ofReal_mul_I_re]
    have hre_diff : |z.re - ζ.re| ≤ θ ^ 2 := by
      have hζre : ζ.re = Real.cos (θ * c) := Complex.exp_ofReal_mul_I_re (θ * c)
      have h1 : 0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 :=
        ⟨sub_nonneg.mpr (Real.cos_le_one θ), by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]⟩
      have h2 : 0 ≤ 1 - Real.cos (θ * c) ∧ 1 - Real.cos (θ * c) ≤ (θ * c) ^ 2 / 2 :=
        ⟨sub_nonneg.mpr (Real.cos_le_one _),
          by linarith [Real.one_sub_sq_div_two_le_cos (x := θ * c)]⟩
      have htc : (θ * c) ^ 2 ≤ θ ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg θ, hc_sq]
      rw [hzre, hζre]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him_diff : |z.im - ζ.im| ≤ θ ^ 2 := by
      have hζim : ζ.im = Real.sin (θ * c) := Complex.exp_ofReal_mul_I_im (θ * c)
      have hsplit : Real.sin θ * c - Real.sin (θ * c) =
          (Real.sin θ - θ) * c - (Real.sin (θ * c) - θ * c) := by ring
      have h1 : |(Real.sin θ - θ) * c| ≤ θ ^ 2 / 2 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_sin_sub_self_le_half_sq θ) hc_le (abs_nonneg _)
          (by positivity)).trans_eq (mul_one _)
      have h2 : |Real.sin (θ * c) - θ * c| ≤ θ ^ 2 / 2 :=
        (abs_sin_sub_self_le_half_sq (θ * c)).trans
          (by rw [mul_pow]; nlinarith [sq_nonneg θ, hc_sq])
      rw [hzim, hζim, hsplit]
      exact (abs_sub _ _).trans (by linarith)
    have hdiff_norm : ‖z - ζ‖ ≤ 2 * θ ^ 2 := by
      calc ‖z - ζ‖ ≤ |(z - ζ).re| + |(z - ζ).im| := Complex.norm_le_abs_re_add_abs_im (z - ζ)
        _ = |z.re - ζ.re| + |z.im - ζ.im| := by simp
        _ ≤ θ ^ 2 + θ ^ 2 := add_le_add hre_diff him_diff
        _ = 2 * θ ^ 2 := by ring
    have hf_eq : f u = (z ^ k - ζ ^ k).re := by
      dsimp only [f, z, c]; push_cast; rw [Complex.sub_re, hζ_pow_re]
    calc |f u| = |(z ^ k - ζ ^ k).re| := by rw [hf_eq]
      _ ≤ ‖z ^ k - ζ ^ k‖ := Complex.abs_re_le_norm _
      _ ≤ (k : ℝ) * ‖z - ζ‖ := norm_pow_sub_pow_le_of_norm_le_one hz_norm hζ_norm k
      _ ≤ (k : ℝ) * (2 * θ ^ 2) := mul_le_mul_of_nonneg_left hdiff_norm hk_pos.le
      _ = 2 * w ^ 2 / (k : ℝ) := by dsimp only [θ]; field_simp [hk_pos.ne']
  rw [eval_cos_sphericalLegendrePoly_eq_integral_sphere hd, sphericalMehlerLimit_def hd2]
  have hint₁ : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
      (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ *
        ((u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩ : ℝ))) ^ k).re)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint₂ : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
      Real.cos (w * (u : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_sub hint₁ hint₂, ← Real.norm_eq_abs]
  calc ‖∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1, f u
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))‖
      ≤ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1, ‖f u‖
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1, (2 * w ^ 2 / (k : ℝ))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun u ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hf_bound u)
    _ = 2 * w ^ 2 / (k : ℝ) := by rw [integral_const, probReal_univ, one_smul]

end MehlerLimit

/-! ### 3. Uniform Gegenbauer Tail Bound for `4 ≤ d` -/

section GegenbauerTailBound

private lemma succ_mul_choose_real (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose a (k + 1) = a * Ring.choose (a - 1) k := by
  simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
    Ring.choose_smul_choose a (show 1 ≤ k + 1 by omega)

private lemma choose_step_cos_real (lam : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose (((k + 1 : ℕ) : ℝ) + lam - 1) (k + 1) =
      ((k : ℝ) + lam) * Ring.choose ((k : ℝ) + lam - 1) k := by
  have h := succ_mul_choose_real ((k : ℝ) + lam) k
  rwa [show ((k + 1 : ℕ) : ℝ) + lam - 1 = (k : ℝ) + lam by push_cast; ring]

private lemma choose_add_sub_one_pos_of_pos {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    0 < Ring.choose ((j : ℝ) + lam - 1) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := choose_step_cos_real lam j
    have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (j : ℝ) + lam := by positivity
    nlinarith

private lemma choose_add_sub_one_mono {lam : ℝ} (hlam : 1 ≤ lam) :
    Monotone (fun j : ℕ ↦ Ring.choose ((j : ℝ) + lam - 1) j) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  have hstep := choose_step_cos_real lam j
  have hlam_pos : 0 < lam := by linarith
  have hpos := choose_add_sub_one_pos_of_pos hlam_pos j
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hle : ((j : ℝ) + 1) * Ring.choose ((j : ℝ) + lam - 1) j ≤
      ((j : ℝ) + 1) * Ring.choose (((j + 1 : ℕ) : ℝ) + lam - 1) (j + 1) := by
    rw [hstep]
    exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
  exact le_of_mul_le_mul_left hle h1

private lemma abel_sum_part (a : ℕ → ℝ) (s : ℕ → ℂ) (hs0 : s 0 = 0) (k : ℕ) :
    ∑ j ∈ range (k + 1), (a j : ℂ) * (s (j + 1) - s j) =
      (a k : ℂ) * s (k + 1) + ∑ j ∈ range k, ((a j - a (j + 1) : ℝ) : ℂ) * s (j + 1) := by
  induction k with
  | zero => simp [hs0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

private lemma geom_sum_exp_bound (θ : ℝ) (hθ : θ ∈ Set.Ioc 0 (Real.pi / 2)) (j : ℕ) :
    ‖∑ i ∈ range j, Complex.exp (-2 * Complex.I * (i : ℂ) * (θ : ℂ))‖ ≤ 1 / Real.sin θ := by
  set r : ℂ := Complex.exp (-2 * Complex.I * (θ : ℂ))
  have hr_sum : (∑ i ∈ range j, Complex.exp (-2 * Complex.I * (i : ℂ) * (θ : ℂ))) * (1 - r) =
      1 - r ^ j := by
    have hpow : ∀ i : ℕ, Complex.exp (-2 * Complex.I * (i : ℂ) * (θ : ℂ)) = r ^ i := fun i ↦ by
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hpow]
    exact geom_sum_mul_neg r j
  have h1r : 1 - r = Complex.exp (-Complex.I * (θ : ℂ)) *
      (2 * Complex.I * (Real.sin θ : ℂ)) := by
    dsimp only [r]
    rw [show -2 * Complex.I * (θ : ℂ) = (-Complex.I * (θ : ℂ)) + (-Complex.I * (θ : ℂ)) by ring,
      Complex.exp_add]
    have hmul : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 by ring,
        Complex.exp_zero]
    calc 1 - Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))
        = Complex.exp (-Complex.I * (θ : ℂ)) *
            (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) := by
          rw [mul_sub, hmul]
      _ = Complex.exp (-Complex.I * (θ : ℂ)) * (2 * Complex.I * (Real.sin θ : ℂ)) := by
          congr 1
          rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
            show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
          push_cast; ring
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hnorm_1r : ‖1 - r‖ = 2 * Real.sin θ := by
    rw [h1r, norm_mul, show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
  have hnorm_rj : ‖1 - r ^ j‖ ≤ 2 := by
    have hr1 : ‖r‖ = 1 := by
      dsimp only [r]
      rw [show -2 * Complex.I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    calc ‖1 - r ^ j‖ ≤ ‖(1 : ℂ)‖ + ‖r ^ j‖ := norm_sub_le 1 (r ^ j)
      _ = 1 + ‖r‖ ^ j := by simp [norm_pow]
      _ = 2 := by rw [hr1, one_pow]; norm_num
  have hmul_norm := congrArg norm hr_sum
  rw [norm_mul, hnorm_1r] at hmul_norm
  have h2sin_pos : 0 < 2 * Real.sin θ := by linarith
  rw [le_div_iff₀ hsin_pos]
  nlinarith [hmul_norm, hnorm_rj]

/-- **Uniform Gegenbauer tail bound** for `4 ≤ d`: for `1 ≤ k` and `θ ∈ (0, π / 2]`,
`|(sphericalLegendrePoly d k).eval (cos θ)| ≤ 6 π exp((d - 4) / 2) / (k θ)`. -/
theorem abs_eval_cos_sphericalLegendrePoly_le_of_four_le {d : ℕ} (hd : 4 ≤ d) {k : ℕ}
    (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    |(MvPolynomial.sphericalLegendrePoly d k).eval (Real.cos θ)| ≤
      6 * Real.pi * Real.exp (((d : ℝ) - 4) / 2) / ((k : ℝ) * θ) := by
  set lam : ℝ := ((d : ℝ) - 2) / 2
  have hlam : 1 ≤ lam := by
    dsimp only [lam]
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlam_pos : 0 < lam := by linarith
  let c : ℕ → ℝ := fun j ↦ Ring.choose ((j : ℝ) + lam - 1) j
  let a : ℕ → ℝ := fun j ↦ c j * c (k - j)
  have hc_pos : ∀ j, 0 < c j := choose_add_sub_one_pos_of_pos hlam_pos
  have hc_mono : Monotone c := choose_add_sub_one_mono hlam
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ mul_nonneg (hc_pos j).le (hc_pos (k - j)).le
  have ha_step (j : ℕ) (hj : j < k) :
      ((j : ℝ) + 1) * ((k - j : ℕ) : ℝ) * (a (j + 1) - a j) =
        (lam - 1) * ((k : ℝ) - 1 - 2 * (j : ℝ)) * c j * c (k - (j + 1)) := by
    have hk_eq : k - j = (k - (j + 1)) + 1 := by omega
    have hstep₁ : ((j : ℝ) + 1) * c (j + 1) = ((j : ℝ) + lam) * c j := choose_step_cos_real lam j
    have hstep₂ : ((k - j : ℕ) : ℝ) * c (k - j) =
        (((k - (j + 1) : ℕ) : ℝ) + lam) * c (k - (j + 1)) := by
      have h := choose_step_cos_real lam (k - (j + 1))
      rwa [show ((k - (j + 1) : ℕ) : ℝ) + 1 = ((k - j : ℕ) : ℝ) by exact_mod_cast hk_eq.symm,
        ← hk_eq] at h
    have hk_cast : ((k - (j + 1) : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) - 1 := by
      have : (k - (j + 1) : ℕ) + (j + 1) = k := by omega
      have h' : ((k - (j + 1) : ℕ) : ℝ) + ((j : ℝ) + 1) = (k : ℝ) := by exact_mod_cast this
      linarith
    have hkj_cast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
      have : (k - j : ℕ) + j = k := by omega
      have h' : ((k - j : ℕ) : ℝ) + (j : ℝ) = (k : ℝ) := by exact_mod_cast this
      linarith
    dsimp only [a]
    calc ((j : ℝ) + 1) * ((k - j : ℕ) : ℝ) * (c (j + 1) * c (k - (j + 1)) - c j * c (k - j))
        = (((j : ℝ) + 1) * c (j + 1)) * ((k - j : ℕ) : ℝ) * c (k - (j + 1)) -
            ((j : ℝ) + 1) * c j * (((k - j : ℕ) : ℝ) * c (k - j)) := by ring
      _ = (((j : ℝ) + lam) * c j) * ((k - j : ℕ) : ℝ) * c (k - (j + 1)) -
            ((j : ℝ) + 1) * c j * ((((k - (j + 1) : ℕ) : ℝ) + lam) * c (k - (j + 1))) := by
          rw [hstep₁, hstep₂]
      _ = (((j : ℝ) + lam) * ((k - j : ℕ) : ℝ) -
            ((j : ℝ) + 1) * (((k - (j + 1) : ℕ) : ℝ) + lam)) * c j * c (k - (j + 1)) := by ring
      _ = (lam - 1) * ((k : ℝ) - 1 - 2 * (j : ℝ)) * c j * c (k - (j + 1)) := by
          rw [hk_cast, hkj_cast]; ring
  have ha_inc {j : ℕ} (hj : j < k / 2) : a j ≤ a (j + 1) := by
    have hjk : j < k := by omega
    have hpos_coef : 0 < ((j : ℝ) + 1) * ((k - j : ℕ) : ℝ) :=
      mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))
    have hdiff : 0 ≤ (k : ℝ) - 1 - 2 * (j : ℝ) := by
      have : 2 * j + 1 ≤ k := by omega
      have : 2 * (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hrhs : 0 ≤ (lam - 1) * ((k : ℝ) - 1 - 2 * (j : ℝ)) * c j * c (k - (j + 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hdiff) (hc_pos j).le)
        (hc_pos (k - (j + 1))).le
    rw [← ha_step j hjk] at hrhs
    have : 0 ≤ a (j + 1) - a j := nonneg_of_mul_nonneg_right hrhs hpos_coef
    linarith
  have ha_dec {j : ℕ} (hj₁ : k / 2 ≤ j) (hj₂ : j < k) : a (j + 1) ≤ a j := by
    have hpos_coef : 0 < ((j : ℝ) + 1) * ((k - j : ℕ) : ℝ) :=
      mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))
    have hdiff : (k : ℝ) - 1 - 2 * (j : ℝ) ≤ 0 := by
      have : k ≤ 2 * j + 1 := by omega
      have : (k : ℝ) ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hrhs : (lam - 1) * ((k : ℝ) - 1 - 2 * (j : ℝ)) * c j * c (k - (j + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hdiff)
          (hc_pos j).le)
        (hc_pos (k - (j + 1))).le
    rw [← ha_step j hj₂] at hrhs
    have : a (j + 1) - a j ≤ 0 := nonpos_of_mul_nonpos_right hrhs hpos_coef
    linarith
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_sum : (Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ) =
      (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
        ∑ j ∈ range (k + 1), (a j : ℂ) * Complex.exp (-2 * Complex.I * (j : ℂ) * (θ : ℂ))).re := by
    rw [Polynomial.gegenbauerPoly_eval_cos_eq_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
        ((a j : ℂ) * Complex.exp (-2 * Complex.I * (j : ℂ) * (θ : ℂ))) =
        (a j : ℂ) * Complex.exp ((((k : ℤ) - 2 * (j : ℤ)) * θ : ℝ) * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  let s : ℕ → ℂ := fun j ↦ ∑ i ∈ range j, Complex.exp (-2 * Complex.I * (i : ℂ) * (θ : ℂ))
  have hs0 : s 0 = 0 := by simp [s]
  have hs_diff (j : ℕ) : s (j + 1) - s j = Complex.exp (-2 * Complex.I * (j : ℂ) * (θ : ℂ)) := by
    dsimp only [s]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  have habs_geg : |(Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ)| ≤
      2 * a (k / 2) / Real.sin θ := by
    rw [hcos_sum]
    have hsum_eq : ∑ j ∈ range (k + 1), (a j : ℂ) *
          Complex.exp (-2 * Complex.I * (j : ℂ) * (θ : ℂ)) =
        (a k : ℂ) * s (k + 1) + ∑ j ∈ range k, ((a j - a (j + 1) : ℝ) : ℂ) * s (j + 1) := by
      simp_rw [← hs_diff]
      exact abel_sum_part a s hs0 k
    have hvar : a k + ∑ j ∈ range k, |a j - a (j + 1)| = 2 * a (k / 2) - a 0 := by
      have hm : k / 2 ≤ k := Nat.div_le_self k 2
      have hk_split : k = k / 2 + (k - k / 2) := (Nat.add_sub_of_le hm).symm
      rw [hk_split, Finset.sum_range_add]
      have h1 : ∑ j ∈ range (k / 2), |a j - a (j + 1)| = a (k / 2) - a 0 := by
        have hcongr : ∑ j ∈ range (k / 2), |a j - a (j + 1)| =
            ∑ j ∈ range (k / 2), (a (j + 1) - a j) :=
          Finset.sum_congr rfl fun j hj ↦ abs_sub_comm (a j) (a (j + 1)) ▸
            abs_of_nonneg (sub_nonneg.mpr (ha_inc (Finset.mem_range.mp hj)))
        rw [hcongr, Finset.sum_range_sub a (k / 2)]
      have h2 : ∑ j ∈ range (k - k / 2), |a (k / 2 + j) - a (k / 2 + j + 1)| =
          a (k / 2) - a k := by
        have hcongr : ∑ j ∈ range (k - k / 2), |a (k / 2 + j) - a (k / 2 + j + 1)| =
            ∑ j ∈ range (k - k / 2), (a (k / 2 + j) - a (k / 2 + j + 1)) := by
          refine Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg (sub_nonneg.mpr ?_)
          exact ha_dec (by omega) (by have := Finset.mem_range.mp hj; omega)
        rw [hcongr]
        have htel := Finset.sum_range_sub' (fun j ↦ a (k / 2 + j)) (k - k / 2)
        simpa [add_assoc, ← hk_split] using htel
      rw [h1, h2, ← hk_split]
      ring
    calc |(Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
            ∑ j ∈ range (k + 1), (a j : ℂ) * Complex.exp (-2 * Complex.I * (j : ℂ) * (θ : ℂ))).re|
        ≤ ‖Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
            ∑ j ∈ range (k + 1), (a j : ℂ) * Complex.exp (-2 * Complex.I * (j : ℂ) * (θ : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖∑ j ∈ range (k + 1), (a j : ℂ) *
            Complex.exp (-2 * Complex.I * (j : ℂ) * (θ : ℂ))‖ := by
          rw [norm_mul, show Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      _ ≤ ‖(a k : ℂ) * s (k + 1)‖ +
            ‖∑ j ∈ range k, ((a j - a (j + 1) : ℝ) : ℂ) * s (j + 1)‖ := by
          rw [hsum_eq]; exact norm_add_le _ _
      _ ≤ a k * (1 / Real.sin θ) + ∑ j ∈ range k, |a j - a (j + 1)| * (1 / Real.sin θ) := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg k)]
            exact mul_le_mul_of_nonneg_left (geom_sum_exp_bound θ hθ (k + 1)) (ha_nonneg k)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (geom_sum_exp_bound θ hθ (j + 1)) (abs_nonneg _)
      _ = (a k + ∑ j ∈ range k, |a j - a (j + 1)|) / Real.sin θ := by
          rw [← Finset.sum_mul, ← add_mul, mul_one_div]
      _ = (2 * a (k / 2) - a 0) / Real.sin θ := by rw [hvar]
      _ ≤ 2 * a (k / 2) / Real.sin θ := by
          exact div_le_div_of_nonneg_right (by linarith [ha_nonneg 0]) hsin_pos.le
  have heval1 : (Polynomial.gegenbauerPoly ℝ lam k).eval 1 = ∑ j ∈ range (k + 1), a j := by
    have h := Polynomial.gegenbauerPoly_eval_cos_eq_sum lam k 0
    simpa [Real.cos_zero] using h
  have heval1_pos : 0 < (Polynomial.gegenbauerPoly ℝ lam k).eval 1 :=
    Polynomial.eval_one_gegenbauerPoly_pos hlam_pos k
  have ham_div : a (k / 2) / (Polynomial.gegenbauerPoly ℝ lam k).eval 1 ≤
      6 * Real.exp (lam - 1) / (k : ℝ) := by
    by_cases hk6 : k < 6
    · have ha_le : a (k / 2) ≤ (Polynomial.gegenbauerPoly ℝ lam k).eval 1 := by
        rw [heval1]
        exact Finset.single_le_sum (fun j _ ↦ ha_nonneg j)
          (Finset.mem_range.mpr (by omega))
      have hexp : 1 ≤ Real.exp (lam - 1) := Real.one_le_exp (by linarith)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk_le : (k : ℝ) ≤ 6 := by exact_mod_cast hk6.le
      calc a (k / 2) / (Polynomial.gegenbauerPoly ℝ lam k).eval 1
          ≤ 1 := (div_le_one heval1_pos).mpr ha_le
        _ ≤ 6 / (k : ℝ) := (one_le_div hk_pos).mpr hk_le
        _ ≤ 6 * Real.exp (lam - 1) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hk_pos.le
    · push Not at hk6
      have hc_ratio (j : ℕ) (hj₁ : k / 3 ≤ j) (hj₂ : j ≤ k / 2) :
          c (k / 2) ≤ Real.exp (lam - 1) * c j := by
        have hstep_exp (i : ℕ) (hi : k / 3 ≤ i) :
            c (i + 1) ≤ Real.exp ((lam - 1) / ((k / 3 + 1 : ℕ) : ℝ)) * c i := by
          have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
          have hk3_le : ((k / 3 + 1 : ℕ) : ℝ) ≤ (i : ℝ) + 1 := by
            have : k / 3 + 1 ≤ i + 1 := by omega
            exact_mod_cast this
          have hk3_pos : (0 : ℝ) < ((k / 3 + 1 : ℕ) : ℝ) := by positivity
          have hfrac : (i : ℝ) + lam = ((i : ℝ) + 1) * (1 + (lam - 1) / ((i : ℝ) + 1)) := by
            field_simp [hi1_pos.ne']; ring
          have hstep_c := choose_step_cos_real lam i
          have hdiv : c (i + 1) = (1 + (lam - 1) / ((i : ℝ) + 1)) * c i := by
            apply mul_left_cancel₀ hi1_pos.ne'
            calc ((i : ℝ) + 1) * c (i + 1)
                = ((i : ℝ) + lam) * c i := hstep_c
              _ = ((i : ℝ) + 1) * ((1 + (lam - 1) / ((i : ℝ) + 1)) * c i) := by
                  rw [hfrac]; ring
          rw [hdiv]
          refine mul_le_mul_of_nonneg_right ?_ (hc_pos i).le
          calc 1 + (lam - 1) / ((i : ℝ) + 1)
              ≤ 1 + (lam - 1) / ((k / 3 + 1 : ℕ) : ℝ) := by
                have hlam1_nn : 0 ≤ lam - 1 := by linarith
                gcongr
            _ ≤ Real.exp ((lam - 1) / ((k / 3 + 1 : ℕ) : ℝ)) := by
                linarith [Real.add_one_le_exp ((lam - 1) / ((k / 3 + 1 : ℕ) : ℝ))]
        have hrec : ∀ t : ℕ, k / 3 ≤ j →
            c (j + t) ≤ Real.exp ((t : ℝ) * ((lam - 1) / ((k / 3 + 1 : ℕ) : ℝ))) * c j := by
          intro t _
          induction t with
          | zero => simp
          | succ t ih =>
            calc c (j + (t + 1)) = c ((j + t) + 1) := by rw [add_assoc]
              _ ≤ Real.exp ((lam - 1) / ((k / 3 + 1 : ℕ) : ℝ)) * c (j + t) :=
                  hstep_exp (j + t) (by omega)
              _ ≤ Real.exp ((lam - 1) / ((k / 3 + 1 : ℕ) : ℝ)) *
                    (Real.exp ((t : ℝ) * ((lam - 1) / ((k / 3 + 1 : ℕ) : ℝ))) * c j) :=
                  mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
              _ = Real.exp (((t + 1 : ℕ) : ℝ) * ((lam - 1) / ((k / 3 + 1 : ℕ) : ℝ))) * c j := by
                  rw [← mul_assoc, ← Real.exp_add]
                  congr 2; push_cast; ring
        have hjt := hrec (k / 2 - j) hj₁
        rw [Nat.add_sub_of_le hj₂] at hjt
        refine hjt.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hc_pos j).le)
        have hle_den : ((k / 2 - j : ℕ) : ℝ) ≤ ((k / 3 + 1 : ℕ) : ℝ) := by
          have : k / 2 - j ≤ k / 3 + 1 := by omega
          exact_mod_cast this
        have hk3_pos : (0 : ℝ) < ((k / 3 + 1 : ℕ) : ℝ) := by positivity
        calc ((k / 2 - j : ℕ) : ℝ) * ((lam - 1) / ((k / 3 + 1 : ℕ) : ℝ))
            ≤ ((k / 3 + 1 : ℕ) : ℝ) * ((lam - 1) / ((k / 3 + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hle_den (div_nonneg (by linarith) hk3_pos.le)
          _ = lam - 1 := mul_div_cancel₀ _ hk3_pos.ne'
      have ha_mid_le :
          ∀ j ∈ Finset.Icc (k / 3) (k / 2), a (k / 2) ≤ Real.exp (lam - 1) * a j := by
        intro j hj
        obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
        have hcj : c (k / 2) ≤ Real.exp (lam - 1) * c j := hc_ratio j hj₁ hj₂
        have hck : c (k - k / 2) ≤ c (k - j) := hc_mono (by omega)
        calc a (k / 2) = c (k / 2) * c (k - k / 2) := rfl
          _ ≤ (Real.exp (lam - 1) * c j) * c (k - j) :=
              mul_le_mul hcj hck (hc_pos _).le (mul_nonneg (Real.exp_pos _).le (hc_pos _).le)
          _ = Real.exp (lam - 1) * a j := by dsimp only [a]; ring
      have hsum_icc : ((k / 2 + 1 - k / 3 : ℕ) : ℝ) * a (k / 2) ≤
          Real.exp (lam - 1) * (Polynomial.gegenbauerPoly ℝ lam k).eval 1 := by
        have hcard : (Finset.Icc (k / 3) (k / 2)).card = k / 2 + 1 - k / 3 := by
          rw [Nat.card_Icc]
        calc ((k / 2 + 1 - k / 3 : ℕ) : ℝ) * a (k / 2)
            = ∑ _j ∈ Finset.Icc (k / 3) (k / 2), a (k / 2) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.Icc (k / 3) (k / 2), Real.exp (lam - 1) * a j :=
              Finset.sum_le_sum ha_mid_le
          _ = Real.exp (lam - 1) * ∑ j ∈ Finset.Icc (k / 3) (k / 2), a j := by
              rw [← Finset.mul_sum]
          _ ≤ Real.exp (lam - 1) * (Polynomial.gegenbauerPoly ℝ lam k).eval 1 := by
              rw [heval1]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
                (Real.exp_pos _).le
              · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
              · intro j _ _; exact ha_nonneg j
      have hk_count : (k : ℝ) ≤ 6 * ((k / 2 + 1 - k / 3 : ℕ) : ℝ) := by
        have : k ≤ 6 * (k / 2 + 1 - k / 3) := by omega
        exact_mod_cast this
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hcount_pos : (0 : ℝ) < ((k / 2 + 1 - k / 3 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      calc a (k / 2) / (Polynomial.gegenbauerPoly ℝ lam k).eval 1
          ≤ Real.exp (lam - 1) / ((k / 2 + 1 - k / 3 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ heval1_pos hcount_pos]; linarith
        _ ≤ Real.exp (lam - 1) * 6 / (k : ℝ) := by
            rw [div_le_div_iff₀ hcount_pos hk_pos]
            nlinarith [Real.exp_pos (lam - 1)]
        _ = 6 * Real.exp (lam - 1) / (k : ℝ) := by ring
  have hjord : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ.1.le hθ.2
  have hlam1_eq : lam - 1 = ((d : ℝ) - 4) / 2 := by dsimp only [lam]; ring
  rw [MvPolynomial.eval_sphericalLegendrePoly_eq_div, abs_div,
    abs_of_pos heval1_pos]
  calc |(Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ)| /
        (Polynomial.gegenbauerPoly ℝ lam k).eval 1
      ≤ (2 * a (k / 2) / Real.sin θ) / (Polynomial.gegenbauerPoly ℝ lam k).eval 1 :=
        div_le_div_of_nonneg_right habs_geg heval1_pos.le
    _ = 2 / Real.sin θ * (a (k / 2) / (Polynomial.gegenbauerPoly ℝ lam k).eval 1) := by ring
    _ ≤ (Real.pi / θ) * (6 * Real.exp (lam - 1) / (k : ℝ)) := by
        refine mul_le_mul ?_ ham_div (div_nonneg (ha_nonneg _) heval1_pos.le)
          (div_nonneg Real.pi_pos.le hθ.1.le)
        rw [div_le_div_iff₀ hsin_pos hθ.1]
        have : 2 * θ ≤ Real.pi * Real.sin θ := by
          have := mul_le_mul_of_nonneg_left hjord Real.pi_pos.le
          have hpi : Real.pi * (2 / Real.pi * θ) = 2 * θ := by field_simp [Real.pi_ne_zero]
          linarith
        exact this
    _ = 6 * Real.pi * Real.exp (((d : ℝ) - 4) / 2) / ((k : ℝ) * θ) := by
        rw [hlam1_eq]; ring

end GegenbauerTailBound

end Papers.arxiv_2608_01404
