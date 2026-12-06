module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Otten, Nam Nguyen, Thomas Watts,
   "Preservation of Positive-Definiteness by Bernstein Operators on the Circle",
   arXiv:2608.04836, https://arxiv.org/abs/2608.04836v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04836.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Circle.AddCircle

/-!
# Bochner–Schoenberg Characterization of Positive-Definite Isotropic Kernels on $S^1$

Proves the Bochner–Schoenberg equivalence stated in Definition 1.1 of
Otten, Nguyen, and Watts (`arXiv:2608.04836v1`):

- `Papers.arxiv_2608_04836.cosineCoeffPi_nonneg_of_isPositiveDefiniteOnCircle`: every cosine
  coefficient $b_m = \frac{2}{\pi}\int_0^\pi f(x)\cos(mx)\,dx$ of a positive-definite isotropic
  kernel on $S^1$ is nonnegative.
- `Papers.arxiv_2608_04836.summable_cosineCoeffPi_of_isPositiveDefiniteOnCircle`: the sequence
  $(b_m)_{m \ge 0}$ is summable (proved via Fejér-kernel Cesàro bounds on `AddCircle (2 * π)`).
- `Papers.arxiv_2608_04836.isPositiveDefiniteOnCircle_iff_cosineSeries`:
  `IsPositiveDefiniteOnCircle f` holds if and only if $f$ admits a uniformly convergent cosine
  series $f(x) = \frac{b_0}{2} + \sum_{m=1}^\infty b_m \cos(mx)$ on $[0, \pi]$ with $b_m \ge 0$
  and $\sum_{m=0}^\infty b_m < \infty$.

## Source correspondence

* `main.tex` (`arXiv:2608.04836v1`):
  - `\label{def:pd-circle}`: `isPositiveDefiniteOnCircle_iff_cosineSeries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04836

open scoped ComplexConjugate Real
open Complex Filter MeasureTheory Set Topology

private lemma cos_nat_mul_geodesicDist (m : ℕ) (x y : Circle) :
    Real.cos ((m : ℝ) * Circle.geodesicDist x y) =
      ((y : ℂ) ^ m * star ((x : ℂ) ^ m)).re := by
  set z : Circle := y * x⁻¹
  have hre1 : (z : ℂ).re = Real.cos (Circle.geodesicDist x y) := by
    have hre : (z : ℂ).re = Real.cos |Complex.arg (z : ℂ)| := by
      rw [Real.cos_abs, Complex.cos_arg z.coe_ne_zero, z.norm_coe, div_one]
    rw [Circle.geodesicDist_eq_abs_arg_div, hre]
  have hpow : ((z ^ m : Circle) : ℂ).re = Real.cos ((m : ℝ) * Circle.geodesicDist x y) := by
    set θ : ℝ := Complex.arg (z : ℂ)
    have hθ : Circle.exp θ = z := by
      refine Subtype.ext ?_
      simpa [Circle.coe_exp, z.norm_coe] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    have harg : Real.cos θ = Real.cos (Circle.geodesicDist x y) := by
      rw [← hre1, ← hθ]
      simp [Circle.coe_exp]
    have hcos_mul : Real.cos ((m : ℝ) * θ) =
        Real.cos ((m : ℝ) * Circle.geodesicDist x y) := by
      rw [Circle.geodesicDist_eq_abs_arg_div]
      change Real.cos ((m : ℝ) * θ) = Real.cos ((m : ℝ) * |θ|)
      rcases le_total 0 θ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, mul_neg, Real.cos_neg]
    rw [← hcos_mul, ← hθ, ← Circle.exp_nsmul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    simp [nsmul_eq_mul, mul_comm]
  have hz_pow : ((z ^ m : Circle) : ℂ) = (y : ℂ) ^ m * star ((x : ℂ) ^ m) := by
    simp only [z, mul_pow, Circle.coe_mul, Circle.coe_pow, Circle.coe_inv_eq_conj,
      Complex.star_def, map_pow]
  rw [← hpow, hz_pow]

private lemma posSemidef_cos_geodesicDist (m : ℕ) {N : ℕ} (z : Fin N → Circle) :
    Matrix.PosSemidef (Matrix.of
      fun p q : Fin N ↦ Real.cos ((m : ℝ) * Circle.geodesicDist (z p) (z q))) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext p q
    simp [Circle.geodesicDist_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, cos_nat_mul_geodesicDist]
    let S : ℂ := ∑ p : Fin N, (v p : ℂ) * (z p : ℂ) ^ m
    have hsum :
        (∑ p : Fin N, v p * ∑ q : Fin N,
          ((z q : ℂ) ^ m * star ((z p : ℂ) ^ m)).re * v q) =
          Complex.normSq S := by
      have hre : (∑ p : Fin N, v p * ∑ q : Fin N,
          ((z q : ℂ) ^ m * star ((z p : ℂ) ^ m)).re * v q) =
          (S * star S).re := by
        simp only [S, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
          Finset.sum_mul, Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        ring
      rw [hre, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hsum]
    exact Complex.normSq_nonneg S

private lemma geodesicDist_exp_one (θ : ℝ) (h0 : 0 ≤ θ) (h2 : θ ≤ 2 * Real.pi) :
    Circle.geodesicDist (Circle.exp θ) 1 = min θ (2 * Real.pi - θ) := by
  rw [Circle.geodesicDist_one_right]
  rcases le_or_gt θ Real.pi with hπ | hπ
  · have harg : Complex.arg ((Circle.exp θ : Circle) : ℂ) = θ :=
      Circle.arg_exp (by linarith [Real.pi_pos]) hπ
    rw [harg, abs_of_nonneg h0, min_eq_left (by linarith)]
  · have hexp : Circle.exp θ = Circle.exp (θ - 2 * Real.pi) := by
      rw [Circle.exp_sub, Circle.exp_two_pi, div_one]
    have harg : Complex.arg ((Circle.exp θ : Circle) : ℂ) = θ - 2 * Real.pi := by
      rw [hexp]
      exact Circle.arg_exp (by linarith) (by linarith)
    rw [harg, abs_of_nonpos (by linarith), neg_sub, min_eq_right (by linarith)]

private lemma continuousOn_evenLift {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 Real.pi)) :
    ContinuousOn (fun θ ↦ f (min θ (2 * Real.pi - θ))) (Set.Icc 0 (2 * Real.pi)) := by
  have hmin : ContinuousOn (fun θ : ℝ ↦ min θ (2 * Real.pi - θ))
      (Set.Icc 0 (2 * Real.pi)) :=
    (continuous_id.min (continuous_const.sub continuous_id)).continuousOn
  have hmaps : MapsTo (fun θ : ℝ ↦ min θ (2 * Real.pi - θ)) (Set.Icc 0 (2 * Real.pi))
      (Set.Icc 0 Real.pi) := fun θ hθ ↦ ⟨le_min hθ.1 (by linarith [hθ.2]), by
    rcases le_total θ Real.pi with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)⟩
  exact hf.comp hmin hmaps

private lemma integral_even_two_pi (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 Real.pi)) (m : ℕ) :
    (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (min θ (2 * Real.pi - θ)) * Real.cos ((m : ℝ) * θ) =
      cosineCoeffPi f m / 2 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hint_total : IntervalIntegrable
      (fun θ ↦ f (min θ (2 * Real.pi - θ)) * Real.cos ((m : ℝ) * θ)) volume 0 (2 * Real.pi) :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith [hpi]) ((continuousOn_evenLift hf).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  have hu0 : (0 : ℝ) ∈ Set.uIcc 0 (2 * Real.pi) := Set.left_mem_uIcc
  have hu2 : 2 * Real.pi ∈ Set.uIcc 0 (2 * Real.pi) := Set.right_mem_uIcc
  have hupi : Real.pi ∈ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le (by linarith [hpi])]
    exact ⟨by linarith [hpi], by linarith [hpi]⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_total.mono_set (Set.uIcc_subset_uIcc hu0 hupi))
    (hint_total.mono_set (Set.uIcc_subset_uIcc hupi hu2))
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, f (min θ (2 * Real.pi - θ)) * Real.cos ((m : ℝ) * θ) =
      ∫ x in (0 : ℝ)..Real.pi, f x * Real.cos ((m : ℝ) * x) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hpi.le] at hθ
    rw [min_eq_left (by linarith [hθ.2])]
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), f (min θ (2 * Real.pi - θ)) * Real.cos ((m : ℝ) * θ) =
      ∫ x in (0 : ℝ)..Real.pi, f x * Real.cos ((m : ℝ) * x) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x ↦ f x * Real.cos ((m : ℝ) * x)) (2 * Real.pi) (a := Real.pi) (b := 2 * Real.pi)
    simp only [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    have heq : ∫ θ in Real.pi..(2 * Real.pi),
        f (min θ (2 * Real.pi - θ)) * Real.cos ((m : ℝ) * θ) =
        ∫ θ in Real.pi..(2 * Real.pi),
          f (2 * Real.pi - θ) * Real.cos ((m : ℝ) * (2 * Real.pi - θ)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hθ
      rw [min_eq_right (by linarith [hθ.1])]
      congr 1
      have harg : (m : ℝ) * (2 * Real.pi - θ) = (m : ℤ) * (2 * Real.pi) - (m : ℝ) * θ := by
        push_cast; ring
      rw [harg, Real.cos_int_mul_two_pi_sub]
    rw [heq, hsub]
  rw [← hsplit, h1, h2, cosineCoeffPi_def]
  field_simp [hpi.ne']
  ring

private lemma integral_nonneg_of_left_riemann_nonneg {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 (2 * Real.pi)))
    (hriem : ∀ N : ℕ, 0 < N →
      0 ≤ ((2 * Real.pi) / (N : ℝ)) * ∑ r : Fin N, g (2 * Real.pi * (r : ℝ) / (N : ℝ))) :
    0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  let gIcc : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℝ) :=
    ⟨fun x ↦ g x, continuousOn_iff_continuous_domRestrict.mp hg⟩
  have hunif := CompactSpace.uniformContinuous_of_continuous gIcc.continuous
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have heps : 0 < ε / (2 * Real.pi) := div_pos hε h2pi
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hunif (ε / (2 * Real.pi)) heps
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((2 * Real.pi) / δ)
  have hN : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : 0 < (2 * Real.pi) / δ := div_pos h2pi hδ
    linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep_lt : (2 * Real.pi) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN_gt
    linarith
  let pts : ℕ → ℝ := fun r ↦ 2 * Real.pi * (r : ℝ) / (N : ℝ)
  have hpts_mem : ∀ r ≤ N, pts r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro r hr
    refine ⟨by dsimp only [pts]; positivity, ?_⟩
    dsimp only [pts]
    have hr' : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr
    calc 2 * Real.pi * (r : ℝ) / (N : ℝ) ≤ 2 * Real.pi * (N : ℝ) / (N : ℝ) := by gcongr
      _ = 2 * Real.pi := mul_div_cancel_right₀ _ hNpos.ne'
  have hint_piece : ∀ r < N, IntervalIntegrable g volume (pts r) (pts (r + 1)) := by
    intro r hr
    have hab : pts r ≤ pts (r + 1) := by
      dsimp only [pts]; gcongr; exact_mod_cast Nat.le_succ r
    exact ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.mono (Set.Icc_subset_Icc (hpts_mem r (by omega)).1 (hpts_mem (r + 1) (by omega)).2))
  have hsum_int :
      (∑ r ∈ Finset.range N, ∫ θ in pts r..pts (r + 1), g θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    have h0 : pts 0 = 0 := by simp [pts]
    have hN_eq : pts N = 2 * Real.pi := by
      dsimp only [pts]; exact mul_div_cancel_right₀ _ hNpos.ne'
    rw [← h0, ← hN_eq]
    exact intervalIntegral.sum_integral_adjacent_intervals fun r hr ↦ hint_piece r hr
  have hpiece : ∀ r ∈ Finset.range N,
      ((2 * Real.pi) / (N : ℝ)) * g (pts r) - (∫ θ in pts r..pts (r + 1), g θ) ≤
        ((2 * Real.pi) / (N : ℝ)) * (ε / (2 * Real.pi)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hlen : pts (r + 1) - pts r = (2 * Real.pi) / (N : ℝ) := by
      dsimp only [pts]; push_cast; ring
    have hab : pts r ≤ pts (r + 1) := by linarith [hlen, div_pos h2pi hNpos]
    have hconst : ((2 * Real.pi) / (N : ℝ)) * g (pts r) =
        ∫ _ in pts r..pts (r + 1), g (pts r) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_piece r hr)]
    calc ∫ θ in pts r..pts (r + 1), (g (pts r) - g θ)
        ≤ ∫ _ in pts r..pts (r + 1), (ε / (2 * Real.pi)) := by
          refine intervalIntegral.integral_mono_on hab
            (intervalIntegrable_const.sub (hint_piece r hr))
            intervalIntegrable_const fun θ hθ ↦ ?_
          have hdist : dist (⟨pts r, hpts_mem r (by omega)⟩ : Set.Icc (0 : ℝ) (2 * Real.pi))
              ⟨θ, ⟨(hpts_mem r (by omega)).1.trans hθ.1,
                hθ.2.trans (hpts_mem (r + 1) (by omega)).2⟩⟩ < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hθ.1), neg_sub]
            linarith [hθ.2, hlen, hstep_lt]
          have hbound := hδ_unif hdist
          rw [Real.dist_eq] at hbound
          exact (le_abs_self _).trans hbound.le
      _ = ((2 * Real.pi) / (N : ℝ)) * (ε / (2 * Real.pi)) := by
          rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
  have htot_diff :
      ((2 * Real.pi) / (N : ℝ)) * ∑ r : Fin N, g (pts r) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤ ε := by
    rw [Finset.mul_sum, ← hsum_int, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_sub_distrib]
    calc ∑ r : Fin N, (((2 * Real.pi) / (N : ℝ)) * g (pts r) - ∫ θ in pts r..pts (r + 1), g θ)
        ≤ ∑ _r : Fin N, ((2 * Real.pi) / (N : ℝ)) * (ε / (2 * Real.pi)) :=
          Finset.sum_le_sum fun r _ ↦ hpiece r (Finset.mem_range.mpr r.2)
      _ = (N : ℝ) * (((2 * Real.pi) / (N : ℝ)) * (ε / (2 * Real.pi))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ε := by field_simp [hNpos.ne', h2pi.ne']
  have hriem_N := hriem N hN
  linarith

/-- Every cosine coefficient of a positive-definite isotropic kernel on $S^1$ is nonnegative. -/
theorem cosineCoeffPi_nonneg_of_isPositiveDefiniteOnCircle {f : ℝ → ℝ}
    (hf : IsPositiveDefiniteOnCircle f) (m : ℕ) :
    0 ≤ cosineCoeffPi f m := by
  let g : ℝ → ℝ := fun θ ↦ f (min θ (2 * Real.pi - θ)) * Real.cos ((m : ℝ) * θ)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hg_cont : ContinuousOn g (Set.Icc 0 (2 * Real.pi)) :=
    (continuousOn_evenLift hf.1).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hriem_nonneg : ∀ N : ℕ, 0 < N →
      0 ≤ ((2 * Real.pi) / (N : ℝ)) * ∑ r : Fin N, g (2 * Real.pi * (r : ℝ) / (N : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have : NeZero N := ⟨hN.ne'⟩
    let z : Fin N → Circle := fun p ↦ Circle.exp (2 * Real.pi * (p : ℝ) / (N : ℝ))
    have hpsd := hf.2 N z
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    let c : Fin N → ℂ :=
      fun p ↦ Complex.exp (-Complex.I * (m : ℝ) * (2 * Real.pi * (p : ℝ) / (N : ℝ)))
    have hquad : 0 ≤ (∑ p : Fin N, ∑ q : Fin N,
        c p * star (c q) * (f (Circle.geodesicDist (z p) (z q)) : ℂ)).re := by
      have hre_vec := hpsd.2 (fun p : Fin N ↦ (c p).re)
      have him_vec := hpsd.2 (fun p : Fin N ↦ (c p).im)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply] at hre_vec him_vec
      have hid : (∑ p : Fin N, ∑ q : Fin N,
          c p * star (c q) * (f (Circle.geodesicDist (z p) (z q)) : ℂ)).re =
          (∑ p : Fin N,
            (c p).re * ∑ q : Fin N, f (Circle.geodesicDist (z p) (z q)) * (c q).re) +
          (∑ p : Fin N,
            (c p).im * ∑ q : Fin N, f (Circle.geodesicDist (z p) (z q)) * (c q).im) := by
        simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hid]
      linarith
    have hterm : ∀ p q : Fin N,
        (c p * star (c q) * (f (Circle.geodesicDist (z p) (z q)) : ℂ)).re =
          g (2 * Real.pi * ((p - q : Fin N) : ℕ) / (N : ℝ)) := by
      intro p q
      set r : Fin N := p - q
      have hr_val : (r : ℕ) = (N - (q : ℕ) + (p : ℕ)) % N := Fin.val_sub p q
      have hmod_int : ((p : ℤ) - (q : ℤ)) =
          ((r : ℕ) : ℤ) + (((p : ℤ) - (q : ℤ) - ((r : ℕ) : ℤ)) / N) * N := by
        have hdvd : (N : ℤ) ∣ ((p : ℤ) - (q : ℤ) - ((r : ℕ) : ℤ)) := by
          have hq_le : (q : ℕ) ≤ N := q.2.le
          have hmod_eq : ((p : ℤ) - (q : ℤ)) ≡ ((r : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
            rw [hr_val, Int.natCast_emod]
            have h1 : ((N - (q : ℕ) + (p : ℕ) : ℕ) : ℤ) =
                ((p : ℤ) - (q : ℤ)) + 1 * (N : ℤ) := by omega
            rw [h1, Int.ModEq, Int.add_mul_emod_self_right, Int.emod_emod]
          exact Int.modEq_iff_dvd.mp hmod_eq.symm
        linarith [Int.ediv_mul_cancel hdvd]
      set k : ℤ := ((p : ℤ) - (q : ℤ) - ((r : ℕ) : ℤ)) / N
      have hangle : 2 * Real.pi * ((p : ℝ) / (N : ℝ) - (q : ℝ) / (N : ℝ)) =
          2 * Real.pi * (r : ℝ) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
        have hcast : (p : ℝ) - (q : ℝ) = (r : ℝ) + (k : ℝ) * (N : ℝ) := by exact_mod_cast hmod_int
        calc 2 * Real.pi * ((p : ℝ) / (N : ℝ) - (q : ℝ) / (N : ℝ))
            = 2 * Real.pi * ((p : ℝ) - (q : ℝ)) / (N : ℝ) := by ring
          _ = 2 * Real.pi * ((r : ℝ) + (k : ℝ) * (N : ℝ)) / (N : ℝ) := by rw [hcast]
          _ = 2 * Real.pi * (r : ℝ) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
              field_simp [hNpos.ne']
      have hz_quot : z p * (z q)⁻¹ = Circle.exp (2 * Real.pi * (r : ℝ) / (N : ℝ)) := by
        dsimp only [z]
        rw [← div_eq_mul_inv, ← Circle.exp_sub]
        have hsub : 2 * Real.pi * (p : ℝ) / (N : ℝ) - 2 * Real.pi * (q : ℝ) / (N : ℝ) =
            2 * Real.pi * (r : ℝ) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
          convert hangle using 1
          ring
        rw [hsub, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      have hdist : Circle.geodesicDist (z p) (z q) =
          min (2 * Real.pi * (r : ℝ) / (N : ℝ))
            (2 * Real.pi - 2 * Real.pi * (r : ℝ) / (N : ℝ)) := by
        rw [← Circle.geodesicDist_mul_right (z p) (z q) (z q)⁻¹, mul_inv_cancel, hz_quot]
        apply geodesicDist_exp_one
        · positivity
        · have hr_le : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast r.2.le
          calc 2 * Real.pi * (r : ℝ) / (N : ℝ) ≤ 2 * Real.pi * (N : ℝ) / (N : ℝ) := by gcongr
            _ = 2 * Real.pi := mul_div_cancel_right₀ _ hNpos.ne'
      have hc_prod : (c p * star (c q)).re =
          Real.cos ((m : ℝ) * (2 * Real.pi * (r : ℝ) / (N : ℝ))) := by
        have harg_p : -Complex.I * (m : ℝ) * (2 * Real.pi * (p : ℝ) / (N : ℝ)) =
            ((-( (m : ℝ) * (2 * Real.pi * (p : ℝ) / (N : ℝ)) ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have harg_q : -Complex.I * (m : ℝ) * (2 * Real.pi * (q : ℝ) / (N : ℝ)) =
            ((-( (m : ℝ) * (2 * Real.pi * (q : ℝ) / (N : ℝ)) ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have hstar_cq : star (c q) =
            Complex.exp ((((m : ℝ) * (2 * Real.pi * (q : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
          dsimp only [c]
          rw [harg_q, Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, ofReal_neg]
          ring
        dsimp only [c]
        rw [harg_p, hstar_cq, ← Complex.exp_add]
        have hsum_arg :
            ((-( (m : ℝ) * (2 * Real.pi * (p : ℝ) / (N : ℝ)) ) : ℝ) : ℂ) * Complex.I +
              (((m : ℝ) * (2 * Real.pi * (q : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I =
            ((-((m : ℝ) * (2 * Real.pi * (r : ℝ) / (N : ℝ)) +
              (m * k : ℤ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
          push_cast
          have hmul_real : (m : ℝ) * (2 * Real.pi * ((p : ℝ) / (N : ℝ) - (q : ℝ) / (N : ℝ))) =
              (m : ℝ) * (2 * Real.pi * (r : ℝ) / (N : ℝ) + (k : ℝ) * (2 * Real.pi)) :=
            congrArg ((m : ℝ) * ·) hangle
          have hmul_m : (m : ℂ) * (2 * Real.pi * ((p : ℂ) / (N : ℂ) - (q : ℂ) / (N : ℂ))) =
              (m : ℂ) * (2 * Real.pi * (r : ℂ) / (N : ℂ) + (k : ℂ) * (2 * Real.pi)) := by
            calc (m : ℂ) * (2 * Real.pi * ((p : ℂ) / (N : ℂ) - (q : ℂ) / (N : ℂ)))
                = (((m : ℝ) *
                    (2 * Real.pi * ((p : ℝ) / (N : ℝ) - (q : ℝ) / (N : ℝ))) : ℝ) : ℂ) := by
                  push_cast; ring
              _ = (((m : ℝ) *
                    (2 * Real.pi * (r : ℝ) / (N : ℝ) + (k : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) :=
                  congrArg Complex.ofReal hmul_real
              _ = (m : ℂ) * (2 * Real.pi * (r : ℂ) / (N : ℂ) + (k : ℂ) * (2 * Real.pi)) := by
                  push_cast; ring
          linear_combination -Complex.I * hmul_m
        rw [hsum_arg, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_add_int_mul_two_pi]
      rw [Complex.re_mul_ofReal, hc_prod, hdist]
      dsimp only [g]
      ring_nf
    have hdouble :
        (∑ p : Fin N, ∑ q : Fin N,
          (c p * star (c q) * (f (Circle.geodesicDist (z p) (z q)) : ℂ)).re) =
          (N : ℝ) * ∑ r : Fin N, g (2 * Real.pi * (r : ℝ) / (N : ℝ)) := by
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ q : Fin N,
          (∑ p : Fin N, g (2 * Real.pi * ((p - q : Fin N) : ℕ) / (N : ℝ))) =
            ∑ r : Fin N, g (2 * Real.pi * (r : ℝ) / (N : ℝ)) := by
        intro q
        refine Finset.sum_bij (fun p _ ↦ p - q) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ sub_left_inj.mp h)
          (fun r _ ↦ ⟨r + q, Finset.mem_univ _, add_sub_cancel_right r q⟩)
          (fun _ _ ↦ rfl)
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_nonneg : 0 ≤ (N : ℝ) * ∑ r : Fin N, g (2 * Real.pi * (r : ℝ) / (N : ℝ)) := by
      rw [← hdouble]
      simpa only [Complex.re_sum] using hquad
    have hinner_nonneg : 0 ≤ ∑ r : Fin N, g (2 * Real.pi * (r : ℝ) / (N : ℝ)) :=
      nonneg_of_mul_nonneg_right hsum_nonneg hNpos
    positivity
  have hint_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
    integral_nonneg_of_left_riemann_nonneg hg_cont hriem_nonneg
  have hrel := integral_even_two_pi f hf.1 m
  have : 0 ≤ cosineCoeffPi f m / 2 := by
    rw [← hrel]
    positivity
  linarith

private noncomputable def evenCircleLift (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 Real.pi)) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun z ↦ (f (Circle.geodesicDist (AddCircle.toCircle z) 1) : ℂ), by
    have hcont : Continuous (fun z : AddCircle (2 * Real.pi) ↦
        Circle.geodesicDist (AddCircle.toCircle z) 1) :=
      Circle.continuous_geodesicDist.comp
        ((AddCircle.continuous_toCircle (T := 2 * Real.pi)).prodMk continuous_const)
    exact continuousOn_univ.mp
      (Complex.continuous_ofReal.comp_continuousOn (hf.comp hcont.continuousOn
        (fun z _ ↦ ⟨Circle.geodesicDist_nonneg _ _, Circle.geodesicDist_le_pi _ _⟩)))⟩

private lemma toCircle_coe_two_pi (θ : ℝ) :
    AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) = Circle.exp θ := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine Subtype.ext (Complex.ext ?_ ?_)
  · have hre := AddCircle.re_toCircle_coe (2 * Real.pi) θ
    rw [hre]
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    congr 1
    field_simp [hpi]
  · have him := AddCircle.im_toCircle_coe (2 * Real.pi) θ
    rw [him]
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    congr 1
    field_simp [hpi]

private lemma fourierCoeff_evenCircleLift (h2pi : Fact (0 < 2 * Real.pi))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 Real.pi)) (k : ℤ) :
    fourierCoeff (T := 2 * Real.pi) (evenCircleLift f hf) k =
      ((cosineCoeffPi f k.natAbs / 2 : ℝ) : ℂ) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [fourierCoeff_eq_intervalIntegral (evenCircleLift f hf) k 0, zero_add]
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      fourier (-k) (θ : AddCircle (2 * Real.pi)) •
        evenCircleLift f hf (θ : AddCircle (2 * Real.pi)) =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ) : ℝ) : ℂ) := by
    have hcongr : EqOn
        (fun θ : ℝ ↦ fourier (-k) (θ : AddCircle (2 * Real.pi)) •
          evenCircleLift f hf (θ : AddCircle (2 * Real.pi)))
        (fun θ : ℝ ↦
          ((f (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ) : ℝ) : ℂ) -
          Complex.I * ((f (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ))
        (Set.uIcc 0 (2 * Real.pi)) := by
      intro θ hθ
      rw [Set.uIcc_of_le h2pi.out.le] at hθ
      have hd : Circle.geodesicDist (AddCircle.toCircle (θ : AddCircle (2 * Real.pi))) 1 =
          min θ (2 * Real.pi - θ) := by
        rw [toCircle_coe_two_pi]
        exact geodesicDist_exp_one θ hθ.1 hθ.2
      have hfour : fourier (-k) (θ : AddCircle (2 * Real.pi)) =
          Complex.exp (-Complex.I * (k : ℝ) * θ) := by
        rw [fourier_coe_apply]
        congr 1
        push_cast
        field_simp [hpi.ne']
      have hcos_abs : Real.cos ((k.natAbs : ℝ) * θ) = Real.cos ((k : ℝ) * θ) := by
        rcases Int.natAbs_eq k with hk | hk
        · have hk' : (k : ℝ) = (k.natAbs : ℝ) := by
            conv_lhs => rw [hk]
            rw [Int.cast_natCast]
          rw [hk']
        · have hk' : (k : ℝ) = -(k.natAbs : ℝ) := by
            conv_lhs => rw [hk]
            rw [Int.cast_neg, Int.cast_natCast]
          rw [hk', neg_mul, Real.cos_neg]
      simp only [smul_eq_mul, evenCircleLift, ContinuousMap.coe_mk, hd, hfour, hcos_abs]
      rw [show -Complex.I * (k : ℝ) * θ = ↑(-((k : ℝ) * θ)) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      have hcs : Real.cos (-((k : ℝ) * θ)) = Real.cos ((k : ℝ) * θ) := Real.cos_neg _
      have hsn : Real.sin (-((k : ℝ) * θ)) = -Real.sin ((k : ℝ) * θ) := Real.sin_neg _
      rw [hcs, hsn]
      push_cast
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hcont_re : ContinuousOn
        (fun θ ↦ f (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ))
        (Set.Icc 0 (2 * Real.pi)) :=
      (continuousOn_evenLift hf).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    have hcont_im : ContinuousOn
        (fun θ ↦ f (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ))
        (Set.Icc 0 (2 * Real.pi)) :=
      (continuousOn_evenLift hf).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    have hre_int : IntervalIntegrable
        (fun θ : ℝ ↦ ((f (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ) : ℝ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable_of_Icc h2pi.out.le
        (Complex.continuous_ofReal.comp_continuousOn hcont_re)
    have him_int : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.I * ((f (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable_of_Icc h2pi.out.le
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcont_im))
    rw [intervalIntegral.integral_sub hre_int him_int,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
    have hsin_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ) = 0 := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun θ ↦ f (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ))
        (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
      simp only [sub_zero, sub_self] at hsub
      have hneg_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (min (2 * Real.pi - θ) (2 * Real.pi - (2 * Real.pi - θ))) *
            Real.sin ((k : ℝ) * (2 * Real.pi - θ)) =
          -(∫ θ in (0 : ℝ)..(2 * Real.pi),
            f (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hmin_symm : min (2 * Real.pi - θ) (2 * Real.pi - (2 * Real.pi - θ)) =
            min θ (2 * Real.pi - θ) := by
          rw [sub_sub_cancel, min_comm]
        have hsin_symm : Real.sin ((k : ℝ) * (2 * Real.pi - θ)) = -Real.sin ((k : ℝ) * θ) := by
          have harg : (k : ℝ) * (2 * Real.pi - θ) = (k : ℤ) * (2 * Real.pi) - (k : ℝ) * θ := by ring
          rw [harg, Real.sin_int_mul_two_pi_sub]
        rw [hmin_symm, hsin_symm]
        ring
      linarith
    rw [hsin_zero]
    simp
  rw [hint, Complex.real_smul, ← Complex.ofReal_mul, integral_even_two_pi f hf k.natAbs]

/-- The cosine coefficient sequence $(b_m)_{m \ge 0}$ of a positive-definite isotropic kernel on
$S^1$ is summable. -/
theorem summable_cosineCoeffPi_of_isPositiveDefiniteOnCircle {f : ℝ → ℝ}
    (hf : IsPositiveDefiniteOnCircle f) :
    Summable (cosineCoeffPi f) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2piFact : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
  let fCirc := evenCircleLift f hf.1
  have hcoeff := fourierCoeff_evenCircleLift h2piFact f hf.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.1
  let B : ℝ := max M 0
  have hnorm_fCirc : ∀ z : AddCircle (2 * Real.pi), ‖fCirc z‖ ≤ B := by
    intro z
    simp only [fCirc, evenCircleLift, ContinuousMap.coe_mk, Complex.norm_real]
    exact (hM (Circle.geodesicDist (AddCircle.toCircle z) 1)
      ⟨Circle.geodesicDist_nonneg _ _, Circle.geodesicDist_le_pi _ _⟩).trans (le_max_left M 0)
  have hfejer : ∀ N : ℕ, 0 < N →
      (∑ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
        (1 - (k.natAbs : ℝ) / (N : ℝ)) * (cosineCoeffPi f k.natAbs / 2)) ≤ B := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    let K : AddCircle (2 * Real.pi) → ℂ := fun z ↦
      ∑ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
        ((1 - (k.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * fourier k z
    have hK_eq : ∀ z : AddCircle (2 * Real.pi),
        K z = (((1 / (N : ℝ)) * ‖∑ j ∈ Finset.range N, fourier (j : ℤ) z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      have hnorm_sq : ((‖∑ j ∈ Finset.range N, fourier (j : ℤ) z‖ ^ 2 : ℝ) : ℂ) =
          (∑ j ∈ Finset.range N, fourier (j : ℤ) z) *
            star (∑ j ∈ Finset.range N, fourier (j : ℤ) z) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
      rw [Complex.ofReal_mul, hnorm_sq, Finset.sum_mul, star_sum]
      simp_rw [Finset.mul_sum]
      have hprod : ∀ i j : ℕ,
          fourier (i : ℤ) z * star (fourier (j : ℤ) z) = fourier ((i : ℤ) - (j : ℤ)) z := by
        intro i j
        induction z using QuotientAddGroup.induction_on' with
        | H θ =>
          rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
            Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          congr 1
          simp [Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
          ring
      simp_rw [hprod]
      have hcard : ∀ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
          ((Finset.range N ×ˢ Finset.range N).filter
            (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)).card = N - k.natAbs := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rcases le_or_gt 0 k with hk0 | hk0
        · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
          have hm : m ≤ N - 1 := by omega
          have hbij : ((Finset.range N ×ˢ Finset.range N).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = (m : ℤ))).card =
              (Finset.range (N - m)).card := by
            refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
              omega
            · intro p₁ hp₁ p₂ hp₂ h
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
              ext <;> omega
            · intro j hj
              rw [Finset.mem_range] at hj
              refine ⟨(j + m, j), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
          rw [hbij, Finset.card_range, Int.natAbs_natCast]
        · obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hk0
          have hm : m + 1 ≤ N - 1 := by omega
          have hbij : ((Finset.range N ×ˢ Finset.range N).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = Int.negSucc m)).card =
              (Finset.range (N - (m + 1))).card := by
            refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
              omega
            · intro p₁ hp₁ p₂ hp₂ h
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
              ext <;> omega
            · intro i hi
              rw [Finset.mem_range] at hi
              refine ⟨(i, i + (m + 1)), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
          rw [hbij, Finset.card_range, Int.natAbs_negSucc]
      have hgroup : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, fourier ((i : ℤ) - (j : ℤ)) z) =
          ∑ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
            ((N - k.natAbs : ℕ) : ℂ) * fourier k z := by
        rw [← Finset.sum_product']
        have hmaps : ∀ p ∈ Finset.range N ×ˢ Finset.range N,
            (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ) := by
          intro p hp
          simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
          omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hconst_fib :
            (∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
              fourier ((p.1 : ℤ) - (p.2 : ℤ)) z) =
            ∑ _p ∈ (Finset.range N ×ˢ Finset.range N).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k), fourier k z :=
          Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
        rw [hconst_fib, Finset.sum_const, nsmul_eq_mul, hcard k hk]
      simp_rw [← Finset.mul_sum]
      rw [hgroup]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hle : k.natAbs ≤ N := by omega
      have hsub_cast : ((N - k.natAbs : ℕ) : ℝ) = (N : ℝ) - (k.natAbs : ℝ) :=
        Nat.cast_sub hle
      rw [← mul_assoc]
      congr 1
      have hsubC : ((N - k.natAbs : ℕ) : ℂ) = (N : ℂ) - (k.natAbs : ℂ) := by
        exact_mod_cast hsub_cast
      rw [hsubC]
      push_cast
      field_simp [hNC]
    have hK_nonneg : ∀ z : AddCircle (2 * Real.pi), 0 ≤ (K z).re := by
      intro z
      rw [hK_eq, Complex.ofReal_re]
      positivity
    have hK_norm : ∀ z : AddCircle (2 * Real.pi), ‖K z‖ = (K z).re := by
      intro z
      rw [hK_eq, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
    have hint_four : ∀ k : ℤ,
        Integrable (fun z : AddCircle (2 * Real.pi) ↦ fourier k z) AddCircle.haarAddCircle :=
      fun k ↦ (fourier k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_sum_lemma : ∀ (s : Finset ℤ) (g : ℤ → AddCircle (2 * Real.pi) → ℂ),
        (∀ k ∈ s, Integrable (g k) AddCircle.haarAddCircle) →
        Integrable (fun z ↦ ∑ k ∈ s, g k z) AddCircle.haarAddCircle ∧
          (∫ z, ∑ k ∈ s, g k z ∂AddCircle.haarAddCircle) =
            ∑ k ∈ s, ∫ z, g k z ∂AddCircle.haarAddCircle := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ha_int := hg a (Finset.mem_insert_self a s)
        have hs_int := ih (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
        simp only [Finset.sum_insert ha]
        exact ⟨ha_int.add hs_int.1,
          (integral_add ha_int hs_int.1).trans (congrArg _ hs_int.2)⟩
    have hK_int : ∫ z : AddCircle (2 * Real.pi), K z ∂AddCircle.haarAddCircle = 1 := by
      dsimp only [K]
      rw [(hint_sum_lemma _ _ (fun k _ ↦ (hint_four k).const_mul _)).2]
      have hterm_int : ∀ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
          (∫ z : AddCircle (2 * Real.pi),
            ((1 - (k.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * fourier k z ∂AddCircle.haarAddCircle) =
          if k = 0 then 1 else 0 := by
        intro k _
        rw [integral_const_mul]
        have hfc : (∫ z : AddCircle (2 * Real.pi), fourier k z ∂AddCircle.haarAddCircle) =
            fourierCoeff (T := 2 * Real.pi) (fun _ ↦ (1 : ℂ)) (-k) := by
          change _ =
            ∫ z : AddCircle (2 * Real.pi), fourier (-(-k)) z • (1 : ℂ) ∂AddCircle.haarAddCircle
          simp
        rw [hfc, fourierCoeff_const]
        split_ifs with hk0
        · subst hk0; simp
        · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk0
          simp [hnk]
      rw [Finset.sum_congr rfl hterm_int, Finset.sum_ite_eq']
      split_ifs with h0
      · rfl
      · simp at h0; omega
    have hpair :
        (∑ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
          (((1 - (k.natAbs : ℝ) / (N : ℝ)) * (cosineCoeffPi f k.natAbs / 2) : ℝ) : ℂ)) =
          ∫ z : AddCircle (2 * Real.pi), fCirc z * K z ∂AddCircle.haarAddCircle := by
      have hmul_k : ∀ z : AddCircle (2 * Real.pi),
          fCirc z * K z = ∑ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
            fCirc z * (((1 - (k.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * fourier k z) :=
        fun z ↦ Finset.mul_sum _ _ _
      simp_rw [hmul_k]
      have hint_pair := (hint_sum_lemma (Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ))
        (fun k z ↦ fCirc z * (((1 - (k.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * fourier k z))
        (fun k _ ↦ (fCirc.continuous.mul
          (continuous_const.mul (fourier k).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).2
      rw [hint_pair]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrew : ∀ z : AddCircle (2 * Real.pi),
          fCirc z * (((1 - (k.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * fourier k z) =
            ((1 - (k.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * (fourier k z * fCirc z) := fun z ↦ by ring
      simp_rw [hrew]
      rw [integral_const_mul, Complex.ofReal_mul]
      congr 1
      have hfc : fourierCoeff fCirc (-k) =
          ∫ z : AddCircle (2 * Real.pi), fourier k z * fCirc z ∂AddCircle.haarAddCircle := by
        change (∫ z : AddCircle (2 * Real.pi),
          fourier (-(-k)) z • fCirc z ∂AddCircle.haarAddCircle) = _
        simp
      rw [← hfc, hcoeff (-k), Int.natAbs_neg]
    have hbound : ‖∫ z : AddCircle (2 * Real.pi), fCirc z * K z ∂AddCircle.haarAddCircle‖ ≤ B := by
      have hint_K : Integrable K AddCircle.haarAddCircle :=
        (hint_sum_lemma _ _ (fun k _ ↦ (hint_four k).const_mul _)).1
      calc ‖∫ z : AddCircle (2 * Real.pi), fCirc z * K z ∂AddCircle.haarAddCircle‖
          ≤ ∫ z : AddCircle (2 * Real.pi), ‖fCirc z * K z‖ ∂AddCircle.haarAddCircle :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z : AddCircle (2 * Real.pi), B * (K z).re ∂AddCircle.haarAddCircle := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((Complex.reCLM.integrable_comp hint_K).const_mul B) (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [norm_mul, hK_norm z]
            exact mul_le_mul_of_nonneg_right (hnorm_fCirc z) (hK_nonneg z)
        _ = B * (∫ z : AddCircle (2 * Real.pi), K z ∂AddCircle.haarAddCircle).re := by
            rw [integral_const_mul]
            exact congrArg (B * ·) (Complex.reCLM.integral_comp_comm hint_K)
        _ = B := by rw [hK_int, Complex.one_re, mul_one]
    have hsum_le :
        (∑ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
          (1 - (k.natAbs : ℝ) / (N : ℝ)) * (cosineCoeffPi f k.natAbs / 2)) ≤
          ‖∫ z : AddCircle (2 * Real.pi), fCirc z * K z ∂AddCircle.haarAddCircle‖ := by
      have hre := congrArg Complex.re hpair
      rw [Complex.re_sum] at hre
      simp only [Complex.ofReal_re] at hre
      rw [hre]
      exact Complex.re_le_norm _
    exact hsum_le.trans hbound
  refine summable_of_sum_range_le (c := 4 * B)
    (cosineCoeffPi_nonneg_of_isPositiveDefiniteOnCircle hf) (fun K ↦ ?_)
  let N : ℕ := 2 * (K + 1)
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : Finset.image Int.ofNat (Finset.range K) ⊆ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc, Int.ofNat_eq_natCast]
    omega
  have hnonneg_term : ∀ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
      0 ≤ (1 - (k.natAbs : ℝ) / (N : ℝ)) * (cosineCoeffPi f k.natAbs / 2) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hle : (k.natAbs : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k.natAbs ≤ N)
    have h1 : 0 ≤ 1 - (k.natAbs : ℝ) / (N : ℝ) := sub_nonneg.mpr ((div_le_one hNpos).mpr hle)
    have h2 : 0 ≤ cosineCoeffPi f k.natAbs / 2 :=
      div_nonneg (cosineCoeffPi_nonneg_of_isPositiveDefiniteOnCircle hf _) zero_le_two
    positivity
  calc ∑ m ∈ Finset.range K, cosineCoeffPi f m
      ≤ 4 * ∑ m ∈ Finset.range K,
          (1 - ((Int.ofNat m).natAbs : ℝ) / (N : ℝ)) *
            (cosineCoeffPi f (Int.ofNat m).natAbs / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [Int.ofNat_eq_natCast, Int.natAbs_natCast]
        have h2m : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ N)
        have hhalf : (1 / 2 : ℝ) ≤ 1 - (m : ℝ) / (N : ℝ) := by
          have : (m : ℝ) / (N : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hNpos zero_lt_two]
            linarith
          linarith
        have hb : 0 ≤ cosineCoeffPi f m := cosineCoeffPi_nonneg_of_isPositiveDefiniteOnCircle hf m
        nlinarith
    _ = 4 * ∑ k ∈ Finset.image Int.ofNat (Finset.range K),
          (1 - (k.natAbs : ℝ) / (N : ℝ)) * (cosineCoeffPi f k.natAbs / 2) := by
        congr 1
        rw [Finset.sum_image (fun a _ b _ h ↦ Int.ofNat.inj h)]
    _ ≤ 4 * ∑ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
          (1 - (k.natAbs : ℝ) / (N : ℝ)) * (cosineCoeffPi f k.natAbs / 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ ↦ hnonneg_term k hk))
          (by positivity)
    _ ≤ 4 * B := mul_le_mul_of_nonneg_left (hfejer N hN) (by positivity)

/-- **Bochner–Schoenberg characterization on $S^1$**: a function
$f : \mathbb{R} \to \mathbb{R}$ defines a continuous positive-definite isotropic kernel on $S^1$
if and only if it admits a cosine expansion
$f(x) = \frac{b_0}{2} + \sum_{m=1}^\infty b_m \cos(mx)$ on $[0, \pi]$ with $b_m \ge 0$ and
$\sum_{m=0}^\infty b_m < \infty$ (with $b_m = \frac{2}{\pi}\int_0^\pi f(x)\cos(mx)\,dx$). -/
theorem isPositiveDefiniteOnCircle_iff_cosineSeries (f : ℝ → ℝ) :
    IsPositiveDefiniteOnCircle f ↔
      ∃ b : ℕ → ℝ, (∀ m, 0 ≤ b m) ∧ Summable b ∧
        ∀ x ∈ Set.Icc 0 Real.pi,
          f x = b 0 / 2 + ∑' m : ℕ, b (m + 1) * Real.cos ((m + 1 : ℕ) * x) := by
  constructor
  · intro hf
    refine ⟨cosineCoeffPi f,
      cosineCoeffPi_nonneg_of_isPositiveDefiniteOnCircle hf,
      summable_cosineCoeffPi_of_isPositiveDefiniteOnCircle hf, ?_⟩
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2piFact : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
    let fCirc := evenCircleLift f hf.1
    have hcoeff := fourierCoeff_evenCircleLift h2piFact f hf.1
    have hsum_fc : Summable (fourierCoeff fCirc) := by
      have hs := summable_cosineCoeffPi_of_isPositiveDefiniteOnCircle hf
      rw [summable_int_iff_summable_nat_and_neg]
      have hhalf : Summable (fun n : ℕ ↦ ((cosineCoeffPi f n / 2 : ℝ) : ℂ)) :=
        Complex.ofRealCLM.summable (hs.div_const 2)
      refine ⟨?_, ?_⟩
      · convert hhalf using 1
        ext n
        rw [hcoeff (n : ℤ), Int.natAbs_natCast]
      · convert hhalf using 1
        ext n
        rw [hcoeff (-(n : ℤ)), Int.natAbs_neg, Int.natAbs_natCast]
    have hfsum := has_pointwise_sum_fourier_series_of_summable hsum_fc
    intro x hx
    have hpt := hfsum (x : AddCircle (2 * Real.pi))
    have hval : (fCirc (x : AddCircle (2 * Real.pi))).re = f x := by
      simp only [fCirc, evenCircleLift, ContinuousMap.coe_mk, Complex.ofReal_re,
        toCircle_coe_two_pi]
      rw [geodesicDist_exp_one x hx.1 (by linarith [hx.2]), min_eq_left (by linarith [hx.2])]
    have hre_sum : HasSum
        (fun k : ℤ ↦ (fourierCoeff fCirc k • fourier k (x : AddCircle (2 * Real.pi))).re)
        (fCirc (x : AddCircle (2 * Real.pi))).re :=
      Complex.reCLM.hasSum hpt
    rw [hval] at hre_sum
    have hsplit_int := hre_sum.nat_add_neg
    have hterm_nat : ∀ m : ℕ,
        (fourierCoeff fCirc (m : ℤ) • fourier (m : ℤ) (x : AddCircle (2 * Real.pi))).re =
          cosineCoeffPi f m / 2 * Real.cos ((m : ℝ) * x) := by
      intro m
      rw [smul_eq_mul, fourier_coe_apply, hcoeff (m : ℤ), Int.natAbs_natCast]
      have harg : 2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
          (((m : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [hpi.ne']
      rw [harg, Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hterm_neg : ∀ m : ℕ,
        (fourierCoeff fCirc (-(m : ℤ)) • fourier (-(m : ℤ)) (x : AddCircle (2 * Real.pi))).re =
          cosineCoeffPi f m / 2 * Real.cos ((m : ℝ) * x) := by
      intro m
      rw [smul_eq_mul, fourier_coe_apply, hcoeff (-(m : ℤ)), Int.natAbs_neg, Int.natAbs_natCast]
      have harg : 2 * Real.pi * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * (x : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ) = ((-((m : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [hpi.ne']
      rw [harg, Complex.exp_ofReal_mul_I]
      have hcs : Real.cos (-((m : ℝ) * x)) = Real.cos ((m : ℝ) * x) := Real.cos_neg _
      have hsn : Real.sin (-((m : ℝ) * x)) = -Real.sin ((m : ℝ) * x) := Real.sin_neg _
      rw [hcs, hsn, Complex.re_ofReal_mul, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hsplit_real : HasSum
        (fun m : ℕ ↦
          cosineCoeffPi f m / 2 * Real.cos ((m : ℝ) * x) +
            cosineCoeffPi f m / 2 * Real.cos ((m : ℝ) * x))
        (f x + cosineCoeffPi f 0 / 2) := by
      have h0 := hterm_nat 0
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h0
      rw [← h0]
      convert hsplit_int using 1
      ext m
      rw [hterm_nat m, hterm_neg m]
    have hs1 : Summable (fun m : ℕ ↦ cosineCoeffPi f m / 2 * Real.cos ((m : ℝ) * x)) := by
      refine Summable.of_norm_bounded (g := fun m ↦ cosineCoeffPi f m / 2)
        ((summable_cosineCoeffPi_of_isPositiveDefiniteOnCircle hf).div_const 2) (fun m ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg
          (div_nonneg (cosineCoeffPi_nonneg_of_isPositiveDefiniteOnCircle hf m) zero_le_two)]
      exact mul_le_of_le_one_right
        (div_nonneg (cosineCoeffPi_nonneg_of_isPositiveDefiniteOnCircle hf m) zero_le_two)
        (Real.abs_cos_le_one _)
    have heq_tsum := (hs1.add hs1).hasSum.unique hsplit_real
    rw [Summable.tsum_add hs1 hs1, hs1.tsum_eq_zero_add] at heq_tsum
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at heq_tsum
    have hs2 : Summable (fun m : ℕ ↦ cosineCoeffPi f (m + 1) / 2 * Real.cos ((m + 1 : ℕ) * x)) :=
      (summable_nat_add_iff 1).mpr hs1
    have hadd_tsum : (∑' m : ℕ, cosineCoeffPi f (m + 1) / 2 * Real.cos ((m + 1 : ℕ) * x)) +
        (∑' m : ℕ, cosineCoeffPi f (m + 1) / 2 * Real.cos ((m + 1 : ℕ) * x)) =
        ∑' m : ℕ, cosineCoeffPi f (m + 1) * Real.cos ((m + 1 : ℕ) * x) := by
      rw [← Summable.tsum_add hs2 hs2]
      congr 1
      ext m
      ring
    linarith
  · rintro ⟨b, hb_nonneg, hb_sum, hrep⟩
    refine ⟨?_, fun N z ↦ ?_⟩
    · have hb_succ : Summable (fun m : ℕ ↦ b (m + 1)) := (summable_nat_add_iff 1).mpr hb_sum
      have hcont_tsum : ContinuousOn
          (fun x : ℝ ↦ ∑' m : ℕ, b (m + 1) * Real.cos ((m + 1 : ℕ) * x))
          (Set.Icc 0 Real.pi) := by
        refine continuousOn_tsum (fun m ↦ by fun_prop) hb_succ (fun m x _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg (m + 1))]
        exact mul_le_of_le_one_right (hb_nonneg (m + 1)) (Real.abs_cos_le_one _)
      exact (continuousOn_const.add hcont_tsum).congr hrep
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · ext p q
        simp [Circle.geodesicDist_comm]
      · have hb_succ : Summable (fun m : ℕ ↦ b (m + 1)) := (summable_nat_add_iff 1).mpr hb_sum
        let S : ℕ → ℝ := fun M ↦
          ∑ p : Fin N, v p * ∑ q : Fin N,
            (b 0 / 2 + ∑ m ∈ Finset.range M,
              b (m + 1) * Real.cos ((m + 1 : ℕ) * Circle.geodesicDist (z p) (z q))) * v q
        have hS_nonneg : ∀ M : ℕ, 0 ≤ S M := by
          intro M
          have h0 : Matrix.PosSemidef (Matrix.of fun _ _ : Fin N ↦ b 0 / 2) := by
            rw [Matrix.posSemidef_iff_dotProduct_mulVec]
            refine ⟨by ext; rfl, fun w ↦ ?_⟩
            have hmat : star w ⬝ᵥ (Matrix.of fun _ _ : Fin N ↦ b 0 / 2).mulVec w =
                ∑ p : Fin N, w p * ∑ q : Fin N, (b 0 / 2) * w q := by
              simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
            have hw_eq : (∑ p : Fin N, w p * ∑ q : Fin N, (b 0 / 2) * w q) =
                (b 0 / 2) * (∑ p : Fin N, w p) ^ 2 := by
              have hq : (∑ q : Fin N, (b 0 / 2) * w q) = (b 0 / 2) * ∑ q : Fin N, w q :=
                (Finset.mul_sum Finset.univ w (b 0 / 2)).symm
              simp_rw [hq]
              rw [← Finset.sum_mul, sq]
              ring
            rw [hmat, hw_eq]
            have : 0 ≤ b 0 / 2 := div_nonneg (hb_nonneg 0) zero_le_two
            positivity
          have hsum_psd : Matrix.PosSemidef (Matrix.of fun p q : Fin N ↦
              b 0 / 2 + ∑ m ∈ Finset.range M,
                b (m + 1) * Real.cos ((m + 1 : ℕ) * Circle.geodesicDist (z p) (z q))) := by
            have hsmul_psd : ∀ (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ),
                0 ≤ c → A.PosSemidef → (c • A).PosSemidef := by
              intro c A hc hA
              rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
              have hsymm : (c • A).IsHermitian := by
                ext p q
                simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
                  star_trivial]
                have hqp : A p q = A q p := by simpa using hA.1.apply q p
                exact congrArg (c * ·) hqp.symm
              refine ⟨hsymm, fun w ↦ ?_⟩
              have hq : star w ⬝ᵥ (c • A).mulVec w = c * (star w ⬝ᵥ A.mulVec w) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
                  star_trivial, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
              rw [hq]
              exact mul_nonneg hc (hA.2 w)
            have hfin_sum : Matrix.PosSemidef (∑ m ∈ Finset.range M,
                (b (m + 1)) • Matrix.of fun p q : Fin N ↦
                  Real.cos ((m + 1 : ℕ) * Circle.geodesicDist (z p) (z q))) := by
              refine Finset.sum_induction _
                (fun A : Matrix (Fin N) (Fin N) ℝ ↦ Matrix.PosSemidef A)
                (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero (fun m _ ↦ ?_)
              exact hsmul_psd _ _ (hb_nonneg (m + 1)) (posSemidef_cos_geodesicDist (m + 1) z)
            convert h0.add hfin_sum using 1
            ext p q
            simp [Matrix.sum_apply]
          have hmat2 : star v ⬝ᵥ (Matrix.of fun p q : Fin N ↦
              b 0 / 2 + ∑ m ∈ Finset.range M,
                b (m + 1) * Real.cos ((m + 1 : ℕ) * Circle.geodesicDist (z p) (z q))).mulVec v =
              S M := by
            simp [S, dotProduct, Matrix.mulVec]
          rw [← hmat2]
          exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsum_psd).2 v
        have hS_tendsto : Tendsto S atTop
            (𝓝 (∑ p : Fin N, v p * ∑ q : Fin N,
              f (Circle.geodesicDist (z p) (z q)) * v q)) := by
          have htend_fin : ∀ (s : Finset (Fin N)) (g : Fin N → ℕ → ℝ) (l : Fin N → ℝ),
              (∀ i ∈ s, Tendsto (g i) atTop (𝓝 (l i))) →
              Tendsto (fun M ↦ ∑ i ∈ s, g i M) atTop (𝓝 (∑ i ∈ s, l i)) := by
            intro s g l hl
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              exact (hl a (Finset.mem_insert_self a s)).add
                (ih (fun i hi ↦ hl i (Finset.mem_insert_of_mem hi)))
          refine htend_fin Finset.univ _ _ fun p _ ↦ Tendsto.const_mul _ ?_
          refine htend_fin Finset.univ _ _ fun q _ ↦ Tendsto.mul_const _ ?_
          have hd_mem : Circle.geodesicDist (z p) (z q) ∈ Set.Icc 0 Real.pi :=
            ⟨Circle.geodesicDist_nonneg _ _, Circle.geodesicDist_le_pi _ _⟩
          rw [hrep _ hd_mem]
          have hs_pt : Summable (fun m : ℕ ↦
              b (m + 1) * Real.cos ((m + 1 : ℕ) * Circle.geodesicDist (z p) (z q))) := by
            refine Summable.of_norm_bounded (g := fun m ↦ b (m + 1)) hb_succ (fun m ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg (m + 1))]
            exact mul_le_of_le_one_right (hb_nonneg (m + 1)) (Real.abs_cos_le_one _)
          exact Tendsto.const_add (b 0 / 2) hs_pt.hasSum.tendsto_sum_nat
        exact ge_of_tendsto' hS_tendsto hS_nonneg

end Papers.arxiv_2608_04836
