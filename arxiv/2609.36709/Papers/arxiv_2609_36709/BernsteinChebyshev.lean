module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.LegendreL2
public import TauCeti.Analysis.Complex.Laurent.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Topology.MetricSpace.EBall

/-!
# Bernstein-Ellipse Geometry, Chebyshev Laurent Expansions, and Legendre Bounds (`arXiv:2609.36709`)

Establishes the closed Bernstein ellipse characterization, Banach-space Chebyshev Laurent series
on `Complex.bernsteinEllipse ρ` (self-contained via `Complex.joukowsky` and `TauCeti` Laurent
series without importing spherical-harmonic Legendre projection modules), and complex/real
Bernstein-ellipse upper bounds for univariate and tensor Legendre polynomials on `hyperrectBox ω`.

## Main declarations

- `mem_closure_bernsteinEllipse_iff`: closed Cartesian ellipse characterization of
  `closure (Complex.bernsteinEllipse ρ)`.
- `vectorChebyshevCoeff`, `norm_vectorChebyshevCoeff_le`, `hasSum_vectorChebyshevCoeff`:
  Banach-space Chebyshev coefficients, Cauchy coefficient decay, and pointwise series convergence on
  `Complex.bernsteinEllipse ρ`.
- `norm_aeval_legendre_complex_le_of_joukowsky`,
  `norm_aeval_legendre_complex_le_of_mem_bernsteinEllipse`,
  `norm_aeval_legendre_complex_le_of_mem_closure_bernsteinEllipse`: complex Bernstein-ellipse
  bound $\|P_l(w)\| \le r^l$ on `closure (Complex.bernsteinEllipse r)` for $r > 1$.
- `abs_aeval_legendre_real_le_zeta`, `abs_tensorLegPoly_le_oodWeight`: real hyperrectangle
  Legendre bounds $|P_l(x)| \le \zeta(\omega)^l$ and $|\Psi_{\bm{n}}(\bm{x})| \le w_{\bm{n}}$ on
  `hyperrectBox ω`.

## Source correspondence

Corresponds to `arXiv_supplement_renamed.tex` (`§A.2`, Eq.
`Psi-OOD-bound`).
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

@[expose] public section

/-! ### 1. Closed Bernstein Ellipse Characterization -/

section BernsteinClosure

/-- Closed Cartesian ellipse characterization of `closure (Complex.bernsteinEllipse ρ)`. -/
theorem mem_closure_bernsteinEllipse_iff {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ} :
    w ∈ closure (Complex.bernsteinEllipse ρ) ↔
      (w.re / Complex.bernsteinSemiMajor ρ) ^ 2 +
        (w.im / Complex.bernsteinSemiMinor ρ) ^ 2 ≤ 1 := by
  let F : ℂ → ℝ := fun z ↦
    (z.re / Complex.bernsteinSemiMajor ρ) ^ 2 + (z.im / Complex.bernsteinSemiMinor ρ) ^ 2
  refine ⟨fun hw ↦ closure_minimal
      (fun z hz ↦ ((Complex.mem_bernsteinEllipse_iff hρ).mp hz).le)
      (isClosed_le (by fun_prop : Continuous F) continuous_const) hw, fun hw ↦ ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hw0 : w = 0
  · exact ⟨0, Complex.zero_mem_bernsteinEllipse hρ, by simpa [hw0] using hε⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let t : ℝ := max 0 (1 - ε / (2 * ‖w‖))
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t < 1 := max_lt zero_lt_one (by linarith [div_pos hε (mul_pos two_pos hw_pos)])
    refine ⟨(t : ℂ) * w, (Complex.mem_bernsteinEllipse_iff hρ).mpr ?_, ?_⟩
    · have hFmul : F ((t : ℂ) * w) = t ^ 2 * F w := by
        simp only [F, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.mul_im]
        ring
      change F ((t : ℂ) * w) < 1
      rw [hFmul]
      have hFw0 : 0 ≤ F w := add_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith [show t ^ 2 < 1 by nlinarith]
    · rw [dist_eq_norm, show w - (t : ℂ) * w = ((1 - t : ℝ) : ℂ) * w by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht1)]
      exact ((mul_le_mul_of_nonneg_right
        (show 1 - t ≤ ε / (2 * ‖w‖) by linarith [le_max_right (0 : ℝ) (1 - ε / (2 * ‖w‖))])
        hw_pos.le).trans_eq (by field_simp [hw_pos.ne'])).trans_lt (half_lt_self hε)

end BernsteinClosure

/-! ### 2. Banach-Space Chebyshev Laurent Expansions on Bernstein Ellipses -/

section VectorChebyshevSeries

/-- The $k$-th Banach-space Chebyshev coefficient of $f : \mathbb{C} \to E$. -/
noncomputable def vectorChebyshevCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (k : ℕ) : E :=
  if k = 0 then TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 0
  else (2 : ℂ) • TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (k : ℤ)

theorem vectorChebyshevCoeff_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (k : ℕ) :
    vectorChebyshevCoeff f k =
      if k = 0 then TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 0
      else (2 : ℂ) • TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (k : ℤ) := rfl

private lemma norm_vectorChebyshevCoeff_le_of_laurent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {ρ M : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h : ‖TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (k : ℤ)‖ ≤ M * ρ ^ (-(k : ℤ))) :
    ‖vectorChebyshevCoeff f k‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
  rw [vectorChebyshevCoeff_def, ite_eq_right (Nat.pos_iff_ne_zero.mp hk), norm_smul,
    Complex.norm_ofNat]
  linarith

private lemma hasLaurentSeriesOnAnnulus_comp_joukowsky {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ)) :
    Set.MapsTo Complex.joukowsky
        (Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹)
        (Complex.bernsteinEllipse ρ) ∧
      TauCeti.HasLaurentSeriesOnAnnulus (f ∘ Complex.joukowsky)
        (TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1) 0 ρ⁻¹ (ENNReal.ofReal ρ) ∧
      ∀ n : ℤ, TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (-n) =
        TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 n := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  let A : Set ℂ := Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹
  have hA_sub : ∀ z ∈ A, ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ := fun z hz ↦ by
    refine ⟨lt_of_not_ge (by simpa [Metric.mem_closedBall] using hz.2), ?_⟩
    have hed : edist z 0 < ENNReal.ofReal ρ := hz.1
    rw [edist_zero_right, eNorm_eq_nnNorm] at hed
    exact ENNReal.coe_lt_ofReal.mp hed
  have h0_notMem : (0 : ℂ) ∉ A := fun h0 ↦ by
    have := (hA_sub 0 h0).1
    simp only [norm_zero] at this
    linarith [inv_pos.mpr hρ0]
  have hmaps : Set.MapsTo Complex.joukowsky A (Complex.bernsteinEllipse ρ) := fun z hz ↦
    Complex.joukowsky_mem_bernsteinEllipse (hA_sub z hz).1 (hA_sub z hz).2
  have hser := (hf.comp (Complex.differentiableOn_joukowsky h0_notMem)
    hmaps).hasLaurentSeriesOnAnnulus (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ)
    ((ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ)
  set c := TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1
  have hser_neg : TauCeti.HasLaurentSeriesOnAnnulus (f ∘ Complex.joukowsky) (fun n ↦ c (-n)) 0
      ρ⁻¹ (ENNReal.ofReal ρ) := by
    rw [TauCeti.hasLaurentSeriesOnAnnulus_iff]
    refine ⟨inv_nonneg.mpr hρ0.le, hser.r_lt, fun w hw ↦ ?_⟩
    have hw_b := hA_sub w hw
    have hw_pos : 0 < ‖w‖ := (inv_pos.mpr hρ0).trans hw_b.1
    have hwinv : w⁻¹ ∈ A := ⟨by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        exact ENNReal.coe_lt_ofReal.mpr
          (show ‖w⁻¹‖ < ρ by rw [norm_inv]; exact (inv_lt_comm₀ hρ0 hw_pos).mp hw_b.1),
      by
        rw [Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
        exact inv_strictAnti₀ hw_pos hw_b.2⟩
    rw [← show (f ∘ Complex.joukowsky) w⁻¹ = (f ∘ Complex.joukowsky) w by simp,
      ← (Equiv.neg ℤ).hasSum_iff]
    exact (hser.hasSum hwinv).congr_fun fun n ↦ by
      simp only [Function.comp_def, Equiv.neg_apply, neg_neg, sub_zero, inv_zpow, ← zpow_neg]
  exact ⟨hmaps, hser, fun n ↦ congr_fun (hser_neg.coeff_unique hser) n⟩

private lemma norm_circleLaurentCoeff_comp_joukowsky_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M) (k : ℕ) :
    ‖TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (k : ℤ)‖ ≤
      M * ρ ^ (-(k : ℤ)) := by
  obtain ⟨hmaps, hser, -⟩ := hasLaurentSeriesOnAnnulus_comp_joukowsky hρ hf
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlim : Filter.Tendsto (fun r : ℝ ↦ M * r ^ (-(k : ℤ))) (𝓝[<] ρ)
      (𝓝 (M * ρ ^ (-(k : ℤ)))) :=
    Filter.Tendsto.const_mul M (((continuousAt_zpow₀ ρ (-(k : ℤ))
      (Or.inl hρ0.ne')).tendsto).mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with r ⟨hr1, hrρ⟩
  have hinv_r : ρ⁻¹ < r := (inv_lt_one_of_one_lt₀ hρ).trans hr1
  have hr_lt : ENNReal.ofReal r < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hrρ
  rw [← hser.circleLaurentCoeff_eq hinv_r hr_lt (k : ℤ)]
  exact TauCeti.norm_circleLaurentCoeff_le (zero_lt_one.trans hr1).le
    (fun z hz ↦ hbound _ (hmaps (TauCeti.sphere_subset_eball_sdiff_closedBall hinv_r hr_lt hz))) k

/-- Interior Cauchy decay $\|c_k\| \le 2M\rho^{-k}$ ($k \ge 1$) on `Complex.bernsteinEllipse ρ`. -/
theorem norm_vectorChebyshevCoeff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    ‖vectorChebyshevCoeff f k‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) :=
  norm_vectorChebyshevCoeff_le_of_laurent hk
    (norm_circleLaurentCoeff_comp_joukowsky_le hρ hf hbound k)

/-- Pointwise convergence of the Banach-space Chebyshev series on `Complex.bernsteinEllipse ρ`. -/
theorem hasSum_vectorChebyshevCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    {z : ℂ} (hz : z ∈ Complex.bernsteinEllipse ρ) :
    HasSum (fun k : ℕ ↦ (Polynomial.Chebyshev.T ℂ k).eval z • vectorChebyshevCoeff f k) (f z) := by
  obtain ⟨-, hser, hc_even⟩ := hasLaurentSeriesOnAnnulus_comp_joukowsky hρ hf
  rw [Complex.bernsteinEllipse_def] at hz
  obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hz
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr (zero_lt_one.trans hρ)).trans hw1).ne'
  have hw_ann : w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹ :=
    ⟨by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        exact ENNReal.coe_lt_ofReal.mpr hw2,
      by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hw1⟩
  set c := TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1
  have hneg' : HasSum (fun k : ℕ ↦ if k = 0 then (0 : E) else w ^ (-(k : ℤ)) • c k)
      (TauCeti.laurentNegPart c 0 w) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    exact (hser.hasSum_laurentNegPart hw_ann.2).congr_fun fun n ↦ by
      rw [sub_zero, Nat.cast_succ, hc_even ((n : ℤ) + 1)]
  have hcomb := (hser.hasSum_laurentPosPart hw_ann.1).add hneg'
  rw [← hser.eq_laurentPosPart_add_laurentNegPart hw_ann] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [vectorChebyshevCoeff_def, c]
  · simp only [hk0, ↓reduceIte, sub_zero, vectorChebyshevCoeff_def, c]
    rw [Complex.eval_chebyshevT_joukowsky hw0 (k : ℤ), smul_smul, div_mul_cancel₀ _ two_ne_zero,
      add_smul, zpow_natCast]

end VectorChebyshevSeries

/-! ### 3. Complex and Real Bernstein-Ellipse Bounds for Legendre Polynomials -/

section BernsteinLegendreBounds

private lemma integral_cos_pow_odd (m : ℕ) :
    ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * m + 1) = 0 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := Real.pi) (fun φ ↦ Real.cos φ ^ (2 * m + 1)) Real.pi
  simp only [sub_zero, sub_self, Real.cos_pi_sub] at hcomp
  have hodd : (fun φ : ℝ ↦ (-Real.cos φ) ^ (2 * m + 1)) =
      fun φ ↦ -(Real.cos φ ^ (2 * m + 1)) := by
    ext φ; exact Odd.neg_pow ⟨m, rfl⟩ (Real.cos φ)
  rw [hodd, intervalIntegral.integral_neg] at hcomp
  linarith

private lemma integral_cos_pow_even_eq_zero_of_odd {k : ℕ} (hk : Odd k) :
    ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ k = 0 := by
  obtain ⟨m, rfl⟩ := hk
  exact integral_cos_pow_odd m

private noncomputable def laplaceLegendrePoly (l : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (l / 2 + 1),
    Polynomial.C
        ((((l.choose (2 * j) : ℝ) *
            ((1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * j)) *
            (-1 : ℝ) ^ j : ℝ) : ℂ)) *
      Polynomial.X ^ (l - 2 * j) * (1 - Polynomial.X ^ 2) ^ j

private lemma eval_laplaceLegendrePoly_eq_trig_integral (l : ℕ) (a b : ℂ) :
    (∑ j ∈ Finset.range (l / 2 + 1),
        (((l.choose (2 * j) : ℝ) *
            ((1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * j)) : ℝ) : ℂ) *
          a ^ (l - 2 * j) * b ^ (2 * j)) =
      ((1 / Real.pi : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..Real.pi, (a + b * (Real.cos φ : ℂ)) ^ l := by
  have hexp : (fun φ : ℝ ↦ (a + b * (Real.cos φ : ℂ)) ^ l) =
      fun φ ↦ ∑ k ∈ Finset.range (l + 1),
        ((l.choose k : ℝ) : ℂ) * a ^ (l - k) * b ^ k * ((Real.cos φ ^ k : ℝ) : ℂ) := by
    ext φ
    rw [add_comm a, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  rw [hexp, intervalIntegral.integral_finsetSum (fun k _ ↦
      (by fun_prop : Continuous fun φ : ℝ ↦
        ((l.choose k : ℝ) : ℂ) * a ^ (l - k) * b ^ k *
          ((Real.cos φ ^ k : ℝ) : ℂ)).intervalIntegrable 0 Real.pi)]
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (l + 1),
      ((1 / Real.pi : ℝ) : ℂ) *
          ∫ φ in (0 : ℝ)..Real.pi,
            ((l.choose k : ℝ) : ℂ) * a ^ (l - k) * b ^ k * ((Real.cos φ ^ k : ℝ) : ℂ) =
        if k % 2 = 0 then
          (((l.choose k : ℝ) * ((1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ k) :
            ℝ) : ℂ) * a ^ (l - k) * b ^ k
        else 0 := fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte, Complex.ofReal_mul]
      ring
    · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
      rw [integral_cos_pow_even_eq_zero_of_odd hodd]
      simp [hev]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j ↦ 2 * j) (fun k ↦ k / 2)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hj; omega), by omega⟩)
    (fun k hk ↦ Finset.mem_range.mpr (by
      have hk' := Finset.mem_filter.mp hk
      have := Finset.mem_range.mp hk'.1
      omega))
    (fun j _ ↦ by omega)
    (fun k hk ↦ by
      have hk' := Finset.mem_filter.mp hk
      omega)
    (fun j _ ↦ rfl)

private lemma aeval_legendre_eq_eval_laplaceLegendrePoly_of_Icc (l : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ((Polynomial.aeval x (PaperLib.Polynomial.legendre l) : ℝ) : ℂ) =
      (laplaceLegendrePoly l).eval (x : ℂ) := by
  rw [Polynomial.eval_legendre_eq_trig_laplace_integral l hx]
  have heq : (fun φ : ℝ ↦
        ((x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.cos φ : ℂ)) ^ l) =
      fun φ ↦ ((x : ℂ) + (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) * (Real.cos φ : ℂ)) ^ l := by
    ext φ; ring
  rw [heq, ← eval_laplaceLegendrePoly_eq_trig_integral l (x : ℂ)
    (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))]
  rw [laplaceLegendrePoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : 2 * j ≤ l := by have := Finset.mem_range.mp hj; omega
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 :=
    Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  have hpow : (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ (2 * j) =
      ((-1 : ℝ) ^ j : ℂ) * (1 - (x : ℂ) ^ 2) ^ j := by
    rw [mul_pow, pow_mul, pow_mul, Complex.I_sq, ← Complex.ofReal_pow, hsq]
    push_cast
    ring
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]
  rw [hpow]
  push_cast
  ring

private lemma map_legendre_eq_laplaceLegendrePoly (l : ℕ) :
    (PaperLib.Polynomial.legendre l).map (algebraMap ℚ ℂ) = laplaceLegendrePoly l := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hinf : (Complex.ofReal '' Set.Icc (-1 : ℝ) 1).Infinite :=
    (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
  refine hinf.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  change Polynomial.eval (x : ℂ) ((PaperLib.Polynomial.legendre l).map (algebraMap ℚ ℂ)) =
    Polynomial.eval (x : ℂ) (laplaceLegendrePoly l)
  rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← Complex.coe_algebraMap,
    Polynomial.aeval_algebraMap_apply ℂ x (PaperLib.Polynomial.legendre l), Complex.coe_algebraMap]
  exact aeval_legendre_eq_eval_laplaceLegendrePoly_of_Icc l hx

private lemma eval_map_legendre_joukowsky (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Polynomial.aeval (Complex.joukowsky z) (PaperLib.Polynomial.legendre l) =
      ((1 / Real.pi : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..Real.pi,
          ((((1 + Real.cos φ) / 2 : ℝ) : ℂ) * z +
            (((1 - Real.cos φ) / 2 : ℝ) : ℂ) * z⁻¹) ^ l := by
  have heq : (fun φ : ℝ ↦
        ((((1 + Real.cos φ) / 2 : ℝ) : ℂ) * z +
          (((1 - Real.cos φ) / 2 : ℝ) : ℂ) * z⁻¹) ^ l) =
      fun φ ↦ (Complex.joukowsky z + ((z - z⁻¹) / 2) * (Real.cos φ : ℂ)) ^ l := by
    ext φ
    rw [Complex.joukowsky_def]
    push_cast
    ring_nf
  rw [heq, ← eval_laplaceLegendrePoly_eq_trig_integral l (Complex.joukowsky z) ((z - z⁻¹) / 2),
    Polynomial.aeval_def, ← Polynomial.eval_map, map_legendre_eq_laplaceLegendrePoly l,
    laplaceLegendrePoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1j : 1 - Complex.joukowsky z ^ 2 = -(((z - z⁻¹) / 2) ^ 2) := by
    rw [Complex.joukowsky_def]
    field_simp [hz]
    ring
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]
  have hpow : (-(((z - z⁻¹) / 2) ^ 2)) ^ j = (-1 : ℂ) ^ j * ((z - z⁻¹) / 2) ^ (2 * j) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  have hneg1 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [h1j, hpow]
  push_cast
  linear_combination ((l.choose (2 * j) : ℂ) *
    ((Real.pi : ℂ)⁻¹ * ((∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * j) : ℝ) : ℂ)) *
    Complex.joukowsky z ^ (l - 2 * j) * ((z - z⁻¹) / 2) ^ (2 * j)) * hneg1

/-- Complex Bernstein-annulus Legendre bound: for $r \ge 1$ and $r^{-1} \le \|z\| \le r$,
$\|P_l(\mathrm{joukowsky}\,z)\| \le r^l$. -/
theorem norm_aeval_legendre_complex_le_of_joukowsky (l : ℕ) {r : ℝ} (hr : 1 ≤ r) {z : ℂ}
    (hz1 : r⁻¹ ≤ ‖z‖) (hz2 : ‖z‖ ≤ r) :
    ‖Polynomial.aeval (Complex.joukowsky z) (PaperLib.Polynomial.legendre l)‖ ≤ r ^ l := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hz_pos : 0 < ‖z‖ := (inv_pos.mpr hr_pos).trans_le hz1
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  rw [eval_map_legendre_joukowsky l hz_ne, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hbd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi,
      ‖((((1 + Real.cos φ) / 2 : ℝ) : ℂ) * z +
        (((1 - Real.cos φ) / 2 : ℝ) : ℂ) * z⁻¹) ^ l‖ ≤ r ^ l := fun φ _ ↦ by
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ l
    have hc1 : 0 ≤ (1 + Real.cos φ) / 2 := by linarith [Real.neg_one_le_cos φ]
    have hc2 : 0 ≤ (1 - Real.cos φ) / 2 := by linarith [Real.cos_le_one φ]
    have hinv : ‖z⁻¹‖ ≤ r := by
      rw [norm_inv]
      exact inv_le_of_inv_le₀ hr_pos hz1
    calc ‖(((1 + Real.cos φ) / 2 : ℝ) : ℂ) * z + (((1 - Real.cos φ) / 2 : ℝ) : ℂ) * z⁻¹‖
      _ ≤ ‖(((1 + Real.cos φ) / 2 : ℝ) : ℂ) * z‖ +
            ‖(((1 - Real.cos φ) / 2 : ℝ) : ℂ) * z⁻¹‖ := norm_add_le _ _
      _ = ((1 + Real.cos φ) / 2) * ‖z‖ + ((1 - Real.cos φ) / 2) * ‖z⁻¹‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc1,
            abs_of_nonneg hc2]
      _ ≤ ((1 + Real.cos φ) / 2) * r + ((1 - Real.cos φ) / 2) * r := by
          gcongr
      _ = r := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
    (C := r ^ l) fun φ hφ ↦ by
      rw [Set.uIoc_of_le Real.pi_pos.le] at hφ
      exact hbd φ ⟨hφ.1.le, hφ.2⟩
  rw [sub_zero, abs_of_pos Real.pi_pos] at hint
  calc (1 / Real.pi) *
        ‖∫ φ in (0 : ℝ)..Real.pi,
          ((((1 + Real.cos φ) / 2 : ℝ) : ℂ) * z +
            (((1 - Real.cos φ) / 2 : ℝ) : ℂ) * z⁻¹) ^ l‖
    _ ≤ (1 / Real.pi) * (r ^ l * Real.pi) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = r ^ l := by field_simp [Real.pi_pos.ne']

/-- Complex open Bernstein-ellipse bound $\|P_l(w)\| \le r^l$ for $w \in \mathcal{E}_r$,
$r > 1$. -/
theorem norm_aeval_legendre_complex_le_of_mem_bernsteinEllipse (l : ℕ) {r : ℝ} (hr : 1 < r)
    {w : ℂ} (hw : w ∈ Complex.bernsteinEllipse r) :
    ‖Polynomial.aeval w (PaperLib.Polynomial.legendre l)‖ ≤ r ^ l := by
  rw [Complex.bernsteinEllipse_def] at hw
  obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hw
  exact norm_aeval_legendre_complex_le_of_joukowsky l hr.le hz1.le hz2.le

/-- Complex closed Bernstein-ellipse bound $\|P_l(w)\| \le r^l$ for
$w \in \overline{\mathcal{E}_r}$, $r > 1$. -/
theorem norm_aeval_legendre_complex_le_of_mem_closure_bernsteinEllipse (l : ℕ) {r : ℝ}
    (hr : 1 < r) {w : ℂ} (hw : w ∈ closure (Complex.bernsteinEllipse r)) :
    ‖Polynomial.aeval w (PaperLib.Polynomial.legendre l)‖ ≤ r ^ l := by
  have hcont : Continuous fun u : ℂ ↦ ‖Polynomial.aeval u (PaperLib.Polynomial.legendre l)‖ := by
    rw [show (fun u : ℂ ↦ ‖Polynomial.aeval u (PaperLib.Polynomial.legendre l)‖) =
        fun u ↦ ‖((PaperLib.Polynomial.legendre l).map (algebraMap ℚ ℂ)).eval u‖ by
      ext u; simp [Polynomial.aeval_def]]
    fun_prop
  exact closure_minimal (fun u hu ↦ norm_aeval_legendre_complex_le_of_mem_bernsteinEllipse l hr hu)
    (isClosed_le hcont continuous_const) hw

/-- Real out-of-distribution bound $|P_l(x)| \le \zeta(\omega)^l$ for $\omega \ge 1$ and
$|x| \le \omega$. -/
theorem abs_aeval_legendre_real_le_zeta (l : ℕ) {ω x : ℝ} (hω : 1 ≤ ω) (hx : |x| ≤ ω) :
    |Polynomial.aeval x (PaperLib.Polynomial.legendre l)| ≤ (zeta ω) ^ l := by
  rcases eq_or_lt_of_le hω with rfl | hω1
  · rw [zeta_one, one_pow, Polynomial.aeval_legendre_eq_eval_sphericalGegenbauerPoly]
    exact Polynomial.abs_eval_sphericalGegenbauerPoly_le_one (by omega) l (abs_le.mp hx)
  · have hzeta : 1 < zeta ω := one_lt_zeta hω1
    have hw : (x : ℂ) ∈ closure (Complex.bernsteinEllipse (zeta ω)) := by
      rw [mem_closure_bernsteinEllipse_iff hzeta, Complex.bernsteinSemiMajor_def,
        joukowskyReal_zeta hω]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, div_pow]
      have hω0 : 0 < ω := zero_lt_one.trans hω1
      rw [div_le_one (sq_pos_of_pos hω0), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hbd := norm_aeval_legendre_complex_le_of_mem_closure_bernsteinEllipse l hzeta hw
    have hcoe : ((Polynomial.aeval x (PaperLib.Polynomial.legendre l) : ℝ) : ℂ) =
        Polynomial.aeval (x : ℂ) (PaperLib.Polynomial.legendre l) := by
      rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply]
    simpa [← hcoe] using hbd

/-- Uniform out-of-distribution bound $|\Psi_{\bm{n}}(\bm{x})| \le w_{\bm{n}}$ on
$D_{\bm{\omega}}$ (`Eq. Psi-OOD-bound`). -/
theorem abs_tensorLegPoly_le_oodWeight {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) (n : ℕ →₀ ℕ)
    {x : ℕ → ℝ} (hx : x ∈ hyperrectBox ω) :
    |tensorLegPoly n x| ≤ oodWeight ω n := by
  rw [tensorLegPoly_def, oodWeight_def, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  rw [univLegPoly_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (abs_aeval_legendre_real_le_zeta (n j) (hω j) (hx j)) (Real.sqrt_nonneg _)

end BernsteinLegendreBounds

end

end Papers.arxiv_2609_36709
