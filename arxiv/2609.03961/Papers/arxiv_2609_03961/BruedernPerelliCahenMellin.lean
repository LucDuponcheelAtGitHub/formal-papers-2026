module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Inversion
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.LSeries.Dirichlet

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Papers.arxiv_2609_03961.BruedernPerelliMeanSquare
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Complex Cahen–Mellin Identity and GRH Integrand Regularity

This module proves the complex Cahen–Mellin identity on $\mathrm{Re}(s) = 2$ for
$\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$ and establishes the analytic continuation,
meromorphy at $s = 1$, horizontal-strip growth bound, and vertical-line $L^1$ integrability of
the squarefree Dirichlet contour integrand conditional on `GeneralizedRiemannHypothesis` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_03961.holomorphicMellinInv_two_Gamma_eq_cexp_neg`,
  `Papers.arxiv_2609_03961.tsum_moebius_sq_mul_dirichlet_cexp_eq_integral_two`
- `Papers.arxiv_2609_03961.invSqLFunction`, `Papers.arxiv_2609_03961.abelContourIntegrand`,
  `Papers.arxiv_2609_03961.differentiableAt_abelContourIntegrand`,
  `Papers.arxiv_2609_03961.meromorphicAt_abelContourIntegrand_one`
- `Papers.arxiv_2609_03961.integrable_abelContourIntegrand_two`,
  `Papers.arxiv_2609_03961.integrable_abelContourIntegrand_sigma`

## Source correspondence

Section 6 (`sec:three`, `\eqref{eq:S-tilde}`, `\eqref{eq:BP-lemma4}`) of `arXiv:2609.03961`
(`[BP, Section 4]`).

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ArithmeticFunction.Moebius BigOperators Real Topology

namespace Papers.arxiv_2609_03961

section CahenMellinTwo

private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi)

/-- Positivity of $\mathrm{Re}(z)$ is equivalent to $z \ne 0$ and $|\arg z| < \pi / 2$. -/
theorem re_pos_iff_ne_zero_and_abs_arg_lt_pi_div_two {z : ℂ} :
    0 < z.re ↔ z ≠ 0 ∧ |z.arg| < Real.pi / 2 := by
  rw [Complex.abs_arg_lt_pi_div_two_iff]
  exact ⟨fun hz ↦ ⟨fun h ↦ by simp [h] at hz, Or.inl hz⟩, fun ⟨hz0, h⟩ ↦ h.resolve_right hz0⟩

/-- Complex power identity $(z^{-1})^s = z^{-s}$ for $\mathrm{Re}(z) > 0$. -/
theorem inv_cpow_eq_cpow_neg_of_re_pos {z : ℂ} (hz : 0 < z.re) (s : ℂ) :
    (z⁻¹) ^ s = z ^ (-s) := by
  obtain ⟨hz0, hz_arg⟩ := re_pos_iff_ne_zero_and_abs_arg_lt_pi_div_two.mp hz
  rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hz0), Complex.cpow_def_of_ne_zero hz0,
    Complex.log_inv z (by linarith [le_abs_self z.arg, Real.pi_pos])]
  congr 1; ring

private lemma add_abs_le_mul_exp {η : ℝ} (hη : 0 < η) {A : ℝ} (hA : 0 ≤ A) (t : ℝ) :
    A + |t| ≤ (A + η⁻¹) * Real.exp (η * |t|) := by
  have h1 : η * |t| ≤ Real.exp (η * |t|) := by linarith [Real.add_one_le_exp (η * |t|)]
  have h2 : |t| ≤ η⁻¹ * Real.exp (η * |t|) := by
    simpa [inv_mul_cancel_left₀ hη.ne'] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη.le)
  nlinarith [Real.one_le_exp (mul_nonneg hη.le (abs_nonneg t))]

private lemma norm_Gamma_two_add_mul_I_le_exp_decay {θ₀ : ℝ} (hθ : θ₀ < Real.pi / 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ,
      ‖Complex.Gamma ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := RiemannZeta.exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  set η : ℝ := (Real.pi / 2 - θ₀) / 2 with hη_def
  have hη : 0 < η := by rw [hη_def]; linarith
  refine ⟨c₂ * (1 + η⁻¹) ^ 2, by positivity, fun t ↦ ?_⟩
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hG := (hst s (by simp [s]; norm_num) (by simp [s])).2
  rw [show s.re = 2 by simp [s], show |s.im| = |t| by simp [s],
    show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at hG
  have h1 : (1 + |t|) ^ (3 / 2 : ℝ) ≤ (1 + |t|) ^ 2 := by
    rw [← Real.rpow_natCast (1 + |t|) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)
  have hpow : (1 + |t|) ^ (3 / 2 : ℝ) ≤ (1 + η⁻¹) ^ 2 * Real.exp (2 * η * |t|) :=
    h1.trans ((pow_le_pow_left₀ (by positivity) (add_abs_le_mul_exp hη zero_le_one t) 2).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring))
  calc ‖Complex.Gamma s‖
      ≤ c₂ * ((1 + η⁻¹) ^ 2 * Real.exp (2 * η * |t|)) * Real.exp (-Real.pi * |t| / 2) :=
        hG.trans (by gcongr)
    _ = c₂ * (1 + η⁻¹) ^ 2 * (Real.exp (2 * η * |t|) * Real.exp (-Real.pi * |t| / 2)) := by ring
    _ = c₂ * (1 + η⁻¹) ^ 2 * Real.exp (-θ₀ * |t|) := by
        rw [← Real.exp_add]; congr 2; rw [hη_def]; ring

private lemma continuous_Gamma_vertical {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hnot_neg : ∀ m : ℕ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ContinuousAt.comp (Complex.differentiableAt_Gamma _ hnot_neg).continuousAt
    (by fun_prop : Continuous fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I).continuousAt

/-- Complex Cahen–Mellin identity on $\mathrm{Re}(s) = 2$ for $\mathrm{Re}(z) > 0$. -/
theorem holomorphicMellinInv_two_Gamma_eq_cexp_neg {z : ℂ} (hz : 0 < z.re) :
    holomorphicMellinInv 2 Complex.Gamma z = Complex.exp (-z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hAn : AnalyticOnNhd ℂ (holomorphicMellinInv 2 Complex.Gamma) U := fun w hw ↦ by
    obtain ⟨hw0, hw_arg⟩ := re_pos_iff_ne_zero_and_abs_arg_lt_pi_div_two.mp hw
    set θ₀ : ℝ := (|w.arg| + Real.pi / 2) / 2 with hθ_def
    obtain ⟨M, _, hM_bd⟩ :=
      norm_Gamma_two_add_mul_I_le_exp_decay (θ₀ := θ₀) (by rw [hθ_def]; linarith)
    exact analyticOnNhd_holomorphicMellinInv_of_exp_decay_of_le_pi
      (by rw [hθ_def]; linarith [Real.pi_pos] : θ₀ ≤ Real.pi)
      (continuous_Gamma_vertical two_pos).aestronglyMeasurable
      (fun t ↦ by simpa using hM_bd t) w ⟨hw0, by rw [hθ_def]; linarith⟩
  have hAn_exp : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.exp (-w)) U := fun w _ ↦
    (Complex.differentiable_exp.comp differentiable_id.neg).analyticAt w
  have hFreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      holomorphicMellinInv 2 Complex.Gamma w = Complex.exp (-w) := by
    let u : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hu_tend : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr
            fun n ↦ by simp [one_div])
        rw [add_zero] at h1
        exact ((Complex.continuous_ofReal.tendsto 1).comp h1).congr fun n ↦ by simp [u]
      · have hre := congrArg Complex.re (Set.mem_singleton_iff.mp h)
        simp only [u, ofReal_re, one_re, add_eq_left, inv_eq_zero] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]
    intro hev; obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_tend.eventually hev)
    refine hN N le_rfl ?_
    set x : ℝ := 1 + ((N : ℝ) + 1)⁻¹; have hx : 0 < x := by positivity
    change holomorphicMellinInv 2 Complex.Gamma (x : ℂ) = Complex.exp (-(x : ℂ))
    rw [holomorphicMellinInv_ofReal_eq_mellinInv 2 Complex.Gamma hx,
      Complex.mellinInv_Gamma two_pos hx, ← Complex.ofReal_neg, Complex.ofReal_exp]
  exact hAn.eqOn_of_preconnected_of_frequently_eq hAn_exp
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hFreq hz

private lemma log_natCast_mul_of_pos {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ≠ 0) :
    Complex.log ((m : ℂ) * z) = (Real.log m : ℂ) + Complex.log z := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine Complex.ext (by simp [Complex.log_re, Real.log_mul hmR.ne' (norm_ne_zero_iff.mpr hz)]) ?_
  simp only [add_im, Complex.log_im, ofReal_im, zero_add]
  rw [← Complex.ofReal_natCast, Complex.arg_real_mul z hmR]

/-- Modulus of $z^{-(\sigma + it)}$ along a vertical line for $z \ne 0$. -/
theorem norm_cpow_neg_vertical {z : ℂ} (hz : z ≠ 0) (σ t : ℝ) :
    ‖z ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ = ‖z‖ ^ (-σ) * Real.exp (t * z.arg) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * -((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      -σ * Real.log ‖z‖ + t * z.arg := by
    simp only [mul_re, neg_re, add_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, neg_im, add_im, mul_im, zero_add, Complex.log_re, Complex.log_im]
    ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm (Real.log ‖z‖)]

private lemma norm_cpow_neg_vertical_le {z : ℂ} (hz : z ≠ 0) (σ t : ℝ) :
    ‖z ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ ‖z‖ ^ (-σ) * Real.exp (|z.arg| * |t|) := by
  rw [norm_cpow_neg_vertical hz σ t]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact (le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])

private noncomputable def invSqNatSeq (m : ℕ) : ℝ := if m = 0 then 0 else 1 / (m : ℝ) ^ 2

private lemma summable_invSqNatSeq : Summable invSqNatSeq :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).congr fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm0 <;> simp [invSqNatSeq, *]

private lemma norm_lSeriesTerm_moebius_sq_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) (m : ℕ) :
    ‖LSeries.term (fun k : ℕ ↦ (μ k : ℂ) ^ 2 * χ k) s m‖ ≤ invSqNatSeq m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [invSqNatSeq]
  rw [LSeries.term_of_ne_zero hm0, norm_div, norm_mul, norm_pow,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm0), hs, Real.rpow_two,
    invSqNatSeq, ite_eq_right hm0]
  have hmu : ‖(μ m : ℂ)‖ ≤ 1 := by
    simpa using (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := m))
  have hmu2 : ‖(μ m : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (μ m : ℂ)]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul hmu2 (χ.norm_le_one m) (norm_nonneg _) zero_le_one).trans (by norm_num))
    (by positivity)

/-- Vertical-line Cahen–Mellin representation on $\mathrm{Re}(s) = 2$ for $\mathrm{Re}(z) > 0$. -/
theorem tsum_moebius_sq_mul_dirichlet_cexp_eq_integral_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.re) :
    (∑' m : ℕ, (μ m : ℂ) ^ 2 * χ m * Complex.exp (-(m : ℂ) * z)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
        z ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.Gamma ((2 : ℂ) + (t : ℂ) * Complex.I) *
          (χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I) /
            (χ ^ 2).LFunction (2 * ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
  obtain ⟨hz0, hz_arg⟩ := re_pos_iff_ne_zero_and_abs_arg_lt_pi_div_two.mp hz
  set θ₀ : ℝ := (|z.arg| + Real.pi / 2) / 2 with hθ_def
  obtain ⟨M, _, hG_bd⟩ :=
    norm_Gamma_two_add_mul_I_le_exp_decay (θ₀ := θ₀) (by rw [hθ_def]; linarith)
  let sOf : ℝ → ℂ := fun t ↦ (2 : ℂ) + (t : ℂ) * Complex.I
  let F : ℕ → ℝ → ℂ := fun m t ↦ z ^ (-sOf t) * Complex.Gamma (sOf t) *
    LSeries.term (fun k : ℕ ↦ (μ k : ℂ) ^ 2 * χ k) (sOf t) m
  let G : ℝ → ℝ := fun t ↦ ‖z‖ ^ (-2 : ℝ) * M * Real.exp (-(θ₀ - |z.arg|) * |t|)
  have hG_int : Integrable G volume :=
    (integrable_exp_neg_mul_abs (by rw [hθ_def]; linarith)).const_mul (‖z‖ ^ (-2 : ℝ) * M)
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) volume := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [show F 0 = 0 from funext fun _ ↦ by simp [F]]; exact aestronglyMeasurable_const
    · have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      refine Continuous.aestronglyMeasurable (Continuous.mul (Continuous.mul ?_ ?_) ?_)
      · simp_rw [Complex.cpow_def_of_ne_zero hz0, sOf]; fun_prop
      · simpa [sOf] using continuous_Gamma_vertical two_pos
      · simp_rw [LSeries.term_of_ne_zero hm0, div_eq_mul_inv, ← Complex.cpow_neg,
          Complex.cpow_def_of_ne_zero hm_ne, sOf]; fun_prop
  have hF_bd : ∀ m : ℕ, ∀ᵐ t : ℝ ∂volume, ‖F m t‖ ≤ invSqNatSeq m * G t := fun m ↦
    Eventually.of_forall fun t ↦ by
      have hz_norm : ‖z ^ (-sOf t)‖ ≤ ‖z‖ ^ (-2 : ℝ) * Real.exp (|z.arg| * |t|) := by
        simpa [sOf] using norm_cpow_neg_vertical_le hz0 2 t
      dsimp only [F, G]; rw [norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul hz_norm (hG_bd t) (norm_nonneg _) (by positivity))
        (norm_lSeriesTerm_moebius_sq_le χ (by simp [sOf]) m)
        (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show (‖z‖ ^ (-2 : ℝ) * Real.exp (|z.arg| * |t|)) * (M * Real.exp (-θ₀ * |t|)) *
        invSqNatSeq m = invSqNatSeq m * (‖z‖ ^ (-2 : ℝ) * M *
          (Real.exp (|z.arg| * |t|) * Real.exp (-θ₀ * |t|))) by ring, ← Real.exp_add]
      congr 3; ring
  have hSwap := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun m t ↦ invSqNatSeq m * G t) hF_meas hF_bd
    (Eventually.of_forall fun t ↦ summable_invSqNatSeq.mul_right (G t))
    ((hG_int.const_mul (∑' m : ℕ, invSqNatSeq m)).congr
      (Eventually.of_forall fun _ ↦ tsum_mul_right.symm))
    (Eventually.of_forall fun t ↦ by
      have hs1 : 1 < (sOf t).re := by simp [sOf]
      have hsum := (lSeriesSummable_moebius_sq_mul_dirichlet χ hs1).LSeriesHasSum
      rw [lSeries_moebius_sq_mul_dirichlet_eq χ hs1] at hsum
      exact hsum.mul_left (z ^ (-sOf t) * Complex.Gamma (sOf t)))
  have hTerm_eq : ∀ m : ℕ, (μ m : ℂ) ^ 2 * χ m * Complex.exp (-(m : ℂ) * z) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, F m t := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [F]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hmz_re : 0 < ((m : ℂ) * z).re := by
      rw [← Complex.ofReal_natCast, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact mul_pos (Nat.cast_pos.mpr hm_pos) hz
    rw [show -(m : ℂ) * z = -((m : ℂ) * z) by ring,
      ← holomorphicMellinInv_two_Gamma_eq_cexp_neg hmz_re, holomorphicMellinInv_apply,
      smul_eq_mul, ← mul_assoc, mul_comm ((μ m : ℂ) ^ 2 * χ m) (2 * Real.pi : ℂ)⁻¹,
      mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F, sOf]
    rw [LSeries.term_of_ne_zero hm0, smul_eq_mul, log_natCast_mul_of_pos hm_pos hz0,
      mul_add, Complex.exp_add]
    have hm_pow : Complex.exp (-(((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log m : ℂ)) =
        (((m : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, ← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm0), ← Complex.ofReal_natCast,
        Complex.ofReal_log (Nat.cast_nonneg m), mul_comm]
    have hz_pow : Complex.exp (-(((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) =
        z ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, Complex.cpow_def_of_ne_zero hz0, mul_comm]
    rw [hm_pow, hz_pow, div_eq_mul_inv, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]; ring
  simpa only [← hTerm_eq] using (hSwap.mul_left (2 * Real.pi : ℂ)⁻¹).tsum_eq

end CahenMellinTwo

section VerticalIntegrability

private lemma differentiable_eulerProd (q : ℕ) :
    Differentiable ℂ fun w : ℂ ↦ ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w)) := by
  classical
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, 0 < p) →
      Differentiable ℂ fun w : ℂ ↦ ∏ p ∈ S, (1 - (p : ℂ) ^ (-w)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hpS ih =>
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p (Finset.mem_insert_self p S)).ne'
      have hfac : Differentiable ℂ fun w : ℂ ↦ 1 - (p : ℂ) ^ (-w) :=
        (differentiable_const 1).sub
          (Differentiable.const_cpow differentiable_id.neg (Or.inl hp_ne))
      have hmul : Differentiable ℂ fun w : ℂ ↦
          (1 - (p : ℂ) ^ (-w)) * ∏ r ∈ S, (1 - (r : ℂ) ^ (-w)) :=
        hfac.mul (ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))
      simpa [Finset.prod_insert hpS] using hmul
  exact hprod q.primeFactors fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private lemma eulerProd_ne_zero (q : ℕ) {w : ℂ} (hw : 0 < w.re) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ sub_ne_zero.mpr fun h ↦ ?_
  have hp2 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hnorm := congrArg norm h
  rw [norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
    neg_re] at hnorm
  linarith [Real.rpow_lt_one_of_one_lt_of_neg hp2 (neg_lt_zero.mpr hw)]

/-- Holomorphic continuation of $L(2s, \chi^2)^{-1}$ on $\mathrm{Re}(s) > \frac{1}{4}$. -/
noncomputable def invSqLFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if (χ ^ 2).conductor = 1 then
    (2 * s - 1) / (DirichletCharacter.LFunctionTrivChar₁ 1 (2 * s) *
      ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(2 * s))))
  else ((χ ^ 2).LFunction (2 * s))⁻¹

/-- Definitional unfolding of `invSqLFunction`. -/
theorem invSqLFunction_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    invSqLFunction χ s = if (χ ^ 2).conductor = 1 then
      (2 * s - 1) / (DirichletCharacter.LFunctionTrivChar₁ 1 (2 * s) *
        ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(2 * s))))
    else ((χ ^ 2).LFunction (2 * s))⁻¹ := by rfl

/-- Away from $s = \frac{1}{2}$, `invSqLFunction χ s` equals `((χ ^ 2).LFunction (2 * s))⁻¹`. -/
theorem invSqLFunction_eq_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1 / 2) : invSqLFunction χ s = ((χ ^ 2).LFunction (2 * s))⁻¹ := by
  have h2s : 2 * s ≠ 1 := fun h ↦ hs (by linear_combination (1 / 2 : ℂ) * h)
  rw [invSqLFunction_def]
  by_cases hχ2 : χ ^ 2 = 1
  · rw [ite_eq_left (DirichletCharacter.eq_one_iff_conductor_eq_one.mp hχ2), hχ2]
    change (2 * s - 1) / (DirichletCharacter.LFunctionTrivChar₁ 1 (2 * s) *
        ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(2 * s)))) =
      (DirichletCharacter.LFunctionTrivChar q (2 * s))⁻¹
    have htriv1 : DirichletCharacter.LFunctionTrivChar₁ 1 (2 * s) =
        (2 * s - 1) * riemannZeta (2 * s) := by
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h2s,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    rw [htriv1, DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) h2s,
      mul_assoc (2 * s - 1), mul_comm (riemannZeta (2 * s)),
      div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h2s), one_mul]
  · rw [ite_eq_right (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hχ2)]

/-- Complex differentiability of `invSqLFunction χ` on $\mathrm{Re}(s) > \frac{1}{4}$ under GRH. -/
theorem differentiableOn_invSqLFunction (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (invSqLFunction χ) {s : ℂ | 1 / 4 < s.re} := by
  intro s hs
  have hs_re : 1 / 4 < s.re := hs
  have h2s_re : 1 / 2 < (2 * s).re := by simp; linarith
  have h2mul : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * w) s := by fun_prop
  by_cases hχ2 : χ ^ 2 = 1
  · have hc1 : (χ ^ 2).conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp hχ2
    rw [show invSqLFunction χ = fun w : ℂ ↦
      (2 * w - 1) / (DirichletCharacter.LFunctionTrivChar₁ 1 (2 * w) *
        ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(2 * w)))) from
      funext fun w ↦ by rw [invSqLFunction_def, ite_eq_left hc1]]
    have hne1 : DirichletCharacter.LFunctionTrivChar₁ 1 (2 * s) ≠ 0 := by
      rcases eq_or_ne (2 * s) 1 with h1 | h1
      · rw [h1]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
      · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1,
          DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
        exact mul_ne_zero (sub_ne_zero.mpr h1)
          (riemannZeta_ne_zero_of_half_lt_re hGRH.riemannHypothesis h2s_re h1)
    exact ((h2mul.sub (differentiableAt_const 1)).div
      ((((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) (2 * s)).comp s h2mul).mul
        (((differentiable_eulerProd q) (2 * s)).comp s h2mul))
      (mul_ne_zero hne1 (eulerProd_ne_zero q (by linarith)))).differentiableWithinAt
  · have hc1 : (χ ^ 2).conductor ≠ 1 := mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hχ2
    rw [show invSqLFunction χ = fun w : ℂ ↦ ((χ ^ 2).LFunction (2 * w))⁻¹ from
      funext fun w ↦ by rw [invSqLFunction_def, ite_eq_right hc1]]
    exact (((DirichletCharacter.differentiableAt_LFunction (χ ^ 2) (2 * s) (.inr hχ2)).comp s
      h2mul).inv (hGRH.LFunction_ne_zero_of_half_lt_re_of_ne_one hχ2 h2s_re)).differentiableWithinAt

/-- Polynomial upper bound for `invSqLFunction` on horizontal strips under GRH. -/
theorem norm_invSqLFunction_le_poly_on_horiz (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 + δ ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖invSqLFunction χ s‖ ≤ C * (1 + |s.im|) := by
  obtain ⟨C_L, hCL, hinv⟩ := exists_inv_norm_LFunction_le_of_grh hGRH
    (by linarith : 0 < 2 * δ) (by linarith) one_pos
  refine ⟨max 4 (C_L * (q : ℝ) * 8), by positivity, fun s hs_lo _ him ↦ ?_⟩
  have hs_ne : s ≠ 1 / 2 := fun h ↦ by subst h; norm_num at him
  rw [invSqLFunction_eq_inv χ hs_ne, norm_inv]
  set w : ℂ := 2 * s
  have hw_im : |w.im| = 2 * |s.im| := by
    simp only [w, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rcases le_or_gt w.re 2 with hw2 | hw2
  · have hw_dist : 1 / 2 ≤ ‖w - 1‖ := by
      have : |w.im| ≤ ‖w - 1‖ := by simpa using Complex.abs_im_le_norm (w - 1)
      linarith
    have hbd := hinv (χ ^ 2) w (by simp [w]; linarith) hw2 (Or.inr hw_dist)
    rw [Real.rpow_one, Real.rpow_one] at hbd
    exact (hbd.trans (by gcongr; linarith)).trans
      ((by ring : C_L * (q : ℝ) * (8 * (1 + |s.im|)) = (C_L * (q : ℝ) * 8) * (1 + |s.im|)).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · have hge := DirichletCharacter.one_fourth_le_norm_LFunction_of_two_le_re (χ ^ 2) hw2.le
    have hle4 : ‖(χ ^ 2).LFunction w‖⁻¹ ≤ 4 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hge; norm_num at this; exact this
    exact (hle4.trans (le_mul_of_one_le_right (by norm_num) (by linarith))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Regularized Cahen–Mellin contour integrand on $\mathrm{Re}(s) > \frac{1}{4}$. -/
noncomputable def abelContourIntegrand {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z s : ℂ) : ℂ :=
  z ^ (-s) * Complex.Gamma s * (χ.LFunction s * invSqLFunction χ s)

/-- Definitional unfolding of `abelContourIntegrand`. -/
theorem abelContourIntegrand_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z s : ℂ) :
    abelContourIntegrand χ z s =
      z ^ (-s) * Complex.Gamma s * (χ.LFunction s * invSqLFunction χ s) := by rfl

/-- For $s \ne 1 / 2$, `abelContourIntegrand` equals $z^{-s}\Gamma(s)L(s,\chi)/L(2s,\chi^2)$. -/
theorem abelContourIntegrand_eq_div {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) {s : ℂ} (hs : s ≠ 1 / 2) :
    abelContourIntegrand χ z s =
      z ^ (-s) * Complex.Gamma s * (χ.LFunction s / (χ ^ 2).LFunction (2 * s)) := by
  rw [abelContourIntegrand_def, invSqLFunction_eq_inv χ hs, div_eq_mul_inv]

/-- Complex differentiability of `abelContourIntegrand χ z` on $\mathrm{Re}(s) > \frac{1}{4}$
away from $s = 1$ (when $\chi = 1$) under `GeneralizedRiemannHypothesis`. -/
theorem differentiableAt_abelContourIntegrand (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z ≠ 0)
    {s : ℂ} (hs_re : 1 / 4 < s.re) (hs1 : s ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (abelContourIntegrand χ z) s := by
  have h2 : DifferentiableAt ℂ Complex.Gamma s :=
    Complex.differentiableAt_Gamma s fun m h ↦ by
      have hre := congrArg Complex.re h; simp only [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have h4 : DifferentiableAt ℂ (invSqLFunction χ) s :=
    ((differentiableOn_invSqLFunction hGRH χ).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re) s hs_re).differentiableAt
  exact ((Differentiable.const_cpow differentiable_id.neg (Or.inl hz) s).mul h2).mul
    ((DirichletCharacter.differentiableAt_LFunction χ s hs1).mul h4)

private lemma continuous_abelContourIntegrand_vertical (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z ≠ 0)
    {σ : ℝ} (hσ : 1 / 4 < σ) (hσ1 : σ ≠ 1) :
    Continuous fun t : ℝ ↦ abelContourIntegrand χ z ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  refine (DifferentiableOn.continuousOn fun s (hs : s ∈ {s : ℂ | 1 / 4 < s.re} \ {1}) ↦
    (differentiableAt_abelContourIntegrand hGRH χ hz hs.1
      (.inl (Set.notMem_singleton_iff.mp hs.2))).differentiableWithinAt).comp_continuous
    (by fun_prop) fun t ↦ ⟨by simpa using hσ, fun h ↦ hσ1 ?_⟩
  simpa using congrArg Complex.re (Set.mem_singleton_iff.mp h)

/-- Meromorphy of the principal-character `abelContourIntegrand` at $s = 1$ under GRH. -/
theorem meromorphicAt_abelContourIntegrand_one (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] {z : ℂ} (hz : z ≠ 0) :
    MeromorphicAt (abelContourIntegrand (1 : DirichletCharacter ℂ q) z) 1 := by
  let U : Set ℂ := {s : ℂ | 1 / 4 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h1U : (1 : ℂ) ∈ U := by simp [U]; norm_num
  have hd : ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      DifferentiableAt ℂ (abelContourIntegrand (1 : DirichletCharacter ℂ q) z) s := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds h1U), self_mem_nhdsWithin] with s hsU hs1
    exact differentiableAt_abelContourIntegrand hGRH 1 hz hsU (.inl hs1)
  let g : ℂ → ℂ := fun s ↦
    z ^ (-s) * Complex.Gamma s * (DirichletCharacter.LFunctionTrivChar₁ 1 s *
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) *
      invSqLFunction (1 : DirichletCharacter ℂ q) s)
  have h2 : ContinuousAt Complex.Gamma 1 :=
    (Complex.differentiableAt_Gamma 1 fun m h ↦ by
      have hre := congrArg Complex.re h; simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have h5 : ContinuousAt (invSqLFunction (1 : DirichletCharacter ℂ q)) 1 :=
    ((differentiableOn_invSqLFunction hGRH 1).analyticOnNhd
      hU_open 1 h1U).differentiableAt.continuousAt
  have hg_cont : ContinuousAt g 1 :=
    (((Differentiable.const_cpow differentiable_id.neg (Or.inl hz) 1).continuousAt).mul h2).mul
      (((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1 1).continuousAt.mul
        (differentiable_eulerProd q 1).continuousAt).mul h5)
  refine TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd
    ((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs1
  have hs_ne : s ≠ 1 := hs1
  dsimp only [g]; rw [abelContourIntegrand_def]
  have htriv : (1 : DirichletCharacter ℂ q).LFunction s =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs_ne
  have htriv1 : DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  rw [htriv, htriv1]; ring

/-- Vertical integrability of `abelContourIntegrand` along $\mathrm{Re}(s) = 2$ under GRH. -/
theorem integrable_abelContourIntegrand_two (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.re) :
    Integrable fun t : ℝ ↦ abelContourIntegrand χ z (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  obtain ⟨hz0, hz_arg⟩ := re_pos_iff_ne_zero_and_abs_arg_lt_pi_div_two.mp hz
  set θ₀ : ℝ := (|z.arg| + Real.pi / 2) / 2 with hθ_def
  obtain ⟨M, _, hG_bd⟩ :=
    norm_Gamma_two_add_mul_I_le_exp_decay (θ₀ := θ₀) (by rw [hθ_def]; linarith)
  have hcont := continuous_abelContourIntegrand_vertical hGRH χ hz0 (σ := 2)
    (by norm_num) (by norm_num)
  refine ((integrable_exp_neg_mul_abs (by rw [hθ_def]; linarith : 0 < θ₀ - |z.arg|)).const_mul
      (‖z‖ ^ (-2 : ℝ) * M * ∑' m : ℕ, invSqNatSeq m)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
  set s : ℂ := ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs_ne : s ≠ 1 / 2 := fun h ↦ by
    have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have hs1 : 1 < s.re := by simp [s]
  rw [abelContourIntegrand_eq_div χ z hs_ne, ← lSeries_moebius_sq_mul_dirichlet_eq χ hs1,
    norm_mul, norm_mul]
  have hsum := lSeriesSummable_moebius_sq_mul_dirichlet χ hs1
  have hL_bd : ‖LSeries (fun k : ℕ ↦ (μ k : ℂ) ^ 2 * χ k) s‖ ≤ ∑' m : ℕ, invSqNatSeq m :=
    (norm_tsum_le_tsum_norm hsum.norm).trans
      (hsum.norm.tsum_le_tsum (norm_lSeriesTerm_moebius_sq_le χ (by simp [s])) summable_invSqNatSeq)
  have ha_nn : 0 ≤ ∑' m : ℕ, invSqNatSeq m :=
    tsum_nonneg fun m ↦ by dsimp [invSqNatSeq]; split_ifs <;> positivity
  have hG_t : ‖Complex.Gamma s‖ ≤ M * Real.exp (-θ₀ * |t|) := by
    simpa only [s, Complex.ofReal_ofNat] using hG_bd t
  refine (mul_le_mul (mul_le_mul (norm_cpow_neg_vertical_le hz0 2 t) hG_t
    (norm_nonneg _) (by positivity)) hL_bd (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show (‖z‖ ^ (-2 : ℝ) * Real.exp (|z.arg| * |t|)) * (M * Real.exp (-θ₀ * |t|)) *
      (∑' m : ℕ, invSqNatSeq m) = ‖z‖ ^ (-2 : ℝ) * M * (∑' m : ℕ, invSqNatSeq m) *
      (Real.exp (|z.arg| * |t|) * Real.exp (-θ₀ * |t|)) by ring, ← Real.exp_add]
  congr 2; ring

/-- Vertical integrability of `abelContourIntegrand` along $\mathrm{Re}(s) = \frac{1}{4} + \delta$
($0 < \delta < \frac{1}{4}$) for $\mathrm{Re}(z) > 0$ under `GeneralizedRiemannHypothesis`. -/
theorem integrable_abelContourIntegrand_sigma (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.re)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    Integrable fun t : ℝ ↦
      abelContourIntegrand χ z (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  obtain ⟨hz0, hz_arg⟩ := re_pos_iff_ne_zero_and_abs_arg_lt_pi_div_two.mp hz
  set σ : ℝ := 1 / 4 + δ with hσ_def
  set η : ℝ := (Real.pi / 2 - |z.arg|) / 2 with hη_def
  have hη : 0 < η := by rw [hη_def]; linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  obtain ⟨_, c₂, _, hc₂, hst⟩ := RiemannZeta.exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  obtain ⟨C₁, hC₁, hL_bd⟩ :=
    exists_norm_LFunction_quarter_add_le_of_grh hGRH hδ0 hδ4 (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C₂, hC₂, hinv_bd⟩ :=
    exists_inv_norm_LFunction_two_mul_quarter_add_le_of_grh hGRH hδ0 hδ4 one_pos
  set A₀ : ℝ := ‖z‖ ^ (-σ) * c₂ * (C₁ * (q : ℝ) ^ (1 / 4 - δ + 1 / 4)) *
    (C₂ * (q : ℝ)) * (8 + (η / 2)⁻¹) ^ 2
  have hcont := continuous_abelContourIntegrand_vertical hGRH χ hz0 (σ := σ)
    (by linarith) (by linarith)
  refine ((integrable_exp_neg_mul_abs hη).const_mul A₀).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_ne : s ≠ 1 / 2 := fun h ↦ by
    have := congrArg Complex.re h; simp [s, hσ_def] at this; linarith
  rw [abelContourIntegrand_eq_div χ z hs_ne, div_eq_mul_inv, norm_mul, norm_mul, norm_mul,
    norm_inv]
  have hG_bd : ‖Complex.Gamma s‖ ≤ c₂ * Real.exp (-Real.pi * |t| / 2) := by
    have hG := (hst s (by simp [s, hσ_def]; linarith) (by simp [s, hσ_def]; linarith)).2
    rw [show s.re = σ by simp [s], show |s.im| = |t| by simp [s]] at hG
    have hp : (1 + |t|) ^ (σ - 1 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by linarith)
    calc ‖Complex.Gamma s‖ ≤ c₂ * 1 * Real.exp (-Real.pi * |t| / 2) := hG.trans (by gcongr)
      _ = c₂ * Real.exp (-Real.pi * |t| / 2) := by ring
  have hL : ‖χ.LFunction s‖ ≤ C₁ * (q : ℝ) ^ (1 / 4 - δ + 1 / 4) * (|t| + 8) :=
    (hL_bd χ t).trans (mul_le_mul_of_nonneg_left
      (by conv_rhs => rw [← Real.rpow_one (|t| + 8)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith))
      (by positivity))
  have hinv : ‖(χ ^ 2).LFunction (2 * s)‖⁻¹ ≤ C₂ * (q : ℝ) * (|t| + 8) := by
    simpa only [Real.rpow_one] using hinv_bd χ t
  have ht8 : |t| + 8 ≤ (8 + (η / 2)⁻¹) * Real.exp ((η / 2) * |t|) := by
    simpa [add_comm] using add_abs_le_mul_exp (half_pos hη) (by norm_num : (0 : ℝ) ≤ 8) t
  have ht8_sq : (|t| + 8) * (|t| + 8) ≤ (8 + (η / 2)⁻¹) ^ 2 * Real.exp (η * |t|) :=
    (mul_le_mul ht8 ht8 (by positivity) (by positivity)).trans_eq
      (by rw [← sq, mul_pow, ← Real.exp_nat_mul]; congr 2; ring)
  have hq_pow_pos : 0 < (q : ℝ) ^ (1 / 4 - δ + 1 / 4) := Real.rpow_pos_of_pos hq_pos _
  calc ‖z ^ (-s)‖ * ‖Complex.Gamma s‖ * (‖χ.LFunction s‖ * ‖(χ ^ 2).LFunction (2 * s)‖⁻¹)
      ≤ (‖z‖ ^ (-σ) * Real.exp (|z.arg| * |t|)) * (c₂ * Real.exp (-Real.pi * |t| / 2)) *
          ((C₁ * (q : ℝ) ^ (1 / 4 - δ + 1 / 4) * (|t| + 8)) * (C₂ * (q : ℝ) * (|t| + 8))) :=
        mul_le_mul (mul_le_mul (norm_cpow_neg_vertical_le hz0 σ t) hG_bd
          (norm_nonneg _) (by positivity))
          (mul_le_mul hL hinv (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
          (by positivity) (by positivity)
    _ = ‖z‖ ^ (-σ) * c₂ * (C₁ * (q : ℝ) ^ (1 / 4 - δ + 1 / 4)) * (C₂ * (q : ℝ)) *
          ((|t| + 8) * (|t| + 8)) *
          (Real.exp (|z.arg| * |t|) * Real.exp (-Real.pi * |t| / 2)) := by ring
    _ ≤ A₀ * (Real.exp (η * |t|) * Real.exp (|z.arg| * |t|) * Real.exp (-Real.pi * |t| / 2)) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht8_sq (by positivity : 0 ≤ ‖z‖ ^ (-σ) * c₂ *
            (C₁ * (q : ℝ) ^ (1 / 4 - δ + 1 / 4)) * (C₂ * (q : ℝ))))
          (by positivity : 0 ≤ Real.exp (|z.arg| * |t|) * Real.exp (-Real.pi * |t| / 2))
        exact this.trans_eq (by dsimp [A₀]; ring)
    _ = A₀ * Real.exp (-η * |t|) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; rw [hη_def]; ring

end VerticalIntegrability

end Papers.arxiv_2609_03961
