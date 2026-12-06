module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Papers.arxiv_2607_02511.KarpSitnikStieltjes
public import Papers.arxiv_2607_02511.MeijerGContour
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.SpecialFunctions.GammaRatio
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.Analytic.Binomial

/-!
# Meijer-$G$ Mellin–Barnes Density: Full Balanced Laplace, Moment, and Stieltjes Identities

This module establishes the analytic properties of `meijerGDensity q a b` on the full
Karp–Prilepkina parameter-balance domain $0 < \sum_{i=1}^q (b_i - a_i)$ ($a_i, b_i > 0$) for
Subsection 3.2 of `arXiv:2607.02511` under standard
Lean axioms:

* Direct vertical Bromwich equivalence (`meijerGDensity_eq_bromwichHalfPlaneReal`) when
  $2 < \sum_i (b_i - a_i)$.
* Two-term Tricomi–Erdélyi Beta subtraction and descent from $b_0 = 4 + \psi$ via
  `bentMellinInv_shift_const` to extend `integrable_exp_neg_mul_meijerGDensity`,
  `integral_exp_neg_mul_meijerGDensity`, `meijerGDensity_laplace_representation`,
  `meijerGDensity_shift` (via Lerch uniqueness), and `integral_rpow_mul_meijerGDensity_div`
  to the full condition $0 < \sum_i (b_i - a_i)$.
* Full Karp–Prilepkina generalized Stieltjes representation `meijerGStieltjes_eq_generalized`
  for all real $\sigma \in \mathbb{R}$ and $|x| < 1$.

## Source correspondence

* Subsection 3.2, Corollary:
  `meijerGDensity_eq_bromwichHalfPlaneReal`, `meijerGDensity_shift`,
  `meijerGDensity_laplace_representation`, `integral_rpow_mul_meijerGDensity_div`,
  `meijerGStieltjes`, `meijerGStieltjes_eq_generalized`.

## Formalization Notes

None in this module (see `Papers/arxiv_2607_02511/MeijerGStieltjes.lean` and
`README.md#formalization-notes`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

private theorem prod_gamma_ne_zero {q : ℕ} {c : Fin q → ℝ} (hc : ∀ i : Fin q, 0 < c i) :
    (∏ i : Fin q, Real.Gamma (c i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (hc i)).ne'

private theorem meijerGMellinKernel_ofReal {q : ℕ} {a b : Fin q → ℝ} {r : ℝ} :
    meijerGMellinKernel q a b (r : ℂ) =
      (((∏ i : Fin q, Real.Gamma (a i + r)) / (∏ i : Fin q, Real.Gamma (b i + r)) : ℝ) : ℂ) := by
  simp only [meijerGMellinKernel_apply, Complex.ofReal_div, Complex.ofReal_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_ <;>
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]

private theorem exists_meijerGMellinKernel_decay_bound {q : ℕ} {a b : Fin q → ℝ}
    (hsum : 2 < ∑ i : Fin q, (b i - a i)) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ z : ℂ, R₀ ≤ ‖z‖ → |z.arg| ≤ 3 * Real.pi / 4 →
        ‖meijerGMellinKernel q a b z‖ ≤ C₀ / (1 + ‖z‖) ^ 2 := by
  choose R_i hR_i C_i hC_i hbound_i using fun i : Fin q ↦
    Complex.exists_norm_Gamma_add_div_Gamma_add_le (by positivity)
      (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi) (a i : ℂ) (b i : ℂ)
  let C_prod : ℝ := ∏ i : Fin q, C_i i
  have hC_prod : 0 < C_prod := Finset.prod_pos fun i _ ↦ hC_i i
  refine ⟨max 1 (∑ i : Fin q, R_i i), le_max_left _ _, 4 * C_prod, by positivity,
    fun z hzR harg ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hzR
  have hz_pos : 0 < ‖z‖ := by linarith
  have hprod_le : ‖meijerGMellinKernel q a b z‖ ≤ ∏ i : Fin q, (C_i i * ‖z‖ ^ (a i - b i)) := by
    rw [meijerGMellinKernel_apply, norm_div, Complex.norm_prod, Complex.norm_prod,
      ← Finset.prod_div_distrib]
    gcongr with i _; rw [← norm_div, add_comm (a i : ℂ) z, add_comm (b i : ℂ) z]
    simpa using hbound_i i z (by linarith) (((Finset.single_le_sum (fun j _ ↦ (hR_i j).le)
      (Finset.mem_univ i)).trans (le_max_right 1 _)).trans hzR)
  have hrpow_prod : (∏ i : Fin q, (C_i i * ‖z‖ ^ (a i - b i))) =
      C_prod * ‖z‖ ^ (-(∑ i : Fin q, (b i - a i))) := by
    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hz_pos, ← Finset.sum_neg_distrib]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrpow_le : ‖z‖ ^ (-(∑ i : Fin q, (b i - a i))) ≤ 4 / (1 + ‖z‖) ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith : -(∑ i : Fin q, (b i - a i)) ≤ -2)).trans
      <| by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le,
          Real.rpow_natCast, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hz_pos) (by positivity)]
        nlinarith
  calc ‖meijerGMellinKernel q a b z‖
      ≤ C_prod * (4 / (1 + ‖z‖) ^ 2) :=
        (hprod_le.trans_eq hrpow_prod).trans (mul_le_mul_of_nonneg_left hrpow_le hC_prod.le)
    _ = 4 * C_prod / (1 + ‖z‖) ^ 2 := by ring

private theorem differentiableOn_halfPlane_of_bounds {F : ℂ → ℂ} {σ₀ : ℝ}
    (hdiff : DifferentiableOn ℂ F {z : ℂ | σ₀ < z.re})
    (hdecay : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ z : ℂ, R₀ ≤ ‖z‖ → |z.arg| ≤ 3 * Real.pi / 4 → ‖F z‖ ≤ C₀ / (1 + ‖z‖) ^ 2) :
    HasHalfPlaneDecay σ₀ 0 F := by
  obtain ⟨R₀, hR₀1, C₀, hC₀, hsec⟩ := hdecay
  refine ⟨hdiff, fun σ₁ hσ₁ ↦ ?_⟩
  let R_im : ℝ := max R₀ (|σ₁| + 1)
  have hR_imσ : |σ₁| + 1 ≤ R_im := le_max_right _ _
  let K : Set (ℝ × ℝ) := Icc σ₁ R_im ×ˢ Icc (-R_im) R_im
  let φ : ℝ × ℝ → ℝ := fun p ↦ ‖F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ *
    (1 + ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖) ^ 2
  have hK_ne : K.Nonempty := ⟨(σ₁, 0),
    ⟨le_rfl, (by linarith [le_abs_self σ₁] : σ₁ ≤ |σ₁| + 1).trans hR_imσ⟩,
    ⟨by linarith [abs_nonneg σ₁], by linarith [abs_nonneg σ₁]⟩⟩
  have hφ_cont : ContinuousOn φ K := by
    have hmap : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
    exact ((hdiff.continuousOn.comp hmap.continuousOn
      (fun p hp ↦ by simpa using lt_of_lt_of_le hσ₁ hp.1.1)).norm).mul
      ((continuous_const.add hmap.norm).pow 2).continuousOn
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hφ_cont
  refine ⟨max C₀ (max 0 (φ p_max)), (lt_of_lt_of_le hC₀ (le_max_left _ _)).le, fun z hz ↦ ?_⟩
  by_cases hout : R_im ≤ |z.im| ∨ R_im ≤ z.re
  · have hz_norm : R_im ≤ ‖z‖ := hout.elim (fun h ↦ h.trans (Complex.abs_im_le_norm z))
      (fun h ↦ h.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z)))
    have harg : |z.arg| ≤ 3 * Real.pi / 4 := by
      rcases le_or_gt 0 z.re with hre0 | hre0
      · exact ((Complex.abs_arg_le_pi_div_two_iff (z := z)).mpr hre0).trans
          (by linarith [Real.pi_pos])
      · have := hout.resolve_right (fun h ↦ by linarith [abs_nonneg σ₁])
        have : |z.re| ≤ |σ₁| := by rw [abs_of_neg hre0]; linarith [neg_le_abs σ₁]
        exact abs_arg_le_three_pi_div_four_of_abs_re_le_abs_im hre0 (by linarith)
    exact (hsec z ((le_max_left _ _).trans hz_norm) harg).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hout
    have hle : φ (z.re, z.im) ≤ φ p_max := hp_max
      ⟨⟨hz, hout.2.le⟩, ⟨by linarith [(abs_lt.mp hout.1).1], (abs_lt.mp hout.1).2.le⟩⟩
    dsimp only [φ] at hle; rw [Complex.re_add_im z] at hle; rw [le_div_iff₀ (by positivity)]
    exact hle.trans ((le_max_right 0 (φ p_max)).trans (le_max_right _ _))

private theorem meijerGMellinKernel_differentiableOn_halfPlane {q : ℕ} {a b : Fin q → ℝ}
    {σ₀ : ℝ} (hσ₀_a : ∀ i : Fin q, 0 < a i + σ₀) (hσ₀_b : ∀ i : Fin q, 0 < b i + σ₀) :
    DifferentiableOn ℂ (meijerGMellinKernel q a b) {z : ℂ | σ₀ < z.re} := by
  intro z (hz : σ₀ < z.re)
  have hdiff_prod : ∀ c : Fin q → ℝ, (∀ i : Fin q, 0 < c i + z.re) →
      DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i : Fin q, Complex.Gamma ((c i : ℂ) + w)) z := by
    intro c hc
    classical
    have hind : ∀ s : Finset (Fin q),
        DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i ∈ s, Complex.Gamma ((c i : ℂ) + w)) z := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | @insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        refine DifferentiableAt.mul ?_ ih
        exact (Complex.differentiableAt_Gamma _ fun m hm ↦ by
          have h := congrArg Complex.re hm; simp at h
          linarith [Nat.cast_nonneg (α := ℝ) m, hc i]).comp z
          (differentiableAt_id.const_add (c i : ℂ))
    exact hind Finset.univ
  have hden_ne : (∏ i : Fin q, Complex.Gamma ((b i : ℂ) + z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero fun m hm ↦ by
      have h := congrArg Complex.re hm; simp at h
      have hbi := hσ₀_b i; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfn : meijerGMellinKernel q a b = fun w : ℂ ↦
      (∏ i : Fin q, Complex.Gamma ((a i : ℂ) + w)) /
        (∏ i : Fin q, Complex.Gamma ((b i : ℂ) + w)) :=
    funext (meijerGMellinKernel_apply q a b)
  rw [hfn]
  exact ((hdiff_prod a fun i ↦ by linarith [hσ₀_a i]).div
    (hdiff_prod b fun i ↦ by linarith [hσ₀_b i]) hden_ne).differentiableWithinAt

private theorem meijerGMellinKernel_hasHalfPlaneDecay {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 2 < ∑ i : Fin q, (b i - a i)) :
    ∃ σ₀ : ℝ, σ₀ < 0 ∧ HasHalfPlaneDecay σ₀ 0 (meijerGMellinKernel q a b) := by
  have hne_fin : Nonempty (Fin q) :=
    ⟨⟨0, Nat.pos_of_ne_zero fun hq ↦ by subst hq; simp at hsum; norm_num at hsum⟩⟩
  let c_min : ℝ := min (Finset.univ.inf' Finset.univ_nonempty a)
    (Finset.univ.inf' Finset.univ_nonempty b)
  have hc_min : 0 < c_min := lt_min ((Finset.lt_inf'_iff _).mpr fun i _ ↦ ha i)
    ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hb i)
  let σ₀ : ℝ := -c_min / 2
  have hdiff := meijerGMellinKernel_differentiableOn_halfPlane (a := a) (b := b) (σ₀ := σ₀)
    (fun i ↦ by
      have hai : c_min ≤ a i :=
        min_le_of_left_le (Finset.inf'_le a (Finset.mem_univ i))
      dsimp [σ₀]; linarith)
    (fun i ↦ by
      have hbi : c_min ≤ b i :=
        min_le_of_right_le (Finset.inf'_le b (Finset.mem_univ i))
      dsimp [σ₀]; linarith)
  exact ⟨σ₀, by dsimp [σ₀]; linarith,
    differentiableOn_halfPlane_of_bounds hdiff (exists_meijerGMellinKernel_decay_bound hsum)⟩

/-- **Cauchy contour equivalence**: whenever $a_i, b_i > 0$ and $2 < \sum_i (b_i - a_i)$, the
left-bent Mellin–Barnes contour density `meijerGDensity q a b s` equals the vertical Bromwich
half-plane integral `bromwichHalfPlaneReal 1 (meijerGMellinKernel q a b) (-Real.log s)` for
all $s \in (0, 1)$. -/
theorem meijerGDensity_eq_bromwichHalfPlaneReal {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 2 < ∑ i : Fin q, (b i - a i)) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    meijerGDensity q a b s =
      bromwichHalfPlaneReal 1 (meijerGMellinKernel q a b) (-Real.log s) := by
  obtain ⟨σ₀, hσ₀, hF⟩ := meijerGMellinKernel_hasHalfPlaneDecay ha hb hsum
  rw [meijerGDensity_eq_of_mem_Ioo hs]
  exact bentMellinInv_eq_bromwichHalfPlaneReal_of_decay
    (fun _ hz ↦ (meijerGMellinKernel_differentiableAt_slitPlane ha hb hz).differentiableWithinAt)
    (meijerGMellinKernel_continuous_bent ha hb)
    (meijerGMellinKernel_bent_poly_bound ha hb)
    (exists_meijerGMellinKernel_decay_bound hsum)
    ⟨σ₀, hσ₀.trans zero_lt_one, hF⟩ hs

/-! ### 1. Beta Base Case for $b_0 - a_0 > 2$ and Contour Descent -/

section BetaSubtractionAndDescent

private theorem integrableOn_and_integral_exp_neg_mul_beta {u v r : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hr : 0 ≤ r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) *
      (Real.exp (-t) ^ u * (1 - Real.exp (-t)) ^ (v - 1) / Real.Gamma v)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) *
      (Real.exp (-t) ^ u * (1 - Real.exp (-t)) ^ (v - 1) / Real.Gamma v) =
      Real.Gamma (u + r) / Real.Gamma (u + v + r) := by
  have hur : 0 < u + r := by linarith
  let ψ : ℝ → ℝ := fun s ↦ s ^ (u + r - 1) * (1 - s) ^ (v - 1) / Real.Gamma v
  have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) := by
    have hl := Real.lintegral_beta_eq_gamma_div hur hv
    have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (u + r - 1) * (1 - s) ^ (v - 1)) (Ioo (0 : ℝ) 1) := by
      refine ⟨((measurable_id.pow_const _).mul
        ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hae : (fun s : ℝ ↦ ‖s ^ (u + r - 1) * (1 - s) ^ (v - 1)‖ₑ) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)]
          fun s : ℝ ↦ ENNReal.ofReal (s ^ (u + r - 1) * (1 - s) ^ (v - 1)) :=
        (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          dsimp only
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))]
      rw [lintegral_congr_ae hae, hl]; exact ENNReal.ofReal_lt_top
    exact h1.div_const _
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-t)) (Ioi 0) t := fun t _ ↦ by
    simpa using ((hasDerivAt_neg t).exp).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) :=
    fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)
  have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext s; simp only [mem_image, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩,
      fun ⟨hs0, hs1⟩ ↦ ⟨-Real.log s, neg_pos.mpr (Real.log_neg hs0 hs1),
        by rw [neg_neg, Real.exp_log hs0]⟩⟩
  have hsubst : ∀ t ∈ Ioi (0 : ℝ),
      |-Real.exp (-t)| • ψ (Real.exp (-t)) = Real.exp (-r * t) *
        (Real.exp (-t) ^ u * (1 - Real.exp (-t)) ^ (v - 1) / Real.Gamma v) := fun t _ ↦ by
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    rw [abs_neg, abs_of_pos hexp_pos, smul_eq_mul]
    dsimp only [ψ]
    have hpow : Real.exp (-t) * Real.exp (-t) ^ (u + r - 1) =
        Real.exp (-r * t) * Real.exp (-t) ^ u := by
      rw [show Real.exp (-t) * Real.exp (-t) ^ (u + r - 1) =
          Real.exp (-t) ^ (1 : ℝ) * Real.exp (-t) ^ (u + r - 1) by rw [Real.rpow_one],
        ← Real.rpow_add hexp_pos, show 1 + (u + r - 1) = r + u by ring,
        Real.rpow_add hexp_pos, Real.rpow_def_of_pos hexp_pos r, Real.log_exp]
      congr 2; ring
    rw [mul_div_assoc', ← mul_assoc, hpow]; ring
  rw [← himg] at hψ_int
  refine ⟨((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv hinj _).mp hψ_int).congr_fun hsubst measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hsubst,
    ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj, himg]
  dsimp only [ψ]
  rw [integral_div, Real.betaIntegral_eq_gamma_div hur hv,
    show u + r + v = u + v + r by ring]
  field_simp [(Real.Gamma_pos_of_pos hv).ne']

private theorem meijerGDensity_one_eq_beta_of_two_lt {a₀ b₀ : ℝ} (ha : 0 < a₀)
    (hab : 2 < b₀ - a₀) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    meijerGDensity 1 ![a₀] ![b₀] s =
      s ^ a₀ * (1 - s) ^ (b₀ - a₀ - 1) / Real.Gamma (b₀ - a₀) := by
  have hb : 0 < b₀ := by linarith
  have ha' : ∀ i : Fin 1, 0 < (![a₀] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr ha
  have hb' : ∀ i : Fin 1, 0 < (![b₀] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr hb
  have hsum' : 2 < ∑ i : Fin 1, ((![b₀] : Fin 1 → ℝ) i - (![a₀] : Fin 1 → ℝ) i) := by
    simpa using hab
  obtain ⟨σ₀, hσ₀, hF⟩ := meijerGMellinKernel_hasHalfPlaneDecay ha' hb' hsum'
  let f : ℝ → ℝ := fun t ↦ if 0 < t then meijerGDensity 1 ![a₀] ![b₀] (Real.exp (-t)) else 0
  let g : ℝ → ℝ := fun t ↦
    Real.exp (-t) ^ a₀ * (1 - Real.exp (-t)) ^ (b₀ - a₀ - 1) / Real.Gamma (b₀ - a₀)
  have hexp_mem : ∀ {t : ℝ}, 0 < t → Real.exp (-t) ∈ Ioo (0 : ℝ) 1 := fun ht ↦
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  have hf_cont : ContinuousOn f (Ioi 0) :=
    ((meijerGDensity_continuousOn_Ioo ha' hb').comp (Continuous.continuousOn (by fun_prop))
      fun t ht ↦ hexp_mem ht).congr fun t ht ↦ by simp [f, mem_Ioi.mp ht]
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (((Continuous.continuousOn (by fun_prop)).rpow_const fun _ _ ↦ Or.inl (Real.exp_pos _).ne').mul
      ((Continuous.continuousOn (by fun_prop)).rpow_const
        fun t ht ↦ Or.inl (sub_pos.mpr (hexp_mem ht).2).ne')).div_const _
  have hf_int : IntegrableOn (fun t ↦ Real.exp (-((1 : ℝ) * t)) * f t) (Ioi 0) :=
    (integrableOn_exp_neg_mul_bromwichHalfPlaneReal hF (σ := 1) (by linarith)
      (r := 1) (hσ₀.trans zero_lt_one)).congr_fun (fun t (ht : t ∈ Ioi 0) ↦ by
        simp only [f, mem_Ioi.mp ht, ↓reduceIte, neg_mul, one_mul]
        rw [meijerGDensity_eq_bromwichHalfPlaneReal ha' hb' hsum' (hexp_mem ht),
          Real.log_exp, neg_neg]) measurableSet_Ioi
  have hβ_pos : 0 < b₀ - a₀ := by linarith
  have hlap : ∀ r : ℝ, 1 ≤ r →
      ∫ t in Ioi 0, Real.exp (-(r * t)) * f t = ∫ t in Ioi 0, Real.exp (-(r * t)) * g t := by
    intro r hr; have hr_pos : 0 < r := by linarith
    have hf_lhs : ∫ t in Ioi 0, Real.exp (-(r * t)) * f t =
        Real.Gamma (a₀ + r) / Real.Gamma (b₀ + r) := by
      have hcongr : EqOn (fun t ↦ Real.exp (-(r * t)) * f t)
          (fun t ↦ Real.exp (-r * t) *
            bromwichHalfPlaneReal 1 (meijerGMellinKernel 1 ![a₀] ![b₀]) t)
          (Ioi 0) := fun t ht ↦ by
        simp only [f, mem_Ioi.mp ht, ↓reduceIte, neg_mul]
        rw [meijerGDensity_eq_bromwichHalfPlaneReal ha' hb' hsum' (hexp_mem ht),
          Real.log_exp, neg_neg]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hF (σ := 1) (by linarith)
          (r := r) (hσ₀.trans hr_pos), meijerGMellinKernel_ofReal]
      simp
    have hg_rhs := (integrableOn_and_integral_exp_neg_mul_beta ha hβ_pos hr_pos.le).2
    simp only [neg_mul] at hg_rhs ⊢
    rw [hf_lhs, hg_rhs, show a₀ + (b₀ - a₀) + r = b₀ + r by ring]
  have hg_int : IntegrableOn (fun t ↦ Real.exp (-((1 : ℝ) * t)) * g t) (Ioi 0) := by
    simpa only [neg_mul] using (integrableOn_and_integral_exp_neg_mul_beta ha hβ_pos zero_le_one).1
  have heq := _root_.eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap
  have ht_pos : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs.1 hs.2)
  have hres := heq ht_pos
  simp only [f, g, ht_pos, ↓reduceIte, neg_neg, Real.exp_log hs.1] at hres
  exact hres

private theorem bentMellinInv_one_beta_descent {ψ : ℝ} (hψ : 0 < ψ) :
    (Set.EqOn (fun s : ℝ ↦ s * (1 - s) ^ ψ / Real.Gamma (1 + ψ))
      (bentMellinInv (meijerGMellinKernel 1 ![1] ![2 + ψ])) (Set.Ioo (0 : ℝ) 1)) ∧
    (Set.EqOn (fun s : ℝ ↦ s * (1 - s) ^ (ψ - 1) / Real.Gamma ψ)
      (bentMellinInv (meijerGMellinKernel 1 ![1] ![1 + ψ])) (Set.Ioo (0 : ℝ) 1)) := by
  have ha0 : ∀ i : Fin 1, 0 < (![1] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr (by norm_num)
  have hb4 : ∀ i : Fin 1, 0 < (![4 + ψ] : Fin 1 → ℝ) i :=
    Fin.forall_fin_one.mpr (by simp only [Matrix.cons_val_zero]; linarith)
  let F₄ : ℂ → ℂ := meijerGMellinKernel 1 ![1] ![4 + ψ]
  have hbase : Set.EqOn (fun t : ℝ ↦ t ^ (1 : ℝ) * (1 - t) ^ (2 + ψ) *
      (Real.Gamma (3 + ψ))⁻¹) (bentMellinInv F₄) (Ioo (0 : ℝ) 1) := fun s hs ↦ by
    have hb_eq := meijerGDensity_one_eq_beta_of_two_lt (a₀ := 1) (b₀ := 4 + ψ)
      zero_lt_one (by linarith) hs
    rw [meijerGDensity_eq_of_mem_Ioo hs] at hb_eq
    dsimp only [F₄]; rw [hb_eq, Real.rpow_one]
    rw [show (4 + ψ) - 1 - 1 = 2 + ψ by ring, show (4 + ψ) - 1 = 3 + ψ by ring, div_eq_mul_inv]
  have h1 := bentMellinInv_shift_const (meijerGMellinKernel_continuous_bent ha0 hb4)
    (meijerGMellinKernel_bent_poly_bound ha0 hb4) hbase
  have h2 := bentMellinInv_shift_const h1.1 h1.2.1 h1.2.2
  have h3 := bentMellinInv_shift_const h2.1 h2.2.1 h2.2.2
  have hstep : ∀ (c : ℝ) (hc : 0 < c) (F : ℂ → ℂ) (τ : ℝ),
      (((c : ℂ) + (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) *
        meijerGMellinKernel 1 ![1] ![c + 1] (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) =
      meijerGMellinKernel 1 ![1] ![c] (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I) := by
    intro c hc F τ
    set z : ℂ := ((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I
    have hcz : (c : ℂ) + z ≠ 0 := add_bentContour_ne_zero hc τ
    have hΓz : Complex.Gamma ((c : ℂ) + z) ≠ 0 := gamma_add_bentContour_ne_zero hc τ
    simp only [meijerGMellinKernel_apply, Fin.prod_univ_one, Matrix.cons_val_zero,
      Complex.ofReal_add, Complex.ofReal_one]
    rw [show (c : ℂ) + 1 + z = ((c : ℂ) + z) + 1 by ring, Complex.Gamma_add_one _ hcz]
    field_simp [hcz, hΓz]
  have h1coef : (2 + ψ - 1) * ((2 + ψ) * (Real.Gamma (3 + ψ))⁻¹) =
      (Real.Gamma (1 + ψ))⁻¹ := by
    rw [show (3 + ψ : ℝ) = (2 + ψ) + 1 by ring, Real.Gamma_add_one (by linarith),
      show (2 + ψ : ℝ) = (1 + ψ) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have h1p : (1 + ψ : ℝ) ≠ 0 := by linarith
    have h2p : (1 + ψ + 1 : ℝ) ≠ 0 := by linarith
    have hg1 : Real.Gamma (1 + ψ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [h1p, h2p, hg1]; ring
  have h2coef :
      (2 + ψ - 1 - 1) * ((2 + ψ - 1) * ((2 + ψ) * (Real.Gamma (3 + ψ))⁻¹)) =
        (Real.Gamma ψ)⁻¹ := by
    rw [show (2 + ψ - 1 - 1 : ℝ) = ψ by ring, h1coef, show (1 + ψ : ℝ) = ψ + 1 by ring,
      Real.Gamma_add_one hψ.ne']
    have hgψ : Real.Gamma ψ ≠ 0 := (Real.Gamma_pos_of_pos hψ).ne'
    field_simp [hψ.ne', hgψ]
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hs2 := h2.2.2 hs
    dsimp only at hs2 ⊢
    have hcalc : s * (1 - s) ^ ψ / Real.Gamma (1 + ψ) =
        s ^ (1 : ℝ) * (1 - s) ^ (2 + ψ - 1 - 1) *
          ((2 + ψ - 1) * ((2 + ψ) * (Real.Gamma (3 + ψ))⁻¹)) := by
      rw [Real.rpow_one, show 2 + ψ - 1 - 1 = ψ by ring, h1coef, div_eq_mul_inv]
    rw [hcalc, hs2]
    refine bentMellinInv_congr s fun τ ↦ ?_
    rw [show ((1 + (2 + ψ - 1) : ℝ) : ℂ) = ((2 + ψ : ℝ) : ℂ) by congr 1; ring,
      show ((1 + (2 + ψ) : ℝ) : ℂ) = ((3 + ψ : ℝ) : ℂ) by congr 1; ring]
    have h1' := hstep (3 + ψ) (by linarith) F₄ τ
    have h2' := hstep (2 + ψ) (by linarith) F₄ τ
    rw [show (3 + ψ + 1 : ℝ) = 4 + ψ by ring] at h1'
    rw [show (2 + ψ + 1 : ℝ) = 3 + ψ by ring] at h2'
    rw [h1', h2']
  · have hs3 := h3.2.2 hs
    dsimp only at hs3 ⊢
    have hcalc : s * (1 - s) ^ (ψ - 1) / Real.Gamma ψ =
        s ^ (1 : ℝ) * (1 - s) ^ (2 + ψ - 1 - 1 - 1) *
          ((2 + ψ - 1 - 1) * ((2 + ψ - 1) * ((2 + ψ) * (Real.Gamma (3 + ψ))⁻¹))) := by
      rw [Real.rpow_one, show 2 + ψ - 1 - 1 - 1 = ψ - 1 by ring, h2coef, div_eq_mul_inv]
    rw [hcalc, hs3]
    refine bentMellinInv_congr s fun τ ↦ ?_
    rw [show ((1 + (2 + ψ - 1 - 1) : ℝ) : ℂ) = ((1 + ψ : ℝ) : ℂ) by congr 1; ring,
      show ((1 + (2 + ψ - 1) : ℝ) : ℂ) = ((2 + ψ : ℝ) : ℂ) by congr 1; ring,
      show ((1 + (2 + ψ) : ℝ) : ℂ) = ((3 + ψ : ℝ) : ℂ) by congr 1; ring]
    have h1' := hstep (3 + ψ) (by linarith) F₄ τ
    have h2' := hstep (2 + ψ) (by linarith) F₄ τ
    have h3' := hstep (1 + ψ) (by linarith) F₄ τ
    rw [show (3 + ψ + 1 : ℝ) = 4 + ψ by ring] at h1'
    rw [show (2 + ψ + 1 : ℝ) = 3 + ψ by ring] at h2'
    rw [show (1 + ψ + 1 : ℝ) = 2 + ψ by ring] at h3'
    rw [h1', h2', h3']

end BetaSubtractionAndDescent

/-! ### 2. Two-Term Sectorial Gamma Asymptotics and Sharp Balance $0 < \sum (b_i - a_i)$ -/

section SharpBalanceRepresentation

private theorem norm_cpow_ofReal {z : ℂ} (hz : z ≠ 0) (r : ℝ) :
    ‖z ^ (r : ℂ)‖ = ‖z‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, mul_comm (Complex.log z),
    Complex.re_ofReal_mul, Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm]

private theorem finset_prod_cpow_ofReal {ι : Type*} (s : Finset ι) {z : ℂ} (hz : z ≠ 0)
    (c : ι → ℝ) :
    (∏ i ∈ s, z ^ (c i : ℂ)) = z ^ ((∑ i ∈ s, c i : ℝ) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Complex.ofReal_add,
      Complex.cpow_add _ _ hz, ih]

private theorem exists_finset_prod_two_term_asymp {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (κ : ι → ℂ)
    (hf : ∀ i ∈ s, ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ z : ℂ, |z.arg| ≤ 3 * Real.pi / 4 →
      R ≤ ‖z‖ → ‖f i z - (1 + κ i / z)‖ ≤ C / ‖z‖ ^ 2) :
    ∃ R ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ z : ℂ, |z.arg| ≤ 3 * Real.pi / 4 → R ≤ ‖z‖ →
      ‖(∏ i ∈ s, f i z) - (1 + (∑ i ∈ s, κ i) / z)‖ ≤ C / ‖z‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, le_rfl, 1, zero_lt_one, fun z _ hz ↦ ?_⟩
    simp only [Finset.prod_empty, Finset.sum_empty, zero_div, add_zero, sub_self, norm_zero]
    positivity
  | @insert i s hi ih =>
    obtain ⟨R₁, hR₁, C₁, hC₁, hf₁⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨R₂, hR₂, C₂, hC₂, ihs⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    let K : ℂ := ∑ j ∈ s, κ j
    let R : ℝ := max (max 1 (max R₁ R₂)) (max (2 * ‖κ i‖) (max (2 * ‖K‖) C₂))
    let C : ℝ := max 1 ((5 / 2 : ℝ) * C₁ + (3 / 2 : ℝ) * C₂ + ‖κ i‖ * ‖K‖)
    refine ⟨R, (le_max_left _ _).trans (le_max_left _ _), C,
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z harg hzR ↦ ?_⟩
    have hz1 : 1 ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hzR
    have hz_pos : 0 < ‖z‖ := by linarith
    have hzR₁ : R₁ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _) |>.trans
      (le_max_left _ _)).trans hzR
    have hzR₂ : R₂ ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _) |>.trans
      (le_max_left _ _)).trans hzR
    have h2ki : 2 * ‖κ i‖ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hzR
    have h2K : 2 * ‖K‖ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _) |>.trans
      (le_max_right _ _)).trans hzR
    have hC₂z : C₂ ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _) |>.trans
      (le_max_right _ _)).trans hzR
    have he₁ : ‖f i z - (1 + κ i / z)‖ ≤ C₁ / ‖z‖ ^ 2 := hf₁ z harg hzR₁
    have hes : ‖(∏ j ∈ s, f j z) - (1 + K / z)‖ ≤ C₂ / ‖z‖ ^ 2 := ihs z harg hzR₂
    have hki_half : ‖1 + κ i / z‖ ≤ 3 / 2 := by
      have hdiv : ‖κ i / z‖ ≤ 1 / 2 := by
        rw [norm_div]; exact (div_le_div_iff₀ hz_pos two_pos).mpr (by linarith)
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hK_half : ‖1 + K / z‖ ≤ 3 / 2 := by
      have hdiv : ‖K / z‖ ≤ 1 / 2 := by
        rw [norm_div]; exact (div_le_div_iff₀ hz_pos two_pos).mpr (by linarith)
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hP_bd : ‖∏ j ∈ s, f j z‖ ≤ 5 / 2 := by
      have hes1 : C₂ / ‖z‖ ^ 2 ≤ 1 := by
        have hsq : C₂ ≤ ‖z‖ ^ 2 := hC₂z.trans (by nlinarith)
        exact (div_le_one (sq_pos_of_pos hz_pos)).mpr hsq
      have htri := norm_add_le ((∏ j ∈ s, f j z) - (1 + K / z)) (1 + K / z)
      rw [sub_add_cancel] at htri; linarith
    have halg : (∏ j ∈ insert i s, f j z) - (1 + (∑ j ∈ insert i s, κ j) / z) =
        (f i z - (1 + κ i / z)) * (∏ j ∈ s, f j z) +
          (1 + κ i / z) * ((∏ j ∈ s, f j z) - (1 + K / z)) +
          (κ i * K) / z ^ 2 := by
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
      dsimp only [K]; field_simp [hz0]; ring
    rw [halg]
    have ht1 : ‖(f i z - (1 + κ i / z)) * (∏ j ∈ s, f j z)‖ ≤ (5 / 2 * C₁) / ‖z‖ ^ 2 := by
      rw [norm_mul]
      calc ‖f i z - (1 + κ i / z)‖ * ‖∏ j ∈ s, f j z‖
          ≤ (C₁ / ‖z‖ ^ 2) * (5 / 2) := mul_le_mul he₁ hP_bd (norm_nonneg _) (by positivity)
        _ = (5 / 2 * C₁) / ‖z‖ ^ 2 := by ring
    have ht2 : ‖(1 + κ i / z) * ((∏ j ∈ s, f j z) - (1 + K / z))‖ ≤ (3 / 2 * C₂) / ‖z‖ ^ 2 := by
      rw [norm_mul]
      calc ‖1 + κ i / z‖ * ‖(∏ j ∈ s, f j z) - (1 + K / z)‖
          ≤ (3 / 2) * (C₂ / ‖z‖ ^ 2) := mul_le_mul hki_half hes (norm_nonneg _) (by positivity)
        _ = (3 / 2 * C₂) / ‖z‖ ^ 2 := by ring
    have ht3 : ‖(κ i * K) / z ^ 2‖ = (‖κ i‖ * ‖K‖) / ‖z‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_pow]
    calc ‖(f i z - (1 + κ i / z)) * (∏ j ∈ s, f j z) +
            (1 + κ i / z) * ((∏ j ∈ s, f j z) - (1 + K / z)) + (κ i * K) / z ^ 2‖
        ≤ ‖(f i z - (1 + κ i / z)) * (∏ j ∈ s, f j z)‖ +
            ‖(1 + κ i / z) * ((∏ j ∈ s, f j z) - (1 + K / z))‖ + ‖(κ i * K) / z ^ 2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (5 / 2 * C₁) / ‖z‖ ^ 2 + (3 / 2 * C₂) / ‖z‖ ^ 2 + (‖κ i‖ * ‖K‖) / ‖z‖ ^ 2 := by
          linarith
      _ = ((5 / 2 : ℝ) * C₁ + (3 / 2 : ℝ) * C₂ + ‖κ i‖ * ‖K‖) / ‖z‖ ^ 2 := by ring
      _ ≤ C / ‖z‖ ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private theorem slitPlane_of_abs_arg_le {z : ℂ} (hz0 : z ≠ 0) (harg : |z.arg| ≤ 3 * Real.pi / 4) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    by_contra hre
    have harg_pi : z.arg = Real.pi :=
      Complex.arg_eq_pi_iff.mpr
        ⟨lt_of_le_of_ne (not_lt.mp hre) (fun h ↦ hz0 (Complex.ext h him)), him⟩
    rw [harg_pi, abs_of_pos Real.pi_pos] at harg
    linarith [Real.pi_pos]
  · right; exact him

private theorem exists_meijerGMellinKernel_two_term_asymp {q : ℕ} {a b : Fin q → ℝ}
    (hb : ∀ i : Fin q, 0 < b i) :
    let ψ : ℝ := ∑ i : Fin q, (b i - a i)
    let κ : ℂ := ∑ i : Fin q, ((a i : ℂ) * ((a i : ℂ) - 1) / 2 - (b i : ℂ) * ((b i : ℂ) - 1) / 2)
    ∃ R ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ z : ℂ, |z.arg| ≤ 3 * Real.pi / 4 → R ≤ ‖z‖ →
      ‖meijerGMellinKernel q a b z - z ^ (-(ψ : ℂ)) * (1 + κ / z)‖ ≤
        ‖z‖ ^ (-ψ) * (C / ‖z‖ ^ 2) := by
  intro ψ κ
  let κa : Fin q → ℂ := fun i ↦ (a i : ℂ) * ((a i : ℂ) - 1) / 2
  let κb : Fin q → ℂ := fun i ↦ (b i : ℂ) * ((b i : ℂ) - 1) / 2
  let fa : Fin q → ℂ → ℂ := fun i z ↦ Complex.Gamma (z + a i) / (Complex.Gamma z * z ^ (a i : ℂ))
  let fb : Fin q → ℂ → ℂ := fun i z ↦ Complex.Gamma (z + b i) / (Complex.Gamma z * z ^ (b i : ℂ))
  have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hpi4_lt : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨Ra, hRa, Ca, hCa, hNa⟩ := exists_finset_prod_two_term_asymp Finset.univ fa κa
    fun i _ ↦ by
      obtain ⟨R, hR, C, hC, hbd⟩ := Complex.exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_sub_le
        hpi4 hpi4_lt (a i : ℂ)
      exact ⟨R, hR, C, hC, fun z harg hzR ↦ by
        simpa [fa, κa, div_div, mul_comm (2 : ℂ) z] using
          hbd z (by linarith [Real.pi_pos] : |z.arg| ≤ Real.pi - Real.pi / 4) hzR⟩
  obtain ⟨Rb, hRb, Cb, hCb, hDb⟩ := exists_finset_prod_two_term_asymp Finset.univ fb κb
    fun i _ ↦ by
      obtain ⟨R, hR, C, hC, hbd⟩ := Complex.exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_sub_le
        hpi4 hpi4_lt (b i : ℂ)
      exact ⟨R, hR, C, hC, fun z harg hzR ↦ by
        simpa [fb, κb, div_div, mul_comm (2 : ℂ) z] using
          hbd z (by linarith [Real.pi_pos] : |z.arg| ≤ Real.pi - Real.pi / 4) hzR⟩
  let Ka : ℂ := ∑ i : Fin q, κa i
  let Kb : ℂ := ∑ i : Fin q, κb i
  have hκ_eq : κ = Ka - Kb := by
    dsimp only [κ, Ka, Kb, κa, κb]; rw [Finset.sum_sub_distrib]
  let R : ℝ := max (max Ra Rb) (max (4 * ‖Kb‖) (max (2 * ‖Ka - Kb‖) (4 * Cb)))
  let C : ℝ := 2 * (Ca + (3 / 2 : ℝ) * Cb + ‖Kb‖ * ‖Ka - Kb‖)
  have hC_pos : 0 < C := by positivity
  refine ⟨R, hRa.trans ((le_max_left _ _).trans (le_max_left _ _)), C, hC_pos, fun z harg hzR ↦ ?_⟩
  have hzRa : Ra ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hzR
  have hzRb : Rb ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hzR
  have hz1 : 1 ≤ ‖z‖ := hRa.trans hzRa
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hz_slit : z ∈ Complex.slitPlane := slitPlane_of_abs_arg_le hz0 harg
  have h4Kb : 4 * ‖Kb‖ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hzR
  have h2Kab : 2 * ‖Ka - Kb‖ ≤ ‖z‖ :=
    ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hzR
  have h4Cb : 4 * Cb ≤ ‖z‖ :=
    ((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hzR
  let Nz : ℂ := ∏ i : Fin q, fa i z
  let Dz : ℂ := ∏ i : Fin q, fb i z
  have hN_err : ‖Nz - (1 + Ka / z)‖ ≤ Ca / ‖z‖ ^ 2 := hNa z harg hzRa
  have hD_err : ‖Dz - (1 + Kb / z)‖ ≤ Cb / ‖z‖ ^ 2 := hDb z harg hzRb
  have hD_lb : 1 / 2 ≤ ‖Dz‖ := by
    have hKb_div : ‖Kb / z‖ ≤ 1 / 4 := by
      rw [norm_div]; exact (div_le_div_iff₀ hz_pos (by norm_num)).mpr (by linarith)
    have hCb_div : Cb / ‖z‖ ^ 2 ≤ 1 / 4 := by
      have h1 : Cb ≤ (1 / 4) * ‖z‖ ^ 2 := by nlinarith
      exact (div_le_iff₀ (sq_pos_of_pos hz_pos)).mpr h1
    have h1 := norm_sub_norm_le (1 : ℂ) (-Kb / z)
    rw [norm_one, norm_div, norm_neg] at h1
    have h2 := norm_sub_norm_le (1 + Kb / z) (-(Dz - (1 + Kb / z)))
    rw [sub_neg_eq_add, add_sub_cancel, norm_neg] at h2
    have h3 : 1 - ‖Kb / z‖ ≤ ‖1 + Kb / z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(Kb / z))
      rw [norm_one, norm_neg, sub_neg_eq_add] at this; exact this
    linarith
  have hDz0 : Dz ≠ 0 := norm_pos_iff.mp (by linarith)
  have hΓz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    rcases Complex.mem_slitPlane_iff.mp hz_slit with hre | him
    · rw [hm, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · simp [hm] at him
  have hΓbz : ∀ i : Fin q, Complex.Gamma (z + b i) ≠ 0 := fun i ↦
    Complex.Gamma_ne_zero fun m hm ↦ by
      have hmem := slitPlane_add_of_pos (hb i) hz_slit
      rw [add_comm (b i : ℂ) z, hm, Complex.mem_slitPlane_iff] at hmem
      simp at hmem; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcpow_ne : ∀ r : ℝ, z ^ (r : ℂ) ≠ 0 := fun r ↦ by
    rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
  have hM_fac : meijerGMellinKernel q a b z = z ^ (-(ψ : ℂ)) * (Nz / Dz) := by
    have hpow_div : (∏ i : Fin q, z ^ (a i : ℂ)) / (∏ i : Fin q, z ^ (b i : ℂ)) =
        z ^ (-(ψ : ℂ)) := by
      rw [finset_prod_cpow_ofReal _ hz0 a, finset_prod_cpow_ofReal _ hz0 b,
        ← Complex.cpow_sub _ _ hz0]
      congr 1; simp only [ψ, Finset.sum_sub_distrib, Complex.ofReal_sub]; ring
    have hN_eq : (∏ i : Fin q, Complex.Gamma ((a i : ℂ) + z)) =
        Nz * (∏ _i : Fin q, Complex.Gamma z) * ∏ i : Fin q, z ^ (a i : ℂ) := by
      dsimp only [Nz, fa]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [add_comm (a i : ℂ) z]; field_simp [hΓz, hcpow_ne (a i)]
    have hD_eq : (∏ i : Fin q, Complex.Gamma ((b i : ℂ) + z)) =
        Dz * (∏ _i : Fin q, Complex.Gamma z) * ∏ i : Fin q, z ^ (b i : ℂ) := by
      dsimp only [Dz, fb]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [add_comm (b i : ℂ) z]; field_simp [hΓz, hcpow_ne (b i)]
    have hΓprod_ne : (∏ _i : Fin q, Complex.Gamma z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hΓz
    have hpowb_ne : (∏ i : Fin q, z ^ (b i : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hcpow_ne (b i)
    rw [meijerGMellinKernel_apply, hN_eq, hD_eq, ← hpow_div]
    field_simp [hDz0, hΓprod_ne, hpowb_ne]
  have hquot_err : ‖Nz / Dz - (1 + κ / z)‖ ≤ C / ‖z‖ ^ 2 := by
    have halg : Nz / Dz - (1 + κ / z) =
        ((Nz - (1 + Ka / z)) - (Dz - (1 + Kb / z)) * (1 + (Ka - Kb) / z) -
          (Kb * (Ka - Kb)) / z ^ 2) / Dz := by
      rw [hκ_eq]; field_simp [hDz0, hz0]; ring
    have h1Kab : ‖1 + (Ka - Kb) / z‖ ≤ 3 / 2 := by
      have hdiv : ‖(Ka - Kb) / z‖ ≤ 1 / 2 := by
        rw [norm_div]; exact (div_le_div_iff₀ hz_pos two_pos).mpr (by linarith)
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hnum_le : ‖(Nz - (1 + Ka / z)) - (Dz - (1 + Kb / z)) * (1 + (Ka - Kb) / z) -
        (Kb * (Ka - Kb)) / z ^ 2‖ ≤ (Ca + (3 / 2 : ℝ) * Cb + ‖Kb‖ * ‖Ka - Kb‖) / ‖z‖ ^ 2 := by
      have hmid : ‖(Dz - (1 + Kb / z)) * (1 + (Ka - Kb) / z)‖ ≤ (3 / 2 * Cb) / ‖z‖ ^ 2 := by
        rw [norm_mul]
        calc ‖Dz - (1 + Kb / z)‖ * ‖1 + (Ka - Kb) / z‖
            ≤ (Cb / ‖z‖ ^ 2) * (3 / 2) := mul_le_mul hD_err h1Kab (norm_nonneg _) (by positivity)
          _ = (3 / 2 * Cb) / ‖z‖ ^ 2 := by ring
      have htail : ‖(Kb * (Ka - Kb)) / z ^ 2‖ = (‖Kb‖ * ‖Ka - Kb‖) / ‖z‖ ^ 2 := by
        rw [norm_div, norm_mul, norm_pow]
      calc ‖(Nz - (1 + Ka / z)) - (Dz - (1 + Kb / z)) * (1 + (Ka - Kb) / z) -
              (Kb * (Ka - Kb)) / z ^ 2‖
          ≤ ‖Nz - (1 + Ka / z)‖ + ‖(Dz - (1 + Kb / z)) * (1 + (Ka - Kb) / z)‖ +
              ‖(Kb * (Ka - Kb)) / z ^ 2‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ Ca / ‖z‖ ^ 2 + (3 / 2 * Cb) / ‖z‖ ^ 2 + (‖Kb‖ * ‖Ka - Kb‖) / ‖z‖ ^ 2 :=
            add_le_add (add_le_add hN_err hmid) htail.le
        _ = (Ca + (3 / 2 : ℝ) * Cb + ‖Kb‖ * ‖Ka - Kb‖) / ‖z‖ ^ 2 := by ring
    rw [halg, norm_div]
    calc ‖(Nz - (1 + Ka / z)) - (Dz - (1 + Kb / z)) * (1 + (Ka - Kb) / z) -
            (Kb * (Ka - Kb)) / z ^ 2‖ / ‖Dz‖
        ≤ ((Ca + (3 / 2 : ℝ) * Cb + ‖Kb‖ * ‖Ka - Kb‖) / ‖z‖ ^ 2) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hD_lb
      _ = C / ‖z‖ ^ 2 := by dsimp only [C]; ring
  rw [hM_fac, ← mul_sub, norm_mul, ← Complex.ofReal_neg, norm_cpow_ofReal hz0 (-ψ)]
  exact mul_le_mul_of_nonneg_left hquot_err (Real.rpow_nonneg (norm_nonneg z) _)

private theorem exists_meijerG_diff_decay_bound {q : ℕ} {a b : Fin q → ℝ}
    (hb : ∀ i : Fin q, 0 < b i) (hψ : 0 < ∑ i : Fin q, (b i - a i)) :
    let ψ : ℝ := ∑ i : Fin q, (b i - a i)
    let K₁ : ℝ := (∑ i : Fin q, (a i * (a i - 1) - b i * (b i - 1)) / 2) + ψ * (ψ + 1) / 2
    let D : ℂ → ℂ := fun z ↦
      meijerGMellinKernel q a b z - meijerGMellinKernel 1 ![1] ![1 + ψ] z -
        (K₁ : ℂ) * meijerGMellinKernel 1 ![1] ![2 + ψ] z
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ z : ℂ, R₀ ≤ ‖z‖ → |z.arg| ≤ 3 * Real.pi / 4 → ‖D z‖ ≤ C₀ / (1 + ‖z‖) ^ 2 := by
  intro ψ K₁ D
  obtain ⟨R_M, hR_M, C_M, hC_M, hM⟩ := exists_meijerGMellinKernel_two_term_asymp hb
  have hb1 : ∀ i : Fin 1, 0 < (![1 + ψ] : Fin 1 → ℝ) i :=
    Fin.forall_fin_one.mpr (by simp only [Matrix.cons_val_zero]; linarith)
  obtain ⟨R_1, hR_1, C_1, hC_1, h1⟩ := exists_meijerGMellinKernel_two_term_asymp hb1
  obtain ⟨R_2, _, C_2, hC_2, h2⟩ := Complex.exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le
    (by positivity) (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi)
    (1 : ℂ) ((2 + ψ : ℝ) : ℂ)
  let R₀ : ℝ := max R_M (max R_1 (max R_2 1))
  let C₀ : ℝ := 4 * (C_M + C_1 + |K₁| * C_2)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨R₀, (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    C₀, hC₀_pos, fun z hzR harg ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hzR
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hz_slit : z ∈ Complex.slitPlane := slitPlane_of_abs_arg_le hz0 harg
  have h2p : Complex.Gamma (z + ((2 + ψ : ℝ) : ℂ)) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    have hmem := slitPlane_add_of_pos (by linarith : 0 < 2 + ψ) hz_slit
    rw [add_comm ((2 + ψ : ℝ) : ℂ) z, hm, Complex.mem_slitPlane_iff] at hmem
    simp at hmem; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcpow2 : z ^ ((1 : ℂ) - ((2 + ψ : ℝ) : ℂ)) = z ^ (-(ψ : ℂ)) * z⁻¹ := by
    rw [show (1 : ℂ) - ((2 + ψ : ℝ) : ℂ) = -(ψ : ℂ) - 1 by push_cast; ring,
      Complex.cpow_sub _ _ hz0, Complex.cpow_one]
    ring
  have h2_err : ‖meijerGMellinKernel 1 ![1] ![2 + ψ] z - z ^ (-(ψ : ℂ)) * (1 / z)‖ ≤
      ‖z‖ ^ (-ψ) * (C_2 / ‖z‖ ^ 2) := by
    have hb2 := h2 z (by linarith [Real.pi_pos] : |z.arg| ≤ Real.pi - Real.pi / 4)
      (((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hzR)
    have hker2 : meijerGMellinKernel 1 ![1] ![2 + ψ] z =
        Complex.Gamma (z + 1) / Complex.Gamma (z + ((2 + ψ : ℝ) : ℂ)) := by
      simp only [meijerGMellinKernel_apply, Fin.prod_univ_one, Matrix.cons_val_zero,
        Complex.ofReal_one, add_comm]
    have hdiff_eq : meijerGMellinKernel 1 ![1] ![2 + ψ] z - z ^ (-(ψ : ℂ)) * (1 / z) =
        (z ^ (-(ψ : ℂ)) * z⁻¹) *
          (Complex.Gamma (z + 1) /
            (Complex.Gamma (z + ((2 + ψ : ℝ) : ℂ)) * z ^ ((1 : ℂ) - ((2 + ψ : ℝ) : ℂ))) - 1) := by
      rw [hker2, one_div, ← hcpow2]
      have hpow_ne : z ^ ((1 : ℂ) - ((2 + ψ : ℝ) : ℂ)) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
      field_simp [h2p, hpow_ne]
    rw [hdiff_eq, norm_mul, norm_mul, ← Complex.ofReal_neg, norm_cpow_ofReal hz0 (-ψ), norm_inv]
    calc ‖z‖ ^ (-ψ) * ‖z‖⁻¹ *
          ‖Complex.Gamma (z + 1) /
            (Complex.Gamma (z + ((2 + ψ : ℝ) : ℂ)) * z ^ ((1 : ℂ) - ((2 + ψ : ℝ) : ℂ))) - 1‖
        ≤ ‖z‖ ^ (-ψ) * ‖z‖⁻¹ * (C_2 / ‖z‖) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = ‖z‖ ^ (-ψ) * (C_2 / ‖z‖ ^ 2) := by ring
  let κM : ℂ := ∑ i : Fin q,
    ((a i : ℂ) * ((a i : ℂ) - 1) / 2 - (b i : ℂ) * ((b i : ℂ) - 1) / 2)
  let κ₁ : ℂ := ∑ i : Fin 1,
    (((![1] : Fin 1 → ℝ) i : ℂ) * (((![1] : Fin 1 → ℝ) i : ℂ) - 1) / 2 -
     ((![1 + ψ] : Fin 1 → ℝ) i : ℂ) * (((![1 + ψ] : Fin 1 → ℝ) i : ℂ) - 1) / 2)
  have hκ₁_eq : κ₁ = -((ψ * (ψ + 1) / 2 : ℝ) : ℂ) := by
    dsimp only [κ₁]; simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; push_cast; ring
  have hψ₁ : ∑ i : Fin 1, ((![1 + ψ] : Fin 1 → ℝ) i - ![1] i) = ψ := by simp
  have hKM_eq : ((∑ i : Fin q, (a i * (a i - 1) - b i * (b i - 1)) / 2 : ℝ) : ℂ) = κM := by
    dsimp only [κM]; push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hcancel : (K₁ : ℂ) = κM - κ₁ := by
    rw [hκ₁_eq, ← hKM_eq]; dsimp only [K₁]; push_cast; ring
  have hD_alg : D z =
      (meijerGMellinKernel q a b z - z ^ (-(ψ : ℂ)) * (1 + κM / z)) -
        (meijerGMellinKernel 1 ![1] ![1 + ψ] z - z ^ (-(ψ : ℂ)) * (1 + κ₁ / z)) -
        (K₁ : ℂ) * (meijerGMellinKernel 1 ![1] ![2 + ψ] z - z ^ (-(ψ : ℂ)) * (1 / z)) := by
    dsimp only [D]; rw [hcancel]; ring
  have hM_bd : ‖meijerGMellinKernel q a b z - z ^ (-(ψ : ℂ)) * (1 + κM / z)‖ ≤
      ‖z‖ ^ (-ψ) * (C_M / ‖z‖ ^ 2) :=
    hM z harg ((le_max_left _ _).trans hzR)
  have h1_bd_raw : ‖meijerGMellinKernel 1 ![1] ![1 + ψ] z -
      z ^ (-((∑ i : Fin 1, ((![1 + ψ] : Fin 1 → ℝ) i - ![1] i) : ℝ) : ℂ)) * (1 + κ₁ / z)‖ ≤
      ‖z‖ ^ (-(∑ i : Fin 1, ((![1 + ψ] : Fin 1 → ℝ) i - ![1] i))) * (C_1 / ‖z‖ ^ 2) :=
    h1 z harg (((le_max_left _ _).trans (le_max_right _ _)).trans hzR)
  rw [hψ₁] at h1_bd_raw
  have h1_bd : ‖meijerGMellinKernel 1 ![1] ![1 + ψ] z - z ^ (-(ψ : ℂ)) * (1 + κ₁ / z)‖ ≤
      ‖z‖ ^ (-ψ) * (C_1 / ‖z‖ ^ 2) := h1_bd_raw
  have hpow_le_one : ‖z‖ ^ (-ψ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith)
  have h4z : 1 / ‖z‖ ^ 2 ≤ 4 / (1 + ‖z‖) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hz_pos) (by positivity)]; nlinarith
  calc ‖D z‖
      ≤ ‖meijerGMellinKernel q a b z - z ^ (-(ψ : ℂ)) * (1 + κM / z)‖ +
          ‖meijerGMellinKernel 1 ![1] ![1 + ψ] z - z ^ (-(ψ : ℂ)) * (1 + κ₁ / z)‖ +
          ‖(K₁ : ℂ)‖ * ‖meijerGMellinKernel 1 ![1] ![2 + ψ] z - z ^ (-(ψ : ℂ)) * (1 / z)‖ := by
        rw [hD_alg]
        calc ‖_ - _ - _‖ ≤ ‖_ - _‖ + ‖(K₁ : ℂ) * _‖ := norm_sub_le _ _
          _ ≤ (‖_‖ + ‖_‖) + ‖(K₁ : ℂ)‖ * ‖_‖ := by rw [norm_mul]; gcongr; exact norm_sub_le _ _
    _ ≤ ‖z‖ ^ (-ψ) * (C_M / ‖z‖ ^ 2) + ‖z‖ ^ (-ψ) * (C_1 / ‖z‖ ^ 2) +
          |K₁| * (‖z‖ ^ (-ψ) * (C_2 / ‖z‖ ^ 2)) := by
        rw [Complex.norm_real, Real.norm_eq_abs]; gcongr
    _ = ‖z‖ ^ (-ψ) * (C_M + C_1 + |K₁| * C_2) * (1 / ‖z‖ ^ 2) := by ring
    _ ≤ 1 * (C_M + C_1 + |K₁| * C_2) * (4 / (1 + ‖z‖) ^ 2) := by gcongr
    _ = C₀ / (1 + ‖z‖) ^ 2 := by dsimp only [C₀]; ring

private theorem meijerG_diff_representation {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i)) :
    let ψ : ℝ := ∑ i : Fin q, (b i - a i)
    let K₁ : ℝ := (∑ i : Fin q, (a i * (a i - 1) - b i * (b i - 1)) / 2) + ψ * (ψ + 1) / 2
    let D : ℂ → ℂ := fun z ↦
      meijerGMellinKernel q a b z - meijerGMellinKernel 1 ![1] ![1 + ψ] z -
        (K₁ : ℂ) * meijerGMellinKernel 1 ![1] ![2 + ψ] z
    ∃ σ₀ : ℝ, σ₀ < 0 ∧ HasHalfPlaneDecay σ₀ 0 D ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        meijerGDensity q a b s = bromwichHalfPlaneReal 1 D (-Real.log s) +
          s * (1 - s) ^ (ψ - 1) / Real.Gamma ψ +
          K₁ * (s * (1 - s) ^ ψ / Real.Gamma (1 + ψ)) := by
  intro ψ K₁ D
  have hne_fin : Nonempty (Fin q) :=
    ⟨⟨0, Nat.pos_of_ne_zero fun hq ↦ by subst hq; simp at hsum⟩⟩
  let c_min : ℝ := min (Finset.univ.inf' Finset.univ_nonempty a)
    (Finset.univ.inf' Finset.univ_nonempty b)
  have hc_min : 0 < c_min := lt_min ((Finset.lt_inf'_iff _).mpr fun i _ ↦ ha i)
    ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hb i)
  let σ₀ : ℝ := -min (1 / 2) (c_min / 2)
  have hσ₀_neg : σ₀ < 0 := by
    dsimp [σ₀]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hc_min)]
  have hσ₀_ge_c : -(c_min / 2) ≤ σ₀ := by
    dsimp [σ₀]; linarith [min_le_right (1 / 2) (c_min / 2)]
  have hσ₀_ge_half : -(1 / 2 : ℝ) ≤ σ₀ := by
    dsimp [σ₀]; linarith [min_le_left (1 / 2) (c_min / 2)]
  have ha1 : ∀ i : Fin 1, 0 < (![1] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr (by norm_num)
  have hb1 : ∀ i : Fin 1, 0 < (![1 + ψ] : Fin 1 → ℝ) i :=
    Fin.forall_fin_one.mpr (by simp only [Matrix.cons_val_zero]; linarith)
  have hb2 : ∀ i : Fin 1, 0 < (![2 + ψ] : Fin 1 → ℝ) i :=
    Fin.forall_fin_one.mpr (by simp only [Matrix.cons_val_zero]; linarith)
  have hdiff_M := meijerGMellinKernel_differentiableOn_halfPlane (a := a) (b := b) (σ₀ := σ₀)
    (fun i ↦ by have hai : c_min ≤ a i :=
                  (min_le_left _ _).trans (Finset.inf'_le a (Finset.mem_univ i))
                linarith)
    (fun i ↦ by have hbi : c_min ≤ b i :=
                  (min_le_right _ _).trans (Finset.inf'_le b (Finset.mem_univ i))
                linarith)
  have hdiff_B1 := meijerGMellinKernel_differentiableOn_halfPlane (a := ![1]) (b := ![1 + ψ])
    (σ₀ := σ₀)
    (Fin.forall_fin_one.mpr (by simp only [Matrix.cons_val_zero]; linarith))
    (Fin.forall_fin_one.mpr (by simp only [Matrix.cons_val_zero]; linarith))
  have hdiff_B2 := meijerGMellinKernel_differentiableOn_halfPlane (a := ![1]) (b := ![2 + ψ])
    (σ₀ := σ₀)
    (Fin.forall_fin_one.mpr (by simp only [Matrix.cons_val_zero]; linarith))
    (Fin.forall_fin_one.mpr (by simp only [Matrix.cons_val_zero]; linarith))
  have hdiff_D : DifferentiableOn ℂ D {z : ℂ | σ₀ < z.re} :=
    (hdiff_M.sub hdiff_B1).sub (hdiff_B2.const_mul (K₁ : ℂ))
  have hdecay_D := exists_meijerG_diff_decay_bound hb hsum
  have hD_hp : HasHalfPlaneDecay σ₀ 0 D := differentiableOn_halfPlane_of_bounds hdiff_D hdecay_D
  have hD_slit : DifferentiableOn ℂ D Complex.slitPlane := fun z hz ↦
    (((meijerGMellinKernel_differentiableAt_slitPlane ha hb hz).sub
      (meijerGMellinKernel_differentiableAt_slitPlane ha1 hb1 hz)).sub
      ((meijerGMellinKernel_differentiableAt_slitPlane ha1 hb2 hz).const_mul
        (K₁ : ℂ))).differentiableWithinAt
  have hcont_M := meijerGMellinKernel_continuous_bent ha hb
  have hcont_1 := meijerGMellinKernel_continuous_bent ha1 hb1
  have hcont_2 := meijerGMellinKernel_continuous_bent ha1 hb2
  obtain ⟨CM, hCM, MM, hm_bd⟩ := meijerGMellinKernel_bent_poly_bound ha hb
  obtain ⟨C1, hC1, M1, h1_bd⟩ := meijerGMellinKernel_bent_poly_bound ha1 hb1
  obtain ⟨C₂, hC₂, M₂, h2p⟩ := meijerGMellinKernel_bent_poly_bound ha1 hb2
  have hbd_M : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖meijerGMellinKernel q a b (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        C * (1 + |τ|) ^ M :=
    ⟨CM, hCM, MM, hm_bd⟩
  have hbd_1 : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖meijerGMellinKernel 1 ![1] ![1 + ψ] (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        C * (1 + |τ|) ^ M :=
    ⟨C1, hC1, M1, h1_bd⟩
  have hcont_K2 : Continuous (fun τ : ℝ ↦
      (K₁ : ℂ) * meijerGMellinKernel 1 ![1] ![2 + ψ] (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) :=
    continuous_const.mul hcont_2
  let CK2 : ℝ := (|K₁| + 1) * C₂
  let MK2 : ℕ := M₂
  have hCK2 : 0 < CK2 := by positivity
  have hk2_bd : ∀ τ : ℝ,
      ‖(K₁ : ℂ) * meijerGMellinKernel 1 ![1] ![2 + ψ]
        (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ CK2 * (1 + |τ|) ^ MK2 := fun τ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (h2p τ) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    dsimp only [CK2, MK2]; ring
  have hcont_D : Continuous (fun τ : ℝ ↦ D (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) :=
    (hcont_M.sub hcont_1).sub hcont_K2
  let Mmax : ℕ := max MM (max M1 MK2)
  have hbd_D : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖D (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M := by
    refine ⟨CM + C1 + CK2, by positivity, Mmax, fun τ ↦ ?_⟩
    have hp1 : (1 + |τ|) ^ MM ≤ (1 + |τ|) ^ Mmax :=
      pow_le_pow_right₀ (by linarith [abs_nonneg τ]) (le_max_left _ _)
    have hp2 : (1 + |τ|) ^ M1 ≤ (1 + |τ|) ^ Mmax :=
      pow_le_pow_right₀ (by linarith [abs_nonneg τ]) ((le_max_left _ _).trans (le_max_right _ _))
    have hp3 : (1 + |τ|) ^ MK2 ≤ (1 + |τ|) ^ Mmax :=
      pow_le_pow_right₀ (by linarith [abs_nonneg τ]) ((le_max_right _ _).trans (le_max_right _ _))
    calc ‖D (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ ‖meijerGMellinKernel q a b (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ +
            ‖meijerGMellinKernel 1 ![1] ![1 + ψ] (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ +
            ‖(K₁ : ℂ) * meijerGMellinKernel 1 ![1] ![2 + ψ]
              (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ := by
          dsimp only [D]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ CM * (1 + |τ|) ^ MM + C1 * (1 + |τ|) ^ M1 + CK2 * (1 + |τ|) ^ MK2 :=
          add_le_add (add_le_add (hm_bd τ) (h1_bd τ)) (hk2_bd τ)
      _ ≤ CM * (1 + |τ|) ^ Mmax + C1 * (1 + |τ|) ^ Mmax + CK2 * (1 + |τ|) ^ Mmax := by
          gcongr
      _ = (CM + C1 + CK2) * (1 + |τ|) ^ Mmax := by ring
  obtain ⟨hB2_eq, hB1_eq⟩ := bentMellinInv_one_beta_descent hsum
  refine ⟨σ₀, hσ₀_neg, hD_hp, fun s hs ↦ ?_⟩
  have hD_brom := bentMellinInv_eq_bromwichHalfPlaneReal_of_decay hD_slit hcont_D hbd_D hdecay_D
    ⟨σ₀, hσ₀_neg.trans zero_lt_one, hD_hp⟩ hs
  let M1diff : ℂ → ℂ := fun z ↦ meijerGMellinKernel q a b z - meijerGMellinKernel 1 ![1] ![1 + ψ] z
  let K2term : ℂ → ℂ := fun z ↦ (K₁ : ℂ) * meijerGMellinKernel 1 ![1] ![2 + ψ] z
  have hcont_M1 : Continuous (fun τ : ℝ ↦ M1diff (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) :=
    hcont_M.sub hcont_1
  have hbd_M1 : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖M1diff (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M := by
    refine ⟨CM + C1, by positivity, max MM M1, fun τ ↦ ?_⟩
    have hp1 : (1 + |τ|) ^ MM ≤ (1 + |τ|) ^ max MM M1 :=
      pow_le_pow_right₀ (by linarith [abs_nonneg τ]) (le_max_left MM M1)
    have hp2 : (1 + |τ|) ^ M1 ≤ (1 + |τ|) ^ max MM M1 :=
      pow_le_pow_right₀ (by linarith [abs_nonneg τ]) (le_max_right MM M1)
    calc ‖M1diff (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ _ + _ := norm_sub_le _ _
      _ ≤ CM * (1 + |τ|) ^ MM + C1 * (1 + |τ|) ^ M1 := add_le_add (hm_bd τ) (h1_bd τ)
      _ ≤ CM * (1 + |τ|) ^ max MM M1 + C1 * (1 + |τ|) ^ max MM M1 := by gcongr
      _ = (CM + C1) * (1 + |τ|) ^ max MM M1 := by ring
  have hcont_K2' : Continuous (fun τ : ℝ ↦ K2term (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) :=
    hcont_K2
  have hbd_K2' : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ τ : ℝ,
      ‖K2term (((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ M :=
    ⟨CK2, hCK2, MK2, hk2_bd⟩
  have hsub1 := bentMellinInv_sub (F := M1diff) (G := K2term)
    (integrableOn_bentMellinInv_Iic hcont_M1 hbd_M1 hs)
    (integrableOn_bentMellinInv_Ici hcont_M1 hbd_M1 hs)
    (integrableOn_bentMellinInv_Iic hcont_K2' hbd_K2' hs)
    (integrableOn_bentMellinInv_Ici hcont_K2' hbd_K2' hs)
  have hsub2 := bentMellinInv_sub
    (F := meijerGMellinKernel q a b) (G := meijerGMellinKernel 1 ![1] ![1 + ψ])
    (integrableOn_bentMellinInv_Iic hcont_M hbd_M hs)
    (integrableOn_bentMellinInv_Ici hcont_M hbd_M hs)
    (integrableOn_bentMellinInv_Iic hcont_1 hbd_1 hs)
    (integrableOn_bentMellinInv_Ici hcont_1 hbd_1 hs)
  have hD_split : bentMellinInv D s =
      bentMellinInv (meijerGMellinKernel q a b) s -
        bentMellinInv (meijerGMellinKernel 1 ![1] ![1 + ψ]) s -
        K₁ * bentMellinInv (meijerGMellinKernel 1 ![1] ![2 + ψ]) s := by
    rw [show bentMellinInv D s = _ from rfl, hsub1, hsub2, bentMellinInv_ofReal_mul]
  have hB1s : s * (1 - s) ^ (ψ - 1) / Real.Gamma ψ =
      bentMellinInv (meijerGMellinKernel 1 ![1] ![1 + ψ]) s := hB1_eq hs
  have hB2s : s * (1 - s) ^ ψ / Real.Gamma (1 + ψ) =
      bentMellinInv (meijerGMellinKernel 1 ![1] ![2 + ψ]) s := hB2_eq hs
  rw [meijerGDensity_eq_of_mem_Ioo hs, hB1s, hB2s, ← hD_brom, hD_split]
  ring

private theorem integrableOn_and_integral_exp_neg_mul_meijerGDensity_nonneg {q : ℕ}
    {a b : Fin q → ℝ} (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i)) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * meijerGDensity q a b (Real.exp (-t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * meijerGDensity q a b (Real.exp (-t)) =
        (∏ i : Fin q, Real.Gamma (a i + r)) / (∏ i : Fin q, Real.Gamma (b i + r)) := by
  let ψ : ℝ := ∑ i : Fin q, (b i - a i)
  let K₁ : ℝ := (∑ i : Fin q, (a i * (a i - 1) - b i * (b i - 1)) / 2) + ψ * (ψ + 1) / 2
  let D : ℂ → ℂ := fun z ↦
    meijerGMellinKernel q a b z - meijerGMellinKernel 1 ![1] ![1 + ψ] z -
      (K₁ : ℂ) * meijerGMellinKernel 1 ![1] ![2 + ψ] z
  obtain ⟨σ₀, hσ₀, hD_hp, hrep⟩ := meijerG_diff_representation ha hb hsum
  have hexp_mem : ∀ {t : ℝ}, 0 < t → Real.exp (-t) ∈ Ioo (0 : ℝ) 1 := fun ht ↦
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  let f₀ : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * bromwichHalfPlaneReal 1 D t
  let f₁ : ℝ → ℝ := fun t ↦ Real.exp (-r * t) *
    (Real.exp (-t) ^ (1 : ℝ) * (1 - Real.exp (-t)) ^ (ψ - 1) / Real.Gamma ψ)
  let f₂ : ℝ → ℝ := fun t ↦ K₁ * (Real.exp (-r * t) *
    (Real.exp (-t) ^ (1 : ℝ) * (1 - Real.exp (-t)) ^ (1 + ψ - 1) / Real.Gamma (1 + ψ)))
  have h0_int := integrableOn_exp_neg_mul_bromwichHalfPlaneReal hD_hp (σ := 1) (by linarith)
    (r := r) (hσ₀.trans_le hr)
  have h0_val := integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hD_hp (σ := 1) (by linarith)
    (r := r) (hσ₀.trans_le hr)
  obtain ⟨h1_int, h1_val⟩ := integrableOn_and_integral_exp_neg_mul_beta zero_lt_one hsum hr
  obtain ⟨h2_int', h2_val'⟩ :=
    integrableOn_and_integral_exp_neg_mul_beta zero_lt_one (by linarith : 0 < 1 + ψ) hr
  have h2_int : IntegrableOn f₂ (Ioi 0) := h2_int'.const_mul K₁
  have h_sum_int : IntegrableOn (fun t ↦ f₀ t + f₁ t + f₂ t) (Ioi 0) :=
    (h0_int.add h1_int).add h2_int
  have h_congr : EqOn (fun t ↦ f₀ t + f₁ t + f₂ t)
      (fun t ↦ Real.exp (-r * t) * meijerGDensity q a b (Real.exp (-t))) (Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only [f₀, f₁, f₂]
    rw [hrep (Real.exp (-t)) (hexp_mem ht), Real.log_exp, neg_neg, Real.rpow_one,
      show 1 + ψ - 1 = ψ by ring]
    ring
  have h0_int' : IntegrableOn f₀ (Ioi 0) := h0_int
  have h1_int' : IntegrableOn f₁ (Ioi 0) := h1_int
  have h01_int : IntegrableOn (fun t ↦ f₀ t + f₁ t) (Ioi 0) := h0_int'.add h1_int'
  refine ⟨h_sum_int.congr_fun h_congr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi h_congr,
    integral_add h01_int h2_int, integral_add h0_int' h1_int', h0_val, h1_val]
  have h2_val : ∫ t in Ioi (0 : ℝ), f₂ t = K₁ * (Real.Gamma (1 + r) / Real.Gamma (2 + ψ + r)) := by
    change ∫ t in Ioi (0 : ℝ), K₁ * _ = _
    rw [integral_const_mul, h2_val', show 1 + (1 + ψ) + r = 2 + ψ + r by ring]
  rw [h2_val]
  have hD_re : (D (r : ℂ)).re =
      (∏ i : Fin q, Real.Gamma (a i + r)) / (∏ i : Fin q, Real.Gamma (b i + r)) -
        Real.Gamma (1 + r) / Real.Gamma (1 + ψ + r) -
        K₁ * (Real.Gamma (1 + r) / Real.Gamma (2 + ψ + r)) := by
    dsimp only [D]
    rw [Complex.sub_re, Complex.sub_re, meijerGMellinKernel_ofReal, meijerGMellinKernel_ofReal,
      meijerGMellinKernel_ofReal, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
      Complex.ofReal_re]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
  rw [hD_re, show 1 + ψ + r = 1 + r + ψ by ring]
  ring

/-- Integrability of the Laplace-transformed Meijer-$G$ density $t \mapsto
e^{-\mu t} \mathbf{1}_{(0, \infty)}(t) \rho_{\mathbf{a},\mathbf{b}}(e^{-t})$ for $\mu > 0$ when
$a_i, b_i > 0$ and $0 < \sum_i (b_i - a_i)$. -/
theorem integrable_exp_neg_mul_meijerGDensity {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i)) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun t ↦ Real.exp (-μ * t) *
      (if 0 < t then meijerGDensity q a b (Real.exp (-t)) else 0)) := by
  have hint := (integrableOn_and_integral_exp_neg_mul_meijerGDensity_nonneg ha hb hsum hμ.le).1
  have hind : (fun t ↦ Real.exp (-μ * t) *
      (if 0 < t then meijerGDensity q a b (Real.exp (-t)) else 0)) =
      (Ioi (0 : ℝ)).indicator
        (fun t ↦ Real.exp (-μ * t) * meijerGDensity q a b (Real.exp (-t))) := by
    ext t; by_cases ht : 0 < t <;> simp [Set.indicator, ht]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]
  exact hint

/-- Laplace transform formula for `meijerGDensity` without nonnegativity assumptions: for
$a_i, b_i > 0$, $0 < \sum_i (b_i - a_i)$, and $\mu > 0$,
$$\frac{\prod_{i=1}^q \Gamma(a_i + \mu)}{\prod_{i=1}^q \Gamma(b_i + \mu)} =
  \int_{\mathbb{R}} e^{-\mu t} \mathbf{1}_{(0, \infty)}(t)\,\rho_{\mathbf{a}, \mathbf{b}}(e^{-t})\,
  \mathrm{d}t.$$ -/
theorem integral_exp_neg_mul_meijerGDensity {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i)) {μ : ℝ} (hμ : 0 < μ) :
    (∏ i : Fin q, Real.Gamma (a i + μ)) / (∏ i : Fin q, Real.Gamma (b i + μ)) =
      ∫ t : ℝ, Real.exp (-μ * t) *
        (if 0 < t then meijerGDensity q a b (Real.exp (-t)) else 0) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun t (ht : t ∉ Ioi (0 : ℝ)) ↦ by
    simp only [mem_Ioi] at ht; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, mul_zero]), eq_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ by
      simp only [mem_Ioi] at ht; simp [ht] : EqOn _
      (fun t ↦ Real.exp (-μ * t) * meijerGDensity q a b (Real.exp (-t))) _)]
  exact (integrableOn_and_integral_exp_neg_mul_meijerGDensity_nonneg ha hb hsum hμ.le).2

/-- Mellin-to-Laplace bridge (Eq. (11)): under $a_i, b_i > 0$,
$0 < \sum_i (b_i - a_i)$, and $\rho_{\mathbf{a}, \mathbf{b}} \ge 0$ on $(0, 1)$, the function
$g_0(t) = \mathbf{1}_{(0, \infty)}(t)\,\rho_{\mathbf{a}, \mathbf{b}}(e^{-t})$ is nonnegative on
$\mathbb{R}$ and satisfies
$$\frac{\prod_{i=1}^q \Gamma(a_i + \mu)}{\prod_{i=1}^q \Gamma(b_i + \mu)} =
  \int_{\mathbb{R}} e^{-\mu t}\,g_0(t)\,\mathrm{d}t \qquad (\mu > 0).$$ -/
theorem meijerGDensity_laplace_representation {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s) :
    let g₀ : ℝ → ℝ := fun t ↦ if 0 < t then meijerGDensity q a b (Real.exp (-t)) else 0
    (∀ t : ℝ, 0 ≤ g₀ t) ∧
      ∀ {μ : ℝ}, 0 < μ →
        (∏ i : Fin q, Real.Gamma (a i + μ)) / (∏ i : Fin q, Real.Gamma (b i + μ)) =
          ∫ t : ℝ, Real.exp (-μ * t) * g₀ t :=
  ⟨fun t ↦ by dsimp only; split_ifs with ht <;> [exact hnn _ ⟨Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩; exact le_rfl],
    fun hμ ↦ integral_exp_neg_mul_meijerGDensity ha hb hsum hμ⟩

/-- Parameter-shift identity for `meijerGDensity` via Lerch uniqueness: for $a_i, b_i > 0$,
$0 < \sum_i (b_i - a_i)$, $\delta \ge 0$, and $s \in (0, 1)$,
$$\rho_{\mathbf{a} + \delta, \mathbf{b} + \delta}(s) =
  s^\delta\,\rho_{\mathbf{a}, \mathbf{b}}(s).$$ -/
theorem meijerGDensity_shift {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i)) {δ : ℝ} (hδ : 0 ≤ δ)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    meijerGDensity q (fun i ↦ a i + δ) (fun i ↦ b i + δ) s = s ^ δ * meijerGDensity q a b s := by
  have haδ : ∀ i : Fin q, 0 < a i + δ := fun i ↦ by linarith [ha i]
  have hbδ : ∀ i : Fin q, 0 < b i + δ := fun i ↦ by linarith [hb i]
  have hsumδ : 0 < ∑ i : Fin q, ((b i + δ) - (a i + δ)) := by
    simpa [add_sub_add_right_eq_sub] using hsum
  have hexp_mem : ∀ {t : ℝ}, 0 < t → Real.exp (-t) ∈ Ioo (0 : ℝ) 1 := fun ht ↦
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  let f : ℝ → ℝ := fun t ↦
    meijerGDensity q (fun i ↦ a i + δ) (fun i ↦ b i + δ) (Real.exp (-t))
  let g : ℝ → ℝ := fun t ↦ (Real.exp (-t)) ^ δ * meijerGDensity q a b (Real.exp (-t))
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (meijerGDensity_continuousOn_Ioo haδ hbδ).comp (Continuous.continuousOn (by fun_prop))
      fun t ht ↦ hexp_mem ht
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((Continuous.continuousOn (by fun_prop)).rpow_const fun _ _ ↦ Or.inl (Real.exp_pos _).ne').mul
      ((meijerGDensity_continuousOn_Ioo ha hb).comp (Continuous.continuousOn (by fun_prop))
        fun t ht ↦ hexp_mem ht)
  have hf_int : IntegrableOn (fun t ↦ Real.exp (-((1 : ℝ) * t)) * f t) (Ioi 0) := by
    simpa only [neg_mul, one_mul] using
      (integrableOn_and_integral_exp_neg_mul_meijerGDensity_nonneg haδ hbδ hsumδ zero_le_one).1
  have hg_rw : ∀ r : ℝ, EqOn (fun t ↦ Real.exp (-(r * t)) * g t)
      (fun t ↦ Real.exp (-(r + δ) * t) * meijerGDensity q a b (Real.exp (-t))) (Ioi 0) :=
    fun r t _ ↦ by
      dsimp only [g]
      rw [Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
  have hg_int : IntegrableOn (fun t ↦ Real.exp (-((1 : ℝ) * t)) * g t) (Ioi 0) :=
    (integrableOn_and_integral_exp_neg_mul_meijerGDensity_nonneg ha hb hsum
      (r := 1 + δ) (add_nonneg zero_le_one hδ)).1.congr_fun
      (fun t ht ↦ (hg_rw 1 ht).symm) measurableSet_Ioi
  have hlap : ∀ r : ℝ, 1 ≤ r →
      ∫ t in Ioi 0, Real.exp (-(r * t)) * f t = ∫ t in Ioi 0, Real.exp (-(r * t)) * g t := by
    intro r hr
    have hL := (integrableOn_and_integral_exp_neg_mul_meijerGDensity_nonneg haδ hbδ hsumδ
      (r := r) (zero_le_one.trans hr)).2
    have hR := (integrableOn_and_integral_exp_neg_mul_meijerGDensity_nonneg ha hb hsum
      (r := r + δ) (add_nonneg (zero_le_one.trans hr) hδ)).2
    rw [show (fun t : ℝ ↦ Real.exp (-(r * t)) * f t) = fun t ↦ Real.exp (-r * t) * f t from
        funext fun t ↦ by rw [neg_mul], hL,
      setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ hg_rw r ht), hR]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ by ring_nf
  have heq := _root_.eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap
  have ht_pos : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs.1 hs.2)
  have hres := heq ht_pos
  simp only [f, g, neg_neg, Real.exp_log hs.1] at hres
  exact hres

private theorem exp_neg_image_Ioi_meijer :
    (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext s; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩,
    fun ⟨hs0, hs1⟩ ↦
      ⟨-Real.log s, neg_pos.mpr (Real.log_neg hs0 hs1), by rw [neg_neg, Real.exp_log hs0]⟩⟩

private theorem integrableOn_and_integral_rpow_mul_meijerGDensity_div {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i)) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun s : ℝ ↦ s ^ r * (meijerGDensity q a b s / s)) (Ioo (0 : ℝ) 1) volume ∧
      ∫ s in Ioo (0 : ℝ) 1, s ^ r * (meijerGDensity q a b s / s) =
        (∏ i : Fin q, Real.Gamma (a i + r)) / (∏ i : Fin q, Real.Gamma (b i + r)) := by
  obtain ⟨hint_Ioi, hval_Ioi⟩ :=
    integrableOn_and_integral_exp_neg_mul_meijerGDensity_nonneg ha hb hsum hr
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Ioi 0) t :=
    fun t _ ↦ by simpa using ((hasDerivAt_neg t).exp).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) :=
    fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)
  have hsubst : ∀ t ∈ Ioi (0 : ℝ), |-Real.exp (-t)| •
        ((Real.exp (-t)) ^ r * (meijerGDensity q a b (Real.exp (-t)) / Real.exp (-t))) =
      Real.exp (-r * t) * meijerGDensity q a b (Real.exp (-t)) := fun t _ ↦ by
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    rw [abs_neg, abs_of_pos hexp_pos, smul_eq_mul, Real.rpow_def_of_pos hexp_pos, Real.log_exp,
      show -t * r = -r * t by ring]
    field_simp [hexp_pos.ne']
  rw [← exp_neg_image_Ioi_meijer]
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj _).mpr
    (hint_Ioi.congr_fun (fun t ht ↦ (hsubst t ht).symm) measurableSet_Ioi), ?_⟩
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioi hsubst, hval_Ioi]

/-- Mellin moment formula on $(0, 1)$ for the Meijer-$G$ density with respect to
$\mathrm{d}s / s$: for $a_i, b_i > 0$, $0 < \sum_i (b_i - a_i)$, and $r \ge 0$,
$$\int_0^1 s^r\,\rho_{\mathbf{a},\mathbf{b}}(s)\,\frac{\mathrm{d}s}{s} =
  \frac{\prod_{i=1}^q \Gamma(a_i + r)}{\prod_{i=1}^q \Gamma(b_i + r)}.$$ -/
theorem integral_rpow_mul_meijerGDensity_div {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i)) {r : ℝ} (hr : 0 ≤ r) :
    ∫ s in Set.Ioo (0 : ℝ) 1, s ^ r * (meijerGDensity q a b s / s) =
      (∏ i : Fin q, Real.Gamma (a i + r)) / (∏ i : Fin q, Real.Gamma (b i + r)) :=
  (integrableOn_and_integral_rpow_mul_meijerGDensity_div ha hb hsum hr).2

/-- Generalized Stieltjes transform associated with the Meijer-$G$ density on $(-1, \infty)$:
$$\frac{\prod_{i=1}^q \Gamma(b_i)}{\prod_{i=1}^q \Gamma(a_i)}
  \int_0^1 (1 + x s)^{-\sigma}\,\rho_{\mathbf{a},\mathbf{b}}(s)\,\frac{\mathrm{d}s}{s}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def meijerGStieltjes (q : ℕ) (σ : ℝ) (a b : Fin q → ℝ) (x : ℝ) : ℝ :=
  ((∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i))) *
    ∫ s in Set.Ioo (0 : ℝ) 1, (1 + x * s) ^ (-σ) * (meijerGDensity q a b s / s)

/-- Unfolding identity for `meijerGStieltjes`. -/
theorem meijerGStieltjes_def (q : ℕ) (σ : ℝ) (a b : Fin q → ℝ) (x : ℝ) :
    meijerGStieltjes q σ a b x =
      ((∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i))) *
        ∫ s in Set.Ioo (0 : ℝ) 1, (1 + x * s) ^ (-σ) * (meijerGDensity q a b s / s) := by
  unfold meijerGStieltjes; rfl

/-- Evaluation simp lemma for `meijerGStieltjes`. -/
@[simp, grind =]
theorem meijerGStieltjes_apply (q : ℕ) (σ : ℝ) (a b : Fin q → ℝ) (x : ℝ) :
    meijerGStieltjes q σ a b x =
      ((∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i))) *
        ∫ s in Set.Ioo (0 : ℝ) 1, (1 + x * s) ^ (-σ) * (meijerGDensity q a b s / s) :=
  meijerGStieltjes_def q σ a b x

private theorem ascPochhammer_eval_real_eq_gamma_div' {u : ℝ} (hu : 0 < u) (m : ℕ) :
    (_root_.ascPochhammer ℝ m).eval u = Real.Gamma (u + m) / Real.Gamma u := by
  induction m with
  | zero => simp [(Real.Gamma_pos_of_pos hu).ne']
  | succ m ih =>
    rw [_root_.ascPochhammer_succ_eval, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity), mul_div_assoc, mul_comm (u + m)]

private theorem multichoose_eq_ascPochhammer_div_factorial' (σ : ℝ) (m : ℕ) :
    Ring.multichoose σ m = (_root_.ascPochhammer ℝ m).eval σ / (Nat.factorial m : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer σ m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)).mpr (by rw [mul_comm]; exact h)

private theorem abs_ascPochhammer_eval_le' (σ : ℝ) (m : ℕ) :
    |(_root_.ascPochhammer ℝ m).eval σ| ≤
      Real.Gamma (max |σ| 1 + m) / Real.Gamma (max |σ| 1) := by
  have hmax : (0 : ℝ) < max |σ| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [← ascPochhammer_eval_real_eq_gamma_div' hmax m]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [_root_.ascPochhammer_succ_eval, _root_.ascPochhammer_succ_eval, abs_mul]
    have hnn : 0 ≤ (_root_.ascPochhammer ℝ m).eval (max |σ| 1) := by
      rw [ascPochhammer_eval_real_eq_gamma_div' hmax m]
      exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos hmax).le
    have hm : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
    have hterm : |σ + (m : ℝ)| ≤ max |σ| 1 + (m : ℝ) :=
      (abs_add_le σ (m : ℝ)).trans (by rw [hm]; linarith [le_max_left |σ| (1 : ℝ)])
    exact mul_le_mul ih hterm (abs_nonneg _) hnn

/-- **Karp–Prilepkina Stieltjes Representation**: for $a_i, b_i > 0$ with
$0 < \sum_i (b_i - a_i)$, $\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$ on $(0, 1)$, arbitrary real
$\sigma \in \mathbb{R}$, and $x \in (-1, 1)$,
$$\frac{\prod_{i=1}^q \Gamma(b_i)}{\prod_{i=1}^q \Gamma(a_i)}
  \int_0^1 (1 + x s)^{-\sigma}\,\rho_{\mathbf{a},\mathbf{b}}(s)\,\frac{\mathrm{d}s}{s} =
  {}_{q+1}F_q(\sigma, \mathbf{a}; \mathbf{b}; -x).$$ -/
theorem meijerGStieltjes_eq_generalized {q : ℕ} (σ : ℝ)
    {a b : Fin q → ℝ} (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    {x : ℝ} (hx : |x| < 1) :
    meijerGStieltjes q σ a b x = Hypergeometric.generalized (Fin.cons σ a) b (-x) := by
  let coeff : ℕ → ℝ := fun m ↦ Ring.multichoose σ m * (-x) ^ m
  let term : ℕ → ℝ → ℝ := fun m s ↦ coeff m * (s ^ (m : ℝ) * (meijerGDensity q a b s / s))
  have h1xs_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + x * s := fun s hs ↦ by
    have hlt := (abs_lt.mp hx).1; by_cases hx0 : 0 ≤ x <;> nlinarith [hs.1, hs.2]
  have h_ptwise : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasSum (fun m ↦ term m s) ((1 + x * s) ^ (-σ) * (meijerGDensity q a b s / s)) :=
    fun s hs ↦ by
      have habs : |-x * s| < 1 := by
        rw [abs_mul, abs_neg, abs_of_pos hs.1]; nlinarith [hs.1, hs.2, abs_nonneg x]
      have hnb := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := σ) habs).mul_right
        (meijerGDensity q a b s / s)
      rw [show 1 - (-x * s) = 1 + x * s by ring, one_div,
        ← Real.rpow_neg (h1xs_pos s hs).le] at hnb
      refine hnb.congr_fun fun m ↦ ?_; dsimp only [term, coeff]
      rw [Real.rpow_natCast, show (-x * s) ^ m = s ^ m * (-x) ^ m by
        rw [show -x * s = s * (-x) by ring, mul_pow]]; ring
  have haes_ρ : AEStronglyMeasurable (meijerGDensity q a b) (volume.restrict (Ioo 0 1)) :=
    (meijerGDensity_continuousOn_Ioo ha hb).aestronglyMeasurable measurableSet_Ioo
  have hf_meas : ∀ m : ℕ, AEStronglyMeasurable (term m) (volume.restrict (Ioo 0 1)) := fun m ↦
    (((measurable_id.pow_const (m : ℝ)).aemeasurable.mul
      (haes_ρ.aemeasurable.div measurable_id.aemeasurable)).const_mul _).aestronglyMeasurable
  have hint0 := integrableOn_and_integral_rpow_mul_meijerGDensity_div ha hb hsum le_rfl
  have h_sum_ne_top : (∑' m : ℕ, ∫⁻ s in Ioo (0 : ℝ) 1, ‖term m s‖ₑ) ≠ ⊤ := by
    let σ₀ : ℝ := max |σ| 1
    have hσ₀ : 0 < σ₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let maj : ℕ → ℝ := fun m ↦
      (Real.Gamma (σ₀ + m) / (Real.Gamma σ₀ * (Nat.factorial m : ℝ))) * |x| ^ m
    have hmaj_nn : ∀ m : ℕ, 0 ≤ maj m := fun m ↦ by dsimp only [maj]; positivity
    have hmaj_sum : Summable maj :=
      (Real.hasSum_negBinom_of_abs_lt_one hσ₀ (show |(|x|)| < 1 by simpa)).summable
    have h_int_rho : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (meijerGDensity q a b s / s) =
        ENNReal.ofReal ((∏ i : Fin q, Real.Gamma (a i)) / (∏ i : Fin q, Real.Gamma (b i))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint0.1.congr_fun
          (fun s _ ↦ by simp [Real.rpow_zero]) measurableSet_Ioo)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ div_nonneg (hnn s hs) hs.1.le)]
      simpa [Real.rpow_zero] using congrArg ENNReal.ofReal hint0.2
    have h_le_maj : ∀ m : ℕ, ∫⁻ s in Ioo (0 : ℝ) 1, ‖term m s‖ₑ ≤ ENNReal.ofReal (maj m) *
        ENNReal.ofReal ((∏ i : Fin q, Real.Gamma (a i)) / (∏ i : Fin q, Real.Gamma (b i))) := by
      intro m
      have hfac : |(Nat.factorial m : ℝ)| = (Nat.factorial m : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr m.factorial_pos)
      have hcoeff_bd : |coeff m| ≤ maj m := by
        dsimp only [coeff, maj]
        rw [abs_mul, abs_pow, abs_neg, multichoose_eq_ascPochhammer_div_factorial', abs_div, hfac]
        have hdiv : |(_root_.ascPochhammer ℝ m).eval σ| / (Nat.factorial m : ℝ) ≤
            Real.Gamma (σ₀ + m) / (Real.Gamma σ₀ * (Nat.factorial m : ℝ)) := by
          rw [← div_div]
          exact div_le_div_of_nonneg_right (abs_ascPochhammer_eval_le' σ m) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg (abs_nonneg x) m)
      exact (setLIntegral_mono'
        (g := fun s ↦ ENNReal.ofReal (maj m * (meijerGDensity q a b s / s))) measurableSet_Ioo
        fun s hs ↦ by
          rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [term]
          have hdiv_nn : 0 ≤ meijerGDensity q a b s / s := div_nonneg (hnn s hs) hs.1.le
          rw [abs_mul, abs_mul (s ^ (m : ℝ)), abs_of_nonneg (Real.rpow_nonneg hs.1.le _),
            abs_of_nonneg hdiv_nn]
          exact mul_le_mul hcoeff_bd (mul_le_of_le_one_left hdiv_nn
            (Real.rpow_le_one hs.1.le hs.2.le (Nat.cast_nonneg m)))
            (mul_nonneg (Real.rpow_nonneg hs.1.le _) hdiv_nn) (hmaj_nn m)).trans_eq <| by
          simp_rw [ENNReal.ofReal_mul (hmaj_nn m)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h_int_rho]
    refine ne_top_of_le_ne_top ?_
      (Summable.tsum_le_tsum h_le_maj CompleteLattice.summable CompleteLattice.summable)
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hmaj_nn hmaj_sum]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [meijerGStieltjes_apply, setIntegral_congr_fun measurableSet_Ioo
      (fun s hs ↦ (h_ptwise s hs).tsum_eq.symm), MeasureTheory.integral_tsum hf_meas h_sum_ne_top,
    ← tsum_mul_left, Hypergeometric.generalized_def]
  refine tsum_congr fun m ↦ ?_; dsimp only [term, coeff]
  rw [integral_const_mul, integral_rpow_mul_meijerGDensity_div ha hb hsum (Nat.cast_nonneg m),
    Hypergeometric.generalizedCoeff_def]
  conv_rhs => rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  rw [multichoose_eq_ascPochhammer_div_factorial' σ m]
  simp_rw [ascPochhammer_eval_real_eq_gamma_div' (ha _) m,
    ascPochhammer_eval_real_eq_gamma_div' (hb _) m, Finset.prod_div_distrib]
  field_simp [(Nat.cast_ne_zero.mpr m.factorial_ne_zero : (Nat.factorial m : ℝ) ≠ 0),
    prod_gamma_ne_zero ha, prod_gamma_ne_zero hb,
    prod_gamma_ne_zero fun i ↦ add_pos_of_pos_of_nonneg (hb i) (Nat.cast_nonneg m)]

end SharpBalanceRepresentation

end Papers.arxiv_2607_02511
