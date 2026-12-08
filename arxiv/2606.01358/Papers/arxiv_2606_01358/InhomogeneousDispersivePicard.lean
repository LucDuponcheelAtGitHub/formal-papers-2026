module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Papers.arxiv_2606_01358.InhomogeneousDuhamelBounds
public import Papers.arxiv_2606_01358.WeightedCollisionBounds

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_01358.DenominatorMinusBounds
import Papers.arxiv_2606_01358.InhomogeneousDispersiveEstimates

/-!
# Picard Iteration and Characteristic-ODE Lift for Inhomogeneous Kinetic FPUT

Constructs the small-data mild solution for the spatially inhomogeneous kinetic FPUT equation
(Section 8.1, Theorem 9 of Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the
kinetic theory of oscillator chains*, `arXiv:2606.01358v1`) under standard Lean axioms:

* `exists_clean_picard_solution`: Picard iteration in `InhomDispBound` producing a clean
  jointly measurable mild solution `f₀` for a clean initial representative `F₀`.
* `abs_fputCollisionTrilinearIntegrand_le_two`: pointwise trilinear collision integrand bound
  under $\omega^{1/2}$-weighted $L^\infty$ bounds.
* `integrableOn_fputCollisionOp_char`: characteristic-time integrability of the collision operator
  under uniform $\omega^{1/2}$-weighted $L^\infty$ bounds.
* `lift_clean_solution`: characteristic-ODE lift of a clean solution `f₀` with data `F₀ =ᵐ F`
  to an exact mild solution `f` for the raw initial datum `F`.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01358

private abbrev Torus := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosInhomPicard : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoInhomPicard : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Picard Iteration and Clean-Data Solution -/

section CleanPicard

private lemma ib_nonneg {T R : ℝ} {u : ℝ → ℝ → Torus → ℝ} (h : InhomDispBound T u R) : 0 ≤ R :=
  ((inhomDispBound_def T u R).mp h).1

private lemma ib_meas {T R : ℝ} {u : ℝ → ℝ → Torus → ℝ} (h : InhomDispBound T u R) :
    Measurable (fun q : ℝ × ℝ × Torus ↦ u q.1 q.2.1 q.2.2) :=
  ((inhomDispBound_def T u R).mp h).2.1

private lemma ib_pt {T R : ℝ} {u : ℝ → ℝ → Torus → ℝ} (h : InhomDispBound T u R)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) (ξ : Torus) :
    fputDispersion ξ ^ (1 / 2 : ℝ) * |u t x ξ| ≤ R :=
  ((inhomDispBound_def T u R).mp h).2.2.1 t ht x ξ

private lemma ib_l1 {T R : ℝ} {u : ℝ → ℝ → Torus → ℝ} (h : InhomDispBound T u R)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫⁻ p : ℝ × Torus, ‖u t p.1 p.2‖ₑ ∂(volume.prod μB) ≤ ENNReal.ofReal R :=
  ((inhomDispBound_def T u R).mp h).2.2.2.1 t ht

private lemma ib_l2 {T R : ℝ} {u : ℝ → ℝ → Torus → ℝ} (h : InhomDispBound T u R)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * eLpNorm (fun x : ℝ ↦ dispHalfL1 (u t x)) 2 volume ≤
      ENNReal.ofReal R :=
  ((inhomDispBound_def T u R).mp h).2.2.2.2.1 t ht

private lemma ib_disp {T R : ℝ} {u : ℝ → ℝ → Torus → ℝ} (h : InhomDispBound T u R)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * dispHalfL1 (u t x) ≤ ENNReal.ofReal R :=
  ((inhomDispBound_def T u R).mp h).2.2.2.2.2 t ht x

private lemma inhomDispBound_zero (T : ℝ) : InhomDispBound T 0 0 := by
  rw [inhomDispBound_def]
  refine ⟨le_rfl, measurable_const, fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ ?_,
    fun _ _ _ ↦ ?_⟩
  · change ENNReal.ofReal ((1 + _) ^ (1 / 2 : ℝ)) * eLpNorm (fun _ : ℝ ↦ dispHalfL1 0) 2 volume ≤ _
    simp
  · change ENNReal.ofReal ((1 + _) ^ (1 / 2 : ℝ)) * dispHalfL1 0 ≤ _; simp

private lemma inhomDispBound_congr_Icc {T R : ℝ} {u v : ℝ → ℝ → Torus → ℝ}
    (hu : InhomDispBound T u R)
    (hmv : Measurable (fun q : ℝ × ℝ × Torus ↦ v q.1 q.2.1 q.2.2))
    (heq : ∀ t ∈ Icc 0 T, ∀ x ξ, v t x ξ = u t x ξ) : InhomDispBound T v R := by
  rw [inhomDispBound_def] at hu ⊢
  rcases hu with ⟨hR, _, h1, h2, h3, h4⟩
  refine ⟨hR, hmv, fun t ht x ξ ↦ by rw [heq t ht x ξ]; exact h1 t ht x ξ, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht x ↦ by rw [show v t x =
      u t x from funext (heq t ht x)]; exact h4 t ht x⟩
  · simpa only [show ∀ p : ℝ × Torus, v t p.1 p.2 = u t p.1 p.2 from fun p ↦ heq t ht p.1 p.2]
      using h2 t ht
  · rw [show (fun x : ℝ ↦ dispHalfL1 (v t x)) = fun x ↦ dispHalfL1 (u t x) from
      funext fun x ↦ congrArg dispHalfL1 (funext (heq t ht x))]; exact h3 t ht

private lemma measurable_dispHalfL1_of_joint {u : ℝ → ℝ → Torus → ℝ}
    (hu : Measurable (fun q : ℝ × ℝ × Torus ↦ u q.1 q.2.1 q.2.2)) (t : ℝ) :
    Measurable (fun x : ℝ ↦ dispHalfL1 (u t x)) := by
  have hm : Measurable (fun p : ℝ × Torus ↦
      ENNReal.ofReal (fputDispersion p.2 ^ (1 / 2 : ℝ)) * ‖u t p.1 p.2‖ₑ) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_fputDispersion.comp measurable_snd).pow_const (1 / 2 : ℝ))).mul
      (hu.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).eNorm
  rw [show (fun x : ℝ ↦ dispHalfL1 (u t x)) = fun x ↦
      ∫⁻ ξ : Torus, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖u t x ξ‖ₑ ∂μB from
    funext fun _ ↦ dispHalfL1_def _]
  exact hm.lintegral_prod_right'

private lemma liminf_rpow_two_le (a : ℕ → ℝ≥0∞) :
    (liminf a atTop) ^ (2 : ℝ) ≤ liminf (fun n ↦ a n ^ (2 : ℝ)) atTop := by
  have h1 : liminf a atTop ≤ (liminf (fun n ↦ a n ^ (2 : ℝ)) atTop) ^ (1 / 2 : ℝ) := by
    rw [liminf_eq_iSup_iInf_of_nat]
    refine iSup_le fun N ↦ ?_
    have hinf : (⨅ n ≥ N, a n) ^ (2 : ℝ) ≤ liminf (fun n ↦ a n ^ (2 : ℝ)) atTop := by
      rw [liminf_eq_iSup_iInf_of_nat]
      refine le_trans ?_ (le_iSup (fun M : ℕ ↦ ⨅ n ≥ M, a n ^ (2 : ℝ)) N)
      exact le_iInf fun n ↦ le_iInf fun hn ↦ ENNReal.rpow_le_rpow (iInf₂_le n hn) (by norm_num)
    have hpow := ENNReal.rpow_le_rpow hinf (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hpow
  have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2

private lemma dispHalfL1_le_liminf {T R : ℝ} {u : ℕ → ℝ → ℝ → Torus → ℝ} {v : ℝ → ℝ → Torus → ℝ}
    (hu : ∀ n, InhomDispBound T (u n) R) {t : ℝ}
    (hlim : ∀ x ξ, Tendsto (fun n ↦ u n t x ξ) atTop (𝓝 (v t x ξ))) (x : ℝ) :
    dispHalfL1 (v t x) ≤ liminf (fun n ↦ dispHalfL1 (u n t x)) atTop := by
  rw [dispHalfL1_def]
  have h_eq : ∀ ξ : Torus, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖v t x ξ‖ₑ =
      liminf (fun n ↦ ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖u n t x ξ‖ₑ) atTop :=
    fun ξ ↦ (ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto _).comp (hlim x ξ))
      (Or.inr ENNReal.ofReal_ne_top)).liminf_eq.symm
  have hm : ∀ n, Measurable (fun ξ : Torus ↦
      ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖u n t x ξ‖ₑ) := fun n ↦
    (ENNReal.measurable_ofReal.comp (measurable_fputDispersion.pow_const _)).mul
      ((ib_meas (hu n)).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).eNorm
  simpa only [dispHalfL1_def] using (lintegral_congr h_eq).le.trans (lintegral_liminf_le hm)

private lemma inhomDispBound_of_tendsto {T R : ℝ} (hR : 0 ≤ R)
    {u : ℕ → ℝ → ℝ → Torus → ℝ} {v : ℝ → ℝ → Torus → ℝ}
    (hu : ∀ n, InhomDispBound T (u n) R)
    (hmv : Measurable (fun q : ℝ × ℝ × Torus ↦ v q.1 q.2.1 q.2.2))
    (hlim : ∀ t ∈ Icc 0 T, ∀ x ξ, Tendsto (fun n ↦ u n t x ξ) atTop (𝓝 (v t x ξ))) :
    InhomDispBound T v R := by
  rw [inhomDispBound_def]
  refine ⟨hR, hmv, ?_, ?_, ?_, ?_⟩
  · intro t ht x ξ
    exact le_of_tendsto (tendsto_const_nhds.mul ((continuous_abs.tendsto _).comp (hlim t ht x ξ)))
      (Eventually.of_forall fun n ↦ ib_pt (hu n) ht x ξ)
  · intro t ht
    have h_ae : ∀ p : ℝ × Torus, ‖v t p.1 p.2‖ₑ = liminf (fun n ↦ ‖u n t p.1 p.2‖ₑ) atTop :=
      fun p ↦ (((continuous_eNorm.tendsto _).comp (hlim t ht p.1 p.2)).liminf_eq).symm
    have hm : ∀ n, Measurable (fun p : ℝ × Torus ↦ ‖u n t p.1 p.2‖ₑ) := fun n ↦
      ((ib_meas (hu n)).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).eNorm
    calc ∫⁻ p : ℝ × Torus, ‖v t p.1 p.2‖ₑ ∂(volume.prod μB)
        = ∫⁻ p : ℝ × Torus, liminf (fun n ↦ ‖u n t p.1 p.2‖ₑ) atTop ∂(volume.prod μB) :=
          lintegral_congr h_ae
      _ ≤ liminf (fun n ↦ ∫⁻ p : ℝ × Torus, ‖u n t p.1 p.2‖ₑ ∂(volume.prod μB)) atTop :=
          lintegral_liminf_le hm
      _ ≤ ENNReal.ofReal R :=
          liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ib_l1 (hu n) ht)
  · intro t ht
    have hsq : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith [ht.1])
    have hne0 : ENNReal.ofReal (Real.sqrt (1 + t)) ≠ 0 := (ENNReal.ofReal_pos.mpr hsq).ne'
    have hmv_d := measurable_dispHalfL1_of_joint hmv t
    have hmu_d : ∀ n, Measurable (fun x : ℝ ↦ dispHalfL1 (u n t x)) := fun n ↦
      measurable_dispHalfL1_of_joint (ib_meas (hu n)) t
    have h_int_u : ∀ n, ∫⁻ x : ℝ, dispHalfL1 (u n t x) ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal (R / Real.sqrt (1 + t)) ^ (2 : ℝ) := fun n ↦ by
      have hdiv : eLpNorm (fun x : ℝ ↦ dispHalfL1 (u n t x)) 2 volume ≤
          ENNReal.ofReal (R / Real.sqrt (1 + t)) := by
        rw [← ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top]
        have h3 := ib_l2 (hu n) ht; rw [← Real.sqrt_eq_rpow] at h3
        exact h3.trans_eq (by rw [← ENNReal.ofReal_mul hsq.le, mul_div_cancel₀ _ hsq.ne'])
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (hmu_d n).stronglyMeasurable.aestronglyMeasurable] at hdiv
      simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self] at hdiv
      have hpow := ENNReal.rpow_le_rpow hdiv (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
    have h_int_v : ∫⁻ x : ℝ, dispHalfL1 (v t x) ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal (R / Real.sqrt (1 + t)) ^ (2 : ℝ) :=
      (lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (dispHalfL1_le_liminf hu (hlim t ht) x)
          (by norm_num)).trans (liminf_rpow_two_le (fun n ↦ dispHalfL1 (u n t x)))).trans
        ((lintegral_liminf_le fun n ↦ (hmu_d n).pow_const (2 : ℝ)).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall h_int_u)))
    have h_l2 : eLpNorm (fun x : ℝ ↦ dispHalfL1 (v t x)) 2 volume ≤
        ENNReal.ofReal (R / Real.sqrt (1 + t)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hmv_d.stronglyMeasurable.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
      have hpow := ENNReal.rpow_le_rpow h_int_v (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      rwa [← ENNReal.rpow_mul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one] at hpow
    rw [← Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left h_l2 zero_le).trans_eq
      (by rw [← ENNReal.ofReal_mul hsq.le, mul_div_cancel₀ _ hsq.ne'])
  · intro t ht x
    have hsq : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith [ht.1])
    have hne0 : ENNReal.ofReal (Real.sqrt (1 + t)) ≠ 0 := (ENNReal.ofReal_pos.mpr hsq).ne'
    have hdiv_u : ∀ n, dispHalfL1 (u n t x) ≤ ENNReal.ofReal (R / Real.sqrt (1 + t)) := fun n ↦ by
      rw [← ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top]
      have h4 := ib_disp (hu n) ht x; rw [← Real.sqrt_eq_rpow] at h4
      exact h4.trans_eq (by rw [← ENNReal.ofReal_mul hsq.le, mul_div_cancel₀ _ hsq.ne'])
    have hle_v := (dispHalfL1_le_liminf hu (hlim t ht) x).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hdiv_u))
    rw [← Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left hle_v zero_le).trans_eq
      (by rw [← ENNReal.ofReal_mul hsq.le, mul_div_cancel₀ _ hsq.ne'])

private def picardIter (F₀ : ℝ → Torus → ℝ) : ℕ → ℝ → ℝ → Torus → ℝ
  | 0 => fun t x ξ ↦ freePhononTransport t F₀ x ξ
  | n + 1 => fun t x ξ ↦
      freePhononTransport t F₀ x ξ +
        duhamelTril (picardIter F₀ n) (picardIter F₀ n) (picardIter F₀ n) t x ξ

private lemma picardIter_zero_time (F₀ : ℝ → Torus → ℝ) (n : ℕ) (x : ℝ) (ξ : Torus) :
    picardIter F₀ n 0 x ξ = F₀ x ξ := by
  cases n <;> simp [picardIter, freePhononTransport_zero_left, duhamelTril_zero_time]

private lemma picardIter_zero_freq (F₀ : ℝ → Torus → ℝ) (n : ℕ) (t x : ℝ) :
    picardIter F₀ n t x 0 = freePhononTransport t F₀ x 0 := by
  cases n <;> simp [picardIter, duhamelTril_zero_freq]

/-- Existence of a clean jointly measurable Picard mild solution `f₀` in `InhomDispBound T f₀ R`
under the smallness condition `inhomTrilConst * Real.sqrt (1 + T) * R ^ 2 ≤ 1 / 6`. -/
theorem exists_clean_picard_solution {F₀ : ℝ → AddCircle (2 * Real.pi) → ℝ} {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R)
    (hlin : InhomDispBound T (fun t ↦ freePhononTransport t F₀) (R / 2))
    (hsmall : inhomTrilConst * Real.sqrt (1 + T) * R ^ 2 ≤ 1 / 6) :
    ∃ f₀ : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ,
      InhomDispBound T f₀ R ∧ f₀ 0 = F₀ ∧
      ∀ t ∈ Icc 0 T, ∀ x ξ,
        f₀ t x ξ = freePhononTransport t F₀ x ξ +
          ∫ s in (0 : ℝ)..t, fputCollisionOp (f₀ s (x - (t - s) * fputGroupVelocity ξ)) ξ := by
  set u := picardIter F₀
  have hbd : ∀ n, InhomDispBound T (u n) R := by
    intro n; induction n with
    | zero => exact hlin.mono (by linarith)
    | succ n ih =>
      refine (hlin.add (inhomDispBound_duhamelTril hT ih ih ih)).mono ?_
      have h1 := mul_le_mul_of_nonneg_right hsmall hR.le
      nlinarith [show inhomTrilConst * Real.sqrt (1 + T) * R * R * R =
        inhomTrilConst * Real.sqrt (1 + T) * R ^ 2 * R by ring]
  have hdiff : ∀ n, InhomDispBound T (u (n + 1) - u n) (R / 2 ^ (n + 1)) := by
    intro n; induction n with
    | zero =>
      rw [show u 1 - u 0 = duhamelTril (u 0) (u 0) (u 0) by ext t x ξ; simp [u, picardIter]]
      refine (inhomDispBound_duhamelTril hT (hbd 0) (hbd 0) (hbd 0)).mono ?_
      have h1 := mul_le_mul_of_nonneg_right hsmall hR.le
      linarith [show inhomTrilConst * Real.sqrt (1 + T) * R * R * R =
        inhomTrilConst * Real.sqrt (1 + T) * R ^ 2 * R by ring]
    | succ n ih =>
      have hsum := ((inhomDispBound_duhamelTril hT ih (hbd (n + 1)) (hbd (n + 1))).add
        (inhomDispBound_duhamelTril hT (hbd n) ih (hbd (n + 1)))).add
        (inhomDispBound_duhamelTril hT (hbd n) (hbd n) ih)
      have hrad : inhomTrilConst * Real.sqrt (1 + T) * (R / 2 ^ (n + 1)) * R * R +
          inhomTrilConst * Real.sqrt (1 + T) * R * (R / 2 ^ (n + 1)) * R +
          inhomTrilConst * Real.sqrt (1 + T) * R * R * (R / 2 ^ (n + 1)) ≤ R / 2 ^ (n + 2) := by
        have h3 := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ R / 2 ^ (n + 1))
        have hpow : (1 / 2 : ℝ) * (R / 2 ^ (n + 1)) = R / 2 ^ (n + 2) := by rw [pow_succ]; ring
        linarith [show inhomTrilConst * Real.sqrt (1 + T) * (R / 2 ^ (n + 1)) * R * R +
            inhomTrilConst * Real.sqrt (1 + T) * R * (R / 2 ^ (n + 1)) * R +
            inhomTrilConst * Real.sqrt (1 + T) * R * R * (R / 2 ^ (n + 1)) =
            3 * (inhomTrilConst * Real.sqrt (1 + T) * R ^ 2 * (R / 2 ^ (n + 1))) by ring]
      refine inhomDispBound_congr_Icc (hsum.mono hrad)
        ((ib_meas (hbd (n + 2))).sub (ib_meas (hbd (n + 1)))) fun t ht x ξ ↦ ?_
      have hsub : u (n + 2) t x ξ - u (n + 1) t x ξ =
          duhamelTril (u (n + 1)) (u (n + 1)) (u (n + 1)) t x ξ -
            duhamelTril (u n) (u n) (u n) t x ξ := by simp only [u, picardIter]; ring
      exact hsub.trans (duhamelTril_diag_sub (hbd (n + 1)) (hbd n) ht x ξ)
  have hsub_le : ∀ n m, n ≤ m → InhomDispBound T (u m - u n) (R / 2 ^ n) := by
    intro n m hnm
    have htele : InhomDispBound T (u m - u n) (R / 2 ^ n - R / 2 ^ m) := by
      induction m, hnm using Nat.le_induction with
      | base => rw [sub_self, sub_self]; exact inhomDispBound_zero T
      | succ m hnm ih =>
        have hadd := (hdiff m).add ih
        rw [show (u (m + 1) - u m) + (u m - u n) = u (m + 1) - u n by
          ext t x ξ; simp only [Pi.add_apply, Pi.sub_apply]; ring,
          show R / 2 ^ (m + 1) + (R / 2 ^ n - R / 2 ^ m) = R / 2 ^ n - R / 2 ^ (m + 1) by
            rw [pow_succ]; ring] at hadd
        exact hadd
    exact htele.mono (by linarith [show 0 ≤ R / 2 ^ m by positivity])
  let f₀ : ℝ → ℝ → Torus → ℝ := fun t x ξ ↦
    if t ∈ Icc 0 T then limUnder atTop (fun n ↦ u n t x ξ) else 0
  have hgeom : ∀ {δ w : ℝ}, 0 < δ → 0 < w →
      ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℝ, w * |z| ≤ R / 2 ^ n → |z| < δ := by
    intro δ w hδ hw
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos hδ hw) hR)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn z hz ↦ ?_⟩
    have h1 : |z| ≤ R * (1 / 2 : ℝ) ^ N / w := by
      rw [le_div_iff₀ hw, mul_comm]
      refine hz.trans ?_
      rw [show R / 2 ^ n = R * (1 / 2 : ℝ) ^ n by rw [one_div, inv_pow, div_eq_mul_inv]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hR.le
    refine h1.trans_lt ((div_lt_iff₀ hw).mpr ?_)
    calc R * (1 / 2 : ℝ) ^ N < R * (δ * w / R) := mul_lt_mul_of_pos_left hN hR
      _ = δ * w := mul_div_cancel₀ _ hR.ne'
  have hconv : ∀ t ∈ Icc 0 T, ∀ x ξ, Tendsto (fun n ↦ u n t x ξ) atTop (𝓝 (f₀ t x ξ)) := by
    intro t ht x ξ
    have hex : ∃ y : ℝ, Tendsto (fun n ↦ u n t x ξ) atTop (𝓝 y) := by
      by_cases hξ : ξ = 0
      · subst hξ; exact ⟨freePhononTransport t F₀ x 0, by
          simp only [u, picardIter_zero_freq]; exact tendsto_const_nhds⟩
      · have hw : 0 < fputDispersion ξ ^ (1 / 2 : ℝ) :=
          Real.rpow_pos_of_pos ((fputDispersion_pos_iff ξ).mpr hξ) _
        refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_)
        obtain ⟨N, hN⟩ := hgeom hδ hw
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        wlog hnm : n ≤ m generalizing m n
        · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hnm)
        rw [Real.dist_eq]; exact hN n hn _ (ib_pt (hsub_le n m hnm) ht x ξ)
    simpa only [f₀, ht, ↓reduceIte] using tendsto_nhds_limUnder hex
  have hmf₀ : Measurable (fun q : ℝ × ℝ × Torus ↦ f₀ q.1 q.2.1 q.2.2) := by
    let g : ℕ → ℝ × ℝ × Torus → ℝ := fun n q ↦ if q.1 ∈ Icc 0 T then u n q.1 q.2.1 q.2.2 else 0
    refine measurable_of_tendsto_metrizable (f := g)
      (fun n ↦ Measurable.ite (measurableSet_Icc.preimage measurable_fst) (ib_meas (hbd n))
        measurable_const) (tendsto_pi_nhds.mpr fun q ↦ ?_)
    by_cases hq : q.1 ∈ Icc 0 T
    · simpa only [g, hq, ↓reduceIte] using hconv q.1 hq q.2.1 q.2.2
    · simpa only [g, f₀, hq, ↓reduceIte] using tendsto_const_nhds
  have hf₀_bd : InhomDispBound T f₀ R := inhomDispBound_of_tendsto hR.le hbd hmf₀ hconv
  have hf₀_sub : ∀ n, InhomDispBound T (f₀ - u n) (R / 2 ^ n) := fun n ↦
    inhomDispBound_of_tendsto (by positivity) (fun k ↦ hsub_le n (n + k) (Nat.le_add_right n k))
      (hmf₀.sub (ib_meas (hbd n))) fun t ht x ξ ↦ by
        have h1 : Tendsto (fun k ↦ u (n + k) t x ξ) atTop (𝓝 (f₀ t x ξ)) := by
          simpa only [Function.comp_def, Nat.add_comm] using
            (hconv t ht x ξ).comp (tendsto_add_atTop_nat n)
        exact h1.sub tendsto_const_nhds
  have hf₀_init : f₀ 0 = F₀ := by
    ext x ξ
    exact tendsto_nhds_unique (hconv 0 ⟨le_rfl, hT⟩ x ξ)
      (by simp only [u, picardIter_zero_time]; exact tendsto_const_nhds)
  refine ⟨f₀, hf₀_bd, hf₀_init, fun t ht x ξ ↦ ?_⟩
  rw [show (∫ s in (0 : ℝ)..t, fputCollisionOp (f₀ s (x - (t - s) * fputGroupVelocity ξ)) ξ) =
      duhamelTril f₀ f₀ f₀ t x ξ by simp only [duhamelTril_def, fputCollisionTrilinear_diag]]
  by_cases hξ : ξ = 0
  · subst hξ; rw [duhamelTril_zero_freq, add_zero]
    exact tendsto_nhds_unique (hconv t ht x 0)
      (by simp only [u, picardIter_zero_freq]; exact tendsto_const_nhds)
  · have hw : 0 < fputDispersion ξ ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos ((fputDispersion_pos_iff ξ).mpr hξ) _
    have hduh_conv : Tendsto (fun n ↦ duhamelTril (u n) (u n) (u n) t x ξ) atTop
        (𝓝 (duhamelTril f₀ f₀ f₀ t x ξ)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := hgeom hδ hw
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsum := ((inhomDispBound_duhamelTril hT (hf₀_sub n) hf₀_bd hf₀_bd).add
        (inhomDispBound_duhamelTril hT (hbd n) (hf₀_sub n) hf₀_bd)).add
        (inhomDispBound_duhamelTril hT (hbd n) (hbd n) (hf₀_sub n))
      have hpt := ib_pt hsum ht x ξ
      rw [show (duhamelTril (f₀ - u n) f₀ f₀ + duhamelTril (u n) (f₀ - u n) f₀ +
            duhamelTril (u n) (u n) (f₀ - u n)) t x ξ =
          duhamelTril f₀ f₀ f₀ t x ξ - duhamelTril (u n) (u n) (u n) t x ξ from
        (duhamelTril_diag_sub hf₀_bd (hbd n) ht x ξ).symm] at hpt
      have hrad : inhomTrilConst * Real.sqrt (1 + T) * (R / 2 ^ n) * R * R +
          inhomTrilConst * Real.sqrt (1 + T) * R * (R / 2 ^ n) * R +
          inhomTrilConst * Real.sqrt (1 + T) * R * R * (R / 2 ^ n) ≤ R / 2 ^ n := by
        have hpos : 0 ≤ R / 2 ^ n := by positivity
        have h3 := mul_le_mul_of_nonneg_right hsmall hpos
        linarith [show inhomTrilConst * Real.sqrt (1 + T) * (R / 2 ^ n) * R * R +
            inhomTrilConst * Real.sqrt (1 + T) * R * (R / 2 ^ n) * R +
            inhomTrilConst * Real.sqrt (1 + T) * R * R * (R / 2 ^ n) =
            3 * (inhomTrilConst * Real.sqrt (1 + T) * R ^ 2 * (R / 2 ^ n)) by ring]
      rw [Real.dist_eq, abs_sub_comm]; exact hN n hn _ (hpt.trans hrad)
    exact tendsto_nhds_unique ((hconv t ht x ξ).comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.add hduh_conv)

end CleanPicard

/-! ### 2. Characteristic-ODE Lift from `F₀` to `F =ᵐ F₀` -/

section CharacteristicLift

private lemma measurable_intervalIntegral_zero {B : ℝ → ℝ} (hB : Measurable B) :
    Measurable (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, B r) := by
  have hm : ∀ (P : ℝ × ℝ → Prop), MeasurableSet {p : ℝ × ℝ | P p} →
      Measurable (fun s : ℝ ↦ ∫ r, ({p : ℝ × ℝ | P p}).indicator (fun p ↦ B p.2) (s, r)) :=
    fun _ hP ↦
      ((hB.comp measurable_snd).indicator hP).stronglyMeasurable.integral_prod_right'.measurable
  have hm1 : Measurable (fun s : ℝ ↦ ∫ r in Ioc (0 : ℝ) s, B r ∂volume) := by
    have hs1 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.2 ∧ p.2 ≤ p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    rw [show (fun s : ℝ ↦ ∫ r in Ioc (0 : ℝ) s, B r ∂volume) = fun s ↦
        ∫ r, ({p : ℝ × ℝ | (0 : ℝ) < p.2 ∧ p.2 ≤ p.1}).indicator (fun p ↦ B p.2) (s, r) from
      funext fun s ↦ by
        rw [← integral_indicator measurableSet_Ioc]
        exact integral_congr_ae (Eventually.of_forall fun r ↦ by
          by_cases h : (0 : ℝ) < r ∧ r ≤ s <;> simp [h])]
    exact hm _ hs1
  have hm2 : Measurable (fun s : ℝ ↦ ∫ r in Ioc s (0 : ℝ), B r ∂volume) := by
    have hs2 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ (0 : ℝ)} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    rw [show (fun s : ℝ ↦ ∫ r in Ioc s (0 : ℝ), B r ∂volume) = fun s ↦
        ∫ r, ({p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ (0 : ℝ)}).indicator (fun p ↦ B p.2) (s, r) from
      funext fun s ↦ by
        rw [← integral_indicator measurableSet_Ioc]
        exact integral_congr_ae (Eventually.of_forall fun r ↦ by
          by_cases h : s < r ∧ r ≤ (0 : ℝ) <;> simp [h])]
    exact hm _ hs2
  exact hm1.sub hm2

private lemma integral_mul_integral_pow {M : ℝ} (hM : 0 ≤ M) {B : ℝ → ℝ} (hBm : Measurable B)
    (n : ℕ) : ∀ {t : ℝ}, 0 ≤ t → (∀ s ∈ Icc 0 t, |B s| ≤ M) →
    ∫ s in (0 : ℝ)..t, B s * (∫ r in (0 : ℝ)..s, B r) ^ n =
      (∫ r in (0 : ℝ)..t, B r) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hIm : Measurable (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, B r) := measurable_intervalIntegral_zero hBm
  have hI_le : ∀ {t s : ℝ}, 0 ≤ t → (∀ τ ∈ Icc 0 t, |B τ| ≤ M) → s ∈ Icc 0 t →
      |∫ r in (0 : ℝ)..s, B r| ≤ M * t := fun {t s} _ hBbd hs ↦ by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun τ hτ ↦ ?_).trans ?_
    · rw [uIoc_of_le hs.1] at hτ; rw [Real.norm_eq_abs]; exact hBbd τ ⟨hτ.1.le, hτ.2.trans hs.2⟩
    · rw [sub_zero, abs_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_left hs.2 hM
  induction n with
  | zero => intro t _ _; simp
  | succ n ih =>
    intro t ht hBbd
    set I : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, B r
    set f : ℝ → ℝ := fun s ↦ B s * I s ^ n
    have hB_int : IntegrableOn B (Ioc 0 t) volume :=
      (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hBm.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_eq_abs]; exact hBbd s ⟨hs.1.le, hs.2⟩)
    have hf_int : IntegrableOn f (Ioc 0 t) volume :=
      (integrableOn_const (C := M * (M * t) ^ n) (hs := measure_Ioc_lt_top.ne)).mono'
        (hBm.mul (hIm.pow_const n)).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact mul_le_mul (hBbd s ⟨hs.1.le, hs.2⟩)
              (pow_le_pow_left₀ (abs_nonneg _) (hI_le ht hBbd ⟨hs.1.le, hs.2⟩) n)
              (by positivity) hM)
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ B p.1 * f p.2)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := hB_int.mul_prod hf_int
    have hT1_m : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      measurableSet_le measurable_fst measurable_snd
    have hT2_m : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hprod_eq : (∫ p : ℝ × ℝ, B p.1 * f p.2
          ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t)))) =
        I t ^ (n + 2) / ((n + 1 : ℕ) : ℝ) := by
      rw [integral_prod_mul, ← intervalIntegral.integral_of_le ht,
        ← intervalIntegral.integral_of_le ht, ih ht hBbd]; ring
    have hsplit : (∫ p : ℝ × ℝ, B p.1 * f p.2
          ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t)))) =
        (∫ p in {p : ℝ × ℝ | p.1 ≤ p.2}, B p.1 * f p.2
          ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t)))) +
        (∫ p in {p : ℝ × ℝ | p.2 < p.1}, B p.1 * f p.2
          ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t)))) := by
      have hunion : ({p : ℝ × ℝ | p.1 ≤ p.2} ∪ {p : ℝ × ℝ | p.2 < p.1}) = univ := by
        ext p; simp [le_or_gt]
      have hdisj : Disjoint {p : ℝ × ℝ | p.1 ≤ p.2} {p : ℝ × ℝ | p.2 < p.1} :=
        Set.disjoint_left.mpr fun p (h1 : p.1 ≤ p.2) (h2 : p.2 < p.1) ↦ not_lt_of_ge h1 h2
      rw [← setIntegral_univ, ← hunion,
        setIntegral_union hdisj hT2_m hprod_int.integrableOn hprod_int.integrableOn]
    have hT1_eq : (∫ p in {p : ℝ × ℝ | p.1 ≤ p.2}, B p.1 * f p.2
          ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t)))) =
        ∫ s in (0 : ℝ)..t, B s * I s ^ (n + 1) := by
      rw [← integral_indicator hT1_m, integral_prod_symm _ (hprod_int.indicator hT1_m),
        intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have h_ind : ∀ r : ℝ, ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator (fun p ↦ B p.1 * f p.2) (r, s) =
          (Iic s).indicator B r * f s := fun r ↦ by by_cases hr : r ≤ s <;> simp [hr]
      have hcap : Iic s ∩ Ioc 0 t = Ioc 0 s := by
        ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
      simp_rw [h_ind]
      rw [integral_mul_const, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, hcap,
        ← intervalIntegral.integral_of_le hs.1.le]
      dsimp only [I, f]; ring
    have hT2_eq : (∫ p in {p : ℝ × ℝ | p.2 < p.1}, B p.1 * f p.2
          ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t)))) =
        (1 / ((n + 1 : ℕ) : ℝ)) * ∫ r in (0 : ℝ)..t, B r * I r ^ (n + 1) := by
      rw [← integral_indicator hT2_m, integral_prod _ (hprod_int.indicator hT2_m),
        intervalIntegral.integral_of_le ht, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have h_ind : ∀ s : ℝ, ({p : ℝ × ℝ | p.2 < p.1}).indicator (fun p ↦ B p.1 * f p.2) (r, s) =
          B r * (Iio r).indicator f s := fun s ↦ by by_cases hs : s < r <;> simp [hs]
      have hcap : Iio r ∩ Ioc 0 t = Ioo 0 r := by
        ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hr.2⟩⟩
      simp_rw [h_ind]
      rw [integral_const_mul, integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, hcap,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr.1.le,
        ih hr.1.le (fun s hs ↦ hBbd s ⟨hs.1, hs.2.trans hr.2⟩)]
      ring
    rw [hprod_eq, hT1_eq, hT2_eq] at hsplit
    have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hmul : ((n + 2 : ℕ) : ℝ) * (∫ s in (0 : ℝ)..t, B s * I s ^ (n + 1)) = I t ^ (n + 2) := by
      have h1 := congrArg (· * ((n + 1 : ℕ) : ℝ)) hsplit
      field_simp [hpos1.ne'] at h1; rw [hcast]; linarith
    rw [eq_div_iff hpos2.ne']; simpa [mul_comm] using hmul

private lemma integral_mul_exp_integral {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) {B : ℝ → ℝ}
    (hBm : Measurable B) (hBbd : ∀ s ∈ Icc 0 t, |B s| ≤ M) :
    ∫ s in (0 : ℝ)..t, B s * Real.exp (∫ r in (0 : ℝ)..s, B r) =
      Real.exp (∫ r in (0 : ℝ)..t, B r) - 1 := by
  set I : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, B r
  have hIm : Measurable I := measurable_intervalIntegral_zero hBm
  have hI_le : ∀ s ∈ Icc 0 t, |I s| ≤ M * t := fun s hs ↦ by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun τ hτ ↦ ?_).trans ?_
    · rw [uIoc_of_le hs.1] at hτ; rw [Real.norm_eq_abs]; exact hBbd τ ⟨hτ.1.le, hτ.2.trans hs.2⟩
    · rw [sub_zero, abs_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_left hs.2 hM
  set F : ℕ → ℝ → ℝ := fun n s ↦ B s * (I s ^ n / (n.factorial : ℝ))
  set bnd : ℕ → ℝ → ℝ := fun n _ ↦ M * ((M * t) ^ n / (n.factorial : ℝ))
  have hhas : HasSum (fun n ↦ ∫ s in Ioc (0 : ℝ) t, F n s ∂volume)
      (∫ s in Ioc (0 : ℝ) t, B s * Real.exp (I s) ∂volume) := by
    refine hasSum_integral_of_dominated_convergence bnd
      (fun n ↦ (hBm.mul ((hIm.pow_const n).div_const _)).aestronglyMeasurable)
      (fun n ↦ ?_)
      (Eventually.of_forall fun _ ↦
        ((NormedSpace.expSeries_div_hasSum_exp (M * t)).mul_left M).summable)
      (integrable_const (∑' n : ℕ, M * ((M * t) ^ n / (n.factorial : ℝ))))
      (Eventually.of_forall fun s ↦ by
        rw [Real.exp_eq_exp_ℝ]
        exact (NormedSpace.expSeries_div_hasSum_exp (I s)).mul_left (B s))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    exact mul_le_mul (hBbd s ⟨hs.1.le, hs.2⟩)
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hI_le s ⟨hs.1.le, hs.2⟩) n) (by positivity))
      (by positivity) hM
  have hterm : ∀ n : ℕ, ∫ s in Ioc (0 : ℝ) t, F n s ∂volume =
      I t ^ (n + 1) / ((n + 1).factorial : ℝ) := fun n ↦ by
    rw [show (fun s ↦ F n s) =
      fun s ↦ (B s * I s ^ n) / (n.factorial : ℝ) by ext s; dsimp [F]; ring,
      integral_div, ← intervalIntegral.integral_of_le ht,
      integral_mul_integral_pow hM hBm n ht hBbd, div_div, Nat.factorial_succ]
    push_cast; ring
  have hhas_exp : HasSum (fun n ↦ I t ^ (n + 1) / ((n + 1).factorial : ℝ))
      (Real.exp (I t) - 1) := by
    have h0 := (hasSum_nat_add_iff' (f := fun k ↦ I t ^ k / (k.factorial : ℝ))
      (g := Real.exp (I t)) 1).mpr
      (by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (I t))
    simpa [Finset.sum_range_one] using h0
  rw [intervalIntegral.integral_of_le ht]; simp_rw [hterm] at hhas
  exact hhas.unique hhas_exp

private lemma fputResonantWeight_le_half_prod_sqrt (ξ₀ ξ₂ : Torus) :
    fputResonantWeight ξ₀ ξ₂ ≤
      (1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) *
        fputDispersion (fputResonantMap ξ₀ ξ₂) ^ (1 / 2 : ℝ) *
        fputDispersion ξ₂ ^ (1 / 2 : ℝ) *
        fputDispersion (fputFourthFreq ξ₀ ξ₂) ^ (1 / 2 : ℝ) := by
  rw [fputResonantWeight_def]
  set ω₀ := fputDispersion ξ₀; set ω₁ := fputDispersion (fputResonantMap ξ₀ ξ₂)
  set ω₂ := fputDispersion ξ₂; set ω₃ := fputDispersion (fputFourthFreq ξ₀ ξ₂)
  have h0 : 0 ≤ ω₀ := fputDispersion_nonneg ξ₀
  have h1 : 0 ≤ ω₁ := fputDispersion_nonneg (fputResonantMap ξ₀ ξ₂)
  have h2 : 0 ≤ ω₂ := fputDispersion_nonneg ξ₂
  have h3 : 0 ≤ ω₃ := fputDispersion_nonneg (fputFourthFreq ξ₀ ξ₂)
  have hhalf : ∀ ζ : Torus, fputDispersion ζ ≤ fputDispersion ζ ^ (1 / 2 : ℝ) := fun ζ ↦ by
    rcases eq_or_lt_of_le (fputDispersion_nonneg ζ) with hz | hp
    · rw [← hz]; simp
    · simpa using Real.rpow_le_rpow_of_exponent_ge hp (fputDispersion_le_one ζ)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rcases eq_or_lt_of_le h0 with hz0 | hp0
  · rw [← hz0]; simp
  rcases eq_or_lt_of_le h2 with hz2 | hp2
  · rw [← hz2]; simp
  have hden := two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂
  have hsq : Real.sqrt (ω₀ * ω₂) = ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow h0 h2]
  have hdiv : ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) ≤
      (1 / 2 : ℝ) * ω₀ ^ (1 / 2 : ℝ) * ω₁ * ω₂ ^ (1 / 2 : ℝ) * ω₃ := by
    refine (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < 2 * (ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ))) (hsq ▸ hden)).trans_eq ?_
    have hw0 : (ω₀ ^ (1 / 2 : ℝ)) ^ 2 = ω₀ := by
      rw [sq, ← Real.rpow_add hp0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hw2 : (ω₂ ^ (1 / 2 : ℝ)) ^ 2 = ω₂ := by
      rw [sq, ← Real.rpow_add hp2, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hp0' : ω₀ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
    have hp2' : ω₂ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp2 _).ne'
    field_simp [hp0', hp2']; rw [hw0, hw2]; ring
  have hle1 : ω₁ ≤ ω₁ ^ (1 / 2 : ℝ) := hhalf _
  have hle3 : ω₃ ≤ ω₃ ^ (1 / 2 : ℝ) := hhalf _
  have hnn0 : 0 ≤ ω₀ ^ (1 / 2 : ℝ) := Real.rpow_nonneg h0 _
  have hnn2 : 0 ≤ ω₂ ^ (1 / 2 : ℝ) := Real.rpow_nonneg h2 _
  exact hdiv.trans (by gcongr)

private def charLinIntegrand (f₀ : ℝ → ℝ → Torus → ℝ) (s x₀ : ℝ) (ξ ξ₂ : Torus) : ℝ :=
  let y := x₀ + s * fputGroupVelocity ξ
  fputResonantWeight ξ ξ₂ *
    (f₀ s y ξ₂ * f₀ s y (fputFourthFreq ξ ξ₂) -
      f₀ s y (fputResonantMap ξ ξ₂) * f₀ s y ξ₂ -
      f₀ s y (fputResonantMap ξ ξ₂) * f₀ s y (fputFourthFreq ξ ξ₂))

private def charLinRate (f₀ : ℝ → ℝ → Torus → ℝ) (s x₀ : ℝ) (ξ : Torus) : ℝ :=
  ∫ ξ₂, charLinIntegrand f₀ s x₀ ξ ξ₂ ∂μB

private lemma abs_charLinIntegrand_le {T R : ℝ} {f₀ : ℝ → ℝ → Torus → ℝ}
    (hf₀ : InhomDispBound T f₀ R) {s : ℝ} (hs : s ∈ Icc 0 T) (x₀ : ℝ) (ξ ξ₂ : Torus) :
    |charLinIntegrand f₀ s x₀ ξ ξ₂| ≤ (3 / 2 : ℝ) * R ^ 2 := by
  set y := x₀ + s * fputGroupVelocity ξ
  set ξ₁ := fputResonantMap ξ ξ₂; set ξ₃ := fputFourthFreq ξ ξ₂
  have hW := fputResonantWeight_le_half_prod_sqrt ξ ξ₂
  have hWnn := fputResonantWeight_nonneg ξ ξ₂; have hR := ib_nonneg hf₀
  have hpt := ib_pt hf₀ hs y
  have hw0 : ∀ ζ : Torus, 0 ≤ fputDispersion ζ ^ (1 / 2 : ℝ) := fun ζ ↦
    Real.rpow_nonneg (fputDispersion_nonneg ζ) _
  have hw1 : ∀ ζ : Torus, fputDispersion ζ ^ (1 / 2 : ℝ) ≤ 1 := fun ζ ↦
    Real.rpow_le_one (fputDispersion_nonneg ζ) (fputDispersion_le_one ζ) (by norm_num)
  have hbd2 : ∀ a b c d : Torus,
      ((1 / 2 : ℝ) * fputDispersion a ^ (1 / 2 : ℝ) * fputDispersion b ^ (1 / 2 : ℝ) *
        fputDispersion c ^ (1 / 2 : ℝ) * fputDispersion d ^ (1 / 2 : ℝ)) *
        (|f₀ s y c| * |f₀ s y d|) ≤ (1 / 2 : ℝ) * R ^ 2 := fun a b c d ↦ by
    have h_ab : fputDispersion a ^ (1 / 2 : ℝ) * fputDispersion b ^ (1 / 2 : ℝ) ≤ 1 :=
      (mul_le_mul (hw1 a) (hw1 b) (hw0 b) zero_le_one).trans_eq (mul_one 1)
    have h_cd : (fputDispersion c ^ (1 / 2 : ℝ) * |f₀ s y c|) *
        (fputDispersion d ^ (1 / 2 : ℝ) * |f₀ s y d|) ≤ R ^ 2 :=
      (mul_le_mul (hpt c) (hpt d) (mul_nonneg (hw0 d) (abs_nonneg _)) hR).trans_eq (sq R).symm
    calc _ = (1 / 2 : ℝ) * ((fputDispersion a ^ (1 / 2 : ℝ) * fputDispersion b ^ (1 / 2 : ℝ)) *
            ((fputDispersion c ^ (1 / 2 : ℝ) * |f₀ s y c|) *
              (fputDispersion d ^ (1 / 2 : ℝ) * |f₀ s y d|))) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 * R ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h_ab h_cd
              (mul_nonneg (mul_nonneg (hw0 c) (abs_nonneg _)) (mul_nonneg (hw0 d) (abs_nonneg _)))
              zero_le_one) (by positivity)
      _ = (1 / 2 : ℝ) * R ^ 2 := by ring
  have ht1 : fputResonantWeight ξ ξ₂ * |f₀ s y ξ₂ * f₀ s y ξ₃| ≤ (1 / 2 : ℝ) * R ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hW (by positivity)).trans (hbd2 ξ ξ₁ ξ₂ ξ₃)
  have ht2 : fputResonantWeight ξ ξ₂ * |f₀ s y ξ₁ * f₀ s y ξ₂| ≤ (1 / 2 : ℝ) * R ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hW (by positivity)).trans
      (by convert hbd2 ξ ξ₃ ξ₁ ξ₂ using 1; ring)
  have ht3 : fputResonantWeight ξ ξ₂ * |f₀ s y ξ₁ * f₀ s y ξ₃| ≤ (1 / 2 : ℝ) * R ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hW (by positivity)).trans
      (by convert hbd2 ξ ξ₂ ξ₁ ξ₃ using 1; ring)
  dsimp only [charLinIntegrand]; rw [abs_mul, abs_of_nonneg hWnn]
  have habs : |f₀ s y ξ₂ * f₀ s y ξ₃ - f₀ s y ξ₁ * f₀ s y ξ₂ - f₀ s y ξ₁ * f₀ s y ξ₃| ≤
      |f₀ s y ξ₂ * f₀ s y ξ₃| + |f₀ s y ξ₁ * f₀ s y ξ₂| + |f₀ s y ξ₁ * f₀ s y ξ₃| := by
    linarith [abs_sub (f₀ s y ξ₂ * f₀ s y ξ₃ - f₀ s y ξ₁ * f₀ s y ξ₂) (f₀ s y ξ₁ * f₀ s y ξ₃),
      abs_sub (f₀ s y ξ₂ * f₀ s y ξ₃) (f₀ s y ξ₁ * f₀ s y ξ₂)]
  linarith [mul_le_mul_of_nonneg_left habs hWnn]

private lemma measurable_charLinRate_time {f₀ : ℝ → ℝ → Torus → ℝ}
    (hf₀ : Measurable (fun q : ℝ × ℝ × Torus ↦ f₀ q.1 q.2.1 q.2.2)) (x₀ : ℝ) (ξ : Torus) :
    Measurable (fun s : ℝ ↦ charLinRate f₀ s x₀ ξ) := by
  have hm_y : Measurable (fun p : ℝ × Torus ↦ x₀ + p.1 * fputGroupVelocity ξ) := by fun_prop
  have hm_1 : Measurable (fun p : ℝ × Torus ↦ fputResonantMap ξ p.2) :=
    (measurable_fputResonantMap_fst ξ).comp measurable_snd
  have hm_3 : Measurable (fun p : ℝ × Torus ↦ fputFourthFreq ξ p.2) :=
    measurable_uncurry_fputFourthFreq.comp
      ((measurable_const : Measurable fun _ : ℝ × Torus ↦ ξ).prodMk measurable_snd)
  have hm_W : Measurable (fun p : ℝ × Torus ↦ fputResonantWeight ξ p.2) :=
    (measurable_fputResonantWeight_fst ξ).comp measurable_snd
  have hf1 := hf₀.comp (measurable_fst.prodMk (hm_y.prodMk hm_1))
  have hf2 := hf₀.comp (measurable_fst.prodMk (hm_y.prodMk measurable_snd))
  have hf3 := hf₀.comp (measurable_fst.prodMk (hm_y.prodMk hm_3))
  have hm : Measurable (fun p : ℝ × Torus ↦ charLinIntegrand f₀ p.1 x₀ ξ p.2) := by
    dsimp only [charLinIntegrand]; fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma abs_charLinRate_le {T R : ℝ} {f₀ : ℝ → ℝ → Torus → ℝ}
    (hf₀ : InhomDispBound T f₀ R) {s : ℝ} (hs : s ∈ Icc 0 T) (x₀ : ℝ) (ξ : Torus) :
    |charLinRate f₀ s x₀ ξ| ≤ 3 * Real.pi * R ^ 2 := by
  dsimp only [charLinRate]; rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := (3 / 2 : ℝ) * R ^ 2)
    (Eventually.of_forall fun ξ₂ ↦ by
      rw [Real.norm_eq_abs]; exact abs_charLinIntegrand_le hf₀ hs x₀ ξ ξ₂)).trans_eq ?_
  rw [Measure.real, brillouinMeasure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]; ring

private lemma measurable_fputCollisionOp_char {u : ℝ → ℝ → Torus → ℝ}
    (hu : Measurable (fun q : ℝ × ℝ × Torus ↦ u q.1 q.2.1 q.2.2)) (t x : ℝ) (ξ : Torus) :
    Measurable (fun s : ℝ ↦ fputCollisionOp (u s (x - (t - s) * fputGroupVelocity ξ)) ξ) := by
  have hm_y : Measurable (fun r : ℝ × Torus ↦ x - (t - r.1) * fputGroupVelocity ξ) := by fun_prop
  have hm_1 : Measurable (fun r : ℝ × Torus ↦ fputResonantMap ξ r.2) :=
    (measurable_fputResonantMap_fst ξ).comp measurable_snd
  have hm_3 : Measurable (fun r : ℝ × Torus ↦ fputFourthFreq ξ r.2) :=
    measurable_uncurry_fputFourthFreq.comp
      ((measurable_const : Measurable fun _ : ℝ × Torus ↦ ξ).prodMk measurable_snd)
  have hm_W : Measurable (fun r : ℝ × Torus ↦ fputResonantWeight ξ r.2) :=
    (measurable_fputResonantWeight_fst ξ).comp measurable_snd
  have hu0 := hu.comp (measurable_fst.prodMk
    (hm_y.prodMk (measurable_const : Measurable fun _ : ℝ × Torus ↦ ξ)))
  have hu1 := hu.comp (measurable_fst.prodMk (hm_y.prodMk hm_1))
  have hu2 := hu.comp (measurable_fst.prodMk (hm_y.prodMk measurable_snd))
  have hu3 := hu.comp (measurable_fst.prodMk (hm_y.prodMk hm_3))
  have hm_int : Measurable (fun r : ℝ × Torus ↦
      fputCollisionIntegrand (u r.1 (x - (t - r.1) * fputGroupVelocity ξ)) ξ r.2) := by
    rw [show (fun r : ℝ × Torus ↦
        fputCollisionIntegrand (u r.1 (x - (t - r.1) * fputGroupVelocity ξ)) ξ r.2) =
        fun r ↦ fputResonantWeight ξ r.2 *
          (u r.1 (x - (t - r.1) * fputGroupVelocity ξ) (fputResonantMap ξ r.2) *
              u r.1 (x - (t - r.1) * fputGroupVelocity ξ) r.2 *
              u r.1 (x - (t - r.1) * fputGroupVelocity ξ) (fputFourthFreq ξ r.2) +
            u r.1 (x - (t - r.1) * fputGroupVelocity ξ) ξ *
              u r.1 (x - (t - r.1) * fputGroupVelocity ξ) r.2 *
              u r.1 (x - (t - r.1) * fputGroupVelocity ξ) (fputFourthFreq ξ r.2) -
            u r.1 (x - (t - r.1) * fputGroupVelocity ξ) ξ *
              u r.1 (x - (t - r.1) * fputGroupVelocity ξ) (fputResonantMap ξ r.2) *
              u r.1 (x - (t - r.1) * fputGroupVelocity ξ) r.2 -
            u r.1 (x - (t - r.1) * fputGroupVelocity ξ) ξ *
              u r.1 (x - (t - r.1) * fputGroupVelocity ξ) (fputResonantMap ξ r.2) *
              u r.1 (x - (t - r.1) * fputGroupVelocity ξ) (fputFourthFreq ξ r.2)) from
      funext fun r ↦ by rw [fputCollisionIntegrand_def, fputResonantWeight_def]]
    fun_prop
  exact (show (fun s ↦ fputCollisionOp (u s (x - (t - s) * fputGroupVelocity ξ)) ξ) =
      fun s ↦ ∫ ξ₂, fputCollisionIntegrand (u s (x - (t - s) * fputGroupVelocity ξ)) ξ ξ₂ ∂μB from
    funext fun _ ↦ fputCollisionOp_def _ _) ▸
    hm_int.stronglyMeasurable.integral_prod_right'.measurable

/-- Pointwise upper bound `|fputCollisionTrilinearIntegrand u v w ξ₀ ξ₂| ≤ 2 * A * B * C` under
$\omega^{1/2}$-weighted $L^\infty$ bounds on `u`, `v`, and `w`. -/
theorem abs_fputCollisionTrilinearIntegrand_le_two {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {u v w : AddCircle (2 * Real.pi) → ℝ}
    (hu : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ| ≤ A)
    (hv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |v ξ| ≤ B)
    (hw : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |w ξ| ≤ C)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    |fputCollisionTrilinearIntegrand u v w ξ₀ ξ₂| ≤ 2 * A * B * C := by
  set ξ₁ := fputResonantMap ξ₀ ξ₂; set ξ₃ := fputFourthFreq ξ₀ ξ₂
  have hW := fputResonantWeight_le_half_prod_sqrt ξ₀ ξ₂
  have hWnn := fputResonantWeight_nonneg ξ₀ ξ₂
  have h0 : ∀ ζ : Torus, 0 ≤ fputDispersion ζ ^ (1 / 2 : ℝ) := fun ζ ↦
    Real.rpow_nonneg (fputDispersion_nonneg ζ) _
  have h1 : ∀ ζ : Torus, fputDispersion ζ ^ (1 / 2 : ℝ) ≤ 1 := fun ζ ↦
    Real.rpow_le_one (fputDispersion_nonneg ζ) (fputDispersion_le_one ζ) (by norm_num)
  have hterm : ∀ d a b c : Torus,
      fputDispersion d ^ (1 / 2 : ℝ) * (fputDispersion a ^ (1 / 2 : ℝ) * |u a|) *
        (fputDispersion b ^ (1 / 2 : ℝ) * |v b|) *
        (fputDispersion c ^ (1 / 2 : ℝ) * |w c|) ≤ A * B * C := fun d a b c ↦ by
    have hda : fputDispersion d ^ (1 / 2 : ℝ) * (fputDispersion a ^ (1 / 2 : ℝ) * |u a|) ≤ A :=
      (mul_le_mul (h1 d) (hu a) (mul_nonneg (h0 a) (abs_nonneg _)) zero_le_one).trans_eq (one_mul A)
    have hdab := mul_le_mul hda (hv b) (mul_nonneg (h0 b) (abs_nonneg _)) hA
    exact mul_le_mul hdab (hw c) (mul_nonneg (h0 c) (abs_nonneg _)) (mul_nonneg hA hB)
  have hbd : ∀ d a b c : Torus,
      ((1 / 2 : ℝ) * fputDispersion d ^ (1 / 2 : ℝ) * fputDispersion a ^ (1 / 2 : ℝ) *
        fputDispersion b ^ (1 / 2 : ℝ) * fputDispersion c ^ (1 / 2 : ℝ)) *
        (|u a| * |v b| * |w c|) ≤ (1 / 2 : ℝ) * A * B * C := fun d a b c ↦ by
    calc _ = (1 / 2 : ℝ) * (fputDispersion d ^ (1 / 2 : ℝ) *
            (fputDispersion a ^ (1 / 2 : ℝ) * |u a|) *
            (fputDispersion b ^ (1 / 2 : ℝ) * |v b|) *
            (fputDispersion c ^ (1 / 2 : ℝ) * |w c|)) := by ring
      _ ≤ (1 / 2 : ℝ) * (A * B * C) := mul_le_mul_of_nonneg_left (hterm d a b c) (by positivity)
      _ = (1 / 2 : ℝ) * A * B * C := by ring
  have ht1 : fputResonantWeight ξ₀ ξ₂ * (|u ξ₁| * |v ξ₂| * |w ξ₃|) ≤ (1 / 2 : ℝ) * A * B * C :=
    (mul_le_mul_of_nonneg_right hW (by positivity)).trans (hbd ξ₀ ξ₁ ξ₂ ξ₃)
  have ht2 : fputResonantWeight ξ₀ ξ₂ * (|u ξ₀| * |v ξ₂| * |w ξ₃|) ≤ (1 / 2 : ℝ) * A * B * C :=
    (mul_le_mul_of_nonneg_right hW (by positivity)).trans
      (by convert hbd ξ₁ ξ₀ ξ₂ ξ₃ using 1; ring)
  have ht3 : fputResonantWeight ξ₀ ξ₂ * (|u ξ₀| * |v ξ₁| * |w ξ₂|) ≤ (1 / 2 : ℝ) * A * B * C :=
    (mul_le_mul_of_nonneg_right hW (by positivity)).trans
      (by convert hbd ξ₃ ξ₀ ξ₁ ξ₂ using 1; ring)
  have ht4 : fputResonantWeight ξ₀ ξ₂ * (|u ξ₀| * |v ξ₁| * |w ξ₃|) ≤ (1 / 2 : ℝ) * A * B * C :=
    (mul_le_mul_of_nonneg_right hW (by positivity)).trans
      (by convert hbd ξ₂ ξ₀ ξ₁ ξ₃ using 1; ring)
  rw [fputCollisionTrilinearIntegrand_def]; dsimp only
  rw [← fputResonantWeight_def, abs_mul, abs_of_nonneg hWnn]
  have habs : |u ξ₁ * v ξ₂ * w ξ₃ + u ξ₀ * v ξ₂ * w ξ₃ - u ξ₀ * v ξ₁ * w ξ₂ -
      u ξ₀ * v ξ₁ * w ξ₃| ≤ |u ξ₁| * |v ξ₂| * |w ξ₃| + |u ξ₀| * |v ξ₂| * |w ξ₃| +
      |u ξ₀| * |v ξ₁| * |w ξ₂| + |u ξ₀| * |v ξ₁| * |w ξ₃| := by
    have hm : ∀ a b c : ℝ, |a * b * c| = |a| * |b| * |c| := fun a b c ↦ by simp [abs_mul]
    linarith [abs_sub (u ξ₁ * v ξ₂ * w ξ₃ + u ξ₀ * v ξ₂ * w ξ₃ - u ξ₀ * v ξ₁ * w ξ₂)
        (u ξ₀ * v ξ₁ * w ξ₃),
      abs_sub (u ξ₁ * v ξ₂ * w ξ₃ + u ξ₀ * v ξ₂ * w ξ₃) (u ξ₀ * v ξ₁ * w ξ₂),
      abs_add_le (u ξ₁ * v ξ₂ * w ξ₃) (u ξ₀ * v ξ₂ * w ξ₃),
      hm (u ξ₁) (v ξ₂) (w ξ₃), hm (u ξ₀) (v ξ₂) (w ξ₃),
      hm (u ξ₀) (v ξ₁) (w ξ₂), hm (u ξ₀) (v ξ₁) (w ξ₃)]
  linarith [mul_le_mul_of_nonneg_left habs hWnn]

/-- Integrability on `(0, t]` of the collision operator evaluated along characteristics for any
jointly measurable function uniformly bounded in $\omega^{-1/2} L^\infty$. -/
theorem integrableOn_fputCollisionOp_char {M t : ℝ} (hM : 0 ≤ M)
    {u : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hu : Measurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ u q.1 q.2.1 q.2.2))
    (hub : ∀ s ∈ Ioc 0 t, ∀ y ζ, fputDispersion ζ ^ (1 / 2 : ℝ) * |u s y ζ| ≤ M)
    (x : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    IntegrableOn (fun s ↦ fputCollisionOp (u s (x - (t - s) * fputGroupVelocity ξ)) ξ)
      (Ioc 0 t) volume := by
  refine (integrableOn_const (C := 4 * Real.pi * M ^ 3) (hs := measure_Ioc_lt_top.ne)).mono'
    (measurable_fputCollisionOp_char hu t x ξ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [fputCollisionOp_def]
  refine (norm_integral_le_of_norm_le_const (C := 2 * M * M * M)
    (Eventually.of_forall fun ξ₂ ↦ ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, ← fputCollisionTrilinearIntegrand_diag]
    exact abs_fputCollisionTrilinearIntegrand_le_two hM hM (hub s hs _) (hub s hs _)
      (hub s hs _) ξ ξ₂
  · rw [Measure.real, brillouinMeasure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]; ring

private lemma fputGroupVelocity_ne_of_ne {ξ ζ : Torus} (hξ : ξ ≠ 0) (hζ : ζ ≠ 0) (hne : ξ ≠ ζ) :
    fputGroupVelocity ξ ≠ fputGroupVelocity ζ := by
  rw [fputGroupVelocity_of_ne_zero hξ, fputGroupVelocity_of_ne_zero hζ]
  intro heq
  have hcos : Real.cos (toIcoTwoPi ξ / 2) = Real.cos (toIcoTwoPi ζ / 2) := by linarith
  have hhalf := Real.strictAntiOn_cos.injOn
    ⟨by linarith [toIcoTwoPi_nonneg ξ], by linarith [toIcoTwoPi_lt_two_pi ξ]⟩
    ⟨by linarith [toIcoTwoPi_nonneg ζ], by linarith [toIcoTwoPi_lt_two_pi ζ]⟩ hcos
  exact hne (by rw [← coe_toIcoTwoPi ξ, ← coe_toIcoTwoPi ζ, show toIcoTwoPi ξ = toIcoTwoPi ζ by
    linarith])

private lemma ae_slice_not_mem_along_char {N₀ : Set (ℝ × Torus)} (hN₀m : MeasurableSet N₀)
    (hN₀ : (volume.prod μB) N₀ = 0) (x₀ : ℝ) {ξ : Torus} (hξ : ξ ≠ 0) :
    ∀ᵐ s : ℝ ∂volume, ∀ᵐ ζ : Torus ∂μB,
      (x₀ + s * (fputGroupVelocity ξ - fputGroupVelocity ζ), ζ) ∉ N₀ := by
  set B : Set (ℝ × Torus) :=
    {p | (x₀ + p.1 * (fputGroupVelocity ξ - fputGroupVelocity p.2), p.2) ∈ N₀}
  have hBm : MeasurableSet B := hN₀m.preimage
    ((measurable_const.add (measurable_fst.mul
      (measurable_const.sub (measurable_fputGroupVelocity.comp measurable_snd)))).prodMk
      measurable_snd)
  have hN₀_sec : ∀ᵐ ζ : Torus ∂μB, volume {z : ℝ | (z, ζ) ∈ N₀} = 0 := by
    have h0 : ∫⁻ ζ : Torus, ∫⁻ z : ℝ, N₀.indicator 1 (z, ζ) ∂volume ∂μB = 0 := by
      rw [← lintegral_prod_symm (fun p : ℝ × Torus ↦ N₀.indicator 1 p)
        (measurable_const.indicator hN₀m).aemeasurable, lintegral_indicator_one hN₀m, hN₀]
    refine ((lintegral_eq_zero_iff
      ((measurable_const.indicator hN₀m).lintegral_prod_left')).mp h0).mono fun ζ hζ ↦ ?_
    have hsm : MeasurableSet {z : ℝ | (z, ζ) ∈ N₀} :=
      hN₀m.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator_one hsm]
    exact (lintegral_congr fun z ↦ by by_cases h : (z, ζ) ∈ N₀ <;> simp [h]).trans hζ
  have hB0 : (volume.prod μB) B = 0 := by
    rw [← lintegral_indicator_one hBm,
      lintegral_prod_symm (fun p : ℝ × Torus ↦ B.indicator 1 p)
        (measurable_const.indicator hBm).aemeasurable]
    refine (lintegral_eq_zero_iff ((measurable_const.indicator hBm).lintegral_prod_left')).mpr ?_
    have hne : ∀ᵐ ζ : Torus ∂μB, ξ ≠ ζ :=
      ae_iff.mpr (by simpa [ne_comm] using brillouinMeasure_singleton ξ)
    filter_upwards [hN₀_sec, ae_ne_zero_brillouinMeasure, hne] with ζ hζ0 hζ_ne hξζ
    have hv : fputGroupVelocity ξ - fputGroupVelocity ζ ≠ 0 :=
      sub_ne_zero.mpr (fputGroupVelocity_ne_of_ne hξ hζ_ne hξζ)
    have hsec_eq : {s : ℝ | (s, ζ) ∈ B} =
        (fun s ↦ s * (fputGroupVelocity ξ - fputGroupVelocity ζ)) ⁻¹'
          ((fun u ↦ x₀ + u) ⁻¹' {z : ℝ | (z, ζ) ∈ N₀}) := by ext s; simp [B]
    have hvol0 : volume {s : ℝ | (s, ζ) ∈ B} = 0 := by
      rw [hsec_eq, Real.volume_preimage_mul_right hv, measure_preimage_add, hζ0, mul_zero]
    have hsm : MeasurableSet {s : ℝ | (s, ζ) ∈ B} :=
      hBm.preimage (measurable_id.prodMk measurable_const)
    exact (lintegral_congr fun s ↦ by by_cases h : (s, ζ) ∈ B <;> simp [h]).trans
      ((lintegral_indicator_one hsm).trans hvol0)
  have hB_ae : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB), p ∉ B :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hB0)
  exact Measure.ae_ae_of_ae_prod hB_ae

private lemma inhomogeneousSolutionENorm_congr_ae {f₁ f₂ : ℝ → ℝ → Torus → ℝ} {t : ℝ}
    (h : Function.uncurry (f₁ t) =ᵐ[volume.prod μB] Function.uncurry (f₂ t)) :
    inhomogeneousSolutionENorm f₁ t = inhomogeneousSolutionENorm f₂ t := by
  rw [inhomogeneousSolutionENorm_def, inhomogeneousSolutionENorm_def]
  have h1 : (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * f₁ t p.1 p.2)
      =ᵐ[volume.prod μB] fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * f₂ t p.1 p.2 :=
    h.mono fun p hp ↦ congrArg (fputDispersion p.2 ^ (1 / 2 : ℝ) * ·) hp
  have h3 : (fun x : ℝ ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * f₁ t x ξ) 1 μB)
      =ᵐ[volume] fun x : ℝ ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * f₂ t x ξ) 1 μB :=
    (Measure.ae_ae_of_ae_prod h).mono fun _ hx ↦
      eLpNorm_congr_ae (p := 1)
        (hx.mono fun ξ hξ ↦ congrArg (fputDispersion ξ ^ (1 / 2 : ℝ) * ·) hξ)
  rw [eLpNorm_congr_ae h1, eLpNorm_congr_ae h, eLpNorm_congr_ae h3]

/-- Characteristic-ODE lift of a clean measurable Picard solution `f₀` with data `F₀ =ᵐ F` to an
exact inhomogeneous kinetic FPUT mild solution `f` for the raw initial datum `F`. -/
theorem lift_clean_solution {F F₀ : ℝ → AddCircle (2 * Real.pi) → ℝ}
    {f₀ : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ} {T R : ℝ}
    (hF₀_ae : Function.uncurry F₀ =ᵐ[volume.prod brillouinMeasure] Function.uncurry F)
    (hf₀_bd : InhomDispBound T f₀ R) (hf₀_init : f₀ 0 = F₀)
    (hf₀_duh : ∀ t ∈ Icc 0 T, ∀ x ξ, f₀ t x ξ = freePhononTransport t F₀ x ξ +
      ∫ s in (0 : ℝ)..t, fputCollisionOp (f₀ s (x - (t - s) * fputGroupVelocity ξ)) ξ) :
    ∃ f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ,
      IsInhomogeneousFputSolutionOn F f T ∧
      ∀ t ∈ Icc 0 T, inhomogeneousSolutionENorm f t ≤ ENNReal.ofReal (3 * R) := by
  have hnull : (volume.prod μB) {p : ℝ × Torus | F p.1 p.2 ≠ F₀ p.1 p.2} = 0 :=
    ae_iff.mp (hF₀_ae.mono fun _ hp ↦ hp.symm)
  obtain ⟨N₀, hN₀_sub, hN₀_m, hN₀_0⟩ := exists_measurable_superset_of_null hnull
  let f : ℝ → ℝ → Torus → ℝ := fun t x ξ ↦
    f₀ t x ξ + (F (x - t * fputGroupVelocity ξ) ξ - F₀ (x - t * fputGroupVelocity ξ) ξ) *
      Real.exp (∫ r in (0 : ℝ)..t, charLinRate f₀ r (x - t * fputGroupVelocity ξ) ξ)
  have hf_slice_ae : ∀ t : ℝ,
      Function.uncurry (f t) =ᵐ[volume.prod μB] Function.uncurry (f₀ t) := by
    intro t
    have hpre : (volume.prod μB)
        {p : ℝ × Torus | (p.1 - t * fputGroupVelocity p.2, p.2) ∈ N₀} = 0 :=
      ((measurePreserving_transportShear t).measure_preimage hN₀_m.nullMeasurableSet).trans hN₀_0
    have hae : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB), (p.1 - t * fputGroupVelocity p.2, p.2) ∉ N₀ :=
      ae_iff.mpr (by simpa only [not_not] using hpre)
    refine hae.mono fun p hp ↦ ?_
    have heq : F (p.1 - t * fputGroupVelocity p.2) p.2 = F₀ (p.1 - t * fputGroupVelocity p.2) p.2 :=
      by_contra fun hne ↦ hp (hN₀_sub hne)
    change f₀ t p.1 p.2 + (F (p.1 - t * fputGroupVelocity p.2) p.2 -
      F₀ (p.1 - t * fputGroupVelocity p.2) p.2) * _ = f₀ t p.1 p.2
    rw [heq, sub_self, zero_mul, add_zero]
  have hf_joint_ae : (fun q : ℝ × ℝ × Torus ↦ f q.1 q.2.1 q.2.2)
      =ᵐ[(volume.restrict (Icc 0 T)).prod (volume.prod μB)]
      fun q : ℝ × ℝ × Torus ↦ f₀ q.1 q.2.1 q.2.2 := by
    set S₀ : Set (ℝ × ℝ × Torus) := {q | (q.2.1 - q.1 * fputGroupVelocity q.2.2, q.2.2) ∈ N₀}
    have hS₀_m : MeasurableSet S₀ := hN₀_m.preimage
      (((measurable_fst.comp measurable_snd).sub
        (measurable_fst.mul (measurable_fputGroupVelocity.comp
          (measurable_snd.comp measurable_snd)))).prodMk (measurable_snd.comp measurable_snd))
    have hS₀_0 : ((volume.restrict (Icc 0 T)).prod (volume.prod μB)) S₀ = 0 := by
      rw [← lintegral_indicator_one hS₀_m,
        lintegral_prod (fun q : ℝ × ℝ × Torus ↦ S₀.indicator 1 q)
          (measurable_const.indicator hS₀_m).aemeasurable]
      refine (lintegral_eq_zero_iff
        ((measurable_const.indicator hS₀_m).lintegral_prod_right')).mpr
        (Eventually.of_forall fun t ↦ ?_)
      have hsm : MeasurableSet {p : ℝ × Torus | (t, p) ∈ S₀} :=
        hS₀_m.preimage (measurable_const.prodMk measurable_id)
      have hpre : (volume.prod μB) {p : ℝ × Torus | (t, p) ∈ S₀} = 0 :=
        ((measurePreserving_transportShear t).measure_preimage hN₀_m.nullMeasurableSet).trans hN₀_0
      exact (lintegral_congr fun p ↦ by by_cases h : (t, p) ∈ S₀ <;> simp [h]).trans
        ((lintegral_indicator_one hsm).trans hpre)
    have hS₀_ae : ∀ᵐ q : ℝ × ℝ × Torus ∂((volume.restrict (Icc 0 T)).prod (volume.prod μB)),
        q ∉ S₀ := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hS₀_0)
    refine hS₀_ae.mono fun q hq ↦ ?_
    have heq : F (q.2.1 - q.1 * fputGroupVelocity q.2.2) q.2.2 =
        F₀ (q.2.1 - q.1 * fputGroupVelocity q.2.2) q.2.2 := by_contra fun hne ↦ hq (hN₀_sub hne)
    change f₀ q.1 q.2.1 q.2.2 + (F (q.2.1 - q.1 * fputGroupVelocity q.2.2) q.2.2 -
      F₀ (q.2.1 - q.1 * fputGroupVelocity q.2.2) q.2.2) * _ = f₀ q.1 q.2.1 q.2.2
    rw [heq, sub_self, zero_mul, add_zero]
  have hf_duh : ∀ t ∈ Icc 0 T, ∀ x ξ, f t x ξ = freePhononTransport t F x ξ +
      ∫ s in (0 : ℝ)..t, fputCollisionOp (f s (x - (t - s) * fputGroupVelocity ξ)) ξ := by
    intro t ht x ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hrate0 : ∀ r, charLinRate f₀ r x 0 = 0 := fun r ↦ by
        simp [charLinRate, charLinIntegrand, fputResonantWeight_def, fputDispersion_zero]
      have hcol0 : ∀ g : Torus → ℝ, fputCollisionOp g 0 = 0 := fun g ↦ by
        rw [fputCollisionOp_def]; simp [fputCollisionIntegrand_def, fputDispersion_zero]
      have hf₀_0 := hf₀_duh t ht x 0
      simp [f, freePhononTransport_def, fputGroupVelocity_zero, hrate0, hcol0] at hf₀_0 ⊢
      linarith
    · set x₀ := x - t * fputGroupVelocity ξ
      set B : ℝ → ℝ := fun s ↦ charLinRate f₀ s x₀ ξ
      have hBm : Measurable B := measurable_charLinRate_time (ib_meas hf₀_bd) x₀ ξ
      have hBbd : ∀ s ∈ Icc 0 t, |B s| ≤ 3 * Real.pi * R ^ 2 := fun s hs ↦
        abs_charLinRate_le hf₀_bd ⟨hs.1, hs.2.trans ht.2⟩ x₀ ξ
      have hy_shift : ∀ s : ℝ, x - (t - s) * fputGroupVelocity ξ = x₀ + s * fputGroupVelocity ξ :=
        fun s ↦ by dsimp only [x₀]; ring
      have hcol_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
          fputCollisionOp (f s (x - (t - s) * fputGroupVelocity ξ)) ξ =
            fputCollisionOp (f₀ s (x - (t - s) * fputGroupVelocity ξ)) ξ +
              (F x₀ ξ - F₀ x₀ ξ) * (B s * Real.exp (∫ r in (0 : ℝ)..s, B r)) := by
        filter_upwards [ae_restrict_of_ae (ae_slice_not_mem_along_char hN₀_m hN₀_0 x₀ hξ),
          ae_restrict_mem measurableSet_Ioc] with s hs_ζ hs_Ioc
        set y := x - (t - s) * fputGroupVelocity ξ
        have hy_eq : y = x₀ + s * fputGroupVelocity ξ := hy_shift s
        have hy_back : y - s * fputGroupVelocity ξ = x₀ := by rw [hy_eq]; ring
        have hfs_ae : f s y =ᵐ[μB] f₀ s y := hs_ζ.mono fun ζ hζ ↦ by
          have hyz : y - s * fputGroupVelocity ζ =
              x₀ + s * (fputGroupVelocity ξ - fputGroupVelocity ζ) := by rw [hy_eq]; ring
          have heq : F (y - s * fputGroupVelocity ζ) ζ = F₀ (y - s * fputGroupVelocity ζ) ζ :=
            by_contra fun hne ↦ hζ (hyz ▸ hN₀_sub hne)
          simp [f, heq]
        have h1_ae := (quasiMeasurePreserving_fputResonantMap_fst hξ).ae_eq_comp hfs_ae
        have h3_ae := (quasiMeasurePreserving_fputFourthFreq_fst hξ).ae_eq_comp hfs_ae
        have hΔ : f s y ξ - f₀ s y ξ = (F x₀ ξ - F₀ x₀ ξ) * Real.exp (∫ r in (0 : ℝ)..s, B r) := by
          simp only [f, hy_back, B]; ring
        have hint_ae : fputCollisionIntegrand (f s y) ξ =ᵐ[μB] fun ξ₂ ↦
            fputCollisionIntegrand (f₀ s y) ξ ξ₂ +
              (f s y ξ - f₀ s y ξ) * charLinIntegrand f₀ s x₀ ξ ξ₂ := by
          filter_upwards [hfs_ae, h1_ae, h3_ae] with ξ₂ h2 h1 h3
          change f s y ξ₂ = f₀ s y ξ₂ at h2
          change f s y (fputResonantMap ξ ξ₂) = f₀ s y (fputResonantMap ξ ξ₂) at h1
          change f s y (fputFourthFreq ξ ξ₂) = f₀ s y (fputFourthFreq ξ ξ₂) at h3
          simp only [fputCollisionIntegrand_def, charLinIntegrand, ← hy_eq,
            ← fputResonantWeight_def, h1, h2, h3]; ring
        have hs_T : s ∈ Icc 0 T := ⟨hs_Ioc.1.le, hs_Ioc.2.trans ht.2⟩
        have hmf₀_s : Measurable (f₀ s y) :=
          (ib_meas hf₀_bd).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hd_lt : dispHalfL1 (f₀ s y) < ⊤ := by
          have h1s : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by linarith [hs_T.1])
          have h4 := ib_disp hf₀_bd hs_T y; rw [← Real.sqrt_eq_rpow] at h4
          exact lt_top_iff_ne_top.mpr fun htop ↦ by
            rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1s).ne'] at h4
            exact ENNReal.ofReal_ne_top (top_le_iff.mp h4)
        have hi_f₀ : Integrable (fputCollisionIntegrand (f₀ s y) ξ) μB := by
          rw [← funext (fputCollisionTrilinearIntegrand_diag (f₀ s y) ξ)]
          exact integrable_fputCollisionTrilinearIntegrand hmf₀_s hmf₀_s hmf₀_s
            (ib_nonneg hf₀_bd) (ib_nonneg hf₀_bd) (ib_nonneg hf₀_bd)
            (ib_pt hf₀_bd hs_T y) (ib_pt hf₀_bd hs_T y) (ib_pt hf₀_bd hs_T y)
            hd_lt hd_lt hd_lt ξ
        have hi_lin : Integrable (fun ξ₂ ↦ charLinIntegrand f₀ s x₀ ξ ξ₂) μB := by
          have hm_1 := measurable_fputResonantMap_fst ξ
          have hm_3 := measurable_uncurry_fputFourthFreq.comp
            ((measurable_const : Measurable fun _ : Torus ↦ ξ).prodMk measurable_id)
          have hm_W := measurable_fputResonantWeight_fst ξ
          have hm_c : Measurable (fun ξ₂ ↦ charLinIntegrand f₀ s x₀ ξ ξ₂) := by
            have h1' := hmf₀_s.comp hm_1; have h3' := hmf₀_s.comp hm_3
            dsimp only [charLinIntegrand]; rw [← hy_eq]; fun_prop
          exact (integrable_const ((3 / 2 : ℝ) * R ^ 2)).mono' hm_c.aestronglyMeasurable
            (Eventually.of_forall fun ξ₂ ↦ by
              rw [Real.norm_eq_abs]; exact abs_charLinIntegrand_le hf₀_bd hs_T x₀ ξ ξ₂)
        rw [fputCollisionOp_def, fputCollisionOp_def, integral_congr_ae hint_ae,
          integral_add hi_f₀ (hi_lin.const_mul _), integral_const_mul, hΔ]
        dsimp only [B, charLinRate]; ring
      have hi_col0 := integrableOn_fputCollisionOp_char (ib_nonneg hf₀_bd) (ib_meas hf₀_bd)
        (fun s hs y ζ ↦ ib_pt hf₀_bd ⟨hs.1.le, hs.2.trans ht.2⟩ y ζ) x ξ
      have hi_exp : IntegrableOn (fun s ↦ B s * Real.exp (∫ r in (0 : ℝ)..s, B r)) (Ioc 0 t)
          volume := by
        set M := 3 * Real.pi * R ^ 2; have hM : 0 ≤ M := by positivity
        refine (integrableOn_const (C := M * Real.exp (M * t)) (hs := measure_Ioc_lt_top.ne)).mono'
          (hBm.mul (Real.continuous_exp.measurable.comp
            (measurable_intervalIntegral_zero hBm))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hI_le : ∫ r in (0 : ℝ)..s, B r ≤ M * t := by
          refine (le_abs_self _).trans ?_; rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
            M) fun τ hτ ↦ ?_).trans ?_
          · rw [uIoc_of_le hs.1.le] at hτ; rw [Real.norm_eq_abs]
            exact hBbd τ ⟨hτ.1.le, hτ.2.trans hs.2⟩
          · rw [sub_zero, abs_of_nonneg hs.1.le]; exact mul_le_mul_of_nonneg_left hs.2 hM
        exact mul_le_mul (hBbd s ⟨hs.1.le, hs.2⟩) (Real.exp_le_exp.mpr hI_le) (Real.exp_pos _).le hM
      have hint_eq : (∫ s in (0 : ℝ)..t, fputCollisionOp (f s (x - (t -
        s) * fputGroupVelocity ξ)) ξ) =
          (∫ s in (0 : ℝ)..t, fputCollisionOp (f₀ s (x - (t - s) * fputGroupVelocity ξ)) ξ) +
            (F x₀ ξ - F₀ x₀ ξ) * (Real.exp (∫ r in (0 : ℝ)..t, B r) - 1) := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_congr_ae hcol_ae, integral_add hi_col0 (hi_exp.const_mul _), integral_const_mul,
          show (∫ s in Ioc (0 : ℝ) t, B s * Real.exp (∫ r in (0 : ℝ)..s, B r)) =
            ∫ s in (0 : ℝ)..t, B s * Real.exp (∫ r in (0 : ℝ)..s, B r) from
            (intervalIntegral.integral_of_le ht.1).symm,
          integral_mul_exp_integral ht.1 (by positivity) hBm hBbd]
      have hf₀_eq := hf₀_duh t ht x ξ
      rw [hint_eq, freePhononTransport_def]; rw [freePhononTransport_def] at hf₀_eq
      dsimp only [f, x₀, B] at hf₀_eq ⊢; linarith
  refine ⟨f, (isInhomogeneousFputSolutionOn_def F f T).mpr
    ⟨(ib_meas hf₀_bd).aestronglyMeasurable.congr hf_joint_ae.symm,
      fun t _ ↦ ((ib_meas hf₀_bd).comp (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd))).aestronglyMeasurable.congr (hf_slice_ae t).symm,
      by ext x ξ; simp [f, hf₀_init], hf_duh⟩, fun t ht ↦ ?_⟩
  rw [inhomogeneousSolutionENorm_congr_ae (hf_slice_ae t)]
  exact hf₀_bd.inhomogeneousSolutionENorm_le ht

end CharacteristicLift

end Papers.arxiv_2606_01358

end
end
