module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v1), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Papers.arxiv_2605_06693.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Codimension-Three Riesz Reduction and Dimensional Reduction Identities

Formalization of Sections 3 and 4 of `arXiv:2605.06693v1` (*A Quadratic-Form Representation of
the Scalar Casimir Trace from Codimension-Three Riesz Reduction*):
- Schwinger proper-time representation `schwinger_rpow_identity` and Euclidean Gaussian integral
  `gaussian_euclidean_integral`.
- Transverse momentum integral `transverse_momentum_integral` (`lem:transverse-integral`) and its
  codimension-three critical specialization `transverse_momentum_integral_three_five_half` at
  $m = 3, s = 5/2$.
- Spectral-calculus operator reduction `general_codimension_reduction` (`cor:general-codimension`),
  quadratic-form representation `braneRestrictedMediator_inner_eq`
  (Section 2), and codimension-three brane restriction
  `brane_restriction_codim_three` (`thm:brane-restriction`), yielding
  $V_{B,5/2} = \frac{\kappa}{6\pi^2} L_B^{-1} = g L_B^{-1}$.
- Mollifier-independent canonical transverse restriction `canonical_transverse_restriction`
  (`prop:canonical-transverse-restriction`) via Fourier rescaling and dominated convergence.
- Heat-kernel representation `transverse_reduction_heat_form` (`prop:Tms-heat-form`) and critical
  Riesz exponent scaling `critical_riesz_exponent_eq` (`prop:critical-riesz-exponent`).
- Auxiliary integer-order cubic resolvent lift `auxiliary_integer_lift`
  (`prop:auxiliary-integer-lift`) and combined four-dimensional reduction identities
  `combined_four_dimensional_scalar_reduction`, `combined_four_dimensional_operator_reduction`.

## Main declarations

- `Papers.arxiv_2605_06693.schwinger_rpow_identity`
- `Papers.arxiv_2605_06693.gaussian_euclidean_integral`
- `Papers.arxiv_2605_06693.transverse_momentum_integral`
- `Papers.arxiv_2605_06693.transverse_momentum_integral_three_five_half`
- `Papers.arxiv_2605_06693.braneRestrictedMediator_inner_eq`
- `Papers.arxiv_2605_06693.brane_restriction_codim_three`
- `Papers.arxiv_2605_06693.general_codimension_reduction`
- `Papers.arxiv_2605_06693.canonical_transverse_restriction`
- `Papers.arxiv_2605_06693.transverse_reduction_heat_form`
- `Papers.arxiv_2605_06693.critical_riesz_exponent_eq`
- `Papers.arxiv_2605_06693.auxiliary_integer_lift`
- `Papers.arxiv_2605_06693.combined_four_dimensional_scalar_reduction`
- `Papers.arxiv_2605_06693.combined_four_dimensional_operator_reduction`

## Source correspondence

Corresponds to `brane_reisz_v18__1_.tex` (`arXiv:2605.06693v1`):
- Section 2: `braneRestrictedMediator_inner_eq` (brane-restriction quadratic form).
- Section 3: `transverse_momentum_integral` (Lemma 3.1), `brane_restriction_codim_three`
  (Theorem 3.2, $g = \kappa / (6\pi^2)$, $V_{B,5/2} = g L_B^{-1}$),
  `general_codimension_reduction` (Corollary 3.3).
- Section 4: `canonical_transverse_restriction` (Proposition 4.1),
  `transverse_reduction_heat_form` (Proposition 4.2),
  `critical_riesz_exponent_eq` (Proposition 4.3), `auxiliary_integer_lift`
  (Proposition 4.5, cubic resolvent lift and two-step four-dimensional reduction chain).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexInnerProductSpace ENNReal FourierTransform NNReal

namespace Papers.arxiv_2605_06693

/-! ### 1. Schwinger Representation and Transverse Momentum Integrals -/

/-- Integrability of the Schwinger proper-time integrand $t^{s-1} e^{-t a}$ on $(0, \infty)$ for
$s > 0$ and $a > 0$. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t * a)) (Ioi (0 : ℝ)) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1) (b := a)
    (by linarith) zero_lt_one ha).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one, neg_mul, neg_mul, mul_comm a t]

/-- Schwinger proper-time representation
$a^{-s} = \Gamma(s)^{-1} \int_0^\infty t^{s-1} e^{-t a}\,dt$ for $s > 0$ and $a > 0$. -/
theorem schwinger_rpow_identity {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    a ^ (-s) = (Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t * a) := by
  have hint : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t * a) =
      a ^ (-s) * Real.Gamma s := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := s - 1) (b := a)
      zero_lt_one (by linarith) ha
    have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t * a) =
        ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-a * t ^ (1 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.rpow_one, neg_mul, neg_mul, mul_comm t a]
    rw [hcongr, h]
    have hq : (s - 1 + 1) / (1 : ℝ) = s := by ring
    have hq' : -(s - 1 + 1) / (1 : ℝ) = -s := by ring
    rw [hq, hq']
    ring
  rw [hint]
  have hG : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  field_simp

/-- Integrability of the $m$-dimensional Euclidean Gaussian $q \mapsto e^{-t |q|^2}$ for
$t > 0$. -/
theorem integrable_gaussian_euclidean (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun q : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-t * ‖q‖ ^ 2)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
  change Integrable (fun x ↦ Real.exp (-t * ‖MeasurableEquiv.toLp 2 (Fin m → ℝ) x‖ ^ 2)) volume
  have heq : (fun x : Fin m → ℝ ↦
      Real.exp (-t * ‖MeasurableEquiv.toLp 2 (Fin m → ℝ) x‖ ^ 2)) =
      fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-t * (x i) ^ 2) := by
    ext x
    rw [MeasurableEquiv.coe_toLp, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ht

/-- $m$-dimensional Euclidean Gaussian integral
$\int_{\mathbb{R}^m} \frac{d^m q}{(2\pi)^m} e^{-t |q|^2} = (4\pi t)^{-m/2}$ for $t > 0$. -/
theorem gaussian_euclidean_integral (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ q : EuclideanSpace ℝ (Fin m), ((2 * Real.pi) ^ m)⁻¹ * Real.exp (-t * ‖q‖ ^ 2) =
      (4 * Real.pi * t) ^ (-(m : ℝ) / 2) := by
  rw [integral_const_mul]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  rw [← hmp.integral_comp' (fun q : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-t * ‖q‖ ^ 2))]
  have heq : (fun x : Fin m → ℝ ↦
      Real.exp (-t * ‖MeasurableEquiv.toLp 2 (Fin m → ℝ) x‖ ^ 2)) =
      fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-t * (x i) ^ 2) := by
    ext x
    rw [MeasurableEquiv.coe_toLp, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [heq, integral_fintype_prod_volume_eq_pow (fun u : ℝ ↦ Real.exp (-t * u ^ 2)),
    integral_gaussian t]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4 : (4 * Real.pi * t) ^ (-(m : ℝ) / 2) =
      ((2 * Real.sqrt Real.pi * Real.sqrt t) ^ m)⁻¹ := by
    have hsplit : -(m : ℝ) / 2 = (1 / 2 : ℝ) * (-(m : ℝ)) := by ring
    rw [hsplit, Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    congr 2
    calc
      Real.sqrt (4 * Real.pi * t) = Real.sqrt (4 * Real.pi) * Real.sqrt t :=
        Real.sqrt_mul (by positivity) t
      _ = Real.sqrt (2 ^ 2) * Real.sqrt Real.pi * Real.sqrt t := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num) Real.pi]
      _ = 2 * Real.sqrt Real.pi * Real.sqrt t := by
        rw [Real.sqrt_sq (by norm_num)]
  have hpi_eq : 2 * Real.pi = 2 * Real.sqrt Real.pi * Real.sqrt Real.pi := by
    rw [mul_assoc, Real.mul_self_sqrt hpi.le]
  have hmul3 : ∀ a b c : ℝ, (a * b * c) ^ m = a ^ m * b ^ m * c ^ m := fun a b c ↦ by
    rw [mul_pow, mul_pow]
  rw [h4, Fintype.card_fin, Real.sqrt_div hpi.le t, div_pow, hpi_eq, hmul3, hmul3]
  have hsq_pi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi
  have hsq_t : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  field_simp

private lemma transverse_lintegral_eq (m : ℕ) {s lam : ℝ} (hs : (m : ℝ) / 2 < s) (hlam : 0 < lam) :
    ∫⁻ q : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal (((2 * Real.pi) ^ m)⁻¹ * (lam + ‖q‖ ^ 2) ^ (-s)) =
      ENNReal.ofReal (dimensionalConstant m s * lam ^ ((m : ℝ) / 2 - s)) := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := lt_of_le_of_lt hm_nonneg hs
  have hsm_pos : 0 < s - (m : ℝ) / 2 := sub_pos.mpr hs
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  let f : EuclideanSpace ℝ (Fin m) × ℝ → ℝ := fun p ↦
    ((2 * Real.pi) ^ m)⁻¹ * (Real.Gamma s)⁻¹ *
      (p.2 ^ (s - 1) * Real.exp (-p.2 * (lam + ‖p.1‖ ^ 2)))
  have hf_meas : Measurable f := by
    unfold f
    fun_prop
  have hlhs : ∀ q : EuclideanSpace ℝ (Fin m),
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f (q, t)) =
        ENNReal.ofReal (((2 * Real.pi) ^ m)⁻¹ * (lam + ‖q‖ ^ 2) ^ (-s)) := by
    intro q
    have hpos : 0 < lam + ‖q‖ ^ 2 := by positivity
    have hint : IntegrableOn (fun t ↦ f (q, t)) (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi hs_pos hpos).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      dsimp only [f]
      rw [integral_const_mul, schwinger_rpow_identity hs_pos hpos]
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [f]
      positivity
  have hrhs : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ q : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (f (q, t)) =
      ENNReal.ofReal (dimensionalConstant m s * lam ^ ((m : ℝ) / 2 - s)) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ q : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (f (q, t)) =
          ENNReal.ofReal (((4 * Real.pi) ^ (-(m : ℝ) / 2) * (Real.Gamma s)⁻¹) *
            (t ^ (s - (m : ℝ) / 2 - 1) * Real.exp (-t * lam))) := by
      intro t (ht : 0 < t)
      have heq_q : (fun q : EuclideanSpace ℝ (Fin m) ↦ f (q, t)) =
          fun q ↦ ((Real.Gamma s)⁻¹ * t ^ (s - 1) * Real.exp (-t * lam)) *
            (((2 * Real.pi) ^ m)⁻¹ * Real.exp (-t * ‖q‖ ^ 2)) := by
        ext q
        dsimp only [f]
        have hexp : Real.exp (-t * (lam + ‖q‖ ^ 2)) =
            Real.exp (-t * lam) * Real.exp (-t * ‖q‖ ^ 2) := by
          rw [← Real.exp_add, show -t * lam + -t * ‖q‖ ^ 2 = -t * (lam + ‖q‖ ^ 2) by ring]
        rw [hexp]
        ring
      have hint_q : Integrable (fun q : EuclideanSpace ℝ (Fin m) ↦ f (q, t)) := by
        rw [heq_q]
        exact ((integrable_gaussian_euclidean m ht).const_mul _).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_q (Eventually.of_forall fun q ↦ by
        dsimp only [f]; positivity)]
      congr 1
      rw [heq_q, integral_const_mul, gaussian_euclidean_integral m ht]
      have ht_pow : t ^ (s - 1) * (4 * Real.pi * t) ^ (-(m : ℝ) / 2) =
          (4 * Real.pi) ^ (-(m : ℝ) / 2) * t ^ (s - (m : ℝ) / 2 - 1) := by
        rw [Real.mul_rpow (by positivity) ht.le, ← mul_assoc, mul_comm (t ^ (s - 1)), mul_assoc,
          ← Real.rpow_add ht]
        congr 2
        ring
      calc
        (Real.Gamma s)⁻¹ * t ^ (s - 1) * Real.exp (-t * lam) *
            (4 * Real.pi * t) ^ (-(m : ℝ) / 2) =
          (Real.Gamma s)⁻¹ * Real.exp (-t * lam) *
            (t ^ (s - 1) * (4 * Real.pi * t) ^ (-(m : ℝ) / 2)) := by ring
        _ = (4 * Real.pi) ^ (-(m : ℝ) / 2) * (Real.Gamma s)⁻¹ *
            (t ^ (s - (m : ℝ) / 2 - 1) * Real.exp (-t * lam)) := by
          rw [ht_pow]
          ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hint_t : IntegrableOn (fun t : ℝ ↦
        ((4 * Real.pi) ^ (-(m : ℝ) / 2) * (Real.Gamma s)⁻¹) *
          (t ^ (s - (m : ℝ) / 2 - 1) * Real.exp (-t * lam))) (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi hsm_pos hlam).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t]
    · congr 1
      have hsch := schwinger_rpow_identity hsm_pos hlam
      have hGsm : Real.Gamma (s - (m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hsm_pos).ne'
      have hint_eq : ∫ t in Ioi (0 : ℝ), t ^ (s - (m : ℝ) / 2 - 1) * Real.exp (-t * lam) =
          Real.Gamma (s - (m : ℝ) / 2) * lam ^ (-(s - (m : ℝ) / 2)) := by
        rw [hsch, ← mul_assoc, mul_inv_cancel₀ hGsm, one_mul]
      rw [integral_const_mul, hint_eq, dimensionalConstant_def]
      have hexp_lam : -(s - (m : ℝ) / 2) = (m : ℝ) / 2 - s := by ring
      rw [hexp_lam]
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      positivity
  calc
    ∫⁻ q : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal (((2 * Real.pi) ^ m)⁻¹ * (lam + ‖q‖ ^ 2) ^ (-s)) =
      ∫⁻ q : EuclideanSpace ℝ (Fin m), ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f (q, t)) := by
      refine lintegral_congr fun q ↦ (hlhs q).symm
    _ = ∫⁻ p : EuclideanSpace ℝ (Fin m) × ℝ, ENNReal.ofReal (f p)
          ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (lintegral_prod (fun p ↦ ENNReal.ofReal (f p)) hf_meas.ennreal_ofReal.aemeasurable).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ q : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (f (q, t)) :=
      lintegral_prod_symm _ hf_meas.ennreal_ofReal.aemeasurable
    _ = ENNReal.ofReal (dimensionalConstant m s * lam ^ ((m : ℝ) / 2 - s)) := hrhs

/-- Integrability of the shifted transverse propagator $q \mapsto (\lambda + |q|^2)^{-s}$ on
$\mathbb{R}^m$ for $s > m/2$ and $\lambda > 0$. -/
theorem integrable_shifted_rpow_euclidean (m : ℕ) {s lam : ℝ} (hs : (m : ℝ) / 2 < s)
    (hlam : 0 < lam) :
    Integrable (fun q : EuclideanSpace ℝ (Fin m) ↦ (lam + ‖q‖ ^ 2) ^ (-s)) := by
  have hpi_pow_pos : 0 < ((2 * Real.pi) ^ m)⁻¹ := by positivity
  have hscaled : Integrable (fun q : EuclideanSpace ℝ (Fin m) ↦
      ((2 * Real.pi) ^ m)⁻¹ * (lam + ‖q‖ ^ 2) ^ (-s)) := by
    refine ⟨(continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun q ↦ Or.inl (ne_of_gt
        (add_pos_of_pos_of_nonneg hlam (sq_nonneg _))))).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q ↦ by positivity),
      transverse_lintegral_eq m hs hlam]
    exact ENNReal.ofReal_lt_top
  simpa [inv_mul_cancel_left₀ hpi_pow_pos.ne'] using hscaled.const_mul ((2 * Real.pi) ^ m)

/-- Transverse momentum integral (`lem:transverse-integral`, `eq:transverse-integral-general`):
for $m \in \mathbb{N}$, $s > m/2$, and $\lambda > 0$,
$\int_{\mathbb{R}^m} \frac{d^m q}{(2\pi)^m} (\lambda + |q|^2)^{-s} = C_{m,s} \lambda^{m/2 - s}$. -/
theorem transverse_momentum_integral (m : ℕ) {s lam : ℝ} (hs : (m : ℝ) / 2 < s) (hlam : 0 < lam) :
    ∫ q : EuclideanSpace ℝ (Fin m), ((2 * Real.pi) ^ m)⁻¹ * (lam + ‖q‖ ^ 2) ^ (-s) =
      dimensionalConstant m s * lam ^ ((m : ℝ) / 2 - s) := by
  have hnonneg : ∀ᵐ q : EuclideanSpace ℝ (Fin m),
      0 ≤ ((2 * Real.pi) ^ m)⁻¹ * (lam + ‖q‖ ^ 2) ^ (-s) :=
    Eventually.of_forall fun q ↦ by positivity
  have haes : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin m) ↦ ((2 * Real.pi) ^ m)⁻¹ * (lam + ‖q‖ ^ 2) ^ (-s)) volume :=
    (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun q ↦ Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hlam (sq_nonneg _))))).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg haes, transverse_lintegral_eq m hs hlam,
    ENNReal.toReal_ofReal]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := lt_of_le_of_lt hm_nonneg hs
  have hsm_pos : 0 < s - (m : ℝ) / 2 := sub_pos.mpr hs
  have hC : 0 ≤ dimensionalConstant m s := by
    rw [dimensionalConstant_def]
    exact mul_nonneg (by positivity)
      (div_nonneg (Real.Gamma_pos_of_pos hsm_pos).le (Real.Gamma_pos_of_pos hs_pos).le)
  exact mul_nonneg hC (by positivity)

/-- Critical codimension-three transverse momentum integral (`eq:transverse-integral-3-5half`):
$\int_{\mathbb{R}^3} \frac{d^3 q}{(2\pi)^3} (\lambda + |q|^2)^{-5/2} = \frac{1}{6\pi^2 \lambda}$
for $\lambda > 0$. -/
theorem transverse_momentum_integral_three_five_half {lam : ℝ} (hlam : 0 < lam) :
    ∫ q : EuclideanSpace ℝ (Fin 3), ((2 * Real.pi) ^ 3)⁻¹ * (lam + ‖q‖ ^ 2) ^ (-(5 / 2 : ℝ)) =
      (6 * Real.pi ^ 2)⁻¹ * lam⁻¹ := by
  have hs : ((3 : ℕ) : ℝ) / 2 < 5 / 2 := by norm_num
  have h := transverse_momentum_integral 3 hs hlam
  rw [dimensionalConstant_three_five_half] at h
  have hexp : ((3 : ℕ) : ℝ) / 2 - 5 / 2 = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, one_div] at h
  exact h

/-! ### 2. Spectral Bounds, General Codimension Reduction, and Brane Restriction -/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma continuousOn_shiftedInvRpow_prod (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ shiftedInvRpow (‖p.1‖ ^ 2) s p.2)
      (univ ×ˢ Ici (0 : ℝ)) := by
  simp only [shiftedInvRpow_def]
  refine ((continuous_snd.rpow_const fun _ ↦ Or.inr hs).continuousOn).mul ?_
  refine ContinuousOn.rpow_const
    (continuous_const.add ((continuous_fst.norm.pow 2).mul continuous_snd)).continuousOn
    fun p hp ↦ Or.inl ?_
  have hx0 : 0 ≤ p.2 := hp.2
  have hmul : 0 ≤ ‖p.1‖ ^ 2 * p.2 := mul_nonneg (sq_nonneg _) hx0
  linarith

private lemma spectrum_subset_Icc_of_nonneg_le {R : H →L[ℂ] H} {ellB : ℝ}
    (hR_nonneg : 0 ≤ R) (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1) :
    spectrum ℝ R ⊆ Icc 0 ellB⁻¹ := by
  have hR_sa : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg hR_nonneg
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg hR_nonneg hx, ?_⟩
  have hle_alg : R ≤ algebraMap ℝ (H →L[ℂ] H) ellB⁻¹ := by
    rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa [Complex.ofReal_inv] using hR_le
  exact (le_algebraMap_iff_spectrum_le hR_sa).mp hle_alg x hx

/-- Operator-norm bound $\|(L_B + |q|^2)^{-s}\| \le (\ell_B + |q|^2)^{-s}$ from the spectral gap
$0 \le R \le \ell_B^{-1} I$. -/
theorem norm_shiftedResolventPower_le {R : H →L[ℂ] H} {ellB qNormSq s : ℝ}
    (hellB : 0 < ellB) (hq : 0 ≤ qNormSq) (hs : 0 < s)
    (hR_nonneg : 0 ≤ R) (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1) :
    ‖shiftedResolventPower R qNormSq s‖ ≤ (ellB + qNormSq) ^ (-s) := by
  rw [shiftedResolventPower_def]
  refine norm_cfc_le (Real.rpow_nonneg (by positivity) (-s)) fun x hx ↦ ?_
  have hxIcc := spectrum_subset_Icc_of_nonneg_le hR_nonneg hR_le hx
  rw [Real.norm_of_nonneg (shiftedInvRpow_nonneg hq hxIcc.1)]
  exact shiftedInvRpow_le_gap hellB hq hs hxIcc.1 hxIcc.2

/-- Bochner integrability of $q \mapsto (2\pi)^{-m} (L_B + |q|^2)^{-s}$ in operator norm for
$s > m/2$. -/
theorem integrable_shiftedResolventPower (m : ℕ) {R : H →L[ℂ] H} {ellB s : ℝ}
    (hellB : 0 < ellB) (hs : (m : ℝ) / 2 < s)
    (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R) (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1) :
    Integrable (fun q : EuclideanSpace ℝ (Fin m) ↦
      ((2 * Real.pi) ^ m)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s) := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := lt_of_le_of_lt hm_nonneg hs
  have hsub := spectrum_subset_Icc_of_nonneg_le hR_nonneg hR_le
  have hrewrite : (fun q : EuclideanSpace ℝ (Fin m) ↦
      ((2 * Real.pi) ^ m)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s) =
      fun q ↦ cfc (p := IsSelfAdjoint)
        (fun x ↦ ((2 * Real.pi) ^ m)⁻¹ * shiftedInvRpow (‖q‖ ^ 2) s x) R := by
    ext q
    rw [shiftedResolventPower_def,
      ← cfc_const_mul _ _ R
        ((continuousOn_shiftedInvRpow (qNormSq := ‖q‖ ^ 2) (sq_nonneg _) hs_pos.le).mono
          fun x hx ↦ (hsub hx).1)]
  rw [hrewrite]
  refine integrable_cfc (fun q x ↦ ((2 * Real.pi) ^ m)⁻¹ * shiftedInvRpow (‖q‖ ^ 2) s x)
    (fun q ↦ ((2 * Real.pi) ^ m)⁻¹ * (ellB + ‖q‖ ^ 2) ^ (-s)) R ?_ ?_ ?_ hR_sa
  · refine continuousOn_const.mul ?_
    exact (continuousOn_shiftedInvRpow_prod m hs_pos.le).mono fun p hp ↦ ⟨mem_univ _, (hsub hp.2).1⟩
  · refine Eventually.of_forall fun q x hx ↦ ?_
    have hxIcc := hsub hx
    rw [Real.norm_of_nonneg
      (mul_nonneg (by positivity) (shiftedInvRpow_nonneg (sq_nonneg _) hxIcc.1))]
    exact mul_le_mul_of_nonneg_left
      (shiftedInvRpow_le_gap hellB (sq_nonneg _) hs_pos hxIcc.1 hxIcc.2) (by positivity)
  · exact ((integrable_shifted_rpow_euclidean m hs hellB).const_mul _).hasFiniteIntegral

/-- Quadratic-form representation of the brane-restricted mediator
(`eq:brane-restriction-quadratic-form`): for $s > 3/2$ and $f, h \in H_B$,
$\langle f, V_{B,s} h \rangle_{H_B} = \kappa_s \int_{\mathbb{R}^3} \frac{d^3 q}{(2\pi)^3}
\langle f, (L_B + |q|^2)^{-s} h \rangle_{H_B}$. -/
theorem braneRestrictedMediator_inner_eq {R : H →L[ℂ] H} {ellB κ_s s : ℝ}
    (hellB : 0 < ellB) (hs : (3 : ℝ) / 2 < s)
    (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R) (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1)
    (f h : H) :
    ⟪f, braneRestrictedMediator κ_s s R h⟫ =
      (κ_s : ℂ) * ∫ q : EuclideanSpace ℝ (Fin 3),
        (((2 * Real.pi) ^ 3)⁻¹ : ℝ) • ⟪f, shiftedResolventPower R (‖q‖ ^ 2) s h⟫ := by
  have hs3 : ((3 : ℕ) : ℝ) / 2 < s := by norm_num at hs ⊢; exact hs
  let φ : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ H h)
  calc
    ⟪f, braneRestrictedMediator κ_s s R h⟫ =
        (κ_s : ℂ) * φ (∫ q : EuclideanSpace ℝ (Fin 3),
          ((2 * Real.pi) ^ 3)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s) := by
      rw [braneRestrictedMediator_def, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
        inner_smul_right, transverseReductionOp_def]
      rfl
    _ = (κ_s : ℂ) * ∫ q : EuclideanSpace ℝ (Fin 3),
          φ (((2 * Real.pi) ^ 3)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s) := by
      rw [← ContinuousLinearMap.integral_comp_comm φ
        (integrable_shiftedResolventPower 3 hellB hs3 hR_sa hR_nonneg hR_le)]
    _ = (κ_s : ℂ) * ∫ q : EuclideanSpace ℝ (Fin 3),
          (((2 * Real.pi) ^ 3)⁻¹ : ℝ) • ⟪f, shiftedResolventPower R (‖q‖ ^ 2) s h⟫ := by
      congr 2 with q
      change ⟪f, (((2 * Real.pi) ^ 3)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s) h⟫ = _
      rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
        RCLike.real_smul_eq_coe_mul]

/-- General codimension reduction (`cor:general-codimension`): for $m \in \mathbb{N}$ and
$s > m/2$, $T_{m,s}(L_B) = C_{m,s} L_B^{m/2 - s}$, and $s - m/2 = 1 \iff s = s_*(m)$. -/
theorem general_codimension_reduction (m : ℕ) {R : H →L[ℂ] H} {ellB s : ℝ}
    (hellB : 0 < ellB) (hs : (m : ℝ) / 2 < s)
    (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R) (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1) :
    transverseReductionOp m s R = dimensionalConstant m s • invPower R (s - (m : ℝ) / 2) ∧
      (s - (m : ℝ) / 2 = 1 ↔ s = criticalRieszExponent m) := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := lt_of_le_of_lt hm_nonneg hs
  have hsm_pos : 0 < s - (m : ℝ) / 2 := sub_pos.mpr hs
  have hsub := spectrum_subset_Icc_of_nonneg_le hR_nonneg hR_le
  refine ⟨?_, ?_⟩
  · rw [transverseReductionOp_def, invPower_def]
    have hrewrite : (fun q : EuclideanSpace ℝ (Fin m) ↦
        ((2 * Real.pi) ^ m)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s) =
        fun q ↦ cfc (p := IsSelfAdjoint)
          (fun x ↦ ((2 * Real.pi) ^ m)⁻¹ * shiftedInvRpow (‖q‖ ^ 2) s x) R := by
      ext q
      rw [shiftedResolventPower_def,
        ← cfc_const_mul _ _ R
          ((continuousOn_shiftedInvRpow (qNormSq := ‖q‖ ^ 2) (sq_nonneg _) hs_pos.le).mono
            fun x hx ↦ (hsub hx).1)]
    rw [hrewrite, ← cfc_integral
      (fun q x ↦ ((2 * Real.pi) ^ m)⁻¹ * shiftedInvRpow (‖q‖ ^ 2) s x)
      (fun q ↦ ((2 * Real.pi) ^ m)⁻¹ * (ellB + ‖q‖ ^ 2) ^ (-s)) R ?_ ?_ ?_ hR_sa,
      ← cfc_smul (dimensionalConstant m s) (rpowInvFn (s - (m : ℝ) / 2)) R
        ((continuousOn_rpowInvFn hsm_pos.le).mono fun x hx ↦ (hsub hx).1)]
    · refine cfc_congr fun x hx ↦ ?_
      have hxIcc := hsub hx
      rcases eq_or_lt_of_le hxIcc.1 with rfl | hxpos
      · simp [shiftedInvRpow_zero_right _ s hs_pos.ne', rpowInvFn_zero _ hsm_pos.ne']
      · have hcongr_q : (fun q : EuclideanSpace ℝ (Fin m) ↦
            ((2 * Real.pi) ^ m)⁻¹ * shiftedInvRpow (‖q‖ ^ 2) s x) =
            fun q ↦ ((2 * Real.pi) ^ m)⁻¹ * (x⁻¹ + ‖q‖ ^ 2) ^ (-s) := by
          ext q
          have hx1 : x = (x⁻¹)⁻¹ := (inv_inv x).symm
          conv_lhs => rw [hx1]
          rw [shiftedInvRpow_inv_eq (inv_pos.mpr hxpos) (sq_nonneg _)]
        rw [hcongr_q, transverse_momentum_integral m hs (inv_pos.mpr hxpos), rpowInvFn_def,
          Real.inv_rpow hxpos.le, ← Real.rpow_neg hxpos.le, neg_sub, smul_eq_mul]
    · refine continuousOn_const.mul ?_
      exact (continuousOn_shiftedInvRpow_prod m hs_pos.le).mono
        fun p hp ↦ ⟨mem_univ _, (hsub hp.2).1⟩
    · refine Eventually.of_forall fun q x hx ↦ ?_
      have hxIcc := hsub hx
      rw [Real.norm_of_nonneg
        (mul_nonneg (by positivity) (shiftedInvRpow_nonneg (sq_nonneg _) hxIcc.1))]
      exact mul_le_mul_of_nonneg_left
        (shiftedInvRpow_le_gap hellB (sq_nonneg _) hs_pos hxIcc.1 hxIcc.2) (by positivity)
    · exact ((integrable_shifted_rpow_euclidean m hs hellB).const_mul _).hasFiniteIntegral
  · rw [criticalRieszExponent_def]
    constructor <;> intro h <;> linarith

/-- Helper identity $L_B^{-1} = R$ for `invPower R 1` on a bounded nonnegative self-adjoint
resolvent $R$. -/
private lemma invPower_one_eq {R : H →L[ℂ] H} (hR_sa : IsSelfAdjoint R) :
    invPower R 1 = R := by
  rw [invPower_def]
  have heq : EqOn (rpowInvFn 1) id (spectrum ℝ R) := by
    intro x hx
    rw [rpowInvFn_def, Real.rpow_one, id_eq]
  rw [cfc_congr heq, cfc_id ℝ R]

/-- Brane restriction of the codimension-three Riesz mediator (`thm:brane-restriction`,
`eq:VB-general-s`, `eq:brane-restricted-Lminusfivehalf`, `eq:g-kappa-relation`,
`eq:VB-gLBminus1`):
for $s > 3/2$, $V_{B,s} = \kappa_s C_{3,s} L_B^{3/2 - s}$, and at $s = 5/2$ with
$g = \kappa / (6\pi^2)$, $V_{B,5/2} = g L_B^{-1}$. -/
theorem brane_restriction_codim_three {R : H →L[ℂ] H} {ellB : ℝ}
    (hellB : 0 < ellB) (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R)
    (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1) :
    (∀ {κ_s s : ℝ}, (3 : ℝ) / 2 < s →
      braneRestrictedMediator κ_s s R =
        (κ_s * dimensionalConstant 3 s) • invPower R (s - 3 / 2)) ∧
      (∀ κ : ℝ, braneRestrictedMediator κ (5 / 2) R = couplingConstant κ • R) := by
  refine ⟨?_, ?_⟩
  · intro κ_s s hs
    have hs3 : ((3 : ℕ) : ℝ) / 2 < s := by norm_num at hs ⊢; exact hs
    rw [braneRestrictedMediator_def,
      (general_codimension_reduction 3 hellB hs3 hR_sa hR_nonneg hR_le).1, smul_smul]
    norm_num
  · intro κ
    have hs52 : ((3 : ℕ) : ℝ) / 2 < (5 / 2 : ℝ) := by norm_num
    rw [braneRestrictedMediator_def,
      (general_codimension_reduction 3 hellB hs52 hR_sa hR_nonneg hR_le).1, smul_smul,
      dimensionalConstant_three_five_half, show (5 / 2 : ℝ) - ((3 : ℕ) : ℝ) / 2 = 1 by norm_num,
      invPower_one_eq hR_sa, couplingConstant_def,
      show κ * (1 / (6 * Real.pi ^ 2)) = κ / (6 * Real.pi ^ 2) by ring]

/-! ### 3. Canonical Transverse Restriction -/

/-- Fourier transform scaling under isotropic mollifier rescaling $\eta_\varepsilon(y) =
\varepsilon^{-m} \eta(y/\varepsilon)$ for $\varepsilon > 0$:
$\widehat{\eta_\varepsilon}(q) = \widehat{\eta}(\varepsilon q)$. -/
theorem fourier_mollifierRescale (m : ℕ) (η : EuclideanSpace ℝ (Fin m) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (q : EuclideanSpace ℝ (Fin m)) :
    𝓕 (fun y ↦ (mollifierRescale m η ε y : ℂ)) q =
      𝓕 (fun y ↦ (η y : ℂ)) (ε • q) := by
  simp_rw [Real.fourier_eq, mollifierRescale_def, Complex.ofReal_mul]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin m), inner ℝ y q = inner ℝ (ε⁻¹ • y) (ε • q) := by
    intro y
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  have hrew : (fun y : EuclideanSpace ℝ (Fin m) ↦
      𝐞 (-inner ℝ y q) • (((ε ^ (-(m : ℝ)) : ℝ) : ℂ) * (η (ε⁻¹ • y) : ℂ))) =
      fun y ↦ (((ε ^ (-(m : ℝ)) : ℝ) : ℂ) *
        (𝐞 (-inner ℝ (ε⁻¹ • y) (ε • q)) • (η (ε⁻¹ • y) : ℂ))) := by
    ext y
    rw [hinner y, Circle.smul_def, Circle.smul_def]
    ring
  rw [hrew, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun u : EuclideanSpace ℝ (Fin m) ↦ 𝐞 (-inner ℝ u (ε • q)) • (η u : ℂ)) hε.le,
    finrank_euclideanSpace_fin, RCLike.real_smul_eq_coe_mul, ← mul_assoc]
  have hcancel : ((ε ^ (-(m : ℝ)) : ℝ) : ℂ) * ((ε ^ m : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_add hε, neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one]
  calc
    ((ε ^ (-(m : ℝ)) : ℝ) : ℂ) * ↑(ε ^ m) *
        ∫ (x : EuclideanSpace ℝ (Fin m)), 𝐞 (-inner ℝ x (ε • q)) • (η x : ℂ) =
      (((ε ^ (-(m : ℝ)) : ℝ) : ℂ) * ((ε ^ m : ℝ) : ℂ)) *
        ∫ (x : EuclideanSpace ℝ (Fin m)), 𝐞 (-inner ℝ x (ε • q)) • (η x : ℂ) := by rfl
    _ = ∫ (v : EuclideanSpace ℝ (Fin m)), 𝐞 (-inner ℝ v (ε • q)) • (η v : ℂ) := by
      rw [hcancel, one_mul]

/-- Fourier transform of a real integrable function at $0$ equals its integral. -/
private lemma fourier_ofReal_zero (m : ℕ) (η : EuclideanSpace ℝ (Fin m) → ℝ) :
    𝓕 (fun y : EuclideanSpace ℝ (Fin m) ↦ (η y : ℂ)) 0 = ((∫ y, η y : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  simp only [inner_zero_right, neg_zero]
  have h1 : ∀ y : EuclideanSpace ℝ (Fin m), 𝐞 (0 : ℝ) • (η y : ℂ) = (η y : ℂ) := fun y ↦ by
    rw [AddChar.map_zero_eq_one, one_smul]
  simp_rw [h1]
  exact integral_ofReal (𝕜 := ℂ)

/-- Uniform bound $\|\widehat{\eta}(w)\| \le \int_{\mathbb{R}^m} |\eta(y)|\,dy$. -/
private lemma norm_fourier_ofReal_le (m : ℕ) (η : EuclideanSpace ℝ (Fin m) → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    ‖𝓕 (fun y : EuclideanSpace ℝ (Fin m) ↦ (η y : ℂ)) w‖ ≤ ∫ y, |η y| := by
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ w).trans (le_of_eq ?_)
  congr 1 with y
  exact Complex.norm_real (η y)

/-- Continuity of $q \mapsto \|\widehat{\eta_\varepsilon}(q)\|^2$ for $\varepsilon > 0$. -/
private lemma continuous_norm_fourier_mollifierRescale (m : ℕ)
    {η : EuclideanSpace ℝ (Fin m) → ℝ} (hη_int : Integrable η) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun q : EuclideanSpace ℝ (Fin m) ↦
      ‖𝓕 (fun y ↦ (mollifierRescale m η ε y : ℂ)) ((2 * Real.pi)⁻¹ • q)‖ ^ 2 := by
  have hg : Continuous (𝓕 (fun y : EuclideanSpace ℝ (Fin m) ↦ (η y : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hη_int.ofReal
  have hsmul : Continuous fun q : EuclideanSpace ℝ (Fin m) ↦ ε • ((2 * Real.pi)⁻¹ • q) :=
    continuous_const_smul ε |>.comp (continuous_const_smul (2 * Real.pi)⁻¹)
  have hcomp : Continuous fun q : EuclideanSpace ℝ (Fin m) ↦
      ‖𝓕 (fun y : EuclideanSpace ℝ (Fin m) ↦ (η y : ℂ)) (ε • ((2 * Real.pi)⁻¹ • q))‖ ^ 2 :=
    ((hg.comp hsmul).norm).pow 2
  have heq : (fun q : EuclideanSpace ℝ (Fin m) ↦
      ‖𝓕 (fun y : EuclideanSpace ℝ (Fin m) ↦ (η y : ℂ)) (ε • ((2 * Real.pi)⁻¹ • q))‖ ^ 2) =
      fun q : EuclideanSpace ℝ (Fin m) ↦
        ‖𝓕 (fun y ↦ (mollifierRescale m η ε y : ℂ)) ((2 * Real.pi)⁻¹ • q)‖ ^ 2 := by
    funext q
    rw [fourier_mollifierRescale m η hε ((2 * Real.pi)⁻¹ • q)]
  exact heq ▸ hcomp

/-- Continuity of $q \mapsto \langle J, (L_B + |q|^2)^{-s} K \rangle$ on $\mathbb{R}^m$. -/
private lemma continuous_inner_shiftedResolventPower (m : ℕ) {R : H →L[ℂ] H} {ellB s : ℝ}
    (hs : 0 < s) (hR_nonneg : 0 ≤ R) (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1)
    (J K : H) :
    Continuous fun q : EuclideanSpace ℝ (Fin m) ↦
      ⟪J, shiftedResolventPower R (‖q‖ ^ 2) s K⟫ := by
  refine continuous_const.inner ?_
  let ψ : (H →L[ℂ] H) →L[ℂ] H := ContinuousLinearMap.apply ℂ H K
  have heq : (fun q : EuclideanSpace ℝ (Fin m) ↦ shiftedResolventPower R (‖q‖ ^ 2) s K) =
      fun q ↦ ψ (cfc (p := IsSelfAdjoint) (shiftedInvRpow (‖q‖ ^ 2) s) R) := by
    ext q; rw [shiftedResolventPower_def]; rfl
  rw [heq]
  refine ψ.continuous.comp ?_
  have hsub := spectrum_subset_Icc_of_nonneg_le hR_nonneg hR_le
  have hjoint : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ shiftedInvRpow (‖p.1‖ ^ 2) s p.2)
      (univ ×ˢ spectrum ℝ R) :=
    (continuousOn_shiftedInvRpow_prod m hs.le).mono fun p hp ↦ ⟨mem_univ _, (hsub hp.2).1⟩
  refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
  have hunif : UniformContinuousOn
      (Function.uncurry fun (q : EuclideanSpace ℝ (Fin m)) (x : ℝ) ↦
        shiftedInvRpow (‖q‖ ^ 2) s x)
      (Metric.closedBall q₀ 1 ×ˢ spectrum ℝ R) :=
    ((isCompact_closedBall q₀ 1).prod
      (spectrum.isCompact R)).uniformContinuousOn_of_continuous
      (hjoint.mono fun p hp ↦ ⟨mem_univ _, hp.2⟩)
  have htend : TendstoUniformlyOn
      (fun (q : EuclideanSpace ℝ (Fin m)) (x : ℝ) ↦ shiftedInvRpow (‖q‖ ^ 2) s x)
      (fun x : ℝ ↦ shiftedInvRpow (‖q₀‖ ^ 2) s x)
      (𝓝 q₀) (spectrum ℝ R) := by
    rw [← nhdsWithin_eq_nhds.mpr (Metric.closedBall_mem_nhds q₀ zero_lt_one)]
    exact hunif.tendstoUniformlyOn (Metric.mem_closedBall_self zero_le_one)
  exact continuousAt_cfc_fun htend (Eventually.of_forall fun q ↦
    (continuousOn_shiftedInvRpow (qNormSq := ‖q‖ ^ 2) (sq_nonneg _) hs.le).mono
      fun x hx ↦ (hsub hx).1)

/-- Canonical transverse restriction (`prop:canonical-transverse-restriction`,
`eq:canonical-restriction-limit`, `eq:mollified-restriction-integral`):
for any integrable normalized mollifier $\eta$ ($\int_{\mathbb{R}^m} \eta(y)\,dy = 1$)
and $s > m/2$,
$\lim_{\varepsilon \to 0^+} \langle R_\varepsilon J, L_M^{-s} R_\varepsilon K \rangle_{H_M}
= \langle J, T_{m,s}(L_B) K \rangle_{H_B}$. -/
theorem canonical_transverse_restriction (m : ℕ) {R : H →L[ℂ] H} {ellB s : ℝ}
    (hellB : 0 < ellB) (hs : (m : ℝ) / 2 < s)
    (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R) (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1)
    {η : EuclideanSpace ℝ (Fin m) → ℝ} (hη_int : Integrable η) (hη_norm : ∫ y, η y = 1)
    (J K : H) :
    Tendsto (fun ε ↦ mollifiedBraneQuadraticForm m s R η ε J K)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪J, transverseReductionOp m s R K⟫) := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := lt_of_le_of_lt hm_nonneg hs
  have hη_complex : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ (η y : ℂ)) :=
    hη_int.ofReal
  have hcont_fourier : Continuous (𝓕 (fun y : EuclideanSpace ℝ (Fin m) ↦ (η y : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hη_complex
  have hfourier_zero : 𝓕 (fun y : EuclideanSpace ℝ (Fin m) ↦ (η y : ℂ)) 0 = 1 := by
    rw [fourier_ofReal_zero, hη_norm, Complex.ofReal_one]
  let Cη : ℝ := ∫ y : EuclideanSpace ℝ (Fin m), |η y|
  have hCη_nonneg : 0 ≤ Cη := integral_nonneg fun _ ↦ abs_nonneg _
  let bound : EuclideanSpace ℝ (Fin m) → ℝ := fun q ↦
    ((2 * Real.pi) ^ m)⁻¹ * Cη ^ 2 * (‖J‖ * ‖K‖) * (ellB + ‖q‖ ^ 2) ^ (-s)
  have hbound_int : Integrable bound :=
    ((integrable_shifted_rpow_euclidean m hs hellB).const_mul _).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hinner_comm : ⟪J, transverseReductionOp m s R K⟫ =
      ∫ q : EuclideanSpace ℝ (Fin m),
        (((2 * Real.pi) ^ m)⁻¹ * 1 : ℝ) • ⟪J, shiftedResolventPower R (‖q‖ ^ 2) s K⟫ := by
    let φ : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ J).comp (ContinuousLinearMap.apply ℂ H K)
    calc
      ⟪J, transverseReductionOp m s R K⟫ =
          φ (∫ q : EuclideanSpace ℝ (Fin m),
            ((2 * Real.pi) ^ m)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s) := by
          rw [transverseReductionOp_def]; rfl
      _ = ∫ q : EuclideanSpace ℝ (Fin m),
            φ (((2 * Real.pi) ^ m)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s) :=
        (ContinuousLinearMap.integral_comp_comm φ
          (integrable_shiftedResolventPower m hellB hs hR_sa hR_nonneg hR_le)).symm
      _ = ∫ q : EuclideanSpace ℝ (Fin m),
            (((2 * Real.pi) ^ m)⁻¹ * 1 : ℝ) • ⟪J, shiftedResolventPower R (‖q‖ ^ 2) s K⟫ := by
        congr 1 with q
        change ⟪J, (((2 * Real.pi) ^ m)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s) K⟫ = _
        rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, mul_one,
          RCLike.real_smul_eq_coe_mul]
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin m) ↦
      ⟪J, shiftedResolventPower R (‖q‖ ^ 2) s K⟫ :=
    continuous_inner_shiftedResolventPower m hs_pos hR_nonneg hR_le J K
  rw [hinner_comm]
  simp_rw [mollifiedBraneQuadraticForm_def]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h1 := continuous_norm_fourier_mollifierRescale m hη_int hε
    exact ((continuous_const.mul h1).smul h2).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Eventually.of_forall fun q ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      fourier_mollifierRescale m η hε ((2 * Real.pi)⁻¹ • q)]
    have hf_le : ‖𝓕 (fun y ↦ (η y : ℂ)) (ε • ((2 * Real.pi)⁻¹ • q))‖ ^ 2 ≤ Cη ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_fourier_ofReal_le m η (ε • ((2 * Real.pi)⁻¹ • q))) 2
    have hinner_le : ‖⟪J, shiftedResolventPower R (‖q‖ ^ 2) s K⟫‖ ≤
        ‖J‖ * ‖K‖ * (ellB + ‖q‖ ^ 2) ^ (-s) := by
      calc
        ‖⟪J, shiftedResolventPower R (‖q‖ ^ 2) s K⟫‖ ≤
            ‖J‖ * ‖shiftedResolventPower R (‖q‖ ^ 2) s K‖ := norm_inner_le_norm _ _
        _ ≤ ‖J‖ * (‖shiftedResolventPower R (‖q‖ ^ 2) s‖ * ‖K‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖J‖ * ((ellB + ‖q‖ ^ 2) ^ (-s) * ‖K‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (norm_shiftedResolventPower_le hellB (sq_nonneg _) hs_pos hR_nonneg hR_le)
              (norm_nonneg _))
            (norm_nonneg _)
        _ = ‖J‖ * ‖K‖ * (ellB + ‖q‖ ^ 2) ^ (-s) := by ring
    dsimp only [bound]
    calc
      ((2 * Real.pi) ^ m)⁻¹ *
          ‖𝓕 (fun y ↦ (η y : ℂ)) (ε • ((2 * Real.pi)⁻¹ • q))‖ ^ 2 *
          ‖⟪J, shiftedResolventPower R (‖q‖ ^ 2) s K⟫‖ ≤
        ((2 * Real.pi) ^ m)⁻¹ * Cη ^ 2 * (‖J‖ * ‖K‖ * (ellB + ‖q‖ ^ 2) ^ (-s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hf_le (by positivity)) hinner_le
          (norm_nonneg _) (by positivity)
      _ = ((2 * Real.pi) ^ m)⁻¹ * Cη ^ 2 * (‖J‖ * ‖K‖) * (ellB + ‖q‖ ^ 2) ^ (-s) := by ring
  · refine Eventually.of_forall fun q ↦ ?_
    have hlim_smul : Tendsto (fun ε : ℝ ↦ ε • ((2 * Real.pi)⁻¹ • q)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ε • ((2 * Real.pi)⁻¹ • q)) :=
        continuous_id.smul continuous_const
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hlim_f : Tendsto (fun ε : ℝ ↦ 𝓕 (fun y ↦ (η y : ℂ)) (ε • ((2 * Real.pi)⁻¹ • q)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      rw [← hfourier_zero]
      exact (hcont_fourier.tendsto 0).comp hlim_smul
    have hlim_norm : Tendsto (fun ε : ℝ ↦
        ((2 * Real.pi) ^ m)⁻¹ *
          ‖𝓕 (fun y ↦ (mollifierRescale m η ε y : ℂ)) ((2 * Real.pi)⁻¹ • q)‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (((2 * Real.pi) ^ m)⁻¹ * 1)) := by
      have hev : (fun ε : ℝ ↦
          ((2 * Real.pi) ^ m)⁻¹ *
            ‖𝓕 (fun y ↦ (mollifierRescale m η ε y : ℂ)) ((2 * Real.pi)⁻¹ • q)‖ ^ 2) =ᶠ[𝓝[>] 0]
          fun ε : ℝ ↦ ((2 * Real.pi) ^ m)⁻¹ *
            ‖𝓕 (fun y ↦ (η y : ℂ)) (ε • ((2 * Real.pi)⁻¹ • q))‖ ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [fourier_mollifierRescale m η hε ((2 * Real.pi)⁻¹ • q)]
      refine Tendsto.congr' hev.symm ?_
      simpa using tendsto_const_nhds.mul ((hlim_f.norm).pow 2)
    exact hlim_norm.smul tendsto_const_nhds

/-! ### 4. Heat-Kernel Representation and Critical Riesz Exponent -/

/-- Joint continuity of the spectral heat kernel $(t, x) \mapsto \mathrm{heatKernelFn}\,t\,x$ on
$(0, \infty) \times [0, \infty)$. -/
private lemma continuousOn_heatKernelFn_prod :
    ContinuousOn (Function.uncurry heatKernelFn) (Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
  · rw [ContinuousWithinAt, Function.uncurry_apply_pair, heatKernelFn_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δt, hδt_pos, hδt_lt⟩ := exists_between ht₀
    have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-δt / x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hmul : Tendsto (fun x : ℝ ↦ -δt * x⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδt_pos) tendsto_inv_nhdsGT_zero
      exact (Real.tendsto_exp_atBot.comp hmul).congr fun x ↦ by simp [div_eq_mul_inv]
    obtain ⟨δx, hδx_pos, hδx⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min (t₀ - δt) δx, lt_min (sub_pos.mpr hδt_lt) hδx_pos, ?_⟩
    rintro ⟨t, x⟩ hdist ⟨ht_pos, hx_nonneg⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have ht_ge : δt ≤ t := by
      have h1 : dist t t₀ < min (t₀ - δt) δx := hdist.1
      have h2 : min (t₀ - δt) δx ≤ t₀ - δt := min_le_left _ _
      have habs : |t - t₀| < t₀ - δt := by
        rw [← Real.dist_eq]
        exact h1.trans_le h2
      linarith [(abs_lt.mp habs).1]
    rcases eq_or_lt_of_le hx_nonneg with rfl | hx_pos
    · simp [heatKernelFn_zero, hε]
    · rw [Function.uncurry_apply_pair, heatKernelFn_of_ne_zero t hx_pos.ne', Real.dist_eq,
        sub_zero, Real.abs_exp]
      have hle_exp : Real.exp (-t / x) ≤ Real.exp (-δt / x) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (neg_le_neg ht_ge) (inv_nonneg.mpr hx_pos.le)
      have hlt_eps : Real.exp (-δt / x) < ε := by
        have hx_dist : dist x 0 < δx := by
          have h1 : dist x 0 < min (t₀ - δt) δx := hdist.2
          have h2 : min (t₀ - δt) δx ≤ δx := min_le_right _ _
          exact h1.trans_le h2
        have h := hδx hx_pos hx_dist
        rwa [Real.dist_eq, sub_zero, Real.abs_exp] at h
      exact lt_of_le_of_lt hle_exp hlt_eps
  · have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ Real.exp (-p.1 / p.2)) (t₀, x₀) := by
      refine Real.continuous_exp.continuousAt.comp ?_
      exact continuousAt_fst.neg.div continuousAt_snd hx₀_pos.ne'
    have hev : (fun p : ℝ × ℝ ↦ Real.exp (-p.1 / p.2)) =ᶠ[𝓝 (t₀, x₀)]
        Function.uncurry heatKernelFn := by
      have hmem : univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (t₀, x₀) :=
        (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hx₀_pos⟩
      filter_upwards [hmem] with ⟨t, x⟩ ⟨_, hx⟩
      rw [Function.uncurry_apply_pair, heatKernelFn_of_ne_zero t hx.ne']
    exact (hcont.congr_of_eventuallyEq hev.symm).continuousWithinAt

/-- Transverse reduction in heat-kernel form (`prop:Tms-heat-form`, `eq:Tms-heat-form`,
`eq:Tms-spectral-form`): for $m \in \mathbb{N}$ and $s > m/2$,
$T_{m,s}(L_B) = \frac{1}{(4\pi)^{m/2} \Gamma(s)} \int_0^\infty t^{s - 1 - m/2} e^{-t L_B}\,dt
= C_{m,s} L_B^{m/2 - s}$. -/
theorem transverse_reduction_heat_form (m : ℕ) {R : H →L[ℂ] H} {ellB s : ℝ}
    (hellB : 0 < ellB) (hs : (m : ℝ) / 2 < s)
    (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R) (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1) :
    transverseReductionOp m s R =
      ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma s)⁻¹ •
        ∫ t in Ioi (0 : ℝ), t ^ (s - 1 - (m : ℝ) / 2) • heatSemigroup R t ∧
      transverseReductionOp m s R = dimensionalConstant m s • invPower R (s - (m : ℝ) / 2) := by
  have hspec := (general_codimension_reduction m hellB hs hR_sa hR_nonneg hR_le).1
  refine ⟨?_, hspec⟩
  rw [hspec, invPower_def, ← integral_smul]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := lt_of_le_of_lt hm_nonneg hs
  have hsm_pos : 0 < s - (m : ℝ) / 2 := sub_pos.mpr hs
  have hsub := spectrum_subset_Icc_of_nonneg_le hR_nonneg hR_le
  have hrewrite : EqOn
      (fun t : ℝ ↦ ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma s)⁻¹ •
        (t ^ (s - 1 - (m : ℝ) / 2) • heatSemigroup R t))
      (fun t ↦ cfc (p := IsSelfAdjoint)
        (fun x ↦ ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma s)⁻¹ *
          (t ^ (s - 1 - (m : ℝ) / 2) * heatKernelFn t x)) R) (Ioi (0 : ℝ)) := by
    intro t (ht : 0 < t)
    dsimp only
    rw [heatSemigroup_def, smul_smul,
      ← cfc_const_mul _ _ R ((continuousOn_heatKernelFn ht).mono fun x hx ↦ (hsub hx).1)]
    refine cfc_congr fun x _ ↦ ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrewrite, ← cfc_setIntegral measurableSet_Ioi
    (fun t x ↦ ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma s)⁻¹ *
      (t ^ (s - 1 - (m : ℝ) / 2) * heatKernelFn t x))
    (fun t ↦ ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma s)⁻¹ *
      (t ^ (s - 1 - (m : ℝ) / 2) * Real.exp (-t * ellB))) R ?_ ?_ ?_ hR_sa,
    ← cfc_smul (dimensionalConstant m s) (rpowInvFn (s - (m : ℝ) / 2)) R
      ((continuousOn_rpowInvFn hsm_pos.le).mono fun x hx ↦ (hsub hx).1)]
  · refine cfc_congr fun x hx ↦ ?_
    have hxIcc := hsub hx
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hxpos
    · simp [heatKernelFn_zero, rpowInvFn_zero _ hsm_pos.ne']
    · have hcongr_t : Set.EqOn
          (fun t : ℝ ↦ ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma s)⁻¹ *
            (t ^ (s - 1 - (m : ℝ) / 2) * heatKernelFn t x))
          (fun t : ℝ ↦ ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma s)⁻¹ *
            (t ^ ((s - (m : ℝ) / 2) - 1) * Real.exp (-t * x⁻¹))) (Ioi (0 : ℝ)) := by
        intro t _
        dsimp only
        rw [heatKernelFn_of_ne_zero t hxpos.ne', div_eq_mul_inv (-t) x,
          show s - 1 - (m : ℝ) / 2 = s - (m : ℝ) / 2 - 1 by ring]
      have hsch := schwinger_rpow_identity hsm_pos (inv_pos.mpr hxpos)
      have hG : Real.Gamma (s - (m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hsm_pos).ne'
      have hint_eq : ∫ t in Ioi (0 : ℝ), t ^ (s - (m : ℝ) / 2 - 1) * Real.exp (-t * x⁻¹) =
          Real.Gamma (s - (m : ℝ) / 2) * (x⁻¹) ^ (-(s - (m : ℝ) / 2)) := by
        rw [hsch, ← mul_assoc, mul_inv_cancel₀ hG, one_mul]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_t, integral_const_mul, hint_eq,
        rpowInvFn_def, Real.inv_rpow hxpos.le, ← Real.rpow_neg hxpos.le, neg_sub,
        dimensionalConstant_def, smul_eq_mul]
      have h4pi : (4 * Real.pi) ^ (-(m : ℝ) / 2) = ((4 * Real.pi) ^ ((m : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg (by positivity)]
        congr 1
        ring
      have hexp_x : -((m : ℝ) / 2 - s) = s - (m : ℝ) / 2 := by ring
      rw [h4pi, hexp_x]
      have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
      have hpow4 : (4 * Real.pi) ^ ((m : ℝ) / 2) ≠ 0 := by positivity
      field_simp
  · refine continuousOn_const.mul ((ContinuousOn.rpow_const
      (s := Ioi (0 : ℝ) ×ˢ spectrum ℝ R) continuous_fst.continuousOn
      fun p hp ↦ Or.inl (ne_of_gt hp.1)).mul ?_)
    exact continuousOn_heatKernelFn_prod.mono fun p hp ↦ ⟨hp.1, (hsub hp.2).1⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) x hx
    have hxIcc := hsub hx
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg ht.le _) (heatKernelFn_nonneg t x)))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (heatKernelFn_le_exp_gap hellB ht.le hxIcc.1 hxIcc.2) (Real.rpow_nonneg ht.le _))
      (by positivity)
  · have hcongr_b : EqOn
        (fun t : ℝ ↦ ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma s)⁻¹ *
          (t ^ (s - (m : ℝ) / 2 - 1) * Real.exp (-t * ellB)))
        (fun t : ℝ ↦ ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma s)⁻¹ *
          (t ^ (s - 1 - (m : ℝ) / 2) * Real.exp (-t * ellB))) (Ioi (0 : ℝ)) := by
      intro t _
      rw [show s - (m : ℝ) / 2 - 1 = s - 1 - (m : ℝ) / 2 by ring]
    exact (IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_exp_neg_mul_Ioi hsm_pos hellB).const_mul _)
      hcongr_b measurableSet_Ioi).hasFiniteIntegral

/-- Critical Riesz exponent scaling (`prop:critical-riesz-exponent`,
`eq:T-critical-general`, `eq:T-critical-three`): at $s = s_*(m) = 1 + m/2$,
$T_{m, s_*(m)}(L_B) = \frac{1}{(4\pi)^{m/2} \Gamma(1 + m/2)} L_B^{-1}$, and for $m = 3$,
$T_{3, 5/2}(L_B) = \frac{1}{6\pi^2} L_B^{-1}$. -/
theorem critical_riesz_exponent_eq (m : ℕ) {R : H →L[ℂ] H} {ellB : ℝ}
    (hellB : 0 < ellB) (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R)
    (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1) :
    transverseReductionOp m (criticalRieszExponent m) R =
      ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma (1 + (m : ℝ) / 2))⁻¹ • R ∧
      transverseReductionOp 3 (5 / 2) R = (6 * Real.pi ^ 2)⁻¹ • R := by
  refine ⟨?_, ?_⟩
  · have hs : (m : ℝ) / 2 < criticalRieszExponent m := by
      rw [criticalRieszExponent_def]
      linarith
    rw [(general_codimension_reduction m hellB hs hR_sa hR_nonneg hR_le).1,
      criticalRieszExponent_def, add_sub_cancel_right, invPower_one_eq hR_sa,
      dimensionalConstant_def, add_sub_cancel_right, Real.Gamma_one]
    have h4pi : (4 * Real.pi) ^ (-(m : ℝ) / 2) = ((4 * Real.pi) ^ ((m : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg (by positivity)]
      congr 1
      ring
    rw [h4pi, one_div, mul_inv]
  · have hs3 : ((3 : ℕ) : ℝ) / 2 < (5 / 2 : ℝ) := by norm_num
    rw [(general_codimension_reduction 3 hellB hs3 hR_sa hR_nonneg hR_le).1,
      dimensionalConstant_three_five_half, show (5 / 2 : ℝ) - ((3 : ℕ) : ℝ) / 2 = 1 by norm_num,
      invPower_one_eq hR_sa, one_div]

/-! ### 5. Auxiliary Integer-Order Lift and Four-Dimensional Reduction -/

/-- Auxiliary integer-order lift (`prop:auxiliary-integer-lift`, `eq:auxiliary-lift-limit`,
`eq:LM-fivehalf-from-cubic`): for a positive self-adjoint operator $A \ge \ell I$ ($\ell > 0$) and
any integrable normalized one-dimensional mollifier $\rho$,
$\lim_{\delta \to 0^+} \langle S_\delta F, \widetilde A^{-3} S_\delta G \rangle
= \frac{3}{16} \langle F, A^{-5/2} G \rangle$, and $T_{1,3}(A) = \frac{3}{16} A^{-5/2}$. -/
theorem auxiliary_integer_lift {A : H →L[ℂ] H} {ell : ℝ}
    (hell : 0 < ell) (hA_sa : IsSelfAdjoint A) (hA_nonneg : 0 ≤ A)
    (hA_le : A ≤ (ell⁻¹ : ℂ) • 1) :
    transverseReductionOp 1 3 A = (3 / 16 : ℝ) • invPower A (5 / 2) ∧
      ∀ {ρ : EuclideanSpace ℝ (Fin 1) → ℝ}, Integrable ρ → (∫ z, ρ z = 1) →
        ∀ F G : H, Tendsto (fun δ ↦ mollifiedBraneQuadraticForm 1 3 A ρ δ F G)
          (𝓝[>] (0 : ℝ)) (𝓝 (((3 / 16 : ℝ) : ℂ) * ⟪F, invPower A (5 / 2) G⟫)) := by
  have hs13 : ((1 : ℕ) : ℝ) / 2 < (3 : ℝ) := by norm_num
  have hop : transverseReductionOp 1 3 A = (3 / 16 : ℝ) • invPower A (5 / 2) := by
    rw [(general_codimension_reduction 1 hell hs13 hA_sa hA_nonneg hA_le).1,
      dimensionalConstant_one_three]
    norm_num
  refine ⟨hop, ?_⟩
  intro ρ hρ_int hρ_norm F G
  have hlim := canonical_transverse_restriction 1 hell hs13 hA_sa hA_nonneg hA_le hρ_int hρ_norm F G
  rw [hop, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right] at hlim
  exact hlim

/-- Combined four-dimensional scalar transverse integral (`eq:combined-four-dimensional-reduction`,
`eq:two-step-reduction-chain`):
$\int_{\mathbb{R}^3} \frac{d^3 q}{(2\pi)^3} \int_{\mathbb{R}} \frac{dp}{2\pi}
(\lambda + |q|^2 + p^2)^{-3} = \frac{1}{32\pi^2 \lambda}$ for $\lambda > 0$. -/
theorem combined_four_dimensional_scalar_reduction {lam : ℝ} (hlam : 0 < lam) :
    ∫ q : EuclideanSpace ℝ (Fin 3), ∫ p : EuclideanSpace ℝ (Fin 1),
      ((2 * Real.pi) ^ 3)⁻¹ * (2 * Real.pi)⁻¹ * (lam + ‖q‖ ^ 2 + ‖p‖ ^ 2) ^ (-3 : ℝ) =
        (32 * Real.pi ^ 2)⁻¹ * lam⁻¹ := by
  have hs13 : ((1 : ℕ) : ℝ) / 2 < (3 : ℝ) := by norm_num
  have hinner : ∀ q : EuclideanSpace ℝ (Fin 3),
      ∫ p : EuclideanSpace ℝ (Fin 1),
        ((2 * Real.pi) ^ 3)⁻¹ * (2 * Real.pi)⁻¹ * (lam + ‖q‖ ^ 2 + ‖p‖ ^ 2) ^ (-3 : ℝ) =
      (3 / 16 : ℝ) * (((2 * Real.pi) ^ 3)⁻¹ * (lam + ‖q‖ ^ 2) ^ (-(5 / 2 : ℝ))) := by
    intro q
    have hq_pos : 0 < lam + ‖q‖ ^ 2 := by positivity
    have hrew : (fun p : EuclideanSpace ℝ (Fin 1) ↦
        ((2 * Real.pi) ^ 3)⁻¹ * (2 * Real.pi)⁻¹ * (lam + ‖q‖ ^ 2 + ‖p‖ ^ 2) ^ (-3 : ℝ)) =
        fun p ↦ ((2 * Real.pi) ^ 3)⁻¹ *
          (((2 * Real.pi) ^ 1)⁻¹ * ((lam + ‖q‖ ^ 2) + ‖p‖ ^ 2) ^ (-3 : ℝ)) := by
      ext p
      rw [pow_one]
      ring
    rw [hrew, integral_const_mul, transverse_momentum_integral 1 hs13 hq_pos,
      dimensionalConstant_one_three]
    norm_num
    ring
  simp_rw [hinner]
  rw [integral_const_mul, transverse_momentum_integral_three_five_half hlam]
  ring

/-- Combined four-dimensional operator reduction (`eq:combined-four-dimensional-reduction`,
`eq:two-step-reduction-chain`):
$\int_{\mathbb{R}^3} \frac{d^3 q}{(2\pi)^3} \int_{\mathbb{R}} \frac{dp}{2\pi}
(L_B + |q|^2 + p^2)^{-3} = \frac{1}{32\pi^2} L_B^{-1}$ and
$\frac{16}{3} T_{1,3}(R) = R^{5/2}$, $T_{3,5/2}(R) = \frac{1}{6\pi^2} R$. -/
theorem combined_four_dimensional_operator_reduction {R : H →L[ℂ] H} {ellB : ℝ}
    (hellB : 0 < ellB) (hR_sa : IsSelfAdjoint R) (hR_nonneg : 0 ≤ R)
    (hR_le : R ≤ (ellB⁻¹ : ℂ) • 1) :
    (∫ q : EuclideanSpace ℝ (Fin 3), ∫ p : EuclideanSpace ℝ (Fin 1),
        (((2 * Real.pi) ^ 3)⁻¹ * (2 * Real.pi)⁻¹) •
          shiftedResolventPower R (‖q‖ ^ 2 + ‖p‖ ^ 2) 3) =
      (32 * Real.pi ^ 2)⁻¹ • R ∧
      (16 / 3 : ℝ) • transverseReductionOp 1 3 R = invPower R (5 / 2) ∧
      transverseReductionOp 3 (5 / 2) R = (6 * Real.pi ^ 2)⁻¹ • R := by
  have hs13 : ((1 : ℕ) : ℝ) / 2 < (3 : ℝ) := by norm_num
  have h13 : transverseReductionOp 1 3 R = (3 / 16 : ℝ) • invPower R (5 / 2) :=
    (auxiliary_integer_lift hellB hR_sa hR_nonneg hR_le).1
  have h352 : transverseReductionOp 3 (5 / 2) R = (6 * Real.pi ^ 2)⁻¹ • R :=
    (critical_riesz_exponent_eq 3 hellB hR_sa hR_nonneg hR_le).2
  refine ⟨?_, ?_, h352⟩
  · have hsub := spectrum_subset_Icc_of_nonneg_le hR_nonneg hR_le
    have hinner : ∀ q : EuclideanSpace ℝ (Fin 3),
        (∫ p : EuclideanSpace ℝ (Fin 1),
          (((2 * Real.pi) ^ 3)⁻¹ * (2 * Real.pi)⁻¹) •
            shiftedResolventPower R (‖q‖ ^ 2 + ‖p‖ ^ 2) 3) =
        (3 / 16 : ℝ) • (((2 * Real.pi) ^ 3)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) (5 / 2)) := by
      intro q
      have hrew : (fun p : EuclideanSpace ℝ (Fin 1) ↦
          (((2 * Real.pi) ^ 3)⁻¹ * (2 * Real.pi)⁻¹) •
            shiftedResolventPower R (‖q‖ ^ 2 + ‖p‖ ^ 2) 3) =
          fun p ↦ cfc (p := IsSelfAdjoint)
            (fun x ↦ ((2 * Real.pi) ^ 3)⁻¹ * ((2 * Real.pi) ^ 1)⁻¹ *
              shiftedInvRpow (‖q‖ ^ 2 + ‖p‖ ^ 2) 3 x) R := by
        ext p
        rw [shiftedResolventPower_def, pow_one,
          ← cfc_const_mul _ _ R
            ((continuousOn_shiftedInvRpow (qNormSq := ‖q‖ ^ 2 + ‖p‖ ^ 2)
              (by positivity) (by norm_num)).mono fun x hx ↦ (hsub hx).1)]
      rw [hrew, ← cfc_integral
        (fun p x ↦ ((2 * Real.pi) ^ 3)⁻¹ * ((2 * Real.pi) ^ 1)⁻¹ *
          shiftedInvRpow (‖q‖ ^ 2 + ‖p‖ ^ 2) 3 x)
        (fun p ↦ ((2 * Real.pi) ^ 3)⁻¹ * ((2 * Real.pi) ^ 1)⁻¹ *
          (ellB + ‖q‖ ^ 2 + ‖p‖ ^ 2) ^ (-3 : ℝ)) R ?_ ?_ ?_ hR_sa,
        shiftedResolventPower_def, smul_smul,
        ← cfc_const_mul ((3 / 16 : ℝ) * ((2 * Real.pi) ^ 3)⁻¹) _ R
          ((continuousOn_shiftedInvRpow (qNormSq := ‖q‖ ^ 2)
            (sq_nonneg _) (by norm_num)).mono fun x hx ↦ (hsub hx).1)]
      · refine cfc_congr fun x hx ↦ ?_
        have hxIcc := hsub hx
        rcases eq_or_lt_of_le hxIcc.1 with rfl | hxpos
        · simp [shiftedInvRpow_zero_right _ _ (by norm_num : (3 : ℝ) ≠ 0),
            shiftedInvRpow_zero_right _ _ (by norm_num : (5 / 2 : ℝ) ≠ 0)]
        · have hx1 : x = (x⁻¹)⁻¹ := (inv_inv x).symm
          have hcongr_p : (fun p : EuclideanSpace ℝ (Fin 1) ↦
              ((2 * Real.pi) ^ 3)⁻¹ * ((2 * Real.pi) ^ 1)⁻¹ *
                shiftedInvRpow (‖q‖ ^ 2 + ‖p‖ ^ 2) 3 x) =
              fun p ↦ ((2 * Real.pi) ^ 3)⁻¹ *
                (((2 * Real.pi) ^ 1)⁻¹ * ((x⁻¹ + ‖q‖ ^ 2) + ‖p‖ ^ 2) ^ (-3 : ℝ)) := by
            ext p
            conv_lhs => rw [hx1]
            rw [shiftedInvRpow_inv_eq (inv_pos.mpr hxpos) (by positivity), pow_one, ← add_assoc,
              mul_assoc]
          rw [hcongr_p, integral_const_mul,
            transverse_momentum_integral 1 hs13 (by positivity : 0 < x⁻¹ + ‖q‖ ^ 2),
            dimensionalConstant_one_three]
          conv_rhs => rw [hx1]
          rw [shiftedInvRpow_inv_eq (inv_pos.mpr hxpos) (sq_nonneg _)]
          norm_num
          ring
      · refine continuousOn_const.mul ?_
        simp only [shiftedInvRpow_def]
        refine (continuous_snd.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn.mul ?_
        refine ContinuousOn.rpow_const
          (continuous_const.add
            ((continuous_const.add (continuous_fst.norm.pow 2)).mul continuous_snd)).continuousOn
          fun p hp ↦ Or.inl ?_
        have hx0 : 0 ≤ p.2 := (hsub hp.2).1
        have hmul : 0 ≤ (‖q‖ ^ 2 + ‖p.1‖ ^ 2) * p.2 := mul_nonneg (by positivity) hx0
        linarith
      · refine Eventually.of_forall fun p x hx ↦ ?_
        have hxIcc := hsub hx
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (shiftedInvRpow_nonneg (by positivity) hxIcc.1))]
        have hgap := shiftedInvRpow_le_gap hellB (by positivity : 0 ≤ ‖q‖ ^ 2 + ‖p‖ ^ 2)
          (by norm_num : (0 : ℝ) < 3) hxIcc.1 hxIcc.2
        have hadd : ellB + (‖q‖ ^ 2 + ‖p‖ ^ 2) = ellB + ‖q‖ ^ 2 + ‖p‖ ^ 2 := by ring
        rw [hadd] at hgap
        exact mul_le_mul_of_nonneg_left hgap (by positivity)
      · have hrew_b : (fun p : EuclideanSpace ℝ (Fin 1) ↦
            ((2 * Real.pi) ^ 3)⁻¹ * ((2 * Real.pi) ^ 1)⁻¹ *
              (ellB + ‖q‖ ^ 2 + ‖p‖ ^ 2) ^ (-3 : ℝ)) =
            fun p ↦ (((2 * Real.pi) ^ 3)⁻¹ * ((2 * Real.pi) ^ 1)⁻¹) *
              ((ellB + ‖q‖ ^ 2) + ‖p‖ ^ 2) ^ (-3 : ℝ) := by
          ext p
          ring
        rw [hrew_b]
        exact ((integrable_shifted_rpow_euclidean 1 hs13
          (by positivity : 0 < ellB + ‖q‖ ^ 2)).const_mul _).hasFiniteIntegral
    simp_rw [hinner]
    rw [integral_smul, ← transverseReductionOp_def, h352, smul_smul]
    congr 1
    ring
  · rw [h13, smul_smul]
    norm_num

end Operators

end Papers.arxiv_2605_06693
