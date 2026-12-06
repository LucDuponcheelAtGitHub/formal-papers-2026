module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11011.QuantumModularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# All-Orders Asymptotic Expansions and Strong Quantum Modularity

This module establishes the all-orders asymptotic power series expansions of the partial theta
series $\vartheta_\psi(w)$, the dilated series $\Theta(\tau) = \vartheta_\psi(2\tau)$, and the
lower-half-plane Eichler integral $E(z)$ at every rational cusp $\alpha \in \mathbb{Q}$ inside
arbitrary non-tangential Stolz cones, together with all-orders compatibility with the Taylor series
of the obstruction cocycles $r_{\gamma,\psi}$ and $R_{\delta,\psi}$ on $\mathbb{R}$.

## Main declarations

- `Papers.«arxiv-2606.11011».varthetaPsiAsympCoeff`,
  `Papers.«arxiv-2606.11011».thetaAsympCoeff`:
  exact asymptotic Taylor coefficients of $\vartheta_\psi$ and $\Theta$ at every
  $\alpha \in \mathbb{Q}$, agreeing at $n = 0$ with `varthetaPsiRat α` and `thetaRat α`.
- `Papers.«arxiv-2606.11011».isBigO_varthetaPsi_asymptotic_cone`,
  `Papers.«arxiv-2606.11011».isBigO_thetaUpper_asymptotic_cone`,
  `Papers.«arxiv-2606.11011».isBigO_varthetaPsi_asymptotic_vertical`,
  `Papers.«arxiv-2606.11011».isBigO_thetaUpper_asymptotic_vertical`:
  all-orders asymptotic power series expansions of $\vartheta_\psi$ and $\Theta$ at every
  $\alpha \in \mathbb{Q}$ in any upper Stolz cone and along vertical rays.
- `Papers.«arxiv-2606.11011».isBigO_eichlerLower_asymptotic_cone`:
  all-orders asymptotic expansion of the lower-half-plane Eichler integral $E(z)$ at every
  $\alpha \in \mathbb{Q}$ in any lower Stolz cone, with identical coefficients.
- `Papers.«arxiv-2606.11011».isBigO_RDeltaPsi_taylor`,
  `Papers.«arxiv-2606.11011».strong_quantum_modularity_theta_all_orders`:
  all-orders matching of the Taylor polynomial of $R_{\delta,\psi}$ at $\alpha \in \mathbb{Q}$
  ($\delta_{1,0}\alpha + \delta_{1,1} \neq 0$) with the weight-$1/2$ slashed asymptotic series of
  $\Theta$ under $\delta \in \Gamma_\Theta$.

## Source correspondence

Completes the full strong quantum modularity assertions in Section 6 (lines 1025--1029 and
Theorem 3, lines 1080--1109) of `ABDGL_joint_final.tex` by upgrading the 0-th order
Stolz-cone limits in `Papers.«arxiv-2606.11011».QuantumBoundaryLimits` and
`Papers.«arxiv-2606.11011».QuantumCocycleRegularity` to all-orders asymptotic power series
expansions.
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory Real Set
  Topology UpperHalfPlane
open scoped ContDiff MatrixGroups ModularGroup Real

namespace Papers.arxiv_2606_11011

/-! ### 1. Rational cusp ray regularity and Taylor expansion on `im z ≤ 0` -/

private lemma rpow_mul_exp_inv_le_const_rat (m : ℕ) {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht : 0 < t) :
    t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / t) * t ^ (-(1 / 2 : ℝ) - (m : ℝ)) ≤
      (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2) := by
  have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
  have hrpow_combine : t ^ (-(3 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - (m : ℝ)) = (t ^ (m + 2))⁻¹ := by
    rw [← Real.rpow_add ht, show -(3 / 2 : ℝ) + (-(1 / 2 : ℝ) - (m : ℝ)) = -((m + 2 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [mul_right_comm, hrpow_combine, neg_div, Real.exp_neg, ← mul_inv, ← one_div,
    div_le_iff₀ (mul_pos (pow_pos ht _) (Real.exp_pos (c₀ / t)))]
  let u : ℝ := c₀ / (((m + 2 : ℕ) : ℝ) * t)
  have hpow_le : u ^ (m + 2) ≤ Real.exp (c₀ / t) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u)
      (m + 2)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; field_simp [hm_pos.ne', ht.ne'])
  have h1 : ((((m + 2 : ℕ) : ℝ) / c₀) * t * u) ^ (m + 2) = 1 := by
    rw [show (((m + 2 : ℕ) : ℝ) / c₀) * t * u = 1 by
      dsimp [u]; field_simp [hc₀.ne', hm_pos.ne', ht.ne'], one_pow]
  calc (1 : ℝ)
      = ((((m + 2 : ℕ) : ℝ) / c₀) * t * u) ^ (m + 2) := h1.symm
    _ = (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2) * t ^ (m + 2) * u ^ (m + 2) := by
          rw [mul_pow, mul_pow]
    _ ≤ (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2) * t ^ (m + 2) * Real.exp (c₀ / t) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2) * (t ^ (m + 2) * Real.exp (c₀ / t)) := by ring

private lemma rpow_neg_exp_inv_le_const_rat (p : ℝ) {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht : 0 < t)
    (hp : 0 < p) :
    t ^ (-p) * Real.exp (-c₀ / t) ≤ (p / c₀) ^ p := by
  have hrpow : t ^ (-p) = (t ^ p)⁻¹ := Real.rpow_neg ht.le p
  rw [hrpow, neg_div, Real.exp_neg, ← mul_inv, ← one_div,
    div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos ht p) (Real.exp_pos (c₀ / t)))]
  let u : ℝ := c₀ / (p * t)
  have hu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpow : u ^ p ≤ Real.exp (c₀ / t) := by
    calc u ^ p ≤ (Real.exp u) ^ p := Real.rpow_le_rpow (by positivity) hu hp.le
      _ = Real.exp (u * p) := (Real.exp_mul u p).symm
      _ = Real.exp (c₀ / t) := by dsimp [u]; congr 1; field_simp [hp.ne', ht.ne']
  have h1 : ((p / c₀) * t * u) ^ p = 1 := by
    rw [show (p / c₀) * t * u = 1 by dsimp [u]; field_simp [hc₀.ne', hp.ne', ht.ne'],
      Real.one_rpow]
  calc (1 : ℝ) = ((p / c₀) * t * u) ^ p := h1.symm
    _ = (p / c₀) ^ p * t ^ p * u ^ p := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ (p / c₀) ^ p * t ^ p * Real.exp (c₀ / t) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (p / c₀) ^ p * (t ^ p * Real.exp (c₀ / t)) := by ring

private lemma thetaShadowPsi_cusp_vertical_bound_rat (α : ℚ) :
    ∃ C > 0, ∃ c₀ > 0, ∃ δ > 0, ∀ t ∈ Ioc (0 : ℝ) δ,
      ‖thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / t) := by
  obtain ⟨C, hC, c₀, hc₀, δ, hδ, hbd⟩ := thetaShadowPsi_cusp_approach_bound_rat α one_pos
  refine ⟨C, hC, c₀, hc₀, δ, hδ, fun t ht ↦ ?_⟩
  have h1 := hbd ((α : ℂ) + (t : ℂ) * Complex.I) (by simp [ht.1]) (by simp [ht.2])
    (by simp [ht.1.le])
  simpa using h1

private lemma integrableOn_norm_rat_cusp_ray_mul_rpow (α : ℚ) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦
      ‖thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ) - (m : ℝ)))
      (Ioi 0) := by
  obtain ⟨C_v, hC_v, c₀, hc₀, δ, hδ, hvert⟩ := thetaShadowPsi_cusp_vertical_bound_rat α
  let δ₀ : ℝ := min δ (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (by norm_num)
  obtain ⟨C_i, hC_i, hinf⟩ := norm_thetaShadowPsi_le_of_le_im hδ₀
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      ‖thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ) - (m : ℝ)))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht
    exact (((continuousAt_thetaShadowPsi_ray (α : ℂ) (by simp [ht_pos])).norm).mul
      (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl ht_pos.ne'))).continuousWithinAt
  rw [show Ioi (0 : ℝ) = Ioc 0 δ₀ ∪ Ioi δ₀ by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h ↦ le_or_gt t δ₀ |>.imp (fun hle ↦ ⟨h, hle⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := C_v * (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2))
        (hs := measure_Ioc_lt_top.ne)).mono' (hmeas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.1.le _))]
    have h1 := mul_le_mul_of_nonneg_right (hvert t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
      (Real.rpow_nonneg ht.1.le (-(1 / 2 : ℝ) - (m : ℝ)))
    calc ‖thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ) - (m : ℝ))
        ≤ (C_v * t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / t)) * t ^ (-(1 / 2 : ℝ) - (m : ℝ)) := h1
      _ = C_v * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / t) * t ^ (-(1 / 2 : ℝ) - (m : ℝ))) := by
          ring
      _ ≤ C_v * (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2) :=
          mul_le_mul_of_nonneg_left (rpow_mul_exp_inv_le_const_rat m hc₀ ht.1) hC_v.le
  · let K₁ : ℝ := C_i * δ₀ ^ (-(1 / 2 : ℝ) - (m : ℝ))
    refine (((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).mono_set
        (Ioi_subset_Ioi hδ₀.le)).const_mul K₁).mono'
      (hmeas.mono_set (Ioi_subset_Ioi hδ₀.le))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht_δ : δ₀ < t := ht; have ht_pos : 0 < t := lt_trans hδ₀ ht_δ
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht_pos.le _))]
    have hθ_le : ‖thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_i * Real.exp (-(Real.pi / 8) * t) :=
      (hinf ((α : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)).trans_eq
        (by simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
            ring_nf)
    exact (mul_le_mul hθ_le (Real.rpow_le_rpow_of_nonpos hδ₀ ht_δ.le
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith))
      (Real.rpow_nonneg ht_pos.le _) (by positivity)).trans_eq (by dsimp [K₁]; ring)

private noncomputable def eichlerRatRay (α : ℚ) (m : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
    ((α : ℂ) + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I

private lemma eichlerRayIntegral_rat_eq (α : ℚ) (z : ℂ) :
    eichlerRayIntegral (α : ℂ) z =
      ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * eichlerRatRay α 0 z := by
  simp [eichlerRayIntegral_def, eichlerRatRay]

private lemma aestronglyMeasurable_eichlerRatRay (α : ℚ) (m : ℕ) {z : ℂ} (hz : z.im ≤ 0) :
    AEStronglyMeasurable (fun t : ℝ ↦ thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
      ((α : ℂ) + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I)
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
  have ht_pos : 0 < t := ht
  have hcpow : ContinuousAt (fun s : ℝ ↦
      ((α : ℂ) + (s : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ) - (m : ℂ))) t :=
    ContinuousAt.comp (f := fun s : ℝ ↦ (α : ℂ) + (s : ℂ) * Complex.I - z)
      (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
      (by fun_prop : Continuous _).continuousAt
  exact (((continuousAt_thetaShadowPsi_ray (α : ℂ) (by simp [ht_pos])).mul hcpow).mul
    continuousAt_const).continuousWithinAt

private lemma norm_eichlerRatRay_integrand_le (α : ℚ) (m : ℕ) {z : ℂ} (hz : z.im ≤ 0) {t : ℝ}
    (ht : 0 < t) :
    ‖thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
      ((α : ℂ) + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I‖ ≤
      ‖thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ) - (m : ℝ)) := by
  let u := (α : ℂ) + (t : ℂ) * Complex.I - z
  have him : t ≤ u.im := by simp [u]; linarith
  have hge : t ≤ ‖u‖ := (him.trans (le_abs_self _)).trans (Complex.abs_im_le_norm _)
  have hne : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ht hge)
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul,
    show -(1 / 2 : ℂ) - (m : ℂ) = ((-(1 / 2 : ℝ) - (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_real hne]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht hge
    (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)) (norm_nonneg _)

private lemma continuousOn_eichlerRatRay_closedLowerHalfPlane (α : ℚ) (m : ℕ) :
    ContinuousOn (eichlerRatRay α m) {z : ℂ | z.im ≤ 0} := by
  refine continuousOn_of_dominated
    (fun z hz ↦ aestronglyMeasurable_eichlerRatRay α m hz)
    (fun z hz ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      norm_eichlerRatRay_integrand_le α m hz ht)
    (integrableOn_norm_rat_cusp_ray_mul_rpow α m) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz ↦ ?_
  have ht_pos : 0 < t := ht; have hz_le : z.im ≤ 0 := hz
  exact ((continuousAt_const.mul (ContinuousAt.comp
    (f := fun w : ℂ ↦ (α : ℂ) + (t : ℂ) * Complex.I - w)
    (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
    (by fun_prop : Continuous _).continuousAt)).mul continuousAt_const).continuousWithinAt

private lemma hasDerivAt_eichlerRatRay_real (α : ℚ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ eichlerRatRay α m (y : ℂ))
      ((1 / 2 + (m : ℂ)) * eichlerRatRay α (m + 1) (x : ℂ)) x := by
  let G : ℝ → ℝ → ℂ := fun y t ↦ thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
    ((α : ℂ) + (t : ℂ) * Complex.I - (y : ℂ)) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I
  let F' : ℝ → ℝ → ℂ := fun y t ↦ (1 / 2 + (m : ℂ)) *
    (thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
      ((α : ℂ) + (t : ℂ) * Complex.I - (y : ℂ)) ^ (-(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ)) *
      Complex.I)
  have hF_int : IntegrableOn (G x) (Ioi 0) :=
    (integrableOn_norm_rat_cusp_ray_mul_rpow α m).mono'
      (aestronglyMeasurable_eichlerRatRay α m (by simp))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        norm_eichlerRatRay_integrand_le α m (by simp) ht)
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ y ∈ (univ : Set ℝ),
      HasDerivAt (G · t) (F' y t) y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ ↦ by
      have ht_pos : 0 < t := ht
      have hslit : (α : ℂ) + (t : ℂ) * Complex.I - (y : ℂ) ∈ Complex.slitPlane :=
        Or.inr (by simp [ht_pos.ne'])
      have hsub : HasDerivAt (fun u : ℝ ↦ (α : ℂ) + (t : ℂ) * Complex.I - (u : ℂ)) (-1) y :=
        (Complex.ofRealCLM.hasDerivAt.neg.const_add _).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ (sub_eq_add_neg _ _).symm) |>.congr_deriv (by simp)
      have hc_d : HasDerivAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ) - (m : ℂ)))
          ((-(1 / 2 : ℂ) - (m : ℂ)) *
            ((α : ℂ) + (t : ℂ) * Complex.I - (y : ℂ)) ^ (-(1 / 2 : ℂ) - (m : ℂ) - 1))
          ((α : ℂ) + (t : ℂ) * Complex.I - (y : ℂ)) := by
        simpa using (hasDerivAt_id _).cpow_const hslit
      refine (((hc_d.comp y hsub).const_mul
        (thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I))).mul_const Complex.I).congr_deriv ?_
      dsimp [F']
      rw [show -(1 / 2 : ℂ) - (m : ℂ) - 1 = -(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ) by
        push_cast; ring]
      ring
  have h_bd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ y ∈ (univ : Set ℝ),
      ‖F' y t‖ ≤ (1 / 2 + (m : ℝ)) *
        (‖thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ *
          t ^ (-(1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ ↦ by
      dsimp [F']
      rw [norm_mul, show ‖(1 / 2 : ℂ) + (m : ℂ)‖ = 1 / 2 + (m : ℝ) by
        rw [show (1 / 2 : ℂ) + (m : ℂ) = ((1 / 2 + (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      exact mul_le_mul_of_nonneg_left
        (norm_eichlerRatRay_integrand_le α (m + 1) (by simp) ht) (by positivity)
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall fun y ↦ aestronglyMeasurable_eichlerRatRay α m (by simp))
    hF_int ((aestronglyMeasurable_eichlerRatRay α (m + 1) (by simp)).const_mul _)
    h_bd ((integrableOn_norm_rat_cusp_ray_mul_rpow α (m + 1)).const_mul _) h_diff
  simpa [F', integral_const_mul, eichlerRatRay, G] using hd

private lemma contDiff_eichlerRatRay_real (α : ℚ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ eichlerRatRay α m (x : ℂ)) := by
  have hcd (n : ℕ) : ∀ k : ℕ, ContDiff ℝ n (fun x : ℝ ↦ eichlerRatRay α k (x : ℂ)) := by
    induction n with
    | zero =>
      intro k
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_eichlerRatRay_real α k x).continuousAt)
    | succ n ih =>
      intro k; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_eichlerRatRay_real α k x).differentiableAt, by simp, ?_⟩
      rw [show deriv (fun x : ℝ ↦ eichlerRatRay α k (x : ℂ)) =
          fun x : ℝ ↦ (1 / 2 + (k : ℂ)) * eichlerRatRay α (k + 1) (x : ℂ) from
        funext fun x ↦ (hasDerivAt_eichlerRatRay_real α k x).deriv]
      exact contDiff_const.mul (ih (k + 1))
  exact contDiff_infty.mpr fun n ↦ hcd n m

/-- Smoothness ($C^\infty$) of $x \mapsto \mathrm{eichlerRayIntegral}(\alpha, x)$ on $\mathbb{R}$
for every $\alpha \in \mathbb{Q}$. -/
theorem contDiff_eichlerRayIntegral_rat_real (α : ℚ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ eichlerRayIntegral (α : ℂ) (x : ℂ)) := by
  have heq : (fun x : ℝ ↦ eichlerRayIntegral (α : ℂ) (x : ℂ)) =
      fun x : ℝ ↦ ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * eichlerRatRay α 0 (x : ℂ) :=
    funext fun x ↦ eichlerRayIntegral_rat_eq α (x : ℂ)
  rw [heq]; exact contDiff_const.mul (contDiff_eichlerRatRay_real α 0)

private lemma iteratedDeriv_eichlerRatRay_real (α : ℚ) (n k : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ eichlerRatRay α k (y : ℂ)) x =
      (∏ j ∈ Finset.range n, (1 / 2 + ((k + j : ℕ) : ℂ))) *
        eichlerRatRay α (k + n) (x : ℂ) := by
  induction n generalizing k x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (fun y : ℝ ↦ eichlerRatRay α k (y : ℂ)) =
        fun y : ℝ ↦ (1 / 2 + (k : ℂ)) * eichlerRatRay α (k + 1) (y : ℂ) :=
      funext fun y ↦ (hasDerivAt_eichlerRatRay_real α k y).deriv
    have hcd : ContDiffAt ℝ n (fun y : ℝ ↦ eichlerRatRay α (k + 1) (y : ℂ)) x :=
      ((contDiff_eichlerRatRay_real α (k + 1)).of_le (by simp)).contDiffAt
    rw [hderiv_eq, show (fun y : ℝ ↦ (1 / 2 + (k : ℂ)) * eichlerRatRay α (k + 1) (y : ℂ)) =
        ((1 / 2 + (k : ℂ)) • fun y : ℝ ↦ eichlerRatRay α (k + 1) (y : ℂ)) from rfl,
      iteratedDeriv_const_smul hcd, smul_eq_mul, ih (k + 1) x, Finset.prod_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc]; ring_nf

/-- The $n$-th asymptotic power series coefficient of $\vartheta_\psi$ at a rational point
$\alpha \in \mathbb{Q}$, defined as the $n$-th Taylor coefficient of
$x \mapsto \mathrm{eichlerRayIntegral}(\alpha, x)$ at $x = \alpha$. -/
@[nolint defsWithUnderscore]
noncomputable def varthetaPsiAsympCoeff (α : ℚ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun x : ℝ ↦ eichlerRayIntegral (α : ℂ) (x : ℂ)) (α : ℝ) /
    (n.factorial : ℂ)

/-- Definitional equation for `varthetaPsiAsympCoeff`. -/
lemma varthetaPsiAsympCoeff_def (α : ℚ) (n : ℕ) :
    varthetaPsiAsympCoeff α n =
      iteratedDeriv n (fun x : ℝ ↦ eichlerRayIntegral (α : ℂ) (x : ℂ)) (α : ℝ) /
        (n.factorial : ℂ) := by
  unfold varthetaPsiAsympCoeff; rfl

private lemma varthetaPsiAsympCoeff_eq_integral (α : ℚ) (n : ℕ) :
    varthetaPsiAsympCoeff α n =
      ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
        ((∏ j ∈ Finset.range n, (1 / 2 + (j : ℂ))) / (n.factorial : ℂ)) *
        eichlerRatRay α n (α : ℂ) := by
  rw [varthetaPsiAsympCoeff_def]
  have heq : (fun x : ℝ ↦ eichlerRayIntegral (α : ℂ) (x : ℂ)) =
      fun x : ℝ ↦ ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * eichlerRatRay α 0 (x : ℂ) :=
    funext fun x ↦ eichlerRayIntegral_rat_eq α (x : ℂ)
  have hcd : ContDiffAt ℝ n (fun x : ℝ ↦ eichlerRatRay α 0 (x : ℂ)) (α : ℝ) :=
    ((contDiff_eichlerRatRay_real α 0).of_le (by simp)).contDiffAt
  rw [heq, show (fun x : ℝ ↦ ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
        eichlerRatRay α 0 (x : ℂ)) =
      (((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ •
        fun x : ℝ ↦ eichlerRatRay α 0 (x : ℂ)) from rfl,
    iteratedDeriv_const_smul hcd, smul_eq_mul, iteratedDeriv_eichlerRatRay_real α n 0 (α : ℝ)]
  simp only [Nat.zero_add, Complex.ofReal_ratCast]
  ring

/-- The $n$-th asymptotic power series coefficient of $\Theta(\tau) = \vartheta_\psi(2\tau)$ at a
rational point $\alpha \in \mathbb{Q}$. -/
@[nolint defsWithUnderscore]
noncomputable def thetaAsympCoeff (α : ℚ) (n : ℕ) : ℂ :=
  (2 : ℂ) ^ n * varthetaPsiAsympCoeff (2 * α) n

/-- Definitional equation for `thetaAsympCoeff`. -/
lemma thetaAsympCoeff_def (α : ℚ) (n : ℕ) :
    thetaAsympCoeff α n = (2 : ℂ) ^ n * varthetaPsiAsympCoeff (2 * α) n := by
  unfold thetaAsympCoeff; rfl

private lemma taylor_integral_remainder_bound (g : ℕ → ℝ → ℂ) (N : ℕ) {M : ℝ} (_hM : 0 ≤ M)
    (hcont : ∀ m ≤ N, ContinuousOn (g m) (Icc 0 1))
    (hderiv : ∀ m < N, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (g m) (g (m + 1) s) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖g N s‖ ≤ M) :
    ‖g 0 1 - ∑ n ∈ Finset.range N, g n 0 / (n.factorial : ℂ)‖ ≤ M / (N.factorial : ℝ) := by
  cases N with
  | zero =>
    simpa using hbd 1 ⟨zero_le_one, le_rfl⟩
  | succ N =>
    have hrem : ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 →
        g 0 1 - ∑ n ∈ Finset.range k, g n 0 / (n.factorial : ℂ) =
          ∫ s in (0 : ℝ)..1,
            ((((1 - s) ^ (k - 1) / ((k - 1).factorial : ℝ) : ℝ) : ℂ)) * g k s := by
      intro k hk1 hkN
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
            div_one, Nat.zero_add, Nat.sub_self, pow_zero, Complex.ofReal_one, one_mul]
          have hint : IntervalIntegrable (g 1) volume 0 1 :=
            (hcont 1 (by omega)).intervalIntegrable_of_Icc zero_le_one
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
            (hcont 0 (by omega)) (fun s hs ↦ hderiv 0 (by omega) s hs) hint).symm
        | succ k =>
          have ihk := ih (by omega) (by omega)
          let F : ℝ → ℂ := fun s ↦
            -((((1 - s) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) * g (k + 1) s)
          have hF_cont : ContinuousOn F (Icc 0 1) := by
            refine ContinuousOn.neg (ContinuousOn.mul ?_ (hcont (k + 1) (by omega)))
            exact Complex.continuous_ofReal.comp_continuousOn (by fun_prop)
          have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F
              (((((1 - s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * g (k + 1) s) -
                ((((1 - s) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) * g (k + 2) s)) s := by
            intro s hs
            have hpoly : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (k + 1) / ((k + 1).factorial : ℝ))
                (-((1 - s) ^ k / (k.factorial : ℝ))) s := by
              have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) s :=
                ((hasDerivAt_id s).const_sub (1 : ℝ)).congr_deriv (by ring)
              have h2 := ((hasDerivAt_pow (k + 1) (1 - s)).comp s h1).div_const
                (((k + 1).factorial : ℝ))
              refine h2.congr_deriv ?_
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                Nat.add_sub_cancel]
              field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
                (by positivity : (k : ℝ) + 1 ≠ 0)]
            have hpoly_c : HasDerivAt
                (fun u : ℝ ↦ (((1 - u) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ))
                ((-((1 - s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) s :=
              hpoly.ofReal_comp.congr_deriv (by push_cast; rfl)
            have hmul := (hpoly_c.mul (hderiv (k + 1) (by omega) s hs)).neg
            refine hmul.congr_deriv ?_
            push_cast; ring
          have hint1 : IntervalIntegrable
              (fun s : ℝ ↦ (((1 - s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * g (k + 1) s)
              volume 0 1 :=
            (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
              (hcont (k + 1) (by omega))).intervalIntegrable_of_Icc zero_le_one
          have hint2 : IntervalIntegrable
              (fun s : ℝ ↦ (((1 - s) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) * g (k + 2) s)
              volume 0 1 :=
            (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
              (hcont (k + 2) (by omega))).intervalIntegrable_of_Icc zero_le_one
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
            hF_deriv (hint1.sub hint2)
          rw [intervalIntegral.integral_sub hint1 hint2] at hftc
          have hF1 : F 1 = 0 := by simp [F]
          have hF0 : F 0 = -(g (k + 1) 0 / ((k + 1).factorial : ℂ)) := by
            simp [F, div_eq_mul_inv, mul_comm]
          rw [hF1, hF0, zero_sub, neg_neg] at hftc
          rw [Finset.sum_range_succ, ← sub_sub, ihk]
          simp only [Nat.add_sub_cancel] at hftc ⊢
          linear_combination hftc
    have htop := hrem (N + 1) (Nat.succ_pos N) le_rfl
    simp only [Nat.add_sub_cancel] at htop
    rw [htop]
    have hnorm_int : ‖∫ s in (0 : ℝ)..1,
        (((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖ ≤
        ∫ s in (0 : ℝ)..1, ‖(((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hint_lhs : IntervalIntegrable
        (fun s : ℝ ↦ ‖(((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖)
        volume 0 1 :=
      (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
        (hcont (N + 1) le_rfl)).intervalIntegrable_of_Icc zero_le_one |>.norm
    have hint_rhs : IntervalIntegrable
        (fun s : ℝ ↦ ((1 - s) ^ N / (N.factorial : ℝ)) * M) volume 0 1 :=
      (ContinuousOn.mul (by fun_prop) continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have hle_int : (∫ s in (0 : ℝ)..1,
          ‖(((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖) ≤
        ∫ s in (0 : ℝ)..1, ((1 - s) ^ N / (N.factorial : ℝ)) * M := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun s hs ↦ ?_
      have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      have hfac : 0 ≤ (1 - s) ^ N / (N.factorial : ℝ) :=
        div_nonneg (pow_nonneg hs0 N) (by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac]
      exact mul_le_mul_of_nonneg_left (hbd s hs) hfac
    have hval_rhs : ∫ s in (0 : ℝ)..1, ((1 - s) ^ N / (N.factorial : ℝ)) * M =
        M / ((N + 1).factorial : ℝ) := by
      have hF_d : ∀ s ∈ (univ : Set ℝ),
          HasDerivAt (fun u : ℝ ↦ -((1 - u) ^ (N + 1) / ((N + 1).factorial : ℝ)) * M)
            (((1 - s) ^ N / (N.factorial : ℝ)) * M) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) s :=
          ((hasDerivAt_id s).const_sub (1 : ℝ)).congr_deriv (by ring)
        have h2 := ((hasDerivAt_pow (N + 1) (1 - s)).comp s h1).div_const
          ((N + 1).factorial : ℝ)
        refine (h2.neg.mul_const M).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N),
          (by positivity : (N : ℝ) + 1 ≠ 0)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_d s trivial)
        hint_rhs
      rw [hftc]; simp [div_eq_mul_inv, mul_comm]
    exact hnorm_int.trans (hle_int.trans_eq hval_rhs)

/-! ### 2. Lower-half-plane asymptotic expansion at rational cusps -/

private lemma hasDerivAt_eichlerRatRay_seg (α : ℚ) (m : ℕ) {z : ℂ} (hz : z.im ≤ 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ eichlerRatRay α m ((α : ℂ) + (s : ℂ) * (z - (α : ℂ))))
      ((1 / 2 + (m : ℂ)) * (z - (α : ℂ)) *
        eichlerRatRay α (m + 1) ((α : ℂ) + (s₀ : ℂ) * (z - (α : ℂ)))) s₀ := by
  let h : ℝ → ℂ := fun s ↦ (α : ℂ) + (s : ℂ) * (z - (α : ℂ))
  let G : ℝ → ℝ → ℂ := fun s t ↦ thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
    ((α : ℂ) + (t : ℂ) * Complex.I - h s) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I
  let F' : ℝ → ℝ → ℂ := fun s t ↦ (1 / 2 + (m : ℂ)) * (z - (α : ℂ)) *
    (thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
      ((α : ℂ) + (t : ℂ) * Complex.I - h s) ^ (-(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ)) *
      Complex.I)
  have hh_im {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : (h s).im ≤ 0 := by
    simp only [h, Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, zero_add, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hs.1.le hz
  have hF_meas : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (G s) (volume.restrict (Ioi 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs₀] with s hs
    exact aestronglyMeasurable_eichlerRatRay α m (hh_im hs)
  have hF_int : IntegrableOn (G s₀) (Ioi 0) :=
    (integrableOn_norm_rat_cusp_ray_mul_rpow α m).mono'
      (aestronglyMeasurable_eichlerRatRay α m (hh_im hs₀))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        norm_eichlerRatRay_integrand_le α m (hh_im hs₀) ht)
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (G · t) (F' s t) s :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht s hs ↦ by
      have ht_pos : 0 < t := ht
      have hs_im : (h s).im ≤ 0 := hh_im hs
      have hslit : (α : ℂ) + (t : ℂ) * Complex.I - h s ∈ Complex.slitPlane :=
        Or.inr (by simp; linarith)
      have hh_d : HasDerivAt h (z - (α : ℂ)) s := by
        simpa [h] using (Complex.ofRealCLM.hasDerivAt (x := s).mul_const
          (z - (α : ℂ))).const_add (α : ℂ)
      have hsub : HasDerivAt (fun u : ℝ ↦ (α : ℂ) + (t : ℂ) * Complex.I - h u)
          (-(z - (α : ℂ))) s :=
        ((hasDerivAt_const s ((α : ℂ) + (t : ℂ) * Complex.I)).sub hh_d).congr_deriv (by simp)
      have hc_d : HasDerivAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ) - (m : ℂ)))
          ((-(1 / 2 : ℂ) - (m : ℂ)) *
            ((α : ℂ) + (t : ℂ) * Complex.I - h s) ^ (-(1 / 2 : ℂ) - (m : ℂ) - 1))
          ((α : ℂ) + (t : ℂ) * Complex.I - h s) := by
        simpa using (hasDerivAt_id _).cpow_const hslit
      refine (((hc_d.comp s hsub).const_mul
        (thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I))).mul_const Complex.I).congr_deriv ?_
      dsimp [F']
      rw [show -(1 / 2 : ℂ) - (m : ℂ) - 1 = -(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ) by
        push_cast; ring]
      ring
  have h_bd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ s ∈ Ioo (0 : ℝ) 1,
      ‖F' s t‖ ≤ (1 / 2 + (m : ℝ)) * ‖z - (α : ℂ)‖ *
        (‖thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ *
          t ^ (-(1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht s hs ↦ by
      dsimp [F']
      rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ) + (m : ℂ)‖ = 1 / 2 + (m : ℝ) by
        rw [show (1 / 2 : ℂ) + (m : ℂ) = ((1 / 2 + (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      exact mul_le_mul_of_nonneg_left
        (norm_eichlerRatRay_integrand_le α (m + 1) (hh_im hs) ht) (by positivity)
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hs₀) hF_meas hF_int
    ((aestronglyMeasurable_eichlerRatRay α (m + 1) (hh_im hs₀)).const_mul _)
    h_bd ((integrableOn_norm_rat_cusp_ray_mul_rpow α (m + 1)).const_mul _) h_diff
  simpa [F', integral_const_mul, eichlerRatRay, G, h] using hd

private lemma norm_eichlerRayIntegral_rat_taylor_le (α : ℚ) (N : ℕ) :
    ∃ C ≥ 0, ∀ z : ℂ, z.im ≤ 0 →
      ‖eichlerRayIntegral (α : ℂ) z -
          ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * (z - (α : ℂ)) ^ n‖ ≤
        C * ‖z - (α : ℂ)‖ ^ N := by
  let I_N : ℝ := ∫ t in Ioi (0 : ℝ),
    ‖thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ) - (N : ℝ))
  have hI_N : 0 ≤ I_N := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.le _)
  let P_N : ℝ := ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ *
    ‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ * I_N
  refine ⟨P_N / (N.factorial : ℝ), by positivity, fun z hz ↦ ?_⟩
  let h : ℝ → ℂ := fun s ↦ (α : ℂ) + (s : ℂ) * (z - (α : ℂ))
  let g : ℕ → ℝ → ℂ := fun m s ↦
    (z - (α : ℂ)) ^ m * (∏ j ∈ Finset.range m, (1 / 2 + (j : ℂ))) *
      eichlerRatRay α m (h s)
  have hh_im {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (h s).im ≤ 0 := by
    simp only [h, Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, zero_add, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hs.1 hz
  have hcont : ∀ m ≤ N, ContinuousOn (g m) (Icc 0 1) := fun m _ ↦ by
    refine ContinuousOn.mul continuousOn_const ?_
    exact (continuousOn_eichlerRatRay_closedLowerHalfPlane α m).comp
      (by fun_prop : Continuous h).continuousOn fun s hs ↦ hh_im hs
  have hderiv : ∀ m < N, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (g m) (g (m + 1) s) s := by
    intro m _ s hs
    have hd := (hasDerivAt_eichlerRatRay_seg α m hz hs).const_mul
      ((z - (α : ℂ)) ^ m * ∏ j ∈ Finset.range m, (1 / 2 + (j : ℂ)))
    refine hd.congr_deriv ?_
    dsimp [g, h]
    rw [pow_succ, Finset.prod_range_succ]
    ring
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖g N s‖ ≤
      ‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ * I_N * ‖z - (α : ℂ)‖ ^ N := by
    intro s hs
    have hnorm_ray : ‖eichlerRatRay α N (h s)‖ ≤ I_N := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ?_ (integrableOn_norm_rat_cusp_ray_mul_rpow α N)
        measurableSet_Ioi fun t ht ↦ norm_eichlerRatRay_integrand_le α N (hh_im hs) ht
      exact (integrableOn_norm_rat_cusp_ray_mul_rpow α N).mono'
        (aestronglyMeasurable_eichlerRatRay α N (hh_im hs)).norm
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact norm_eichlerRatRay_integrand_le α N (hh_im hs) ht)
    dsimp [g]
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖z - (α : ℂ)‖ ^ N * ‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ *
          ‖eichlerRatRay α N (h s)‖
        ≤ ‖z - (α : ℂ)‖ ^ N * ‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ * I_N :=
          mul_le_mul_of_nonneg_left hnorm_ray (by positivity)
      _ = ‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ * I_N * ‖z - (α : ℂ)‖ ^ N := by ring
  have htay := taylor_integral_remainder_bound g N (by positivity) hcont hderiv hbd
  have hlhs_eq : eichlerRayIntegral (α : ℂ) z -
        ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * (z - (α : ℂ)) ^ n =
      ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
        (g 0 1 - ∑ n ∈ Finset.range N, g n 0 / (n.factorial : ℂ)) := by
    have hg01 : g 0 1 = eichlerRatRay α 0 z := by simp [g, h]
    rw [eichlerRayIntegral_rat_eq α z, hg01, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [varthetaPsiAsympCoeff_eq_integral α n]
    simp only [g, h, Complex.ofReal_zero, zero_mul, add_zero]
    ring
  rw [hlhs_eq, norm_mul]
  calc ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ *
        ‖g 0 1 - ∑ n ∈ Finset.range N, g n 0 / (n.factorial : ℂ)‖
      ≤ ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ *
          (‖∏ j ∈ Finset.range N, (1 / 2 + (j : ℂ))‖ * I_N * ‖z - (α : ℂ)‖ ^ N /
            (N.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left htay (norm_nonneg _)
    _ = P_N / (N.factorial : ℝ) * ‖z - (α : ℂ)‖ ^ N := by dsimp [P_N]; ring

/-- All-orders Taylor expansion of $z \mapsto \mathrm{eichlerRayIntegral}(\alpha, z)$ on the closed
lower half-plane $\{z \in \mathbb{C} \mid \mathrm{im}\,z \le 0\}$ at every $\alpha \in \mathbb{Q}$.
-/
theorem isBigO_eichlerRayIntegral_rat_asymptotic (α : ℚ) (N : ℕ) :
    (fun z : ℂ ↦ eichlerRayIntegral (α : ℂ) z -
        ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * (z - (α : ℂ)) ^ n)
      =O[nhdsWithin (α : ℂ) {z : ℂ | z.im ≤ 0}]
      (fun z : ℂ ↦ (z - (α : ℂ)) ^ N) := by
  obtain ⟨C, _, hC⟩ := norm_eichlerRayIntegral_rat_taylor_le α N
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa [norm_pow] using hC z hz

private noncomputable def eichlerInt (z w : ℂ) : ℂ :=
  ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * thetaShadowPsi w * (w - z) ^ (-(1 / 2 : ℂ))

private lemma hasDerivAt_neg_eichlerRayIntegral_rat {z w₀ : ℂ} (hz : z.im < 0) (hw₀ : 0 < w₀.im) :
    HasDerivAt (fun w : ℂ ↦ -eichlerRayIntegral w z) (eichlerInt z w₀) w₀ := by
  let f : ℂ → ℂ := eichlerInt z
  have hdiff_U : DifferentiableOn ℂ f {w : ℂ | 0 < w.im} := fun w hw ↦ by
    refine ((differentiableOn_thetaShadowPsi w hw).const_mul _).mul ?_
    have hw0 : 0 < w.im := hw
    have him : 0 < (w - z).im := by simp only [Complex.sub_im]; linarith
    have hcp : DifferentiableAt ℂ (fun ζ : ℂ ↦ (ζ - z) ^ (-(1 / 2 : ℂ))) w :=
      ((differentiableAt_id.sub_const z).cpow (differentiableAt_const _) (Or.inr him.ne'))
    exact hcp.differentiableWithinAt
  let r : ℝ := w₀.im / 4
  have hr : 0 < r := by positivity
  obtain ⟨C₁, hC₁, hdecay⟩ := norm_thetaShadowPsi_le_of_le_im (y₀ := r) hr
  have hz_rpow : 0 ≤ (-z.im) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  let K₀ : ℝ := ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ * (-z.im) ^ (-(1 / 2 : ℝ)) * C₁
  have hK₀ : 0 ≤ K₀ := by positivity
  have hf_bound_im {ζ : ℂ} (hζ : r ≤ ζ.im) : ‖f ζ‖ ≤ K₀ * Real.exp (-Real.pi * ζ.im / 8) := by
    have hζ_pos : 0 < ζ.im := lt_of_lt_of_le hr hζ
    have him : -z.im ≤ ‖ζ - z‖ :=
      (show -z.im ≤ (ζ - z).im by simp; linarith).trans
        ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hne : ζ - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) him)
    have hcp : ‖(ζ - z) ^ (-(1 / 2 : ℂ))‖ ≤ (-z.im) ^ (-(1 / 2 : ℝ)) := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real hne]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) him (by norm_num)
    dsimp [f, eichlerInt]
    rw [norm_mul, norm_mul]
    calc ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ * ‖thetaShadowPsi ζ‖ *
          ‖(ζ - z) ^ (-(1 / 2 : ℂ))‖
        ≤ ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ * (C₁ * Real.exp (-Real.pi * ζ.im / 8)) *
            (-z.im) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hdecay ζ hζ) (norm_nonneg _)) hcp
            (norm_nonneg _) (by positivity)
      _ = K₀ * Real.exp (-Real.pi * ζ.im / 8) := by dsimp [K₀]; ring
  have hball_im {w : ℂ} (hw : w ∈ Metric.ball w₀ r) : 3 * r < w.im := by
    have hd := (Complex.abs_im_le_norm (w - w₀)).trans_lt (mem_ball_iff_norm.mp hw)
    rw [abs_lt] at hd; simp only [Complex.sub_im] at hd; dsimp [r] at hd ⊢; linarith
  have hderiv_bound {w : ℂ} (hw : w ∈ Metric.ball w₀ r) {t : ℝ} (ht : 0 < t) :
      ‖deriv f (w + (t : ℂ) * Complex.I)‖ ≤ (K₀ / r) * Real.exp (-Real.pi * t / 8) := by
    have hw_im := hball_im hw
    let c : ℂ := w + (t : ℂ) * Complex.I
    have hcl_sub : Metric.closedBall c r ⊆ {ζ : ℂ | 0 < ζ.im} := fun ζ hζ ↦ by
      have hd := (Complex.abs_im_le_norm (ζ - c)).trans (mem_closedBall_iff_norm.mp hζ)
      rw [abs_le] at hd; simp only [Complex.sub_im, c, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hd
      change 0 < ζ.im; linarith
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le hr
      ((hdiff_U.mono (Metric.closure_ball_subset_closedBall.trans hcl_sub)).diffContOnCl)
      fun ζ hζ ↦ ?_).trans_eq (div_mul_eq_mul_div _ _ _).symm
    have hd := (Complex.abs_im_le_norm (ζ - c)).trans
      (mem_closedBall_iff_norm.mp (Metric.sphere_subset_closedBall hζ))
    rw [abs_le] at hd; simp only [Complex.sub_im, c, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hd
    exact (hf_bound_im (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) hK₀)
  let F : ℂ → ℝ → ℂ := fun w t ↦ f (w + (t : ℂ) * Complex.I) * Complex.I
  let F' : ℂ → ℝ → ℂ := fun w t ↦ deriv f (w + (t : ℂ) * Complex.I) * Complex.I
  have hF_meas : ∀ᶠ w in nhds w₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht' : 0 < t := ht; have hw_im := hball_im hw
    have hcp : ContinuousAt (fun s : ℝ ↦
        (w + (s : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ))) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ w + (s : ℂ) * Complex.I - z)
        (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
        (by fun_prop : Continuous _).continuousAt
    exact ((((continuousAt_const.mul (continuousAt_thetaShadowPsi_ray w
      (by simp; linarith))).mul hcp)).mul continuousAt_const).continuousWithinAt
  have hF_int : IntegrableOn (F w₀) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).const_mul K₀).mono'
      hF_meas.self_of_nhds ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht' : 0 < t := ht; dsimp [F]; rw [norm_mul, Complex.norm_I, mul_one]
        exact (hf_bound_im (by simp; dsimp [r]; linarith)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by simp; nlinarith [Real.pi_pos, hw₀])) hK₀))
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht' : 0 < t := ht
    have hda : AnalyticAt ℂ f (w₀ + (t : ℂ) * Complex.I) := hdiff_U.analyticAt
      ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp; linarith))
    exact ((ContinuousAt.comp (f := fun s : ℝ ↦ w₀ + (s : ℂ) * Complex.I) hda.deriv.continuousAt
      (by fun_prop : Continuous _).continuousAt).mul continuousAt_const).continuousWithinAt
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ w ∈ Metric.ball w₀ r,
      HasDerivAt (F · t) (F' w t) w :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw ↦ by
      have ht' : 0 < t := ht
      have hw_im : 0 < (w + (t : ℂ) * Complex.I).im := by simp; linarith [hball_im hw]
      have hdf := (hdiff_U _ hw_im).differentiableAt
        ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hw_im) |>.hasDerivAt
      simpa [F, F'] using (hdf.comp w ((hasDerivAt_id w).add_const _)).mul_const Complex.I
  have h_bd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ w ∈ Metric.ball w₀ r,
      ‖F' w t‖ ≤ (K₀ / r) * Real.exp (-(Real.pi / 8) * t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw ↦ by
      dsimp [F']; rw [norm_mul, Complex.norm_I, mul_one,
        show -(Real.pi / 8) * t = -Real.pi * t / 8 by ring]; exact hderiv_bound hw ht
  obtain ⟨hF'_int, hint_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ hr) hF_meas hF_int hF'_meas h_bd
    ((integrableOn_exp_neg_mul_Ioi (by positivity)).const_mul (K₀ / r)) h_diff
  have hftc : ∫ t in Ioi (0 : ℝ), F' w₀ t = -f w₀ := by
    have hray_deriv (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
        HasDerivAt (fun s : ℝ ↦ f (w₀ + (s : ℂ) * Complex.I)) (F' w₀ t) t := by
      have ht0 : 0 ≤ t := ht
      have hw_im : 0 < (w₀ + (t : ℂ) * Complex.I).im := by simp; linarith
      have hdf := ((hdiff_U _ hw_im).differentiableAt
        ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hw_im)).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ w₀ + (s : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add w₀
      exact hdf.comp t hlin
    have hray_lim : Tendsto (fun s : ℝ ↦ f (w₀ + (s : ℂ) * Complex.I)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hexp_lim : Tendsto (fun s : ℝ ↦ K₀ * Real.exp (-(Real.pi / 8) * s)) atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
          (by linarith [Real.pi_pos] : -(Real.pi / 8) < 0) tendsto_id)).const_mul K₀
      refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun _ _ ↦ norm_nonneg _)
        (eventually_ge_atTop 0 |>.mono fun s hs ↦ ?_) hexp_lim
      refine (hf_bound_im (by simp; dsimp [r]; linarith)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK₀)
      simp; nlinarith [Real.pi_pos, hw₀]
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hray_deriv hF'_int hray_lim
  have heq_fn : (fun w : ℂ ↦ -eichlerRayIntegral w z) =
      fun w ↦ -(∫ t in Ioi (0 : ℝ), F w t) := by
    ext w; rw [eichlerRayIntegral_def, ← integral_const_mul]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [F, f, eichlerInt]; ring
  rw [heq_fn]
  have hneg_d : HasDerivAt (fun w : ℂ ↦ -(∫ t in Ioi (0 : ℝ), F w t))
      (-(∫ t in Ioi (0 : ℝ), F' w₀ t)) w₀ := hint_deriv.neg
  rwa [hftc, neg_neg] at hneg_d

private lemma tendsto_eichlerRayIntegral_ray_zero (α : ℚ) {K : ℝ} (hK : 0 < K) {z : ℂ}
    (hz : z.im < 0) (hz_cone : |z.re - (α : ℝ)| ≤ K * (-z.im)) :
    Tendsto (fun s : ℝ ↦ eichlerRayIntegral ((α : ℂ) + (s : ℂ) * (starRingEnd ℂ z - (α : ℂ))) z)
      (nhdsWithin 0 (Ioi 0)) (nhds (eichlerRayIntegral (α : ℂ) z)) := by
  let w₁ : ℂ := starRingEnd ℂ z
  let w : ℝ → ℂ := fun s ↦ (α : ℂ) + (s : ℂ) * (w₁ - (α : ℂ))
  have hw₁_im : 0 < w₁.im := by simp [w₁, hz]
  have hw₁_cone : |w₁.re - (α : ℝ)| ≤ K * w₁.im := by simpa [w₁] using hz_cone
  obtain ⟨C_c, hC_c, c₀, hc₀, δ_c, hδ_c, hcusp⟩ := thetaShadowPsi_cusp_approach_bound_rat α hK
  obtain ⟨C_i, hC_i, hinf⟩ := norm_thetaShadowPsi_le_of_le_im (y₀ := δ_c / 2) (half_pos hδ_c)
  let M_0 : ℝ := C_c * ((3 / 2 : ℝ) / c₀) ^ (3 / 2 : ℝ)
  let y_rpow : ℝ := (-z.im) ^ (-(1 / 2 : ℝ))
  let dom : ℝ → ℝ := fun t ↦
    (if t ≤ δ_c / 2 then M_0 else C_i * Real.exp (-(Real.pi / 8) * t)) * y_rpow
  have hdom_int : IntegrableOn dom (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 (δ_c / 2) ∪ Ioi (δ_c / 2) := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ le_or_gt t (δ_c / 2) |>.imp (fun hle ↦ ⟨h, hle⟩) id,
        fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · refine ((integrableOn_const (C := M_0 * y_rpow)
        (hs := measure_Ioc_lt_top.ne))).congr_fun ?_ measurableSet_Ioc
      intro t ht
      rw [mem_Ioc] at ht
      simp [dom, ht.2]
    · have hint_exp : IntegrableOn (fun t : ℝ ↦ (C_i * y_rpow) * Real.exp (-(Real.pi / 8) * t))
          (Ioi (δ_c / 2)) :=
        ((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).mono_set
          (Ioi_subset_Ioi (half_pos hδ_c).le)).const_mul (C_i * y_rpow)
      refine hint_exp.congr_fun ?_ measurableSet_Ioi
      intro t ht
      have hgt : ¬(t ≤ δ_c / 2) := not_le.mpr ht
      simp only [dom, hgt, ↓reduceIte]
      ring
  let F : ℝ → ℝ → ℂ := fun s t ↦ thetaShadowPsi (w s + (t : ℂ) * Complex.I) *
    (w s + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ)) * Complex.I
  have hF_meas : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) := by
    have hmem : Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num, fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, hx1⟩⟩
    filter_upwards [hmem] with s hs
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht' : 0 < t := ht
    have hws_im : 0 ≤ (w s).im := by
      simp only [w, Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, zero_add, sub_zero]
      exact mul_nonneg hs.1.le hw₁_im.le
    have hcp : ContinuousAt (fun u : ℝ ↦ (w s + (u : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ))) t :=
      ContinuousAt.comp (f := fun u : ℝ ↦ w s + (u : ℂ) * Complex.I - z)
        (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
        (by fun_prop : Continuous _).continuousAt
    exact (((continuousAt_thetaShadowPsi_ray (w s) (by simp; linarith)).mul hcp).mul
      continuousAt_const).continuousWithinAt
  have hF_bd : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᵐ t ∂volume.restrict (Ioi 0),
      ‖F s t‖ ≤ dom t := by
    let s₀ : ℝ := min (1 / 2) (δ_c / (2 * w₁.im))
    have hs₀ : 0 < s₀ := lt_min (by norm_num) (div_pos hδ_c (mul_pos two_pos hw₁_im))
    have hmem : Ioo (0 : ℝ) s₀ ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Iio s₀, isOpen_Iio, hs₀, fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, hx1⟩⟩
    filter_upwards [hmem] with s hs
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have hws_im : (w s).im = s * w₁.im := by
      simp [w, Complex.add_im, Complex.mul_im]
    have hws_nonneg : 0 ≤ (w s).im := by rw [hws_im]; exact mul_nonneg hs.1.le hw₁_im.le
    have hws_le : (w s).im ≤ δ_c / 2 := by
      rw [hws_im]
      calc s * w₁.im ≤ s₀ * w₁.im := mul_le_mul_of_nonneg_right hs.2.le hw₁_im.le
        _ ≤ (δ_c / (2 * w₁.im)) * w₁.im := mul_le_mul_of_nonneg_right (min_le_right _ _) hw₁_im.le
        _ = δ_c / 2 := by field_simp [hw₁_im.ne']
    have him_ge : -z.im ≤ ‖w s + (t : ℂ) * Complex.I - z‖ :=
      (show -z.im ≤ (w s + (t : ℂ) * Complex.I - z).im by simp; linarith).trans
        ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hne : w s + (t : ℂ) * Complex.I - z ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith) him_ge)
    have hcp : ‖(w s + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ))‖ ≤ y_rpow := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real hne]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) him_ge (by norm_num)
    have hθ_bd : ‖thetaShadowPsi (w s + (t : ℂ) * Complex.I)‖ ≤
        if t ≤ δ_c / 2 then M_0 else C_i * Real.exp (-(Real.pi / 8) * t) := by
      split_ifs with htle
      · have hu_im : 0 < (w s + (t : ℂ) * Complex.I).im := by simp; linarith
        have hu_le : (w s + (t : ℂ) * Complex.I).im ≤ δ_c := by simp; linarith
        have hu_cone : |(w s + (t : ℂ) * Complex.I).re - (α : ℝ)| ≤
            K * (w s + (t : ℂ) * Complex.I).im := by
          have hre : (w s + (t : ℂ) * Complex.I).re - (α : ℝ) = s * (w₁.re - (α : ℝ)) := by
            simp [w]
          rw [hre, abs_mul, abs_of_nonneg hs.1.le]
          calc s * |w₁.re - (α : ℝ)| ≤ s * (K * w₁.im) :=
                mul_le_mul_of_nonneg_left hw₁_cone hs.1.le
            _ = K * (w s).im := by rw [hws_im]; ring
            _ ≤ K * (w s + (t : ℂ) * Complex.I).im := by
                apply mul_le_mul_of_nonneg_left _ hK.le; simp; linarith
        have hc := hcusp (w s + (t : ℂ) * Complex.I) hu_im hu_le hu_cone
        exact hc.trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (rpow_neg_exp_inv_le_const_rat (3 / 2 : ℝ) hc₀ hu_im (by norm_num)) hC_c.le)
      · have him_t : δ_c / 2 ≤ (w s + (t : ℂ) * Complex.I).im := by
          simp; linarith [not_le.mp htle]
        exact (hinf (w s + (t : ℂ) * Complex.I) him_t).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            simp; nlinarith [Real.pi_pos, hws_nonneg])) hC_i.le)
    dsimp [F, dom]
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul]
    exact mul_le_mul hθ_bd hcp (norm_nonneg _) (by positivity)
  have hF_lim : ∀ᵐ t ∂volume.restrict (Ioi 0),
      Tendsto (fun s : ℝ ↦ F s t) (nhdsWithin 0 (Ioi 0))
        (nhds (thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
          ((α : ℂ) + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ)) * Complex.I)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have ht_pos : 0 < t := ht
      have hcont_w : Continuous (fun s : ℝ ↦ w s + (t : ℂ) * Complex.I) := by fun_prop
      have hθ_cont : ContinuousAt thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) :=
        (differentiableOn_thetaShadowPsi.analyticAt
          ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (by simp [ht_pos]))).continuousAt
      have hθ_lim' : Tendsto (fun s : ℝ ↦ thetaShadowPsi (w s + (t : ℂ) * Complex.I))
          (nhdsWithin 0 (Ioi 0)) (nhds (thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I))) := by
        have htend : Tendsto (fun s : ℝ ↦ w s + (t : ℂ) * Complex.I)
            (nhdsWithin 0 (Ioi 0)) (nhds ((α : ℂ) + (t : ℂ) * Complex.I)) := by
          simpa [w] using (hcont_w.tendsto 0).mono_left nhdsWithin_le_nhds
        exact hθ_cont.tendsto.comp htend
      have hcp_cont : ContinuousAt (fun ζ : ℂ ↦ (ζ - z) ^ (-(1 / 2 : ℂ)))
          ((α : ℂ) + (t : ℂ) * Complex.I) :=
        ContinuousAt.comp (f := fun ζ : ℂ ↦ ζ - z)
          (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
          (continuousAt_id.sub continuousAt_const)
      have hcp_lim : Tendsto
          (fun s : ℝ ↦ (w s + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ)))
          (nhdsWithin 0 (Ioi 0))
          (nhds (((α : ℂ) + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ)))) := by
        have htend : Tendsto (fun s : ℝ ↦ w s + (t : ℂ) * Complex.I)
            (nhdsWithin 0 (Ioi 0)) (nhds ((α : ℂ) + (t : ℂ) * Complex.I)) := by
          simpa [w] using (hcont_w.tendsto 0).mono_left nhdsWithin_le_nhds
        exact hcp_cont.tendsto.comp htend
      exact ((hθ_lim'.mul hcp_lim).mul tendsto_const_nhds)
  have hint_tend := tendsto_integral_filter_of_dominated_convergence dom hF_meas hF_bd
    hdom_int.integrable hF_lim
  simpa [eichlerRayIntegral_def, F, w] using
    hint_tend.const_mul (((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹)

private lemma norm_eichlerLower_sub_eichlerRayIntegral_cone_le (α : ℚ) {K : ℝ} (hK : 0 < K)
    (N : ℕ) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ z : ℂ, z.im < 0 → |z.re - (α : ℝ)| ≤ K * (-z.im) →
      ‖z - (α : ℂ)‖ ≤ δ →
      ‖eichlerLower z - eichlerRayIntegral (α : ℂ) z‖ ≤ C * ‖z - (α : ℂ)‖ ^ N := by
  obtain ⟨C_c, hC_c, c₀, hc₀, δ_c, hδ_c, hcusp⟩ := thetaShadowPsi_cusp_approach_bound_rat α hK
  let p : ℝ := (N : ℝ) + 3 / 2
  have hp : 0 < p := by positivity
  let M_N : ℝ := ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ * Real.sqrt (K ^ 2 + 1) *
    C_c * (p / c₀) ^ p
  refine ⟨M_N, by positivity, min δ_c 1, lt_min hδ_c one_pos, fun z hz hz_cone hz_dist ↦ ?_⟩
  let w₁ : ℂ := starRingEnd ℂ z
  let y : ℝ := -z.im
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_le : y ≤ min δ_c 1 := by
    have him_eq : y = |(z - (α : ℂ)).im| := by simp [y, abs_of_neg hz]
    exact (him_eq ▸ Complex.abs_im_le_norm (z - (α : ℂ))).trans hz_dist
  have hy_δ : y ≤ δ_c := hy_le.trans (min_le_left _ _)
  have hy_one : y ≤ 1 := hy_le.trans (min_le_right _ _)
  let w : ℝ → ℂ := fun s ↦ (α : ℂ) + (s : ℂ) * (w₁ - (α : ℂ))
  let F : ℝ → ℂ := fun s ↦ eichlerRayIntegral (w s) z
  let G : ℝ → ℂ := fun s ↦ -eichlerInt z (w s) * (w₁ - (α : ℂ))
  have hw₁_im : w₁.im = y := by simp [w₁, y]
  have hw₁_cone : |w₁.re - (α : ℝ)| ≤ K * y := by simpa [w₁, y] using hz_cone
  have hw₁_norm : ‖w₁ - (α : ℂ)‖ ≤ Real.sqrt (K ^ 2 + 1) * y := by
    have hsq : ‖w₁ - (α : ℂ)‖ ^ 2 ≤ (Real.sqrt (K ^ 2 + 1) * y) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (w₁ - (α : ℂ)).re = w₁.re - (α : ℝ) := by simp
      have him : (w₁ - (α : ℂ)).im = y := by simp [hw₁_im]
      rw [hre, him, ← sq, ← sq, mul_pow, Real.sq_sqrt (by positivity)]
      have hsq_re : (w₁.re - (α : ℝ)) ^ 2 ≤ (K * y) ^ 2 := by
        rw [← sq_abs (w₁.re - (α : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) hw₁_cone 2
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hG_bd {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : ‖G s‖ ≤ M_N * ‖z - (α : ℂ)‖ ^ N := by
    have hs0 : 0 < s := hs.1; have hs1 : s ≤ 1 := hs.2
    have hws_im : (w s).im = s * y := by simp [w, hw₁_im, Complex.add_im, Complex.mul_im]
    have hws_pos : 0 < (w s).im := by rw [hws_im]; positivity
    have hws_le : (w s).im ≤ δ_c := by
      rw [hws_im]; exact (mul_le_of_le_one_left hy_pos.le hs1).trans hy_δ
    have hws_cone : |(w s).re - (α : ℝ)| ≤ K * (w s).im := by
      have hre : (w s).re - (α : ℝ) = s * (w₁.re - (α : ℝ)) := by simp [w]
      rw [hre, abs_mul, abs_of_nonneg hs0.le, hws_im]
      calc s * |w₁.re - (α : ℝ)| ≤ s * (K * y) := mul_le_mul_of_nonneg_left hw₁_cone hs0.le
        _ = K * (s * y) := by ring
    have hθ := hcusp (w s) hws_pos hws_le hws_cone
    have him_ge : y ≤ ‖w s - z‖ :=
      (show y ≤ (w s - z).im by simp [w, hw₁_im, y]; nlinarith [hs0.le, hy_pos.le]).trans
        ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hne : w s - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hy_pos him_ge)
    have hcp : ‖(w s - z) ^ (-(1 / 2 : ℂ))‖ ≤ y ^ (-(1 / 2 : ℝ)) := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real hne]
      exact Real.rpow_le_rpow_of_nonpos hy_pos him_ge (by norm_num)
    have hws_rpow : (w s).im ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / (w s).im) ≤
        (p / c₀) ^ p * y ^ N := by
      have hpow_comb : (w s).im ^ (-(3 / 2 : ℝ)) = (w s).im ^ (N : ℝ) * (w s).im ^ (-p) := by
        rw [← Real.rpow_add hws_pos]; congr 1; dsimp [p]; ring
      have hsy_le : (w s).im ^ (N : ℝ) ≤ y ^ N := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ hws_pos.le
          (by rw [hws_im]; exact mul_le_of_le_one_left hy_pos.le hs1) N
      calc (w s).im ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / (w s).im)
          = (w s).im ^ (N : ℝ) * ((w s).im ^ (-p) * Real.exp (-c₀ / (w s).im)) := by
              rw [hpow_comb, mul_assoc]
        _ ≤ y ^ N * ((p / c₀) ^ p) :=
            mul_le_mul hsy_le (rpow_neg_exp_inv_le_const_rat p hc₀ hws_pos hp)
              (by positivity) (by positivity)
        _ = (p / c₀) ^ p * y ^ N := by ring
    have hy_half : y ^ (-(1 / 2 : ℝ)) * y ≤ 1 := by
      have hy_h : y ^ (-(1 / 2 : ℝ)) * y = y ^ (1 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy_pos]; norm_num
      rw [hy_h]
      exact Real.rpow_le_one hy_pos.le hy_one (by norm_num)
    have hy_le_norm : y ≤ ‖z - (α : ℂ)‖ :=
      (show y = |(z - (α : ℂ)).im| by simp [y, abs_of_neg hz]) ▸ Complex.abs_im_le_norm _
    dsimp [G, eichlerInt]
    rw [norm_mul, norm_neg, norm_mul, norm_mul]
    calc ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ * ‖thetaShadowPsi (w s)‖ *
          ‖(w s - z) ^ (-(1 / 2 : ℂ))‖ * ‖w₁ - (α : ℂ)‖
        ≤ ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ *
            (C_c * ((p / c₀) ^ p * y ^ N)) *
            y ^ (-(1 / 2 : ℝ)) * (Real.sqrt (K ^ 2 + 1) * y) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            (hθ.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hws_rpow hC_c.le))
            (norm_nonneg _)) hcp (norm_nonneg _) (by positivity)) hw₁_norm (norm_nonneg _)
            (by positivity)
      _ = M_N * y ^ N * (y ^ (-(1 / 2 : ℝ)) * y) := by dsimp [M_N]; ring
      _ ≤ M_N * y ^ N * 1 := mul_le_mul_of_nonneg_left hy_half (by positivity)
      _ = M_N * y ^ N := mul_one _
      _ ≤ M_N * ‖z - (α : ℂ)‖ ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy_pos.le hy_le_norm N) (by positivity)
  have hderiv {s : ℝ} (_hs : s ∈ Icc (0 : ℝ) 1) (hs0 : 0 < s) : HasDerivAt F (G s) s := by
    have hws_im : (w s).im = s * y := by simp [w, hw₁_im, Complex.add_im, Complex.mul_im]
    have hws_pos : 0 < (w s).im := by rw [hws_im]; positivity
    have h1 := hasDerivAt_neg_eichlerRayIntegral_rat hz hws_pos
    have h2 : HasDerivAt w (w₁ - (α : ℂ)) s := by
      simpa [w] using (Complex.ofRealCLM.hasDerivAt (x := s).mul_const
        (w₁ - (α : ℂ))).const_add (α : ℂ)
    have hcomp := (h1.comp s h2).neg
    have hcomp' : HasDerivAt F (-(eichlerInt z (w s) * (w₁ - (α : ℂ)))) s :=
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp [F]; ring)
    exact hcomp'.congr_deriv (by dsimp [G]; ring)
  have hdiff_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
      ‖F 1 - F ε‖ ≤ M_N * ‖z - (α : ℂ)‖ ^ N := by
    have hcd : ContinuousOn F (Icc ε 1) := fun s hs ↦
      (hderiv ⟨by linarith [hs.1], hs.2⟩ (by linarith [hs.1])).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Ioo ε 1, HasDerivAt F (G s) s := fun s hs ↦
      hderiv ⟨by linarith [hs.1], hs.2.le⟩ (by linarith [hs.1])
    have hint : IntervalIntegrable G volume ε 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc hε1 fun s hs ↦ ?_
      have hs0 : 0 < s := by linarith [hs.1]
      have hws_im : (w s).im = s * y := by simp [w, hw₁_im, Complex.add_im, Complex.mul_im]
      have hws_pos : 0 < (w s).im := by rw [hws_im]; positivity
      have hθc : ContinuousAt thetaShadowPsi (w s) :=
        (differentiableOn_thetaShadowPsi.analyticAt
          ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hws_pos)).continuousAt
      have hcpc : ContinuousAt (fun ζ : ℂ ↦ (ζ - z) ^ (-(1 / 2 : ℂ))) (w s) :=
        ContinuousAt.comp (f := fun ζ : ℂ ↦ ζ - z)
          (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
          (continuousAt_id.sub continuousAt_const)
      have hG_c : ContinuousAt G s := by
        have hw_c : Continuous w := by fun_prop
        exact ((((hθc.comp hw_c.continuousAt).const_mul _).mul
          (hcpc.comp hw_c.continuousAt)).neg.mul continuousAt_const)
      exact hG_c.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε1 hcd hd hint
    rw [← hftc]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := 1)
      (C := M_N * ‖z - (α : ℂ)‖ ^ N) fun s hs ↦ by
        rw [Set.uIoc_of_le hε1] at hs
        exact hG_bd ⟨by linarith [hs.1], hs.2⟩
    calc ‖∫ s in ε..1, G s‖ ≤ (M_N * ‖z - (α : ℂ)‖ ^ N) * |1 - ε| := hnorm_le
      _ = (M_N * ‖z - (α : ℂ)‖ ^ N) * (1 - ε) := by rw [abs_of_nonneg (by linarith)]
      _ ≤ (M_N * ‖z - (α : ℂ)‖ ^ N) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = M_N * ‖z - (α : ℂ)‖ ^ N := mul_one _
  have hlim : Tendsto (fun ε : ℝ ↦ ‖F 1 - F ε‖) (nhdsWithin 0 (Ioi 0))
      (nhds ‖F 1 - eichlerRayIntegral (α : ℂ) z‖) :=
    (tendsto_const_nhds.sub (tendsto_eichlerRayIntegral_ray_zero α hK hz hz_cone)).norm
  have hF1 : F 1 = eichlerLower z := by simp [F, w, w₁, eichlerLower_def]
  rw [← hF1]
  exact le_of_tendsto hlim (by
    have hmem : Ioc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num, fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, hx1.le⟩⟩
    filter_upwards [hmem] with ε hε
    exact hdiff_eps hε.1 hε.2)

/-- Agreement of the vertical ray Eichler integral `eichlerRayIntegral α α` with the exact finite
radial sum `varthetaPsiRat α` for every $\alpha \in \mathbb{Q}$. -/
theorem eichlerRayIntegral_rat_self (α : ℚ) :
    eichlerRayIntegral (α : ℂ) (α : ℂ) = varthetaPsiRat α := by
  let S_low : Set ℂ := {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ 1 * (-z.im)}
  have hne : NeBot (nhdsWithin (α : ℂ) S_low) := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    refine ⟨(α : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · simp only [S_low, mem_ofPred_eq, Complex.sub_im, Complex.ratCast_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
        zero_sub, Complex.sub_re, Complex.ratCast_re, Complex.mul_re, mul_one, sub_zero]
      exact ⟨by linarith, by simp [one_mul, abs_zero]; linarith⟩
    · rw [dist_eq_norm, sub_sub_cancel, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
  have h1 : Tendsto eichlerLower (nhdsWithin (α : ℂ) S_low) (nhds (varthetaPsiRat α)) := by
    simpa [S_low] using tendsto_eichlerLower_cone_rat α one_pos
  have h2 : Tendsto (eichlerRayIntegral (α : ℂ)) (nhdsWithin (α : ℂ) S_low)
      (nhds (eichlerRayIntegral (α : ℂ) (α : ℂ))) := by
    have hcont : ContinuousOn (eichlerRayIntegral (α : ℂ)) {z : ℂ | z.im ≤ 0} := by
      have heq : eichlerRayIntegral (α : ℂ) =
          fun z ↦ ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * eichlerRatRay α 0 z :=
        funext fun z ↦ eichlerRayIntegral_rat_eq α z
      rw [heq]
      exact continuousOn_const.mul (continuousOn_eichlerRatRay_closedLowerHalfPlane α 0)
    have hwithin : ContinuousWithinAt (eichlerRayIntegral (α : ℂ)) {z : ℂ | z.im ≤ 0} (α : ℂ) :=
      hcont (α : ℂ) (by simp)
    exact hwithin.tendsto.mono_left (nhdsWithin_mono _ fun z hz ↦ hz.1.le)
  have h3 : Tendsto (fun z : ℂ ↦ eichlerLower z - eichlerRayIntegral (α : ℂ) z)
      (nhdsWithin (α : ℂ) S_low) (nhds 0) := by
    obtain ⟨C, _, δ, hδ, hbd⟩ := norm_eichlerLower_sub_eichlerRayIntegral_cone_le α one_pos 1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_bd : Tendsto (fun z : ℂ ↦ C * ‖z - (α : ℂ)‖)
        (nhdsWithin (α : ℂ) S_low) (nhds 0) := by
      have hc : Continuous (fun z : ℂ ↦ C * ‖z - (α : ℂ)‖) := by fun_prop
      simpa using (hc.tendsto (α : ℂ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_bd
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (α : ℂ) hδ)] with z hz hball
    simpa [pow_one] using
      hbd z hz.1 hz.2 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hball)
  have h4 : Tendsto eichlerLower (nhdsWithin (α : ℂ) S_low)
      (nhds (eichlerRayIntegral (α : ℂ) (α : ℂ))) := by
    simpa using h3.add h2
  exact (tendsto_nhds_unique h4 h1)

/-- At index `0`, `varthetaPsiAsympCoeff α 0` coincides with `varthetaPsiRat α`. -/
@[simp] lemma varthetaPsiAsympCoeff_zero (α : ℚ) :
    varthetaPsiAsympCoeff α 0 = varthetaPsiRat α := by
  rw [varthetaPsiAsympCoeff_def]
  simpa using eichlerRayIntegral_rat_self α

/-- At index `0`, `thetaAsympCoeff α 0` coincides with `thetaRat α`. -/
@[simp] lemma thetaAsympCoeff_zero (α : ℚ) : thetaAsympCoeff α 0 = thetaRat α := by
  rw [thetaAsympCoeff_def, pow_zero, one_mul, varthetaPsiAsympCoeff_zero, thetaRat_def]

/-- Integral representation of $n!\, \mathrm{varthetaPsiAsympCoeff}(\alpha, n)$ along the
vertical cusp ray $\alpha + it$ ($t > 0$). -/
lemma factorial_mul_varthetaPsiAsympCoeff (α : ℚ) (n : ℕ) :
    (n.factorial : ℂ) * varthetaPsiAsympCoeff α n =
      ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
        (∏ j ∈ Finset.range n, (1 / 2 + (j : ℂ))) *
        ∫ t in Ioi (0 : ℝ), thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
          ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - (n : ℂ)) * Complex.I := by
  rw [varthetaPsiAsympCoeff_eq_integral α n]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hray : eichlerRatRay α n (α : ℂ) =
      ∫ t in Ioi (0 : ℝ), thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
        ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - (n : ℂ)) * Complex.I := by
    dsimp [eichlerRatRay]
    congr 1; ext t; ring_nf
  rw [hray]
  field_simp [hfac]

/-- All-orders asymptotic power series expansion of the lower-half-plane Eichler integral
`eichlerLower` at every rational cusp $\alpha \in \mathbb{Q}$ inside any lower Stolz cone. -/
theorem isBigO_eichlerLower_asymptotic_cone (α : ℚ) {K : ℝ} (hK : 0 < K) (N : ℕ) :
    (fun z : ℂ ↦ eichlerLower z -
        ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * (z - (α : ℂ)) ^ n)
      =O[nhdsWithin (α : ℂ) {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ K * (-z.im)}]
      (fun z : ℂ ↦ (z - (α : ℂ)) ^ N) := by
  have h1 : (fun z : ℂ ↦ eichlerLower z - eichlerRayIntegral (α : ℂ) z)
      =O[nhdsWithin (α : ℂ) {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ K * (-z.im)}]
      (fun z : ℂ ↦ (z - (α : ℂ)) ^ N) := by
    obtain ⟨C, _, δ, hδ, hbd⟩ := norm_eichlerLower_sub_eichlerRayIntegral_cone_le α hK N
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (α : ℂ) hδ)] with z hz hball
    simpa [norm_pow] using
      hbd z hz.1 hz.2 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hball)
  have h2 := (isBigO_eichlerRayIntegral_rat_asymptotic α N).mono
    (nhdsWithin_mono (α : ℂ) fun z (hz : z ∈ {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ K * (-z.im)}) ↦
      hz.1.le)
  simpa [sub_add_sub_cancel] using h1.add h2

end Papers.arxiv_2606_11011
