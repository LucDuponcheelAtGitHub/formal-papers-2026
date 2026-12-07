module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang, Francois Chin
   Po Shin, "A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial
   Interference Suppression", arXiv:2607.10764 (v1), https://arxiv.org/abs/2607.10764v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_10764.CollinearGeometry
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Quantitative Near-Collinear Covariance Expansion and Mean-SIR Asymptotics

Formalizes Proposition 5 and Remark 4 (Section III-E, lines 1892–1963) of `arXiv:2607.10764v1`
under standard Lean axioms, together with the harmonic-number $S_M = 2 H_{M-1}$ refinement.

## Main declarations

- `Papers.arxiv_2607_10764.invFresnelOsc`,
  `Papers.arxiv_2607_10764.harmonicOffDiagSum`, `Papers.arxiv_2607_10764.harmonicOffDiagSum_le`,
  `Papers.arxiv_2607_10764.nearCollinearPerturbationMatrix`,
  `Papers.arxiv_2607_10764.nearCollinearRemainderMatrix`.
- `Papers.arxiv_2607_10764.nearCollinear_spatialCovarianceMatrix_expansion`,
  `Papers.arxiv_2607_10764.nearCollinear_optimalMeanSIR_approx`,
  `Papers.arxiv_2607_10764.nearCollinear_optimalMeanSIR_sub_card_le`,
  `Papers.arxiv_2607_10764.nearCollinear_asymptotics_isBigO`.
- `Papers.arxiv_2607_10764.nearCollinear_spatialCovarianceMatrix_expansion_harmonic`,
  `Papers.arxiv_2607_10764.nearCollinear_optimalMeanSIR_harmonic_sandwich`,
  `Papers.arxiv_2607_10764.nearCollinear_optimalMeanSIR_sub_card_harmonic_le`.

## Source correspondence

Anchored to `_used_paper_TWC_FULL.tex`:
- Proposition 5 and Remark 4 (Section III-E, lines 1892–1963): `invFresnelOsc`,
  `nearCollinearPerturbationMatrix`, `nearCollinearRemainderMatrix`,
  `nearCollinear_spatialCovarianceMatrix_expansion`, `nearCollinear_optimalMeanSIR_approx`,
  `nearCollinear_optimalMeanSIR_sub_card_le`, `nearCollinear_asymptotics_isBigO`, plus the
  harmonic-number off-diagonal refinement `harmonicOffDiagSum` and
  `nearCollinear_optimalMeanSIR_harmonic_sandwich`.

## Formalization Notes

Incorporates the dimensionless inverse-Fresnel oscillation parameter
`invFresnelOsc h_s k d_min L = h_s / (k * d_min * L)` and the vertical target-altitude standoff
factor $(1 - h_t / h_s)^{-2}$ required by Proposition 5 (see `CollinearGeometry.lean` and
`README.md#formalization-notes` §2), and additionally provides the tightened harmonic-number bound
replacing $M$ in the off-diagonal sum by $S_M = 2 H_{M-1} \le 2 (1 + \ln M)$.
-/

public section

namespace Papers.arxiv_2607_10764

open Asymptotics Filter MeasureTheory Matrix Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.L2Operator Topology
open scoped intervalIntegral

private theorem steering_prod_collinear_ground {M : ℕ} (x_elem : Fin M → ℝ) (h_s k x : ℝ)
    (m n : Fin M) :
    let p := collinearElemPos x_elem h_s; let r := elemRange p (groundLinePt x)
    nearFieldSteeringVec p k (groundLinePt x) m * star (nearFieldSteeringVec p k (groundLinePt x) n)
      = Complex.exp (((k * (r m - r n) : ℝ) : ℂ) * Complex.I) / ((r m * r n : ℝ) : ℂ) := by
  intro p r; rw [nearFieldSteeringVec_apply, nearFieldSteeringVec_apply, star_div₀, RCLike.star_def,
    ← Complex.exp_conj]; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, div_mul_div_comm,
      ← Complex.exp_add, ← Complex.ofReal_mul]; congr 2; push_cast; ring

private theorem steering_diag_collinear_ground {M : ℕ} (x_elem : Fin M → ℝ) (h_s k x : ℝ)
    (m : Fin M) : nearFieldSteeringVec (collinearElemPos x_elem h_s) k (groundLinePt x) m *
      star (nearFieldSteeringVec (collinearElemPos x_elem h_s) k (groundLinePt x) m) =
        ((((x - x_elem m) ^ 2 + h_s ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [steering_prod_collinear_ground, sub_self, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, elemRange_collinear_ground, Real.mul_self_sqrt (by positivity)]
  push_cast; rw [one_div]
/-! ### 3. Quantitative Covariance Expansion, Mean-SIR Scaling, and `IsBigO` Corollary -/

/-- Dimensionless inverse-Fresnel oscillation ratio $\eta_{\mathrm{osc}} = h_s / (k d_{\min} L)$. -/
noncomputable def invFresnelOsc (h_s k d_min L : ℝ) : ℝ := h_s / (k * d_min * L)
theorem invFresnelOsc_def (h_s k d_min L : ℝ) :
    invFresnelOsc h_s k d_min L = h_s / (k * d_min * L) := by rfl

/-- Dimensionless first-order Hermitian perturbation matrix $\Delta \in \mathbb{C}^{M \times M}$
with diagonal entries $-(L^2 / 3 + x_m^2) / h_s^2$ and off-diagonal entries $h_s^2 [R_g]_{m,n}$. -/
noncomputable def nearCollinearPerturbationMatrix {M : ℕ} (x_elem : Fin M → ℝ) (h_s k L : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m n ↦ if m = n then ((-((L ^ 2 / 3 + x_elem m ^ 2) / h_s ^ 2) : ℝ) : ℂ)
    else (h_s ^ 2 : ℂ) * spatialCovarianceMatrix
      (nearFieldSteeringVec (collinearElemPos x_elem h_s) k)
      (groundLineMeasure L) (groundLineRegion L) m n
theorem nearCollinearPerturbationMatrix_def {M : ℕ} (x_elem : Fin M → ℝ) (h_s k L : ℝ) :
    nearCollinearPerturbationMatrix x_elem h_s k L = Matrix.of fun m n ↦
      if m = n then ((-((L ^ 2 / 3 + x_elem m ^ 2) / h_s ^ 2) : ℝ) : ℂ)
      else (h_s ^ 2 : ℂ) * spatialCovarianceMatrix
        (nearFieldSteeringVec (collinearElemPos x_elem h_s) k)
        (groundLineMeasure L) (groundLineRegion L) m n := by rfl
@[simp, grind =]
theorem nearCollinearPerturbationMatrix_apply {M : ℕ} (x_elem : Fin M → ℝ) (h_s k L : ℝ)
    (m n : Fin M) : nearCollinearPerturbationMatrix x_elem h_s k L m n =
      if m = n then ((-((L ^ 2 / 3 + x_elem m ^ 2) / h_s ^ 2) : ℝ) : ℂ)
      else (h_s ^ 2 : ℂ) * spatialCovarianceMatrix
        (nearFieldSteeringVec (collinearElemPos x_elem h_s) k)
        (groundLineMeasure L) (groundLineRegion L) m n := by rfl

/-- Higher-order covariance remainder $E = R_g - h_s^{-2} I - h_s^{-2} \Delta$. -/
noncomputable def nearCollinearRemainderMatrix {M : ℕ} (x_elem : Fin M → ℝ) (h_s k L : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  spatialCovarianceMatrix (nearFieldSteeringVec (collinearElemPos x_elem h_s) k)
    (groundLineMeasure L) (groundLineRegion L) -
    ((h_s ^ 2)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
    ((h_s ^ 2)⁻¹ : ℂ) • nearCollinearPerturbationMatrix x_elem h_s k L
theorem nearCollinearRemainderMatrix_def {M : ℕ} (x_elem : Fin M → ℝ) (h_s k L : ℝ) :
    nearCollinearRemainderMatrix x_elem h_s k L =
      spatialCovarianceMatrix (nearFieldSteeringVec (collinearElemPos x_elem h_s) k)
        (groundLineMeasure L) (groundLineRegion L) -
        ((h_s ^ 2)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
        ((h_s ^ 2)⁻¹ : ℂ) • nearCollinearPerturbationMatrix x_elem h_s k L := by rfl
@[simp, grind =]
theorem nearCollinearRemainderMatrix_apply {M : ℕ} (x_elem : Fin M → ℝ) (h_s k L : ℝ)
    (m n : Fin M) : nearCollinearRemainderMatrix x_elem h_s k L m n =
      spatialCovarianceMatrix (nearFieldSteeringVec (collinearElemPos x_elem h_s) k)
        (groundLineMeasure L) (groundLineRegion L) m n -
        ((h_s ^ 2)⁻¹ : ℂ) * (1 : Matrix (Fin M) (Fin M) ℂ) m n -
        ((h_s ^ 2)⁻¹ : ℂ) * nearCollinearPerturbationMatrix x_elem h_s k L m n := by
  simp only [nearCollinearRemainderMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

private theorem l2_opNorm_le_of_offDiag_eq_zero {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hoff : ∀ m n, m ≠ n → A m n = 0) (hdiag : ∀ m, ‖A m m‖ ≤ C) : ‖A‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A).opNorm_le_bound hC fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hrow : (Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A x).ofLp m = A m m * x.ofLp m := by
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_single m (fun n _ hnm ↦ by rw [hoff m n hnm.symm, zero_mul])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)
  rw [hrow, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hdiag m) 2) (sq_nonneg _)

private theorem hasDerivAt_range1d {h_s : ℝ} (hh_s : 0 < h_s) (c x : ℝ) :
    HasDerivAt (fun y ↦ Real.sqrt ((y - c) ^ 2 + h_s ^ 2))
      ((x - c) / Real.sqrt ((x - c) ^ 2 + h_s ^ 2)) x := by
  have hq : HasDerivAt (fun y ↦ (y - c) ^ 2 + h_s ^ 2) (2 * (x - c)) x := by
    change HasDerivAt (((fun u ↦ u ^ 2) ∘ fun y ↦ y - c) + fun _ ↦ h_s ^ 2) _ x
    exact (((hasDerivAt_pow 2 (x - c)).comp x ((hasDerivAt_id' x).sub_const c)).congr_deriv
      (by norm_num)).add_const _
  exact (hq.sqrt (by positivity)).congr_deriv (by ring)

private theorem hasDerivAt_slope1d {h_s : ℝ} (hh_s : 0 < h_s) (t : ℝ) :
    HasDerivAt (fun u ↦ u / Real.sqrt (u ^ 2 + h_s ^ 2))
      (h_s ^ 2 / (Real.sqrt (t ^ 2 + h_s ^ 2)) ^ 3) t := by
  set s := Real.sqrt (t ^ 2 + h_s ^ 2); have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_d : HasDerivAt (fun u ↦ Real.sqrt (u ^ 2 + h_s ^ 2)) (t / s) t := by
    simpa [sub_zero, s] using hasDerivAt_range1d hh_s 0 t
  refine ((hasDerivAt_id' t).div hs_d hs_pos.ne').congr_deriv ?_
  change (1 * s - t * (t / s)) / s ^ 2 = h_s ^ 2 / s ^ 3
  exact (show (1 * s - t * (t / s)) / s ^ 2 = (s ^ 2 - t ^ 2) / s ^ 3 by
    field_simp [hs_pos.ne']).trans
    (by rw [show s ^ 2 = t ^ 2 + h_s ^ 2 from Real.sq_sqrt (by positivity)]; ring)

private theorem hasDerivAt_curv1d {h_s : ℝ} (hh_s : 0 < h_s) (t : ℝ) :
    HasDerivAt (fun u ↦ h_s ^ 2 / (Real.sqrt (u ^ 2 + h_s ^ 2)) ^ 3)
      (-(3 * h_s ^ 2 * t) / (Real.sqrt (t ^ 2 + h_s ^ 2)) ^ 5) t := by
  have hs_pos : 0 < Real.sqrt (t ^ 2 + h_s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_d : HasDerivAt (fun u ↦ Real.sqrt (u ^ 2 + h_s ^ 2))
      (t / Real.sqrt (t ^ 2 + h_s ^ 2)) t := by simpa [sub_zero] using hasDerivAt_range1d hh_s 0 t
  have hp3 : HasDerivAt (fun u ↦ (Real.sqrt (u ^ 2 + h_s ^ 2)) ^ 3)
      (3 * t * Real.sqrt (t ^ 2 + h_s ^ 2)) t := by
    change HasDerivAt ((fun v ↦ v ^ 3) ∘ fun u ↦ Real.sqrt (u ^ 2 + h_s ^ 2)) _ t
    exact ((hasDerivAt_pow 3 _).comp t hs_d).congr_deriv (by norm_num; field_simp [hs_pos.ne'])
  exact ((hasDerivAt_const t (h_s ^ 2)).div hp3 (pow_ne_zero 3 hs_pos.ne')).congr_deriv
    (by field_simp [hs_pos.ne']; ring)

private theorem slope1d_lip_and_curv {h_s : ℝ} (hh_s : 0 < h_s) :
    let σ := fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + h_s ^ 2)
    let σ' := fun t : ℝ ↦ h_s ^ 2 / (Real.sqrt (t ^ 2 + h_s ^ 2)) ^ 3
    (∀ t, |σ t| ≤ 1) ∧
      (∀ u ∈ Icc (-(3 / 2 * h_s)) (3 / 2 * h_s), ∀ v ∈ Icc (-(3 / 2 * h_s)) (3 / 2 * h_s),
        (8 * h_s)⁻¹ * |u - v| ≤ |σ u - σ v|) ∧
      (∀ u v, |σ' u - σ' v| ≤ (3 / h_s ^ 2) * |u - v|) := by
  intro σ σ'
  have hσ_abs (t : ℝ) : |σ t| ≤ 1 := by
    have hs_pos : 0 < Real.sqrt (t ^ 2 + h_s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    dsimp [σ]; rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hσ'_lower : ∀ t ∈ Icc (-(3 / 2 * h_s)) (3 / 2 * h_s), (8 * h_s)⁻¹ ≤ σ' t := fun t ht ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2; rw [sq_abs] at h1
    have hs_pos : 0 < Real.sqrt (t ^ 2 + h_s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (t ^ 2 + h_s ^ 2) ≤ 2 * h_s :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hp3 : (Real.sqrt (t ^ 2 + h_s ^ 2)) ^ 3 ≤ 8 * h_s ^ 3 :=
      (pow_le_pow_left₀ hs_pos.le hsq 3).trans_eq (by ring)
    exact (le_div_iff₀ (pow_pos hs_pos 3)).mpr
      ((mul_le_mul_of_nonneg_left hp3 (by positivity)).trans_eq (by field_simp [hh_s.ne']))
  have hord {a b : ℝ} (ha : a ∈ Icc (-(3 / 2 * h_s)) (3 / 2 * h_s))
      (hb : b ∈ Icc (-(3 / 2 * h_s)) (3 / 2 * h_s)) (hab : a ≤ b) :
      (8 * h_s)⁻¹ * (b - a) ≤ σ b - σ a := by
    rcases hab.eq_or_lt with rfl | hlt; · simp
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope σ σ' hlt
      (fun t _ ↦ (hasDerivAt_slope1d hh_s t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_slope1d hh_s t)
    have hba := sub_pos.mpr hlt; rw [eq_div_iff hba.ne'] at hslope; rw [← hslope]
    exact mul_le_mul_of_nonneg_right (hσ'_lower ξ ⟨ha.1.trans hξ.1.le, hξ.2.le.trans hb.2⟩) hba.le
  refine ⟨hσ_abs, fun u hu v hv ↦ ?_, fun u v ↦ ?_⟩
  · rcases le_total u v with huv | hvu
    · have h := hord hu hv huv
      rwa [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv), abs_sub_comm (σ u) (σ v),
        abs_of_nonneg ((mul_nonneg (by positivity) (sub_nonneg.mpr huv)).trans h)]
    · have h := hord hv hu hvu
      rwa [abs_of_nonneg (sub_nonneg.mpr hvu),
        abs_of_nonneg ((mul_nonneg (by positivity) (sub_nonneg.mpr hvu)).trans h)]
  · have hbd : ∀ t ∈ (univ : Set ℝ), ‖deriv σ' t‖ ≤ 3 / h_s ^ 2 := fun t _ ↦ by
      rw [(hasDerivAt_curv1d hh_s t).deriv, Real.norm_eq_abs, abs_div, abs_neg]
      set s := Real.sqrt (t ^ 2 + h_s ^ 2)
      have hs_ge := (Real.sqrt_sq hh_s.le).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg t)))
      have hs_pos := hh_s.trans_le hs_ge
      have ht_le : |t| ≤ s := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (sq_pos_of_pos hh_s),
        abs_of_pos (pow_pos hs_pos 5), div_le_div_iff₀ (pow_pos hs_pos 5) (sq_pos_of_pos hh_s)]
      nlinarith [(mul_le_mul (pow_le_pow_left₀ hh_s.le hs_ge 4) ht_le (abs_nonneg t)
        (by positivity)).trans_eq (show s ^ 4 * s = s ^ 5 by ring)]
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hasDerivAt_curv1d hh_s t).differentiableAt) hbd convex_univ (mem_univ v)
      (mem_univ u)

private theorem ibp_weight_deriv_le {h_s d_min dx φ_p φ_pp r_m r_n σ_m σ_n : ℝ}
    (hh_s : 0 < h_s) (hd_pos : 0 < d_min) (hdx : d_min ≤ dx)
    (hφ_p1 : dx / (8 * h_s) ≤ |φ_p|) (hφ_p2 : d_min / (8 * h_s) ≤ |φ_p|)
    (hφ_pp : |φ_pp| ≤ (3 / h_s ^ 2) * dx)
    (hrm : h_s ≤ r_m) (hrn : h_s ≤ r_n) (hσm : |σ_m| ≤ 1) (hσn : |σ_n| ≤ 1) :
    |(φ_pp * r_m * r_n + φ_p * (σ_m * r_n + r_m * σ_n)) / (φ_p * r_m * r_n) ^ 2| ≤
      208 / (d_min * h_s ^ 2) := by
  have hφ_pos := (by positivity : 0 < d_min / (8 * h_s)).trans_le hφ_p2
  have hrm_pos := hh_s.trans_le hrm; have hrn_pos := hh_s.trans_le hrn
  have hφ_ne : φ_p ≠ 0 := fun h0 ↦ hφ_pos.ne' (by simp [h0])
  rw [show (φ_pp * r_m * r_n + φ_p * (σ_m * r_n + r_m * σ_n)) / (φ_p * r_m * r_n) ^ 2 =
      (φ_pp / φ_p ^ 2) / (r_m * r_n) + σ_m / (φ_p * r_m ^ 2 * r_n) +
        σ_n / (φ_p * r_m * r_n ^ 2) by field_simp [hφ_ne, hrm_pos.ne', hrn_pos.ne']; ring]
  have hcurv : |φ_pp / φ_p ^ 2| ≤ 192 / d_min := by
    have hdx_pos := hd_pos.trans_le hdx
    have hc2 : (dx / (8 * h_s)) ^ 2 ≤ φ_p ^ 2 := by
      rw [← sq_abs φ_p]; exact pow_le_pow_left₀ (by positivity) hφ_p1 2
    rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hφ_ne)]
    exact (div_le_div₀ (by positivity) hφ_pp (by positivity) hc2).trans
      ((le_of_eq (by field_simp [hh_s.ne', hdx_pos.ne']; ring)).trans
        (div_le_div_of_nonneg_left (by norm_num) hd_pos hdx))
  have ht1 : |(φ_pp / φ_p ^ 2) / (r_m * r_n)| ≤ 192 / (d_min * h_s ^ 2) := by
    rw [abs_div, abs_of_pos (mul_pos hrm_pos hrn_pos)]
    exact (div_le_div₀ (by positivity) hcurv (mul_pos hh_s hh_s)
      (mul_le_mul hrm hrn hh_s.le hrm_pos.le)).trans_eq (by ring)
  have haux (s_v a_v b_v : ℝ) (hs : |s_v| ≤ 1) (ha : h_s ≤ a_v) (hb : h_s ≤ b_v) :
      |s_v / (φ_p * a_v ^ 2 * b_v)| ≤ 8 / (d_min * h_s ^ 2) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos (hh_s.trans_le ha)),
      abs_of_pos (hh_s.trans_le hb)]
    exact (div_le_div₀ zero_le_one hs (by positivity)
      (mul_le_mul (mul_le_mul hφ_p2 (pow_le_pow_left₀ hh_s.le ha 2)
        (by positivity) (abs_nonneg _)) hb hh_s.le (by positivity))).trans_eq
      (by field_simp [hh_s.ne'])
  have ht2 := haux σ_m r_m r_n hσm hrm hrn
  have ht3 : |σ_n / (φ_p * r_m * r_n ^ 2)| ≤ 8 / (d_min * h_s ^ 2) := by
    rw [show φ_p * r_m * r_n ^ 2 = φ_p * r_n ^ 2 * r_m by ring]
    exact haux σ_n r_n r_m hσn hrn hrm
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))

private theorem offDiag_perturbation_entry_le_abs_diff {M : ℕ} {x_elem : Fin M → ℝ}
    {D L h_t h_s k : ℝ} (hh_s : 0 < h_s) (hk : 0 < k) (hL : 0 < L)
    (hxm : ∀ m, |x_elem m| ≤ D / 2) (heps_le : nearCollinearEps D L h_t h_s ≤ 1)
    {m n : Fin M} (hmn : m ≠ n) (hdx_pos : 0 < |x_elem m - x_elem n|) :
    ‖nearCollinearPerturbationMatrix x_elem h_s k L m n‖ ≤
      216 * invFresnelOsc h_s k |x_elem m - x_elem n| L := by
  let d_min := |x_elem m - x_elem n|
  have hd_pos : 0 < d_min := hdx_pos
  have hbounds := div_le_nearCollinearEps D L h_t h_s
  have hL_le_hs := (div_le_one hh_s).mp (hbounds.2.1.trans heps_le)
  have hD_le_hs := (div_le_one hh_s).mp (hbounds.1.trans heps_le)
  obtain ⟨hσ_abs, hσ_lip_lower, hσ'_lip⟩ := slope1d_lip_and_curv hh_s
  let r_f (j : Fin M) (x : ℝ) := Real.sqrt ((x - x_elem j) ^ 2 + h_s ^ 2)
  let σ (t : ℝ) := t / Real.sqrt (t ^ 2 + h_s ^ 2)
  let σ' (t : ℝ) := h_s ^ 2 / (Real.sqrt (t ^ 2 + h_s ^ 2)) ^ 3
  let φ (x : ℝ) := r_f m x - r_f n x
  let φ' (x : ℝ) := σ (x - x_elem m) - σ (x - x_elem n)
  let φ'' (x : ℝ) := σ' (x - x_elem m) - σ' (x - x_elem n)
  have hr_ge (j : Fin M) (x : ℝ) : h_s ≤ r_f j x :=
    (Real.sqrt_sq hh_s.le).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have hφ'_lower : ∀ x ∈ Icc (-L) L,
      |x_elem m - x_elem n| / (8 * h_s) ≤ |φ' x| ∧ d_min / (8 * h_s) ≤ |φ' x| := fun x hx ↦ by
    have hx_mem (j : Fin M) : x - x_elem j ∈ Icc (-(3 / 2 * h_s)) (3 / 2 * h_s) :=
      abs_le.mp (by linarith [abs_sub x (x_elem j), abs_le.mpr hx, hxm j, hL_le_hs, hD_le_hs])
    have h1 := hσ_lip_lower (x - x_elem m) (hx_mem m) (x - x_elem n) (hx_mem n)
    rw [show (x - x_elem m) - (x - x_elem n) = -(x_elem m - x_elem n) by ring, abs_neg,
      inv_mul_eq_div] at h1
    exact ⟨h1, h1⟩
  let w (x : ℝ) := φ' x * r_f m x * r_f n x
  let w' (x : ℝ) := φ'' x * r_f m x * r_f n x +
    φ' x * (σ (x - x_elem m) * r_f n x + r_f m x * σ (x - x_elem n))
  let u (x : ℝ) : ℂ := (((w x)⁻¹ : ℝ) : ℂ); let u' (x : ℝ) : ℂ := ((-w' x / w x ^ 2 : ℝ) : ℂ)
  let v (x : ℝ) : ℂ := Complex.exp (((k * φ x : ℝ) : ℂ) * Complex.I)
  let v' (x : ℝ) : ℂ := (((k * φ' x : ℝ) : ℂ) * Complex.I) * v x
  have hw_lower : ∀ x ∈ Icc (-L) L, d_min * h_s / 8 ≤ |w x| := fun x hx ↦ by
    dsimp [w]; rw [abs_mul, abs_mul, abs_of_pos (hh_s.trans_le (hr_ge m x)),
      abs_of_pos (hh_s.trans_le (hr_ge n x))]
    exact (le_of_eq (by field_simp [hh_s.ne'])).trans
      (mul_le_mul (mul_le_mul (hφ'_lower x hx).2 (hr_ge m x) hh_s.le (abs_nonneg _))
        (hr_ge n x) hh_s.le (by positivity))
  have hφ_deriv (x : ℝ) : HasDerivAt φ (φ' x) x :=
    (hasDerivAt_range1d hh_s (x_elem m) x).sub (hasDerivAt_range1d hh_s (x_elem n) x)
  have hφ'_deriv (x : ℝ) : HasDerivAt φ' (φ'' x) x := by
    have hsub_d (c : ℝ) : HasDerivAt (fun y ↦ σ (y - c)) (σ' (x - c)) x := by
      change HasDerivAt (σ ∘ fun y ↦ y - c) _ x
      exact ((hasDerivAt_slope1d hh_s (x - c)).comp x ((hasDerivAt_id' x).sub_const c)).congr_deriv
        (mul_one _)
    exact (hsub_d (x_elem m)).sub (hsub_d (x_elem n))
  have hw_deriv (x : ℝ) : HasDerivAt w (w' x) x :=
    (((hφ'_deriv x).mul (hasDerivAt_range1d hh_s (x_elem m) x)).mul
      (hasDerivAt_range1d hh_s (x_elem n) x)).congr_deriv (by dsimp [w', σ, r_f]; ring)
  have hu_deriv : ∀ x ∈ uIcc (-L) L, HasDerivAt u (u' x) x := fun x hx ↦ by
    rw [uIcc_of_le (by linarith)] at hx
    exact ((hw_deriv x).inv fun h0 ↦ (by positivity : 0 < d_min * h_s / 8).not_ge
      (by simpa [h0] using hw_lower x hx)).ofReal_comp
  have hv_deriv : ∀ x ∈ uIcc (-L) L, HasDerivAt v (v' x) x := fun x _ ↦
    (((((hφ_deriv x).const_mul k).ofReal_comp).mul_const Complex.I).cexp).congr_deriv
      (by dsimp [v, v']; ring)
  have hσ_cont : Continuous σ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_slope1d hh_s t).continuousAt
  have hσ'_cont : Continuous σ' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_curv1d hh_s t).continuousAt
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_deriv t).continuousAt
  have hw'_cont : Continuous w' := by
    change Continuous fun x ↦ (σ' (x - x_elem m) - σ' (x - x_elem n)) * r_f m x * r_f n x +
      (σ (x - x_elem m) - σ (x - x_elem n)) *
        (σ (x - x_elem m) * r_f n x + r_f m x * σ (x - x_elem n))
    dsimp [r_f]; fun_prop
  have hu'_cont : ContinuousOn u' (uIcc (-L) L) := by
    rw [uIcc_of_le (by linarith)]
    exact Complex.continuous_ofReal.comp_continuousOn ((hw'_cont.neg.continuousOn).div
      ((hw_cont.pow 2).continuousOn) fun y hy ↦ pow_ne_zero 2 fun h0 ↦
        (by positivity : 0 < d_min * h_s / 8).not_ge (by simpa [h0] using hw_lower y hy))
  have hv'_cont : Continuous v' := by
    change Continuous fun x ↦
      (((k * (σ (x - x_elem m) - σ (x - x_elem n)) : ℝ) : ℂ) * Complex.I) * v x
    dsimp [v, φ, r_f]; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    hu'_cont.intervalIntegrable (hv'_cont.intervalIntegrable _ _)
  have hint_rewrite : ∫ x in (-L)..L,
        nearFieldSteeringVec (collinearElemPos x_elem h_s) k (groundLinePt x) m *
          star (nearFieldSteeringVec (collinearElemPos x_elem h_s) k (groundLinePt x) n) =
      ((k : ℂ) * Complex.I)⁻¹ * ∫ x in (-L)..L, u x * v' x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_; rw [uIcc_of_le (by linarith)] at hx
    have hφ'_ne : φ' x ≠ 0 := fun h0 ↦ (by positivity : 0 < d_min / (8 * h_s)).not_ge
      (by simpa [h0] using (hφ'_lower x hx).2)
    rw [steering_prod_collinear_ground]
    simp only [elemRange_collinear_ground x_elem h_s x, u, v', v, w, φ, r_f]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hk.ne', Complex.I_ne_zero,
      Complex.ofReal_ne_zero.mpr hφ'_ne,
      Complex.ofReal_ne_zero.mpr (hh_s.trans_le (hr_ge m x)).ne',
      Complex.ofReal_ne_zero.mpr (hh_s.trans_le (hr_ge n x)).ne']
  have hu'_bound : ∀ x ∈ uIoc (-L) L, ‖u' x * v x‖ ≤ 208 / (d_min * h_s ^ 2) := fun x hx ↦ by
    rw [uIoc_of_le (by linarith)] at hx; have hxIcc : x ∈ Icc (-L) L := ⟨hx.1.le, hx.2⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I (k * φ x), mul_one]; dsimp [u', w', w]
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg]
    have hc1 : |φ'' x| ≤ (3 / h_s ^ 2) * |x_elem m - x_elem n| := by
      have h := hσ'_lip (x - x_elem m) (x - x_elem n)
      rwa [show (x - x_elem m) - (x - x_elem n) = x_elem n - x_elem m by ring,
        abs_sub_comm (x_elem n) (x_elem m)] at h
    exact ibp_weight_deriv_le hh_s hd_pos le_rfl (hφ'_lower x hxIcc).1
      (hφ'_lower x hxIcc).2 hc1 (hr_ge m x) (hr_ge n x) (hσ_abs _) (hσ_abs _)
  have hbnd : ∀ x ∈ Icc (-L) L, ‖u x * v x‖ ≤ 8 / (d_min * h_s) := fun x hx ↦ by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I (k * φ x), mul_one]; dsimp [u]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv]
    exact (inv_anti₀ (by positivity) (hw_lower x hx)).trans_eq (by field_simp)
  have hibp_norm : ‖∫ x in (-L)..L, u x * v' x‖ ≤ 432 / (d_min * h_s) := by
    rw [hibp]; have hint_b := intervalIntegral.norm_integral_le_of_norm_le_const hu'_bound
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at hint_b
    have hint_le : ‖∫ x in (-L)..L, u' x * v x‖ ≤ 416 / (d_min * h_s) :=
      (hint_b.trans (mul_le_mul_of_nonneg_left (show 2 * L ≤ 2 * h_s by linarith)
        (by positivity))).trans_eq (by field_simp [hh_s.ne']; ring)
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add (hbnd L ⟨by linarith, le_rfl⟩) (hbnd (-L) ⟨le_rfl, by linarith⟩))
        hint_le).trans_eq (by ring))
  rw [nearCollinearPerturbationMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hmn,
    spatialCovarianceMatrix_groundLine_apply _ hL m n, hint_rewrite, norm_mul, norm_mul, norm_mul,
    Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hh_s.le, norm_inv, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hL.le, norm_inv, Complex.norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hk.le, Complex.norm_I, mul_one]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hibp_norm (by positivity)) (by positivity)) (by positivity)).trans_eq
      (by rw [invFresnelOsc_def]; field_simp [hh_s.ne', hk.ne', hd_pos.ne', hL.ne']; ring)

private theorem offDiag_perturbation_entry_le {M : ℕ} {x_elem : Fin M → ℝ} {D L h_t h_s k d_min : ℝ}
    (hh_s : 0 < h_s) (hk : 0 < k) (hd_pos : 0 < d_min) (hL : 0 < L)
    (hxm : ∀ m, |x_elem m| ≤ D / 2) (hd_min : ∀ m n, m ≠ n → d_min ≤ |x_elem m - x_elem n|)
    (heps_le : nearCollinearEps D L h_t h_s ≤ 1) {m n : Fin M} (hmn : m ≠ n) :
    ‖nearCollinearPerturbationMatrix x_elem h_s k L m n‖ ≤
      216 * invFresnelOsc h_s k d_min L := by
  have hdx := hd_min m n hmn
  refine (offDiag_perturbation_entry_le_abs_diff hh_s hk hL hxm heps_le hmn
    (hd_pos.trans_le hdx)).trans ?_
  rw [invFresnelOsc_def, invFresnelOsc_def]
  gcongr

/-- Quantitative near-collinear covariance expansion
$R_g = h_s^{-2} I + h_s^{-2} \Delta + E$ with Hermitian $\Delta, E$,
$\|\Delta\|_{\mathrm{op}} \le \frac{7}{12} \varepsilon^2 + 216 M \frac{h_s}{k d_{\min} L}$, and
$\|E\|_{\mathrm{op}} \le \frac{81}{16} \varepsilon^4 / h_s^2$. -/
theorem nearCollinear_spatialCovarianceMatrix_expansion {M : ℕ} {x_elem : Fin M → ℝ}
    {D L h_t h_s k d_min : ℝ} (hh_s : 0 < h_s) (hk : 0 < k) (hd_pos : 0 < d_min) (hL : 0 < L)
    (hxm : ∀ m, |x_elem m| ≤ D / 2) (hd_min : ∀ m n, m ≠ n → d_min ≤ |x_elem m - x_elem n|)
    (heps_le : nearCollinearEps D L h_t h_s ≤ 1) :
    let Rg := spatialCovarianceMatrix
      (nearFieldSteeringVec (collinearElemPos x_elem h_s) k)
      (groundLineMeasure L) (groundLineRegion L)
    let Δ := nearCollinearPerturbationMatrix x_elem h_s k L
    let E := nearCollinearRemainderMatrix x_elem h_s k L
    let ε := nearCollinearEps D L h_t h_s
    Rg = ((h_s ^ 2)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) + ((h_s ^ 2)⁻¹ : ℂ) • Δ + E ∧
      Δ.IsHermitian ∧ E.IsHermitian ∧
      ‖Δ‖ ≤ (7 / 12) * ε ^ 2 + 216 * (M : ℝ) * invFresnelOsc h_s k d_min L ∧
      ‖E‖ ≤ (81 / 16) * ε ^ 4 / h_s ^ 2 := by
  intro Rg Δ E ε
  have hdecomp : Rg = ((h_s ^ 2)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) +
      ((h_s ^ 2)⁻¹ : ℂ) • Δ + E := by change Rg = _ + _ + (Rg - _ - _); abel
  have hRg_H : Rg.IsHermitian := isHermitian_spatialCovarianceMatrix _ _ _
  have hΔ_H : Δ.IsHermitian := by
    ext m n; rw [conjTranspose_apply]; by_cases hmn : m = n
    · subst hmn; simp [Δ]
    · have hRg_sym : star (Rg n m) = Rg m n := by simpa using congrArg (· m n) hRg_H.eq
      dsimp only [Rg] at hRg_sym; simp [Δ, hmn, Ne.symm hmn, star_mul', hRg_sym]
  have hE_H : E.IsHermitian := by
    rw [Matrix.IsHermitian, show E = _ from nearCollinearRemainderMatrix_def x_elem h_s k L,
      conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one, hRg_H.eq, hΔ_H.eq, show star ((h_s ^ 2)⁻¹ : ℂ) = ((h_s ^ 2)⁻¹ : ℂ) by simp]
  have hbounds := div_le_nearCollinearEps D L h_t h_s
  have hL_le := (div_le_iff₀ hh_s).mp hbounds.2.1; have hD_le := (div_le_iff₀ hh_s).mp hbounds.1
  set Δ_diag : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun m n ↦
    if m = n then ((-((L ^ 2 / 3 + x_elem m ^ 2) / h_s ^ 2) : ℝ) : ℂ) else 0
  set Δ_off : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun m n ↦
    if m = n then 0 else (h_s ^ 2 : ℂ) * Rg m n
  have hΔ_split : Δ = Δ_diag + Δ_off := by
    ext m n; by_cases hmn : m = n <;> simp [Δ, Δ_diag, Δ_off, Rg, hmn]
  have hΔ_diag_le : ‖Δ_diag‖ ≤ (7 / 12) * ε ^ 2 := by
    refine l2_opNorm_le_of_offDiag_eq_zero (by positivity)
      (fun m n hmn ↦ by simp [Δ_diag, hmn]) fun m ↦ ?_
    simp only [Δ_diag, Matrix.of_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (L ^ 2 / 3 + x_elem m ^ 2) / h_s ^ 2)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (by linarith [hxm m] : |x_elem m| ≤ ε * h_s / 2) 2
    rw [sq_abs] at h1; rw [div_le_iff₀ (sq_pos_of_pos hh_s)]
    nlinarith [pow_le_pow_left₀ hL.le hL_le 2]
  have hΔ_off_le : ‖Δ_off‖ ≤ 216 * (M : ℝ) * invFresnelOsc h_s k d_min L := by
    have hosc_nn : 0 ≤ 216 * invFresnelOsc h_s k d_min L := by rw [invFresnelOsc_def]; positivity
    refine (Matrix.l2_opNorm_le_card_mul_of_entry_le hosc_nn fun m n ↦ ?_).trans_eq
      (by rw [Fintype.card_fin]; ring)
    by_cases hmn : m = n
    · simp [Δ_off, hmn, hosc_nn]
    · simpa [Δ_off, hmn, Rg] using
        offDiag_perturbation_entry_le hh_s hk hd_pos hL hxm hd_min heps_le hmn
  have hE_le : ‖E‖ ≤ (81 / 16) * ε ^ 4 / h_s ^ 2 := by
    refine l2_opNorm_le_of_offDiag_eq_zero (by positivity) (fun m n hmn ↦ ?_) fun m ↦ ?_
    · rw [show E m n = _ from nearCollinearRemainderMatrix_apply x_elem h_s k L m n,
        Matrix.one_apply_ne hmn, nearCollinearPerturbationMatrix_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
      simp only [mul_zero, sub_zero, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh_s.ne')), one_mul, sub_self]
    · set c := x_elem m
      have hpoly : ((2 * L)⁻¹ : ℝ) * ∫ x in (-L)..L, (1 - (x - c) ^ 2 / h_s ^ 2) =
          1 - (L ^ 2 / 3 + c ^ 2) / h_s ^ 2 := by
        have hF : ∀ x ∈ uIcc (-L) L, HasDerivAt (fun x ↦ x - (x - c) ^ 3 / (3 * h_s ^ 2))
            (1 - (x - c) ^ 2 / h_s ^ 2) x := fun x _ ↦ by
          have hp : HasDerivAt (fun y ↦ (y - c) ^ 3) (3 * (x - c) ^ 2) x := by
            change HasDerivAt ((fun u ↦ u ^ 3) ∘ fun y ↦ y - c) _ x
            exact ((hasDerivAt_pow 3 (x - c)).comp x
              ((hasDerivAt_id' x).sub_const _)).congr_deriv (by norm_num)
          exact ((hasDerivAt_id' x).sub (hp.div_const (3 * h_s ^ 2))).congr_deriv
            (by field_simp [hh_s.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          ((by fun_prop : Continuous fun x ↦ 1 - (x - c) ^ 2 / h_s ^ 2).intervalIntegrable _ _)]
        field_simp [hL.ne', hh_s.ne']; ring
      let rem_f (x : ℝ) := ((x - c) ^ 2 + h_s ^ 2)⁻¹ - (h_s ^ 2)⁻¹ * (1 - (x - c) ^ 2 / h_s ^ 2)
      have hE_mm : E m m = ((((2 * L)⁻¹ : ℝ) * ∫ x in (-L)..L, rem_f x : ℝ) : ℂ) := by
        rw [show E m m = _ from nearCollinearRemainderMatrix_apply x_elem h_s k L m m,
          Matrix.one_apply_eq, nearCollinearPerturbationMatrix_apply,
          spatialCovarianceMatrix_groundLine_apply _ hL m m]; simp only [↓reduceIte]
        have hint1 : IntervalIntegrable (fun x ↦ ((x - c) ^ 2 + h_s ^ 2)⁻¹) volume (-L) L :=
          (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).intervalIntegrable (-L) L
        have hint2 : IntervalIntegrable
            (fun x ↦ (h_s ^ 2)⁻¹ * (1 - (x - c) ^ 2 / h_s ^ 2)) volume (-L) L :=
          (by fun_prop : Continuous _).intervalIntegrable (-L) L
        simp_rw [steering_diag_collinear_ground x_elem h_s k _ m]
        rw [intervalIntegral.integral_ofReal, show ((2 * L)⁻¹ : ℝ) * ∫ x in (-L)..L, rem_f x =
            ((2 * L)⁻¹ : ℝ) * (∫ x in (-L)..L, ((x - c) ^ 2 + h_s ^ 2)⁻¹) -
              (h_s ^ 2)⁻¹ * (1 - (L ^ 2 / 3 + c ^ 2) / h_s ^ 2) by
          dsimp [rem_f]; rw [intervalIntegral.integral_sub hint1 hint2,
            intervalIntegral.integral_const_mul, mul_sub, ← mul_assoc,
            mul_comm ((2 * L)⁻¹) ((h_s ^ 2)⁻¹), mul_assoc, hpoly]]; push_cast; ring
      rw [hE_mm, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have hpt : ∀ x ∈ uIoc (-L) L, ‖rem_f x‖ ≤ (81 / 16) * ε ^ 4 / h_s ^ 2 := fun x hx ↦ by
        rw [uIoc_of_le (by linarith)] at hx
        have hdx : |x - c| ≤ (3 / 2) * ε * h_s := by
          linarith [abs_sub x c, abs_le.mpr ⟨hx.1.le, hx.2⟩, hxm m, hL_le, hD_le]
        rw [Real.norm_eq_abs, show rem_f x = (x - c) ^ 4 / (h_s ^ 4 * ((x - c) ^ 2 + h_s ^ 2)) by
          dsimp [rem_f]; field_simp [hh_s.ne', (by positivity : (x - c) ^ 2 + h_s ^ 2 ≠ 0)]; ring,
          abs_of_nonneg (by positivity)]
        have h1 : (x - c) ^ 4 ≤ (81 / 16) * ε ^ 4 * h_s ^ 4 := by
          calc (x - c) ^ 4 = (|x - c| ^ 2) ^ 2 := by rw [sq_abs]; ring
            _ = |x - c| ^ 4 := by ring
            _ ≤ ((3 / 2) * ε * h_s) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hdx 4
            _ = (81 / 16) * ε ^ 4 * h_s ^ 4 := by ring
        have hden : h_s ^ 6 ≤ h_s ^ 4 * ((x - c) ^ 2 + h_s ^ 2) :=
          (le_of_eq (by ring : h_s ^ 6 = h_s ^ 4 * h_s ^ 2)).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))
        exact (div_le_div₀ (by positivity) h1 (by positivity) hden).trans_eq
          (by field_simp [hh_s.ne'])
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity), Real.norm_eq_abs] at hb
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp [hL.ne'])
  exact ⟨hdecomp, hΔ_H, hE_H,
    by rw [hΔ_split]; exact (norm_add_le _ _).trans (add_le_add hΔ_diag_le hΔ_off_le), hE_le⟩

private theorem eps_and_standoff_bounds {D L h_t h_s : ℝ}
    (heps4 : (81 / 16) * nearCollinearEps D L h_t h_s ^ 4 ≤ 1 / 2) :
    nearCollinearEps D L h_t h_s ≤ 3 / 5 ∧ 2 / 5 ≤ 1 - h_t / h_s ∧
      |1 / (1 - h_t / h_s) ^ 2 - 1| ≤ 9 * |h_t / h_s| := by
  set ε := nearCollinearEps D L h_t h_s; set η := h_t / h_s
  have heps_lt : ε ≤ 3 / 5 := by
    by_contra! hgt; linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0),
      show (81 / 16 : ℝ) * (3 / 5) ^ 4 > 1 / 2 by norm_num]
  have h1η : 2 / 5 ≤ 1 - η := by linarith [(div_le_nearCollinearEps D L h_t h_s).2.2]
  have h1η_pos : 0 < 1 - η := by linarith
  have hi1 : 1 / (1 - η) ≤ 5 / 2 :=
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) h1η).trans_eq (by norm_num)
  have hi2 : 1 / (1 - η) ^ 2 ≤ 25 / 4 := (div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (pow_le_pow_left₀ (by norm_num) h1η 2)).trans_eq (by norm_num)
  refine ⟨heps_lt, h1η, ?_⟩
  rw [show 1 / (1 - η) ^ 2 - 1 = η * (1 / (1 - η) + 1 / (1 - η) ^ 2) by
    field_simp [h1η_pos.ne']; ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (1 - η) + 1 / (1 - η) ^ 2)]
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 / (1 - η) + 1 / (1 - η) ^ 2 ≤ 9)
    (abs_nonneg η)).trans_eq (by ring)

private theorem target_vecNormSq_approx {M : ℕ} {x_elem : Fin M → ℝ} {D L h_t h_s k : ℝ}
    (hh_s : 0 < h_s) (hxm : ∀ m, |x_elem m| ≤ D / 2) (h1η_pos : 0 < 1 - h_t / h_s) :
    let a_t := nearFieldSteeringVec (collinearElemPos x_elem h_s) k (nadirTargetPt h_t)
    let η := h_t / h_s; let ε := nearCollinearEps D L h_t h_s
    h_s ^ 2 * vecNormSq a_t ≤ (M : ℝ) / (1 - η) ^ 2 ∧
      |h_s ^ 2 * vecNormSq a_t - (M : ℝ) / (1 - η) ^ 2| ≤
        (M : ℝ) * ε ^ 2 / (4 * (1 - η) ^ 4) := by
  intro a_t η ε
  have h1η : 0 < 1 - η := h1η_pos
  have hD_le := (div_le_iff₀ hh_s).mp (div_le_nearCollinearEps D L h_t h_s).1
  have hcomp (m : Fin M) : h_s ^ 2 * ‖a_t m‖ ^ 2 ≤ 1 / (1 - η) ^ 2 ∧
      1 / (1 - η) ^ 2 - h_s ^ 2 * ‖a_t m‖ ^ 2 ≤ ε ^ 2 / (4 * (1 - η) ^ 4) := by
    dsimp only [a_t]; rw [norm_nearFieldSteeringVec_apply, elemRange_collinear_target,
      inv_pow, Real.sq_sqrt (by positivity)]
    have hsub_sq : (h_t - h_s) ^ 2 = h_s ^ 2 * (1 - η) ^ 2 := by
      rw [show h_t - h_s = -(h_s * (1 - η)) by dsimp [η]; field_simp [hh_s.ne']; ring]; ring
    have hid : 1 / (1 - η) ^ 2 - h_s ^ 2 * (x_elem m ^ 2 + (h_t - h_s) ^ 2)⁻¹ =
        x_elem m ^ 2 / ((1 - η) ^ 2 * (x_elem m ^ 2 + h_s ^ 2 * (1 - η) ^ 2)) := by
      rw [hsub_sq]; field_simp [hh_s.ne', h1η.ne',
        (by positivity : x_elem m ^ 2 + h_s ^ 2 * (1 - η) ^ 2 ≠ 0)]; ring
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (by linarith [hxm m] : |x_elem m| ≤ ε * h_s / 2) 2
    rw [sq_abs] at h1
    refine ⟨by linarith [show 0 ≤ x_elem m ^ 2 /
      ((1 - η) ^ 2 * (x_elem m ^ 2 + h_s ^ 2 * (1 - η) ^ 2)) by positivity], hid ▸ ?_⟩
    exact (div_le_div₀ (by positivity) (by linarith : x_elem m ^ 2 ≤ ε ^ 2 * h_s ^ 2 / 4)
      (by positivity) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
        (by positivity))).trans_eq (by field_simp [hh_s.ne', h1η.ne'])
  have hsum_le : h_s ^ 2 * vecNormSq a_t ≤ (M : ℝ) / (1 - η) ^ 2 := by
    rw [vecNormSq_def, Finset.mul_sum]; exact (Finset.sum_le_sum fun m _ ↦ (hcomp m).1).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  refine ⟨hsum_le, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsum_le),
    show (M : ℝ) / (1 - η) ^ 2 - h_s ^ 2 * vecNormSq a_t =
      ∑ m : Fin M, (1 / (1 - η) ^ 2 - h_s ^ 2 * ‖a_t m‖ ^ 2) by
      rw [vecNormSq_def, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
  exact (Finset.sum_le_sum fun m _ ↦ (hcomp m).2).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private theorem nearCollinear_optimalMeanSIR_approx_core {M : ℕ} {x_elem : Fin M → ℝ}
    {D L h_t h_s k d_min offDiag : ℝ} (hh_s : 0 < h_s) (hk : 0 < k) (hd_pos : 0 < d_min)
    (hL : 0 < L) (hxm : ∀ m, |x_elem m| ≤ D / 2)
    (hd_min : ∀ m n, m ≠ n → d_min ≤ |x_elem m - x_elem n|) (hoff_nn : 0 ≤ offDiag)
    (hδ : (7 / 12) * nearCollinearEps D L h_t h_s ^ 2 +
      216 * offDiag * invFresnelOsc h_s k d_min L +
      (81 / 16) * nearCollinearEps D L h_t h_s ^ 4 ≤ 1 / 2)
    (hΔ_bd : nearCollinearEps D L h_t h_s ≤ 1 →
      ‖nearCollinearPerturbationMatrix x_elem h_s k L‖ ≤
        (7 / 12) * nearCollinearEps D L h_t h_s ^ 2 +
          216 * offDiag * invFresnelOsc h_s k d_min L) :
    let p := collinearElemPos x_elem h_s; let a := nearFieldSteeringVec p k
    let Rg := spatialCovarianceMatrix a (groundLineMeasure L) (groundLineRegion L)
    let a_t := a (nadirTargetPt h_t); let ε := nearCollinearEps D L h_t h_s
    Rg.PosDef ∧
      |optimalMeanSIR a_t Rg - (M : ℝ) / (1 - h_t / h_s) ^ 2| ≤
        (M : ℝ) * (94 * ε ^ 2 + 3024 * offDiag * invFresnelOsc h_s k d_min L) := by
  intro p a Rg a_t ε
  have hbounds := div_le_nearCollinearEps D L h_t h_s
  have heps_pos := (div_pos hL hh_s).trans_le hbounds.2.1
  have hosc_nn : 0 ≤ invFresnelOsc h_s k d_min L := by rw [invFresnelOsc_def]; positivity
  obtain ⟨heps_lt, h1η, _⟩ :=
    eps_and_standoff_bounds ((le_add_of_nonneg_left (by positivity)).trans hδ)
  have heps_le1 : ε ≤ 1 := heps_lt.trans (by norm_num)
  obtain ⟨hdecomp, _, _, _, hE_le⟩ :=
    nearCollinear_spatialCovarianceMatrix_expansion hh_s hk hd_pos hL hxm hd_min heps_le1
  have hΔ_le := hΔ_bd heps_le1
  set δ := (7 / 12) * ε ^ 2 + 216 * offDiag * invFresnelOsc h_s k d_min L + (81 / 16) * ε ^ 4
  set S : Matrix (Fin M) (Fin M) ℂ := (h_s ^ 2 : ℂ) • Rg
  have hS_H : S.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul,
      (isHermitian_spatialCovarianceMatrix a (groundLineMeasure L) (groundLineRegion L)).eq,
      show star (h_s ^ 2 : ℂ) = (h_s ^ 2 : ℂ) by simp]
  have hS_norm : ‖S - 1‖ ≤ δ := by
    have hhs_ne := Complex.ofReal_ne_zero.mpr hh_s.ne'
    have hS_sub : S - 1 = nearCollinearPerturbationMatrix x_elem h_s k L +
        (h_s ^ 2 : ℂ) • nearCollinearRemainderMatrix x_elem h_s k L := by
      dsimp only [S, Rg, a, p]; rw [hdecomp, smul_add, smul_add, smul_smul, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero 2 hhs_ne), one_smul, one_smul]; abel
    have hEs : ‖(h_s ^ 2 : ℂ) • nearCollinearRemainderMatrix x_elem h_s k L‖ ≤
        (81 / 16) * ε ^ 4 := by
      rw [norm_smul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hh_s.le]
      exact (mul_le_mul_of_nonneg_left hE_le (by positivity)).trans_eq
        (by dsimp only [ε]; field_simp [hh_s.ne'])
    rw [hS_sub]
    exact (norm_add_le _ _).trans ((add_le_add hΔ_le hEs).trans_eq (by dsimp only [δ, ε]))
  have hPD_and_inv : Rg.PosDef ∧ ‖S⁻¹ - 1‖ ≤ 2 * δ ∧ Rg⁻¹ = (h_s ^ 2 : ℂ) • S⁻¹ := by
    cases M with
    | zero =>
      refine ⟨Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_spatialCovarianceMatrix _ _ _,
        fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩, ?_, Subsingleton.elim _ _⟩
      rw [Subsingleton.elim (S⁻¹ - 1) 0, norm_zero]; positivity
    | succ M' =>
      have h1S_half : ‖(1 : Matrix (Fin (M' + 1)) (Fin (M' + 1)) ℂ) - S‖ ≤
          (1 / 2) * (Matrix.isHermitian_one (n := Fin (M' + 1)) (α := ℂ)).minEigenvalue := by
        rw [norm_sub_rev, Matrix.IsHermitian.minEigenvalue_one, mul_one]; exact hS_norm.trans hδ
      have hS_PD := Matrix.PosDef.posDef_of_l2_opNorm_sub_le Matrix.PosDef.one hS_H (by norm_num)
        h1S_half
      have hRg_PD : Rg.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨isHermitian_spatialCovarianceMatrix _ _ _, fun x hx ↦ by
          rw [show Rg = ((h_s ^ 2)⁻¹ : ℝ) • S by
            dsimp [S]; rw [← Complex.coe_smul, smul_smul]; push_cast
            rw [inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh_s.ne')), one_smul],
            smul_mulVec, dotProduct_smul, Complex.real_smul]
          exact mul_pos (by simp [hh_s]) (hS_PD.dotProduct_mulVec_pos hx)⟩
      have hinv := Matrix.PosDef.l2_opNorm_inv_sub_inv_le Matrix.PosDef.one hS_H
        (b := 1 / 2) (by norm_num) h1S_half
      rw [inv_one, Matrix.IsHermitian.minEigenvalue_one,
        norm_sub_rev (1 : Matrix (Fin (M' + 1)) (Fin (M' + 1)) ℂ) S] at hinv
      have hdetS := (Matrix.isUnit_iff_isUnit_det S).mp hS_PD.isUnit
      refine ⟨hRg_PD, hinv.trans ((le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hS_norm zero_le_two)), Matrix.inv_eq_right_inv ?_⟩
      dsimp only [S]; rw [Matrix.mul_smul, ← Matrix.smul_mul, Matrix.mul_nonsing_inv S hdetS]
  set η := h_t / h_s; have h1η_pos : 0 < 1 - η := by linarith
  have hsir_split : optimalMeanSIR a_t Rg - h_s ^ 2 * vecNormSq a_t =
      h_s ^ 2 * (star a_t ⬝ᵥ ((S⁻¹ - 1) *ᵥ a_t)).re := by
    rw [optimalMeanSIR_def, hPD_and_inv.2.2, smul_mulVec, dotProduct_smul, smul_eq_mul,
      show (h_s ^ 2 : ℂ) = ((h_s ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sub_mulVec, one_mulVec,
      dotProduct_sub, Complex.sub_re, (star_dotProduct_self_eq_vecNormSq a_t).2]; ring
  have hquad_err : |optimalMeanSIR a_t Rg - h_s ^ 2 * vecNormSq a_t| ≤
      2 * δ * (h_s ^ 2 * vecNormSq a_t) := by
    rw [hsir_split, abs_mul, abs_of_pos (sq_pos_of_pos hh_s)]
    let u_lp : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 a_t
    let T := Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) (S⁻¹ - 1)
    have hu_sq : ‖u_lp‖ ^ 2 = vecNormSq a_t := by rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]
    have hcs : |(star a_t ⬝ᵥ ((S⁻¹ - 1) *ᵥ a_t)).re| ≤ 2 * δ * vecNormSq a_t :=
      ((show |(star a_t ⬝ᵥ ((S⁻¹ - 1) *ᵥ a_t)).re| ≤ ‖⟪u_lp, T u_lp⟫_ℂ‖ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        exact Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (T.le_opNorm u_lp) (norm_nonneg _)))).trans
        ((le_of_eq (by dsimp [T]; rw [Matrix.l2_opNorm_toEuclideanCLM, ← hu_sq]; ring)).trans
          (mul_le_mul_of_nonneg_right hPD_and_inv.2.1 (vecNormSq_nonneg _)))
    exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
  have hnorm_bounds := target_vecNormSq_approx (L := L) (k := k) hh_s hxm h1η_pos
  refine ⟨hPD_and_inv.1, ?_⟩
  have hinv_sq : 1 / (1 - η) ^ 2 ≤ 7 := (div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (pow_le_pow_left₀ (by norm_num) h1η 2)).trans (by norm_num)
  have hinv_p4 : 1 / (4 * (1 - η) ^ 4) ≤ 10 := (div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1η 4) (by norm_num))).trans
    (by norm_num)
  have hδ_le : δ ≤ 6 * ε ^ 2 + 216 * offDiag * invFresnelOsc h_s k d_min L := by
    have hc1 : (81 / 16 : ℝ) * ε ^ 4 ≤ (81 / 16) * ε ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one heps_pos.le heps_le1 (by norm_num)) (by norm_num)
    have hc2 : (7 / 12 : ℝ) * ε ^ 2 + (81 / 16) * ε ^ 2 ≤ 6 * ε ^ 2 :=
      (le_of_eq (show (7 / 12 : ℝ) * ε ^ 2 + (81 / 16) * ε ^ 2 = (271 / 48) * ε ^ 2 by ring)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ε))
    calc δ = ((7 / 12 : ℝ) * ε ^ 2 + (81 / 16) * ε ^ 4) +
            216 * offDiag * invFresnelOsc h_s k d_min L := by dsimp [δ]; ring
      _ ≤ 6 * ε ^ 2 + 216 * offDiag * invFresnelOsc h_s k d_min L :=
          add_le_add ((add_le_add le_rfl hc1).trans hc2) le_rfl
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have htri : |optimalMeanSIR a_t Rg - (M : ℝ) / (1 - η) ^ 2| ≤
      |optimalMeanSIR a_t Rg - h_s ^ 2 * vecNormSq a_t| +
        |h_s ^ 2 * vecNormSq a_t - (M : ℝ) / (1 - η) ^ 2| := by
    rw [show optimalMeanSIR a_t Rg - (M : ℝ) / (1 - η) ^ 2 =
      (optimalMeanSIR a_t Rg - h_s ^ 2 * vecNormSq a_t) +
        (h_s ^ 2 * vecNormSq a_t - (M : ℝ) / (1 - η) ^ 2) by ring]; exact abs_add_le _ _
  have hpart1 : |optimalMeanSIR a_t Rg - h_s ^ 2 * vecNormSq a_t| ≤
      14 * (M : ℝ) * (6 * ε ^ 2 + 216 * offDiag * invFresnelOsc h_s k d_min L) := by
    calc |optimalMeanSIR a_t Rg - h_s ^ 2 * vecNormSq a_t|
        ≤ 2 * δ * (h_s ^ 2 * vecNormSq a_t) := hquad_err
      _ ≤ 2 * δ * ((M : ℝ) * (1 / (1 - η) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hnorm_bounds.1.trans_eq (by ring)) (by positivity)
      _ ≤ 2 * δ * ((M : ℝ) * 7) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinv_sq (Nat.cast_nonneg M)) (by positivity)
      _ = 14 * (M : ℝ) * δ := by ring
      _ ≤ 14 * (M : ℝ) * (6 * ε ^ 2 + 216 * offDiag * invFresnelOsc h_s k d_min L) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
  have hpart2 : |h_s ^ 2 * vecNormSq a_t - (M : ℝ) / (1 - η) ^ 2| ≤ 10 * (M : ℝ) * ε ^ 2 := by
    calc |h_s ^ 2 * vecNormSq a_t - (M : ℝ) / (1 - η) ^ 2|
        ≤ (M : ℝ) * ε ^ 2 * (1 / (4 * (1 - η) ^ 4)) := hnorm_bounds.2.trans_eq (by ring)
      _ ≤ (M : ℝ) * ε ^ 2 * 10 := mul_le_mul_of_nonneg_left hinv_p4 (by positivity)
      _ = 10 * (M : ℝ) * ε ^ 2 := by ring
  exact (htri.trans (add_le_add hpart1 hpart2)).trans_eq (by ring)

private theorem nearCollinear_optimalMeanSIR_sub_card_of_approx {M : ℕ} {x_elem : Fin M → ℝ}
    {D L h_t h_s k d_min c_t c_osc offDiag : ℝ} (hh_s : 0 < h_s) (hk : 0 < k)
    (hd_pos : 0 < d_min) (hL : 0 < L) (hoff_nn : 0 ≤ offDiag)
    (hδ : (7 / 12) * nearCollinearEps D L h_t h_s ^ 2 +
      216 * offDiag * invFresnelOsc h_s k d_min L +
      (81 / 16) * nearCollinearEps D L h_t h_s ^ 4 ≤ 1 / 2)
    (hht_le : |h_t / h_s| ≤ c_t * nearCollinearEps D L h_t h_s ^ 2)
    (hosc_le : invFresnelOsc h_s k d_min L ≤ c_osc * nearCollinearEps D L h_t h_s ^ 2)
    (happrox :
      let p := collinearElemPos x_elem h_s; let a := nearFieldSteeringVec p k
      let Rg := spatialCovarianceMatrix a (groundLineMeasure L) (groundLineRegion L)
      let a_t := a (nadirTargetPt h_t); let ε := nearCollinearEps D L h_t h_s
      Rg.PosDef ∧
        |optimalMeanSIR a_t Rg - (M : ℝ) / (1 - h_t / h_s) ^ 2| ≤
          (M : ℝ) * (94 * ε ^ 2 + 3024 * offDiag * invFresnelOsc h_s k d_min L)) :
    let p := collinearElemPos x_elem h_s; let a := nearFieldSteeringVec p k
    let Rg := spatialCovarianceMatrix a (groundLineMeasure L) (groundLineRegion L)
    let a_t := a (nadirTargetPt h_t); let ε := nearCollinearEps D L h_t h_s
    Rg.PosDef ∧
      |optimalMeanSIR a_t Rg - (M : ℝ)| ≤
        (M : ℝ) * (94 + 9 * c_t + 3024 * offDiag * c_osc) * ε ^ 2 := by
  intro p a Rg a_t ε
  have hosc_nn : 0 ≤ invFresnelOsc h_s k d_min L := by rw [invFresnelOsc_def]; positivity
  obtain ⟨_, _, hstandoff⟩ :=
    eps_and_standoff_bounds ((le_add_of_nonneg_left (by positivity)).trans hδ)
  have htri : |optimalMeanSIR a_t Rg - (M : ℝ)| ≤
      |optimalMeanSIR a_t Rg - (M : ℝ) / (1 - h_t / h_s) ^ 2| +
        (M : ℝ) * |1 / (1 - h_t / h_s) ^ 2 - 1| := by
    rw [show optimalMeanSIR a_t Rg - (M : ℝ) =
      (optimalMeanSIR a_t Rg - (M : ℝ) / (1 - h_t / h_s) ^ 2) +
        (M : ℝ) * (1 / (1 - h_t / h_s) ^ 2 - 1) by ring]
    refine (abs_add_le _ _).trans_eq ?_; congr 1; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
  exact ⟨happrox.1, (htri.trans (add_le_add (happrox.2.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hosc_le (by positivity))) (Nat.cast_nonneg M)))
    (mul_le_mul_of_nonneg_left (hstandoff.trans (mul_le_mul_of_nonneg_left hht_le (by norm_num)))
      (Nat.cast_nonneg M)))).trans_eq (by ring)⟩

/-- Quantitative near-collinear optimal mean-SIR bound retaining the exact vertical standoff factor
$(1 - h_t / h_s)^{-2}$: whenever
$\frac{7}{12} \varepsilon^2 + 216 M \frac{h_s}{k d_{\min} L} + \frac{81}{16} \varepsilon^4 \le
\frac{1}{2}$, one has $R_g \succ 0$ and
$\left|\rho^\star - \frac{M}{(1 - h_t / h_s)^2}\right| \le
M \left(94 \varepsilon^2 + 3024 M \frac{h_s}{k d_{\min} L}\right)$. -/
theorem nearCollinear_optimalMeanSIR_approx {M : ℕ} {x_elem : Fin M → ℝ}
    {D L h_t h_s k d_min : ℝ} (hh_s : 0 < h_s) (hk : 0 < k) (hd_pos : 0 < d_min) (hL : 0 < L)
    (hxm : ∀ m, |x_elem m| ≤ D / 2) (hd_min : ∀ m n, m ≠ n → d_min ≤ |x_elem m - x_elem n|)
    (hδ : (7 / 12) * nearCollinearEps D L h_t h_s ^ 2 +
      216 * (M : ℝ) * invFresnelOsc h_s k d_min L +
      (81 / 16) * nearCollinearEps D L h_t h_s ^ 4 ≤ 1 / 2) :
    let p := collinearElemPos x_elem h_s
    let a := nearFieldSteeringVec p k
    let Rg := spatialCovarianceMatrix a (groundLineMeasure L) (groundLineRegion L)
    let a_t := a (nadirTargetPt h_t)
    let ε := nearCollinearEps D L h_t h_s
    Rg.PosDef ∧
      |optimalMeanSIR a_t Rg - (M : ℝ) / (1 - h_t / h_s) ^ 2| ≤
        (M : ℝ) * (94 * ε ^ 2 + 3024 * (M : ℝ) * invFresnelOsc h_s k d_min L) :=
  nearCollinear_optimalMeanSIR_approx_core hh_s hk hd_pos hL hxm hd_min (Nat.cast_nonneg M) hδ
    fun heps ↦ (nearCollinear_spatialCovarianceMatrix_expansion hh_s hk hd_pos hL hxm hd_min
      heps).2.2.2.1

/-- Quantitative $\mathcal{O}(\varepsilon^2)$ convergence of $\rho^\star$ to the platform count $M$
when $|h_t / h_s| \le c_t \varepsilon^2$ and $\mathrm{invFresnelOsc} \le c_{\mathrm{osc}}
\varepsilon^2$. -/
theorem nearCollinear_optimalMeanSIR_sub_card_le {M : ℕ} {x_elem : Fin M → ℝ}
    {D L h_t h_s k d_min c_t c_osc : ℝ} (hh_s : 0 < h_s) (hk : 0 < k) (hd_pos : 0 < d_min)
    (hL : 0 < L) (hxm : ∀ m, |x_elem m| ≤ D / 2)
    (hd_min : ∀ m n, m ≠ n → d_min ≤ |x_elem m - x_elem n|)
    (hδ : (7 / 12) * nearCollinearEps D L h_t h_s ^ 2 +
      216 * (M : ℝ) * invFresnelOsc h_s k d_min L +
      (81 / 16) * nearCollinearEps D L h_t h_s ^ 4 ≤ 1 / 2)
    (hht_le : |h_t / h_s| ≤ c_t * nearCollinearEps D L h_t h_s ^ 2)
    (hosc_le : invFresnelOsc h_s k d_min L ≤ c_osc * nearCollinearEps D L h_t h_s ^ 2) :
    let p := collinearElemPos x_elem h_s
    let a := nearFieldSteeringVec p k
    let Rg := spatialCovarianceMatrix a (groundLineMeasure L) (groundLineRegion L)
    let a_t := a (nadirTargetPt h_t)
    let ε := nearCollinearEps D L h_t h_s
    Rg.PosDef ∧
      |optimalMeanSIR a_t Rg - (M : ℝ)| ≤
        (M : ℝ) * (94 + 9 * c_t + 3024 * (M : ℝ) * c_osc) * ε ^ 2 :=
  nearCollinear_optimalMeanSIR_sub_card_of_approx hh_s hk hd_pos hL (Nat.cast_nonneg M) hδ hht_le
    hosc_le (nearCollinear_optimalMeanSIR_approx hh_s hk hd_pos hL hxm hd_min hδ)

/-- High-frequency near-collinear `IsBigO` asymptotic corollary as $s \to 0^+$ along any parameter
family satisfying $\varepsilon(s) = \mathcal{O}(s)$ and
$h_s(s) / (k(s) d_{\min}(s) L(s)) = \mathcal{O}(s^2)$. -/
theorem nearCollinear_asymptotics_isBigO {M : ℕ} (x_elem : ℝ → Fin M → ℝ)
    (D L h_t h_s k d_min : ℝ → ℝ)
    (hgeom : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < h_s s ∧ 0 < k s ∧ 0 < d_min s ∧ 0 < L s ∧
      (∀ m, |x_elem s m| ≤ D s / 2) ∧ (∀ m n, m ≠ n → d_min s ≤ |x_elem s m - x_elem s n|))
    (heps : (fun s ↦ nearCollinearEps (D s) (L s) (h_t s) (h_s s)) =O[𝓝[>] 0] id)
    (hosc : (fun s ↦ invFresnelOsc (h_s s) (k s) (d_min s) (L s)) =O[𝓝[>] 0] (fun s ↦ s ^ 2)) :
    let p := fun s ↦ collinearElemPos (x_elem s) (h_s s)
    let a := fun s ↦ nearFieldSteeringVec (p s) (k s)
    let Rg := fun s ↦ spatialCovarianceMatrix (a s) (groundLineMeasure (L s))
      (groundLineRegion (L s))
    let a_t := fun s ↦ a s (nadirTargetPt (h_t s))
    (∀ᶠ s in 𝓝[>] (0 : ℝ), (Rg s).PosDef) ∧
      ((fun s ↦ optimalMeanSIR (a_t s) (Rg s) - (M : ℝ) / (1 - h_t s / h_s s) ^ 2) =O[𝓝[>] 0]
        (fun s ↦ s ^ 2)) ∧
      (((fun s ↦ h_t s / h_s s) =O[𝓝[>] 0] (fun s ↦ s ^ 2)) →
        (fun s ↦ optimalMeanSIR (a_t s) (Rg s) - (M : ℝ)) =O[𝓝[>] 0] (fun s ↦ s ^ 2)) := by
  intro p a Rg a_t; obtain ⟨C_e, hC_e⟩ := heps.bound; obtain ⟨C_o, hC_o⟩ := hosc.bound
  set c_e := max C_e 0; set c_o := max C_o 0
  have hnorm_bd {u v C : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ‖u‖ ≤ C * ‖v‖) : u ≤ max C 0 * v := by
    rw [Real.norm_eq_abs, abs_of_nonneg hu, Real.norm_eq_abs, abs_of_nonneg hv] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv)
  have hδ_lim : Tendsto (fun s : ℝ ↦ ((7 / 12) * c_e ^ 2 + 216 * (M : ℝ) * c_o) * s ^ 2 +
      (81 / 16) * c_e ^ 4 * s ^ 4) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun s : ℝ ↦ ((7 / 12) * c_e ^ 2 + 216 * (M : ℝ) * c_o) *
      s ^ 2 + (81 / 16) * c_e ^ 4 * s ^ 4).tendsto 0).mono_left nhdsWithin_le_nhds
  have hcore : ∀ᶠ s in 𝓝[>] (0 : ℝ), (Rg s).PosDef ∧
      |optimalMeanSIR (a_t s) (Rg s) - (M : ℝ) / (1 - h_t s / h_s s) ^ 2| ≤
        (M : ℝ) * (94 * c_e ^ 2 + 3024 * (M : ℝ) * c_o) * s ^ 2 ∧
      |1 / (1 - h_t s / h_s s) ^ 2 - 1| ≤ 9 * |h_t s / h_s s| := by
    filter_upwards [self_mem_nhdsWithin, hgeom, hC_e, hC_o,
      hδ_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      s hs_pos ⟨hhs, hk, hd, hL, hxm, hd_min⟩ hbe hbo hsmall
    rw [Set.mem_Ioi] at hs_pos; set ε_s := nearCollinearEps (D s) (L s) (h_t s) (h_s s)
    have hε_pos := (div_pos hL hhs).trans_le
      (div_le_nearCollinearEps (D s) (L s) (h_t s) (h_s s)).2.1
    have ho_pos : 0 ≤ invFresnelOsc (h_s s) (k s) (d_min s) (L s) := by
      rw [invFresnelOsc_def]; positivity
    have hε_le := hnorm_bd hε_pos.le hs_pos.le hbe
    have ho_le := hnorm_bd ho_pos (sq_nonneg s) hbo
    have hε2 : ε_s ^ 2 ≤ c_e ^ 2 * s ^ 2 := (pow_le_pow_left₀ hε_pos.le hε_le 2).trans_eq (by ring)
    have hε4 : ε_s ^ 4 ≤ c_e ^ 4 * s ^ 4 := (pow_le_pow_left₀ hε_pos.le hε_le 4).trans_eq (by ring)
    have hδ_s : (7 / 12) * ε_s ^ 2 +
        216 * (M : ℝ) * invFresnelOsc (h_s s) (k s) (d_min s) (L s) +
        (81 / 16) * ε_s ^ 4 ≤ 1 / 2 :=
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hε2 (by norm_num))
        (mul_le_mul_of_nonneg_left ho_le (by positivity)))
        (mul_le_mul_of_nonneg_left hε4 (by norm_num))).trans ((le_of_eq (by ring)).trans hsmall.le)
    obtain ⟨_, _, hstand⟩ :=
      eps_and_standoff_bounds ((le_add_of_nonneg_left (by positivity)).trans hδ_s)
    obtain ⟨hPD, happ⟩ := nearCollinear_optimalMeanSIR_approx hhs hk hd hL hxm hd_min hδ_s
    exact ⟨hPD, happ.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hε2 (by norm_num))
      (mul_le_mul_of_nonneg_left ho_le (by positivity)))
      (Nat.cast_nonneg M)).trans_eq (by ring)), hstand⟩
  have hbigO_standoff : (fun s ↦ optimalMeanSIR (a_t s) (Rg s) -
      (M : ℝ) / (1 - h_t s / h_s s) ^ 2) =O[𝓝[>] 0] (fun s ↦ s ^ 2) :=
    IsBigO.of_bound ((M : ℝ) * (94 * c_e ^ 2 + 3024 * (M : ℝ) * c_o))
      (hcore.mono fun s hs ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)] using hs.2.1)
  refine ⟨hcore.mono fun _ hs ↦ hs.1, hbigO_standoff, fun hht ↦ ?_⟩
  obtain ⟨C_t, hC_t⟩ := hht.bound; set c_t := max C_t 0
  have hbigO_shift : (fun s ↦ (M : ℝ) / (1 - h_t s / h_s s) ^ 2 - (M : ℝ)) =O[𝓝[>] 0]
      (fun s ↦ s ^ 2) := IsBigO.of_bound (9 * (M : ℝ) * c_t) (by
    filter_upwards [hcore, hC_t] with s hs hbt
    have hη_le := hnorm_bd (abs_nonneg _) (sq_nonneg s)
      (by rwa [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s),
      show (M : ℝ) / (1 - h_t s / h_s s) ^ 2 - (M : ℝ) =
        (M : ℝ) * (1 / (1 - h_t s / h_s s) ^ 2 - 1) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
    exact (mul_le_mul_of_nonneg_left (hs.2.2.trans (mul_le_mul_of_nonneg_left hη_le (by norm_num)))
      (Nat.cast_nonneg M)).trans_eq (by ring))
  simpa only [sub_add_sub_cancel] using hbigO_standoff.add hbigO_shift

/-! ### 4. Harmonic-Number Off-Diagonal Refinement and Sandwich Bounds -/

/-- Twice the $(M - 1)$-th harmonic number $S_M = 2 H_{M - 1} = 2 \sum_{j=1}^{M-1} \frac{1}{j}$
governing ordered off-diagonal Fresnel interference sums across $M$ elements. -/
noncomputable def harmonicOffDiagSum (M : ℕ) : ℝ := 2 * (harmonic (M - 1) : ℝ)

theorem harmonicOffDiagSum_def (M : ℕ) :
    harmonicOffDiagSum M = 2 * (harmonic (M - 1) : ℝ) := by rfl

private theorem harmonic_nonneg_rat (n : ℕ) : 0 ≤ harmonic n := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ k ih => rw [harmonic_succ]; exact add_nonneg ih (by positivity)

/-- `harmonicOffDiagSum M` is non-negative for every `M : ℕ`. -/
theorem harmonicOffDiagSum_nonneg (M : ℕ) : 0 ≤ harmonicOffDiagSum M := by
  rw [harmonicOffDiagSum_def]
  exact mul_nonneg zero_le_two (Rat.cast_nonneg.mpr (harmonic_nonneg_rat (M - 1)))

/-- Logarithmic upper bound $S_M \le 2 (1 + \ln M)$ for every $M \ge 1$. -/
theorem harmonicOffDiagSum_le (M : ℕ) [NeZero M] :
    harmonicOffDiagSum M ≤ 2 * (1 + Real.log M) := by
  rw [harmonicOffDiagSum_def]
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp [harmonic_zero, Real.log_one]
  · have h1 := harmonic_le_one_add_log (M - 1)
    have hlog : Real.log ((M - 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) := by
      refine Real.log_le_log ?_ (by exact_mod_cast Nat.sub_le M 1)
      exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hM2)
    linarith

private theorem l2_opNorm_le_row_sum_of_isHermitian {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ m : Fin M, ∑ n : Fin M, ‖A m n‖ ≤ B) : ‖A‖ ≤ B := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A).opNorm_le_bound hB fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow_sq : ∀ m : Fin M, ‖(Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A x).ofLp m‖ ^ 2 ≤
      B * ∑ n : Fin M, ‖A m n‖ * ‖x.ofLp n‖ ^ 2 := fun m ↦ by
    have hmul : (Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A x).ofLp m =
        ∑ n : Fin M, A m n * x.ofLp n := by
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    have h1 : ‖∑ n : Fin M, A m n * x.ofLp n‖ ≤
        ∑ n : Fin M, Real.sqrt ‖A m n‖ * (Real.sqrt ‖A m n‖ * ‖x.ofLp n‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have h2 : (∑ n : Fin M, Real.sqrt ‖A m n‖ * (Real.sqrt ‖A m n‖ * ‖x.ofLp n‖)) ^ 2 ≤
        (∑ n : Fin M, Real.sqrt ‖A m n‖ ^ 2) *
          ∑ n : Fin M, (Real.sqrt ‖A m n‖ * ‖x.ofLp n‖) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have h3 : (∑ n : Fin M, Real.sqrt ‖A m n‖ ^ 2) = ∑ n : Fin M, ‖A m n‖ :=
      Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt (norm_nonneg _)
    have h4 : (∑ n : Fin M, (Real.sqrt ‖A m n‖ * ‖x.ofLp n‖) ^ 2) =
        ∑ n : Fin M, ‖A m n‖ * ‖x.ofLp n‖ ^ 2 :=
      Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [hmul]
    calc ‖∑ n : Fin M, A m n * x.ofLp n‖ ^ 2
        ≤ (∑ n : Fin M, Real.sqrt ‖A m n‖ * (Real.sqrt ‖A m n‖ * ‖x.ofLp n‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ n : Fin M, ‖A m n‖) * ∑ n : Fin M, ‖A m n‖ * ‖x.ofLp n‖ ^ 2 := by
          simpa only [h3, h4] using h2
      _ ≤ B * ∑ n : Fin M, ‖A m n‖ * ‖x.ofLp n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow m)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
  calc ∑ m : Fin M, ‖(Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A x).ofLp m‖ ^ 2
      ≤ ∑ m : Fin M, B * ∑ n : Fin M, ‖A m n‖ * ‖x.ofLp n‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ hrow_sq m
    _ = B * ∑ n : Fin M, (∑ m : Fin M, ‖A m n‖) * ‖x.ofLp n‖ ^ 2 := by
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ by rw [Finset.sum_mul]
    _ ≤ B * ∑ n : Fin M, B * ‖x.ofLp n‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) hB
        have hcol : ∑ m : Fin M, ‖A m n‖ = ∑ m : Fin M, ‖A n m‖ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hnm : star (A n m) = A m n := congrArg (· m n) hA.eq
          rw [← hnm, norm_star]
        rw [hcol]
        exact mul_le_mul_of_nonneg_right (hrow n) (sq_nonneg _)
    _ = B ^ 2 * ∑ n : Fin M, ‖x.ofLp n‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring

private theorem harmonic_mono {a b : ℕ} (hab : a ≤ b) : harmonic a ≤ harmonic b := by
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    refine ih.trans ?_
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)

private theorem max_sub_ge_card_mul_of_separated {M : ℕ} {y : Fin M → ℝ} {y₀ d_min : ℝ}
    (_hd_pos : 0 < d_min) :
    ∀ S : Finset (Fin M), S.Nonempty → (∀ n ∈ S, y₀ + d_min ≤ y n) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → d_min ≤ |y i - y j|) →
      ∃ n_max ∈ S, (∀ n ∈ S, y n ≤ y n_max) ∧ y₀ + (S.card : ℝ) * d_min ≤ y n_max := by
  have hmain : ∀ k : ℕ, ∀ S : Finset (Fin M), S.card = k → S.Nonempty →
      (∀ n ∈ S, y₀ + d_min ≤ y n) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → d_min ≤ |y i - y j|) →
      ∃ n_max ∈ S, (∀ n ∈ S, y n ≤ y n_max) ∧ y₀ + (S.card : ℝ) * d_min ≤ y n_max := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard hS hy₀ hsep
      obtain ⟨n_max, hn_mem, hn_max⟩ := Finset.exists_max_image S y hS
      refine ⟨n_max, hn_mem, hn_max, ?_⟩
      rcases Nat.eq_or_lt_of_le (Finset.card_pos.mpr hS) with hk1 | hk2
      · rw [← hk1, Nat.cast_one, one_mul]; exact hy₀ n_max hn_mem
      · let S' := S.erase n_max
        have hS'_ne : S'.Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hn_mem]; omega
        have hS'_lt : S'.card < k := by
          dsimp only [S']
          rw [Finset.card_erase_of_mem hn_mem, hcard]
          have : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr hS
          omega
        obtain ⟨n'_max, hn'_mem, _, hn'_ge⟩ := ih S'.card hS'_lt S' rfl hS'_ne
          (fun n hn ↦ hy₀ n (Finset.mem_of_mem_erase hn))
          (fun i hi j hj hij ↦
            hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
        have hne : n_max ≠ n'_max := (Finset.ne_of_mem_erase hn'_mem).symm
        have hle : y n'_max ≤ y n_max := hn_max n'_max (Finset.erase_subset _ _ hn'_mem)
        have hgap : d_min ≤ y n_max - y n'_max := by
          have h := hsep n_max hn_mem n'_max (Finset.mem_of_mem_erase hn'_mem) hne
          rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at h
        have hcard_eq : (S.card : ℝ) = (S'.card : ℝ) + 1 := by
          have h1 : S'.card + 1 = S.card := by
            rw [Finset.card_erase_of_mem hn_mem]; have := Finset.card_pos.mpr hS; omega
          exact_mod_cast h1.symm
        rw [hcard_eq]
        linarith
  exact fun S hS hy₀ hsep ↦ hmain S.card S rfl hS hy₀ hsep

private theorem sum_inv_sub_le_harmonic_on {M : ℕ} {y : Fin M → ℝ} {y₀ d_min : ℝ}
    (hd_pos : 0 < d_min) :
    ∀ S : Finset (Fin M), (∀ n ∈ S, y₀ + d_min ≤ y n) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → d_min ≤ |y i - y j|) →
      ∑ n ∈ S, (y n - y₀)⁻¹ ≤ (harmonic S.card : ℝ) * d_min⁻¹ := by
  have hmain : ∀ k : ℕ, ∀ S : Finset (Fin M), S.card = k →
      (∀ n ∈ S, y₀ + d_min ≤ y n) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → d_min ≤ |y i - y j|) →
      ∑ n ∈ S, (y n - y₀)⁻¹ ≤ (harmonic S.card : ℝ) * d_min⁻¹ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard hy₀ hsep
      rcases S.eq_empty_or_nonempty with rfl | hS
      · simp [harmonic_zero]
      · obtain ⟨n_max, hn_mem, _, hn_ge⟩ :=
          max_sub_ge_card_mul_of_separated hd_pos S hS hy₀ hsep
        let S' := S.erase n_max
        have hS'_lt : S'.card < k := by
          dsimp only [S']
          rw [Finset.card_erase_of_mem hn_mem, hcard]
          have : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr hS
          omega
        have hih := ih S'.card hS'_lt S' rfl
          (fun n hn ↦ hy₀ n (Finset.mem_of_mem_erase hn))
          (fun i hi j hj hij ↦
            hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
        have hterm : (y n_max - y₀)⁻¹ ≤ ((S.card : ℝ)⁻¹) * d_min⁻¹ := by
          have hpos_card : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
          have hmul : (S.card : ℝ) * d_min ≤ y n_max - y₀ := by linarith
          calc (y n_max - y₀)⁻¹ ≤ ((S.card : ℝ) * d_min)⁻¹ := inv_anti₀ (by positivity) hmul
            _ = ((S.card : ℝ)⁻¹) * d_min⁻¹ := by rw [mul_inv]
        have hcard_S : S.card = S'.card + 1 := by
          rw [Finset.card_erase_of_mem hn_mem]; have := Finset.card_pos.mpr hS; omega
        rw [← Finset.add_sum_erase S (fun n ↦ (y n - y₀)⁻¹) hn_mem]
        calc (y n_max - y₀)⁻¹ + ∑ n ∈ S', (y n - y₀)⁻¹
            ≤ ((S.card : ℝ)⁻¹) * d_min⁻¹ + (harmonic S'.card : ℝ) * d_min⁻¹ :=
              add_le_add hterm hih
          _ = (harmonic (S'.card + 1) : ℝ) * d_min⁻¹ := by
              rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, hcard_S]
              push_cast; ring
          _ = (harmonic S.card : ℝ) * d_min⁻¹ := by rw [← hcard_S]
  exact fun S hy₀ hsep ↦ hmain S.card S rfl hy₀ hsep

private theorem sum_inv_abs_sub_le_harmonic {M : ℕ} {x_elem : Fin M → ℝ} {d_min : ℝ}
    (hd_pos : 0 < d_min) (hd_min : ∀ m n, m ≠ n → d_min ≤ |x_elem m - x_elem n|)
    (m : Fin M) :
    ∑ n : Fin M, (if m = n then (0 : ℝ) else |x_elem m - x_elem n|⁻¹) ≤
      harmonicOffDiagSum M * d_min⁻¹ := by
  let R : Finset (Fin M) := (Finset.univ.erase m).filter (fun n ↦ x_elem m < x_elem n)
  let L : Finset (Fin M) := (Finset.univ.erase m).filter (fun n ↦ x_elem n < x_elem m)
  have hRL_disj : Disjoint R L := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hRL_union : R ∪ L = Finset.univ.erase m := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, R, L]
    constructor
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    · intro hnm
      have hne : x_elem m ≠ x_elem n := fun heq ↦ by
        have h := hd_min m n (Ne.symm hnm)
        rw [heq, sub_self, abs_zero] at h; linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hnm, hlt⟩
      · exact Or.inr ⟨hnm, hgt⟩
  have hsum_split : ∑ n : Fin M, (if m = n then (0 : ℝ) else |x_elem m - x_elem n|⁻¹) =
      (∑ n ∈ R, (x_elem n - x_elem m)⁻¹) + ∑ n ∈ L, ((-x_elem n) - (-x_elem m))⁻¹ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    simp only [↓reduceIte, zero_add]
    have hcongr : ∑ n ∈ Finset.univ.erase m,
        (if m = n then (0 : ℝ) else |x_elem m - x_elem n|⁻¹) =
        ∑ n ∈ Finset.univ.erase m, |x_elem m - x_elem n|⁻¹ :=
      Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.ne_of_mem_erase hn).symm]
    rw [hcongr, ← hRL_union, Finset.sum_union hRL_disj]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : x_elem m < x_elem n := (Finset.mem_filter.mp hn).2
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : x_elem n < x_elem m := (Finset.mem_filter.mp hn).2
      rw [abs_of_pos (sub_pos.mpr hlt)]; ring_nf
  have hR_le : ∑ n ∈ R, (x_elem n - x_elem m)⁻¹ ≤ (harmonic (M - 1) : ℝ) * d_min⁻¹ := by
    have h1 := sum_inv_sub_le_harmonic_on hd_pos R
      (fun n hn ↦ by
        have hn' := Finset.mem_filter.mp hn
        have h := hd_min m n (Finset.ne_of_mem_erase hn'.1).symm
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hn'.2)] at h; linarith)
      (fun i _ j _ hij ↦ hd_min i j hij)
    have hcard : R.card ≤ M - 1 := by
      have hsub := Finset.card_le_card
        (Finset.filter_subset (fun n ↦ x_elem m < x_elem n) (Finset.univ.erase m))
      simpa [Finset.card_erase_of_mem (Finset.mem_univ m)] using hsub
    have hhar : (harmonic R.card : ℝ) ≤ (harmonic (M - 1) : ℝ) := by
      exact_mod_cast harmonic_mono hcard
    exact h1.trans (mul_le_mul_of_nonneg_right hhar (by positivity))
  have hL_le : ∑ n ∈ L, ((-x_elem n) - (-x_elem m))⁻¹ ≤ (harmonic (M - 1) : ℝ) * d_min⁻¹ := by
    have h1 := sum_inv_sub_le_harmonic_on (y := fun n ↦ -x_elem n) (y₀ := -x_elem m) hd_pos L
      (fun n hn ↦ by
        have hn' := Finset.mem_filter.mp hn
        have h := hd_min m n (Finset.ne_of_mem_erase hn'.1).symm
        rw [abs_of_pos (sub_pos.mpr hn'.2)] at h; linarith)
      (fun i _ j _ hij ↦ by
        have h := hd_min i j hij
        rwa [show -x_elem i - -x_elem j = -(x_elem i - x_elem j) by ring, abs_neg])
    have hcard : L.card ≤ M - 1 := by
      have hsub := Finset.card_le_card
        (Finset.filter_subset (fun n ↦ x_elem n < x_elem m) (Finset.univ.erase m))
      simpa [Finset.card_erase_of_mem (Finset.mem_univ m)] using hsub
    have hhar : (harmonic L.card : ℝ) ≤ (harmonic (M - 1) : ℝ) := by
      exact_mod_cast harmonic_mono hcard
    exact h1.trans (mul_le_mul_of_nonneg_right hhar (by positivity))
  rw [hsum_split, harmonicOffDiagSum_def]
  exact (add_le_add hR_le hL_le).trans_eq (by ring)

/-- Harmonic-number refinement of `nearCollinear_spatialCovarianceMatrix_expansion`:
replaces the linear $M$ factor in the off-diagonal Fresnel norm bound with $S_M = 2 H_{M - 1} \le
2 (1 + \ln M)$. -/
theorem nearCollinear_spatialCovarianceMatrix_expansion_harmonic {M : ℕ} {x_elem : Fin M → ℝ}
    {D L h_t h_s k d_min : ℝ} (hh_s : 0 < h_s) (hk : 0 < k) (hd_pos : 0 < d_min) (hL : 0 < L)
    (hxm : ∀ m, |x_elem m| ≤ D / 2) (hd_min : ∀ m n, m ≠ n → d_min ≤ |x_elem m - x_elem n|)
    (heps_le : nearCollinearEps D L h_t h_s ≤ 1) :
    let Rg := spatialCovarianceMatrix
      (nearFieldSteeringVec (collinearElemPos x_elem h_s) k)
      (groundLineMeasure L) (groundLineRegion L)
    let Δ := nearCollinearPerturbationMatrix x_elem h_s k L
    let E := nearCollinearRemainderMatrix x_elem h_s k L
    let ε := nearCollinearEps D L h_t h_s
    Rg = ((h_s ^ 2)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) + ((h_s ^ 2)⁻¹ : ℂ) • Δ + E ∧
      Δ.IsHermitian ∧ E.IsHermitian ∧
      ‖Δ‖ ≤ (7 / 12) * ε ^ 2 +
        216 * harmonicOffDiagSum M * invFresnelOsc h_s k d_min L ∧
      ‖E‖ ≤ (81 / 16) * ε ^ 4 / h_s ^ 2 := by
  intro Rg Δ E ε
  obtain ⟨hdecomp, hΔ_H, hE_H, _, hE_le⟩ :=
    nearCollinear_spatialCovarianceMatrix_expansion hh_s hk hd_pos hL hxm hd_min heps_le
  have hbounds := div_le_nearCollinearEps D L h_t h_s
  have hD_le := (div_le_iff₀ hh_s).mp hbounds.1
  have hL_le := (div_le_iff₀ hh_s).mp hbounds.2.1
  set Δ_diag : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun m n ↦
    if m = n then ((-((L ^ 2 / 3 + x_elem m ^ 2) / h_s ^ 2) : ℝ) : ℂ) else 0
  set Δ_off : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun m n ↦
    if m = n then 0 else (h_s ^ 2 : ℂ) * Rg m n
  have hΔ_split : Δ = Δ_diag + Δ_off := by
    ext m n; by_cases hmn : m = n <;> simp [Δ, Δ_diag, Δ_off, Rg, hmn]
  have hΔ_diag_le : ‖Δ_diag‖ ≤ (7 / 12) * ε ^ 2 := by
    refine l2_opNorm_le_of_offDiag_eq_zero (by positivity)
      (fun m n hmn ↦ by simp [Δ_diag, hmn]) fun m ↦ ?_
    simp only [Δ_diag, Matrix.of_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (L ^ 2 / 3 + x_elem m ^ 2) / h_s ^ 2)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (by linarith [hxm m] : |x_elem m| ≤ ε * h_s / 2) 2
    rw [sq_abs] at h1; rw [div_le_iff₀ (sq_pos_of_pos hh_s)]
    nlinarith [pow_le_pow_left₀ hL.le hL_le 2]
  have hΔ_off_H : Δ_off.IsHermitian := by
    ext m n; rw [conjTranspose_apply]; by_cases hmn : m = n
    · subst hmn; simp [Δ_off]
    · have hRg_H := isHermitian_spatialCovarianceMatrix
        (nearFieldSteeringVec (collinearElemPos x_elem h_s) k)
        (groundLineMeasure L) (groundLineRegion L)
      have hRg_sym : star (Rg n m) = Rg m n := by
        simpa using congrArg (· m n) hRg_H.eq
      have hnmn : n ≠ m := Ne.symm hmn
      simp only [Δ_off, Matrix.of_apply, hnmn, hmn, ↓reduceIte, star_mul', hRg_sym, RCLike.star_def,
        map_pow, Complex.conj_ofReal]
  have hΔ_off_le : ‖Δ_off‖ ≤ 216 * harmonicOffDiagSum M * invFresnelOsc h_s k d_min L := by
    refine l2_opNorm_le_row_sum_of_isHermitian hΔ_off_H
      (by have := harmonicOffDiagSum_nonneg M; rw [invFresnelOsc_def]; positivity) fun m ↦ ?_
    have hrow_le : ∑ n : Fin M, ‖Δ_off m n‖ ≤
        ∑ n : Fin M, (216 * (h_s / (k * L))) *
          (if m = n then (0 : ℝ) else |x_elem m - x_elem n|⁻¹) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      by_cases hmn : m = n
      · simp [Δ_off, hmn]
      · simp only [hmn, ↓reduceIte]
        have hdx_pos : 0 < |x_elem m - x_elem n| := hd_pos.trans_le (hd_min m n hmn)
        have h1 := offDiag_perturbation_entry_le_abs_diff hh_s hk hL hxm heps_le hmn hdx_pos
        have hΔ_eq : Δ_off m n = nearCollinearPerturbationMatrix x_elem h_s k L m n := by
          simp [Δ_off, hmn, Rg]
        rw [hΔ_eq]
        refine h1.trans_eq ?_
        rw [invFresnelOsc_def]; field_simp [hh_s.ne', hk.ne', hL.ne', hdx_pos.ne']
    rw [← Finset.mul_sum] at hrow_le
    refine hrow_le.trans ?_
    calc (216 * (h_s / (k * L))) *
          ∑ n : Fin M, (if m = n then (0 : ℝ) else |x_elem m - x_elem n|⁻¹)
        ≤ (216 * (h_s / (k * L))) * (harmonicOffDiagSum M * d_min⁻¹) :=
          mul_le_mul_of_nonneg_left (sum_inv_abs_sub_le_harmonic hd_pos hd_min m) (by positivity)
      _ = 216 * harmonicOffDiagSum M * invFresnelOsc h_s k d_min L := by
          rw [invFresnelOsc_def]; field_simp [hh_s.ne', hk.ne', hd_pos.ne', hL.ne']
  exact ⟨hdecomp, hΔ_H, hE_H,
    by rw [hΔ_split]; exact (norm_add_le _ _).trans (add_le_add hΔ_diag_le hΔ_off_le), hE_le⟩

/-- Quantitative harmonic-number sandwich bound on $\rho^\star$ around $M / (1 - h_t / h_s)^2$
with logarithmic off-diagonal factor $S_M = 2 H_{M - 1} \le 2 (1 + \ln M)$. -/
theorem nearCollinear_optimalMeanSIR_harmonic_sandwich {M : ℕ} {x_elem : Fin M → ℝ}
    {D L h_t h_s k d_min : ℝ} (hh_s : 0 < h_s) (hk : 0 < k) (hd_pos : 0 < d_min) (hL : 0 < L)
    (hxm : ∀ m, |x_elem m| ≤ D / 2) (hd_min : ∀ m n, m ≠ n → d_min ≤ |x_elem m - x_elem n|)
    (hδ : (7 / 12) * nearCollinearEps D L h_t h_s ^ 2 +
      216 * harmonicOffDiagSum M * invFresnelOsc h_s k d_min L +
      (81 / 16) * nearCollinearEps D L h_t h_s ^ 4 ≤ 1 / 2) :
    let p := collinearElemPos x_elem h_s; let a := nearFieldSteeringVec p k
    let Rg := spatialCovarianceMatrix a (groundLineMeasure L) (groundLineRegion L)
    let a_t := a (nadirTargetPt h_t); let ε := nearCollinearEps D L h_t h_s
    let err := (M : ℝ) * (94 * ε ^ 2 +
      3024 * harmonicOffDiagSum M * invFresnelOsc h_s k d_min L)
    Rg.PosDef ∧
      (M : ℝ) / (1 - h_t / h_s) ^ 2 - err ≤ optimalMeanSIR a_t Rg ∧
      optimalMeanSIR a_t Rg ≤ (M : ℝ) / (1 - h_t / h_s) ^ 2 + err ∧
      (M ≠ 0 → harmonicOffDiagSum M ≤ 2 * (1 + Real.log M)) := by
  intro p a Rg a_t ε err
  obtain ⟨hPD, habs_le⟩ := nearCollinear_optimalMeanSIR_approx_core hh_s hk hd_pos hL hxm hd_min
    (harmonicOffDiagSum_nonneg M) hδ fun heps ↦
      (nearCollinear_spatialCovarianceMatrix_expansion_harmonic hh_s hk hd_pos hL hxm hd_min
        heps).2.2.2.1
  obtain ⟨hlow, hup⟩ := abs_sub_le_iff.mp habs_le
  refine ⟨hPD, by linarith, by linarith, fun hM ↦ ?_⟩
  have : NeZero M := ⟨hM⟩
  exact harmonicOffDiagSum_le M

/-- Quantitative harmonic-number convergence bound around $M$ when $|h_t / h_s| \le c_t
\varepsilon^2$ and $\mathrm{invFresnelOsc} \le c_{\mathrm{osc}} \varepsilon^2$, replacing the
$M^2$ factor by $M S_M \le 2 M (1 + \ln M)$. -/
theorem nearCollinear_optimalMeanSIR_sub_card_harmonic_le {M : ℕ} {x_elem : Fin M → ℝ}
    {D L h_t h_s k d_min c_t c_osc : ℝ} (hh_s : 0 < h_s) (hk : 0 < k) (hd_pos : 0 < d_min)
    (hL : 0 < L) (hxm : ∀ m, |x_elem m| ≤ D / 2)
    (hd_min : ∀ m n, m ≠ n → d_min ≤ |x_elem m - x_elem n|)
    (hδ : (7 / 12) * nearCollinearEps D L h_t h_s ^ 2 +
      216 * harmonicOffDiagSum M * invFresnelOsc h_s k d_min L +
      (81 / 16) * nearCollinearEps D L h_t h_s ^ 4 ≤ 1 / 2)
    (hht_le : |h_t / h_s| ≤ c_t * nearCollinearEps D L h_t h_s ^ 2)
    (hosc_le : invFresnelOsc h_s k d_min L ≤ c_osc * nearCollinearEps D L h_t h_s ^ 2) :
    let p := collinearElemPos x_elem h_s; let a := nearFieldSteeringVec p k
    let Rg := spatialCovarianceMatrix a (groundLineMeasure L) (groundLineRegion L)
    let a_t := a (nadirTargetPt h_t); let ε := nearCollinearEps D L h_t h_s
    Rg.PosDef ∧
      |optimalMeanSIR a_t Rg - (M : ℝ)| ≤
        (M : ℝ) * (94 + 9 * c_t + 3024 * harmonicOffDiagSum M * c_osc) * ε ^ 2 := by
  intro p a Rg a_t ε
  obtain ⟨hPD, hlow, hup, _⟩ :=
    nearCollinear_optimalMeanSIR_harmonic_sandwich hh_s hk hd_pos hL hxm hd_min hδ
  exact nearCollinear_optimalMeanSIR_sub_card_of_approx hh_s hk hd_pos hL
    (harmonicOffDiagSum_nonneg M) hδ hht_le hosc_le
    ⟨hPD, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩

end Papers.arxiv_2607_10764
