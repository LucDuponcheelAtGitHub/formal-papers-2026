module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Moriba Kemessia Jah, "The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets
Popperian Falsification — A Possibilistic Minimax-Entropy Optimality Proof",
arXiv:2603.10065 (v1, 2026), https://arxiv.org/abs/2603.10065v2.
Original paper copyright (c) 2026 Moriba Kemessia Jah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.MeasureTheory.Integral.PowerMean
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2603_10065.EntropyLemma

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Gaussian Limit: Recovery of the Kalman Filter and Hölder Power Mean Bridge

Formalizes Section 5 (`\label{sec:gaussian}`, lines 535–584) of Moriba Kemessia Jah, *The
Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets Popperian Falsification*
(`arXiv:2603.10065v2`), under standard Lean axioms on top of
`Papers.arxiv_2603_10065.EntropyLemma`, `PaperLib.Probability.Filtering.KalmanRecursion`,
and `PaperLib.MeasureTheory.Integral.PowerMean`.

## Source correspondence (`ESPF_Optimality_v5.tex`)

- Section 5, Def 5.1 (lines 538–540): `GaussianEpistemicLimit`,
  `standardGaussianEpistemicLimit`, `standardGaussianEpistemicLimit_obsMatrix_ne_zero`,
  `standardGaussianEpistemicLimit_obsModel_zero`, `gaussianPossibilityProfile`,
  `gaussianConfidenceEllipsoid`, `gaussianAlphaCutVolume`, `volume_gaussianConfidenceEllipsoid`.
- Section 5, Thm 5.2 (lines 542–548, 573–578): `integrableOn_log_neg_log_Ioo`,
  `intervalIntegral_log_neg_two_mul_log`, `gaussianPossibilisticEntropy`,
  `gaussianPossibilisticEntropy_eq`, `gaussianDifferentialEntropy`,
  `gaussianPossibilisticEntropy_eq_gaussianDifferentialEntropy_sub`,
  `gaussianPossibilisticEntropy_le_iff_det_le`, `gaussianPossibilisticEntropy_lt_iff_det_lt`,
  `kalmanJosephCov`, `kalmanJosephCov_eq_kalmanMeasUpdateCov_add`,
  `gaussianPossibilisticEntropy_kalmanFilterGain_le`,
  `gaussianPossibilisticEntropy_kalmanFilterGain_lt_of_ne`,
  `GaussianEpistemicLimit.possibilisticEntropy`, `GaussianEpistemicLimit.kalmanPostCov`,
  `GaussianEpistemicLimit.josephPostCov`, `GaussianEpistemicLimit.possibilisticEntropy_eq`,
  `GaussianEpistemicLimit.possibilisticEntropy_eq_differentialEntropy_sub`,
  `GaussianEpistemicLimit.kalmanPostCov_eq_inv_precision`,
  `GaussianEpistemicLimit.kalmanFilterGain_eq_kalmanPostCov_mul_inv`,
  `GaussianEpistemicLimit.kalmanFilterGain_le`,
  `GaussianEpistemicLimit.kalmanFilterGain_lt_of_ne`.
- Section 5, Rem 5.3 (`\label{rem:holder}`, lines 550–579): `espfLogHolderMean`,
  `espfLogHolderMean_zero_eq_integral`,
  `espfLogHolderMean_zero_gaussianPossibilisticEntropy_eq`,
  `tendsto_log_powerMean_gaussianAlphaCutVolume_zero`, `tendsto_espfLogHolderMean_zero`,
  `tendsto_espfLogHolderMean_atTop`, `tendsto_espfLogHolderMean_atBot`,
  `monotone_espfLogHolderMean`, `strictMono_espfLogHolderMean_iff`, `holder_hierarchy_chain`,
  `log_ellipsoidVolume_ne_log_det_oneDim`.
- Section 5, Cor 5.4 (lines 581–583): `espf_kalman_recovery_and_nongaussian_hierarchy`
  (omitting the non-Gaussian optimality clause depending on refuted Theorem 4.1).

## Formalization Notes

- Remark 5.3 (line 562) writes $\log V_0 = \log \det(\mathrm{MVEE})$, omitting both $\frac{1}{2}$
  and $\kappa_n = \log c_n$ in $\log V = \frac{1}{2} \log \det \Pi + \kappa_n$
  (`log_ellipsoidVolume_ne_log_det_oneDim`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Interval Topology

namespace Papers.arxiv_2603_10065

/-! ### 1. Gaussian epistemic limit, confidence ellipsoids, and Lebesgue volume -/

section GaussianEpistemicLimitDefs

/-- A Gaussian epistemic limit in state dimension $n$ and measurement dimension $m$:
positive-definite covariances $\Sigma_k, R \succ 0$, state mean $\hat{x}_k$, and linear
measurement/dynamics matrices $H, F$. -/
@[ext]
structure GaussianEpistemicLimit (n m : ℕ) where
  /-- State covariance matrix $\Sigma_k$. -/
  stateCov : Matrix (Fin n) (Fin n) ℝ
  /-- State mean / estimate $\hat{x}_k$. -/
  stateMean : Fin n → ℝ
  /-- Linear measurement matrix $H$. -/
  obsMatrix : Matrix (Fin m) (Fin n) ℝ
  /-- Linear dynamics matrix $F$. -/
  dynMatrix : Matrix (Fin n) (Fin n) ℝ
  /-- Measurement noise covariance matrix $R$. -/
  obsCov : Matrix (Fin m) (Fin m) ℝ
  /-- Positive definiteness $\Sigma_k \succ 0$. -/
  stateCov_posDef : stateCov.PosDef
  /-- Positive definiteness $R \succ 0$. -/
  obsCov_posDef : obsCov.PosDef

/-- The linear measurement model $h(x) = H x$. -/
def GaussianEpistemicLimit.obsModel {n m : ℕ}
    (G : GaussianEpistemicLimit n m) (x : Fin n → ℝ) : Fin m → ℝ :=
  G.obsMatrix *ᵥ x

/-- Definitional unfolding of `GaussianEpistemicLimit.obsModel`. -/
theorem GaussianEpistemicLimit.obsModel_def {n m : ℕ}
    (G : GaussianEpistemicLimit n m) (x : Fin n → ℝ) :
    G.obsModel x = G.obsMatrix *ᵥ x := by rfl

/-- The linear dynamics model $f(x) = F x$. -/
def GaussianEpistemicLimit.dynModel {n m : ℕ}
    (G : GaussianEpistemicLimit n m) (x : Fin n → ℝ) : Fin n → ℝ :=
  G.dynMatrix *ᵥ x

/-- Definitional unfolding of `GaussianEpistemicLimit.dynModel`. -/
theorem GaussianEpistemicLimit.dynModel_def {n m : ℕ}
    (G : GaussianEpistemicLimit n m) (x : Fin n → ℝ) :
    G.dynModel x = G.dynMatrix *ᵥ x := by rfl

/-- In a `GaussianEpistemicLimit`, $\det \Sigma_k > 0$. -/
theorem GaussianEpistemicLimit.stateCov_det_pos {n m : ℕ}
    (G : GaussianEpistemicLimit n m) : 0 < G.stateCov.det :=
  G.stateCov_posDef.det_pos

/-- In a `GaussianEpistemicLimit`, $\det R > 0$. -/
theorem GaussianEpistemicLimit.obsCov_det_pos {n m : ℕ}
    (G : GaussianEpistemicLimit n m) : 0 < G.obsCov.det :=
  G.obsCov_posDef.det_pos

/-- Canonical unit-covariance `GaussianEpistemicLimit` in dimensions $(n, m)$ with
coordinate-projection observation matrix $(H)_{ij} = \delta_{ij}$. -/
def standardGaussianEpistemicLimit (n m : ℕ) : GaussianEpistemicLimit n m where
  stateCov := 1
  stateMean := 0
  obsMatrix := Matrix.of fun i j ↦ if i.val = j.val then (1 : ℝ) else 0
  dynMatrix := 1
  obsCov := 1
  stateCov_posDef := Matrix.PosDef.one
  obsCov_posDef := Matrix.PosDef.one

/-- Entry evaluation of the measurement matrix in `standardGaussianEpistemicLimit`. -/
@[simp, grind =]
theorem standardGaussianEpistemicLimit_obsMatrix_apply {n m : ℕ} (i : Fin m) (j : Fin n) :
    (standardGaussianEpistemicLimit n m).obsMatrix i j = if i.val = j.val then 1 else 0 := by
  rfl

/-- For $n, m > 0$, `standardGaussianEpistemicLimit` has a nonzero observation matrix. -/
theorem standardGaussianEpistemicLimit_obsMatrix_ne_zero {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (standardGaussianEpistemicLimit n m).obsMatrix ≠ 0 := by
  intro h
  have h00 : (standardGaussianEpistemicLimit n m).obsMatrix ⟨0, hm⟩ ⟨0, hn⟩ = 0 := by
    rw [h]; rfl
  rw [standardGaussianEpistemicLimit_obsMatrix_apply] at h00
  simp at h00

/-- For $n, m > 0$, the measurement model of `standardGaussianEpistemicLimit` faithfully observes
coordinate $0$. -/
theorem standardGaussianEpistemicLimit_obsModel_zero {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℝ) :
    (standardGaussianEpistemicLimit n m).obsModel x ⟨0, hm⟩ = x ⟨0, hn⟩ := by
  rw [GaussianEpistemicLimit.obsModel_def, Matrix.mulVec, dotProduct]
  have hsum :
      ∑ j : Fin n, (standardGaussianEpistemicLimit n m).obsMatrix ⟨0, hm⟩ j * x j =
        ∑ j : Fin n, if j = ⟨0, hn⟩ then x j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [standardGaussianEpistemicLimit_obsMatrix_apply]
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; simp
    · have hval : (0 : ℕ) ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
      simp [hj, hval]
  rw [hsum, Finset.sum_ite_eq' Finset.univ ⟨0, hn⟩ x]
  simp

/-- Max-normalized Gaussian possibility profile
$\pi^{\mathrm{Gauss}}(x) = \exp(-\frac{1}{2}(x - \hat{x})^\top \Sigma^{-1}(x - \hat{x}))$. -/
def gaussianPossibilityProfile {n : ℕ}
    (xHat : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ((x - xHat) ⬝ᵥ (S⁻¹ *ᵥ (x - xHat))))

/-- Definitional unfolding of `gaussianPossibilityProfile`. -/
theorem gaussianPossibilityProfile_def {n : ℕ}
    (xHat : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    gaussianPossibilityProfile xHat S x =
      Real.exp (-(1 / 2 : ℝ) * ((x - xHat) ⬝ᵥ (S⁻¹ *ᵥ (x - xHat)))) := by rfl

/-- At the mean $x = \hat{x}$, the Gaussian possibility profile attains $1$. -/
@[simp, grind =]
theorem gaussianPossibilityProfile_self {n : ℕ}
    (xHat : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    gaussianPossibilityProfile xHat S xHat = 1 := by
  simp [gaussianPossibilityProfile_def]

/-- The Gaussian possibility profile is strictly positive everywhere. -/
theorem gaussianPossibilityProfile_pos {n : ℕ}
    (xHat : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    0 < gaussianPossibilityProfile xHat S x := by
  rw [gaussianPossibilityProfile_def]; exact Real.exp_pos _

/-- Gaussian confidence ellipsoid (Gaussian $\alpha$-cut)
$\mathcal{E}_\alpha = \{x : (x - \hat{x})^\top \Sigma^{-1}(x - \hat{x}) \le -2 \log \alpha\}$. -/
def gaussianConfidenceEllipsoid {n : ℕ}
    (xHat : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Set (Fin n → ℝ) :=
  {x | ((x - xHat) ⬝ᵥ (S⁻¹ *ᵥ (x - xHat))) ≤ -2 * Real.log α}

/-- Definitional unfolding of `gaussianConfidenceEllipsoid`. -/
theorem gaussianConfidenceEllipsoid_def {n : ℕ}
    (xHat : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    gaussianConfidenceEllipsoid xHat S α =
      {x | ((x - xHat) ⬝ᵥ (S⁻¹ *ᵥ (x - xHat))) ≤ -2 * Real.log α} := by rfl

/-- Membership characterization for `gaussianConfidenceEllipsoid`. -/
@[simp, grind =]
theorem mem_gaussianConfidenceEllipsoid_iff {n : ℕ}
    {xHat : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} {x : Fin n → ℝ} :
    x ∈ gaussianConfidenceEllipsoid xHat S α ↔
      ((x - xHat) ⬝ᵥ (S⁻¹ *ᵥ (x - xHat))) ≤ -2 * Real.log α := by rfl

/-- For $\alpha > 0$, $x \in \mathcal{E}_\alpha \iff \alpha \le \pi^{\mathrm{Gauss}}(x)$. -/
theorem mem_gaussianConfidenceEllipsoid_iff_le_gaussianPossibilityProfile {n : ℕ}
    {xHat : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} (hα : 0 < α) {x : Fin n → ℝ} :
    x ∈ gaussianConfidenceEllipsoid xHat S α ↔
      α ≤ gaussianPossibilityProfile xHat S x := by
  rw [mem_gaussianConfidenceEllipsoid_iff, gaussianPossibilityProfile_def,
    ← Real.log_le_iff_le_exp hα]
  constructor <;> intro h <;> linarith

/-- Nesting of Gaussian confidence ellipsoids:
$\mathcal{E}_{\alpha_2} \subseteq \mathcal{E}_{\alpha_1}$ for $0 < \alpha_1 \le \alpha_2$. -/
theorem gaussianConfidenceEllipsoid_anti {n : ℕ}
    (xHat : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (h : α₁ ≤ α₂) :
    gaussianConfidenceEllipsoid xHat S α₂ ⊆ gaussianConfidenceEllipsoid xHat S α₁ := by
  intro x hx
  rw [mem_gaussianConfidenceEllipsoid_iff] at hx ⊢
  linarith [Real.log_le_log hα₁ h]

/-- The center $\hat{x}$ belongs to $\mathcal{E}_\alpha$ for every $\alpha \in (0, 1]$. -/
theorem self_mem_gaussianConfidenceEllipsoid {n : ℕ}
    (xHat : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    xHat ∈ gaussianConfidenceEllipsoid xHat S α := by
  rw [mem_gaussianConfidenceEllipsoid_iff_le_gaussianPossibilityProfile hα₀,
    gaussianPossibilityProfile_self]
  exact hα₁

/-- Volume formula $V_\alpha^{\mathrm{Gauss}} = c_n (-2 \log \alpha)^{n/2} (\det \Sigma)^{1/2}$. -/
def gaussianAlphaCutVolume (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : ℝ :=
  espfUnitBallVolumeConst n * (-2 * Real.log α) ^ ((n : ℝ) / 2) * Real.sqrt S.det

/-- Definitional unfolding of `gaussianAlphaCutVolume`. -/
theorem gaussianAlphaCutVolume_def (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    gaussianAlphaCutVolume n S α =
      espfUnitBallVolumeConst n * (-2 * Real.log α) ^ ((n : ℝ) / 2) * Real.sqrt S.det := by rfl

/-- Strict positivity of $V_\alpha^{\mathrm{Gauss}}$ for $\Sigma \succ 0$ and
$\alpha \in (0, 1)$. -/
theorem gaussianAlphaCutVolume_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    0 < gaussianAlphaCutVolume n S α := by
  rw [gaussianAlphaCutVolume_def]
  have hrad : 0 < -2 * Real.log α := by linarith [Real.log_neg hα.1 hα.2]
  exact mul_pos (mul_pos (espfUnitBallVolumeConst_pos n) (Real.rpow_pos_of_pos hrad _))
    (Real.sqrt_pos.mpr hS.det_pos)

/-- Logarithm of $V_\alpha^{\mathrm{Gauss}}$ for $\Sigma \succ 0$ and $\alpha \in (0, 1)$:
$\log V_\alpha^{\mathrm{Gauss}} = \frac{1}{2} \log \det \Sigma +
\frac{n}{2} \log(-2 \log \alpha) + \kappa_n$. -/
theorem log_gaussianAlphaCutVolume_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Real.log (gaussianAlphaCutVolume n S α) =
      (1 / 2 : ℝ) * Real.log S.det + ((n : ℝ) / 2) * Real.log (-2 * Real.log α) +
        espfKappaConst n := by
  have hrad : 0 < -2 * Real.log α := by linarith [Real.log_neg hα.1 hα.2]
  have hc : 0 < espfUnitBallVolumeConst n := espfUnitBallVolumeConst_pos n
  have hrpow : 0 < (-2 * Real.log α) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hrad _
  have hsqrt : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  rw [gaussianAlphaCutVolume_def, Real.log_mul (mul_pos hc hrpow).ne' hsqrt.ne',
    Real.log_mul hc.ne' hrpow.ne', Real.log_rpow hrad, Real.log_sqrt hS.det_pos.le,
    ← espfKappaConst_def]
  ring

/-- Genuine Lebesgue volume of the Gaussian confidence ellipsoid $\mathcal{E}_\alpha$:
$\mathrm{Vol}(\mathcal{E}_\alpha) = V_\alpha^{\mathrm{Gauss}}$ for $\Sigma \succ 0$ and
$\alpha \in (0, 1]$. -/
theorem volume_gaussianConfidenceEllipsoid {n : ℕ} (xHat : Fin n → ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) :
    MeasureTheory.volume (gaussianConfidenceEllipsoid xHat S α) =
      ENNReal.ofReal (gaussianAlphaCutVolume n S α) := by
  have hrad_nonneg : 0 ≤ -2 * Real.log α := by linarith [Real.log_nonpos hα.1.le hα.2]
  have hset :
      gaussianConfidenceEllipsoid xHat S α =
        scaledEllipsoidSet xHat S (Real.sqrt (-2 * Real.log α)) := by
    ext x
    rw [mem_gaussianConfidenceEllipsoid_iff, mem_scaledEllipsoidSet_iff, Real.sq_sqrt hrad_nonneg]
  rw [hset, volume_scaledEllipsoidSet xHat hS (Real.sqrt_nonneg _), gaussianAlphaCutVolume_def]
  have hpow : (Real.sqrt (-2 * Real.log α)) ^ n = (-2 * Real.log α) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hrad_nonneg]
    congr 1; ring
  rw [hpow]

end GaussianEpistemicLimitDefs

/-! ### 2. Exact Euler–Mascheroni integral, Gaussian entropy, and Kalman optimality -/

section EulerMascheroniAndKalmanOptimality

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioi 0) := by
  by_contra hnot
  have hzero : (∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t)) = 0 :=
    MeasureTheory.integral_undef hnot
  have hγ : Real.eulerMascheroniConstant = 0 := by
    rw [Real.eulerMascheroniConstant_eq_neg_integral_log, hzero, neg_zero]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

private lemma image_exp_neg_Ioi :
    (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext y
  rw [mem_image, mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [mem_Ioi] at ht
    exact ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (by linarith)⟩
  · rintro ⟨hy₀, hy₁⟩
    exact ⟨-Real.log y, by rw [mem_Ioi, neg_pos]; exact Real.log_neg hy₀ hy₁,
      by rw [neg_neg, Real.exp_log hy₀]⟩

private lemma hasDerivWithinAt_exp_neg (t : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) (Ioi 0) t := by
  simpa using ((hasDerivAt_id t).neg).exp.hasDerivWithinAt (s := Ioi (0 : ℝ))

private lemma injOn_exp_neg_Ioi :
    InjOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) :=
  fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)

/-- The function $\alpha \mapsto \log(-\log \alpha)$ is Lebesgue integrable on $(0, 1)$. -/
theorem integrableOn_log_neg_log_Ioo :
    IntegrableOn (fun α : ℝ ↦ Real.log (-Real.log α)) (Ioo (0 : ℝ) 1) := by
  rw [← image_exp_neg_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ hasDerivWithinAt_exp_neg t) injOn_exp_neg_Ioi]
  refine integrableOn_log_mul_exp_neg_Ioi.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [abs_neg, abs_of_pos (Real.exp_pos (-t)), Real.log_exp, neg_neg, smul_eq_mul, mul_comm]

/-- Interval integrability of $\alpha \mapsto \log(-\log \alpha)$ on $[0, 1]$. -/
theorem intervalIntegrable_log_neg_log :
    IntervalIntegrable (fun α : ℝ ↦ Real.log (-Real.log α)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact integrableOn_log_neg_log_Ioo

/-- Exact Euler–Mascheroni integral on $(0, 1)$:
$\int_{\alpha \in (0, 1)} \log(-\log \alpha) \, d\alpha = -\gamma$. -/
theorem integral_log_neg_log_Ioo :
    (∫ α in Ioo (0 : ℝ) 1, Real.log (-Real.log α)) = -Real.eulerMascheroniConstant := by
  rw [← image_exp_neg_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_exp_neg t) injOn_exp_neg_Ioi]
  have hcongr :
      (∫ t in Ioi (0 : ℝ), |-Real.exp (-t)| • Real.log (-Real.log (Real.exp (-t)))) =
        ∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [abs_neg, abs_of_pos (Real.exp_pos (-t)), Real.log_exp, neg_neg, smul_eq_mul,
      mul_comm]
  rw [hcongr, Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]

/-- Exact Euler–Mascheroni interval integral:
$\int_0^1 \log(-\log \alpha) \, d\alpha = -\gamma$. -/
theorem intervalIntegral_log_neg_log :
    (∫ α in (0 : ℝ)..1, Real.log (-Real.log α)) = -Real.eulerMascheroniConstant := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    integral_log_neg_log_Ioo]

/-- Integrability of $\alpha \mapsto \log(-2 \log \alpha)$ on $(0, 1)$. -/
theorem integrableOn_log_neg_two_mul_log_Ioo :
    IntegrableOn (fun α : ℝ ↦ Real.log (-2 * Real.log α)) (Ioo (0 : ℝ) 1) := by
  have hadd :
      IntegrableOn (fun α : ℝ ↦ Real.log 2 + Real.log (-Real.log α)) (Ioo (0 : ℝ) 1) :=
    (integrableOn_const (hs := by simp)).add integrableOn_log_neg_log_Ioo
  refine hadd.congr_fun (fun α hα ↦ ?_) measurableSet_Ioo
  have hlog : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα.1 hα.2)
  rw [show -2 * Real.log α = 2 * (-Real.log α) by ring, Real.log_mul two_pos.ne' hlog.ne']

/-- Interval integrability of $\alpha \mapsto \log(-2 \log \alpha)$ on $[0, 1]$. -/
theorem intervalIntegrable_log_neg_two_mul_log :
    IntervalIntegrable (fun α : ℝ ↦ Real.log (-2 * Real.log α)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact integrableOn_log_neg_two_mul_log_Ioo

/-- Exact Gaussian $\alpha$-cut logarithmic integral:
$\int_0^1 \log(-2 \log \alpha) \, d\alpha = \log 2 - \gamma$. -/
theorem intervalIntegral_log_neg_two_mul_log :
    (∫ α in (0 : ℝ)..1, Real.log (-2 * Real.log α)) =
      Real.log 2 - Real.eulerMascheroniConstant := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr :
      (∫ α in Ioo (0 : ℝ) 1, Real.log (-2 * Real.log α)) =
        ∫ α in Ioo (0 : ℝ) 1, (Real.log 2 + Real.log (-Real.log α)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
    have hlog : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα.1 hα.2)
    rw [show -2 * Real.log α = 2 * (-Real.log α) by ring, Real.log_mul two_pos.ne' hlog.ne']
  rw [hcongr, MeasureTheory.integral_add (integrableOn_const (hs := by simp))
    integrableOn_log_neg_log_Ioo, MeasureTheory.setIntegral_const, Real.volume_real_Ioo, sub_zero,
    max_eq_left zero_le_one, one_smul, integral_log_neg_log_Ioo, sub_eq_add_neg]

/-- Gaussian possibilistic entropy
$H_\pi^{\mathrm{Gauss}}(\Sigma) = \int_0^1 \log V_\alpha^{\mathrm{Gauss}} \, d\alpha$. -/
def gaussianPossibilisticEntropy (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, Real.log (gaussianAlphaCutVolume n S α)

/-- Definitional unfolding of `gaussianPossibilisticEntropy`. -/
theorem gaussianPossibilisticEntropy_def (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    gaussianPossibilisticEntropy n S =
      ∫ α in (0 : ℝ)..1, Real.log (gaussianAlphaCutVolume n S α) := by rfl

/-- Closed-form Gaussian possibilistic entropy for $\Sigma \succ 0$:
$H_\pi^{\mathrm{Gauss}}(\Sigma) = \frac{1}{2} \log \det \Sigma +
\frac{n}{2}(\log 2 - \gamma) + \kappa_n$. -/
theorem gaussianPossibilisticEntropy_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    gaussianPossibilisticEntropy n S =
      (1 / 2 : ℝ) * Real.log S.det +
        ((n : ℝ) / 2) * (Real.log 2 - Real.eulerMascheroniConstant) +
        espfKappaConst n := by
  rw [gaussianPossibilisticEntropy_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr :
      (∫ α in Ioo (0 : ℝ) 1, Real.log (gaussianAlphaCutVolume n S α)) =
        ∫ α in Ioo (0 : ℝ) 1,
          (((1 / 2 : ℝ) * Real.log S.det + espfKappaConst n) +
            ((n : ℝ) / 2) * Real.log (-2 * Real.log α)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
    rw [log_gaussianAlphaCutVolume_eq hS hα]; ring
  rw [hcongr, MeasureTheory.integral_add (integrableOn_const (hs := by simp))
    (integrableOn_log_neg_two_mul_log_Ioo.const_mul ((n : ℝ) / 2)),
    MeasureTheory.setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one,
    one_smul, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral_log_neg_two_mul_log]
  ring

/-- Classical Gaussian differential entropy
$h(\mathcal{N}(\hat{x}, \Sigma)) = \frac{1}{2} \log \det(2\pi e \, \Sigma)$. -/
def gaussianDifferentialEntropy (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (((2 * Real.pi * Real.exp 1) • S).det)

/-- Definitional unfolding of `gaussianDifferentialEntropy`. -/
theorem gaussianDifferentialEntropy_def (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    gaussianDifferentialEntropy n S =
      (1 / 2 : ℝ) * Real.log (((2 * Real.pi * Real.exp 1) • S).det) := by rfl

/-- Explicit expansion of the Gaussian differential entropy for $\Sigma \succ 0$:
$\frac{1}{2} \log \det(2\pi e \, \Sigma) = \frac{1}{2} \log \det \Sigma +
\frac{n}{2}(\log(2\pi) + 1)$. -/
theorem gaussianDifferentialEntropy_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    gaussianDifferentialEntropy n S =
      (1 / 2 : ℝ) * Real.log S.det + ((n : ℝ) / 2) * (Real.log (2 * Real.pi) + 1) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpow : 0 < (2 * Real.pi * Real.exp 1) ^ n := pow_pos (mul_pos h2pi (Real.exp_pos 1)) n
  rw [gaussianDifferentialEntropy_def, Matrix.det_smul, Fintype.card_fin,
    Real.log_mul hpow.ne' hS.det_pos.ne', Real.log_pow,
    Real.log_mul h2pi.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- Purely dimensional additive offset between `gaussianDifferentialEntropy` and
`gaussianPossibilisticEntropy`. -/
def gaussianEntropyDimensionalOffset (n : ℕ) : ℝ :=
  ((n : ℝ) / 2) * (Real.log (2 * Real.pi) + 1 - (Real.log 2 - Real.eulerMascheroniConstant)) -
    espfKappaConst n

/-- Definitional unfolding of `gaussianEntropyDimensionalOffset`. -/
theorem gaussianEntropyDimensionalOffset_def (n : ℕ) :
    gaussianEntropyDimensionalOffset n =
      ((n : ℝ) / 2) * (Real.log (2 * Real.pi) + 1 - (Real.log 2 - Real.eulerMascheroniConstant)) -
        espfKappaConst n := by rfl

/-- For $\Sigma \succ 0$, `gaussianPossibilisticEntropy` differs from
`gaussianDifferentialEntropy` by the purely dimensional constant
`gaussianEntropyDimensionalOffset n`. -/
theorem gaussianPossibilisticEntropy_eq_gaussianDifferentialEntropy_sub {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    gaussianPossibilisticEntropy n S =
      gaussianDifferentialEntropy n S - gaussianEntropyDimensionalOffset n := by
  rw [gaussianPossibilisticEntropy_eq hS, gaussianDifferentialEntropy_eq hS,
    gaussianEntropyDimensionalOffset_def]
  ring

/-- Non-strict equivalence between Gaussian possibilistic entropy and covariance determinant. -/
theorem gaussianPossibilisticEntropy_le_iff_det_le {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    gaussianPossibilisticEntropy n S₁ ≤ gaussianPossibilisticEntropy n S₂ ↔
      S₁.det ≤ S₂.det := by
  rw [gaussianPossibilisticEntropy_eq hS₁, gaussianPossibilisticEntropy_eq hS₂]
  have hlog := Real.log_le_log_iff hS₁.det_pos hS₂.det_pos
  exact ⟨fun h ↦ hlog.mp (by linarith), fun h ↦ by linarith [hlog.mpr h]⟩

/-- Strict equivalence between Gaussian possibilistic entropy and covariance determinant. -/
theorem gaussianPossibilisticEntropy_lt_iff_det_lt {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    gaussianPossibilisticEntropy n S₁ < gaussianPossibilisticEntropy n S₂ ↔
      S₁.det < S₂.det := by
  rw [gaussianPossibilisticEntropy_eq hS₁, gaussianPossibilisticEntropy_eq hS₂]
  have hlog := Real.log_lt_log_iff hS₁.det_pos hS₂.det_pos
  exact ⟨fun h ↦ hlog.mp (by linarith), fun h ↦ by linarith [hlog.mpr h]⟩

/-- Equality of Gaussian possibilistic entropies holds iff $\det \Sigma_1 = \det \Sigma_2$. -/
theorem gaussianPossibilisticEntropy_eq_iff_det_eq {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    gaussianPossibilisticEntropy n S₁ = gaussianPossibilisticEntropy n S₂ ↔
      S₁.det = S₂.det := by
  rw [le_antisymm_iff, le_antisymm_iff, gaussianPossibilisticEntropy_le_iff_det_le hS₁ hS₂,
    gaussianPossibilisticEntropy_le_iff_det_le hS₂ hS₁]

/-- Joseph-form posterior covariance $(I - K H) P (I - K H)^\top + K R K^\top$ for an arbitrary
linear gain matrix $K \in \mathbb{R}^{n \times m}$. -/
def kalmanJosephCov {n m : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ

/-- Definitional unfolding of `kalmanJosephCov`. -/
theorem kalmanJosephCov_def {n m : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin m) ℝ) :
    kalmanJosephCov H R P K = (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ := by rfl

/-- Exact square-completion decomposition of the Joseph posterior covariance around the Kalman
gain $K^* = P H^\top (H P H^\top + R)^{-1}$. -/
theorem kalmanJosephCov_eq_kalmanMeasUpdateCov_add {n m : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hR : R.PosDef)
    (K : Matrix (Fin n) (Fin m) ℝ) :
    kalmanJosephCov H R P K =
      ProbabilityTheory.kalmanMeasUpdateCov H R P +
        (K - ProbabilityTheory.kalmanFilterGain H R P) *
          ProbabilityTheory.kalmanInnovCov H R P *
          (K - ProbabilityTheory.kalmanFilterGain H R P)ᵀ := by
  rw [kalmanJosephCov_def]
  exact ProbabilityTheory.joseph_completion_of_squares H hP.posSemidef hR K

/-- Positive definiteness of the Kalman measurement-update covariance for $P, R \succ 0$. -/
theorem kalmanMeasUpdateCov_posDef {n m : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    (ProbabilityTheory.kalmanMeasUpdateCov H R P).PosDef :=
  ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef H hP hR

/-- Positive definiteness of the Joseph-form posterior covariance for any gain $K$ when
$P, R \succ 0$. -/
theorem kalmanJosephCov_posDef {n m : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hR : R.PosDef)
    (K : Matrix (Fin n) (Fin m) ℝ) :
    (kalmanJosephCov H R P K).PosDef := by
  rw [kalmanJosephCov_eq_kalmanMeasUpdateCov_add H hP hR K]
  have hS := ProbabilityTheory.posDef_kalmanInnovCov H hP.posSemidef hR
  exact (kalmanMeasUpdateCov_posDef H hP hR).add_posSemidef
    (hS.posSemidef.mul_mul_conjTranspose_same (K - ProbabilityTheory.kalmanFilterGain H R P))

private lemma mul_posDef_mul_transpose_ne_zero {n m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {D : Matrix (Fin n) (Fin m) ℝ} (hD : D ≠ 0) :
    D * S * Dᵀ ≠ 0 := by
  intro h0
  apply hD
  ext i j
  have hrow : D i = 0 := by
    by_contra hne
    have hpos : 0 < D i ⬝ᵥ (S *ᵥ D i) := hS.dotProduct_mulVec_pos hne
    have heq : (D * S * Dᵀ) i i = D i ⬝ᵥ (S *ᵥ D i) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hzero : (D * S * Dᵀ) i i = 0 := by rw [h0]; rfl
    linarith
  simpa using congr_fun hrow j

/-- Optimality of the Kalman gain for Gaussian possibilistic entropy over all Joseph-form linear
updates $K \in \mathbb{R}^{n \times m}$. -/
theorem gaussianPossibilisticEntropy_kalmanFilterGain_le {n m : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hR : R.PosDef)
    (K : Matrix (Fin n) (Fin m) ℝ) :
    gaussianPossibilisticEntropy n (ProbabilityTheory.kalmanMeasUpdateCov H R P) ≤
      gaussianPossibilisticEntropy n (kalmanJosephCov H R P K) := by
  rw [gaussianPossibilisticEntropy_le_iff_det_le
    (kalmanMeasUpdateCov_posDef H hP hR) (kalmanJosephCov_posDef H hP hR K),
    kalmanJosephCov_eq_kalmanMeasUpdateCov_add H hP hR K]
  have hS := ProbabilityTheory.posDef_kalmanInnovCov H hP.posSemidef hR
  exact posDef_det_le_det_add_posSemidef (kalmanMeasUpdateCov_posDef H hP hR)
    (hS.posSemidef.mul_mul_conjTranspose_same (K - ProbabilityTheory.kalmanFilterGain H R P))

/-- Strict uniqueness of the Kalman gain minimizer for Gaussian possibilistic entropy: any linear
gain $K \ne K^*$ yields strictly larger $H_\pi^{\mathrm{Gauss}}$. -/
theorem gaussianPossibilisticEntropy_kalmanFilterGain_lt_of_ne {n m : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hR : R.PosDef)
    {K : Matrix (Fin n) (Fin m) ℝ} (hK : K ≠ ProbabilityTheory.kalmanFilterGain H R P) :
    gaussianPossibilisticEntropy n (ProbabilityTheory.kalmanMeasUpdateCov H R P) <
      gaussianPossibilisticEntropy n (kalmanJosephCov H R P K) := by
  rw [gaussianPossibilisticEntropy_lt_iff_det_lt
    (kalmanMeasUpdateCov_posDef H hP hR) (kalmanJosephCov_posDef H hP hR K),
    kalmanJosephCov_eq_kalmanMeasUpdateCov_add H hP hR K]
  have hS := ProbabilityTheory.posDef_kalmanInnovCov H hP.posSemidef hR
  exact posDef_det_lt_det_add_posSemidef (kalmanMeasUpdateCov_posDef H hP hR)
    (hS.posSemidef.mul_mul_conjTranspose_same (K - ProbabilityTheory.kalmanFilterGain H R P))
    (mul_posDef_mul_transpose_ne_zero hS (sub_ne_zero.mpr hK))

/-- Gaussian possibilistic entropy of the state covariance of `G`. -/
def GaussianEpistemicLimit.possibilisticEntropy {n m : ℕ}
    (G : GaussianEpistemicLimit n m) : ℝ :=
  gaussianPossibilisticEntropy n G.stateCov

/-- Definitional unfolding of `GaussianEpistemicLimit.possibilisticEntropy`. -/
theorem GaussianEpistemicLimit.possibilisticEntropy_def {n m : ℕ}
    (G : GaussianEpistemicLimit n m) :
    G.possibilisticEntropy = gaussianPossibilisticEntropy n G.stateCov := by rfl

/-- Kalman measurement-update posterior covariance associated with `G`. -/
def GaussianEpistemicLimit.kalmanPostCov {n m : ℕ}
    (G : GaussianEpistemicLimit n m) : Matrix (Fin n) (Fin n) ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov G.obsMatrix G.obsCov G.stateCov

/-- Definitional unfolding of `GaussianEpistemicLimit.kalmanPostCov`. -/
theorem GaussianEpistemicLimit.kalmanPostCov_def {n m : ℕ}
    (G : GaussianEpistemicLimit n m) :
    G.kalmanPostCov =
      ProbabilityTheory.kalmanMeasUpdateCov G.obsMatrix G.obsCov G.stateCov := by rfl

/-- Joseph-form posterior covariance associated with `G` and a linear gain matrix $K$. -/
def GaussianEpistemicLimit.josephPostCov {n m : ℕ}
    (G : GaussianEpistemicLimit n m) (K : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  kalmanJosephCov G.obsMatrix G.obsCov G.stateCov K

/-- Definitional unfolding of `GaussianEpistemicLimit.josephPostCov`. -/
theorem GaussianEpistemicLimit.josephPostCov_def {n m : ℕ}
    (G : GaussianEpistemicLimit n m) (K : Matrix (Fin n) (Fin m) ℝ) :
    G.josephPostCov K = kalmanJosephCov G.obsMatrix G.obsCov G.stateCov K := by rfl

/-- Closed-form Gaussian possibilistic entropy for `G : GaussianEpistemicLimit n m`:
$H_\pi^{\mathrm{Gauss}}(\Sigma_k) = \frac{1}{2} \log \det \Sigma_k +
\frac{n}{2}(\log 2 - \gamma) + \kappa_n$. -/
theorem GaussianEpistemicLimit.possibilisticEntropy_eq {n m : ℕ}
    (G : GaussianEpistemicLimit n m) :
    G.possibilisticEntropy =
      (1 / 2 : ℝ) * Real.log G.stateCov.det +
        ((n : ℝ) / 2) * (Real.log 2 - Real.eulerMascheroniConstant) +
        espfKappaConst n :=
  gaussianPossibilisticEntropy_eq G.stateCov_posDef

/-- For `G : GaussianEpistemicLimit n m`, `G.possibilisticEntropy` differs from
`gaussianDifferentialEntropy n G.stateCov` by `gaussianEntropyDimensionalOffset n`. -/
theorem GaussianEpistemicLimit.possibilisticEntropy_eq_differentialEntropy_sub {n m : ℕ}
    (G : GaussianEpistemicLimit n m) :
    G.possibilisticEntropy =
      gaussianDifferentialEntropy n G.stateCov - gaussianEntropyDimensionalOffset n :=
  gaussianPossibilisticEntropy_eq_gaussianDifferentialEntropy_sub G.stateCov_posDef

/-- Precision-matrix posterior update identity on `G : GaussianEpistemicLimit n m`:
$\Sigma_{k|k} = (\Sigma_k^{-1} + H^\top R^{-1} H)^{-1}$. -/
theorem GaussianEpistemicLimit.kalmanPostCov_eq_inv_precision {n m : ℕ}
    (G : GaussianEpistemicLimit n m) :
    G.kalmanPostCov = (G.stateCov⁻¹ + G.obsMatrixᵀ * G.obsCov⁻¹ * G.obsMatrix)⁻¹ :=
  ProbabilityTheory.kalmanMeasUpdateCov_eq_inv_precision
    G.obsMatrix G.stateCov_posDef G.obsCov_posDef

/-- Information-form Kalman gain identity on `G : GaussianEpistemicLimit n m`:
$K^* = \Sigma_{k|k} H^\top R^{-1}$. -/
theorem GaussianEpistemicLimit.kalmanFilterGain_eq_kalmanPostCov_mul_inv {n m : ℕ}
    (G : GaussianEpistemicLimit n m) :
    ProbabilityTheory.kalmanFilterGain G.obsMatrix G.obsCov G.stateCov =
      G.kalmanPostCov * G.obsMatrixᵀ * G.obsCov⁻¹ :=
  ProbabilityTheory.kalmanFilterGain_eq_mul_inv
    G.obsMatrix G.stateCov_posDef.posSemidef G.obsCov_posDef

/-- Optimality of the Kalman gain for Gaussian possibilistic entropy on
`G : GaussianEpistemicLimit n m` over all Joseph-form linear updates
$K \in \mathbb{R}^{n \times m}$. -/
theorem GaussianEpistemicLimit.kalmanFilterGain_le {n m : ℕ}
    (G : GaussianEpistemicLimit n m) (K : Matrix (Fin n) (Fin m) ℝ) :
    gaussianPossibilisticEntropy n G.kalmanPostCov ≤
      gaussianPossibilisticEntropy n (G.josephPostCov K) :=
  gaussianPossibilisticEntropy_kalmanFilterGain_le
    G.obsMatrix G.stateCov_posDef G.obsCov_posDef K

/-- Strict uniqueness of the Kalman gain minimizer for Gaussian possibilistic entropy on
`G : GaussianEpistemicLimit n m`: any linear gain $K \ne K^*$ yields strictly larger
$H_\pi^{\mathrm{Gauss}}$. -/
theorem GaussianEpistemicLimit.kalmanFilterGain_lt_of_ne {n m : ℕ}
    (G : GaussianEpistemicLimit n m) {K : Matrix (Fin n) (Fin m) ℝ}
    (hK : K ≠ ProbabilityTheory.kalmanFilterGain G.obsMatrix G.obsCov G.stateCov) :
    gaussianPossibilisticEntropy n G.kalmanPostCov <
      gaussianPossibilisticEntropy n (G.josephPostCov K) :=
  gaussianPossibilisticEntropy_kalmanFilterGain_lt_of_ne
    G.obsMatrix G.stateCov_posDef G.obsCov_posDef hK

end EulerMascheroniAndKalmanOptimality

/-! ### 3. Hölder power mean hierarchy and discrepancy -/

section HolderHierarchy

/-- Log-Hölder power mean $\log M_p(V)$ on $[0, 1]$ defined via `intervalIntegral.powerMean`. -/
def espfLogHolderMean (p : ℝ) (V : ℝ → ℝ) : ℝ :=
  Real.log (intervalIntegral.powerMean 0 1 p V)

/-- Definitional unfolding of `espfLogHolderMean`. -/
theorem espfLogHolderMean_def (p : ℝ) (V : ℝ → ℝ) :
    espfLogHolderMean p V = Real.log (intervalIntegral.powerMean 0 1 p V) := by rfl

/-- At order $p = 0$, `espfLogHolderMean 0 V = ∫ α in 0..1, log (V α)`. -/
theorem espfLogHolderMean_zero_eq_integral (V : ℝ → ℝ) :
    espfLogHolderMean 0 V = ∫ α in (0 : ℝ)..1, Real.log (V α) := by
  rw [espfLogHolderMean_def, intervalIntegral.powerMean_zero, Real.log_exp, sub_zero, inv_one,
    one_mul]

/-- Evaluating `espfLogHolderMean 0` on `espfAlphaCutVolume χ p` yields `possibilisticEntropy`. -/
theorem espfLogHolderMean_zero_espfAlphaCutVolume {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ) :
    espfLogHolderMean 0 (espfAlphaCutVolume χ p) = possibilisticEntropy χ p := by
  rw [espfLogHolderMean_zero_eq_integral, possibilisticEntropy_def]

/-- Evaluating `espfLogHolderMean 0` on `gaussianAlphaCutVolume n S` yields
`gaussianPossibilisticEntropy`. -/
theorem espfLogHolderMean_zero_gaussianAlphaCutVolume (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    espfLogHolderMean 0 (gaussianAlphaCutVolume n S) = gaussianPossibilisticEntropy n S := by
  rw [espfLogHolderMean_zero_eq_integral, gaussianPossibilisticEntropy_def]

/-- Closed-form evaluation of `espfLogHolderMean 0` on `gaussianAlphaCutVolume n S` for
$\Sigma \succ 0$:
$\log M_0(V^{\mathrm{Gauss}}) = \frac{1}{2}\log\det\Sigma + \frac{n}{2}(\log 2 - \gamma) +
\kappa_n$. -/
theorem espfLogHolderMean_zero_gaussianPossibilisticEntropy_eq {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    espfLogHolderMean 0 (gaussianAlphaCutVolume n S) =
      (1 / 2 : ℝ) * Real.log S.det +
        ((n : ℝ) / 2) * (Real.log 2 - Real.eulerMascheroniConstant) +
        espfKappaConst n := by
  rw [espfLogHolderMean_zero_gaussianAlphaCutVolume, gaussianPossibilisticEntropy_eq hS]

/-- Continuity and strict positivity of $\alpha \mapsto V_\alpha^{\mathrm{Gauss}}$ on any compact
subinterval $[a, b] \subseteq (0, 1)$, together with the $p \to 0$ power-mean limit
$\lim_{p \to 0} \log M_p^{[a, b]}(V^{\mathrm{Gauss}}) =
(b - a)^{-1} \int_a^b \log V_\alpha^{\mathrm{Gauss}}\,d\alpha$. -/
theorem tendsto_log_powerMean_gaussianAlphaCutVolume_zero {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Tendsto (fun p ↦ Real.log (intervalIntegral.powerMean a b p (gaussianAlphaCutVolume n S)))
      (𝓝[≠] 0) (𝓝 ((b - a)⁻¹ * ∫ α in a..b, Real.log (gaussianAlphaCutVolume n S α))) := by
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun α hα ↦ ⟨ha.trans_le hα.1, hα.2.trans_lt hb⟩
  have hpos : ∀ α ∈ Icc a b, 0 < gaussianAlphaCutVolume n S α :=
    fun α hα ↦ gaussianAlphaCutVolume_pos hS (hsub hα)
  have hcont : ContinuousOn (gaussianAlphaCutVolume n S) (Icc a b) := by
    have hlog : ContinuousOn (fun α : ℝ ↦ -2 * Real.log α) (Icc a b) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun α hα ↦ (hsub hα).1.ne')
    have hrpow : ContinuousOn (fun α : ℝ ↦ (-2 * Real.log α) ^ ((n : ℝ) / 2)) (Icc a b) :=
      hlog.rpow_const fun α hα ↦ Or.inl (by linarith [Real.log_neg (hsub hα).1 (hsub hα).2])
    exact (continuousOn_const.mul hrpow).mul continuousOn_const
  exact intervalIntegral.tendsto_log_powerMean_zero hab hcont hpos

/-- Limit $\lim_{p \to 0} \log M_p(V) = \int_0^1 \log V(\alpha) \, d\alpha$. -/
theorem tendsto_espfLogHolderMean_zero {V : ℝ → ℝ}
    (hf : ContinuousOn V (Icc (0 : ℝ) 1)) (hf_pos : ∀ α ∈ Icc (0 : ℝ) 1, 0 < V α) :
    Tendsto (fun p ↦ espfLogHolderMean p V) (𝓝[≠] 0)
      (𝓝 (∫ α in (0 : ℝ)..1, Real.log (V α))) := by
  simpa [espfLogHolderMean_def] using
    intervalIntegral.tendsto_log_powerMean_zero zero_lt_one hf hf_pos

/-- Limit $\lim_{p \to +\infty} \log M_p(V) = \log \sup_{\alpha \in [0, 1]} V(\alpha)$. -/
theorem tendsto_espfLogHolderMean_atTop {V : ℝ → ℝ}
    (hf : ContinuousOn V (Icc (0 : ℝ) 1)) (hf_pos : ∀ α ∈ Icc (0 : ℝ) 1, 0 < V α) :
    Tendsto (fun p ↦ espfLogHolderMean p V) atTop
      (𝓝 (Real.log (sSup (V '' Icc (0 : ℝ) 1)))) := by
  have hbdd : BddAbove (V '' Icc (0 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsup_pos : 0 < sSup (V '' Icc (0 : ℝ) 1) :=
    lt_of_lt_of_le (hf_pos 0 hmem0) (le_csSup hbdd (mem_image_of_mem V hmem0))
  exact (Real.continuousAt_log hsup_pos.ne').tendsto.comp
    (intervalIntegral.tendsto_powerMean_atTop zero_lt_one hf hf_pos)

/-- Limit $\lim_{p \to -\infty} \log M_p(V) = \log \inf_{\alpha \in [0, 1]} V(\alpha)$. -/
theorem tendsto_espfLogHolderMean_atBot {V : ℝ → ℝ}
    (hf : ContinuousOn V (Icc (0 : ℝ) 1)) (hf_pos : ∀ α ∈ Icc (0 : ℝ) 1, 0 < V α) :
    Tendsto (fun p ↦ espfLogHolderMean p V) atBot
      (𝓝 (Real.log (sInf (V '' Icc (0 : ℝ) 1)))) := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  have hinf_pos : 0 < sInf (V '' Icc (0 : ℝ) 1) :=
    lt_of_lt_of_le (hf_pos x₀ hx₀) (le_csInf (hne.image V) fun _ ⟨x, hx, hx'⟩ ↦ hx' ▸ hmin hx)
  exact (Real.continuousAt_log hinf_pos.ne').tendsto.comp
    (intervalIntegral.tendsto_powerMean_atBot zero_lt_one hf hf_pos)

/-- Monotonicity of $p \mapsto \log M_p(V)$ for continuous strictly positive $V$ on $[0, 1]$. -/
theorem monotone_espfLogHolderMean {V : ℝ → ℝ}
    (hf : ContinuousOn V (Icc (0 : ℝ) 1)) (hf_pos : ∀ α ∈ Icc (0 : ℝ) 1, 0 < V α) :
    Monotone (fun p ↦ espfLogHolderMean p V) := fun p₁ _ hp ↦
  Real.log_le_log (intervalIntegral.powerMean_pos zero_lt_one p₁ hf hf_pos)
    (intervalIntegral.monotone_powerMean zero_lt_one hf hf_pos hp)

/-- Strict monotonicity of $p \mapsto \log M_p(V)$ holds iff $V$ is non-constant on $[0, 1]$. -/
theorem strictMono_espfLogHolderMean_iff {V : ℝ → ℝ}
    (hf : ContinuousOn V (Icc (0 : ℝ) 1)) (hf_pos : ∀ α ∈ Icc (0 : ℝ) 1, 0 < V α) :
    StrictMono (fun p ↦ espfLogHolderMean p V) ↔
      ¬ (∃ c : ℝ, ∀ α ∈ Icc (0 : ℝ) 1, V α = c) := by
  rw [← intervalIntegral.strictMono_powerMean_iff zero_lt_one hf hf_pos]
  exact ⟨fun h p₁ p₂ hp ↦
      (Real.log_lt_log_iff (intervalIntegral.powerMean_pos zero_lt_one p₁ hf hf_pos)
        (intervalIntegral.powerMean_pos zero_lt_one p₂ hf hf_pos)).mp (h hp),
    fun h p₁ _ hp ↦
      Real.log_lt_log (intervalIntegral.powerMean_pos zero_lt_one p₁ hf hf_pos) (h hp)⟩

private lemma espfAlphaCutVolume_pos_of_mem_Icc {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard1 : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet1 : 0 < mveeDet χ (espfAlphaCut p 1))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    0 < espfAlphaCutVolume χ p α := by
  have hsub := espfAlphaCut_subset_of_le p hα.2
  exact espfAlphaCutVolume_pos_of_det_pos χ p (hcard1.trans (Finset.card_le_card hsub))
    (lt_of_lt_of_le hdet1 (mveeDet_mono χ hsub))

/-- Epistemological Hölder hierarchy on genuine MVEE $\alpha$-cut volumes:
$\log V_1 \le H_\pi \le \log V(\Pi_{\mathrm{univ}})$ whenever $|C_1| \ge 2n + 1$ and
$\det \Pi(C_1) > 0$. -/
theorem holder_hierarchy_chain {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (p : Fin M → ℝ)
    (hcard1 : espfMinSurvivors n ≤ (espfAlphaCut p 1).card)
    (hdet1 : 0 < mveeDet χ (espfAlphaCut p 1)) :
    Real.log (espfAlphaCutVolume χ p 1) ≤ possibilisticEntropy χ p ∧
      possibilisticEntropy χ p ≤ Real.log (mveeVolume χ Finset.univ) := by
  have hint := intervalIntegrable_log_espfAlphaCutVolume χ p hcard1 hdet1
  constructor
  · rw [show Real.log (espfAlphaCutVolume χ p 1) =
        ∫ _ in (0 : ℝ)..1, Real.log (espfAlphaCutVolume χ p 1) by
      rw [intervalIntegral.integral_const, sub_zero, one_smul], possibilisticEntropy_def]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint fun α hα ↦
      antitoneOn_log_espfAlphaCutVolume χ p hcard1 hdet1 hα ⟨zero_le_one, le_rfl⟩ hα.2
  · rw [show Real.log (mveeVolume χ Finset.univ) =
        ∫ _ in (0 : ℝ)..1, Real.log (mveeVolume χ Finset.univ) by
      rw [intervalIntegral.integral_const, sub_zero, one_smul], possibilisticEntropy_def]
    exact intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun α hα ↦
      Real.log_le_log (espfAlphaCutVolume_pos_of_mem_Icc χ p hcard1 hdet1 hα)
        (espfAlphaCutVolume_le_fullVolume χ p α)

/-- Discrepancy witness showing $\log V(I_1) = \log 2 \ne 0 = \log \det I_1$. -/
theorem log_ellipsoidVolume_ne_log_det_oneDim :
    Real.log (ellipsoidVolumeOfShape (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≠
      Real.log (1 : Matrix (Fin 1) (Fin 1) ℝ).det := by
  rw [log_ellipsoidVolumeOfShape_eq Matrix.PosDef.one]
  simp [espfKappaConst_one_ne_zero]

end HolderHierarchy

/-! ### 4. Sound clauses of strict generalization -/

section StrictGeneralization

/-- Sound clauses of strict generalization combining Gaussian Kalman gain optimality for
$H_\pi^{\mathrm{Gauss}}$ on a `GaussianEpistemicLimit`, the differential-entropy offset relation,
and the non-Gaussian Hölder hierarchy $\log V_1 \le H_\pi \le \log V(\Pi_{\mathrm{univ}})$ for
any epistemically admissible step $F$ whose $\alpha = 1$ cut satisfies $|C_1| \ge 2n + 1$ and
$\det \Pi(C_1) > 0$. -/
theorem espf_kalman_recovery_and_nongaussian_hierarchy {n m M : ℕ}
    (G : GaussianEpistemicLimit n m)
    (K : Matrix (Fin n) (Fin m) ℝ)
    (F : IsEpistemicallyAdmissibleStep n M)
    (hcard1 : espfMinSurvivors n ≤ (espfAlphaCut F.postDist 1).card)
    (hdet1 : 0 < mveeDet F.support (espfAlphaCut F.postDist 1)) :
    gaussianPossibilisticEntropy n G.kalmanPostCov ≤
      gaussianPossibilisticEntropy n (G.josephPostCov K) ∧
    G.possibilisticEntropy =
      gaussianDifferentialEntropy n G.stateCov - gaussianEntropyDimensionalOffset n ∧
    (Real.log (espfAlphaCutVolume F.support F.postDist 1) ≤
        possibilisticEntropy F.support F.postDist ∧
      possibilisticEntropy F.support F.postDist ≤
        Real.log (mveeVolume F.support Finset.univ)) :=
  ⟨G.kalmanFilterGain_le K,
    G.possibilisticEntropy_eq_differentialEntropy_sub,
    holder_hierarchy_chain F.support F.postDist hcard1 hdet1⟩

end StrictGeneralization

end Papers.arxiv_2603_10065
