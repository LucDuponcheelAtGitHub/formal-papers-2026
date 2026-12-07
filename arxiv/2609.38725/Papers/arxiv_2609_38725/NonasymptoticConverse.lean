module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38725.Codes

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2609_38725.SphericalCap
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Non-Asymptotic Converse for GMS–BLEC Joint Source–Channel Coding

Non-asymptotic converse bounds for Gaussian memoryless sources over nonstationary block erasure
channels (GMS–BLEC) for `arXiv:2609.38725v2` under standard Lean axioms (the Kostina–Verdú
list-code comparison lives in `Papers.arxiv_2609_38725.ListCodeConverse`):

1. **Maximal spherical-cap covering bound**: `sqrt_one_sub_div_le_capHeight`,
   `capHeight_eq_sqrt_one_sub_div`, `exists_distortionBall_eq_maximalSourceCap`,
   `sphericalReproductionMeasure_distortionBall_le_maximalSourceCap`,
   `iSup_sphericalReproductionMeasure_distortionBall_eq_maximalSourceCap`.
2. **Distortion-ball volume & Gaussian bathtub**: `distortionBallVolume`,
   `distortionBall_eq_closedBall`, `volume_distortionBall`,
   `integral_gaussianSourceMeasure_le_closedBall_of_lintegral_le`,
   `integral_gaussianSourceMeasure_le_closedBall`.
3. **Non-asymptotic converse**: `outputsForMask`, `card_outputsForMask`,
   `nonasymptoticConverseBound_le_randomized_excessDistortionProb`,
   `nonasymptoticConverseBound_le_deterministic_excessDistortionProb`, `nonasymptotic_converse`,
   `nonasymptotic_converse_deterministic`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section IV, Theorem 3 (`\label{eq:maximal-source-cap}`, L1266–1345), and
- Appendix E (`\label{convo2_proof}`, L2946–3020).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Maximal spherical-cap covering bound and attainment -/

/-- Symmetry of membership in `distortionBall`:
`s ∈ distortionBall d z ↔ z ∈ distortionBall d s`. -/
theorem mem_distortionBall_comm {k : ℕ} {d : ℝ} {s z : EuclideanSpace ℝ (Fin k)} :
    s ∈ distortionBall d z ↔ z ∈ distortionBall d s := by
  rw [mem_distortionBall, mem_distortionBall, norm_sub_rev]

/-- Measurability of `distortionBall d z` in `EuclideanSpace ℝ (Fin k)`. -/
theorem measurableSet_distortionBall {k : ℕ} (d : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    MeasurableSet (distortionBall d z) := by
  rw [distortionBall_def]
  exact (isClosed_le ((continuous_const.sub continuous_id).norm.pow 2)
    continuous_const).measurableSet

/-- Optimal cap-height lower bound: for `k ≥ 1`, `σ > 0`, `υ > 0`, `d / σ^2 < υ`, and `a > 0`,
`(a^2 + k σ^2 υ - k d) / (2 √(k σ^2 υ) a) ≥ √(1 - (d / σ^2) / υ)`. -/
theorem sqrt_one_sub_div_le_capHeight {k : ℕ} (hk : 1 ≤ k) {σ d υ a : ℝ} (hσ : 0 < σ)
    (hυ : 0 < υ) (hυd : d / σ ^ 2 < υ) (ha : 0 < a) :
    √(1 - (d / σ ^ 2) / υ) ≤
      (a ^ 2 + (k : ℝ) * (σ ^ 2 * υ) - (k : ℝ) * d) / (2 * √((k : ℝ) * (σ ^ 2 * υ)) * a) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hd_lt : d < σ ^ 2 * υ := by linarith [(div_lt_iff₀ hσ2).mp hυd]
  have hsub_pos : 0 < (k : ℝ) * (σ ^ 2 * υ - d) := mul_pos hk_pos (sub_pos.mpr hd_lt)
  let r₀ : ℝ := √((k : ℝ) * (σ ^ 2 * υ))
  let b : ℝ := √((k : ℝ) * (σ ^ 2 * υ - d))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (mul_pos hk_pos (mul_pos hσ2 hυ))
  have hb_sq : b ^ 2 = (k : ℝ) * (σ ^ 2 * υ) - (k : ℝ) * d := by
    dsimp [b]; rw [Real.sq_sqrt hsub_pos.le]; ring
  have hfrac : 1 - (d / σ ^ 2) / υ = ((k : ℝ) * (σ ^ 2 * υ - d)) / ((k : ℝ) * (σ ^ 2 * υ)) := by
    field_simp [hk_pos.ne', hσ2.ne', hυ.ne']
  rw [hfrac, Real.sqrt_div hsub_pos.le]
  change b / r₀ ≤ (a ^ 2 + (k : ℝ) * (σ ^ 2 * υ) - (k : ℝ) * d) / (2 * r₀ * a)
  rw [div_le_div_iff₀ hr₀_pos (by positivity)]
  nlinarith [sq_nonneg (a - b), hb_sq]

/-- Attainment of the minimum cap-height `√(1 - (d / σ^2) / υ)` at radius
`a = √(k * (σ^2 * υ - d))`. -/
theorem capHeight_eq_sqrt_one_sub_div {k : ℕ} (hk : 1 ≤ k) {σ d υ : ℝ} (hσ : 0 < σ)
    (hυ : 0 < υ) (hυd : d / σ ^ 2 < υ) :
    let a := √((k : ℝ) * (σ ^ 2 * υ - d))
    (a ^ 2 + (k : ℝ) * (σ ^ 2 * υ) - (k : ℝ) * d) / (2 * √((k : ℝ) * (σ ^ 2 * υ)) * a) =
      √(1 - (d / σ ^ 2) / υ) := by
  intro a
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hsub_pos : 0 < (k : ℝ) * (σ ^ 2 * υ - d) :=
    mul_pos hk_pos (sub_pos.mpr (by linarith [(div_lt_iff₀ hσ2).mp hυd]))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hsub_pos
  have ha_sq : a ^ 2 = (k : ℝ) * (σ ^ 2 * υ) - (k : ℝ) * d := by
    dsimp [a]; rw [Real.sq_sqrt hsub_pos.le]; ring
  have hr₀_pos : 0 < √((k : ℝ) * (σ ^ 2 * υ)) :=
    Real.sqrt_pos.mpr (mul_pos hk_pos (mul_pos hσ2 hυ))
  have hfrac : 1 - (d / σ ^ 2) / υ = ((k : ℝ) * (σ ^ 2 * υ - d)) / ((k : ℝ) * (σ ^ 2 * υ)) := by
    field_simp [hk_pos.ne', hσ2.ne', hυ.ne']
  rw [hfrac, Real.sqrt_div hsub_pos.le]
  change (a ^ 2 + (k : ℝ) * (σ ^ 2 * υ) - (k : ℝ) * d) / (2 * √((k : ℝ) * (σ ^ 2 * υ)) * a) =
    a / √((k : ℝ) * (σ ^ 2 * υ))
  field_simp [hr₀_pos.ne', ha_pos.ne']
  linarith [ha_sq]

/-- Uniform spherical-cap upper bound: for `k ≥ 1`, `σ > 0`, `υ > 0`, any distortion level `d`,
and any reproduction center `z`, the fraction of the source sphere of normalized energy `υ`
covered by `distortionBall d z` is at most `maximalSourceCap k σ d υ`. -/
theorem sphericalReproductionMeasure_distortionBall_le_maximalSourceCap {k : ℕ} (hk : 1 ≤ k)
    {σ : ℝ} (hσ : 0 < σ) (d : ℝ) {υ : ℝ} (hυ : 0 < υ) (z : EuclideanSpace ℝ (Fin k)) :
    (sphericalReproductionMeasure k (σ ^ 2 * υ)).real (distortionBall d z) ≤
      maximalSourceCap k σ d υ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have _ : NeZero k := ⟨by omega⟩
  rw [maximalSourceCap_def]
  split_ifs with hle
  · exact measureReal_le_one
  · have hυd : d / σ ^ 2 < υ := not_le.mp hle
    by_cases hz : z = 0
    · subst hz
      have hempty :
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
              √((k : ℝ) * (σ ^ 2 * υ)) • u.val) ⁻¹' distortionBall d 0 = ∅ := by
        ext u
        simp only [mem_preimage, mem_distortionBall, zero_sub, norm_neg, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mem_sphere_zero_iff_norm.mp u.2, mul_one,
          Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) * (σ ^ 2 * υ)), mem_empty_iff_false,
          iff_false, not_le]
        exact mul_lt_mul_of_pos_left (by linarith [(div_lt_iff₀ hσ2).mp hυd]) hk_pos
      rw [sphericalReproductionMeasure_def,
        map_measureReal_apply (by fun_prop) (measurableSet_distortionBall d 0), hempty]
      simpa using sphericalCapArea_nonneg k (√(1 - (d / σ ^ 2) / υ))
    · rw [sphericalReproductionMeasure_distortionBall hk hz (mul_pos hσ2 hυ)]
      exact antitone_sphericalCapArea hk
        (sqrt_one_sub_div_le_capHeight hk hσ hυ hυd (norm_pos_iff.mpr hz))

/-- Existence of an optimal reproduction vector achieving `maximalSourceCap k σ d υ` on the source
sphere of normalized energy `υ > 0`. -/
theorem exists_distortionBall_eq_maximalSourceCap {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (d : ℝ) {υ : ℝ} (hυ : 0 < υ) :
    ∃ z : EuclideanSpace ℝ (Fin k),
      (sphericalReproductionMeasure k (σ ^ 2 * υ)).real (distortionBall d z) =
        maximalSourceCap k σ d υ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have _ : NeZero k := ⟨by omega⟩
  by_cases hle : υ ≤ d / σ ^ 2
  · refine ⟨0, ?_⟩
    have huniv :
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
            √((k : ℝ) * (σ ^ 2 * υ)) • u.val) ⁻¹' distortionBall d 0 = univ := by
      ext u
      simp only [mem_preimage, mem_distortionBall, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mem_sphere_zero_iff_norm.mp u.2, mul_one,
        Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) * (σ ^ 2 * υ)), mem_univ, iff_true]
      exact mul_le_mul_of_nonneg_left (by linarith [(le_div_iff₀ hσ2).mp hle]) hk_pos.le
    rw [maximalSourceCap_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      sphericalReproductionMeasure_def,
      map_measureReal_apply (by fun_prop) (measurableSet_distortionBall d 0), huniv]
    have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    exact probReal_univ
  · have hυd : d / σ ^ 2 < υ := not_le.mp hle
    let a : ℝ := √((k : ℝ) * (σ ^ 2 * υ - d))
    have ha_pos : 0 < a :=
      Real.sqrt_pos.mpr (mul_pos hk_pos (sub_pos.mpr (by linarith [(div_lt_iff₀ hσ2).mp hυd])))
    let e₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.basisFun (Fin k) ℝ ⟨0, by omega⟩
    have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.1 ⟨0, by omega⟩
    let z : EuclideanSpace ℝ (Fin k) := a • e₀
    have hz_norm : ‖z‖ = a := by simp [z, norm_smul, Real.norm_of_nonneg ha_pos.le, he₀]
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm.symm ▸ ha_pos.ne')
    refine ⟨z, ?_⟩
    rw [sphericalReproductionMeasure_distortionBall hk hz_ne (mul_pos hσ2 hυ), hz_norm,
      capHeight_eq_sqrt_one_sub_div hk hσ hυ hυd, maximalSourceCap_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hle]

/-- Exact variational characterization $\sup_{z \in \mathbb{R}^k} \mathbb{P}[\|S^k - z\|^2 \le k d
\mid \Upsilon = \upsilon] = \alpha_{k, d}(\upsilon)$. -/
theorem iSup_sphericalReproductionMeasure_distortionBall_eq_maximalSourceCap {k : ℕ}
    (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) (d : ℝ) {υ : ℝ} (hυ : 0 < υ) :
    (⨆ z : EuclideanSpace ℝ (Fin k),
        (sphericalReproductionMeasure k (σ ^ 2 * υ)).real (distortionBall d z)) =
      maximalSourceCap k σ d υ := by
  refine le_antisymm
    (ciSup_le (sphericalReproductionMeasure_distortionBall_le_maximalSourceCap hk hσ d hυ)) ?_
  obtain ⟨z₀, hz₀⟩ := exists_distortionBall_eq_maximalSourceCap hk hσ d hυ
  rw [← hz₀]
  refine le_ciSup (f := fun z : EuclideanSpace ℝ (Fin k) ↦
      (sphericalReproductionMeasure k (σ ^ 2 * υ)).real (distortionBall d z))
    ⟨maximalSourceCap k σ d υ, ?_⟩ z₀
  rintro _ ⟨z, rfl⟩
  exact sphericalReproductionMeasure_distortionBall_le_maximalSourceCap hk hσ d hυ z

/-! ### 2. Distortion-ball volume and Gaussian bathtub optimality -/

/-- Lebesgue volume $v_{k, d} = \frac{\pi^{k/2} (k d)^{k/2}}{\Gamma(k/2 + 1)}$ of any closed
squared-error distortion ball `distortionBall d z` in `EuclideanSpace ℝ (Fin k)`. -/
def distortionBallVolume (k : ℕ) (d : ℝ) : ℝ :=
  Real.pi ^ ((k : ℝ) / 2) * ((k : ℝ) * d) ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1)

lemma distortionBallVolume_def (k : ℕ) (d : ℝ) :
    distortionBallVolume k d =
      Real.pi ^ ((k : ℝ) / 2) * ((k : ℝ) * d) ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1) :=
  rfl

theorem distortionBallVolume_nonneg (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ distortionBallVolume k d := by
  rw [distortionBallVolume_def]
  exact div_nonneg
    (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.rpow_nonneg (by positivity) _))
    (Real.Gamma_pos_of_pos (by positivity)).le

/-- Identification of `distortionBall d z` with the Euclidean closed ball of radius `√(k * d)`. -/
theorem distortionBall_eq_closedBall {k : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (z : EuclideanSpace ℝ (Fin k)) :
    distortionBall d z = Metric.closedBall z √((k : ℝ) * d) := by
  ext s
  rw [mem_distortionBall, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev,
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

private lemma sqrt_pow_eq_rpow_half {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (√x) ^ k = x ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  ring_nf

/-- Exact Lebesgue measure of `distortionBall d z` for `d ≥ 0`. -/
theorem volume_distortionBall {k : ℕ} {d : ℝ} (hd : 0 ≤ d) (z : EuclideanSpace ℝ (Fin k)) :
    volume (distortionBall d z) = ENNReal.ofReal (distortionBallVolume k d) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have huniv : distortionBall d z = univ := by ext s; simp [Subsingleton.elim z s]
    have hv0 : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      rw [← Set.pi_univ univ]
      exact (Measure.pi_pi_aux (fun _ : Fin 0 ↦ volume) _ fun _ ↦ MeasurableSet.univ).trans
        Finset.prod_empty
    rw [huniv, ← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
      MeasurableSet.univ.nullMeasurableSet, preimage_univ, hv0]
    simp [distortionBallVolume_def, Real.Gamma_one]
  · have _ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
    rw [distortionBall_eq_closedBall hd z, EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _),
      sqrt_pow_eq_rpow_half (by positivity : 0 ≤ (k : ℝ) * d) k,
      sqrt_pow_eq_rpow_half Real.pi_pos.le k, distortionBallVolume_def]
    congr 1; ring

/-- Volume of the centered ball of scaled radius `√(k * d) * 2 ^ (m * j / k)`
(`k ≥ 1`, `d ≥ 0`). -/
theorem volume_closedBall_scaled_distortion (m j : ℕ) {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    volume
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k))
          (√((k : ℝ) * d) * (2 : ℝ) ^ (((m * j : ℕ) : ℝ) / (k : ℝ)))) =
      (2 : ℝ≥0∞) ^ (m * j) * ENNReal.ofReal (distortionBallVolume k d) := by
  have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let r : ℝ := √((k : ℝ) * d)
  let c : ℝ := (2 : ℝ) ^ (((m * j : ℕ) : ℝ) / (k : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos zero_lt_two _
  have hck : c ^ k = (2 : ℝ) ^ (m * j) := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hk_pos.ne',
      Real.rpow_natCast]
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  change (ENNReal.ofReal (r * c)) ^ k *
      ENNReal.ofReal ((√Real.pi) ^ k / Real.Gamma ((k : ℝ) / 2 + 1)) =
    (2 : ℝ≥0∞) ^ (m * j) * ENNReal.ofReal (distortionBallVolume k d)
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow, mul_comm (ENNReal.ofReal r ^ k),
    mul_assoc]
  congr 1
  · rw [← ENNReal.ofReal_pow hc.le, hck, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  · have hball := volume_distortionBall hd (0 : EuclideanSpace ℝ (Fin k))
    rw [distortionBall_eq_closedBall hd 0, EuclideanSpace.volume_closedBall] at hball
    simpa [Fintype.card_fin, r] using hball

private lemma integral_stdGaussian_le_closedBall_of_lintegral_le {k : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_Icc : ∀ z, ψ z ∈ Icc (0 : ℝ) 1)
    (hvol : ∫⁻ z, ENNReal.ofReal (ψ z) ∂volume ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R)) :
    ∫ z, ψ z ∂stdGaussian (EuclideanSpace ℝ (Fin k)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin k))).real (Metric.closedBall 0 R) := by
  let B : Set (EuclideanSpace ℝ (Fin k)) := Metric.closedBall 0 R
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_lt_top : volume B < ⊤ := (isCompact_closedBall 0 R).measure_lt_top
  have hψ_int : Integrable ψ volume :=
    ⟨hψ_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ (hψ_Icc z).1)).mpr
        (hvol.trans_lt hB_lt_top)⟩
  let ind : EuclideanSpace ℝ (Fin k) → ℝ := B.indicator 1
  have hind_meas : Measurable ind := measurable_const.indicator hB_meas
  have hind_int : Integrable ind volume :=
    (integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_lt_top.ne)
  have hvol_real : ∫ z, ψ z ∂volume ≤ ∫ z, ind z ∂volume := by
    rw [integral_indicator_one hB_meas, measureReal_def,
      ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ofReal_integral_eq_lintegral_ofReal hψ_int (ae_of_all _ fun z ↦ (hψ_Icc z).1),
      ENNReal.ofReal_toReal hB_lt_top.ne]
    exact hvol
  let A : ℝ := (2 * Real.pi) ^ (-(k : ℝ) / 2)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by linarith [Real.pi_pos]) _
  let φ : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ A * Real.exp (-‖z‖ ^ 2 / 2)
  have hφ_meas : Measurable φ := by fun_prop
  have hφ_nonneg : ∀ z, 0 ≤ φ z := fun _ ↦ mul_nonneg hA_pos.le (Real.exp_pos _).le
  have hstd_eq : stdGaussian (EuclideanSpace ℝ (Fin k)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (φ z)) := by
    simpa [φ, A] using (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin k))
  have hφ_int : Integrable φ volume := by
    have hu : stdGaussian (EuclideanSpace ℝ (Fin k)) univ = 1 := measure_univ
    rw [hstd_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact ⟨hφ_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hφ_nonneg)).mpr (hu ▸ ENNReal.one_lt_top)⟩
  have hφψ_int : Integrable (fun z ↦ φ z * ψ z) volume :=
    hφ_int.mono' (hφ_meas.mul hψ_meas).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nonneg z) (hψ_Icc z).1)]
      exact mul_le_of_le_one_right (hφ_nonneg z) (hψ_Icc z).2)
  have hφind_int : Integrable (fun z ↦ φ z * ind z) volume :=
    hφ_int.mono' (hφ_meas.mul hind_meas).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      have hind_Icc : ind z ∈ Icc (0 : ℝ) 1 := by by_cases hz : z ∈ B <;> simp [ind, hz]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nonneg z) hind_Icc.1)]
      exact mul_le_of_le_one_right (hφ_nonneg z) hind_Icc.2)
  have hint_ψ : ∫ z, ψ z ∂stdGaussian (EuclideanSpace ℝ (Fin k)) = ∫ z, φ z * ψ z ∂volume := by
    rw [hstd_eq, integral_withDensity_eq_integral_toReal_smul hφ_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hφ_nonneg z), smul_eq_mul]
  have hint_B : (stdGaussian (EuclideanSpace ℝ (Fin k))).real B = ∫ z, φ z * ind z ∂volume := by
    rw [← integral_indicator_one hB_meas, hstd_eq,
      integral_withDensity_eq_integral_toReal_smul hφ_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hφ_nonneg z), smul_eq_mul]
  let c : ℝ := A * Real.exp (-R ^ 2 / 2)
  have hc_pos : 0 < c := mul_pos hA_pos (Real.exp_pos _)
  have hpt : ∀ z, (φ z - c) * (ψ z - ind z) ≤ 0 := fun z ↦ by
    by_cases hz : z ∈ B
    · have hnorm : ‖z‖ ≤ R := by simpa [B, Metric.mem_closedBall] using hz
      have hφ_ge : c ≤ φ z := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [(sq_le_sq₀ (norm_nonneg z) hR).mpr hnorm])) hA_pos.le
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hφ_ge)
        (by simp only [ind, indicator_of_mem hz, Pi.one_apply, sub_nonpos]; exact (hψ_Icc z).2)
    · have hnorm : R < ‖z‖ := by simpa [B, Metric.mem_closedBall, not_le] using hz
      have hφ_le : φ z ≤ c := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [(sq_lt_sq₀ hR (norm_nonneg z)).mpr hnorm])) hA_pos.le
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφ_le)
        (by simp only [ind, indicator_of_notMem hz, sub_zero]; exact (hψ_Icc z).1)
  have hlin_eq : (fun z ↦ (φ z - c) * (ψ z - ind z)) =
      fun z ↦ (φ z * ψ z - φ z * ind z) - c * (ψ z - ind z) := by funext z; ring
  have hint_nonpos : ∫ z, (φ z - c) * (ψ z - ind z) ∂volume ≤ 0 := integral_nonpos hpt
  have h1_int : Integrable (fun z ↦ φ z * ψ z - φ z * ind z) volume := hφψ_int.sub hφind_int
  have h3_int : Integrable (fun z ↦ ψ z - ind z) volume := hψ_int.sub hind_int
  rw [hlin_eq, integral_sub h1_int (h3_int.const_mul c), integral_sub hφψ_int hφind_int,
    integral_const_mul, integral_sub hψ_int hind_int] at hint_nonpos
  rw [hint_ψ, hint_B]
  linarith [mul_nonpos_of_nonneg_of_nonpos hc_pos.le (sub_nonpos.mpr hvol_real)]

/-- Bathtub / radial Gaussian density optimality (`lintegral` form): among all measurable
`[0, 1]`-valued functions `ψ` on `EuclideanSpace ℝ (Fin k)` whose Lebesgue integral is at most
`volume (closedBall 0 R)`, the centered ball indicator maximizes
`∫ s, ψ s ∂gaussianSourceMeasure k σ`. -/
theorem integral_gaussianSourceMeasure_le_closedBall_of_lintegral_le {k : ℕ} {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 ≤ R) {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_Icc : ∀ s, ψ s ∈ Icc (0 : ℝ) 1)
    (hvol : ∫⁻ s, ENNReal.ofReal (ψ s) ∂volume ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R)) :
    ∫ s, ψ s ∂gaussianSourceMeasure k σ ≤
      (gaussianSourceMeasure k σ).real (Metric.closedBall 0 R) := by
  let ψ₁ : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ ψ (σ • z)
  have hpre_ball : (fun z : EuclideanSpace ℝ (Fin k) ↦ σ • z) ⁻¹' Metric.closedBall 0 R =
      Metric.closedBall 0 (R / σ) := by
    ext z
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hσ.le]
    exact (le_div_iff₀' hσ).symm
  have hmap_vol : (volume : Measure (EuclideanSpace ℝ (Fin k))).map (fun z ↦ σ • z) =
      ENNReal.ofReal (|(σ ^ k)⁻¹|) • volume := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin k)))) hσ.ne'
  have hvol₁ : ∫⁻ z, ENNReal.ofReal (ψ₁ z) ∂volume ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (R / σ)) := by
    have h1 := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
      hψ_meas.ennreal_ofReal (measurable_const_smul σ)
    have h2 : ((volume : Measure (EuclideanSpace ℝ (Fin k))).map (fun z ↦ σ • z))
        (Metric.closedBall 0 R) =
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (R / σ)) := by
      rw [Measure.map_apply (measurable_const_smul σ) Metric.isClosed_closedBall.measurableSet,
        hpre_ball]
    rw [← h1, ← h2, hmap_vol, lintegral_smul_measure, smul_apply, smul_eq_mul, smul_eq_mul]
    gcongr
  have hmain := integral_stdGaussian_le_closedBall_of_lintegral_le (div_nonneg hR hσ.le)
    (hψ_meas.comp (measurable_const_smul σ)) (fun z ↦ hψ_Icc (σ • z)) hvol₁
  rw [gaussianSourceMeasure_eq_map_stdGaussian k σ,
    integral_map (measurable_const_smul σ).aemeasurable hψ_meas.aestronglyMeasurable,
    map_measureReal_apply (measurable_const_smul σ) Metric.isClosed_closedBall.measurableSet,
    hpre_ball]
  exact hmain

/-- Bathtub / radial Gaussian density optimality (Bochner-integral form): for any measurable,
`volume`-integrable `ψ : ℝ^k → [0, 1]` with `∫ s, ψ s ∂volume ≤ (volume (closedBall 0 R)).toReal`,
`∫ s, ψ s ∂gaussianSourceMeasure k σ ≤ (gaussianSourceMeasure k σ).real (closedBall 0 R)`. -/
theorem integral_gaussianSourceMeasure_le_closedBall {k : ℕ} {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_Icc : ∀ s, ψ s ∈ Icc (0 : ℝ) 1) (hψ_int : Integrable ψ volume)
    (hvol : ∫ s, ψ s ∂volume ≤
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R)).toReal) :
    ∫ s, ψ s ∂gaussianSourceMeasure k σ ≤
      (gaussianSourceMeasure k σ).real (Metric.closedBall 0 R) := by
  refine integral_gaussianSourceMeasure_le_closedBall_of_lintegral_le hσ hR hψ_meas hψ_Icc ?_
  have hB_lt_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) < ⊤ :=
    (isCompact_closedBall 0 R).measure_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hψ_int
    (Filter.Eventually.of_forall fun s ↦ (hψ_Icc s).1),
    ← ENNReal.ofReal_toReal hB_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal hvol

/-! ### 3. Non-asymptotic converse for randomized and deterministic JSCC codes -/

/-- Finite set of all channel output sequences `y : Fin n → ErasureSymbol m` having unerased
block positions `unerasedPositions y = A`. -/
def outputsForMask (m : ℕ) {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n → ErasureSymbol m) :=
  Finset.univ.filter fun y ↦ unerasedPositions y = A

@[simp, grind =]
theorem mem_outputsForMask {m n : ℕ} {A : Finset (Fin n)} {y : Fin n → ErasureSymbol m} :
    y ∈ outputsForMask m A ↔ unerasedPositions y = A := by
  simp [outputsForMask]

theorem blecMaskOutput_mem_outputsForMask {m n : ℕ} (A : Finset (Fin n))
    (x : Fin n → BlockSymbol m) :
    blecMaskOutput A x ∈ outputsForMask m A := by
  simp [unerasedPositions_blecMaskOutput]

/-- Exact cardinality `|outputsForMask m A| = 2 ^ (m * A.card)`. -/
theorem card_outputsForMask (m : ℕ) {n : ℕ} (A : Finset (Fin n)) :
    (outputsForMask m A).card = 2 ^ (m * A.card) := by
  let mkY : (A → BlockSymbol m) → (Fin n → ErasureSymbol m) :=
    fun g i ↦ if hi : i ∈ A then .block (g ⟨i, hi⟩) else .erasure
  have hbij : (outputsForMask m A).card = (Finset.univ : Finset (A → BlockSymbol m)).card := by
    symm
    refine Finset.card_bij (fun g _ ↦ mkY g)
      (fun g _ ↦ by
        rw [mem_outputsForMask]
        ext i
        by_cases hi : i ∈ A <;> simp [mkY, hi])
      (fun g₁ _ g₂ _ heq ↦ by
        funext ⟨i, hi⟩
        have h := congrFun heq i
        simpa [mkY, hi] using h)
      (fun y hy ↦ ⟨fun i ↦ match y i.1 with | .block z => z | .erasure => fun _ ↦ false,
        Finset.mem_univ _, ?_⟩)
    ext i
    have hyA : unerasedPositions y = A := mem_outputsForMask.mp hy
    by_cases hi : i ∈ A
    · cases hyi : y i with
      | erasure => exact absurd hyi (mem_unerasedPositions.mp (hyA ▸ hi))
      | block z => simp [mkY, hi, hyi]
    · have heq : y i = .erasure := by
        by_contra hne
        exact hi (hyA ▸ mem_unerasedPositions.mpr hne)
      simp [mkY, hi, heq]
  rw [hbij, Finset.card_univ, Fintype.card_fun, card_blockSymbol, Fintype.card_coe, ← pow_mul]

private lemma sum_blecErasureSetPMF_mul_card {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (f : ℕ → ℝ) :
    (∑ A : Finset (Fin n), (blecErasureSetPMF p A).toReal * f A.card) =
      ∑ j ∈ Finset.range (n + 1), erasureCountPMF p j * f j := by
  have huniv :
      (Finset.univ : Finset (Finset (Fin n))) =
        (Finset.range (n + 1)).biUnion
          (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      true_iff]
    exact ⟨A.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A),
      Finset.subset_univ A, rfl⟩
  have hdisj :
      ((Finset.range (n + 1) : Set ℕ)).PairwiseDisjoint
        (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [huniv, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [erasureCountPMF_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hcard : A.card = j := (Finset.mem_powersetCard.mp hA).2
  have hnn : 0 ≤ (∏ i ∈ A, (1 - p i)) * ∏ i ∈ Aᶜ, p i :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp i).2)
      (Finset.prod_nonneg fun i _ ↦ (hp i).1)
  rw [blecErasureSetPMF_apply hp, ENNReal.toReal_ofReal hnn, hcard]

private lemma lintegral_toMeasure_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (q : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂q.toMeasure = ∑ a : α, q a * f a := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [q.toMeasure_apply_singleton a (measurableSet_singleton a), mul_comm]

private lemma lintegral_map_pmf_fintype {α β : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (q : PMF α) (h : α → β)
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b, f b ∂(q.map h).toMeasure = ∑ a : α, q a * f (h a) := by
  rw [← PMF.toMeasure_map h q Measurable.of_discrete,
    lintegral_map hf Measurable.of_discrete, lintegral_toMeasure_fintype]

private lemma lintegral_distortionBall_swap {k : ℕ} (d : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin k))) [SFinite μ] [SFinite ν] :
    ∫⁻ s, ν (distortionBall d s) ∂μ = ∫⁻ z, μ (distortionBall d z) ∂ν := by
  let B : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
    {sz | sz.2 ∈ distortionBall d sz.1}
  have hB_meas : MeasurableSet B :=
    measurableSet_le
      (((continuous_norm.pow 2).measurable).comp (measurable_fst.sub measurable_snd))
      measurable_const
  have h1 : (μ.prod ν) B = ∫⁻ s, ν (distortionBall d s) ∂μ := Measure.prod_apply hB_meas
  have h2 : (μ.prod ν) B = ∫⁻ z, μ (distortionBall d z) ∂ν := by
    rw [Measure.prod_apply_symm hB_meas]
    refine lintegral_congr fun z ↦ congrArg μ ?_
    ext s; exact @mem_distortionBall_comm k d z s
  exact h1.symm.trans h2

private lemma conditionalConverseTerm_le_one_sub_integral (m j : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {σ d : ℝ} (hσ : 0 < σ) (hd : 0 ≤ d) {ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hψ_meas : Measurable ψ) (hψ_Icc : ∀ s, ψ s ∈ Icc (0 : ℝ) 1)
    (hcap : ∀ υ > 0,
      ∫ s, ψ s ∂sphericalReproductionMeasure k (σ ^ 2 * υ) ≤
        (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ)
    (hvol : ∫⁻ s, ENNReal.ofReal (ψ s) ∂volume ≤
      (2 : ℝ≥0∞) ^ (m * j) * ENNReal.ofReal (distortionBallVolume k d)) :
    conditionalConverseTerm m j k σ d ≤ 1 - ∫ s, ψ s ∂gaussianSourceMeasure k σ := by
  have _ : NeZero k := ⟨by omega⟩
  rw [conditionalConverseTerm_def]
  refine max_le ?_ ?_
  · -- First bound: spherical-cap union bound integrated against `sourceEnergyPDF`
    have hψ_int : Integrable ψ (gaussianSourceMeasure k σ) :=
      Integrable.of_mem_Icc 0 1 hψ_meas.aemeasurable (ae_of_all _ hψ_Icc)
    have h1mψ_int : Integrable (fun s ↦ 1 - ψ s) (gaussianSourceMeasure k σ) :=
      (integrable_const 1).sub hψ_int
    have hdis := integral_gaussianSourceMeasure_eq_radial_spherical hk hσ h1mψ_int
    have hlhs : 1 - ∫ s, ψ s ∂gaussianSourceMeasure k σ =
        ∫ s, (1 - ψ s) ∂gaussianSourceMeasure k σ := by
      rw [integral_sub (integrable_const 1) hψ_int, integral_const, probReal_univ, one_smul]
    rw [hlhs, hdis]
    have hpdf_int : Integrable (sourceEnergyPDF k) volume := by
      rw [funext (sourceEnergyPDF_def k)]
      exact TauCeti.Probability.integrable_gammaPDFReal (by positivity) (by positivity)
    have hpdf_meas : Measurable (sourceEnergyPDF k) := by
      rw [funext (sourceEnergyPDF_def k)]
      exact ProbabilityTheory.measurable_gammaPDFReal _ _
    let f₁ : ℝ → ℝ := fun υ ↦
      sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ)
    let f₂ : ℝ → ℝ := fun υ ↦
      sourceEnergyPDF k υ * ∫ s, (1 - ψ s) ∂sphericalReproductionMeasure k (σ ^ 2 * υ)
    have hf₁_meas : Measurable f₁ :=
      hpdf_meas.mul (measurable_const.max
        (measurable_const.sub ((measurable_maximalSourceCap hk σ d).const_mul _)))
    have hf₁_int : IntegrableOn f₁ (Ioi 0) volume := by
      refine hpdf_int.integrableOn.mono' hf₁_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with υ _
      have hm_Icc : max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
        linarith [mul_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (m * j))
          (maximalSourceCap_nonneg k σ d υ)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sourceEnergyPDF_nonneg hk υ) hm_Icc.1)]
      exact mul_le_of_le_one_right (sourceEnergyPDF_nonneg hk υ) hm_Icc.2
    have hshell_meas : Measurable (fun υ : ℝ ↦
        ∫ s, (1 - ψ s) ∂sphericalReproductionMeasure k (σ ^ 2 * υ)) := by
      let μU := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))
      let G : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → ℝ :=
        fun p ↦ 1 - ψ (√((k : ℝ) * (σ ^ 2 * p.1)) • p.2.val)
      have hG_meas : Measurable G := measurable_const.sub (hψ_meas.comp (by fun_prop))
      have hsm : StronglyMeasurable (fun υ : ℝ ↦ ∫ u, G (υ, u) ∂μU) :=
        hG_meas.stronglyMeasurable.integral_prod_right'
      have heq : (fun υ : ℝ ↦ ∫ s, (1 - ψ s) ∂sphericalReproductionMeasure k (σ ^ 2 * υ)) =
          fun υ : ℝ ↦ ∫ u, G (υ, u) ∂μU := by
        funext υ
        have hg_meas : Measurable
            (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
              √((k : ℝ) * (σ ^ 2 * υ)) • u.val) :=
          (by fun_prop : Continuous _).measurable
        rw [sphericalReproductionMeasure_def, integral_map (f := fun s ↦ 1 - ψ s)
          hg_meas.aemeasurable ((Measurable.sub measurable_const hψ_meas).aestronglyMeasurable)]
      rw [heq]
      exact hsm.measurable
    have hf₂_int : IntegrableOn f₂ (Ioi 0) volume := by
      refine hpdf_int.integrableOn.mono' (hpdf_meas.mul hshell_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with υ _
      have hshell_Icc :
          (∫ s, (1 - ψ s) ∂sphericalReproductionMeasure k (σ ^ 2 * υ)) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨integral_nonneg fun s ↦ sub_nonneg.mpr (hψ_Icc s).2, ?_⟩
        calc ∫ s, (1 - ψ s) ∂sphericalReproductionMeasure k (σ ^ 2 * υ)
            ≤ ∫ _ : EuclideanSpace ℝ (Fin k), (1 : ℝ)
                ∂sphericalReproductionMeasure k (σ ^ 2 * υ) :=
              integral_mono
                (Integrable.of_mem_Icc 0 1 (measurable_const.sub hψ_meas).aemeasurable
                  (ae_of_all _ fun s ↦ ⟨sub_nonneg.mpr (hψ_Icc s).2,
                    sub_le_self 1 (hψ_Icc s).1⟩))
                (integrable_const 1) (fun s ↦ sub_le_self 1 (hψ_Icc s).1)
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sourceEnergyPDF_nonneg hk υ) hshell_Icc.1)]
      exact mul_le_of_le_one_right (sourceEnergyPDF_nonneg hk υ) hshell_Icc.2
    refine setIntegral_mono_on hf₁_int hf₂_int measurableSet_Ioi fun υ hυ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sourceEnergyPDF_nonneg hk υ)
    have hψ_shell_int : Integrable ψ (sphericalReproductionMeasure k (σ ^ 2 * υ)) :=
      Integrable.of_mem_Icc 0 1 hψ_meas.aemeasurable (ae_of_all _ hψ_Icc)
    have h1m : ∫ s, (1 - ψ s) ∂sphericalReproductionMeasure k (σ ^ 2 * υ) =
        1 - ∫ s, ψ s ∂sphericalReproductionMeasure k (σ ^ 2 * υ) := by
      rw [integral_sub (integrable_const 1) hψ_shell_int, integral_const, probReal_univ, one_smul]
    rw [h1m]
    refine max_le ?_ (by linarith [hcap υ hυ])
    have hle1 : ∫ s, ψ s ∂sphericalReproductionMeasure k (σ ^ 2 * υ) ≤ 1 := by
      calc ∫ s, ψ s ∂sphericalReproductionMeasure k (σ ^ 2 * υ)
          ≤ ∫ _ : EuclideanSpace ℝ (Fin k), (1 : ℝ)
              ∂sphericalReproductionMeasure k (σ ^ 2 * υ) :=
            integral_mono hψ_shell_int (integrable_const 1) (fun s ↦ (hψ_Icc s).2)
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    linarith
  · -- Second bound: centered Gaussian ball optimality (Bathtub Lemma)
    let R : ℝ := √((k : ℝ) * d) * (2 : ℝ) ^ (((m * j : ℕ) : ℝ) / (k : ℝ))
    have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg zero_le_two _)
    have hvol_R :
        ∫⁻ s, ENNReal.ofReal (ψ s) ∂volume ≤
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) := by
      rwa [volume_closedBall_scaled_distortion m j hk hd]
    have hbath := integral_gaussianSourceMeasure_le_closedBall_of_lintegral_le
      hσ hR hψ_meas hψ_Icc hvol_R
    rw [gaussianSourceMeasure_real_closedBall_zero hσ hR] at hbath
    have hrad_eq :
        R ^ 2 / σ ^ 2 = (k : ℝ) * (d / σ ^ 2) * (2 : ℝ) ^ ((2 * (m * j) : ℝ) / (k : ℝ)) := by
      dsimp [R]
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ _),
        ← Real.rpow_mul zero_le_two]
      have hexp :
          (((m * j : ℕ) : ℝ) / (k : ℝ)) * ((2 : ℕ) : ℝ) = (2 * (m * j) : ℝ) / (k : ℝ) := by
        push_cast; ring
      rw [hexp]
      ring
    rw [hrad_eq] at hbath
    linarith

/-- Non-asymptotic converse lower bound for any (possibly randomized) $(n, k)$ joint
source–channel code `C : RandomizedJSCCCode.{u} m n k` over `blecBlockChannel m n p`. -/
theorem nonasymptoticConverseBound_le_randomized_excessDistortionProb.{u} (m n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d : ℝ} (hσ : 0 < σ)
    (hd : 0 ≤ d) (C : RandomizedJSCCCode.{u} m n k) :
    nonasymptoticConverseBound m n k p σ d ≤ C.excessDistortionProb p σ d := by
  let E := EuclideanSpace ℝ (Fin k)
  let YSeq := Fin n → ErasureSymbol m
  let XSeq := Fin n → BlockSymbol m
  let W := ((((C.Seed × E) × XSeq) × YSeq) × E)
  have hmeas_succ : MeasurableSet {w : W | w.2 ∈ distortionBall d w.1.1.1.2} :=
    measurableSet_le (((continuous_norm.pow 2).measurable).comp
      ((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).sub
        measurable_snd)) measurable_const
  have hcompl : {w : W | (k : ℝ) * d < ‖w.1.1.1.2 - w.2‖ ^ 2} =
      ({w : W | w.2 ∈ distortionBall d w.1.1.1.2})ᶜ := by
    ext w; change (k : ℝ) * d < ‖w.1.1.1.2 - w.2‖ ^ 2 ↔ w.2 ∉ distortionBall d w.1.1.1.2
    rw [mem_distortionBall, not_le]
  have herr_eq : C.excessDistortionProb p σ d =
      1 - (C.jointLaw p σ).real {w : W | w.2 ∈ distortionBall d w.1.1.1.2} := by
    change (C.jointLaw p σ).real {w : W | (k : ℝ) * d < ‖w.1.1.1.2 - w.2‖ ^ 2} = _
    rw [hcompl, probReal_compl_eq_one_sub hmeas_succ]
  have hmeas_dec_ball : ∀ y : YSeq,
      Measurable (fun q : C.Seed × E ↦ C.decKernel (q.1, y) (distortionBall d q.2)) := fun y ↦ by
    let κy : Kernel (C.Seed × E) E :=
      C.decKernel.comap (fun q : C.Seed × E ↦ (q.1, y)) (by fun_prop)
    have hset : MeasurableSet {qz : (C.Seed × E) × E | qz.2 ∈ distortionBall d qz.1.2} :=
      measurableSet_le (((continuous_norm.pow 2).measurable).comp
        ((measurable_snd.comp measurable_fst).sub measurable_snd)) measurable_const
    exact Kernel.measurable_kernel_prodMk_left (κ := κy) hset
  let ψE : C.Seed → Finset (Fin n) → E → ℝ≥0∞ := fun ω A s ↦
    min 1 (∑ y ∈ outputsForMask m A, C.decKernel (ω, y) (distortionBall d s))
  have hmeas_ψE : ∀ A : Finset (Fin n), Measurable (fun q : C.Seed × E ↦ ψE q.1 A q.2) :=
    fun A ↦ measurable_const.min
      (Finset.measurable_sum (outputsForMask m A) fun y _ ↦ hmeas_dec_ball y)
  have hjoint_le : (C.jointLaw p σ) {w : W | w.2 ∈ distortionBall d w.1.1.1.2} ≤
      ∫⁻ ω, (∑ A : Finset (Fin n),
        blecErasureSetPMF p A * ∫⁻ s, ψE ω A s ∂gaussianSourceMeasure k σ) ∂C.seedLaw := by
    let μ0 := C.seedLaw.prod (gaussianSourceMeasure k σ)
    let μ1 := μ0.compProd C.encKernel
    let κY : Kernel ((C.Seed × E) × XSeq) YSeq :=
      (blecBlockKernel m n p).comap Prod.snd measurable_snd
    let μ2 := μ1.compProd κY
    let κZ := C.decKernel.comap (fun u : ((C.Seed × E) × XSeq) × YSeq ↦ (u.1.1.1, u.2))
      (by fun_prop)
    change (μ2.compProd κZ) {w : W | w.2 ∈ distortionBall d w.1.1.1.2} ≤ _
    rw [Measure.compProd_apply hmeas_succ]
    have hstepZ : ∀ u : ((C.Seed × E) × XSeq) × YSeq,
        κZ u (Prod.mk u ⁻¹' {w : W | w.2 ∈ distortionBall d w.1.1.1.2}) =
          C.decKernel (u.1.1.1, u.2) (distortionBall d u.1.1.2) := fun _ ↦ rfl
    simp_rw [hstepZ]
    have hm_u : Measurable (fun u : ((C.Seed × E) × XSeq) × YSeq ↦
        C.decKernel (u.1.1.1, u.2) (distortionBall d u.1.1.2)) :=
      Kernel.measurable_kernel_prodMk_left (κ := κZ) hmeas_succ
    rw [Measure.lintegral_compProd hm_u]
    have hstepY : ∀ qx : (C.Seed × E) × XSeq,
        ∫⁻ y, C.decKernel (qx.1.1, y) (distortionBall d qx.1.2) ∂(κY qx) ≤
          ∑ A : Finset (Fin n), blecErasureSetPMF p A * ψE qx.1.1 A qx.1.2 := fun qx ↦ by
      change ∫⁻ y, C.decKernel (qx.1.1, y) (distortionBall d qx.1.2)
          ∂(blecBlockKernel m n p qx.2) ≤ _
      rw [blecBlockKernel_def, discreteChannelToKernel_apply,
        blecBlockChannel_eq_map_blecMaskOutput m n hp qx.2,
        lintegral_map_pmf_fintype _ _ Measurable.of_discrete]
      refine Finset.sum_le_sum fun A _ ↦ ?_
      have hmin : C.decKernel (qx.1.1, blecMaskOutput A qx.2) (distortionBall d qx.1.2) ≤
          ψE qx.1.1 A qx.1.2 := le_min prob_le_one
        (Finset.single_le_sum (f := fun y ↦ C.decKernel (qx.1.1, y) (distortionBall d qx.1.2))
          (fun _ _ ↦ zero_le) (blecMaskOutput_mem_outputsForMask A qx.2))
      gcongr
    refine (lintegral_mono hstepY).trans_eq ?_
    have hm_sum_qx : Measurable (fun qx : (C.Seed × E) × XSeq ↦
        ∑ A : Finset (Fin n), blecErasureSetPMF p A * ψE qx.1.1 A qx.1.2) :=
      (Finset.measurable_sum Finset.univ fun A _ ↦ (hmeas_ψE A).const_mul _).comp measurable_fst
    rw [Measure.lintegral_compProd hm_sum_qx]
    have hstepX : ∀ q : C.Seed × E,
        (∫⁻ _ : XSeq, (∑ A : Finset (Fin n), blecErasureSetPMF p A * ψE q.1 A q.2)
          ∂C.encKernel q) = ∑ A : Finset (Fin n), blecErasureSetPMF p A * ψE q.1 A q.2 :=
      fun _ ↦ by rw [lintegral_const, measure_univ, mul_one]
    simp_rw [hstepX]
    rw [MeasureTheory.lintegral_prod _
      (Finset.measurable_sum Finset.univ fun A _ ↦ (hmeas_ψE A).const_mul _).aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    dsimp only
    rw [lintegral_finsetSum (f := fun A s ↦ blecErasureSetPMF p A * ψE ω A s) Finset.univ
      fun A _ ↦ ((hmeas_ψE A).comp (measurable_const.prodMk measurable_id)).const_mul _]
    exact Finset.sum_congr rfl fun A _ ↦
      lintegral_const_mul _ (f := fun s ↦ ψE ω A s)
        ((hmeas_ψE A).comp (measurable_const.prodMk measurable_id))
  let ψ : C.Seed → Finset (Fin n) → E → ℝ := fun ω A s ↦
    min 1 (∑ y ∈ outputsForMask m A, (C.decKernel (ω, y)).real (distortionBall d s))
  have hψE_eq : ∀ ω A s, ψE ω A s = ENNReal.ofReal (ψ ω A s) := fun ω A s ↦ by
    have hsum_fin : ∑ y ∈ outputsForMask m A, C.decKernel (ω, y) (distortionBall d s) ≠ ⊤ :=
      ENNReal.sum_lt_top.mpr (fun y _ ↦ measure_lt_top _ _) |>.ne
    have htoReal : (∑ y ∈ outputsForMask m A, C.decKernel (ω, y) (distortionBall d s)).toReal =
        ∑ y ∈ outputsForMask m A, (C.decKernel (ω, y)).real (distortionBall d s) :=
      ENNReal.toReal_sum fun y _ ↦ measure_ne_top _ _
    dsimp [ψE, ψ]
    rcases le_total 1
        (∑ y ∈ outputsForMask m A, C.decKernel (ω, y) (distortionBall d s)) with h | h
    · have hr : 1 ≤ ∑ y ∈ outputsForMask m A, (C.decKernel (ω, y)).real (distortionBall d s) := by
        rw [← htoReal, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono hsum_fin h
      rw [min_eq_left h, min_eq_left hr, ENNReal.ofReal_one]
    · have hr : ∑ y ∈ outputsForMask m A, (C.decKernel (ω, y)).real (distortionBall d s) ≤ 1 := by
        rw [← htoReal]; exact ENNReal.toReal_mono ENNReal.one_ne_top h
      rw [min_eq_right h, min_eq_right hr, ← htoReal, ENNReal.ofReal_toReal hsum_fin]
  have hψ_meas : ∀ ω A, Measurable (ψ ω A) := fun ω A ↦
    measurable_const.min <| Finset.measurable_sum (outputsForMask m A) fun y _ ↦
      ENNReal.measurable_toReal.comp
        ((hmeas_dec_ball y).comp (measurable_const.prodMk measurable_id))
  have hψ_Icc : ∀ ω A s, ψ ω A s ∈ Icc (0 : ℝ) 1 := fun ω A s ↦
    ⟨le_min zero_le_one (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg), min_le_left _ _⟩
  have hseed_term : ∀ ω : C.Seed, ∀ A : Finset (Fin n),
      conditionalConverseTerm m A.card k σ d ≤ 1 - ∫ s, ψ ω A s ∂gaussianSourceMeasure k σ := by
    intro ω A
    refine conditionalConverseTerm_le_one_sub_integral m A.card hk hσ hd
      (hψ_meas ω A) (hψ_Icc ω A) ?_ ?_
    · intro υ hυ
      let μ_υ := sphericalReproductionMeasure k (σ ^ 2 * υ)
      have _ : NeZero k := ⟨by omega⟩
      have hψ_int : Integrable (ψ ω A) μ_υ :=
        Integrable.of_mem_Icc 0 1 (hψ_meas ω A).aemeasurable (ae_of_all _ (hψ_Icc ω A))
      have hf_meas : ∀ y : YSeq,
          Measurable (fun s : E ↦ (C.decKernel (ω, y)).real (distortionBall d s)) :=
        fun y ↦ ENNReal.measurable_toReal.comp
          ((hmeas_dec_ball y).comp (measurable_const.prodMk measurable_id))
      have hsum_int : ∀ y ∈ outputsForMask m A,
          Integrable (fun s ↦ (C.decKernel (ω, y)).real (distortionBall d s)) μ_υ :=
        fun y _ ↦ Integrable.of_mem_Icc 0 1 (hf_meas y).aemeasurable
          (ae_of_all _ fun _ ↦ ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩)
      have hle_sum : ∫ s, ψ ω A s ∂μ_υ ≤
          ∑ y ∈ outputsForMask m A, ∫ s, (C.decKernel (ω, y)).real (distortionBall d s) ∂μ_υ :=
        (integral_mono hψ_int (integrable_finsetSum _ hsum_int)
          (fun _ ↦ min_le_right _ _)).trans_eq (integral_finsetSum _ hsum_int)
      refine hle_sum.trans ?_
      have hm_z : Measurable (fun z : E ↦ μ_υ.real (distortionBall d z)) := by
        let κμ : Kernel E E := Kernel.const E μ_υ
        have hB : MeasurableSet {zs : E × E | zs.2 ∈ distortionBall d zs.1} :=
          measurableSet_le
            (((continuous_norm.pow 2).measurable).comp (measurable_fst.sub measurable_snd))
            measurable_const
        exact ENNReal.measurable_toReal.comp (Kernel.measurable_kernel_prodMk_left (κ := κμ) hB)
      have hterm_le : ∀ y ∈ outputsForMask m A,
          ∫ s, (C.decKernel (ω, y)).real (distortionBall d s) ∂μ_υ ≤
            maximalSourceCap k σ d υ := fun y hy ↦ by
        have hswap_enn := lintegral_distortionBall_swap d μ_υ (C.decKernel (ω, y))
        have hl : ENNReal.ofReal (∫ s, (C.decKernel (ω, y)).real (distortionBall d s) ∂μ_υ) =
            ∫⁻ s, C.decKernel (ω, y) (distortionBall d s) ∂μ_υ := by
          rw [ofReal_integral_eq_lintegral_ofReal (hsum_int y hy)
            (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
          exact lintegral_congr fun s ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
        have hr : ENNReal.ofReal (∫ z, μ_υ.real (distortionBall d z) ∂C.decKernel (ω, y)) =
            ∫⁻ z, μ_υ (distortionBall d z) ∂C.decKernel (ω, y) := by
          rw [ofReal_integral_eq_lintegral_ofReal
            (Integrable.of_mem_Icc 0 1 hm_z.aemeasurable
              (ae_of_all _ fun _ ↦ ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩))
            (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
          exact lintegral_congr fun z ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
        have hswap_real : ∫ s, (C.decKernel (ω, y)).real (distortionBall d s) ∂μ_υ =
            ∫ z, μ_υ.real (distortionBall d z) ∂C.decKernel (ω, y) := by
          have hnn_l : 0 ≤ ∫ s, (C.decKernel (ω, y)).real (distortionBall d s) ∂μ_υ :=
            integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
          have hnn_r : 0 ≤ ∫ z, μ_υ.real (distortionBall d z) ∂C.decKernel (ω, y) :=
            integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
          simpa [ENNReal.toReal_ofReal hnn_l, ENNReal.toReal_ofReal hnn_r] using
            congrArg ENNReal.toReal (hl.trans (hswap_enn.trans hr.symm))
        rw [hswap_real]
        calc ∫ z, μ_υ.real (distortionBall d z) ∂C.decKernel (ω, y)
            ≤ ∫ _ : E, maximalSourceCap k σ d υ ∂C.decKernel (ω, y) :=
              integral_mono
                (Integrable.of_mem_Icc 0 1 hm_z.aemeasurable
                  (ae_of_all _ fun _ ↦ ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩))
                (integrable_const _)
                (sphericalReproductionMeasure_distortionBall_le_maximalSourceCap hk hσ d hυ)
          _ = maximalSourceCap k σ d υ := by rw [integral_const, probReal_univ, one_smul]
      calc ∑ y ∈ outputsForMask m A, ∫ s, (C.decKernel (ω, y)).real (distortionBall d s) ∂μ_υ
          ≤ ∑ _y ∈ outputsForMask m A, maximalSourceCap k σ d υ := Finset.sum_le_sum hterm_le
        _ = (2 : ℝ) ^ (m * A.card) * maximalSourceCap k σ d υ := by
            rw [Finset.sum_const, card_outputsForMask, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · have hle_sum : ∀ s : E, ENNReal.ofReal (ψ ω A s) ≤
          ∑ y ∈ outputsForMask m A, C.decKernel (ω, y) (distortionBall d s) := fun s ↦ by
        rw [← hψE_eq ω A s]; exact min_le_right _ _
      calc ∫⁻ s, ENNReal.ofReal (ψ ω A s) ∂volume
          ≤ ∫⁻ s, (∑ y ∈ outputsForMask m A,
              C.decKernel (ω, y) (distortionBall d s)) ∂volume := lintegral_mono hle_sum
        _ = ∑ y ∈ outputsForMask m A, ∫⁻ s, C.decKernel (ω, y) (distortionBall d s) ∂volume :=
            lintegral_finsetSum _ fun y _ ↦
              (hmeas_dec_ball y).comp (measurable_const.prodMk measurable_id)
        _ = ∑ y ∈ outputsForMask m A, ∫⁻ z, volume (distortionBall d z) ∂C.decKernel (ω, y) :=
            Finset.sum_congr rfl fun y _ ↦
              lintegral_distortionBall_swap d volume (C.decKernel (ω, y))
        _ = ∑ y ∈ outputsForMask m A, ENNReal.ofReal (distortionBallVolume k d) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp_rw [volume_distortionBall hd]; rw [lintegral_const, measure_univ, mul_one]
        _ = (2 : ℝ≥0∞) ^ (m * A.card) * ENNReal.ofReal (distortionBallVolume k d) := by
            rw [Finset.sum_const, card_outputsForMask, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hinner_eq : ∀ ω : C.Seed, ∀ A : Finset (Fin n),
      ∫⁻ s, ψE ω A s ∂gaussianSourceMeasure k σ =
        ENNReal.ofReal (∫ s, ψ ω A s ∂gaussianSourceMeasure k σ) := fun ω A ↦ by
    simp_rw [hψE_eq ω A]
    exact (ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_mem_Icc 0 1 (hψ_meas ω A).aemeasurable (ae_of_all _ (hψ_Icc ω A)))
      (ae_of_all _ fun s ↦ (hψ_Icc ω A s).1)).symm
  have hseed_upper : ∀ ω : C.Seed,
      (∑ A : Finset (Fin n), blecErasureSetPMF p A * ∫⁻ s, ψE ω A s ∂gaussianSourceMeasure k σ) ≤
        ENNReal.ofReal (1 - nonasymptoticConverseBound m n k p σ d) := fun ω ↦ by
    have hsum_pmf_one : ∑ A : Finset (Fin n), (blecErasureSetPMF p A).toReal = 1 := by
      have h1 := sum_blecErasureSetPMF_mul_card hp (fun _ ↦ (1 : ℝ))
      simp only [mul_one] at h1; exact h1.trans (sum_erasureCountPMF p)
    have hsum_real_le : (∑ A : Finset (Fin n),
        (blecErasureSetPMF p A).toReal * ∫ s, ψ ω A s ∂gaussianSourceMeasure k σ) ≤
          1 - nonasymptoticConverseBound m n k p σ d := by
      have hconv_eq : nonasymptoticConverseBound m n k p σ d = ∑ A : Finset (Fin n),
          (blecErasureSetPMF p A).toReal * conditionalConverseTerm m A.card k σ d :=
        (nonasymptoticConverseBound_def m n k p σ d).trans
          (sum_blecErasureSetPMF_mul_card hp (fun j ↦ conditionalConverseTerm m j k σ d)).symm
      have hdiff : 1 - (∑ A : Finset (Fin n),
            (blecErasureSetPMF p A).toReal * ∫ s, ψ ω A s ∂gaussianSourceMeasure k σ) =
          ∑ A : Finset (Fin n),
            (blecErasureSetPMF p A).toReal * (1 - ∫ s, ψ ω A s ∂gaussianSourceMeasure k σ) := by
        nth_rw 1 [← hsum_pmf_one]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun A _ ↦ by ring
      have hge : nonasymptoticConverseBound m n k p σ d ≤ ∑ A : Finset (Fin n),
          (blecErasureSetPMF p A).toReal * (1 - ∫ s, ψ ω A s ∂gaussianSourceMeasure k σ) := by
        rw [hconv_eq]
        exact Finset.sum_le_sum fun A _ ↦
          mul_le_mul_of_nonneg_left (hseed_term ω A) ENNReal.toReal_nonneg
      linarith
    have heq_ofReal : (∑ A : Finset (Fin n),
          blecErasureSetPMF p A * ∫⁻ s, ψE ω A s ∂gaussianSourceMeasure k σ) =
        ENNReal.ofReal (∑ A : Finset (Fin n),
          (blecErasureSetPMF p A).toReal * ∫ s, ψ ω A s ∂gaussianSourceMeasure k σ) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun A _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (integral_nonneg fun s ↦ (hψ_Icc ω A s).1))]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [hinner_eq ω A, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((blecErasureSetPMF p).apply_ne_top A)]
    rw [heq_ofReal]; exact ENNReal.ofReal_le_ofReal hsum_real_le
  have hjoint_le_const : (C.jointLaw p σ) {w : W | w.2 ∈ distortionBall d w.1.1.1.2} ≤
      ENNReal.ofReal (1 - nonasymptoticConverseBound m n k p σ d) :=
    hjoint_le.trans ((lintegral_mono hseed_upper).trans_eq (by simp))
  have h1m_nonneg : 0 ≤ 1 - nonasymptoticConverseBound m n k p σ d := by
    have hle1 : nonasymptoticConverseBound m n k p σ d ≤ 1 := by
      rw [nonasymptoticConverseBound_def]
      calc ∑ j ∈ Finset.range (n + 1), erasureCountPMF p j * conditionalConverseTerm m j k σ d
          ≤ ∑ j ∈ Finset.range (n + 1), erasureCountPMF p j * 1 := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
              (erasureCountPMF_nonneg hp j)
            have h0 := conditionalConverseTerm_le_one_sub_integral m j hk hσ hd
              (ψ := fun _ ↦ 0) measurable_const (fun _ ↦ ⟨le_refl 0, zero_le_one⟩)
              (fun υ _ ↦ by
                simp only [integral_zero]
                exact mul_nonneg (by positivity) (maximalSourceCap_nonneg k σ d υ)) (by simp)
            simpa using h0
        _ = 1 := by simp [sum_erasureCountPMF p]
    linarith
  have hreal_le : (C.jointLaw p σ).real {w : W | w.2 ∈ distortionBall d w.1.1.1.2} ≤
      1 - nonasymptoticConverseBound m n k p σ d := by
    rw [Measure.real, ← ENNReal.toReal_ofReal h1m_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hjoint_le_const
  rw [herr_eq]; linarith

/-- Non-asymptotic converse lower bound for any deterministic $(n, k)$ joint source–channel code
`C : DeterministicJSCCCode m n k` over `blecBlockChannel m n p`. -/
theorem nonasymptoticConverseBound_le_deterministic_excessDistortionProb (m n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d : ℝ} (hσ : 0 < σ)
    (hd : 0 ≤ d) (C : DeterministicJSCCCode m n k) :
    nonasymptoticConverseBound m n k p σ d ≤ C.excessDistortionProb p σ d := by
  rw [← C.toRandomized_excessDistortionProb.{0}]
  exact nonasymptoticConverseBound_le_randomized_excessDistortionProb.{0} m n hk hp hσ hd
    C.toRandomized.{0}

/-- Non-asymptotic converse for general (possibly randomized) $(d, \epsilon, n, k)$ source–channel
codes over a nonstationary BLEC: if `ExistsJSCCCode.{u} m n k p σ d ε`, then
`nonasymptoticConverseBound m n k p σ d ≤ ε`. -/
theorem nonasymptotic_converse.{u} {m n k : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ) (hd : 0 ≤ d)
    (hex : ExistsJSCCCode.{u} m n k p σ d ε) :
    nonasymptoticConverseBound m n k p σ d ≤ ε := by
  rcases hex with ⟨C, hC⟩
  exact
    (nonasymptoticConverseBound_le_randomized_excessDistortionProb.{u} m n hk hp hσ hd C).trans hC

/-- Non-asymptotic converse for deterministic $(d, \epsilon, n, k)$ source–channel codes over a
nonstationary BLEC: if `ExistsDeterministicJSCCCode m n k p σ d ε`, then
`nonasymptoticConverseBound m n k p σ d ≤ ε`. -/
theorem nonasymptotic_converse_deterministic {m n k : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ) (hd : 0 ≤ d)
    (hex : ExistsDeterministicJSCCCode m n k p σ d ε) :
    nonasymptoticConverseBound m n k p σ d ≤ ε :=
  nonasymptotic_converse.{0} hk hp hσ hd hex.existsJSCCCode.{0}

end Papers.arxiv_2609_38725
