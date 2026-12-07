module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v1), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.RateDistortionCurves
public import Papers.arxiv_2602_05790.WaterfillingUpper
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Oracle Waterfilling Converse, Achievability, and Colored-Source Rate-Distortion

This module formalizes Proposition 2.1 (`\label{prop:oracle_wf}`: lower bound `\label{eq:lb_wf}`
and re-exported upper bound `\label{eq:ub_wf}` via `WaterfillingUpper`) and the colored-source
additive rate-distortion characterization (Appendix G `\label{sec:colo_x}`) from Alina Harbuzova,
Or Ordentlich, and Yury Polyanskiy,
*"Price of metric universality in vector quantization is at most 0.11 bit"*, `arXiv:2602.05790v2`,
under standard Lean axioms:
* **Oracle waterfilling lower bound** (`oracleQuantizer_distortion_ge_wfDistortion`,
  `oracleQuantizer_distortion_ge_wfDistortion_exactRate`): for any positive semidefinite
  $\Sigma_X \in \mathbb{S}_+^n$ and any $(n, M)$ oracle quantizer at rate $R$,
  $\mathbb{E}[d_{\Sigma_X}(W, g(f(W)))] \ge n \mathbf{D}_{\mathrm{wf}}(R, \Sigma_X)$
  whenever $M \le 2^{n R}$.
* **Oracle waterfilling upper bound** (re-exported from `WaterfillingUpper`:
  `oracleQuantizer_exists_distortion_le_wfDistortion_param_general`,
  `oracleQuantizer_exists_distortion_le_wfDistortion_param`,
  `oracleQuantizer_exists_distortion_le_wfDistortion`): single-shot Gaussian random-coding bound
  and Proposition 2.1 upper bound with finite-blocklength rate backoff $c \sqrt{(\log n)/n}$ and
  additive trace tail $c n^{-B} \mathrm{tr}\,\Sigma_X$.
* **Colored-$X$ linear MMSE additive rate-distortion** (`mmseFilterMatrix`,
  `mmseFilterMatrix_orthogonal_diagonal`, `mmseFilter_distortion_eq_rcDistortionParam`,
  `mmseFilter_mutualInfo_eq_rcRateParam`): for independent $X \sim \mathcal{N}(0, \Sigma_X)$ and
  $Z \sim \mathcal{N}(0, T^{-1} I_n)$, the linear MMSE estimator $\widehat{X} = F(X + Z)$ attains
  per-coordinate MSE $D_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), T)$ and mutual information rate
  $R_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), T)$.

## Main declarations

* `Papers.arxiv_2602_05790.oracleQuantizer_distortion_ge_wfDistortion`
* `Papers.arxiv_2602_05790.oracleQuantizer_distortion_ge_wfDistortion_exactRate`
* `Papers.arxiv_2602_05790.oracleQuantizer_exists_distortion_le_wfDistortion_param_general`
* `Papers.arxiv_2602_05790.oracleQuantizer_exists_distortion_le_wfDistortion_param`
* `Papers.arxiv_2602_05790.oracleQuantizer_exists_distortion_le_wfDistortion`
* `Papers.arxiv_2602_05790.mmseFilterMatrix`
* `Papers.arxiv_2602_05790.mmseFilterMatrix_orthogonal_diagonal`
* `Papers.arxiv_2602_05790.mmseFilter_distortion_eq_rcDistortionParam`
* `Papers.arxiv_2602_05790.mmseFilter_mutualInfo_eq_rcRateParam`

## Source correspondence

* `intro.tex` (`\label{prop:oracle_wf}`, lines 147–180).
* `proofs.tex` (`\label{sec:ub_wf}`,
  lines 97–190).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory ProbabilityTheory InformationTheory Matrix Real BigOperators
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### Orthogonal Isometries and Standard Gaussian Rotation -/

private noncomputable def orthogonalLinearIsometryEquiv {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU
  have hUUt : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hU
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap
        (Matrix.toEuclideanLin U) (Matrix.toEuclideanLin Uᵀ)
        (by
          ext x i
          change (U *ᵥ (Uᵀ *ᵥ x.ofLp)) i = x.ofLp i
          have h := congr_fun (Matrix.mulVec_mulVec x.ofLp U Uᵀ) i
          rw [hUUt, Matrix.one_mulVec] at h
          exact h)
        (by
          ext x i
          change (Uᵀ *ᵥ (U *ᵥ x.ofLp)) i = x.ofLp i
          have h := congr_fun (Matrix.mulVec_mulVec x.ofLp Uᵀ U) i
          rw [hUtU, Matrix.one_mulVec] at h
          exact h)
      norm_map' := fun x ↦ ?_ }
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  change ⟪Matrix.toEuclideanLin U x, Matrix.toEuclideanLin U x⟫ = ⟪x, x⟫
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change dotProduct (U *ᵥ x.ofLp) (U *ᵥ x.ofLp) = dotProduct x.ofLp x.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hUtU, Matrix.vecMul_one]

private lemma transpose_mem_orthogonalGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Uᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU
  exact Matrix.mem_unitaryGroup_iff.mpr (by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hUtU)

private lemma map_ofLp_stdGaussian (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map WithLp.ofLp =
      Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
  have hmeas_to : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable
  have hmeas_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin n),
    Measure.map_map hmeas_of hmeas_to]
  exact Measure.map_id

private lemma map_orthTranspose_stdGaussian {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun w ↦ Uᵀ *ᵥ w.ofLp) =
      Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
  let e := orthogonalLinearIsometryEquiv (transpose_mem_orthogonalGroup hU)
  have hcomp : (fun w : EuclideanSpace ℝ (Fin n) ↦ Uᵀ *ᵥ w.ofLp) = WithLp.ofLp ∘ e := by
    funext w
    rfl
  have hmeas_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable
  rw [hcomp, ← Measure.map_map hmeas_of e.continuous.measurable,
    ProbabilityTheory.stdGaussian_map e, map_ofLp_stdGaussian]

/-! ### Proposition 2.1 Lower Bound: Oracle Waterfilling Converse -/

private lemma klDiv_inv_smul_le_ofReal_neg_log {α : Type*} [MeasurableSpace α]
    {μ₀ ν₀ : Measure α} [IsProbabilityMeasure ν₀] (hle : μ₀ ≤ ν₀)
    {p : ℝ} (hp : p = μ₀.real Set.univ) (hp_pos : 0 < p) :
    klDiv ((p⁻¹).toNNReal • μ₀) ν₀ ≤ ENNReal.ofReal (-Real.log p) := by
  have hp_le : p ≤ 1 := by
    rw [hp, measureReal_def, ← probReal_univ (μ := ν₀), measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top ν₀ _) (hle Set.univ)
  have _ : IsFiniteMeasure μ₀ := ⟨lt_of_le_of_lt (hle Set.univ) (measure_lt_top ν₀ _)⟩
  have hac₀ : μ₀ ≪ ν₀ := fun s hs ↦ nonpos_iff_eq_zero.mp ((hle s).trans_eq hs)
  set c : ℝ≥0 := (p⁻¹).toNNReal
  have hc_coe : (c : ℝ) = p⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hp_pos.le)
  have hac : c • μ₀ ≪ ν₀ := hac₀.smul_left (c : ℝ≥0∞)
  have hrn_smul : (c • μ₀).rnDeriv ν₀ =ᵐ[ν₀] (c : ℝ≥0∞) • μ₀.rnDeriv ν₀ :=
    Measure.rnDeriv_smul_left_of_ne_top μ₀ ν₀ ENNReal.coe_ne_top
  have hrn_le : μ₀.rnDeriv ν₀ ≤ᵐ[ν₀] 1 := Measure.rnDeriv_le_one_of_le hle
  set r : α → ℝ := fun x ↦ (μ₀.rnDeriv ν₀ x).toReal
  have hr_int : Integrable r ν₀ := Measure.integrable_toReal_rnDeriv
  have hr_integral : ∫ x, r x ∂ν₀ = p := by
    rw [hp]
    exact Measure.integral_toReal_rnDeriv hac₀
  set g : α → ℝ := fun x ↦ p⁻¹ * (-Real.log p - 1) * r x + 1
  have hg_int : Integrable g ν₀ := (hr_int.const_mul _).add (integrable_const 1)
  have hae_bound : ∀ᵐ x ∂ν₀,
      ENNReal.ofReal (klFun (((c • μ₀).rnDeriv ν₀ x).toReal)) ≤ ENNReal.ofReal (g x) := by
    filter_upwards [hrn_smul, hrn_le] with x hx_smul hx_le
    refine ENNReal.ofReal_le_ofReal ?_
    have hr0 : 0 ≤ r x := ENNReal.toReal_nonneg
    have hr1 : r x ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx_le
    have htoReal : ((c • μ₀).rnDeriv ν₀ x).toReal = p⁻¹ * r x := by
      rw [hx_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, hc_coe]
    rw [htoReal, klFun_apply]
    rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
    · simp [g, ← hr_eq]
    · have hpr_pos : 0 < p⁻¹ * r x := mul_pos (inv_pos.mpr hp_pos) hr_pos
      rw [Real.log_mul (inv_pos.mpr hp_pos).ne' hr_pos.ne', Real.log_inv]
      have hmul : p⁻¹ * r x * Real.log (r x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpr_pos.le (Real.log_nonpos hr_pos.le hr1)
      simp only [g]
      linarith
  calc
    klDiv (c • μ₀) ν₀ = ∫⁻ x, ENNReal.ofReal (klFun (((c • μ₀).rnDeriv ν₀ x).toReal)) ∂ν₀ :=
      klDiv_eq_lintegral_klFun_of_ac hac
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν₀ := lintegral_mono_ae hae_bound
    _ = ENNReal.ofReal (∫ x, g x ∂ν₀) := by
      refine (ofReal_integral_eq_lintegral_ofReal hg_int ?_).symm
      filter_upwards [hrn_le] with x hx_le
      change 0 ≤ g x
      have hr0 : 0 ≤ r x := ENNReal.toReal_nonneg
      have hr1 : r x ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx_le
      have h0 : 0 ≤ klFun (p⁻¹ * r x) := klFun_nonneg (mul_nonneg (inv_nonneg.mpr hp_pos.le) hr0)
      rw [klFun_apply] at h0
      rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
      · simp [g, ← hr_eq]
      · rw [Real.log_mul (inv_pos.mpr hp_pos).ne' hr_pos.ne', Real.log_inv] at h0
        have hmul : p⁻¹ * r x * Real.log (r x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos hr_pos.le hr1)
        have hgx : g x = p⁻¹ * r x * (-Real.log p) + 1 - p⁻¹ * r x := by simp only [g]; ring
        linarith
    _ = ENNReal.ofReal (-Real.log p) := by
      congr 1
      simp only [g]
      rw [integral_add (hr_int.const_mul _) (integrable_const 1), integral_const_mul,
        hr_integral, integral_const, probReal_univ, smul_eq_mul, mul_one]
      field_simp [hp_pos.ne']
      ring

private lemma shannon_entropy_fin_le_log {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ)
    (hp_nn : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin M, p m = 1) :
    ∑ m : Fin M, p m * (-Real.log (p m)) ≤ Real.log M := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hterm : ∀ m : Fin M, p m * (-Real.log (p m)) - p m * Real.log M ≤ 1 / (M : ℝ) - p m := by
    intro m
    rcases eq_or_lt_of_le (hp_nn m) with hm0 | hm_pos
    · rw [← hm0]
      simp only [zero_mul, sub_zero]
      positivity
    · have hln := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hM_pos hm_pos))
      have hmul := mul_le_mul_of_nonneg_left hln hm_pos.le
      rw [one_div, mul_inv, Real.log_mul (inv_ne_zero hM_pos.ne') (inv_ne_zero hm_pos.ne'),
        Real.log_inv, Real.log_inv] at hmul
      have hcalc : p m * ((M : ℝ)⁻¹ * (p m)⁻¹ - 1) = 1 / (M : ℝ) - p m := by
        field_simp [hM_pos.ne', hm_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hterm m
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h1 : (M : ℝ) * (1 / (M : ℝ)) = 1 := by field_simp [hM_pos.ne']
  linarith

private lemma gaussianReal_zero_one_singleton (y : ℝ) : (gaussianReal 0 1) {y} = 0 :=
  ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton

private lemma coord_klDiv_fiber_lower_bound {s : ℝ} (hs0 : 0 < s)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ gaussianReal 0 1) (hfin : klDiv μ (gaussianReal 0 1) ≠ ∞)
    (hmem : MemLp id 2 μ) (y : ℝ) :
    2⁻¹ * Real.log (1 / s) - (∫ x, (x - y) ^ 2 ∂μ) / (2 * s) + (∫ x, x ^ 2 ∂μ) / 2 ≤
      (klDiv μ (gaussianReal 0 1)).toReal := by
  set G₀ : Measure ℝ := gaussianReal 0 1
  set v : ℝ≥0 := s.toNNReal
  have hv_ne : v ≠ 0 := by
    intro hv0
    have : (v : ℝ) = 0 := by rw [hv0]; rfl
    rw [Real.coe_toNNReal s hs0.le] at this
    linarith
  have hv_coe : (v : ℝ) = s := Real.coe_toNNReal s hs0.le
  set G_y : Measure ℝ := gaussianReal y v
  have hac_G' : G₀ ≪ G_y := gaussianReal_absolutelyContinuous_gaussianReal 0 y one_ne_zero hv_ne
  have hac_μy : μ ≪ G_y := hac.trans hac_G'
  have hadd : llr μ G_y + llr G_y G₀ =ᵐ[μ] llr μ G₀ := TauCeti.llr_add_llr hac_μy hac
  set q : ℝ → ℝ := fun x ↦ 2⁻¹ * Real.log (1 / s) - (x - y) ^ 2 / (2 * s) + x ^ 2 / 2
  have hllr_Gy : llr G_y G₀ =ᵐ[μ] q := by
    filter_upwards [hac_μy.ae_le (llr_gaussianReal_ae y 0 hv_ne one_ne_zero)] with x hx
    rw [hx]
    simp [q, hv_coe]
  have hsub_int : Integrable (fun x ↦ (x - y) ^ 2) μ := integrable_sub_sq_of_memLp_two hmem y
  have hsq_int : Integrable (fun x ↦ x ^ 2) μ := by
    simpa using integrable_sub_sq_of_memLp_two hmem 0
  have hq1_int : Integrable (fun x ↦ 2⁻¹ * Real.log (1 / s) - (x - y) ^ 2 / (2 * s)) μ :=
    (integrable_const _).sub (hsub_int.div_const (2 * s))
  have hq2_int : Integrable (fun x ↦ x ^ 2 / 2) μ := hsq_int.div_const 2
  have hq_int : Integrable q μ := hq1_int.add hq2_int
  have hllr_int : Integrable (llr μ G₀) μ := (klDiv_ne_top_iff.mp hfin).2
  have hdiff_ae : llr μ G_y =ᵐ[μ] fun x ↦ llr μ G₀ x - q x := by
    filter_upwards [hadd, hllr_Gy] with x hx1 hx2
    have h1 : llr μ G_y x + llr G_y G₀ x = llr μ G₀ x := hx1
    linarith [hx2]
  have hllr_y_int : Integrable (llr μ G_y) μ :=
    (integrable_congr hdiff_ae).mpr (hllr_int.sub hq_int)
  have hnonneg : 0 ≤ ∫ x, llr μ G_y x ∂μ := by
    have h := toReal_klDiv_of_measure_eq hac_μy (by simp)
    linarith [ENNReal.toReal_nonneg (a := klDiv μ G_y)]
  have hint_eq : ∫ x, llr μ G₀ x ∂μ = ∫ x, llr μ G_y x ∂μ + ∫ x, q x ∂μ := by
    have heq : llr μ G₀ =ᵐ[μ] fun x ↦ llr μ G_y x + q x := by
      filter_upwards [hdiff_ae] with x hx
      linarith
    rw [integral_congr_ae heq, integral_add hllr_y_int hq_int]
  have hq_val : ∫ x, q x ∂μ =
      2⁻¹ * Real.log (1 / s) - (∫ x, (x - y) ^ 2 ∂μ) / (2 * s) + (∫ x, x ^ 2 ∂μ) / 2 := by
    change ∫ x, (2⁻¹ * Real.log (1 / s) - (x - y) ^ 2 / (2 * s)) + x ^ 2 / 2 ∂μ = _
    rw [integral_add hq1_int hq2_int,
      integral_sub (integrable_const _) (hsub_int.div_const (2 * s)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, integral_div]
  rw [toReal_klDiv_of_measure_eq hac (by simp), hint_eq, hq_val]
  linarith

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_mem : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
      clear ha ha_int ih hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp only [Finset.sum_insert hb]
        exact (hs_mem b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hs_mem i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [integral_add ha_int hs_int, ih hs_mem]

/-- **Proposition 2.1 (Lower Bound)**: for any
positive semidefinite matrix $\Sigma_X \in \mathbb{S}_+^n$, any rate $R$ with $M \le 2^{n R}$
($n, M \ge 1$), and any $(n, M)$ oracle quantizer $Q$,
$\mathbb{E}_{W \sim \mathcal{N}(0, I_n)}[d_{\Sigma_X}(W, Q.\mathrm{reconstruct}(W))] \ge
n \mathbf{D}_{\mathrm{wf}}(R, \Sigma_X)$. -/
theorem oracleQuantizer_distortion_ge_wfDistortion {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {R : ℝ} (hMR : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R))
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef)
    (Q : OracleQuantizer n M) :
    (n : ℝ) * wfDistortion R SigmaX ≤
      ∫ w, quadDistortion SigmaX w (Q.reconstruct w)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set P₀ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  set ν₀ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam : Fin n → ℝ := symmSpectrum SigmaX
  have hlam : ∀ i, 0 ≤ lam i := symmSpectrum_nonneg hSigma
  set W' : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun w ↦ Uᵀ *ᵥ w.ofLp
  have hW'_meas : Measurable W' := by
    let e := orthogonalLinearIsometryEquiv (transpose_mem_orthogonalGroup hU)
    exact (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable.comp e.continuous.measurable
  have hW'_map : P₀.map W' = ν₀ := map_orthTranspose_stdGaussian hU
  set dec' : Fin M → (Fin n → ℝ) := fun m ↦ Uᵀ *ᵥ (Q.dec m).ofLp
  set Wh' : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun w ↦ dec' (Q.enc w)
  have hWh'_meas : Measurable Wh' := (measurable_of_countable dec').comp Q.measurable_enc
  have hW'_eval_map : ∀ i : Fin n, P₀.map (fun w ↦ W' w i) = gaussianReal 0 1 := by
    intro i
    have hcomp : (fun w ↦ W' w i) = Function.eval i ∘ W' := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hW'_meas, hW'_map]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq
  have hW'_memLp : ∀ i : Fin n, MemLp (fun w ↦ W' w i) 2 P₀ := by
    intro i
    have hG : MemLp (id : ℝ → ℝ) 2 (P₀.map (fun w ↦ W' w i)) := by
      rw [hW'_eval_map i]
      exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aemeasurable_id.aestronglyMeasurable
      ((measurable_pi_apply i).comp hW'_meas).aemeasurable).mp hG
  have hWh'_memLp : ∀ i : Fin n, MemLp (fun w ↦ Wh' w i) 2 P₀ := by
    intro i
    classical
    set B : ℝ := Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun m ↦ |dec' m i|)
    refine MemLp.of_bound ((measurable_pi_apply i).comp hWh'_meas).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun w ↦ ?_)
    simpa [Real.norm_eq_abs, Wh'] using
      Finset.le_sup' (fun m : Fin M ↦ |dec' m i|) (Finset.mem_univ (Q.enc w))
  have hdiff_int : ∀ i : Fin n, Integrable (fun w ↦ (W' w i - Wh' w i) ^ 2) P₀ := fun i ↦
    ((hW'_memLp i).sub (hWh'_memLp i)).integrable_sq
  have hsq_int : ∀ i : Fin n, Integrable (fun w ↦ (W' w i) ^ 2) P₀ := fun i ↦
    (hW'_memLp i).integrable_sq
  set D : Fin n → ℝ := fun i ↦ ∫ w, (W' w i - Wh' w i) ^ 2 ∂P₀
  have hD_pos : ∀ i : Fin n, 0 < D i := by
    intro i
    have hnn : 0 ≤ D i := integral_nonneg fun _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hae0 : (fun w ↦ (W' w i - Wh' w i) ^ 2) =ᵐ[P₀] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hdiff_int i)).mp h0.symm
      classical
      set S : Finset ℝ := Finset.univ.image (fun m : Fin M ↦ dec' m i)
      have hW'_i_meas : Measurable (fun w ↦ W' w i) := (measurable_pi_apply i).comp hW'_meas
      have hmem_ae : ∀ᵐ w ∂P₀, W' w i ∈ (S : Set ℝ) := by
        filter_upwards [hae0] with w hw
        have heq : W' w i = dec' (Q.enc w) i := sub_eq_zero.mp (sq_eq_zero_iff.mp hw)
        rw [heq]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hprob1 : (gaussianReal 0 1) (S : Set ℝ) = 1 := by
        rw [← hW'_eval_map i, Measure.map_apply hW'_i_meas S.measurableSet,
          ← prob_compl_eq_zero_iff (S.measurableSet.preimage hW'_i_meas)]
        exact ae_iff.mp hmem_ae
      have hS_eq : (S : Set ℝ) = ⋃ y ∈ (S : Set ℝ), {y} := by ext x; simp
      have hprob0 : (gaussianReal 0 1) (S : Set ℝ) = 0 := by
        rw [hS_eq]
        exact (MeasureTheory.measure_biUnion_null_iff S.countable_toSet).mpr fun y _ ↦
          gaussianReal_zero_one_singleton y
      exact zero_ne_one (hprob0.symm.trans hprob1)
    · exact hpos
  have hdist_eq : ∫ w, quadDistortion SigmaX w (Q.reconstruct w) ∂P₀ =
      ∑ i : Fin n, lam i * D i := by
    have hpt : ∀ w, quadDistortion SigmaX w (Q.reconstruct w) =
        ∑ i : Fin n, lam i * (W' w i - Wh' w i) ^ 2 := fun w ↦ by
      rw [hSigma_eq, quadDistortion_orthogonal_diagonal, OracleQuantizer.reconstruct_apply]
    simp_rw [hpt]
    rw [integral_sum_finset Finset.univ fun i _ ↦ (hdiff_int i).const_mul (lam i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (lam i) _
  set A : Fin M → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦ Q.enc ⁻¹' {m}
  have hA_meas : ∀ m : Fin M, MeasurableSet (A m) :=
    fun m ↦ Q.measurable_enc (measurableSet_singleton m)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ (hw1 : Q.enc _ = _) (hw2 : Q.enc _ = _) ↦
      hne (hw1.symm.trans hw2)
  have hA_union : (⋃ m : Fin M, A m) = Set.univ := Set.ext fun _ ↦ by simp [A]
  set p : Fin M → ℝ := fun m ↦ P₀.real (A m)
  have hp_nn : ∀ m, 0 ≤ p m := fun _ ↦ measureReal_nonneg
  have hp_sum : ∑ m : Fin M, p m = 1 := by
    have hbi : (⋃ m ∈ (Finset.univ : Finset (Fin M)), A m) = Set.univ := by simpa using hA_union
    have huniv : P₀.real (⋃ m ∈ (Finset.univ : Finset (Fin M)), A m) = 1 := by
      rw [hbi, probReal_univ]
    rw [← huniv, measureReal_def,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ hA_disj hne) (fun m _ ↦ hA_meas m),
      ENNReal.toReal_sum fun m _ ↦ measure_ne_top P₀ (A m)]
    rfl
  set posFibers : Finset (Fin M) := Finset.univ.filter (fun m ↦ 0 < p m)
  set μ : Fin M → Measure (Fin n → ℝ) := fun m ↦
    (p m)⁻¹.toNNReal • ((P₀.restrict (A m)).map W')
  have hμ_prob : ∀ m ∈ posFibers, IsProbabilityMeasure (μ m) := by
    intro m hm
    have hm_pos : 0 < p m := (Finset.mem_filter.mp hm).2
    constructor
    simp only [μ, smul_apply, Measure.map_apply hW'_meas MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, ENNReal.smul_def, smul_eq_mul]
    change ENNReal.ofReal (p m)⁻¹ * P₀ (A m) = 1
    rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ (A m)), ← measureReal_def,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), inv_mul_cancel₀ hm_pos.ne',
      ENNReal.ofReal_one]
  have hμ_kl_le : ∀ m ∈ posFibers, klDiv (μ m) ν₀ ≤ ENNReal.ofReal (-Real.log (p m)) := by
    intro m hm
    have hm_pos : 0 < p m := (Finset.mem_filter.mp hm).2
    have hle : (P₀.restrict (A m)).map W' ≤ ν₀ := by
      rw [← hW'_map]
      exact Measure.map_mono Measure.restrict_le_self hW'_meas
    have hp_eq : p m = ((P₀.restrict (A m)).map W').real Set.univ := by
      simp [p, measureReal_def, Measure.map_apply hW'_meas MeasurableSet.univ]
    exact klDiv_inv_smul_le_ofReal_neg_log hle hp_eq hm_pos
  have hsum_joint_le : ∑ m ∈ posFibers, p m * (klDiv (μ m) ν₀).toReal ≤ Real.log M := by
    calc
      ∑ m ∈ posFibers, p m * (klDiv (μ m) ν₀).toReal
        ≤ ∑ m ∈ posFibers, p m * (-Real.log (p m)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_pos : 0 < p m := (Finset.mem_filter.mp hm).2
          have hle1 : p m ≤ 1 := by
            rw [← hp_sum]
            exact Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_univ m)
          have hlog_nn : 0 ≤ -Real.log (p m) := neg_nonneg.mpr (Real.log_nonpos hm_pos.le hle1)
          have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμ_kl_le m hm)
          rw [ENNReal.toReal_ofReal hlog_nn] at htr
          exact mul_le_mul_of_nonneg_left htr hm_pos.le
      _ = ∑ m : Fin M, p m * (-Real.log (p m)) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm_not ↦ ?_
          have hm0 : p m = 0 :=
            le_antisymm (not_lt.mp (by simpa [posFibers] using hm_not)) (hp_nn m)
          simp [hm0]
      _ ≤ Real.log M := shannon_entropy_fin_le_log hM p hp_nn hp_sum
  have hcoord_sum_le :
      ∑ i : Fin n, ∑ m ∈ posFibers, p m *
        (klDiv ((μ m).map (Function.eval i)) (gaussianReal 0 1)).toReal ≤
        ∑ m ∈ posFibers, p m * (klDiv (μ m) ν₀).toReal := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_pos : 0 < p m := (Finset.mem_filter.mp hm).2
    let _ : IsProbabilityMeasure (μ m) := hμ_prob m hm
    have hfin_m : klDiv (μ m) ν₀ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hμ_kl_le m hm)
    have hle_enn := sum_klDiv_eval_le_klDiv_pi (μ m) (fun _ : Fin n ↦ gaussianReal 0 1)
    have hfin_sum : ∑ i : Fin n, klDiv ((μ m).map (Function.eval i)) (gaussianReal 0 1) ≠ ∞ :=
      ne_top_of_le_ne_top hfin_m hle_enn
    have htr := ENNReal.toReal_mono hfin_m hle_enn
    rw [ENNReal.toReal_sum fun i _ ↦
      ne_top_of_le_ne_top hfin_sum (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))]
        at htr
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left htr hm_pos.le
  have hcoord_lb : ∀ i : Fin n,
      2⁻¹ * max 0 (Real.log (1 / D i)) ≤
        ∑ m ∈ posFibers, p m *
          (klDiv ((μ m).map (Function.eval i)) (gaussianReal 0 1)).toReal := by
    intro i
    let ev : (Fin n → ℝ) → ℝ := Function.eval i
    have hev : Measurable ev := measurable_pi_apply i
    have hW'_i_meas : Measurable (fun w ↦ W' w i) := hev.comp hW'_meas
    have hmap_eval_m : ∀ m : Fin M,
        (μ m).map ev =
          ((p m)⁻¹.toNNReal : ℝ≥0∞) • ((P₀.restrict (A m)).map (fun w ↦ W' w i)) := by
      intro m
      ext s hs
      rw [Measure.map_apply hev hs, smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
        Measure.map_apply hW'_meas (hs.preimage hev), Measure.map_apply hW'_i_meas hs]
      rfl
    by_cases hDi1 : 1 ≤ D i
    · have hle0 : Real.log (1 / D i) ≤ 0 :=
        Real.log_nonpos (div_nonneg zero_le_one (hD_pos i).le)
          (div_le_one_of_le₀ hDi1 (hD_pos i).le)
      rw [max_eq_left hle0, mul_zero]
      exact Finset.sum_nonneg fun m hm ↦
        mul_nonneg (Finset.mem_filter.mp hm).2.le ENNReal.toReal_nonneg
    · push Not at hDi1
      have hlog_nn : 0 ≤ Real.log (1 / D i) :=
        Real.log_nonneg ((one_le_div (hD_pos i)).mpr hDi1.le)
      rw [max_eq_right hlog_nn]
      have hfiber_term : ∀ (m : Fin M) (g : ℝ → ℝ), Continuous g →
          (if m ∈ posFibers then p m * (∫ x, g x ∂((μ m).map ev)) else 0) =
            ∫ w in A m, g (W' w i) ∂P₀ := by
        intro m g hg
        by_cases hm : m ∈ posFibers
        · have hm_pos : 0 < p m := (Finset.mem_filter.mp hm).2
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hmap_eval_m m, integral_smul_measure,
            integral_map hW'_i_meas.aemeasurable hg.aestronglyMeasurable]
          simp only [ENNReal.coe_toReal, Real.coe_toNNReal _ (inv_nonneg.mpr hm_pos.le),
            smul_eq_mul]
          field_simp [hm_pos.ne']
        · have hm0 : p m = 0 :=
            le_antisymm (not_lt.mp (by simpa [posFibers] using hm)) (hp_nn m)
          have hnull : P₀ (A m) = 0 :=
            (ENNReal.toReal_eq_zero_iff (P₀ (A m))).mp hm0 |>.resolve_right (measure_ne_top P₀ _)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, Measure.restrict_eq_zero.mpr hnull,
            integral_zero_measure]
      have hsum_pos_eq : ∀ (F : Fin M → ℝ),
          ∑ m ∈ posFibers, F m = ∑ m : Fin M, (if m ∈ posFibers then F m else 0) := by
        intro F
        simp
      have hsum_A : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f P₀ →
          ∑ m : Fin M, (∫ w in A m, f w ∂P₀) = ∫ w, f w ∂P₀ := by
        intro f hf
        have hbi : (⋃ m ∈ (Finset.univ : Finset (Fin M)), A m) = Set.univ := by
          simpa using hA_union
        rw [← integral_biUnion_finset Finset.univ (fun m _ ↦ hA_meas m)
          (fun _ _ _ _ hne ↦ hA_disj hne) (fun _ _ ↦ hf.integrableOn), hbi, Measure.restrict_univ]
      have hsum_p : ∑ m ∈ posFibers, p m = 1 := by
        rw [← hp_sum]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
        exact le_antisymm (not_lt.mp (by simpa [posFibers] using hm)) (hp_nn m)
      have hsum_sq :
          ∑ m ∈ posFibers, p m * (∫ x, x ^ 2 ∂((μ m).map ev)) = 1 := by
        rw [hsum_pos_eq]
        simp_rw [hfiber_term _ (fun x : ℝ ↦ x ^ 2) (continuous_pow 2)]
        rw [hsum_A _ (hsq_int i)]
        have h1 : ∫ w, (W' w i) ^ 2 ∂P₀ = ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
          rw [← hW'_eval_map i,
            integral_map hW'_i_meas.aemeasurable (continuous_pow 2).aestronglyMeasurable]
        rw [h1, TauCeti.Probability.integral_sq_gaussianReal 0 1]
        norm_num
      have hsum_err :
          ∑ m ∈ posFibers, p m * (∫ x, (x - dec' m i) ^ 2 ∂((μ m).map ev)) = D i := by
        rw [hsum_pos_eq]
        have hcongr : ∀ m : Fin M,
            (if m ∈ posFibers then
              p m * (∫ x, (x - dec' m i) ^ 2 ∂((μ m).map ev)) else 0) =
              ∫ w in A m, (W' w i - Wh' w i) ^ 2 ∂P₀ := by
          intro m
          rw [hfiber_term m (fun x : ℝ ↦ (x - dec' m i) ^ 2)
            ((continuous_id.sub continuous_const).pow 2)]
          refine setIntegral_congr_fun (hA_meas m) fun w hw ↦ ?_
          have hm_eq : Q.enc w = m := hw
          simp [Wh', hm_eq]
        simp_rw [hcongr]
        exact hsum_A _ (hdiff_int i)
      have hpt_m : ∀ m ∈ posFibers,
          p m * (2⁻¹ * Real.log (1 / D i) -
            (∫ x, (x - dec' m i) ^ 2 ∂((μ m).map ev)) / (2 * D i) +
            (∫ x, x ^ 2 ∂((μ m).map ev)) / 2) ≤
            p m * (klDiv ((μ m).map ev) (gaussianReal 0 1)).toReal := by
        intro m hm
        have hm_pos : 0 < p m := (Finset.mem_filter.mp hm).2
        let _ : IsProbabilityMeasure (μ m) := hμ_prob m hm
        let _ : IsProbabilityMeasure ((μ m).map ev) :=
          ⟨by rw [Measure.map_apply hev MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
        have hdom : (μ m).map ev ≤
            ((p m)⁻¹.toNNReal : ℝ≥0∞) • gaussianReal 0 1 := by
          have h1 : (P₀.restrict (A m)).map (fun w ↦ W' w i) ≤ gaussianReal 0 1 := by
            rw [← hW'_eval_map i]
            exact Measure.map_mono Measure.restrict_le_self hW'_i_meas
          rw [hmap_eval_m m]
          intro s
          exact mul_le_mul_right (h1 s) _
        have hac_mi : (μ m).map ev ≪ gaussianReal 0 1 :=
          fun s hs ↦ nonpos_iff_eq_zero.mp ((hdom s).trans_eq (by simp [hs]))
        have hfin_m : klDiv (μ m) ν₀ ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hμ_kl_le m hm)
        have hle_eval :=
          (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans
            (sum_klDiv_eval_le_klDiv_pi (μ m) (fun _ : Fin n ↦ gaussianReal 0 1))
        have hfin_mi : klDiv ((μ m).map ev) (gaussianReal 0 1) ≠ ∞ :=
          ne_top_of_le_ne_top hfin_m hle_eval
        have hmem_G : MemLp (id : ℝ → ℝ) 2
            (((p m)⁻¹.toNNReal : ℝ≥0∞) • gaussianReal 0 1) :=
          (memLp_id_gaussianReal 2).smul_measure ENNReal.coe_ne_top
        have hmem_mi : MemLp (id : ℝ → ℝ) 2 ((μ m).map ev) :=
          hmem_G.mono_measure hdom
        exact mul_le_mul_of_nonneg_left
          (coord_klDiv_fiber_lower_bound (hD_pos i) hac_mi hfin_mi hmem_mi (dec' m i)) hm_pos.le
      have hsum_lb := Finset.sum_le_sum hpt_m
      have hlhs :
          ∑ m ∈ posFibers, p m * (2⁻¹ * Real.log (1 / D i) -
            (∫ x, (x - dec' m i) ^ 2 ∂((μ m).map ev)) / (2 * D i) +
            (∫ x, x ^ 2 ∂((μ m).map ev)) / 2) =
            2⁻¹ * Real.log (1 / D i) := by
        have hexp : ∀ m : Fin M,
            p m * (2⁻¹ * Real.log (1 / D i) -
              (∫ x, (x - dec' m i) ^ 2 ∂((μ m).map ev)) / (2 * D i) +
              (∫ x, x ^ 2 ∂((μ m).map ev)) / 2) =
            p m * (2⁻¹ * Real.log (1 / D i)) -
              (p m * ∫ x, (x - dec' m i) ^ 2 ∂((μ m).map ev)) / (2 * D i) +
              (p m * ∫ x, x ^ 2 ∂((μ m).map ev)) / 2 := fun _ ↦ by ring
        simp_rw [hexp]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_div, ← Finset.sum_div, hsum_p, hsum_err, hsum_sq]
        have hDi_ne : D i ≠ 0 := (hD_pos i).ne'
        field_simp [hDi_ne]
        ring
      linarith
  have hsum_log_le :
      ∑ i : Fin n, 2⁻¹ * max 0 (Real.log (1 / D i)) ≤ (n : ℝ) * R * Real.log 2 := by
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
    have hlogM_le : Real.log M ≤ (n : ℝ) * R * Real.log 2 := by
      calc
        Real.log M ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * R)) := Real.log_le_log hM_pos hMR
        _ = (n : ℝ) * R * Real.log 2 := Real.log_rpow (by norm_num : (0 : ℝ) < 2) ((n : ℝ) * R)
    exact (Finset.sum_le_sum fun i _ ↦ hcoord_lb i).trans (hcoord_sum_le.trans
      (hsum_joint_le.trans hlogM_le))
  have hRate_le : (1 / (2 * (n : ℝ))) * ∑ i : Fin n, max 0 (Real.logb 2 (1 / D i)) ≤ R := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hconv : ∀ i : Fin n,
        max (0 : ℝ) (Real.logb 2 (1 / D i)) =
          max (0 : ℝ) (Real.log (1 / D i)) / Real.log 2 := by
      intro i
      rw [Real.logb]
      by_cases h0 : 0 ≤ Real.log (1 / D i)
      · rw [max_eq_right h0, max_eq_right (div_nonneg h0 hlog2.le)]
      · push Not at h0
        rw [max_eq_left h0.le, max_eq_left (div_nonpos_of_nonpos_of_nonneg h0.le hlog2.le),
          zero_div]
    simp_rw [hconv, ← Finset.sum_div]
    rw [← Finset.mul_sum] at hsum_log_le
    have hprod_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos hn_pos hlog2
    rw [show (1 / (2 * (n : ℝ))) * ((∑ i : Fin n, max 0 (Real.log (1 / D i))) / Real.log 2) =
        (2⁻¹ * ∑ i : Fin n, max 0 (Real.log (1 / D i))) / ((n : ℝ) * Real.log 2) by ring]
    rw [div_le_iff₀ hprod_pos]
    linarith
  have hwf := wfDistortionVec_le_avg_weighted hn hlam hD_pos hRate_le
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hdist_eq, wfDistortion_def]
  have hmul := mul_le_mul_of_nonneg_left hwf hn_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul

/-- Exact-rate specialization of `oracleQuantizer_distortion_ge_wfDistortion` at
$R = \frac{1}{n}\log_2 M$. -/
theorem oracleQuantizer_distortion_ge_wfDistortion_exactRate {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef)
    (Q : OracleQuantizer n M) :
    (n : ℝ) * wfDistortion (Real.logb 2 M / n) SigmaX ≤
      ∫ w, quadDistortion SigmaX w (Q.reconstruct w)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine oracleQuantizer_distortion_ge_wfDistortion hn hM ?_ hSigma Q
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [mul_div_cancel₀ _ hn_ne, Real.rpow_logb (by norm_num) (by norm_num) hM_pos]

/-! ### Appendix G: Colored-$X$ Linear MMSE Additive Rate-Distortion -/

/-- Linear MMSE filter matrix $F = \Sigma_X (\Sigma_X + T^{-1} I_n)^{-1}$ estimating
$X \sim \mathcal{N}(0, \Sigma_X)$ from $X + Z$ with independent
$Z \sim \mathcal{N}(0, T^{-1} I_n)$ (`proofs.tex`, Appendix G). -/
noncomputable def mmseFilterMatrix {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  SigmaX * (SigmaX + T⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹

theorem mmseFilterMatrix_def {n : ℕ} :
    mmseFilterMatrix (n := n) =
      fun SigmaX T ↦ SigmaX * (SigmaX + T⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
  rfl

@[simp]
theorem mmseFilterMatrix_apply {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    mmseFilterMatrix SigmaX T = SigmaX * (SigmaX + T⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
  rfl

private lemma orth_mul_self_left {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Uᵀ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hU

private lemma orth_mul_self_right {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : U * Uᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hU

private lemma orth_conj_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (d₁ d₂ : Fin n → ℝ) :
    (U * Matrix.diagonal d₁ * Uᵀ) * (U * Matrix.diagonal d₂ * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Uᵀ := by
  have h1 : (U * Matrix.diagonal d₁ * Uᵀ) * (U * Matrix.diagonal d₂ * Uᵀ) =
      U * (Matrix.diagonal d₁ * (Uᵀ * U) * Matrix.diagonal d₂) * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [h1, orth_mul_self_left hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

private lemma orth_conj_const {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (c : ℝ) :
    U * Matrix.diagonal (fun _ : Fin n ↦ c) * Uᵀ = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hd : Matrix.diagonal (fun _ : Fin n ↦ c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, orth_mul_self_right hU]

private lemma orth_conj_add_smul_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (d : Fin n → ℝ) (c : ℝ) :
    U * Matrix.diagonal d * Uᵀ + c • (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun i ↦ d i + c) * Uᵀ := by
  have hd : Matrix.diagonal d + Matrix.diagonal (fun _ ↦ c) =
      Matrix.diagonal (fun i ↦ d i + c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [← orth_conj_const hU c, ← Matrix.add_mul, ← Matrix.mul_add, hd]

/-- Orthogonal eigendecomposition formula for the MMSE filter matrix (`proofs.tex`, line 179):
if $\Sigma_X = U \mathrm{diag}(\lambda) U^\top$ with $\lambda_i \ge 0$ and $T > 0$, then
$F = U \mathrm{diag}(\lambda_i T / (1 + \lambda_i T)) U^\top$. -/
theorem mmseFilterMatrix_orthogonal_diagonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {T : ℝ} (hT : 0 < T) :
    mmseFilterMatrix (U * Matrix.diagonal lam * Uᵀ) T =
      U * Matrix.diagonal (fun i ↦ lam i * T / (1 + lam i * T)) * Uᵀ := by
  set r : Fin n → ℝ := fun i ↦ lam i + T⁻¹
  have hr_ne : ∀ i : Fin n, r i ≠ 0 :=
    fun i ↦ (add_pos_of_nonneg_of_pos (hlam i) (inv_pos.mpr hT)).ne'
  have hinv : (U * Matrix.diagonal r * Uᵀ)⁻¹ = U * Matrix.diagonal (fun i ↦ (r i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [orth_conj_mul hU, show (fun i ↦ r i * (r i)⁻¹) = fun _ ↦ (1 : ℝ) from
      funext fun i ↦ mul_inv_cancel₀ (hr_ne i), orth_conj_const hU 1, one_smul]
  rw [mmseFilterMatrix_apply, orth_conj_add_smul_one hU lam T⁻¹, hinv, orth_conj_mul hU]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, r]
    have hli := hlam i
    have hden : 1 + lam i * T ≠ 0 := (by nlinarith : 0 < 1 + lam i * T).ne'
    have hri : lam i + T⁻¹ ≠ 0 := hr_ne i
    field_simp [hT.ne', hri, hden]
    ring
  · simp [hij]

/-- When $\Sigma_X$ is positive definite and $T > 0$, `mmseFilterMatrix SigmaX T` is invertible
(`proofs.tex`, line 185). -/
theorem isUnit_mmseFilterMatrix {n : ℕ} {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosDef) {T : ℝ} (hT : 0 < T) :
    IsUnit (mmseFilterMatrix SigmaX T) := by
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam : Fin n → ℝ := symmSpectrum SigmaX
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ by
    change 0 < symmSpectrum SigmaX i
    rw [symmSpectrum_of_isHermitian hSigma.isHermitian]
    exact hSigma.eigenvalues_pos i
  set d : Fin n → ℝ := fun i ↦ lam i * T / (1 + lam i * T)
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i ↦
    (div_pos (mul_pos (hlam_pos i) hT) (by have := hlam_pos i; nlinarith)).ne'
  have hF : mmseFilterMatrix SigmaX T = U * Matrix.diagonal d * Uᵀ := by
    rw [hSigma_eq]
    exact mmseFilterMatrix_orthogonal_diagonal hU (fun i ↦ (hlam_pos i).le) hT
  refine isUnit_iff_exists.mpr ⟨U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ, ?_, ?_⟩
  · rw [hF, orth_conj_mul hU, show (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) from
      funext fun i ↦ mul_inv_cancel₀ (hd_ne i), orth_conj_const hU 1, one_smul]
  · rw [hF, orth_conj_mul hU, show (fun i ↦ (d i)⁻¹ * d i) = fun _ ↦ (1 : ℝ) from
      funext fun i ↦ inv_mul_cancel₀ (hd_ne i), orth_conj_const hU 1, one_smul]

private lemma map_toEuclideanLin_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (A : Matrix κ ι ℝ) :
    (multivariateGaussian 0 S).map (Matrix.toEuclideanLin A) =
      multivariateGaussian 0 (A * S * Aᵀ) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hcoe : (Matrix.toEuclideanLin A : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) = L := rfl
  rw [hcoe]
  let _ : IsGaussian ((multivariateGaussian 0 S).map L) := ProbabilityTheory.isGaussian_map L
  have hASA : (A * S * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  apply ProbabilityTheory.IsGaussian.ext
  · rw [integral_map L.continuous.aemeasurable aemeasurable_id.aestronglyMeasurable]
    simp only [id_eq, integral_id_multivariateGaussian]
    have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) (multivariateGaussian 0 S) :=
      IsGaussian.memLp_two_id.integrable one_le_two
    rw [L.integral_comp_comm hint, integral_id_multivariateGaussian, map_zero]
  · ext u v
    rw [ProbabilityTheory.covarianceBilin_map IsGaussian.memLp_two_id L u v,
      ProbabilityTheory.covarianceBilin_multivariateGaussian hS,
      ProbabilityTheory.covarianceBilin_multivariateGaussian hASA]
    have hadj : ∀ w : EuclideanSpace ℝ κ,
        (ContinuousLinearMap.adjoint L w).ofLp = Aᵀ *ᵥ w.ofLp := by
      intro w
      ext i
      have hspec : ⟪EuclideanSpace.single i (1 : ℝ), ContinuousLinearMap.adjoint L w⟫ =
          ⟪EuclideanSpace.single i (1 : ℝ), Matrix.toEuclideanLin Aᵀ w⟫ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
        simp only [L, LinearMap.coe_toContinuousLinearMap',
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        change dotProduct w.ofLp (A *ᵥ (EuclideanSpace.single i 1).ofLp) =
          dotProduct (Aᵀ *ᵥ w.ofLp) (EuclideanSpace.single i 1).ofLp
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simpa [EuclideanSpace.inner_single_left] using hspec
    rw [hadj u, hadj v, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec u.ofLp A, ← Matrix.mulVec_transpose]

private lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext (i | i) (j | j)
    · simpa [Matrix.fromBlocks] using congr_fun (congr_fun hS₁.isHermitian i) j
    · simp
    · simp
    · simpa [Matrix.fromBlocks] using congr_fun (congr_fun hS₂.isHermitian i) j
  · simp only [star_trivial]
    have hcalc : dotProduct x ((Matrix.fromBlocks S₁ 0 0 S₂) *ᵥ x) =
        dotProduct (x ∘ Sum.inl) (S₁ *ᵥ (x ∘ Sum.inl)) +
          dotProduct (x ∘ Sum.inr) (S₂ *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hcalc]
    exact add_nonneg (hS₁.dotProduct_mulVec_nonneg _) (hS₂.dotProduct_mulVec_nonneg _)

private lemma prod_multivariateGaussian_eq_map_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂) =
      (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)) := by
  set B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks S₁ 0 0 S₂
  have hB : B.PosSemidef := posSemidef_fromBlocks_diag hS₁ hS₂
  set μB := multivariateGaussian 0 B
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)
  have he1 : Measurable (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (e x).1) :=
    measurable_fst.comp e.continuous.measurable
  have he2 : Measurable (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (e x).2) :=
    measurable_snd.comp e.continuous.measurable
  have hind : IndepFun (fun x ↦ (e x).1) (fun x ↦ (e x).2) μB :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hB).mpr (by ext; rfl)
  have hprod := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    he1.aemeasurable he2.aemeasurable).mp hind
  have hfst : μB.map (fun x ↦ (e x).1) = multivariateGaussian 0 S₁ := by
    let A₁ : Matrix ι (ι ⊕ κ) ℝ := Matrix.of fun i s ↦
      match s with | Sum.inl i' => if i = i' then 1 else 0 | Sum.inr _ => 0
    have hfun : (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (e x).1) = Matrix.toEuclideanLin A₁ := by
      ext x i; change x.ofLp (Sum.inl i) = (A₁ *ᵥ x.ofLp) i
      simp [A₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hmat : A₁ * B * A₁ᵀ = S₁ := by
      ext i j; simp [A₁, B, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hfun, map_toEuclideanLin_multivariateGaussian hB A₁, hmat]
  have hsnd : μB.map (fun x ↦ (e x).2) = multivariateGaussian 0 S₂ := by
    let A₂ : Matrix κ (ι ⊕ κ) ℝ := Matrix.of fun k s ↦
      match s with | Sum.inl _ => 0 | Sum.inr k' => if k = k' then 1 else 0
    have hfun : (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (e x).2) = Matrix.toEuclideanLin A₂ := by
      ext x k; change x.ofLp (Sum.inr k) = (A₂ *ᵥ x.ofLp) k
      simp [A₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hmat : A₂ * B * A₂ᵀ = S₂ := by
      ext i j; simp [A₂, B, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hfun, map_toEuclideanLin_multivariateGaussian hB A₂, hmat]
  have he : (fun x ↦ ((e x).1, (e x).2)) = (e : EuclideanSpace ℝ (ι ⊕ κ) → _) :=
    funext fun _ ↦ rfl
  rw [← hfst, ← hsnd, ← hprod, he]

private lemma map_sumEquivProd_symm_indep_gaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (multivariateGaussian 0 S₁) P)
    (hZ : HasLaw Z (multivariateGaussian 0 S₂) P) (hXZ : IndepFun X Z P) :
    P.map (fun ω ↦
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin n) (κ := Fin n)).symm (X ω, Z ω)) =
      multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin n) (κ := Fin n)
  have hXZ_map : P.map (fun ω ↦ (X ω, Z ω)) =
      (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hX.aemeasurable hZ.aemeasurable).mp hXZ, hX.map_eq, hZ.map_eq]
  have hcomp : (fun ω ↦ e.symm (X ω, Z ω)) = e.symm ∘ fun ω ↦ (X ω, Z ω) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable e.symm.continuous.measurable.aemeasurable
    (hX.aemeasurable.prodMk hZ.aemeasurable), hXZ_map,
    prod_multivariateGaussian_eq_map_fromBlocks hS₁ hS₂,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show (e.symm ∘ e : EuclideanSpace ℝ (Fin n ⊕ Fin n) → _) = id from
      funext fun u ↦ e.symm_apply_apply u, Measure.map_id]

/-- **Appendix G MMSE Distortion Identity (`\label{sec:colo_x}`, `proofs.tex` line 183)**:
for independent $X \sim \mathcal{N}(0, \Sigma_X)$ and $Z \sim \mathcal{N}(0, T^{-1} I_n)$
($\Sigma_X \succeq 0$, $T > 0$), the linear MMSE estimator
$\widehat{X} = F(X + Z)$ with $F = \Sigma_X (\Sigma_X + T^{-1} I_n)^{-1}$ achieves
$\frac{1}{n} \mathbb{E}[\|\widehat{X} - X\|_2^2] =
D_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), T)$. -/
theorem mmseFilter_distortion_eq_rcDistortionParam {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef) {T : ℝ} (hT : 0 < T)
    {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (multivariateGaussian 0 SigmaX) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (T⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hXZ : IndepFun X Z P) :
    (1 / (n : ℝ)) *
        ∫ ω, ‖Matrix.toEuclideanLin (mmseFilterMatrix SigmaX T) (X ω + Z ω) - X ω‖ ^ 2 ∂P =
      rcDistortionParam (symmSpectrum SigmaX) T := by
  set F := mmseFilterMatrix SigmaX T
  set S_Z : Matrix (Fin n) (Fin n) ℝ := T⁻¹ • 1
  have hSZ : S_Z.PosSemidef := Matrix.PosSemidef.one.smul (inv_nonneg.mpr hT.le)
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin n) (κ := Fin n)
  set B₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks SigmaX 0 0 S_Z
  have hB₀ : B₀.PosSemidef := posSemidef_fromBlocks_diag hSigma hSZ
  have hpair_map := map_sumEquivProd_symm_indep_gaussian hSigma hSZ hX hZ hXZ
  let A_err : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun i s ↦
    match s with | Sum.inl j => (F - 1) i j | Sum.inr j => F i j
  let L_err := (Matrix.toEuclideanLin A_err).toContinuousLinearMap
  have herr_fun : (fun ω ↦ Matrix.toEuclideanLin F (X ω + Z ω) - X ω) =
      L_err ∘ fun ω ↦ e.symm (X ω, Z ω) := by
    funext ω; ext i
    change (F *ᵥ ((X ω).ofLp + (Z ω).ofLp)) i - (X ω).ofLp i =
      (A_err *ᵥ (e.symm (X ω, Z ω)).ofLp) i
    have hinl : ∀ j, (e.symm (X ω, Z ω)).ofLp (Sum.inl j) = (X ω).ofLp j := fun _ ↦ rfl
    have hinr : ∀ j, (e.symm (X ω, Z ω)).ofLp (Sum.inr j) = (Z ω).ofLp j := fun _ ↦ rfl
    simp only [A_err, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      hinl, hinr, Pi.add_apply, Matrix.sub_apply, Matrix.one_apply]
    rw [← Finset.sum_add_distrib]
    have hsum1 : ∑ j : Fin n,
        ((F i j - if i = j then (1 : ℝ) else 0) * (X ω).ofLp j + F i j * (Z ω).ofLp j) =
        ∑ j : Fin n, F i j * ((X ω).ofLp j + (Z ω).ofLp j) -
          ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * (X ω).ofLp j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum1]; simp
  have hp_aem : AEMeasurable (fun ω ↦ e.symm (X ω, Z ω)) P :=
    e.symm.continuous.measurable.comp_aemeasurable (hX.aemeasurable.prodMk hZ.aemeasurable)
  have herr_map : P.map (fun ω ↦ Matrix.toEuclideanLin F (X ω + Z ω) - X ω) =
      multivariateGaussian 0 (A_err * B₀ * A_errᵀ) := by
    rw [herr_fun, ← AEMeasurable.map_map_of_aemeasurable L_err.continuous.measurable.aemeasurable
      hp_aem, hpair_map]
    exact map_toEuclideanLin_multivariateGaussian hB₀ A_err
  set S_err : Matrix (Fin n) (Fin n) ℝ := A_err * B₀ * A_errᵀ
  have hS_err_psd : S_err.PosSemidef := by
    simpa [S_err, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB₀.mul_mul_conjTranspose_same A_err
  have hS_err_eq : S_err = (F - 1) * SigmaX * (F - 1)ᵀ + F * S_Z * Fᵀ := by
    ext i j
    simp only [S_err, A_err, B₀, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have hint_norm : ∫ ω, ‖Matrix.toEuclideanLin F (X ω + Z ω) - X ω‖ ^ 2 ∂P = S_err.trace := by
    have herr_aem : AEMeasurable (fun ω ↦ Matrix.toEuclideanLin F (X ω + Z ω) - X ω) P := by
      rw [herr_fun]; exact L_err.continuous.measurable.comp_aemeasurable hp_aem
    have hcont_sq : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) :=
      continuous_norm.pow 2
    rw [← integral_map herr_aem hcont_sq.aestronglyMeasurable, herr_map,
      show (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) =
        fun y ↦ ⟪y - 0, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (y - 0)⟫ from
        funext fun _ ↦ by simp,
      integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id
        Matrix.isHermitian_one 0, TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_err_psd]
    simp
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam : Fin n → ℝ := symmSpectrum SigmaX
  have hlam : ∀ i, 0 ≤ lam i := symmSpectrum_nonneg hSigma
  set dF : Fin n → ℝ := fun i ↦ lam i * T / (1 + lam i * T)
  set dA : Fin n → ℝ := fun i ↦ dF i - 1
  have hF_orth : F = U * Matrix.diagonal dF * Uᵀ := by
    simpa [F, hSigma_eq, dF] using mmseFilterMatrix_orthogonal_diagonal hU hlam hT
  have hFm1_orth : F - 1 = U * Matrix.diagonal dA * Uᵀ := by
    have h1 := orth_conj_add_smul_one hU dF (-1)
    simpa [sub_eq_add_neg, dA, ← hF_orth] using h1
  have htr_orth : ∀ g : Fin n → ℝ, (U * Matrix.diagonal g * Uᵀ).trace = ∑ i : Fin n, g i :=
    fun g ↦ by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, orth_mul_self_left hU,
      Matrix.one_mul, Matrix.trace_diagonal]
  have hconj_symm : ∀ g : Fin n → ℝ,
      (U * Matrix.diagonal g * Uᵀ)ᵀ = U * Matrix.diagonal g * Uᵀ := fun g ↦ by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hterm1 : (F - 1) * SigmaX * (F - 1)ᵀ =
      U * Matrix.diagonal (fun i ↦ dA i * lam i * dA i) * Uᵀ := by
    rw [hFm1_orth, hSigma_eq, hconj_symm dA, orth_conj_mul hU, orth_conj_mul hU]
  have hterm2 : F * S_Z * Fᵀ =
      U * Matrix.diagonal (fun i ↦ dF i * T⁻¹ * dF i) * Uᵀ := by
    rw [hF_orth, show S_Z = U * Matrix.diagonal (fun _ ↦ T⁻¹) * Uᵀ from
      (orth_conj_const hU T⁻¹).symm, hconj_symm dF, orth_conj_mul hU, orth_conj_mul hU]
  rw [hint_norm, hS_err_eq, Matrix.trace_add, hterm1, hterm2, htr_orth, htr_orth,
    ← Finset.sum_add_distrib, rcDistortionParam_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hli := hlam i
  have hden : 1 + lam i * T ≠ 0 := (by nlinarith : 0 < 1 + lam i * T).ne'
  simp only [dA, dF]
  field_simp [hT.ne', hden]
  ring

private lemma klDiv_map_bijective {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → β} {g : β → α}
    (hf : Measurable f) (hg : Measurable g) (hgf : g ∘ f = id) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν hf) ?_
  have hμ : (μ.map f).map g = μ := by rw [Measure.map_map hg hf, hgf, Measure.map_id]
  have hν : (ν.map f).map g = ν := by rw [Measure.map_map hg hf, hgf, Measure.map_id]
  calc
    klDiv μ ν = klDiv ((μ.map f).map g) ((ν.map f).map g) := by rw [hμ, hν]
    _ ≤ klDiv (μ.map f) (ν.map f) := klDiv_map_le (μ.map f) (ν.map f) hg

/-- Invertibility of the MMSE filter preserves mutual information with $X$
(`proofs.tex`, line 187). -/
theorem mmseFilter_mutualInfoRV_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosDef) {T : ℝ} (hT : 0 < T)
    {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X (fun ω ↦ Matrix.toEuclideanLin (mmseFilterMatrix SigmaX T) (X ω + Z ω)) P =
      mutualInfoRV X (fun ω ↦ X ω + Z ω) P := by
  obtain ⟨G, _, hGF⟩ := isUnit_iff_exists.mp (isUnit_mmseFilterMatrix hSigma hT)
  set F := mmseFilterMatrix SigmaX T
  let LF := (Matrix.toEuclideanLin F).toContinuousLinearMap
  let LG := (Matrix.toEuclideanLin G).toContinuousLinearMap
  set Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ X ω + Z ω
  have hY_aem : AEMeasurable Y P := hX.add hZ
  have hle1 : mutualInfoRV (id ∘ X) (LF ∘ Y) P ≤ mutualInfoRV X Y P :=
    mutualInfoRV_comp_le hX hY_aem measurable_id LF.continuous.measurable
  have hinv_comp : (LG ∘ (LF ∘ Y)) = Y := by
    funext ω; ext i
    change (G *ᵥ (F *ᵥ (Y ω).ofLp)) i = (Y ω).ofLp i
    rw [Matrix.mulVec_mulVec, hGF, Matrix.one_mulVec]
  have hle2 : mutualInfoRV X Y P ≤ mutualInfoRV X (LF ∘ Y) P := by
    have h := mutualInfoRV_comp_le (f := id) (g := LG) hX
      (LF.continuous.measurable.comp_aemeasurable hY_aem)
      measurable_id LG.continuous.measurable
    rwa [show (id ∘ X) = X from rfl, hinv_comp] at h
  exact le_antisymm hle1 hle2

/-- **Appendix G Mutual Information Identity (`\label{sec:colo_x}`, `proofs.tex` line 187)**:
for positive definite $\Sigma_X \succ 0$, $T > 0$, $n \ge 1$, and independent
$X \sim \mathcal{N}(0, \Sigma_X)$, $Z \sim \mathcal{N}(0, T^{-1} I_n)$, both
$\frac{1}{n} I(X; F(X + Z))$ and $\frac{1}{n} I(X; X + Z)$ (in bits) equal
$R_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), T)$. -/
theorem mmseFilter_mutualInfo_eq_rcRateParam {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosDef) {T : ℝ} (hT : 0 < T)
    {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (multivariateGaussian 0 SigmaX) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (T⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hXZ : IndepFun X Z P) :
    (1 / (n : ℝ)) *
        (mutualInfoRV X
          (fun ω ↦ Matrix.toEuclideanLin (mmseFilterMatrix SigmaX T) (X ω + Z ω)) P).toReal /
        Real.log 2 =
      (1 / (n : ℝ)) * (mutualInfoRV X (fun ω ↦ X ω + Z ω) P).toReal / Real.log 2 ∧
    (1 / (n : ℝ)) * (mutualInfoRV X (fun ω ↦ X ω + Z ω) P).toReal / Real.log 2 =
      rcRateParam (symmSpectrum SigmaX) T := by
  refine ⟨by rw [mmseFilter_mutualInfoRV_eq hSigma hT hX.aemeasurable hZ.aemeasurable], ?_⟩
  set S_Z : Matrix (Fin n) (Fin n) ℝ := T⁻¹ • 1
  have hSZ_pd : S_Z.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hT)
  have hSY_pd : (SigmaX + S_Z).PosDef := hSigma.add hSZ_pd
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin n) (κ := Fin n)
  have hposDef_diag : ∀ {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}, M₁.PosDef → M₂.PosDef →
      (Matrix.fromBlocks M₁ 0 0 M₂).PosDef := by
    intro M₁ M₂ hM₁ hM₂
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_fromBlocks_diag hM₁.posSemidef hM₂.posSemidef).isHermitian, fun x hx ↦ ?_⟩
    simp only [star_trivial]
    have hcalc : dotProduct x ((Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ x) =
        dotProduct (x ∘ Sum.inl) (M₁ *ᵥ (x ∘ Sum.inl)) +
          dotProduct (x ∘ Sum.inr) (M₂ *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hcalc]
    have hne : (x ∘ Sum.inl) ≠ 0 ∨ (x ∘ Sum.inr) ≠ 0 := by
      by_contra! h0; apply hx; ext (i | i)
      · exact congr_fun h0.1 i
      · exact congr_fun h0.2 i
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp hM₁).2 h1)
        (hM₂.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (hM₁.posSemidef.dotProduct_mulVec_nonneg _)
        ((Matrix.posDef_iff_dotProduct_mulVec.mp hM₂).2 h2)
  set B₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks SigmaX 0 0 S_Z
  have hB₀_psd : B₀.PosSemidef := posSemidef_fromBlocks_diag hSigma.posSemidef hSZ_pd.posSemidef
  have hB₀_pd : B₀.PosDef := hposDef_diag hSigma hSZ_pd
  have hpair_map := map_sumEquivProd_symm_indep_gaussian hSigma.posSemidef hSZ_pd.posSemidef
    hX hZ hXZ
  have hp_aem : AEMeasurable (fun ω ↦ e.symm (X ω, Z ω)) P :=
    e.symm.continuous.measurable.comp_aemeasurable (hX.aemeasurable.prodMk hZ.aemeasurable)
  set A_sh : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 1 1
  set A_sh_inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 (-1) 1
  have hA_sh_inv : A_sh * A_sh_inv = 1 := by simp [A_sh, A_sh_inv, Matrix.fromBlocks_multiply]
  set B₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks SigmaX SigmaX SigmaX (SigmaX + S_Z)
  have hB₁_eq : A_sh * B₀ * A_shᵀ = B₁ := by
    simp [A_sh, B₀, B₁, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hB₁_pd : B₁.PosDef := by
    have hB₁_psd : (A_sh * B₀ * A_shᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hB₀_psd.mul_mul_conjTranspose_same A_sh
    rw [← hB₁_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hB₁_psd.isHermitian, fun x hx ↦ ?_⟩
    simp only [star_trivial]
    let y : Fin n ⊕ Fin n → ℝ := A_shᵀ *ᵥ x
    have hcalc : dotProduct x ((A_sh * B₀ * A_shᵀ) *ᵥ x) = dotProduct y (B₀ *ᵥ y) := by
      dsimp only [y]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec x A_sh, ← Matrix.mulVec_transpose]
    rw [hcalc]
    refine (Matrix.posDef_iff_dotProduct_mulVec.mp hB₀_pd).2 fun h0 ↦ hx ?_
    have hy0 : A_shᵀ *ᵥ x = 0 := h0
    have h1 : A_sh_invᵀ *ᵥ (A_shᵀ *ᵥ x) = 0 := by rw [hy0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hA_sh_inv,
      Matrix.transpose_one, Matrix.one_mulVec] at h1
    exact h1
  let L_sh := (Matrix.toEuclideanLin A_sh).toContinuousLinearMap
  have hjoint_fun : (fun ω ↦ e.symm (X ω, X ω + Z ω)) =
      L_sh ∘ fun ω ↦ e.symm (X ω, Z ω) := by
    funext ω
    have hinl : ∀ j, (e.symm (X ω, Z ω)).ofLp (Sum.inl j) = (X ω).ofLp j := fun _ ↦ rfl
    have hinr : ∀ j, (e.symm (X ω, Z ω)).ofLp (Sum.inr j) = (Z ω).ofLp j := fun _ ↦ rfl
    have h1 : ∀ j, (e.symm (X ω, X ω + Z ω)).ofLp (Sum.inl j) = (X ω).ofLp j := fun _ ↦ rfl
    have h2 : ∀ j, (e.symm (X ω, X ω + Z ω)).ofLp (Sum.inr j) = (X ω).ofLp j + (Z ω).ofLp j :=
      fun _ ↦ rfl
    ext (i | i)
    · change (e.symm (X ω, X ω + Z ω)).ofLp (Sum.inl i) =
        (A_sh *ᵥ (e.symm (X ω, Z ω)).ofLp) (Sum.inl i)
      simp [h1, hinl, hinr, A_sh, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.one_apply]
    · change (e.symm (X ω, X ω + Z ω)).ofLp (Sum.inr i) =
        (A_sh *ᵥ (e.symm (X ω, Z ω)).ofLp) (Sum.inr i)
      simp [h2, hinl, hinr, A_sh, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.one_apply]
  have hjoint_map : P.map (fun ω ↦ e.symm (X ω, X ω + Z ω)) = multivariateGaussian 0 B₁ := by
    rw [hjoint_fun, ← AEMeasurable.map_map_of_aemeasurable L_sh.continuous.measurable.aemeasurable
      hp_aem, hpair_map]
    change (multivariateGaussian 0 B₀).map (Matrix.toEuclideanLin A_sh) =
      multivariateGaussian 0 B₁
    rw [map_toEuclideanLin_multivariateGaussian hB₀_psd A_sh, hB₁_eq]
  let A_add : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun i s ↦
    match s with | Sum.inl j => if i = j then 1 else 0 | Sum.inr j => if i = j then 1 else 0
  let L_add := (Matrix.toEuclideanLin A_add).toContinuousLinearMap
  have hadd_fun : (fun ω ↦ X ω + Z ω) = L_add ∘ fun ω ↦ e.symm (X ω, Z ω) := by
    funext ω; ext i
    change (X ω).ofLp i + (Z ω).ofLp i = (A_add *ᵥ (e.symm (X ω, Z ω)).ofLp) i
    have hinl : ∀ j, (e.symm (X ω, Z ω)).ofLp (Sum.inl j) = (X ω).ofLp j := fun _ ↦ rfl
    have hinr : ∀ j, (e.symm (X ω, Z ω)).ofLp (Sum.inr j) = (Z ω).ofLp j := fun _ ↦ rfl
    simp [A_add, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hinl, hinr]
  have hY_map : P.map (fun ω ↦ X ω + Z ω) = multivariateGaussian 0 (SigmaX + S_Z) := by
    have hadd_mat : A_add * B₀ * A_addᵀ = SigmaX + S_Z := by
      ext i j; simp [A_add, B₀, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hadd_fun, ← AEMeasurable.map_map_of_aemeasurable L_add.continuous.measurable.aemeasurable
      hp_aem, hpair_map]
    change (multivariateGaussian 0 B₀).map (Matrix.toEuclideanLin A_add) = _
    rw [map_toEuclideanLin_multivariateGaussian hB₀_psd A_add, hadd_mat]
  set B₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks SigmaX 0 0 (SigmaX + S_Z)
  have hB₂_pd : B₂.PosDef := hposDef_diag hSigma hSY_pd
  have hY_aem : AEMeasurable (fun ω ↦ X ω + Z ω) P := hX.aemeasurable.add hZ.aemeasurable
  have hXY_aem : AEMeasurable (fun ω ↦ (X ω, X ω + Z ω)) P := hX.aemeasurable.prodMk hY_aem
  let ρ := P.map (fun ω ↦ (X ω, X ω + Z ω))
  let _ : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hXY_aem MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hρ_fst : ρ.fst = multivariateGaussian 0 SigmaX := by
    change (P.map (fun ω ↦ (X ω, X ω + Z ω))).map Prod.fst = _
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY_aem]
    exact hX.map_eq
  have hρ_snd : ρ.snd = multivariateGaussian 0 (SigmaX + S_Z) := by
    change (P.map (fun ω ↦ (X ω, X ω + Z ω))).map Prod.snd = _
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY_aem]
    exact hY_map
  have hmi_eq : mutualInfoRV X (fun ω ↦ X ω + Z ω) P =
      klDiv (multivariateGaussian 0 B₁) (multivariateGaussian 0 B₂) := by
    rw [mutualInfoRV_def, mutualInfo_def, hρ_fst, hρ_snd,
      ← klDiv_map_bijective ρ
        ((multivariateGaussian 0 SigmaX).prod (multivariateGaussian 0 (SigmaX + S_Z)))
        e.symm.continuous.measurable e.continuous.measurable
        (funext fun p ↦ e.apply_symm_apply p)]
    have h1 : ρ.map e.symm = multivariateGaussian 0 B₁ := by
      rw [← hjoint_map]
      exact AEMeasurable.map_map_of_aemeasurable e.symm.continuous.measurable.aemeasurable hXY_aem
    have h2 : ((multivariateGaussian 0 SigmaX).prod (multivariateGaussian 0 (SigmaX + S_Z))).map
        e.symm = multivariateGaussian 0 B₂ := by
      rw [prod_multivariateGaussian_eq_map_fromBlocks hSigma.posSemidef hSY_pd.posSemidef,
        Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
        show (e.symm ∘ e : EuclideanSpace ℝ (Fin n ⊕ Fin n) → _) = id from
          funext fun u ↦ e.symm_apply_apply u, Measure.map_id]
    rw [h1, h2]
  have hB₂_inv : B₂⁻¹ = Matrix.fromBlocks SigmaX⁻¹ 0 0 (SigmaX + S_Z)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 := Matrix.mul_nonsing_inv SigmaX (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne')
    have h2 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSY_pd.det_pos.ne')
    simp [B₂, Matrix.fromBlocks_multiply, h1, h2]
  have htr_eq : (B₂⁻¹ * B₁).trace = (Fintype.card (Fin n ⊕ Fin n) : ℝ) := by
    have h1 := Matrix.nonsing_inv_mul SigmaX (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne')
    have h2 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSY_pd.det_pos.ne')
    have hmul_b : B₂⁻¹ * B₁ = Matrix.fromBlocks 1 1 ((SigmaX + S_Z)⁻¹ * SigmaX) 1 := by
      rw [hB₂_inv]; simp [B₁, Matrix.fromBlocks_multiply, h1, h2]
    rw [hmul_b]
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hdet_B₁ : B₁.det = SigmaX.det * S_Z.det := by
    have hAsh_det : A_sh.det = 1 := by
      rw [show A_sh = Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 1 1 from rfl,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    rw [← hB₁_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hAsh_det, one_mul,
      mul_one, Matrix.det_fromBlocks_zero₁₂]
  have hdet_B₂ : B₂.det = SigmaX.det * (SigmaX + S_Z).det :=
    Matrix.det_fromBlocks_zero₁₂ SigmaX 0 (SigmaX + S_Z)
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam : Fin n → ℝ := symmSpectrum SigmaX
  have hlam : ∀ i, 0 ≤ lam i := symmSpectrum_nonneg hSigma.posSemidef
  have hdet_ratio : B₂.det / B₁.det = ∏ i : Fin n, (1 + lam i * T) := by
    have hsum_orth : SigmaX + S_Z = U * Matrix.diagonal (fun i ↦ lam i + T⁻¹) * Uᵀ := by
      simpa [S_Z, ← hSigma_eq] using orth_conj_add_smul_one hU lam T⁻¹
    have hdet_orth : ∀ g : Fin n → ℝ, (U * Matrix.diagonal g * Uᵀ).det = ∏ i : Fin n, g i :=
      fun g ↦ by rw [Matrix.det_mul_comm, ← Matrix.mul_assoc, orth_mul_self_left hU,
        Matrix.one_mul, Matrix.det_diagonal]
    have hSZ_det : S_Z.det = ∏ _ : Fin n, T⁻¹ := by
      rw [show S_Z = Matrix.diagonal (fun _ : Fin n ↦ T⁻¹) by
        ext i j; by_cases hij : i = j <;> simp [S_Z, hij], Matrix.det_diagonal]
    rw [hdet_B₂, hdet_B₁, mul_div_mul_left _ _ hSigma.det_pos.ne', hsum_orth, hdet_orth, hSZ_det,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp [hT.ne']
    ring
  rw [hmi_eq, toReal_klDiv_multivariateGaussian_same_mean 0 hB₁_pd hB₂_pd, htr_eq, hdet_ratio,
    Real.log_prod fun i _ ↦ (by have := hlam i; nlinarith : 0 < 1 + lam i * T).ne',
    rcRateParam_apply]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [Real.logb, ← Finset.sum_div]
  have hsum_comm : ∑ i : Fin n, Real.log (1 + lam i * T) =
      ∑ i : Fin n, Real.log (1 + T * lam i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  rw [hsum_comm]
  field_simp [hlog2, hn_ne]
  ring

end Papers.arxiv_2602_05790
