module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_05388.ExchangeableEfronStein

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Sign-Flipping Analogue of the Gaussian Poincaré Inequality

Formalizes the sign-flipping Gaussian Poincaré inequality (lines 90--102 of
`Efron-Stein.tex`, Jnaneshwar Baslingker and Bálint Virág,
`arXiv:2605.05388`) as an application of `Papers.arxiv_2605_05388.efronStein_exchangeable`.

## Main declarations

* **Sign-flipping law and Gaussian exchangeability**:
  - `Papers.arxiv_2605_05388.signFlipMeasure`, `Papers.arxiv_2605_05388.signFlipMeasure_def`,
    `Papers.arxiv_2605_05388.signFlipMeasure_univ`,
    `Papers.arxiv_2605_05388.isProbabilityMeasure_signFlipMeasure`,
    `Papers.arxiv_2605_05388.ae_eq_one_or_eq_neg_one_signFlipMeasure`,
    `Papers.arxiv_2605_05388.ae_eq_one_or_eq_neg_one_of_map_eq_signFlipMeasure`,
    `Papers.arxiv_2605_05388.integrable_signFlipMeasure`,
    `Papers.arxiv_2605_05388.integral_signFlipMeasure`:
    two-point distribution on `{1, -1}` with weights `p` and `1 - p`.
  - `Papers.arxiv_2605_05388.isExchangeablePair_gaussian_signFlip`:
    exchangeability of `(Z, B * Z)` when `Z ~ N(0, 1)` and `B ~ signFlipMeasure p` are
    independent.
* **Step identity and 1D / multivariate sign-flip Gaussian Poincaré inequalities**:
  - `Papers.arxiv_2605_05388.integrable_gaussian_signFlip_step`,
    `Papers.arxiv_2605_05388.integral_gaussian_signFlip_step`:
    exact factorization of the `i`-th hybrid increment variance as `(1 - p)` times the coordinate
    reflection variance.
  - `Papers.arxiv_2605_05388.gaussianReal_signFlip_oneDim_bound`:
    one-dimensional bound `E[(g(Z) - g(-Z))^2] ≤ 4 * E[g'(Z)^2]` for `Z ~ N(0, 1)`.
  - `Papers.arxiv_2605_05388.gaussian_signFlip_poincare`:
    multivariate sign-flipping Gaussian Poincaré inequality
    `E[(Z_n - Z_0)^2] ≤ 4 * (1 - p) * ∑ i, E[(∂_i f(Z))^2]`.
* **Sharpness and non-vacuity witness**:
  - `Papers.arxiv_2605_05388.exists_gaussian_signFlip_poincare_witness`:
    joint witness on `(Fin 2 → ℝ) × (Fin 2 → ℝ)` with `p = 1 / 3` and `f z = z 0 + z 1`,
    attaining equality `16 / 3 = 16 / 3`.

## Source correspondence

* `Efron-Stein.tex` (lines 90--102):
  - Exchangeability of `(Z_i, B_i Z_i)`:
    `Papers.arxiv_2605_05388.isExchangeablePair_gaussian_signFlip`.
  - Step identity `E(Z_i - Z_{i-1})^2 = (1 - p) E[(f(Z) - f(Z^{(i)}))^2]`:
    `Papers.arxiv_2605_05388.integral_gaussian_signFlip_step`.
  - Sign-flipping Gaussian Poincaré inequality:
    `Papers.arxiv_2605_05388.gaussian_signFlip_poincare`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal ENNReal

/-! ### 1. Sign-Flipping Measure & Gaussian Exchangeability -/

section SignFlipExchangeable

/-- The two-point sign-flipping measure on `ℝ` assigning mass `p` to `1` and `1 - p` to `-1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def signFlipMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac (-1)

/-- Definitional expansion of `Papers.arxiv_2605_05388.signFlipMeasure`. -/
theorem signFlipMeasure_def (p : ℝ) :
    signFlipMeasure p =
      ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac (-1) :=
  rfl

/-- Total mass of `Papers.arxiv_2605_05388.signFlipMeasure p` for `0 ≤ p ≤ 1`. -/
theorem signFlipMeasure_univ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    signFlipMeasure p Set.univ = 1 := by
  simp only [signFlipMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- `Papers.arxiv_2605_05388.signFlipMeasure p` is a probability measure when `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_signFlipMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (signFlipMeasure p) :=
  ⟨signFlipMeasure_univ hp0 hp1⟩

/-- Almost surely under `Papers.arxiv_2605_05388.signFlipMeasure p`, the outcome lies in
`{1, -1}`. -/
theorem ae_eq_one_or_eq_neg_one_signFlipMeasure (p : ℝ) :
    ∀ᵐ b ∂signFlipMeasure p, b = 1 ∨ b = -1 := by
  have hc : MeasurableSet {b : ℝ | ¬(b = 1 ∨ b = -1)} :=
    ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))).compl
  rw [ae_iff, signFlipMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hc, Measure.dirac_apply' _ hc]
  norm_num

/-- A random variable with law `Papers.arxiv_2605_05388.signFlipMeasure p` takes values in
`{1, -1}` almost surely. -/
theorem ae_eq_one_or_eq_neg_one_of_map_eq_signFlipMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℝ} {p : ℝ} (hB : AEMeasurable B P)
    (hmap : P.map B = signFlipMeasure p) :
    ∀ᵐ ω ∂P, B ω = 1 ∨ B ω = -1 := by
  have hset : MeasurableSet {x : ℝ | x = 1 ∨ x = -1} :=
    (measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))
  have hae := ae_eq_one_or_eq_neg_one_signFlipMeasure p
  rw [← hmap] at hae
  exact (ae_map_iff hB hset).1 hae

/-- Every function is integrable with respect to `Papers.arxiv_2605_05388.signFlipMeasure p`. -/
theorem integrable_signFlipMeasure {E : Type*} [NormedAddCommGroup E] (p : ℝ) (f : ℝ → E) :
    Integrable f (signFlipMeasure p) := by
  rw [signFlipMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Bochner integral against `Papers.arxiv_2605_05388.signFlipMeasure p`. -/
theorem integral_signFlipMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → E) :
    ∫ b, f b ∂signFlipMeasure p = p • f 1 + (1 - p) • f (-1) := by
  rw [signFlipMeasure_def, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- If `Z ~ gaussianReal 0 1` and `B ~ signFlipMeasure p` (`0 ≤ p ≤ 1`) are independent, then
`(Z, B * Z)` is an exchangeable pair. -/
theorem isExchangeablePair_gaussian_signFlip {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z B : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hZ : AEMeasurable Z P) (hB : AEMeasurable B P)
    (hZ_law : P.map Z = gaussianReal 0 1) (hB_law : P.map B = signFlipMeasure p)
    (hZB : IndepFun Z B P) :
    IsExchangeablePair Z (fun ω ↦ B ω * Z ω) P := by
  have hP : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := Z), ← Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ,
      hZ_law, measure_univ]⟩
  have hB_prob : IsProbabilityMeasure (signFlipMeasure p) :=
    isProbabilityMeasure_signFlipMeasure hp0 hp1
  have hjoint : P.map (fun ω ↦ (Z ω, B ω)) = (gaussianReal 0 1).prod (signFlipMeasure p) := by
    rw [hZB.map_prod_eq_prod_map_map hZ hB, hZ_law, hB_law]
  let φ₁ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.2 * q.1)
  let φ₂ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.2 * q.1, q.1)
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.2 * q.1, q.2)
  have hφ₁ : Measurable φ₁ := measurable_fst.prodMk (measurable_snd.mul measurable_fst)
  have hφ₂ : Measurable φ₂ := (measurable_snd.mul measurable_fst).prodMk measurable_fst
  have hψ : Measurable ψ := (measurable_snd.mul measurable_fst).prodMk measurable_snd
  let μ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (signFlipMeasure p)
  have hψ_inv : μ.map ψ = μ := by
    ext E hE
    rw [Measure.map_apply hψ hE, Measure.prod_apply_symm (hψ hE), Measure.prod_apply_symm hE]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_eq_one_or_eq_neg_one_signFlipMeasure p] with b hb
    rcases hb with rfl | rfl
    · congr 1 with z
      simp [ψ]
    · have hneg : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
        simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1))
      have hpre : (fun z : ℝ ↦ (z, (-1 : ℝ))) ⁻¹' (ψ ⁻¹' E) =
          (fun z : ℝ ↦ -z) ⁻¹' ((fun z : ℝ ↦ (z, (-1 : ℝ))) ⁻¹' E) := by
        ext z
        simp [ψ]
      rw [hpre, ← Measure.map_apply measurable_neg (measurable_prodMk_right hE), hneg]
  have hφ_ae : φ₁ ∘ ψ =ᵐ[μ] φ₂ := by
    have hae_snd : ∀ᵐ q ∂μ, q.2 = 1 ∨ q.2 = -1 := by
      have hsnd : μ.map Prod.snd = signFlipMeasure p := by simp [μ, Measure.map_snd_prod]
      have hset : MeasurableSet {x : ℝ | x = 1 ∨ x = -1} :=
        (measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))
      have hae := ae_eq_one_or_eq_neg_one_signFlipMeasure p
      rw [← hsnd] at hae
      exact (ae_map_iff measurable_snd.aemeasurable hset).1 hae
    filter_upwards [hae_snd] with q hq
    rcases hq with hq | hq <;> simp [φ₁, φ₂, ψ, hq]
  let Z' : Ω → ℝ := hZ.mk Z
  let B' : Ω → ℝ := hB.mk B
  have hZB'_meas : Measurable (fun ω ↦ (Z' ω, B' ω)) :=
    hZ.measurable_mk.prodMk hB.measurable_mk
  have hZB'_ae : (fun ω ↦ (Z ω, B ω)) =ᵐ[P] fun ω ↦ (Z' ω, B' ω) :=
    hZ.ae_eq_mk.prodMk hB.ae_eq_mk
  have hjoint' : P.map (fun ω ↦ (Z' ω, B' ω)) = μ := by
    rw [← Measure.map_congr hZB'_ae, hjoint]
  have hmap1 : P.map (fun ω ↦ (Z ω, B ω * Z ω)) = μ.map φ₁ := by
    have hae1 : (fun ω ↦ (Z ω, B ω * Z ω)) =ᵐ[P] φ₁ ∘ fun ω ↦ (Z' ω, B' ω) := by
      filter_upwards [hZ.ae_eq_mk, hB.ae_eq_mk] with ω hωZ hωB
      simp [φ₁, Z', B', hωZ, hωB]
    rw [Measure.map_congr hae1, ← Measure.map_map hφ₁ hZB'_meas, hjoint']
  have hmap2 : P.map (fun ω ↦ (B ω * Z ω, Z ω)) = μ.map φ₂ := by
    have hae2 : (fun ω ↦ (B ω * Z ω, Z ω)) =ᵐ[P] φ₂ ∘ fun ω ↦ (Z' ω, B' ω) := by
      filter_upwards [hZ.ae_eq_mk, hB.ae_eq_mk] with ω hωZ hωB
      simp [φ₂, Z', B', hωZ, hωB]
    rw [Measure.map_congr hae2, ← Measure.map_map hφ₂ hZB'_meas, hjoint']
  rw [isExchangeablePair_iff]
  refine ⟨hZ.prodMk (hB.mul hZ), (hB.mul hZ).prodMk hZ, ?_⟩
  rw [hmap1, hmap2, ← Measure.map_congr hφ_ae, ← Measure.map_map hφ₁ hψ, hψ_inv]

end SignFlipExchangeable

/-! ### 2. Hybrid Interpolation Step Identity -/

section StepIdentity

private def signMulEquiv {n : ℕ} (s : Fin n → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun z j := s j * z j
  invFun z j := s j * z j
  left_inv z := by
    ext j
    rcases hs j with h | h <;> simp [h]
  right_inv z := by
    ext j
    rcases hs j with h | h <;> simp [h]
  measurable_toFun := measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j)
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j)

private lemma measurePreserving_pi_gaussian_sign_mul {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ j, s j = 1 ∨ s j = -1) :
    MeasurePreserving (signMulEquiv s hs)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  refine measurePreserving_pi (fun _ : Fin n ↦ gaussianReal 0 1)
    (fun _ : Fin n ↦ gaussianReal 0 1) fun j ↦ ?_
  refine ⟨measurable_const.mul measurable_id, ?_⟩
  rcases hs j with hj | hj
  · have hfun : (fun x : ℝ ↦ s j * x) = id := funext fun x ↦ by simp [hj]
    change Measure.map (fun x : ℝ ↦ s j * x) (gaussianReal 0 1) = gaussianReal 0 1
    rw [hfun, Measure.map_id]
  · have hfun : (fun x : ℝ ↦ s j * x) = fun x ↦ -x := funext fun x ↦ by simp [hj]
    change Measure.map (fun x : ℝ ↦ s j * x) (gaussianReal 0 1) = gaussianReal 0 1
    rw [hfun]
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1))

private lemma gaussian_signFlip_joint_law {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z B : Fin n → Ω → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hZ : ∀ i, AEMeasurable (Z i) P) (hB : ∀ i, AEMeasurable (B i) P)
    (hZ_ind : iIndepFun Z P) (hZ_law : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (hB_ind : iIndepFun B P) (hB_law : ∀ i, P.map (B i) = signFlipMeasure p)
    (hZB : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ B i ω) P) :
    P.map (fun ω ↦ (fun j ↦ Z j ω, fun j ↦ B j ω)) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ signFlipMeasure p) := by
  have : IsProbabilityMeasure P := hZ_ind.isProbabilityMeasure
  have : IsProbabilityMeasure (signFlipMeasure p) := isProbabilityMeasure_signFlipMeasure hp0 hp1
  have hZ_vec : AEMeasurable (fun ω j ↦ Z j ω) P := aemeasurable_pi_iff.mpr hZ
  have hB_vec : AEMeasurable (fun ω j ↦ B j ω) P := aemeasurable_pi_iff.mpr hB
  rw [hZB.map_prod_eq_prod_map_map hZ_vec hB_vec, hZ_ind.map_fun_eq_pi_map hZ,
    hB_ind.map_fun_eq_pi_map hB]
  simp only [hZ_law, hB_law]

private lemma gaussian_signFlip_step_aux {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z B : Fin n → Ω → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hZ : ∀ i, AEMeasurable (Z i) P) (hB : ∀ i, AEMeasurable (B i) P)
    (hZ_ind : iIndepFun Z P) (hZ_law : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (hB_ind : iIndepFun B P) (hB_law : ∀ i, P.map (B i) = signFlipMeasure p)
    (hZB : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ B i ω) P)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (i : Fin n)
    (hint : Integrable (fun z ↦ (f z - f (Function.update z i (-z i))) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :
    Integrable (fun ω ↦ (hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.succ ω -
      hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.castSucc ω) ^ 2) P ∧
      ∫ ω, (hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.succ ω -
        hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.castSucc ω) ^ 2 ∂P =
        (1 - p) * ∫ ω, (f (fun j ↦ Z j ω) -
          f (Function.update (fun j ↦ Z j ω) i (-Z i ω))) ^ 2 ∂P := by
  have : IsProbabilityMeasure (signFlipMeasure p) := isProbabilityMeasure_signFlipMeasure hp0 hp1
  let μZ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let μB : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ signFlipMeasure p
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun q ↦
    (f (fun j ↦ (if (j : ℕ) ≤ (i : ℕ) then 1 else q.2 j) * q.1 j) -
      f (Function.update (fun j ↦ (if (j : ℕ) ≤ (i : ℕ) then 1 else q.2 j) * q.1 j) i
        (q.2 i * q.1 i))) ^ 2
  have hΦ_meas : Measurable Φ := by
    have hm1 : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
        fun j : Fin n ↦ (if (j : ℕ) ≤ (i : ℕ) then 1 else q.2 j) * q.1 j) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hj : (j : ℕ) ≤ (i : ℕ)
      · simp only [hj, ↓reduceIte, one_mul]
        exact (measurable_pi_apply j).comp measurable_fst
      · simp only [hj, ↓reduceIte]
        exact ((measurable_pi_apply j).comp measurable_snd).mul
          ((measurable_pi_apply j).comp measurable_fst)
    have hm2 : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
        Function.update (fun j : Fin n ↦ (if (j : ℕ) ≤ (i : ℕ) then 1 else q.2 j) * q.1 j) i
          (q.2 i * q.1 i)) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        exact ((measurable_pi_apply j).comp measurable_snd).mul
          ((measurable_pi_apply j).comp measurable_fst)
      · simp only [Function.update_of_ne hji]
        exact (measurable_pi_apply j).comp hm1
    exact ((hf.comp hm1).sub (hf.comp hm2)).pow_const 2
  have hB_ae : ∀ᵐ b ∂μB, ∀ j : Fin n, b j = 1 ∨ b j = -1 := by
    rw [ae_all_iff]
    intro j
    have hmap : μB.map (fun b : Fin n → ℝ ↦ b j) = signFlipMeasure p :=
      (measurePreserving_eval (fun _ : Fin n ↦ signFlipMeasure p) j).map_eq
    exact ae_eq_one_or_eq_neg_one_of_map_eq_signFlipMeasure (measurable_pi_apply j).aemeasurable
      hmap
  have hΦ_int : Integrable Φ (μZ.prod μB) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hnorm : (fun q ↦ ‖Φ q‖ₑ) = fun q ↦ ENNReal.ofReal (Φ q) := by
      ext q
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm, lintegral_prod _ hΦ_meas.ennreal_ofReal.aemeasurable,
      lintegral_lintegral_swap hΦ_meas.ennreal_ofReal.aemeasurable]
    have hinner : ∀ᵐ b ∂μB,
        ∫⁻ z, ENNReal.ofReal (Φ (z, b)) ∂μZ ≤
          ∫⁻ z, ENNReal.ofReal ((f z - f (Function.update z i (-z i))) ^ 2) ∂μZ := by
      filter_upwards [hB_ae] with b hb
      let s : Fin n → ℝ := fun j ↦ if (j : ℕ) ≤ (i : ℕ) then 1 else b j
      have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j ↦ by
        dsimp [s]
        split_ifs
        · exact Or.inl rfl
        · exact hb j
      have hmp := measurePreserving_pi_gaussian_sign_mul hs
      have hmeas_g : Measurable (fun z : Fin n → ℝ ↦
          ENNReal.ofReal ((f z - f (Function.update z i (b i * z i))) ^ 2)) := by
        refine ENNReal.measurable_ofReal.comp ((hf.sub (hf.comp ?_)).pow_const 2)
        refine measurable_pi_iff.mpr fun j ↦ ?_
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self]
          exact measurable_const.mul (measurable_pi_apply j)
        · simp only [Function.update_of_ne hji]
          exact measurable_pi_apply j
      have hrew : ∫⁻ z, ENNReal.ofReal (Φ (z, b)) ∂μZ =
          ∫⁻ z, ENNReal.ofReal ((f z - f (Function.update z i (b i * z i))) ^ 2) ∂μZ := by
        rw [← hmp.lintegral_comp hmeas_g]
        refine lintegral_congr fun z ↦ ?_
        have hsi : s i = 1 := by simp [s]
        dsimp [Φ, signMulEquiv, s]
        rw [show b i * z i = b i * (s i * z i) by rw [hsi, one_mul]]
      rw [hrew]
      refine lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_
      rcases hb i with hbi | hbi <;> simp [hbi, sq_nonneg]
    calc ∫⁻ b, ∫⁻ z, ENNReal.ofReal (Φ (z, b)) ∂μZ ∂μB
        ≤ ∫⁻ _, ∫⁻ z, ENNReal.ofReal ((f z - f (Function.update z i (-z i))) ^ 2) ∂μZ ∂μB :=
          lintegral_mono_ae hinner
      _ = ∫⁻ z, ENNReal.ofReal ((f z - f (Function.update z i (-z i))) ^ 2) ∂μZ := by simp
      _ < ⊤ := by
          have heq : (∫⁻ z, ENNReal.ofReal ((f z - f (Function.update z i (-z i))) ^ 2) ∂μZ) =
              ∫⁻ z, ‖(f z - f (Function.update z i (-z i))) ^ 2‖ₑ ∂μZ := by
            refine lintegral_congr fun z ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
          rw [heq]
          exact hint.2
  have hjoint := gaussian_signFlip_joint_law hp0 hp1 hZ hB hZ_ind hZ_law hB_ind hB_law hZB
  have hZ_vec_ae : AEMeasurable (fun ω j ↦ Z j ω) P := aemeasurable_pi_iff.mpr hZ
  have hB_vec_ae : AEMeasurable (fun ω j ↦ B j ω) P := aemeasurable_pi_iff.mpr hB
  have hpt_eq : ∀ ω : Ω,
      Φ (fun j ↦ Z j ω, fun j ↦ B j ω) =
        (hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.succ ω -
          hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.castSucc ω) ^ 2 := by
    intro ω
    dsimp [Φ]
    have h1 : (fun j : Fin n ↦ (if (j : ℕ) ≤ (i : ℕ) then 1 else B j ω) * Z j ω) =
        hybridCoord Z (fun j ω ↦ B j ω * Z j ω) i.succ ω := by
      ext j
      simp only [hybridCoord_apply, Fin.val_succ]
      by_cases hj : (j : ℕ) ≤ (i : ℕ)
      · have hj' : (j : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_le hj
        simp [hj, hj']
      · have hj' : ¬((j : ℕ) < (i : ℕ) + 1) := by omega
        simp [hj, hj']
    have h2 : Function.update (hybridCoord Z (fun j ω ↦ B j ω * Z j ω) i.succ ω) i
          (B i ω * Z i ω) =
        hybridCoord Z (fun j ω ↦ B j ω * Z j ω) i.castSucc ω :=
      (hybridCoord_castSucc_eq_update Z (fun j ω ↦ B j ω * Z j ω) i ω).symm
    rw [h1, h2]
  have hΦ_int_map : Integrable Φ (P.map (fun ω ↦ (fun j ↦ Z j ω, fun j ↦ B j ω))) := by
    rw [hjoint]
    exact hΦ_int
  have hstep_int :
      Integrable (fun ω ↦ (hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.succ ω -
        hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.castSucc ω) ^ 2) P := by
    have hcomp := (integrable_map_measure hΦ_meas.aestronglyMeasurable
      (hZ_vec_ae.prodMk hB_vec_ae)).1 hΦ_int_map
    exact hcomp.congr (ae_of_all P hpt_eq)
  refine ⟨hstep_int, ?_⟩
  have hlhs_prod : ∫ ω, (hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.succ ω -
      hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.castSucc ω) ^ 2 ∂P =
      ∫ q, Φ q ∂(μZ.prod μB) := by
    rw [← hjoint, integral_map (hZ_vec_ae.prodMk hB_vec_ae) hΦ_meas.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all P fun ω ↦ (hpt_eq ω).symm)
  have hinner_eq : ∀ᵐ b ∂μB,
      ∫ z, Φ (z, b) ∂μZ =
        (if b i = -1 then (1 : ℝ) else 0) *
          ∫ z, (f z - f (Function.update z i (-z i))) ^ 2 ∂μZ := by
    filter_upwards [hB_ae] with b hb
    let s : Fin n → ℝ := fun j ↦ if (j : ℕ) ≤ (i : ℕ) then 1 else b j
    have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j ↦ by
      dsimp [s]
      split_ifs
      · exact Or.inl rfl
      · exact hb j
    have hmp := measurePreserving_pi_gaussian_sign_mul hs
    have hrew : ∫ z, Φ (z, b) ∂μZ =
        ∫ z, (f z - f (Function.update z i (b i * z i))) ^ 2 ∂μZ := by
      rw [← hmp.integral_comp' (fun z ↦ (f z - f (Function.update z i (b i * z i))) ^ 2)]
      refine integral_congr_ae (ae_of_all μZ fun z ↦ ?_)
      have hsi : s i = 1 := by simp [s]
      dsimp [Φ, signMulEquiv, s]
      rw [show b i * z i = b i * (s i * z i) by rw [hsi, one_mul]]
    rw [hrew]
    rcases hb i with hbi | hbi <;> simp [hbi]; norm_num
  have hBi_eval : μB.map (fun b : Fin n → ℝ ↦ b i) = signFlipMeasure p :=
    (measurePreserving_eval (fun _ : Fin n ↦ signFlipMeasure p) i).map_eq
  have hind_meas : Measurable (fun x : ℝ ↦ if x = -1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_singleton (-1 : ℝ)) measurable_const measurable_const
  have hB_ind_int : ∫ b, (if b i = -1 then (1 : ℝ) else 0) ∂μB = 1 - p := by
    rw [show (∫ b : Fin n → ℝ, (if b i = -1 then (1 : ℝ) else 0) ∂μB) =
        ∫ x : ℝ, (if x = -1 then (1 : ℝ) else 0) ∂(μB.map fun b : Fin n → ℝ ↦ b i) from
      (integral_map (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) i).aemeasurable
        hind_meas.aestronglyMeasurable).symm,
      hBi_eval, integral_signFlipMeasure hp0 hp1]
    norm_num
  have hZ_vec_law : P.map (fun ω j ↦ Z j ω) = μZ := by
    rw [hZ_ind.map_fun_eq_pi_map hZ]
    simp only [hZ_law]
    rfl
  have hrhs_eq : ∫ z, (f z - f (Function.update z i (-z i))) ^ 2 ∂μZ =
      ∫ ω, (f (fun j ↦ Z j ω) - f (Function.update (fun j ↦ Z j ω) i (-Z i ω))) ^ 2 ∂P := by
    have hmeas_z : Measurable (fun z : Fin n → ℝ ↦
        (f z - f (Function.update z i (-z i))) ^ 2) := by
      refine ((hf.sub (hf.comp ?_)).pow_const 2)
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        exact (measurable_pi_apply j).neg
      · simp only [Function.update_of_ne hji]
        exact measurable_pi_apply j
    rw [← hZ_vec_law, integral_map hZ_vec_ae hmeas_z.aestronglyMeasurable]
  rw [hlhs_prod, integral_prod_symm Φ hΦ_int, integral_congr_ae hinner_eq, integral_mul_const,
    hB_ind_int, hrhs_eq]

/-- Integrability of the `i`-th hybrid step squared difference under Gaussian sign-flips. -/
theorem integrable_gaussian_signFlip_step {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z B : Fin n → Ω → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hZ : ∀ i, AEMeasurable (Z i) P) (hB : ∀ i, AEMeasurable (B i) P)
    (hZ_ind : iIndepFun Z P) (hZ_law : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (hB_ind : iIndepFun B P) (hB_law : ∀ i, P.map (B i) = signFlipMeasure p)
    (hZB : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ B i ω) P)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (i : Fin n)
    (hint : Integrable (fun z ↦ (f z - f (Function.update z i (-z i))) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :
    Integrable (fun ω ↦ (hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.succ ω -
      hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.castSucc ω) ^ 2) P :=
  (gaussian_signFlip_step_aux hp0 hp1 hZ hB hZ_ind hZ_law hB_ind hB_law hZB hf i hint).1

/-- Exact variance factorization for the `i`-th step of the Gaussian sign-flip hybrid sequence
(line 95 of `Efron-Stein.tex`). -/
theorem integral_gaussian_signFlip_step {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z B : Fin n → Ω → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hZ : ∀ i, AEMeasurable (Z i) P) (hB : ∀ i, AEMeasurable (B i) P)
    (hZ_ind : iIndepFun Z P) (hZ_law : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (hB_ind : iIndepFun B P) (hB_law : ∀ i, P.map (B i) = signFlipMeasure p)
    (hZB : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ B i ω) P)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (i : Fin n)
    (hint : Integrable (fun z ↦ (f z - f (Function.update z i (-z i))) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :
    ∫ ω, (hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.succ ω -
      hybridInterp f Z (fun j ω ↦ B j ω * Z j ω) i.castSucc ω) ^ 2 ∂P =
      (1 - p) * ∫ ω, (f (fun j ↦ Z j ω) -
        f (Function.update (fun j ↦ Z j ω) i (-Z i ω))) ^ 2 ∂P :=
  (gaussian_signFlip_step_aux hp0 hp1 hZ hB hZ_ind hZ_law hB_ind hB_law hZB hf i hint).2

end StepIdentity

/-! ### 3. One-Dimensional Gaussian Sign-Flip Gradient Bound -/

section OneDimBound

private lemma sq_intervalIntegral_le_mul_integral_sq {h : ℝ → ℝ} (hh : Continuous h)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, h t) ^ 2 ≤ (b - a) * ∫ t in a..b, h t ^ 2 := by
  have hi1 : IntervalIntegrable h volume a b := hh.intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun t ↦ h t ^ 2) volume a b := (hh.pow 2).intervalIntegrable a b
  have hquad : ∀ c : ℝ,
      2 * c * (∫ t in a..b, h t) ≤ (b - a) * c ^ 2 + ∫ t in a..b, h t ^ 2 := by
    intro c
    have hpt : ∀ t ∈ Set.Icc a b, 2 * c * h t ≤ c ^ 2 + h t ^ 2 := fun t _ ↦ by
      linarith [sq_nonneg (h t - c)]
    have hmono := intervalIntegral.integral_mono_on hab (hi1.const_mul (2 * c))
      (intervalIntegrable_const.add hi2) hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hi2,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  rcases eq_or_lt_of_le (sub_nonneg.mpr hab) with hlen | hlen
  · have hab_eq : a = b := (sub_eq_zero.mp hlen.symm).symm
    subst hab_eq
    simp
  · have hstep := hquad ((∫ t in a..b, h t) / (b - a))
    have hne : b - a ≠ 0 := hlen.ne'
    have halg :
        2 * ((∫ t in a..b, h t) / (b - a)) * (∫ t in a..b, h t) -
          (b - a) * ((∫ t in a..b, h t) / (b - a)) ^ 2 =
        (∫ t in a..b, h t) ^ 2 / (b - a) := by
      field_simp
      ring
    have hdiv : (∫ t in a..b, h t) ^ 2 / (b - a) ≤ ∫ t in a..b, h t ^ 2 := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hlen).mp hdiv

private lemma integral_Ioi_mul_exp_neg_half_sq (a : ℝ) :
    ∫ x in Set.Ioi a, x * Real.exp (-x ^ 2 / 2) = Real.exp (-a ^ 2 / 2) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-u ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-x) x := by
      convert (((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ)) using 1
      ring
    convert (h1.exp).neg using 1
    ring
  have hint_glob : Integrable (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2)) volume := by
    have h := integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine h.congr (ae_of_all volume fun x ↦ ?_)
    ring_nf
  have htend : Filter.Tendsto (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 2)) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = -0 by ring]
    refine Filter.Tendsto.neg (Real.tendsto_exp_atBot.comp ?_)
    have hpow : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop two_ne_zero
    have hneg : Filter.Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hpow
    refine hneg.congr fun x ↦ ?_
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a)
    (fun x _ ↦ hderiv x) hint_glob.integrableOn htend
  linarith

/-- One-dimensional Gaussian sign-flip gradient bound: for `g` with continuous derivative `g'`
and `g'^2 ∈ L^1(N(0, 1))`, `(g(x) - g(-x))^2` is `N(0, 1)`-integrable and
`E[(g(Z) - g(-Z))^2] ≤ 4 E[g'(Z)^2]`. -/
theorem gaussianReal_signFlip_oneDim_bound {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hint : Integrable (fun x ↦ g' x ^ 2) (gaussianReal 0 1)) :
    Integrable (fun x ↦ (g x - g (-x)) ^ 2) (gaussianReal 0 1) ∧
      ∫ x, (g x - g (-x)) ^ 2 ∂gaussianReal 0 1 ≤ 4 * ∫ x, g' x ^ 2 ∂gaussianReal 0 1 := by
  have hpt : ∀ x : ℝ, (g x - g (-x)) ^ 2 ≤ 2 * |x| * ∫ t in (-|x|)..|x|, g' t ^ 2 := by
    intro x
    have hftc : ∫ t in (-x)..x, g' t = g x - g (-x) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t) (hg'.intervalIntegrable _ _)
    have hsq_abs : (g x - g (-x)) ^ 2 = (∫ t in (-|x|)..|x|, g' t) ^ 2 := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, hftc]
      · rw [abs_of_nonpos hx, neg_neg, intervalIntegral.integral_symm (-x) x, hftc, neg_sq]
    rw [hsq_abs]
    have hcs := sq_intervalIntegral_le_mul_integral_sq hg' (neg_le_self (abs_nonneg x))
    convert hcs using 2
    ring
  have hpdf_int : Integrable (fun x ↦ gaussianPDFReal 0 1 x * g' x ^ 2) volume := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hint
    have h := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).1 hint
    refine h.congr (ae_of_all volume fun x ↦ ?_)
    simp [mul_comm]
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | -|q.1| < q.2 ∧ q.2 ≤ |q.1|}
  have hS : MeasurableSet S :=
    (measurableSet_lt (continuous_abs.comp continuous_fst).neg.measurable
      measurable_snd).inter
      (measurableSet_le measurable_snd (continuous_abs.comp continuous_fst).measurable)
  let F : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (gaussianPDFReal 0 1 q.1 * (2 * |q.1|) *
      S.indicator (fun r : ℝ × ℝ ↦ g' r.2 ^ 2) q)
  have hF_meas : Measurable F := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((measurable_gaussianPDFReal 0 1).comp measurable_fst).mul
      (measurable_const.mul (continuous_abs.comp continuous_fst).measurable)).mul
      (((hg'.pow 2).comp continuous_snd).measurable.indicator hS)
  have htonelli_x : ∀ x : ℝ,
      ∫⁻ t, F (x, t) ∂volume =
        ENNReal.ofReal (gaussianPDFReal 0 1 x * (2 * |x| * ∫ t in (-|x|)..|x|, g' t ^ 2)) := by
    intro x
    have hnonneg : 0 ≤ gaussianPDFReal 0 1 x * (2 * |x|) :=
      mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (by positivity)
    have hrew : (fun t : ℝ ↦ F (x, t)) = fun t : ℝ ↦
        ENNReal.ofReal (gaussianPDFReal 0 1 x * (2 * |x|)) *
          ENNReal.ofReal ((Set.Ioc (-|x|) |x|).indicator (fun t : ℝ ↦ g' t ^ 2) t) := by
      ext t
      have hval : S.indicator (fun r : ℝ × ℝ ↦ g' r.2 ^ 2) (x, t) =
          (Set.Ioc (-|x|) |x|).indicator (fun t : ℝ ↦ g' t ^ 2) t := by
        by_cases ht : t ∈ Set.Ioc (-|x|) |x|
        · have hmem : (x, t) ∈ S := ht
          simp [ht, hmem]
        · have hmem : (x, t) ∉ S := ht
          simp [ht, hmem]
      dsimp [F]
      rw [hval, ENNReal.ofReal_mul hnonneg]
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint_ioc : Integrable ((Set.Ioc (-|x|) |x|).indicator (fun t : ℝ ↦ g' t ^ 2)) volume :=
      ((hg'.pow 2).integrableOn_Ioc).integrable_indicator measurableSet_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ioc
        (ae_of_all volume fun t ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) t),
      integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_self (abs_nonneg x)),
      ← ENNReal.ofReal_mul hnonneg, mul_assoc]
  have htonelli_t : ∀ t : ℝ,
      ∫⁻ x, F (x, t) ∂volume = ENNReal.ofReal (4 * gaussianPDFReal 0 1 t * g' t ^ 2) := by
    intro t
    have hslice_ae : (fun x : ℝ ↦ F (x, t)) =ᵐ[volume] fun x : ℝ ↦
        ENNReal.ofReal (g' t ^ 2) *
          ENNReal.ofReal ({x : ℝ | |t| < |x|}.indicator
            (fun u ↦ gaussianPDFReal 0 1 u * (2 * |u|)) x) := by
      have hne1 : ∀ᵐ x ∂volume, x ≠ t := ae_iff.mpr (by simp)
      have hne2 : ∀ᵐ x ∂volume, x ≠ -t := ae_iff.mpr (by simp)
      filter_upwards [hne1, hne2] with x hxt hxnt
      have habs_ne : |x| ≠ |t| := by
        intro heq
        rcases abs_eq_abs.mp heq with h1 | h2
        · exact hxt h1
        · exact hxnt h2
      have hiff : (x, t) ∈ S ↔ |t| < |x| := by
        dsimp [S]
        constructor
        · rintro ⟨h1, h2⟩
          exact lt_of_le_of_ne (abs_le.mpr ⟨le_of_lt h1, h2⟩) habs_ne.symm
        · intro hlt
          obtain ⟨hlo, _⟩ := abs_le.mp (le_rfl : |t| ≤ |t|)
          exact ⟨lt_of_lt_of_le (neg_lt_neg hlt) hlo, (le_abs_self t).trans hlt.le⟩
      dsimp [F]
      by_cases hlt : |t| < |x|
      · have hmem : (x, t) ∈ S := hiff.mpr hlt
        simp only [hmem, Set.indicator_of_mem, hlt, Set.mem_ofPred_eq]
        rw [mul_comm _ (g' t ^ 2), ENNReal.ofReal_mul (sq_nonneg _)]
      · have hmem : (x, t) ∉ S := fun hm ↦ hlt (hiff.mp hm)
        simp [hmem, hlt]
    rw [lintegral_congr_ae hslice_ae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hset_meas : MeasurableSet {x : ℝ | |t| < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hw_int : Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u * (2 * |u|)) volume := by
      have h1 := integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 : Integrable (fun u : ℝ ↦
          (2 * (√(2 * π))⁻¹) * |u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)|) volume :=
        (h1.norm).const_mul (2 * (√(2 * π))⁻¹)
      refine h2.congr (ae_of_all volume fun u ↦ ?_)
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      ring_nf
    rw [← ofReal_integral_eq_lintegral_ofReal (hw_int.indicator hset_meas)
      (ae_of_all volume fun u ↦ Set.indicator_nonneg
        (fun _ _ ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (by positivity)) u),
      integral_indicator hset_meas]
    have hsplit : {x : ℝ | |t| < |x|} = Set.Ioi |t| ∪ Set.Iio (-|t|) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
    have hdisj : Disjoint (Set.Ioi |t|) (Set.Iio (-|t|)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_Ioi, Set.mem_Iio] at hx1 hx2
      linarith [abs_nonneg t]
    rw [hsplit, setIntegral_union hdisj measurableSet_Iio hw_int.integrableOn hw_int.integrableOn]
    have hneg_part :
        (∫ x in Set.Iio (-|t|), gaussianPDFReal 0 1 x * (2 * |x|)) =
          ∫ x in Set.Ioi |t|, gaussianPDFReal 0 1 x * (2 * |x|) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Set.Iio (-|t|) = Set.Ioi |t| := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, neg_lt_neg_iff]
      rw [← hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        (fun x ↦ gaussianPDFReal 0 1 x * (2 * |x|)) (Set.Iio (-|t|)), hpre]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp [gaussianPDFReal]
    rw [hneg_part, ← two_mul]
    have hpos_part :
        (∫ x in Set.Ioi |t|, gaussianPDFReal 0 1 x * (2 * |x|)) =
          2 * (√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2) := by
      have hcongr : Set.EqOn (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (2 * |x|))
          (fun x : ℝ ↦ (2 * (√(2 * π))⁻¹) * (x * Real.exp (-x ^ 2 / 2))) (Set.Ioi |t|) := by
        intro x hx
        have hxpos : 0 < x := lt_of_le_of_lt (abs_nonneg t) hx
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
          abs_of_pos hxpos]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_Ioi_mul_exp_neg_half_sq |t|, sq_abs]
    rw [hpos_part, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    ring
  have hchain :
      ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 x * (g x - g (-x)) ^ 2) ∂volume ≤
        ENNReal.ofReal (4 * ∫ t, g' t ^ 2 ∂gaussianReal 0 1) := by
    calc ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 x * (g x - g (-x)) ^ 2) ∂volume
        ≤ ∫⁻ x, ∫⁻ t, F (x, t) ∂volume ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          rw [htonelli_x x]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hpt x) (gaussianPDFReal_nonneg 0 1 x))
      _ = ∫⁻ t, ∫⁻ x, F (x, t) ∂volume ∂volume :=
          lintegral_lintegral_swap hF_meas.aemeasurable
      _ = ∫⁻ t, ENNReal.ofReal (4 * gaussianPDFReal 0 1 t * g' t ^ 2) ∂volume :=
          lintegral_congr htonelli_t
      _ = ENNReal.ofReal (∫ t, 4 * gaussianPDFReal 0 1 t * g' t ^ 2 ∂volume) := by
          refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all volume fun t ↦ ?_)).symm
          · have h := hpdf_int.const_mul 4
            refine h.congr (ae_of_all volume fun t ↦ ?_)
            ring
          · exact mul_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 t))
              (sq_nonneg _)
      _ = ENNReal.ofReal (4 * ∫ t, g' t ^ 2 ∂gaussianReal 0 1) := by
          congr 1
          have hrew : (fun t : ℝ ↦ 4 * gaussianPDFReal 0 1 t * g' t ^ 2) =
              fun t : ℝ ↦ 4 * (gaussianPDFReal 0 1 t * g' t ^ 2) := funext fun t ↦ by ring
          rw [hrew, integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero]
          simp [smul_eq_mul]
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt
  have hpdf_lhs_int : Integrable (fun x ↦ gaussianPDFReal 0 1 x * (g x - g (-x)) ^ 2) volume := by
    have hmeas : Measurable (fun x ↦ gaussianPDFReal 0 1 x * (g x - g (-x)) ^ 2) :=
      (measurable_gaussianPDFReal 0 1).mul
        (((hg_cont.sub (hg_cont.comp continuous_neg)).pow 2).measurable)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hnorm : (fun x ↦ ‖gaussianPDFReal 0 1 x * (g x - g (-x)) ^ 2‖ₑ) =
        fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x * (g x - g (-x)) ^ 2) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
        (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (sq_nonneg _))]
    rw [hnorm]
    exact hchain.trans_lt ENNReal.ofReal_lt_top
  have hint_lhs : Integrable (fun x ↦ (g x - g (-x)) ^ 2) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine hpdf_lhs_int.congr (ae_of_all volume fun x ↦ ?_)
    simp [mul_comm]
  refine ⟨hint_lhs, ?_⟩
  have hlhs_eq :
      ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 x * (g x - g (-x)) ^ 2) ∂volume =
        ENNReal.ofReal (∫ x, (g x - g (-x)) ^ 2 ∂gaussianReal 0 1) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpdf_lhs_int (ae_of_all volume fun x ↦
        mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (sq_nonneg _)),
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp [smul_eq_mul]
  rw [hlhs_eq] at hchain
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hchain

end OneDimBound

/-! ### 4. Multivariate Sign-Flipping Gaussian Poincaré Inequality -/

section MultivariatePoincare

private lemma fin_telescope {n : ℕ} (u : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (u i.succ - u i.castSucc) = u (Fin.last n) - u 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [ih (fun k ↦ u k.castSucc)]
    change u (Fin.last m).castSucc - u 0 + (u (Fin.last (m + 1)) - u (Fin.last m).castSucc) =
      u (Fin.last (m + 1)) - u 0
    ring

private lemma continuous_of_hasDerivAt_update {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {df : Fin n → (Fin n → ℝ) → ℝ}
    (hdf : ∀ i z, HasDerivAt (fun t ↦ f (Function.update z i t)) (df i z) (z i))
    (hdf_cont : ∀ i, Continuous (df i)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (x₀ i - 1) (x₀ i + 1)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hex_bound : ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, |df i z| ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hdf_cont i).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z hz ↦ (hM z hz).trans (le_max_left _ _)⟩
  choose M hM0 hM using hex_bound
  have hstep : ∀ (i : Fin n) (w : Fin n → ℝ) (t : ℝ),
      w ∈ K → t ∈ Set.Icc (x₀ i - 1) (x₀ i + 1) →
        |f (Function.update w i t) - f w| ≤ M i * |t - w i| := by
    intro i w t hw ht
    have hderiv_all : ∀ s : ℝ,
        HasDerivAt (fun u ↦ f (Function.update w i u)) (df i (Function.update w i s)) s := by
      intro s
      have h := hdf i (Function.update w i s)
      simpa [Function.update_idem, Function.update_self] using h
    have hcont_d : Continuous (fun s : ℝ ↦ df i (Function.update w i s)) :=
      (hdf_cont i).comp (continuous_pi fun j ↦ by
        by_cases hji : j = i
        · subst hji
          simpa using continuous_id'
        · simp [Function.update_of_ne hji, continuous_const])
    have hftc : ∫ s in (w i)..t, df i (Function.update w i s) =
        f (Function.update w i t) - f w := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := w i) (b := t)
        (fun s _ ↦ hderiv_all s) (hcont_d.intervalIntegrable _ _)
      simpa [Function.update_eq_self] using h
    have hmem_seg : ∀ s ∈ Set.uIcc (w i) t, Function.update w i s ∈ K := by
      intro s hs j _
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        have hwi := hw j (Set.mem_univ j)
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [hwi.1, ht.1], by linarith [hwi.2, ht.2]⟩
      · simp only [Function.update_of_ne hji]
        exact hw j (Set.mem_univ j)
    rw [← hftc]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := M i)
      fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hM i _ (hmem_seg s (Set.uIoc_subset_uIcc hs))
    simpa [Real.norm_eq_abs] using hbound
  have htele : ∀ x ∈ K, |f x - f x₀| ≤ (∑ i : Fin n, M i) * dist x x₀ := by
    intro x hx
    let g : Fin (n + 1) → Fin n → ℝ := fun k j ↦ if (j : ℕ) < (k : ℕ) then x j else x₀ j
    have hg0 : g 0 = x₀ := by ext j; simp [g]
    have hgn : g (Fin.last n) = x := by ext j; simp [g]
    have hgK : ∀ k : Fin (n + 1), g k ∈ K := by
      intro k j _
      dsimp [g]
      split_ifs
      · exact hx j (Set.mem_univ j)
      · exact ⟨by linarith, by linarith⟩
    have hg_step : ∀ i : Fin n, g i.succ = Function.update (g i.castSucc) i (x i) := by
      intro i
      ext j
      by_cases hji : j = i
      · subst hji; simp [g]
      · have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hji
        simp only [g, Function.update_of_ne hji, Fin.val_succ, Fin.val_castSucc]
        simp only [show ((j : ℕ) < (i : ℕ) + 1) ↔ (j : ℕ) < (i : ℕ) by omega]
    conv_lhs => rw [← hgn, ← hg0]
    calc |f (g (Fin.last n)) - f (g 0)|
        = |∑ i : Fin n, (f (g i.succ) - f (g i.castSucc))| := by
          rw [fin_telescope (fun k : Fin (n + 1) ↦ f (g k))]
      _ ≤ ∑ i : Fin n, |f (g i.succ) - f (g i.castSucc)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, M i * dist x x₀ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hg_step i]
          have hgi_val : g i.castSucc i = x₀ i := by simp [g]
          have hle1 := hstep i (g i.castSucc) (x i) (hgK i.castSucc) (hx i (Set.mem_univ i))
          rw [hgi_val] at hle1
          exact hle1.trans (mul_le_mul_of_nonneg_left
            (by simpa [Real.dist_eq] using dist_le_pi_dist x x₀ i) (hM0 i))
      _ = (∑ i : Fin n, M i) * dist x x₀ := (Finset.sum_mul _ _ _).symm
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := (∑ i : Fin n, M i) + 1
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ i : Fin n, M i := Finset.sum_nonneg fun i _ ↦ hM0 i
    linarith
  refine ⟨min (1 / 2) (ε / C), lt_min (by norm_num) (div_pos hε hC), fun {x} hx ↦ ?_⟩
  rw [lt_min_iff] at hx
  have hxK : x ∈ K := by
    intro i _
    have hdi : |x i - x₀ i| < 1 / 2 := by
      simpa [Real.dist_eq] using (dist_le_pi_dist x x₀ i).trans_lt hx.1
    rw [abs_lt] at hdi
    exact ⟨by linarith, by linarith⟩
  calc dist (f x) (f x₀) = |f x - f x₀| := Real.dist_eq _ _
    _ ≤ (∑ i : Fin n, M i) * dist x x₀ := htele x hxK
    _ ≤ C * dist x x₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hx.2 hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma gaussian_pi_coord_flip_bound {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {df : Fin n → (Fin n → ℝ) → ℝ}
    (hf_cont : Continuous f)
    (hdf : ∀ i z, HasDerivAt (fun t ↦ f (Function.update z i t)) (df i z) (z i))
    (hdf_cont : ∀ i, Continuous (df i))
    (i : Fin n)
    (hdf_int : Integrable (fun z ↦ (df i z) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :
    Integrable (fun z ↦ (f z - f (Function.update z i (-z i))) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ∧
      ∫ z, (f z - f (Function.update z i (-z i))) ^ 2 ∂
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ≤
        4 * ∫ z, (df i z) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let μ₁ : Measure ℝ := gaussianReal 0 1
    let μ_rest : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
    let μZ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
    have he_mp : MeasurePreserving e (μ₁.prod μ_rest) μZ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) i).symm
    have he_apply : ∀ (t : ℝ) (w : Fin m → ℝ), e (t, w) = Fin.insertNth (α := fun _ ↦ ℝ) i t w :=
      fun _ _ ↦ rfl
    have hupd_ins : ∀ (t s : ℝ) (w : Fin m → ℝ),
        Function.update (Fin.insertNth (α := fun _ ↦ ℝ) i t w) i s =
          Fin.insertNth (α := fun _ ↦ ℝ) i s w := by
      intro t s w
      ext j
      refine Fin.succAboveCases i (by simp) (fun k ↦ ?_) j
      simp
    let G : ℝ × (Fin m → ℝ) → ℝ := fun q ↦ (df i (e q)) ^ 2
    have hdf_prod : Integrable G (μ₁.prod μ_rest) :=
      he_mp.integrable_comp_of_integrable hdf_int
    have hslice_int : ∀ᵐ w ∂μ_rest, Integrable (fun t : ℝ ↦ G (t, w)) μ₁ :=
      hdf_prod.prod_left_ae
    have h1d : ∀ᵐ w ∂μ_rest,
        Integrable (fun t : ℝ ↦ (f (Fin.insertNth (α := fun _ ↦ ℝ) i t w) -
          f (Fin.insertNth (α := fun _ ↦ ℝ) i (-t) w)) ^ 2) μ₁ ∧
          ∫ t, (f (Fin.insertNth (α := fun _ ↦ ℝ) i t w) -
            f (Fin.insertNth (α := fun _ ↦ ℝ) i (-t) w)) ^ 2 ∂μ₁ ≤
            4 * ∫ t, G (t, w) ∂μ₁ := by
      filter_upwards [hslice_int] with w hw
      have hg_deriv : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ ↦ f (Fin.insertNth (α := fun _ ↦ ℝ) i s w))
            (df i (Fin.insertNth (α := fun _ ↦ ℝ) i t w)) t := by
        intro t
        have h := hdf i (Fin.insertNth (α := fun _ ↦ ℝ) i t w)
        simp only [Fin.insertNth_apply_same, hupd_ins] at h
        exact h
      have hg'_cont : Continuous (fun t : ℝ ↦ df i (Fin.insertNth (α := fun _ ↦ ℝ) i t w)) :=
        (hdf_cont i).comp (continuous_pi fun j ↦ by
          refine Fin.succAboveCases i (by simpa using continuous_id') (fun k ↦ ?_) j
          simp [continuous_const])
      exact gaussianReal_signFlip_oneDim_bound hg_deriv hg'_cont hw
    let H : ℝ × (Fin m → ℝ) → ℝ := fun q ↦
      (f (Fin.insertNth (α := fun _ ↦ ℝ) i q.1 q.2) -
        f (Fin.insertNth (α := fun _ ↦ ℝ) i (-q.1) q.2)) ^ 2
    have hH_cont : Continuous H := by
      have hins1 : Continuous (fun q : ℝ × (Fin m → ℝ) ↦
          Fin.insertNth (α := fun _ ↦ ℝ) i q.1 q.2) :=
        continuous_pi fun j ↦ by
          refine Fin.succAboveCases i
            (by simp only [Fin.insertNth_apply_same]; exact continuous_fst)
            (fun k ↦ ?_) j
          simp only [Fin.insertNth_apply_succAbove]
          exact (continuous_apply k).comp continuous_snd
      have hins2 : Continuous (fun q : ℝ × (Fin m → ℝ) ↦
          Fin.insertNth (α := fun _ ↦ ℝ) i (-q.1) q.2) :=
        continuous_pi fun j ↦ by
          refine Fin.succAboveCases i
            (by simp only [Fin.insertNth_apply_same]; exact continuous_fst.neg)
            (fun k ↦ ?_) j
          simp only [Fin.insertNth_apply_succAbove]
          exact (continuous_apply k).comp continuous_snd
      exact ((hf_cont.comp hins1).sub (hf_cont.comp hins2)).pow 2
    have hH_lin :
        ∫⁻ q, ENNReal.ofReal (H q) ∂(μ₁.prod μ_rest) ≤
          ENNReal.ofReal (4 * ∫ z, (df i z) ^ 2 ∂μZ) := by
      rw [lintegral_prod _ hH_cont.measurable.ennreal_ofReal.aemeasurable,
        lintegral_lintegral_swap hH_cont.measurable.ennreal_ofReal.aemeasurable]
      have hinner_lin : ∀ᵐ w ∂μ_rest,
          ∫⁻ t, ENNReal.ofReal (H (t, w)) ∂μ₁ ≤
            ∫⁻ t, ENNReal.ofReal (4 * G (t, w)) ∂μ₁ := by
        filter_upwards [h1d, hslice_int] with w ⟨hw_int, hw_le⟩ hw_df_int
        rw [← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all μ₁ fun _ ↦ sq_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal (hw_df_int.const_mul 4)
            (ae_of_all μ₁ fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)),
          integral_const_mul]
        exact ENNReal.ofReal_le_ofReal hw_le
      have hmeas4 : Measurable (fun q : ℝ × (Fin m → ℝ) ↦ ENNReal.ofReal (4 * G q)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (((hdf_cont i).pow 2).measurable.comp e.measurable))
      calc ∫⁻ w, ∫⁻ t, ENNReal.ofReal (H (t, w)) ∂μ₁ ∂μ_rest
          ≤ ∫⁻ w, ∫⁻ t, ENNReal.ofReal (4 * G (t, w)) ∂μ₁ ∂μ_rest :=
            lintegral_mono_ae hinner_lin
        _ = ∫⁻ q, ENNReal.ofReal (4 * G q) ∂(μ₁.prod μ_rest) := by
            have hmeas4_swap : AEMeasurable
                (Function.uncurry fun w t ↦ ENNReal.ofReal (4 * G (t, w))) (μ_rest.prod μ₁) :=
              (hmeas4.comp measurable_swap).aemeasurable
            rw [lintegral_lintegral_swap hmeas4_swap, ← lintegral_prod _ hmeas4.aemeasurable]
        _ = ENNReal.ofReal (4 * ∫ z, (df i z) ^ 2 ∂μZ) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hdf_prod.const_mul 4)
              (ae_of_all _ fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)),
              integral_const_mul,
              he_mp.integral_comp' (fun z ↦ (df i z) ^ 2)]
    have hH_int : Integrable H (μ₁.prod μ_rest) := by
      refine ⟨hH_cont.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      have hnorm : (fun q ↦ ‖H q‖ₑ) = fun q ↦ ENNReal.ofReal (H q) := by
        ext q
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      rw [hnorm]
      exact hH_lin.trans_lt ENNReal.ofReal_lt_top
    have hlhs_int : Integrable (fun z ↦ (f z - f (Function.update z i (-z i))) ^ 2) μZ := by
      have hcomp := (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hH_int
      refine hcomp.congr (ae_of_all μZ fun z ↦ ?_)
      have hsymm : e (e.symm z) = z := e.apply_symm_apply z
      have hfirst : (e.symm z).1 = z i := by
        have h := congrFun hsymm i
        simpa [he_apply] using h
      dsimp [H, Function.comp_def]
      rw [← he_apply, hsymm, hfirst, ← hupd_ins (e.symm z).1 (-z i) (e.symm z).2, ← he_apply, hsymm]
    refine ⟨hlhs_int, ?_⟩
    have hlhs_eq :
        ∫ z, (f z - f (Function.update z i (-z i))) ^ 2 ∂μZ = ∫ q, H q ∂(μ₁.prod μ_rest) := by
      rw [← he_mp.integral_comp' (fun z ↦ (f z - f (Function.update z i (-z i))) ^ 2)]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp [H, Function.comp_def]
      rw [he_apply, Fin.insertNth_apply_same, hupd_ins]
    have hH_ofReal :
        ENNReal.ofReal (∫ q, H q ∂(μ₁.prod μ_rest)) =
          ∫⁻ q, ENNReal.ofReal (H q) ∂(μ₁.prod μ_rest) :=
      ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [hlhs_eq]
    rw [← hH_ofReal] at hH_lin
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hH_lin

/-- **Sign-flipping analogue of the Gaussian Poincaré inequality** (lines 90--102 of
`Efron-Stein.tex`): for i.i.d. `Z_i ~ N(0, 1)`, i.i.d.
`B_i ~ signFlipMeasure p` (`0 ≤ p ≤ 1`) independent of `Z`, `Y_i = B_i Z_i`, and `f : ℝ^n → ℝ`
with continuous partial derivatives `df i` in `L^2(N(0, I_n))`,
`E[(f(Z) - f(Y))^2] ≤ 4 (1 - p) ∑_i E[(∂_i f(Z))^2]`. -/
theorem gaussian_signFlip_poincare {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z B : Fin n → Ω → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hZ : ∀ i, AEMeasurable (Z i) P) (hB : ∀ i, AEMeasurable (B i) P)
    (hZ_ind : iIndepFun Z P) (hZ_law : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (hB_ind : iIndepFun B P) (hB_law : ∀ i, P.map (B i) = signFlipMeasure p)
    (hZB : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ B i ω) P)
    {f : (Fin n → ℝ) → ℝ} {df : Fin n → (Fin n → ℝ) → ℝ}
    (hdf : ∀ i z, HasDerivAt (fun t ↦ f (Function.update z i t)) (df i z) (z i))
    (hdf_cont : ∀ i, Continuous (df i))
    (hdf_int : ∀ i, Integrable (fun z ↦ (df i z) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :
    ∫ ω, (hybridInterp f Z (fun i ω ↦ B i ω * Z i ω) (Fin.last n) ω -
        hybridInterp f Z (fun i ω ↦ B i ω * Z i ω) 0 ω) ^ 2 ∂P ≤
      4 * (1 - p) * ∑ i : Fin n, ∫ ω, (df i (fun j ↦ Z j ω)) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hZ_ind.isProbabilityMeasure
  have hf_cont : Continuous f := continuous_of_hasDerivAt_update hdf hdf_cont
  have hf_meas : Measurable f := hf_cont.measurable
  let Y : Fin n → Ω → ℝ := fun i ω ↦ B i ω * Z i ω
  have hY : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hB i).mul (hZ i)
  have hexch : ∀ i, IsExchangeablePair (Z i) (Y i) P := fun i ↦
    isExchangeablePair_gaussian_signFlip hp0 hp1 (hZ i) (hB i) (hZ_law i) (hB_law i)
      (hZB.comp (measurable_pi_apply i) (measurable_pi_apply i))
  have hpairs_ind : iIndepFun (fun i ω ↦ (Z i ω, Y i ω)) P := by
    have hraw := iIndepFun_pairs_of_indepFun₀ hZ hB hZ_ind hB_ind hZB
    exact hraw.comp (fun _ (q : ℝ × ℝ) ↦ (q.1, q.2 * q.1))
      (fun _ ↦ measurable_fst.prodMk (measurable_snd.mul measurable_fst))
  have hcoord_bound := fun i ↦
    gaussian_pi_coord_flip_bound hf_cont hdf hdf_cont i (hdf_int i)
  have hstep_int : ∀ i : Fin n,
      Integrable (fun ω ↦ (hybridInterp f Z Y i.succ ω - hybridInterp f Z Y i.castSucc ω) ^ 2) P :=
    fun i ↦ integrable_gaussian_signFlip_step hp0 hp1 hZ hB hZ_ind hZ_law hB_ind hB_law hZB
      hf_meas i (hcoord_bound i).1
  have hES := efronStein_exchangeable hZ hY hexch hpairs_ind hf_meas hstep_int
  have hZ_vec_law : P.map (fun ω j ↦ Z j ω) = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
    rw [hZ_ind.map_fun_eq_pi_map hZ]
    simp only [hZ_law]
  have hZ_vec_ae : AEMeasurable (fun ω j ↦ Z j ω) P := aemeasurable_pi_iff.mpr hZ
  have hterm : ∀ i : Fin n,
      ∫ ω, (hybridInterp f Z Y i.succ ω - hybridInterp f Z Y i.castSucc ω) ^ 2 ∂P ≤
        4 * (1 - p) * ∫ ω, (df i (fun j ↦ Z j ω)) ^ 2 ∂P := by
    intro i
    rw [integral_gaussian_signFlip_step hp0 hp1 hZ hB hZ_ind hZ_law hB_ind hB_law hZB hf_meas i
      (hcoord_bound i).1]
    have hrew_lhs :
        ∫ ω, (f (fun j ↦ Z j ω) - f (Function.update (fun j ↦ Z j ω) i (-Z i ω))) ^ 2 ∂P =
          ∫ z, (f z - f (Function.update z i (-z i))) ^ 2 ∂
            (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
      have hm : Measurable (fun z : Fin n → ℝ ↦ (f z - f (Function.update z i (-z i))) ^ 2) :=
        ((hf_cont.sub (hf_cont.comp (continuous_pi fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [continuous_apply]
          · simp [Function.update_of_ne hji, continuous_apply]))).pow 2).measurable
      rw [← hZ_vec_law, integral_map hZ_vec_ae hm.aestronglyMeasurable]
    have hrew_rhs :
        ∫ ω, (df i (fun j ↦ Z j ω)) ^ 2 ∂P =
          ∫ z, (df i z) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
      rw [← hZ_vec_law]
      exact (integral_map hZ_vec_ae ((hdf_cont i).measurable.pow_const 2).aestronglyMeasurable).symm
    rw [hrew_lhs, hrew_rhs]
    calc (1 - p) * ∫ z, (f z - f (Function.update z i (-z i))) ^ 2 ∂
            (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        ≤ (1 - p) * (4 * ∫ z, (df i z) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
          mul_le_mul_of_nonneg_left (hcoord_bound i).2 (sub_nonneg.mpr hp1)
      _ = 4 * (1 - p) * ∫ z, (df i z) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
          ring
  calc ∫ ω, (hybridInterp f Z Y (Fin.last n) ω - hybridInterp f Z Y 0 ω) ^ 2 ∂P
      ≤ ∑ i : Fin n, ∫ ω, (hybridInterp f Z Y i.succ ω - hybridInterp f Z Y i.castSucc ω) ^ 2 ∂P :=
        hES
    _ ≤ ∑ i : Fin n, 4 * (1 - p) * ∫ ω, (df i (fun j ↦ Z j ω)) ^ 2 ∂P :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 4 * (1 - p) * ∑ i : Fin n, ∫ ω, (df i (fun j ↦ Z j ω)) ^ 2 ∂P :=
        (Finset.mul_sum _ _ _).symm

end MultivariatePoincare

/-! ### 5. Sharpness and Non-Vacuity Witness -/

section Witness

/-- Concrete sharpness and non-vacuity witness for
`Papers.arxiv_2605_05388.gaussian_signFlip_poincare` on `(Fin 2 → ℝ) × (Fin 2 → ℝ)` with
`p = 1 / 3` and `f z = z 0 + z 1`, attaining equality `16 / 3 = 16 / 3`. -/
theorem exists_gaussian_signFlip_poincare_witness :
    ∃ (P : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Z B : Fin 2 → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
      (f : (Fin 2 → ℝ) → ℝ) (df : Fin 2 → (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun Z P ∧ (∀ i, P.map (Z i) = gaussianReal 0 1) ∧
      iIndepFun B P ∧ (∀ i, P.map (B i) = signFlipMeasure (1 / 3)) ∧
      IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ B i ω) P ∧
      (∀ i z, HasDerivAt (fun t ↦ f (Function.update z i t)) (df i z) (z i)) ∧
      (∀ i, Continuous (df i)) ∧
      (∀ i, Integrable (fun z ↦ (df i z) ^ 2) (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) ∧
      (∫ ω, (hybridInterp f Z (fun i ω ↦ B i ω * Z i ω) (Fin.last 2) ω -
        hybridInterp f Z (fun i ω ↦ B i ω * Z i ω) 0 ω) ^ 2 ∂P = 16 / 3) ∧
      (4 * (1 - (1 / 3 : ℝ)) * ∑ i : Fin 2, ∫ ω, (df i (fun j ↦ Z j ω)) ^ 2 ∂P = 16 / 3) := by
  have hp0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hp1 : (1 / 3 : ℝ) ≤ 1 := by norm_num
  have : IsProbabilityMeasure (signFlipMeasure (1 / 3)) :=
    isProbabilityMeasure_signFlipMeasure hp0 hp1
  let μZ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let μB : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ signFlipMeasure (1 / 3)
  let P : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := μZ.prod μB
  let Z : Fin 2 → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ := fun i ω ↦ ω.1 i
  let B : Fin 2 → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ := fun i ω ↦ ω.2 i
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 + z 1
  let df : Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 1
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hB_meas : ∀ i, Measurable (B i) := fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hZ_law : ∀ i, P.map (Z i) = gaussianReal 0 1 := by
    intro i
    have hcomp : Z i = (fun z : Fin 2 → ℝ ↦ z i) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).map_eq
  have hB_law : ∀ i, P.map (B i) = signFlipMeasure (1 / 3) := by
    intro i
    have hcomp : B i = (fun b : Fin 2 → ℝ ↦ b i) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval (fun _ : Fin 2 ↦ signFlipMeasure (1 / 3)) i).map_eq
  have hZ_ind : iIndepFun Z P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hZ_meas i).aemeasurable]
    have hfst : (fun ω i ↦ Z i ω) = Prod.fst := rfl
    rw [hfst, Measure.map_fst_prod, measure_univ, one_smul]
    simp only [hZ_law]
    rfl
  have hB_ind : iIndepFun B P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hB_meas i).aemeasurable]
    have hsnd : (fun ω i ↦ B i ω) = Prod.snd := rfl
    rw [hsnd, Measure.map_snd_prod, measure_univ, one_smul]
    simp only [hB_law]
    rfl
  have hZB : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ B i ω) P :=
    indepFun_prod measurable_id measurable_id
  have hdf : ∀ i z, HasDerivAt (fun t ↦ f (Function.update z i t)) (df i z) (z i) := by
    intro i z
    fin_cases i
    · simpa [f, df] using (hasDerivAt_id (z 0)).add_const (z 1)
    · simpa [f, df] using (hasDerivAt_id (z 1)).const_add (z 0)
  have hdf_cont : ∀ i, Continuous (df i) := fun _ ↦ continuous_const
  have hdf_int : ∀ i, Integrable (fun z ↦ (df i z) ^ 2) μZ := by
    intro _
    change Integrable (fun _ : Fin 2 → ℝ ↦ (1 : ℝ) ^ 2) μZ
    exact integrable_const _
  have hZ_mean : ∀ i : Fin 2, ∫ z : Fin 2 → ℝ, z i ∂μZ = 0 := by
    intro i
    rw [show (∫ z : Fin 2 → ℝ, z i ∂μZ) = ∫ x : ℝ, x ∂(μZ.map fun z : Fin 2 → ℝ ↦ z i) from
      (integral_map (measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) i).aemeasurable
        measurable_id.aestronglyMeasurable).symm,
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).map_eq,
      integral_id_gaussianReal]
  have hZ_sq : ∀ i : Fin 2, ∫ z : Fin 2 → ℝ, (z i) ^ 2 ∂μZ = 1 := by
    intro i
    have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    simp only [sub_zero, NNReal.coe_one] at hvar
    rw [show (∫ z : Fin 2 → ℝ, (z i) ^ 2 ∂μZ) =
        ∫ x : ℝ, x ^ 2 ∂(μZ.map fun z : Fin 2 → ℝ ↦ z i) from
      (integral_map (measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) i).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm,
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).map_eq, hvar]
  have hZ_int_sq : ∀ i : Fin 2, Integrable (fun z : Fin 2 → ℝ ↦ (z i) ^ 2) μZ := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i
    have h1d : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
    exact hmp.integrable_comp_of_integrable h1d
  have hZ_prod_int : ∫ z : Fin 2 → ℝ, z 0 * z 1 ∂μZ = 0 := by
    have hind01 : IndepFun (fun z : Fin 2 → ℝ ↦ z 0) (fun z : Fin 2 → ℝ ↦ z 1) μZ :=
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1)
        (fun _ ↦ measurable_id.aemeasurable)).indepFun (by decide : (0 : Fin 2) ≠ 1)
    have hm := hind01.integral_mul_eq_mul_integral
      ((measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) 0).aestronglyMeasurable)
      ((measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) 1).aestronglyMeasurable)
    dsimp only [Pi.mul_apply] at hm
    rw [hm, hZ_mean 0, zero_mul]
  have hZ_prod_integrable : Integrable (fun z : Fin 2 → ℝ ↦ z 0 * z 1) μZ := by
    have hind01 : IndepFun (fun z : Fin 2 → ℝ ↦ z 0) (fun z : Fin 2 → ℝ ↦ z 1) μZ :=
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1)
        (fun _ ↦ measurable_id.aemeasurable)).indepFun (by decide : (0 : Fin 2) ≠ 1)
    have h1d : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 1).integrable le_rfl
    have h0 : Integrable (fun z : Fin 2 → ℝ ↦ z 0) μZ :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).integrable_comp_of_integrable
        h1d
    have h1 : Integrable (fun z : Fin 2 → ℝ ↦ z 1) μZ :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1).integrable_comp_of_integrable
        h1d
    exact hind01.integrable_mul h0 h1
  have hB_sq : ∀ i : Fin 2, ∫ b : Fin 2 → ℝ, (1 - b i) ^ 2 ∂μB = 8 / 3 := by
    intro i
    rw [show (∫ b : Fin 2 → ℝ, (1 - b i) ^ 2 ∂μB) =
        ∫ x : ℝ, (1 - x) ^ 2 ∂(μB.map fun b : Fin 2 → ℝ ↦ b i) from
      (integral_map (measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) i).aemeasurable
        ((measurable_const.sub measurable_id).pow_const 2).aestronglyMeasurable).symm,
      (measurePreserving_eval (fun _ : Fin 2 ↦ signFlipMeasure (1 / 3)) i).map_eq,
      integral_signFlipMeasure hp0 hp1]
    norm_num
  have hB_int : ∀ (g : (Fin 2 → ℝ) → ℝ), Continuous g → Integrable g μB := by
    intro g hg
    have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 2 ↦ ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)) :=
      isCompact_univ_pi fun _ ↦ Set.Finite.isCompact (by simp)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
    refine (integrable_const (max M 0)).mono' hg.aestronglyMeasurable ?_
    have hae : ∀ᵐ b ∂μB, ∀ j : Fin 2, b j = 1 ∨ b j = -1 := by
      rw [ae_all_iff]
      intro j
      exact ae_eq_one_or_eq_neg_one_of_map_eq_signFlipMeasure
        (measurable_pi_apply j).aemeasurable
        (measurePreserving_eval (fun _ : Fin 2 ↦ signFlipMeasure (1 / 3)) j).map_eq
    filter_upwards [hae] with b hb
    have hb_mem : b ∈ Set.pi Set.univ fun _ : Fin 2 ↦ ({(-1 : ℝ), (1 : ℝ)} : Set ℝ) := by
      intro j _
      rcases hb j with hj | hj <;> simp [hj]
    exact (hM b hb_mem).trans (le_max_left _ _)
  have hLHS :
      ∫ ω, (hybridInterp f Z (fun i ω ↦ B i ω * Z i ω) (Fin.last 2) ω -
        hybridInterp f Z (fun i ω ↦ B i ω * Z i ω) 0 ω) ^ 2 ∂P = 16 / 3 := by
    have hrew : (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (hybridInterp f Z (fun i ω ↦ B i ω * Z i ω) (Fin.last 2) ω -
          hybridInterp f Z (fun i ω ↦ B i ω * Z i ω) 0 ω) ^ 2) =
        fun q ↦ (1 - q.2 0) ^ 2 * (q.1 0) ^ 2 +
          2 * ((1 - q.2 0) * (1 - q.2 1)) * (q.1 0 * q.1 1) +
          (1 - q.2 1) ^ 2 * (q.1 1) ^ 2 := by
      ext q
      simp only [hybridInterp_last, hybridInterp_zero, f, Z, B]
      ring
    rw [hrew]
    have h1 : Integrable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (1 - q.2 0) ^ 2 * (q.1 0) ^ 2) P :=
      ((hZ_int_sq 0).mul_prod (hB_int (fun b : Fin 2 → ℝ ↦ (1 - b 0) ^ 2) (by fun_prop))).congr
        (ae_of_all P fun q ↦ mul_comm _ _)
    have h2 : Integrable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        2 * ((1 - q.2 0) * (1 - q.2 1)) * (q.1 0 * q.1 1)) P := by
      have h := hZ_prod_integrable.mul_prod
        (hB_int (fun b : Fin 2 → ℝ ↦ 2 * ((1 - b 0) * (1 - b 1))) (by fun_prop))
      refine h.congr (ae_of_all P fun q ↦ ?_)
      dsimp
      ring
    have h3 : Integrable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (1 - q.2 1) ^ 2 * (q.1 1) ^ 2) P :=
      ((hZ_int_sq 1).mul_prod (hB_int (fun b : Fin 2 → ℝ ↦ (1 - b 1) ^ 2) (by fun_prop))).congr
        (ae_of_all P fun q ↦ mul_comm _ _)
    rw [integral_add
        (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          (1 - q.2 0) ^ 2 * (q.1 0) ^ 2 + 2 * ((1 - q.2 0) * (1 - q.2 1)) * (q.1 0 * q.1 1))
        (g := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (1 - q.2 1) ^ 2 * (q.1 1) ^ 2)
        (h1.add h2) h3,
      integral_add
        (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (1 - q.2 0) ^ 2 * (q.1 0) ^ 2)
        (g := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          2 * ((1 - q.2 0) * (1 - q.2 1)) * (q.1 0 * q.1 1))
        h1 h2,
      show (∫ q : (Fin 2 → ℝ) × (Fin 2 → ℝ), (1 - q.2 0) ^ 2 * (q.1 0) ^ 2 ∂P) =
        (∫ z : Fin 2 → ℝ, (z 0) ^ 2 ∂μZ) * (∫ b : Fin 2 → ℝ, (1 - b 0) ^ 2 ∂μB) by
        rw [← integral_prod_mul (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2) (fun b : Fin 2 → ℝ ↦ (1 - b 0) ^ 2)]
        congr 1 with q
        ring,
      show (∫ q : (Fin 2 → ℝ) × (Fin 2 → ℝ), (1 - q.2 1) ^ 2 * (q.1 1) ^ 2 ∂P) =
        (∫ z : Fin 2 → ℝ, (z 1) ^ 2 ∂μZ) * (∫ b : Fin 2 → ℝ, (1 - b 1) ^ 2 ∂μB) by
        rw [← integral_prod_mul (fun z : Fin 2 → ℝ ↦ (z 1) ^ 2) (fun b : Fin 2 → ℝ ↦ (1 - b 1) ^ 2)]
        congr 1 with q
        ring,
      show (∫ q : (Fin 2 → ℝ) × (Fin 2 → ℝ),
          2 * ((1 - q.2 0) * (1 - q.2 1)) * (q.1 0 * q.1 1) ∂P) =
        (∫ z : Fin 2 → ℝ, z 0 * z 1 ∂μZ) *
          (∫ b : Fin 2 → ℝ, 2 * ((1 - b 0) * (1 - b 1)) ∂μB) by
        rw [← integral_prod_mul (fun z : Fin 2 → ℝ ↦ z 0 * z 1)
          (fun b : Fin 2 → ℝ ↦ 2 * ((1 - b 0) * (1 - b 1)))]
        congr 1 with q
        ring,
      hZ_sq 0, hZ_sq 1, hZ_prod_int, hB_sq 0, hB_sq 1]
    norm_num
  have hRHS :
      4 * (1 - (1 / 3 : ℝ)) * ∑ i : Fin 2, ∫ ω, (df i (fun j ↦ Z j ω)) ^ 2 ∂P = 16 / 3 := by
    simp [df]
    norm_num
  exact ⟨P, Z, B, f, df, inferInstance, hZ_ind, hZ_law, hB_ind, hB_law, hZB,
    hdf, hdf_cont, hdf_int, hLHS, hRHS⟩

end Witness

end Papers.arxiv_2605_05388
