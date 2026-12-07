module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.TruncatedGaussianComparison
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Sub-Gaussian Truncated Features and Sub-Exponential Cross-Moments

Sub-Gaussian feature properties, the truncated regression joint distribution, and sub-exponential
cross-product bounds for *Linear Regression with Unknown Truncation Beyond Gaussian Features*
(`arXiv:2602.12534v2`):

1. **Orlicz--Luxemburg bridges & moment bounds (`asmp:moments`)**: `HasFeatureMomentBounds`.
2. **Sub-Gaussianity of truncated features (`lem:truncatedXSubgaussianity`)**.
3. **Truncated regression joint law (`def:truncatedRegression`)**: `truncatedNormalKernel`,
   `truncatedModelMeasure`.
4. **Sub-exponential concentration of $y \cdot x$ (`lem:untruncatedSubExp`,
   `lem:truncatedSubExp`)**.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2602_12534
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Orlicz--Luxemburg bridges and sub-Gaussian moment bounds -/
section OrliczBridgeAndMoments

/-- Exact identification of `eOrliczPsiNorm α` with `MeasureTheory.eLuxemburgNorm (expPowerYoung α)`
for real-valued random variables. -/
theorem eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung (α : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) :
    eOrliczPsiNorm α X μ = MeasureTheory.eLuxemburgNorm (expPowerYoung α) X μ :=
  eOrliczPsiNorm_eq_eLuxemburgNorm_psiOrlicz α X μ

/-- Exact identification of `psiOrliczNorm α` with `orliczPsiNorm α`. -/
theorem psiOrliczNorm_eq_orliczPsiNorm (α : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) : psiOrliczNorm α X μ = orliczPsiNorm α X μ := by
  rw [psiOrliczNorm_def, orliczPsiNorm_def, eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung]

/-- Pushforward invariance of `eOrliczPsiNorm` under `HasLaw`. -/
theorem eOrliczPsiNorm_comp_eq_of_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {μ : Measure Ω'} {X : Ω → Ω'} (hX : HasLaw X μ P)
    (α : ℝ) {g : Ω' → ℝ} (hg : Measurable g) :
    eOrliczPsiNorm α (fun ω ↦ g (X ω)) P = eOrliczPsiNorm α g μ := by
  simp only [eOrliczPsiNorm_def]; refine iInf_congr fun c ↦ iInf_congr fun _ ↦ ?_
  have hm : Measurable (fun y ↦ ENNReal.ofReal (psiOrlicz α (|g y| / (c : ℝ)))) :=
    (((continuous_abs.div_const (c : ℝ)).measurable.comp hg).pow_const α |>.exp.sub
      measurable_const).ennreal_ofReal
  simp_rw [(lintegral_map' hm.aemeasurable hX.aemeasurable).symm.trans (by rw [hX.map_eq])]

/-- Pushforward invariance of `psiOrliczNorm` and `MemOrliczPsi` under `HasLaw`. -/
theorem psiOrliczNorm_comp_eq_of_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {μ : Measure Ω'} {X : Ω → Ω'} (hX : HasLaw X μ P)
    (α : ℝ) {g : Ω' → ℝ} (hg : Measurable g) :
    (MemOrliczPsi α (fun ω ↦ g (X ω)) P ↔ MemOrliczPsi α g μ) ∧
      psiOrliczNorm α (fun ω ↦ g (X ω)) P = psiOrliczNorm α g μ := by
  simp only [memOrliczPsi_iff, psiOrliczNorm_def, eOrliczPsiNorm_comp_eq_of_hasLaw hX α hg,
    and_self]

private lemma integrable_euclideanSpace_of_inner_single {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Euc d}
    (hf : ∀ i : Fin d, Integrable (fun ω ↦ ⟪EuclideanSpace.single i (1 : ℝ), f ω⟫_ℝ) μ) :
    Integrable f μ := by
  have hs : ∀ (ω : Ω) (j : Fin d) (s : Finset (Fin d)), (∑ i ∈ s, ⟪EuclideanSpace.single i
      (1 : ℝ), f ω⟫_ℝ • EuclideanSpace.single i (1 : ℝ)).ofLp j = ∑ i ∈ s,
      (⟪EuclideanSpace.single i 1, f ω⟫_ℝ • EuclideanSpace.single i (1 : ℝ)).ofLp j :=
    fun _ _ s ↦ s.induction_on (by simp) fun _ _ ha ih ↦ by simp [Finset.sum_insert ha, ih]
  rw [show f = fun ω ↦ ∑ i, ⟪EuclideanSpace.single i (1 : ℝ), f ω⟫_ℝ • EuclideanSpace.single i 1
    by ext ω j; rw [hs]; simp [EuclideanSpace.inner_single_left, PiLp.single_apply]]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).smul_const _

private lemma inner_integral_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Euc d} (hf : Integrable f μ) (v : Euc d) :
    ⟪v, ∫ ω, f ω ∂μ⟫_ℝ = ∫ ω, ⟪v, f ω⟫_ℝ ∂μ := by
  have hc := (innerSL ℝ v).integral_comp_comm hf
  dsimp only [Function.comp_def, innerSL_apply_apply] at hc; exact hc.symm

private lemma integral_pow_two_mul_le {d m : ℕ} (hm_pos : 0 < m) {D : Measure (Euc d)}
    [IsProbabilityMeasure D] {Z : Euc d → ℝ} (hZ : AEStronglyMeasurable Z D)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) Z D ≠ ∞) {σ : ℝ}
    (horl : orliczPsiNorm 2 Z D ≤ σ) : MemLp Z ((2 * m : ℕ) : ℝ≥0∞) D ∧
    ∫ x, Z x ^ (2 * m) ∂D ≤ 2 * Real.Gamma ((m : ℝ) + 1) * σ ^ (2 * m) := by
  have hk0 : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.mpr (by positivity)
  obtain ⟨hm, hmom⟩ := rpow_integral_norm_rpow_le_mul_orliczPsiNorm_two hZ hk0 hfin
  have hnn : 0 ≤ ∫ x, ‖Z x‖ ^ ((2 * m : ℕ) : ℝ) ∂D := integral_nonneg fun _ ↦ by positivity
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hmom (2 * m)
  rw [show ((2 * m : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 1 by push_cast; ring, ← Real.rpow_natCast,
    ← Real.rpow_mul hnn, one_div_mul_cancel hk0.ne', Real.rpow_one, mul_pow, mul_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast
    ((Real.Gamma _) ^ _), ← Real.rpow_mul (Real.Gamma_pos_of_pos (by positivity)).le,
    one_div_mul_cancel hk0.ne', Real.rpow_one, Real.rpow_one] at hp
  have heq : ∫ x, ‖Z x‖ ^ ((2 * m : ℕ) : ℝ) ∂D = ∫ x, Z x ^ (2 * m) ∂D := integral_congr_ae
    (ae_of_all D fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul])
  exact ⟨by simpa using hm, (heq ▸ hp).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (orliczPsiNorm_nonneg _ _ _) horl _) (by positivity))⟩

/-- **Sub-Gaussian to Moment Bounds (`asmp:moments`, `main.tex` L1491--1492)**: If
$x \sim \mathcal{D}$ is $\sigma$-sub-Gaussian (`IsSubGaussianFeature D σ`) and
$\|\mathbb{E}_{\mathcal{D}}[x]\|_2 \le \beta$, then $\mathcal{D}$ satisfies
`HasFeatureMomentBounds D (2 * (σ + β)) (3 * (σ + β))`. -/
theorem IsSubGaussianFeature.hasFeatureMomentBounds {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D] {σ β : ℝ}
    (hsg : IsSubGaussianFeature D σ) (hβ : ‖∫ x, x ∂D‖ ≤ β) :
    HasFeatureMomentBounds D (2 * (σ + β)) (3 * (σ + β)) := by
  set μ := ∫ x, x ∂D; have hσ0 := zero_le_one.trans hsg.1; have hβ0 := (norm_nonneg μ).trans hβ
  have hunit : ∀ v : Euc d, ‖v‖ = 1 → MemLp (fun x ↦ ⟪x, v⟫_ℝ) 2 D ∧
      MemLp (fun x ↦ ⟪x, v⟫_ℝ) 4 D ∧ ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂D ≤ (2 * (σ + β)) ^ 2 ∧
      ∫ x, ⟪x, v⟫_ℝ ^ 4 ∂D ≤ (3 * (σ + β)) ^ 4 := fun v hv ↦ by
    set Z := fun x ↦ ⟪x - μ, v⟫_ℝ; have hZ_m : AEStronglyMeasurable Z D :=
      ((continuous_id.sub continuous_const).inner continuous_const).aestronglyMeasurable
    have hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) Z D ≠ ∞ :=
      eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung 2 Z D ▸ (hsg.2.2 v hv).1
    have horl : orliczPsiNorm 2 Z D ≤ σ := psiOrliczNorm_eq_orliczPsiNorm 2 Z D ▸ (hsg.2.2 v hv).2
    obtain ⟨hm2, hmom2⟩ := integral_pow_two_mul_le (m := 1) one_pos hZ_m hfin horl
    obtain ⟨hm4, hmom4⟩ := integral_pow_two_mul_le (m := 2) zero_lt_two hZ_m hfin horl
    have hm2' : MemLp Z 2 D := (by simpa using hm2); have hm4' : MemLp Z 4 D := (by simpa using hm4)
    have hg1 : Real.Gamma ((1 : ℕ) + 1 : ℝ) = 1 := (by rw [Real.Gamma_nat_eq_factorial]; norm_num)
    have hg2 : Real.Gamma ((2 : ℕ) + 1 : ℝ) = 2 := (by rw [Real.Gamma_nat_eq_factorial]; norm_num)
    rw [hg1, show 2 * 1 = 2 by rfl, mul_one] at hmom2
    rw [hg2, show 2 * 2 = 4 by rfl, show (2 : ℝ) * 2 = 4 by norm_num] at hmom4
    have hpt : ∀ x, ⟪x, v⟫_ℝ = Z x + ⟪μ, v⟫_ℝ := fun x ↦ by simp [Z, inner_sub_left]
    have hμv : |⟪μ, v⟫_ℝ| ≤ β := (abs_real_inner_le_norm μ v).trans (by simpa [hv] using hβ)
    have hμv2 : ⟪μ, v⟫_ℝ ^ 2 ≤ β ^ 2 := sq_abs ⟪μ, v⟫_ℝ ▸ pow_le_pow_left₀ (abs_nonneg _) hμv 2
    have hμv4 : ⟪μ, v⟫_ℝ ^ 4 ≤ β ^ 4 := by nlinarith [hμv2, sq_nonneg ⟪μ, v⟫_ℝ, sq_nonneg β]
    have hInt4 : ∀ {f : Euc d → ℝ}, MemLp f 4 D → Integrable (fun x ↦ f x ^ 4) D := fun hf ↦
      (hf.integrable_norm_rpow (by norm_num) (by simp)).congr (ae_of_all D fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by
          norm_num, Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
    refine ⟨funext hpt ▸ hm2'.add (memLp_const _), funext hpt ▸ hm4'.add (memLp_const _), ?_, ?_⟩
    · have hm := integral_mono (hm2'.add (memLp_const ⟪μ, v⟫_ℝ)).integrable_sq
        ((hm2'.integrable_sq.const_mul 2).add (integrable_const (2 * ⟪μ, v⟫_ℝ ^ 2)))
        fun x ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (Z x - ⟪μ, v⟫_ℝ)]
      dsimp only [Pi.add_apply] at hm; rw [integral_add (hm2'.integrable_sq.const_mul 2)
        (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at hm
      rw [integral_congr_ae (ae_of_all _ fun x ↦ congrArg (· ^ 2) (hpt x))]
      have hexp2 : (2 * (σ + β)) ^ 2 = 4 * σ ^ 2 + 2 * β ^ 2 + (8 * σ * β + 2 * β ^ 2) := by ring
      linarith [hm, hmom2, hμv2, hexp2, mul_nonneg hσ0 hβ0, sq_nonneg β]
    · have hZ4 := hInt4 hm4'; have hm := integral_mono (hInt4 (hm4'.add (memLp_const ⟪μ, v⟫_ℝ)))
        ((hZ4.const_mul 8).add (integrable_const (8 * ⟪μ, v⟫_ℝ ^ 4))) fun x ↦ by
          dsimp only [Pi.add_apply]
          have h2 : (Z x + ⟪μ, v⟫_ℝ) ^ 2 ≤ 2 * (Z x ^ 2 + ⟪μ, v⟫_ℝ ^ 2) := by
            nlinarith [sq_nonneg (Z x - ⟪μ, v⟫_ℝ)]
          nlinarith [pow_le_pow_left₀ (sq_nonneg _) h2 2, sq_nonneg (Z x ^ 2 - ⟪μ, v⟫_ℝ ^ 2)]
      dsimp only [Pi.add_apply] at hm; rw [integral_add (hZ4.const_mul 8) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul] at hm
      rw [integral_congr_ae (ae_of_all _ fun x ↦ congrArg (· ^ 4) (hpt x))]
      have hexp4 : (3 * (σ + β)) ^ 4 = 32 * σ ^ 4 + 8 * β ^ 4 + (49 * σ ^ 4 + 324 * σ ^ 3 * β +
          486 * σ ^ 2 * β ^ 2 + 324 * σ * β ^ 3 + 73 * β ^ 4) := by ring
      linarith [hm, hmom4, hμv4, hexp4, show 0 ≤ 49 * σ ^ 4 + 324 * σ ^ 3 * β +
        486 * σ ^ 2 * β ^ 2 + 324 * σ * β ^ 3 + 73 * β ^ 4 by positivity]
  have hscale : ∀ {p : ℝ≥0∞}, (∀ u : Euc d, ‖u‖ = 1 → MemLp (fun x ↦ ⟪x, u⟫_ℝ) p D) →
      ∀ v, MemLp (fun x ↦ ⟪x, v⟫_ℝ) p D := fun hp v ↦ by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0; rw [show (fun x : Euc d ↦ ⟪x, v⟫_ℝ) =
        fun x ↦ ‖v‖ * ⟪x, ‖v‖⁻¹ • v⟫_ℝ by ext x; simp [inner_smul_right]; field_simp [hn.ne']]
      exact (hp _ (by simp [norm_smul, inv_mul_cancel₀ hn.ne'])).const_mul ‖v‖
  refine ⟨by positivity, by positivity, hscale fun u hu ↦ (hunit u hu).1,
    hscale fun u hu ↦ (hunit u hu).2.1, fun v hv ↦ ⟨(hunit v hv).2.2.1, (hunit v hv).2.2.2⟩⟩

end OrliczBridgeAndMoments

/-! ### Section 2: Sub-Gaussianity of truncated features (`lem:truncatedXSubgaussianity`) -/
section TruncatedXSubgaussianity
variable {d : ℕ}

private lemma measurable_ennreal_exp_div_sq {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (c : ℝ) :
    Measurable (fun x ↦ ENNReal.ofReal (Real.exp ((|f x| / c) ^ (2 : ℝ)))) := by
  simp_rw [Real.rpow_two]; exact ((Real.continuous_exp.comp ((continuous_abs.div_const c).pow
    2)).measurable.comp hf).ennreal_ofReal

private lemma psiOrliczNorm_two_add_inner_const_le {ν : Measure (Euc d)} [IsProbabilityMeasure ν]
    {f : Euc d → ℝ} (hf_m : AEStronglyMeasurable f ν) (hf : MemOrliczPsi 2 f ν) {B R : ℝ}
    (hB : psiOrliczNorm 2 f ν ≤ B) {v y : Euc d} (hvy : |⟪v, y⟫_ℝ| ≤ R) : MemOrliczPsi 2
    (fun x ↦ f x + ⟪v, y⟫_ℝ) ν ∧ psiOrliczNorm 2 (fun x ↦ f x + ⟪v, y⟫_ℝ) ν ≤
      B + (1 / Real.sqrt (Real.log 2)) * R := by
  have hk : MemOrliczPsi 2 (fun _ : Euc d ↦ ⟪v, y⟫_ℝ) ν :=
    memOrliczPsi_iff.mpr (by rw [eOrliczPsiNorm_const zero_lt_two]; exact ENNReal.ofReal_ne_top)
  refine ⟨hf.add_of_one_le one_le_two hf_m aestronglyMeasurable_const hk,
    (psiOrliczNorm_add_le_of_one_le one_le_two hf_m aestronglyMeasurable_const hf hk).trans
      (add_le_add hB ?_)⟩
  rw [psiOrliczNorm_const zero_lt_two, ← Real.sqrt_eq_rpow, div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left hvy (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma psiOrliczNorm_two_inner_scale {ν : Measure (Euc d)} (g : Euc d → Euc d) {C : ℝ}
    (hunit : ∀ u : Euc d, ‖u‖ = 1 → MemOrliczPsi 2 (fun x ↦ ⟪u, g x⟫_ℝ) ν ∧
      psiOrliczNorm 2 (fun x ↦ ⟪u, g x⟫_ℝ) ν ≤ C) (v : Euc d) :
    MemOrliczPsi 2 (fun x ↦ ⟪v, g x⟫_ℝ) ν ∧ psiOrliczNorm 2 (fun x ↦ ⟪v, g x⟫_ℝ) ν ≤ ‖v‖ * C := by
  by_cases hv0 : v = 0
  · subst hv0; rw [show (fun x ↦ ⟪(0 : Euc d), g x⟫_ℝ) = 0 by ext; simp]; simp [memOrliczPsi_iff]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨hm_u, hle_u⟩ := hunit (‖v‖⁻¹ • v) (by simp [norm_smul, inv_mul_cancel₀ hn.ne'])
    rw [show (fun x ↦ ⟪v, g x⟫_ℝ) = fun x ↦ ‖v‖ * ⟪‖v‖⁻¹ • v, g x⟫_ℝ by
      ext x; simp [inner_smul_left]; field_simp [hn.ne']]
    exact ⟨hm_u.const_mul zero_lt_two ‖v‖, by
      rw [psiOrliczNorm_const_mul zero_lt_two, abs_of_pos hn]
      exact mul_le_mul_of_nonneg_left hle_u hn.le⟩

/-- **Lemma D.9 (`lem:truncatedXSubgaussianity`, centered at $\mu = \mathbb{E}_{\mathcal{D}}[x]$)**:
Under `HasSurvivalMass` and `IsSubGaussianFeature`, for any unit vector $v \in \mathbb{R}^d$,
$$\|\langle v, x - \mu \rangle\|_{\psi_2(\mathcal{D}_{\mathrm{obs}})}
  \le \sigma \sqrt{\frac{\log(2 / \alpha)}{\log 2}}.$$ -/
theorem psiOrliczNorm_two_sub_mean_obsFeatureMeasure_le_unit
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    let Dobs := obsFeatureMeasure D wStar SStar
    let μ := ∫ x, x ∂D
    MemOrliczPsi 2 (fun x ↦ ⟪v, x - μ⟫_ℝ) Dobs ∧
      psiOrliczNorm 2 (fun x ↦ ⟪v, x - μ⟫_ℝ) Dobs ≤
        σ * Real.sqrt (Real.log (2 / α) / Real.log 2) := by
  intro Dobs μ; have hZ_pos := hmass.expectedSurvivalProb_pos
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hS hZ_pos
  have hσ : 0 < σ := zero_lt_one.trans_le hsg.1; set σNN : ℝ≥0 := ⟨σ, hσ.le⟩
  obtain ⟨hmem_D, hle_D⟩ := hsg.2.2 v hv
  have hmeas_v : Measurable (fun x : Euc d ↦ ⟪v, x - μ⟫_ℝ) :=
    (innerSL ℝ v).continuous.measurable.comp (measurable_id.sub measurable_const)
  have hlint_D := (eOrliczPsiNorm_le_coe_iff_lintegral_exp_le_two zero_lt_two
    hmeas_v.aestronglyMeasurable hσ).mp (show eOrliczPsiNorm 2 (fun x ↦ ⟪v, x - μ⟫_ℝ) D ≤
      (σNN : ℝ≥0∞) by
      rw [show (fun x ↦ ⟪v, x - μ⟫_ℝ) = fun x ↦ ⟪x - μ, v⟫_ℝ from funext fun _ ↦
        real_inner_comm _ _, ← ENNReal.ofReal_toReal hmem_D, ← psiOrliczNorm_def,
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hle_D)
  have hexp_m := measurable_ennreal_exp_div_sq hmeas_v σ
  have hlint_obs : ∫⁻ x, ENNReal.ofReal (Real.exp ((|⟪v, x - μ⟫_ℝ| / σ) ^ (2 : ℝ))) ∂Dobs ≤
      ENNReal.ofReal (2 / α) := by
    dsimp only [Dobs]; rw [obsFeatureMeasure_def, lintegral_withDensity_eq_lintegral_mul D
      ((measurable_survivalProb wStar hS).div_const _).ennreal_ofReal hexp_m]
    refine (lintegral_mono fun x ↦ mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      ((div_le_div_of_nonneg_right (survivalProb_le_one x wStar SStar) hZ_pos.le).trans
        (one_div_le_one_div_of_le hmass.1 hmass.2.2))) zero_le).trans ?_
    rw [lintegral_const_mul _ hexp_m]; exact (mul_le_mul_of_nonneg_left hlint_D zero_le).trans_eq
      (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul
        (one_div_nonneg.mpr hmass.1.le), one_div_mul_eq_div])
  exact (psiOrliczNorm_le_of_lintegral_exp_le zero_lt_two hσ
    ((le_div_iff₀ hmass.1).mpr (by linarith [hmass.2.1])) hmeas_v.aestronglyMeasurable
    hlint_obs).imp id fun h ↦ h.trans_eq (by rw [← Real.sqrt_eq_rpow])

/-- **Lemma D.9 (`lem:truncatedXSubgaussianity`, uncentered, unit vector)**: Under
`HasSurvivalMass` and `IsSubGaussianFeature`, for any unit vector $v \in \mathbb{R}^d$,
$$\|\langle v, x \rangle\|_{\psi_2(\mathcal{D}_{\mathrm{obs}})}
  \le \sigma \sqrt{\frac{\log(2 / \alpha)}{\log 2}}
    + \frac{1}{\sqrt{\log 2}} \|\mu\|_2.$$ -/
theorem psiOrliczNorm_two_obsFeatureMeasure_le_unit
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    let Dobs := obsFeatureMeasure D wStar SStar
    let μ := ∫ x, x ∂D
    MemOrliczPsi 2 (fun x ↦ ⟪v, x⟫_ℝ) Dobs ∧
      psiOrliczNorm 2 (fun x ↦ ⟪v, x⟫_ℝ) Dobs ≤
        σ * Real.sqrt (Real.log (2 / α) / Real.log 2) + (1 / Real.sqrt (Real.log 2)) * ‖μ‖ := by
  intro Dobs μ
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hS hmass.expectedSurvivalProb_pos
  obtain ⟨hm_c, hl_c⟩ := psiOrliczNorm_two_sub_mean_obsFeatureMeasure_le_unit hS hmass hsg hv
  rw [show (fun x ↦ ⟪v, x⟫_ℝ) = fun x ↦ ⟪v, x - μ⟫_ℝ + ⟪v, μ⟫_ℝ by ext x; simp [inner_sub_right]]
  exact psiOrliczNorm_two_add_inner_const_le ((innerSL ℝ v).continuous.comp
    (continuous_id.sub continuous_const)).aestronglyMeasurable hm_c hl_c
    (by simpa [hv] using abs_real_inner_le_norm v μ)

/-- **Lemma D.9 (`lem:truncatedXSubgaussianity`, uncentered, arbitrary vector $v$)**:
Homogeneous scaling form multiplying by $\|v\|_2$. -/
theorem psiOrliczNorm_two_obsFeatureMeasure_le
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) (v : EuclideanSpace ℝ (Fin d)) :
    let Dobs := obsFeatureMeasure D wStar SStar
    let μ := ∫ x, x ∂D
    MemOrliczPsi 2 (fun x ↦ ⟪v, x⟫_ℝ) Dobs ∧
      psiOrliczNorm 2 (fun x ↦ ⟪v, x⟫_ℝ) Dobs ≤
        ‖v‖ * (σ * Real.sqrt (Real.log (2 / α) / Real.log 2) +
          (1 / Real.sqrt (Real.log 2)) * ‖μ‖) :=
  psiOrliczNorm_two_inner_scale (fun x ↦ x)
    (fun _ hu ↦ psiOrliczNorm_two_obsFeatureMeasure_le_unit hS hmass hsg hu) v

private lemma sqrt_log_two_div_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Real.sqrt (Real.log (2 / α) / Real.log 2) ≤ (5 / 4 : ℝ) * Real.sqrt (1 + Real.log (1 / α)) := by
  have hlog2 : (0.64 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
  rw [show 2 / α = 2 * (1 / α) by ring, Real.log_mul two_ne_zero (one_div_pos.mpr hα0).ne',
    add_div, div_self (by linarith : Real.log 2 ≠ 0), div_eq_inv_mul]
  have hdiv : (Real.log 2)⁻¹ * Real.log (1 / α) ≤ (25 / 16 : ℝ) * Real.log (1 / α) :=
    mul_le_mul_of_nonneg_right ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)) h1α
  exact (Real.sqrt_le_sqrt (show 1 + (Real.log 2)⁻¹ * Real.log (1 / α) ≤
      (25 / 16 : ℝ) * (1 + Real.log (1 / α)) by linarith)).trans_eq (by
    rw [Real.sqrt_mul (by norm_num), show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)])

private lemma one_div_sqrt_log_two_le : 1 / Real.sqrt (Real.log 2) ≤ (5 / 4 : ℝ) := by
  have hsqrt : (4 / 5 : ℝ) ≤ Real.sqrt (Real.log 2) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)).symm ▸
      Real.sqrt_le_sqrt (by linarith [Real.log_two_gt_d9])
  rw [one_div]; exact (inv_anti₀ (by norm_num) hsqrt).trans_eq (by norm_num)

/-- Simplified linear $\psi_2$ bound for truncated features without $\log 2$ denominators:
$$\|\langle v, x \rangle\|_{\psi_2(\mathcal{D}_{\mathrm{obs}})}
  \le \frac{5}{4} \|v\|_2 \left(\sigma \sqrt{1 + \log(1/\alpha)} + \|\mu\|_2\right).$$ -/
theorem psiOrliczNorm_two_obsFeatureMeasure_le_clean
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) (v : EuclideanSpace ℝ (Fin d)) :
    let Dobs := obsFeatureMeasure D wStar SStar
    let μ := ∫ x, x ∂D
    MemOrliczPsi 2 (fun x ↦ ⟪v, x⟫_ℝ) Dobs ∧
      psiOrliczNorm 2 (fun x ↦ ⟪v, x⟫_ℝ) Dobs ≤
        (5 / 4 : ℝ) * ‖v‖ * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) := by
  intro Dobs μ; obtain ⟨hmem, hle⟩ := psiOrliczNorm_two_obsFeatureMeasure_le hS hmass hsg v
  have h1 := mul_le_mul_of_nonneg_left (sqrt_log_two_div_le hmass.1 hmass.2.1)
    (zero_le_one.trans hsg.1)
  have h2 := mul_le_mul_of_nonneg_right one_div_sqrt_log_two_le (norm_nonneg μ)
  exact ⟨hmem, hle.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (norm_nonneg v)).trans_eq (by dsimp only [μ]; ring))⟩

/-- **Lemma D.9 (`lem:truncatedXSubgaussianity`, centered at
$\hat{\mu} = \mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[x]$, unit vector)**:
Under `HasSurvivalMass`, `HasFeatureMomentBounds`, and `IsSubGaussianFeature`, for any unit
vector $v \in \mathbb{R}^d$,
$$\|\langle v, x - \hat{\mu} \rangle\|_{\psi_2(\mathcal{D}_{\mathrm{obs}})}
  \le \sigma \sqrt{\frac{\log(2 / \alpha)}{\log 2}}
    + \frac{1}{\sqrt{\log 2}} \frac{\Lambda}{\alpha}.$$ -/
theorem psiOrliczNorm_two_sub_obsMean_obsFeatureMeasure_le_unit
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hsg : IsSubGaussianFeature D σ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    let Dobs := obsFeatureMeasure D wStar SStar
    let μhat := ∫ x, x ∂Dobs
    MemOrliczPsi 2 (fun x ↦ ⟪v, x - μhat⟫_ℝ) Dobs ∧
      psiOrliczNorm 2 (fun x ↦ ⟪v, x - μhat⟫_ℝ) Dobs ≤
        σ * Real.sqrt (Real.log (2 / α) / Real.log 2) +
          (1 / Real.sqrt (Real.log 2)) * (Λ / α) := by
  intro Dobs μhat; set μ := ∫ x, x ∂D
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hS hmass.expectedSurvivalProb_pos
  obtain ⟨hm_c, hl_c⟩ := psiOrliczNorm_two_sub_mean_obsFeatureMeasure_le_unit hS hmass hsg hv
  have habs : |⟪v, μ - μhat⟫_ℝ| ≤ Λ / α := (sq_le_sq₀ (abs_nonneg _)
    (div_nonneg hmom.1 hmass.1.le)).mp (by
      rw [sq_abs, div_pow]; exact sq_inner_mean_sub_obsMean_le hS hmass hmom hsg.2.1 hv)
  rw [show (fun x ↦ ⟪v, x - μhat⟫_ℝ) = fun x ↦ ⟪v, x - μ⟫_ℝ + ⟪v, μ - μhat⟫_ℝ by
    ext x; simp [inner_sub_right]]
  exact psiOrliczNorm_two_add_inner_const_le ((innerSL ℝ v).continuous.comp
    (continuous_id.sub continuous_const)).aestronglyMeasurable hm_c hl_c habs

/-- **Lemma D.9 (`lem:truncatedXSubgaussianity`, centered at $\hat{\mu}$, arbitrary vector $v$)**:
Homogeneous scaling form multiplying by $\|v\|_2$. -/
theorem psiOrliczNorm_two_sub_obsMean_obsFeatureMeasure_le
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    (hsg : IsSubGaussianFeature D σ) (v : EuclideanSpace ℝ (Fin d)) :
    let Dobs := obsFeatureMeasure D wStar SStar
    let μhat := ∫ x, x ∂Dobs
    MemOrliczPsi 2 (fun x ↦ ⟪v, x - μhat⟫_ℝ) Dobs ∧
      psiOrliczNorm 2 (fun x ↦ ⟪v, x - μhat⟫_ℝ) Dobs ≤
        ‖v‖ * (σ * Real.sqrt (Real.log (2 / α) / Real.log 2) +
          (1 / Real.sqrt (Real.log 2)) * (Λ / α)) :=
  psiOrliczNorm_two_inner_scale (fun x ↦ x - ∫ x', x' ∂obsFeatureMeasure D wStar SStar)
    (fun _ hu ↦ psiOrliczNorm_two_sub_obsMean_obsFeatureMeasure_le_unit hS hmass hmom hsg hu) v

end TruncatedXSubgaussianity

/-! ### Section 3: Truncated regression joint measure (`def:truncatedRegression`) -/
section TruncatedRegressionJointMeasure
variable {d : ℕ}

private lemma isProbabilityMeasure_truncatedNormal_of_pos {wStar x : Euc d} {SStar : Set ℝ}
    (hx : 0 < survivalProb x wStar SStar) :
    IsProbabilityMeasure (truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar) :=
  isProbabilityMeasure_truncatedNormalMeasure fun h0 ↦
    by simp [survivalProb_def, measureReal_def, h0] at hx

private lemma measurable_gaussianReal_set (wStar : Euc d) (T : Set ℝ) :
    Measurable (fun x : Euc d ↦ (gaussianReal ⟪wStar, x⟫_ℝ 1) T) := by
  rw [show (fun x : Euc d ↦ (gaussianReal ⟪wStar, x⟫_ℝ 1) T) = fun x ↦
      ∫⁻ z, gaussianPDF ⟪wStar, x⟫_ℝ 1 z ∂(volume.restrict T) by
    ext x; rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply' _ T]]
  exact (((by simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]; fun_prop : Continuous
    (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 1 p.2)).comp ((continuous_const.inner
    continuous_fst).prodMk continuous_snd)).measurable.ennreal_ofReal).lintegral_prod_right'

/-- Conditional Markov kernel for the truncated regression response $y \mid x$: returns
$\mathcal{N}(\langle w^\star, x \rangle, 1, S^\star)$ when $p(x, w^\star; S^\star) > 0$, and
standard normal $\mathcal{N}(0, 1)$ on the $\mathcal{D}_{\mathrm{obs}}$-null boundary
$p(x, w^\star; S^\star) = 0$. -/
def truncatedNormalKernel (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) ℝ where
  toFun x := if 0 < survivalProb x wStar SStar
    then truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar else gaussianReal 0 1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have hsurv : Measurable (fun x ↦ survivalProb x wStar SStar) := by
      simpa only [survivalProb_def, measureReal_def] using
        (measurable_gaussianReal_set wStar SStar).ennreal_toReal
    have h1 : Measurable (fun x ↦ (truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar) E) := by
      rw [show (fun x ↦ (truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar) E) = fun x ↦
          ((gaussianReal ⟪wStar, x⟫_ℝ 1) SStar)⁻¹ * (gaussianReal ⟪wStar, x⟫_ℝ 1) (SStar ∩ E) by
        ext x; rw [truncatedNormalMeasure_def, ProbabilityTheory.cond_apply' hE]]
      exact (measurable_gaussianReal_set wStar SStar).inv.mul
        (measurable_gaussianReal_set wStar (SStar ∩ E))
    rw [show (fun x ↦ (if 0 < survivalProb x wStar SStar then truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1
          SStar else gaussianReal 0 1) E) = fun x ↦ if 0 < survivalProb x wStar SStar then
        (truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar) E else (gaussianReal 0 1) E from
      funext fun x ↦ by split_ifs <;> rfl]
    exact Measurable.ite (measurableSet_lt measurable_const hsurv) h1 measurable_const

theorem truncatedNormalKernel_apply (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    truncatedNormalKernel wStar SStar x =
      if 0 < survivalProb x wStar SStar then truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar
      else gaussianReal 0 1 := rfl

instance isMarkovKernel_truncatedNormalKernel (wStar : EuclideanSpace ℝ (Fin d))
    (SStar : Set ℝ) : IsMarkovKernel (truncatedNormalKernel wStar SStar) := ⟨fun x ↦ by
  rw [truncatedNormalKernel_apply]; split_ifs with hx
  · exact isProbabilityMeasure_truncatedNormal_of_pos hx
  · infer_instance⟩

private lemma sfinite_obsFeatureMeasure (D : Measure (Euc d)) [SFinite D] (wStar : Euc d)
    (SStar : Set ℝ) : SFinite (obsFeatureMeasure D wStar SStar) := by
  rw [obsFeatureMeasure_def]; infer_instance

/-- Joint distribution of an observed sample $(x, y) \in \mathbb{R}^d \times \mathbb{R}$ from
the truncated linear regression model (`def:truncatedRegression`):
`x ~ obsFeatureMeasure D wStar SStar` and `y | x ~ truncatedNormalKernel wStar SStar x`. -/
def truncatedModelMeasure (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (obsFeatureMeasure D wStar SStar) ⊗ₘ truncatedNormalKernel wStar SStar

theorem truncatedModelMeasure_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    truncatedModelMeasure D wStar SStar =
      (obsFeatureMeasure D wStar SStar) ⊗ₘ truncatedNormalKernel wStar SStar := rfl

/-- Under positive expected survival mass, `truncatedModelMeasure` is a probability measure. -/
theorem isProbabilityMeasure_truncatedModelMeasure (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ}
    (hS : MeasurableSet SStar) (hpos : 0 < expectedSurvivalProb D wStar SStar) :
    IsProbabilityMeasure (truncatedModelMeasure D wStar SStar) := by
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hS hpos
  exact ⟨by rw [truncatedModelMeasure_def, Measure.compProd_apply_univ, measure_univ]⟩

/-- The first marginal of `truncatedModelMeasure` is `obsFeatureMeasure`. -/
theorem fst_truncatedModelMeasure (D : Measure (EuclideanSpace ℝ (Fin d))) [SFinite D]
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    (truncatedModelMeasure D wStar SStar).fst = obsFeatureMeasure D wStar SStar := by
  let _ := sfinite_obsFeatureMeasure D wStar SStar
  rw [truncatedModelMeasure_def, Measure.fst_compProd]

/-- The first coordinate projection under `truncatedModelMeasure` has law
`obsFeatureMeasure`. -/
theorem hasLaw_fst_truncatedModelMeasure (D : Measure (EuclideanSpace ℝ (Fin d))) [SFinite D]
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    HasLaw Prod.fst (obsFeatureMeasure D wStar SStar) (truncatedModelMeasure D wStar SStar) :=
  ⟨measurable_fst.aemeasurable, by rw [← Measure.fst, fst_truncatedModelMeasure]⟩

/-- Almost surely under `obsFeatureMeasure`, `0 < survivalProb x wStar SStar`. -/
theorem survivalProb_pos_ae_obsFeatureMeasure (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ} (hS : MeasurableSet SStar) :
    ∀ᵐ x ∂(obsFeatureMeasure D wStar SStar), 0 < survivalProb x wStar SStar := by
  have hset : MeasurableSet {x : Euc d | survivalProb x wStar SStar ≤ 0} :=
    measurableSet_le (measurable_survivalProb wStar hS) measurable_const
  rw [ae_iff]; simp only [not_lt, obsFeatureMeasure_def, withDensity_apply _ hset]
  rw [setLIntegral_congr_fun hset (g := fun _ ↦ 0) fun x hx ↦ by
    simp [le_antisymm hx (survivalProb_nonneg x wStar SStar)], lintegral_zero]

/-- Almost surely under `obsFeatureMeasure`, `truncatedNormalKernel wStar SStar x` equals
`truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar`. -/
theorem truncatedNormalKernel_apply_eq_truncatedNormalMeasure_ae
    (D : Measure (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d))
    {SStar : Set ℝ} (hS : MeasurableSet SStar) :
    ∀ᵐ x ∂(obsFeatureMeasure D wStar SStar),
      truncatedNormalKernel wStar SStar x = truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar :=
  (survivalProb_pos_ae_obsFeatureMeasure D wStar hS).mono fun x hx ↦ by
    rw [truncatedNormalKernel_apply]; exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Disintegration of Bochner integrals against `truncatedModelMeasure` into an outer
expectation over `obsFeatureMeasure` and an inner expectation over `truncatedNormalMeasure`. -/
theorem integral_truncatedModelMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Measure (EuclideanSpace ℝ (Fin d))) [SFinite D] (wStar : EuclideanSpace ℝ (Fin d))
    {SStar : Set ℝ} (hS : MeasurableSet SStar) {f : EuclideanSpace ℝ (Fin d) × ℝ → E}
    (hf : Integrable f (truncatedModelMeasure D wStar SStar)) :
    ∫ p, f p ∂(truncatedModelMeasure D wStar SStar) =
      ∫ x, (∫ y, f (x, y) ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar))
        ∂(obsFeatureMeasure D wStar SStar) := by
  let _ := sfinite_obsFeatureMeasure D wStar SStar
  rw [truncatedModelMeasure_def, Measure.integral_compProd
    (by simpa [truncatedModelMeasure_def] using hf)]
  exact integral_congr_ae <| (truncatedNormalKernel_apply_eq_truncatedNormalMeasure_ae D wStar
    hS).mono fun x hx ↦ by dsimp only; rw [hx]

end TruncatedRegressionJointMeasure

/-! ### Section 4: Sub-exponential concentration of $y \cdot x$
(`lem:untruncatedSubExp`, `lem:truncatedSubExp`) -/
section SubExpCrossProduct
variable {d : ℕ}

private lemma psiOrliczNorm_one_mul_le_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : MemOrliczPsi 2 f μ) (hg : MemOrliczPsi 2 g μ) {A B : ℝ} (hA : psiOrliczNorm 2 f μ ≤ A)
    (hB : psiOrliczNorm 2 g μ ≤ B) (C : ℝ) (hC : A * B ≤ C) :
    MemOrliczPsi 1 (f * g) μ ∧ psiOrliczNorm 1 (f * g) μ ≤ C :=
  let ⟨hm, hl⟩ := psiOrliczNorm_mul_le hf_m hg_m hf hg
  ⟨hm, hl.trans ((mul_le_mul hA hB (psiOrliczNorm_nonneg _ _ _)
    ((psiOrliczNorm_nonneg _ _ _).trans hA)).trans hC)⟩

private lemma psiOrliczNorm_one_sub_integral_inner_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Euc d} (hZ : AEStronglyMeasurable Z μ)
    {C : ℝ} (hbound : ∀ u, MemOrliczPsi 1 (fun ω ↦ ⟪u, Z ω⟫_ℝ) μ ∧
      psiOrliczNorm 1 (fun ω ↦ ⟪u, Z ω⟫_ℝ) μ ≤ ‖u‖ * C) :
    Integrable Z μ ∧ ∀ {v : Euc d}, ‖v‖ = 1 →
      MemOrliczPsi 1 (fun ω ↦ ⟪v, Z ω - ∫ ω', Z ω' ∂μ⟫_ℝ) μ ∧
        psiOrliczNorm 1 (fun ω ↦ ⟪v, Z ω - ∫ ω', Z ω' ∂μ⟫_ℝ) μ ≤ 2 * C := by
  have hint := integrable_euclideanSpace_of_inner_single fun _ ↦
    (hbound _).1.integrable zero_lt_one ((innerSL ℝ _).continuous.comp_aestronglyMeasurable hZ)
  refine ⟨hint, fun {v} hv ↦ ?_⟩
  obtain ⟨hmem_v, hle_v⟩ := hbound v; rw [hv, one_mul] at hle_v
  rw [show (fun ω ↦ ⟪v, Z ω - ∫ ω', Z ω' ∂μ⟫_ℝ) = fun ω ↦ ⟪v, Z ω⟫_ℝ - ∫ ω', ⟪v, Z ω'⟫_ℝ ∂μ
    by ext ω; rw [inner_sub_right, inner_integral_eq hint]]
  exact (psiOrliczNorm_centered_le le_rfl ((innerSL ℝ v).continuous.comp_aestronglyMeasurable hZ)
    hmem_v).imp id fun h ↦ h.trans (mul_le_mul_of_nonneg_left hle_v zero_le_two)

/-- Standard normal $\psi_2$ Orlicz norm bound (`main.tex` L1278 footnote):
$\|\xi\|_{\psi_2} \le \sqrt{8 / 3}$ for $\xi \sim \mathcal{N}(0, 1)$. -/
theorem psiOrliczNorm_two_stdGaussian_le :
    MemOrliczPsi 2 id (gaussianReal 0 1) ∧
      psiOrliczNorm 2 id (gaussianReal 0 1) ≤ Real.sqrt (8 / 3) := by
  have hpdf : ∀ z : ℝ, Real.exp (z ^ 2 / (8 / 3)) * gaussianPDFReal 0 1 z =
      2 * gaussianPDFReal 0 4 z := fun z ↦ by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, NNReal.coe_ofNat]
    rw [show Real.sqrt (2 * π * 4) = 2 * Real.sqrt (2 * π) by
        rw [show 2 * π * 4 = 2 ^ 2 * (2 * π) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two], mul_inv, ← mul_left_comm, ← mul_assoc,
      mul_assoc _ (Real.exp _), ← Real.exp_add,
      show z ^ 2 / (8 / 3) + -(z ^ 2) / 2 = -(z ^ 2) / (2 * 4) by ring]; ring
  refine psiOrliczNorm_le_of_lintegral_exp_le_two zero_lt_two (Real.sqrt_pos.mpr (by norm_num))
    aestronglyMeasurable_id ?_
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul volume
      (measurable_gaussianPDF 0 1) (measurable_ennreal_exp_div_sq measurable_id _),
    show (gaussianPDF 0 1 * fun ω : ℝ ↦ ENNReal.ofReal (Real.exp ((|id ω| / Real.sqrt
        (8 / 3)) ^ (2 : ℝ)))) = fun z ↦ ENNReal.ofReal (2 * gaussianPDFReal 0 4 z) by
      ext z; simp only [Pi.mul_apply, gaussianPDF_def, id_eq]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z), Real.rpow_two, div_pow, sq_abs,
        Real.sq_sqrt (by norm_num), mul_comm (gaussianPDFReal 0 1 z), hpdf],
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_gaussianPDFReal 0 4).const_mul 2)
      (ae_of_all _ fun z ↦ mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 4 z)),
    integral_const_mul, integral_gaussianPDFReal_eq_one 0 (by norm_num), mul_one,
    ENNReal.ofReal_ofNat]

/-- **Lemma D.10 (`lem:untruncatedSubExp`)**: Let $x \sim \mathcal{D}$ satisfy
`IsSubGaussianFeature D σ` with $\mu = \mathbb{E}_{\mathcal{D}}[x]$, let
$\xi \sim \mathcal{N}(0, 1)$, and set $y = \langle w^\star, x \rangle + \xi$. Then for any unit
vector $v \in \mathbb{R}^d$,
$$\|\langle v, y \cdot x - \mathbb{E}[y \cdot x] \rangle\|_{\psi_1}
  \le 8 (1 + \|w^\star\|_2) (\sigma + \|\mu\|_2)^2.$$ -/
theorem psiOrliczNorm_one_untruncated_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {σ : ℝ} (hsg : IsSubGaussianFeature D σ)
    (wStar : EuclideanSpace ℝ (Fin d)) {x : Ω → EuclideanSpace ℝ (Fin d)} {ξ : Ω → ℝ}
    (hx : HasLaw x D P) (hξ : HasLaw ξ (gaussianReal 0 1) P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    let y := fun ω ↦ ⟪wStar, x ω⟫_ℝ + ξ ω
    let μ := ∫ x', x' ∂D
    MemOrliczPsi 1 (fun ω ↦ ⟪v, y ω • x ω - ∫ ω', y ω' • x ω' ∂P⟫_ℝ) P ∧
      psiOrliczNorm 1 (fun ω ↦ ⟪v, y ω • x ω - ∫ ω', y ω' • x ω' ∂P⟫_ℝ) P ≤
        8 * (1 + ‖wStar‖) * (σ + ‖μ‖) ^ 2 := by
  intro y μ; have h1_4 : 1 / Real.sqrt (Real.log 2) ≤ 2 := by linarith [one_div_sqrt_log_two_le]
  have hpsi2_P : ∀ u, MemOrliczPsi 2 (fun ω ↦ ⟪u, x ω⟫_ℝ) P ∧
      psiOrliczNorm 2 (fun ω ↦ ⟪u, x ω⟫_ℝ) P ≤ 2 * ‖u‖ * (σ + ‖μ‖) := fun u ↦ by
    obtain ⟨hm_D, hl_D⟩ := psiOrliczNorm_two_inner_scale (fun z ↦ z) (C := 2 * (σ + ‖μ‖))
      (fun w hw ↦ by
        rw [show (fun z ↦ ⟪w, z⟫_ℝ) = fun z ↦ ⟪z - μ, w⟫_ℝ + ⟪w, μ⟫_ℝ by
          ext z; simp [inner_sub_left, real_inner_comm]]
        exact (psiOrliczNorm_two_add_inner_const_le (f := fun z ↦ ⟪z - μ, w⟫_ℝ)
          ((continuous_id.sub continuous_const).inner continuous_const).aestronglyMeasurable
          (hsg.2.2 w hw).1 (hsg.2.2 w hw).2 (by simpa [hw] using abs_real_inner_le_norm w μ)).imp
          id fun h ↦ h.trans (by
            linarith [hsg.1, mul_le_mul_of_nonneg_right h1_4 (norm_nonneg μ)])) u
    obtain ⟨hm_eq, hn_eq⟩ := psiOrliczNorm_comp_eq_of_hasLaw hx 2 (g := fun z ↦ ⟪u, z⟫_ℝ)
      (innerSL ℝ u).continuous.measurable
    exact ⟨hm_eq.mpr hm_D, (hn_eq.le.trans hl_D).trans_eq (by ring)⟩
  obtain ⟨hmem_ξ_g, hle_ξ_g⟩ := psiOrliczNorm_two_stdGaussian_le
  obtain ⟨hm_ξ_eq, hn_ξ_eq⟩ := psiOrliczNorm_comp_eq_of_hasLaw hξ 2 (g := id) measurable_id
  have hle_ξ : psiOrliczNorm 2 ξ P ≤ 2 := (hn_ξ_eq.le.trans hle_ξ_g).trans
    ((Real.sqrt_le_sqrt (by norm_num : (8 / 3 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two))
  have hmx := hx.aemeasurable.aestronglyMeasurable; have hmξ := hξ.aemeasurable.aestronglyMeasurable
  obtain ⟨hmem_w, hle_w⟩ := hpsi2_P wStar
  have hm_w := (innerSL ℝ wStar).continuous.comp_aestronglyMeasurable hmx
  have hmy := hm_w.add hmξ
  have hy_mem : MemOrliczPsi 2 y P :=
    hmem_w.add_of_one_le one_le_two hm_w hmξ (hm_ξ_eq.mpr hmem_ξ_g)
  have hy_le : psiOrliczNorm 2 y P ≤ 2 * (1 + ‖wStar‖) * (σ + ‖μ‖) :=
    (psiOrliczNorm_add_le_of_one_le one_le_two hm_w hmξ hmem_w (hm_ξ_eq.mpr hmem_ξ_g)).trans
      ((add_le_add hle_w (hle_ξ.trans (show (2 : ℝ) ≤ 2 * (σ + ‖μ‖) by
        linarith [hsg.1, norm_nonneg μ]))).trans_eq (by ring))
  refine ((psiOrliczNorm_one_sub_integral_inner_le (Z := fun ω ↦ y ω • x ω)
      (C := 4 * (1 + ‖wStar‖) * (σ + ‖μ‖) ^ 2) (hmy.smul hmx) fun u ↦ ?_).2 hv).imp
    id fun h ↦ h.trans_eq (by dsimp only [μ]; ring)
  obtain ⟨hmem_u, hle_u⟩ := hpsi2_P u
  rw [show (fun ω ↦ ⟪u, y ω • x ω⟫_ℝ) = y * fun ω ↦ ⟪u, x ω⟫_ℝ by ext ω; simp [inner_smul_right]]
  exact psiOrliczNorm_one_mul_le_of hmy ((innerSL ℝ u).continuous.comp_aestronglyMeasurable hmx)
    hy_mem hmem_u hy_le hle_u (‖u‖ * (4 * (1 + ‖wStar‖) * (σ + ‖μ‖) ^ 2)) (le_of_eq (by ring))

private lemma lintegral_obsFeatureMeasure_le_div {D : Measure (Euc d)} [IsProbabilityMeasure D]
    {wStar : Euc d} {SStar : Set ℝ} {α B : ℝ} (hS : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hB : 0 ≤ B) {h : Euc d → ℝ≥0∞}
    (hae : ∀ᵐ x ∂(obsFeatureMeasure D wStar SStar),
      h x ≤ ENNReal.ofReal (B / survivalProb x wStar SStar)) :
    ∫⁻ x, h x ∂(obsFeatureMeasure D wStar SStar) ≤ ENNReal.ofReal (B / α) := by
  have hZ_pos := hmass.expectedSurvivalProb_pos; refine (lintegral_mono_ae hae).trans ?_
  have hm1 : Measurable (fun x ↦ ENNReal.ofReal (survivalProb x wStar SStar /
      expectedSurvivalProb D wStar SStar)) :=
    ((measurable_survivalProb wStar hS).div_const _).ennreal_ofReal
  have hm2 : Measurable (fun x ↦ ENNReal.ofReal (B / survivalProb x wStar SStar)) :=
    (measurable_const.div (measurable_survivalProb wStar hS)).ennreal_ofReal
  rw [obsFeatureMeasure_def, lintegral_withDensity_eq_lintegral_mul D hm1 hm2]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (B / α)) fun x ↦ ?_).trans_eq (by simp)
  dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (div_nonneg (survivalProb_nonneg x wStar
    SStar) hZ_pos.le)]; refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le (survivalProb_nonneg x wStar SStar) with hp0 | hp_pos
  · rw [← hp0, zero_div, zero_mul]; exact div_nonneg hB hmass.1.le
  · rw [show (survivalProb x wStar SStar / expectedSurvivalProb D wStar SStar) * (B / survivalProb
      x wStar SStar) = B / expectedSurvivalProb D wStar SStar by
        field_simp [hp_pos.ne', hZ_pos.ne']]; exact div_le_div_of_nonneg_left hB hmass.1 hmass.2.2

private lemma psiOrliczNorm_one_inner_prod_truncatedModelMeasure_le {D : Measure (Euc d)}
    [IsProbabilityMeasure D] {wStar : Euc d} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) (u : Euc d) :
    let μtr := truncatedModelMeasure D wStar SStar
    let μ := ∫ x, x ∂D
    MemOrliczPsi 1 (fun p : Euc d × ℝ ↦ ⟪u, p.2 • p.1⟫_ℝ) μtr ∧
      psiOrliczNorm 1 (fun p : Euc d × ℝ ↦ ⟪u, p.2 • p.1⟫_ℝ) μtr ≤
        ‖u‖ * (24 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)) := by
  intro μtr μ; let _ := sfinite_obsFeatureMeasure D wStar SStar
  have := isProbabilityMeasure_truncatedModelMeasure D wStar hS hmass.expectedSurvivalProb_pos
  have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hmass.1).mpr hmass.2.1)
  have hm_res : AEStronglyMeasurable (fun p : Euc d × ℝ ↦ p.2 - ⟪wStar, p.1⟫_ℝ) μtr :=
    (continuous_snd.sub ((innerSL ℝ wStar).continuous.comp continuous_fst)).aestronglyMeasurable
  have hm_lin : ∀ z, AEStronglyMeasurable (fun p : Euc d × ℝ ↦ ⟪z, p.1⟫_ℝ) μtr := fun z ↦
    ((innerSL ℝ z).continuous.comp continuous_fst).aestronglyMeasurable
  have hexp_m : Measurable (fun p : Euc d × ℝ ↦
      ENNReal.ofReal (Real.exp ((|p.2 - ⟪wStar, p.1⟫_ℝ| / 2) ^ (2 : ℝ)))) :=
    measurable_ennreal_exp_div_sq
      (measurable_snd.sub ((innerSL ℝ wStar).continuous.measurable.comp measurable_fst)) 2
  have hlint : ∫⁻ p, ENNReal.ofReal (Real.exp ((|p.2 - ⟪wStar, p.1⟫_ℝ| / 2) ^ (2 : ℝ))) ∂μtr ≤
      ENNReal.ofReal (2 / α) := by
    rw [show μtr = truncatedModelMeasure D wStar SStar from rfl, truncatedModelMeasure_def,
      Measure.lintegral_compProd hexp_m]
    refine lintegral_obsFeatureMeasure_le_div hS hmass zero_le_two ?_
    filter_upwards [survivalProb_pos_ae_obsFeatureMeasure D wStar hS,
      truncatedNormalKernel_apply_eq_truncatedNormalMeasure_ae D wStar hS] with x hx hk
    rw [hk, show (fun z : ℝ ↦ ENNReal.ofReal (Real.exp ((|z - ⟪wStar, x⟫_ℝ| / 2) ^ (2 : ℝ)))) =
      fun z ↦ ENNReal.ofReal (Real.exp ((z - ⟪wStar, x⟫_ℝ) ^ 2 / 4)) by
        ext z; rw [Real.rpow_two, div_pow, sq_abs]; norm_num]
    simpa only [← survivalProb_def] using
      lintegral_exp_sq_div_four_truncatedNormalMeasure_le ⟪wStar, x⟫_ℝ hS hx
  obtain ⟨hm_r, hl_r⟩ := psiOrliczNorm_le_of_lintegral_exp_le zero_lt_two zero_lt_two
    ((le_div_iff₀ hmass.1).mpr (by linarith [hmass.2.1])) hm_res hlint
  set S : ℝ := σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖
  have hsqrtS : Real.sqrt (1 + Real.log (1 / α)) ≤ S := by
    have := le_mul_of_one_le_left (Real.sqrt_nonneg (1 + Real.log (1 / α))) hsg.1
    dsimp only [S]; linarith [norm_nonneg μ]
  have hS_sq : S ^ 2 ≤ 2 * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2) := by
    dsimp only [S]; nlinarith [sq_nonneg (σ * Real.sqrt (1 + Real.log (1 / α)) - ‖μ‖),
      Real.sq_sqrt (by linarith : 0 ≤ 1 + Real.log (1 / α))]
  have hpsi2_x : ∀ z, MemOrliczPsi 2 (fun p : Euc d × ℝ ↦ ⟪z, p.1⟫_ℝ) μtr ∧
      psiOrliczNorm 2 (fun p : Euc d × ℝ ↦ ⟪z, p.1⟫_ℝ) μtr ≤ (5 / 4 : ℝ) * ‖z‖ * S := fun z ↦ by
    obtain ⟨hm_D, hl_D⟩ := psiOrliczNorm_two_obsFeatureMeasure_le_clean hS hmass hsg z
    obtain ⟨hm_eq, hn_eq⟩ := psiOrliczNorm_comp_eq_of_hasLaw (hasLaw_fst_truncatedModelMeasure D
      wStar SStar) 2 (g := fun x ↦ ⟪z, x⟫_ℝ) (innerSL ℝ z).continuous.measurable
    exact ⟨hm_eq.mpr hm_D, hn_eq.le.trans hl_D⟩
  obtain ⟨hmem_w, hle_w⟩ := hpsi2_x wStar; obtain ⟨hmem_u, hle_u⟩ := hpsi2_x u
  have hy_eq : (fun p : Euc d × ℝ ↦ p.2) = (fun p ↦ ⟪wStar, p.1⟫_ℝ) +
      fun p ↦ p.2 - ⟪wStar, p.1⟫_ℝ := by ext p; dsimp only [Pi.add_apply]; ring
  have hmem_y := hy_eq ▸ hmem_w.add_of_one_le one_le_two (hm_lin wStar) hm_res hm_r
  have hle_y : psiOrliczNorm 2 (fun p : Euc d × ℝ ↦ p.2) μtr ≤
      (5 / 2 : ℝ) * (1 + ‖wStar‖) * S := by
    rw [hy_eq]
    have hadd := psiOrliczNorm_add_le_of_one_le one_le_two (hm_lin wStar) hm_res hmem_w hm_r
    rw [← Real.sqrt_eq_rpow] at hl_r
    have hres_S : psiOrliczNorm 2 (fun p : Euc d × ℝ ↦ p.2 - ⟪wStar, p.1⟫_ℝ) μtr ≤
        (5 / 2 : ℝ) * S :=
      hl_r.trans ((mul_le_mul_of_nonneg_left (sqrt_log_two_div_le hmass.1 hmass.2.1)
        zero_le_two).trans (by nlinarith [hsqrtS]))
    nlinarith [hadd, hle_w, hres_S, norm_nonneg wStar, (Real.sqrt_nonneg _).trans hsqrtS]
  rw [show (fun p : Euc d × ℝ ↦ ⟪u, p.2 • p.1⟫_ℝ) = (fun p ↦ p.2) * fun p ↦ ⟪u, p.1⟫_ℝ by
    ext p; simp [inner_smul_right]]
  exact (psiOrliczNorm_one_mul_le_of measurable_snd.aestronglyMeasurable (hm_lin u) hmem_y hmem_u
    hle_y hle_u (12 * ‖u‖ * (1 + ‖wStar‖) * S ^ 2) (by
      rw [show (5 / 2 : ℝ) * (1 + ‖wStar‖) * S * ((5 / 4 : ℝ) * ‖u‖ * S) =
        (25 / 8 : ℝ) * (‖u‖ * (1 + ‖wStar‖) * S ^ 2) by ring]
      nlinarith [show 0 ≤ ‖u‖ * (1 + ‖wStar‖) * S ^ 2 by positivity])).imp id fun h ↦
        h.trans ((mul_le_mul_of_nonneg_left hS_sq (by positivity)).trans_eq (by ring))

/-- Integrability of the cross-product $(x, y) \mapsto y \cdot x$ under `truncatedModelMeasure`. -/
theorem integrable_truncatedModelMeasure_smul
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 • p.1)
      (truncatedModelMeasure D wStar SStar) := by
  have := isProbabilityMeasure_truncatedModelMeasure D wStar hS hmass.expectedSurvivalProb_pos
  exact (psiOrliczNorm_one_sub_integral_inner_le (Z := fun q : Euc d × ℝ ↦ q.2 • q.1)
    (continuous_snd.smul continuous_fst).aestronglyMeasurable
    (psiOrliczNorm_one_inner_prod_truncatedModelMeasure_le hS hmass hsg)).1

/-- **Lemma D.12 (`lem:truncatedSubExp`)**: Under `HasSurvivalMass` and `IsSubGaussianFeature`,
for $(x, y)$ distributed according to `truncatedModelMeasure D wStar SStar`, for any unit vector
$v \in \mathbb{R}^d$ and $\mu = \mathbb{E}_{\mathcal{D}}[x]$,
$$\|\langle v, y \cdot x - \mathbb{E}[y \cdot x] \rangle\|_{\psi_1}
  \le 48 (1 + \|w^\star\|_2) \left(\sigma^2 \left(1 + \log\frac{1}{\alpha}\right) +
    \|\mu\|_2^2\right).$$ -/
theorem psiOrliczNorm_one_truncated_le
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    let μtr := truncatedModelMeasure D wStar SStar
    let μ := ∫ x, x ∂D
    MemOrliczPsi 1
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪v, p.2 • p.1 - ∫ q, q.2 • q.1 ∂μtr⟫_ℝ) μtr ∧
      psiOrliczNorm 1
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪v, p.2 • p.1 - ∫ q, q.2 • q.1 ∂μtr⟫_ℝ) μtr ≤
        48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2) := by
  intro μtr μ
  have := isProbabilityMeasure_truncatedModelMeasure D wStar hS hmass.expectedSurvivalProb_pos
  exact ((psiOrliczNorm_one_sub_integral_inner_le (Z := fun q : Euc d × ℝ ↦ q.2 • q.1)
    (continuous_snd.smul continuous_fst).aestronglyMeasurable
    (psiOrliczNorm_one_inner_prod_truncatedModelMeasure_le hS hmass hsg)).2 hv).imp id
    fun h ↦ h.trans_eq (by dsimp only [μ]; ring)

/-- `HasLaw` pushforward form of `psiOrliczNorm_one_truncated_le` (`lem:truncatedSubExp`). -/
theorem psiOrliczNorm_one_truncated_hasLaw_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) {xy : Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hxy : HasLaw xy (truncatedModelMeasure D wStar SStar) P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    let μtr := truncatedModelMeasure D wStar SStar
    let μ := ∫ x, x ∂D
    MemOrliczPsi 1 (fun ω ↦ ⟪v, (xy ω).2 • (xy ω).1 - ∫ q, q.2 • q.1 ∂μtr⟫_ℝ) P ∧
      psiOrliczNorm 1 (fun ω ↦ ⟪v, (xy ω).2 • (xy ω).1 - ∫ q, q.2 • q.1 ∂μtr⟫_ℝ) P ≤
        48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2) := by
  intro μtr μ; obtain ⟨hmem_tr, hle_tr⟩ := psiOrliczNorm_one_truncated_le hS hmass hsg hv
  obtain ⟨hm_eq, hn_eq⟩ := psiOrliczNorm_comp_eq_of_hasLaw hxy 1 (g := fun p : Euc d × ℝ ↦
    ⟪v, p.2 • p.1 - ∫ q, q.2 • q.1 ∂μtr⟫_ℝ) ((innerSL ℝ v).continuous.comp
    ((continuous_snd.smul continuous_fst).sub continuous_const)).measurable
  exact ⟨hm_eq.mpr hmem_tr, hn_eq.le.trans hle_tr⟩

end SubExpCrossProduct

end Papers.arxiv_2602_12534

end
