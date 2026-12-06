module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.AsymptoticsCrossFitBounds

/-!
# Nuisance $L^2$ Convergence and Joint Fold Integrability for `drScore` and `drWeight₁`

Establishes out-of-fold nuisance $L^2$ convergence in expectation for `drWeight₁` and `drScore`
(`tendsto_integral_drWeight₁_diff_sq_zero` and `tendsto_integral_drScore_diff_sq_zero`, using a
residual truncation argument under finite outcome second moments `(SA1)`), together with joint
fold-$L^2$ integrability (`memLp_drScore_diff_joint` and `memLp_drWeight₁_diff_joint`), for
*Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.abs_drWeight₁_sub_le_pointwise`: pointwise `drWeight₁` Lipschitz
  bound.
- `Papers.arxiv_2605_03285.tendsto_integral_drWeight₁_diff_sq_zero`,
  `Papers.arxiv_2605_03285.tendsto_integral_drScore_diff_sq_zero`: out-of-fold $L^2$
  convergence of `drWeight₁` and `drScore` differences under `(SA1)`–`(SA2)`.
- `Papers.arxiv_2605_03285.drScore_diff_sq_ae_dom`,
  `Papers.arxiv_2605_03285.memLp_resid_zero`: residual $L^2$ and quadratic score-difference
  envelope.
- `Papers.arxiv_2605_03285.memLp_drScore_diff_joint`,
  `Papers.arxiv_2605_03285.memLp_drWeight₁_diff_joint`: joint $L^2(P)$ integrability of
  cross-fitted score and weight differences under `(SA3)`.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`), Appendix S4
(`main.tex:1766-1779`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

section NuisanceL2

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → 𝒳} {Z : ℕ → Ω → 𝒵} {A : ℕ → Ω → 𝒜} {T S : ℕ → Ω → Bool}
  {Y : ℕ → Bool → Ω → ℝ}
  {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
  {K : ℕ} {fold : ∀ n, Fin n → Fin K}
  {mHat : ℕ → Fin K → Ω → Bool → 𝒳 → 𝒵 → ℝ}
  {eHat : ℕ → Fin K → Ω → 𝒳 → 𝒵 → ℝ}
  {πAHat : ℕ → Fin K → Ω → 𝒜 → 𝒳 → 𝒵 → ℝ}

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜] [IsProbabilityMeasure P] in
/-- Pointwise bound on `|drWeight₁ πA - drWeight₁ πA₀|` under sampling overlap and
`|πA| ≤ C_π`. -/
theorem abs_drWeight₁_sub_le_pointwise {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} (j : 𝒜) (ω' : Ω) {ε C_π : ℝ}
    (hε : 0 < ε) (hC_π : 0 ≤ C_π) (hp_pos : 0 < areaProb P (A 0) j)
    (hπS_lb : ∀ x, ε ≤ πS x j) (hπA₀_Ioo : ∀ j' x z, πA₀ j' x z ∈ Set.Ioo ε (1 - ε))
    (hπA_bd : S 0 ω' = true → |πA j (X 0 ω') (Z 0 ω')| ≤ C_π) :
    |drWeight₁ πS (areaProb P (A 0)) πA j (X 0 ω') (Z 0 ω') (S 0 ω') -
      drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')| ≤
      (ε * areaProb P (A 0) j)⁻¹ * (C_π + 1) := by
  cases hSω' : S 0 ω'
  · simp only [drWeight₁_def, boolInd_false, zero_div, zero_mul, sub_self, abs_zero]
    positivity
  · have hid : drWeight₁ πS (areaProb P (A 0)) πA j (X 0 ω') (Z 0 ω') true -
        drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') true =
        (πS (X 0 ω') j * areaProb P (A 0) j)⁻¹ *
          (πA j (X 0 ω') (Z 0 ω') - πA₀ j (X 0 ω') (Z 0 ω')) := by
      simp only [drWeight₁_def, boolInd_true]; ring
    rw [hid, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos (hε.trans_le (hπS_lb (X 0 ω'))) hp_pos))]
    exact mul_le_mul
      (inv_anti₀ (mul_pos hε hp_pos) (mul_le_mul_of_nonneg_right (hπS_lb (X 0 ω')) hp_pos.le))
      ((abs_sub _ _).trans (add_le_add (hπA_bd hSω')
        (abs_le.mpr ⟨by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).1, hε],
          by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).2, hε]⟩)))
      (abs_nonneg _) (by positivity)

/-- Fold-level out-of-fold $L^2$ convergence of `drWeight₁ (πAHat n k) - drWeight₁ πA₀` to `0`
under `(SA2)`. -/
theorem tendsto_integral_drWeight₁_diff_sq_zero
    [MeasurableSingletonClass 𝒜]
    (hX₀ : Measurable (X 0)) (hZ₀ : Measurable (Z 0)) (hA₀ : Measurable (A 0))
    (hS₀ : Measurable (S 0))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (k : Fin K) :
    Tendsto (fun n ↦ ∫ ω, (∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j
        (X 0 ω') (Z 0 ω') (S 0 ω') -
      drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ^ 2 ∂P) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨ε, hε, hπS_Ioo, hπA₀_Ioo, _⟩ := hasAreaCausalOverlap_iff.mp hov
  obtain ⟨_, C_π, _, hC_π, _, _, hπA_m, _, _, hπA_bd⟩ := hSA2.1
  have hπA_ae : ∀ n ω, ∀ᵐ ω' ∂(sampledMeasure P (S 0)),
      |πAHat n k ω j (X 0 ω') (Z 0 ω') - πA₀ j (X 0 ω') (Z 0 ω')| ≤ C_π + 1 := fun n ω ↦
    (hπA_bd n k ω).mono fun ω' hω' ↦ (abs_sub _ _).trans (add_le_add hω'
      (abs_le.mpr ⟨by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).1, hε],
        by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).2, hε]⟩))
  have hm_norm := l2SurveyNorm_measurable_of_prod (P := P) (S₀ := S 0) hX₀ hZ₀
    (f := fun n ω x z ↦ πAHat n k ω j x z) (fun n ↦ hπA_m n k)
    (isSampleAreaProb_meas hπA₀ j)
  have hπA_norm_lim : Tendsto (fun n ↦ ∫ ω,
      l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_integral_l2SurveyNorm_sq_zero hm_norm
      (by positivity) (fun n ω ↦ l2SurveyNorm_le_of_ae_bound (by positivity) (hπA_ae n ω))
      (tendstoInMeasure_l2SurveyNorm_of_quarter_rate (hSA2.2.2.2 k))
  let Cw := P.real {ω | S 0 ω = true} * (ε * areaProb P (A 0) j)⁻¹ ^ 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hπA_norm_lim.const_mul Cw)
    (fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((integrable_l2SurveyNorm_sq_of_bound (hm_norm n)
      (fun ω ↦ l2SurveyNorm_le_of_ae_bound (by positivity) (hπA_ae n ω))).const_mul Cw)
    (Eventually.of_forall fun ω ↦ integral_drWeight₁_sub_sq_le hX₀ hZ₀ hA₀ hS₀ hπS hπA₀ hov j hε
      (fun x ↦ (hπS_Ioo j x).1.le)
      (memLp_survey_diff_of_ae_bound (P := P) (S₀ := S 0) hX₀ hZ₀
        (f := fun ω x z ↦ πAHat n k ω j x z) (hπA_m n k) (isSampleAreaProb_meas hπA₀ j) ω
        (hπA_ae n ω)))

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜] in
private lemma sq_mul_one_add_le {B r : ℝ} (_hB : 0 ≤ B) (_hr : 0 ≤ r) :
    (B * (1 + r)) ^ 2 ≤ 2 * B ^ 2 + 2 * B ^ 2 * r ^ 2 := by
  nlinarith [sq_nonneg (B * (1 - r))]

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜] in
/-- Quadratic envelope on `(drScore m e πA - drScore m₀ e₀ πA₀)^2` in terms of the squared
oracle outcome residual. -/
theorem drScore_diff_sq_ae_dom
    (hS₀ : Measurable (S 0)) (j : 𝒜) (hp_pos : 0 < areaProb P (A 0) j)
    {ε δ C_π C_m : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hC_π : 0 ≤ C_π) (hC_m : 0 ≤ C_m)
    (hπS_lb : ∀ x, ε ≤ πS x j) (hπA₀_Ioo : ∀ j' x z, πA₀ j' x z ∈ Set.Ioo ε (1 - ε))
    (he₀_Ioo : ∀ x z, e₀ x z ∈ Set.Ioo ε (1 - ε))
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hm_bd : ∀ t, ∀ᵐ ω' ∂(sampledMeasure P (S 0)),
      |m t (X 0 ω') (Z 0 ω') - m₀ t (X 0 ω') (Z 0 ω')| ≤ C_m)
    (he_ov : ∀ᵐ ω' ∂(sampledMeasure P (S 0)),
      δ ≤ e (X 0 ω') (Z 0 ω') ∧ e (X 0 ω') (Z 0 ω') ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω' ∂(sampledMeasure P (S 0)), |πA j (X 0 ω') (Z 0 ω')| ≤ C_π)
    (yfn : Ω → ℝ) :
    let B_c := (ε * areaProb P (A 0) j)⁻¹ *
      ((1 + C_π * δ⁻¹) + 2 * C_π * (δ * ε)⁻¹ + ε⁻¹) * (2 * C_m + 1 + (C_π + 1))
    ∀ᵐ ω' ∂P, (drScore πS (areaProb P (A 0)) m e πA j
        (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2 ≤
      2 * B_c ^ 2 +
        2 * B_c ^ 2 * (boolInd (S 0 ω') * (yfn ω' - m₀ (T 0 ω') (X 0 ω') (Z 0 ω'))) ^ 2 := by
  let B_c := (ε * areaProb P (A 0) j)⁻¹ *
    ((1 + C_π * δ⁻¹) + 2 * C_π * (δ * ε)⁻¹ + ε⁻¹) * (2 * C_m + 1 + (C_π + 1))
  filter_upwards [ae_imp_of_ae_sampledMeasure hS₀ (hm_bd false),
    ae_imp_of_ae_sampledMeasure hS₀ (hm_bd true),
    ae_imp_of_ae_sampledMeasure hS₀ he_ov,
    ae_imp_of_ae_sampledMeasure hS₀ hπA_bd] with ω' hm0' hm1' he' hπA'
  cases hSω' : S 0 ω'
  · simp only [drScore_def, boolInd_false, zero_div, zero_mul, add_zero, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · set ry := yfn ω' - m₀ (T 0 ω') (X 0 ω') (Z 0 ω')
    have hpt := abs_drScore_sub_le_pointwise πS (areaProb P (A 0)) m m₀ e e₀ πA πA₀ j (yfn ω')
      (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') true hε hp_pos hδ hC_π (abs_nonneg ry) rfl
      (hπS_lb (X 0 ω')) ⟨(he₀_Ioo (X 0 ω') (Z 0 ω')).1.le, (he₀_Ioo (X 0 ω') (Z 0 ω')).2.le⟩
      (he' hSω') (hπA' hSω') le_rfl
    simp only [boolInd_true, one_mul] at hpt ⊢
    have he_d : |e (X 0 ω') (Z 0 ω') - e₀ (X 0 ω') (Z 0 ω')| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(he' hSω').1, (he₀_Ioo (X 0 ω') (Z 0 ω')).2, hε, hδ],
        by linarith [(he' hSω').2, (he₀_Ioo (X 0 ω') (Z 0 ω')).1, hε, hδ]⟩
    have hπ_d : |πA j (X 0 ω') (Z 0 ω') - πA₀ j (X 0 ω') (Z 0 ω')| ≤ C_π + 1 :=
      (abs_sub _ _).trans (add_le_add (hπA' hSω') (abs_le.mpr
        ⟨by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).1, hε],
         by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).2, hε]⟩))
    have hsum4 : |m false (X 0 ω') (Z 0 ω') - m₀ false (X 0 ω') (Z 0 ω')| +
        |m true (X 0 ω') (Z 0 ω') - m₀ true (X 0 ω') (Z 0 ω')| +
        |e (X 0 ω') (Z 0 ω') - e₀ (X 0 ω') (Z 0 ω')| +
        |πA j (X 0 ω') (Z 0 ω') - πA₀ j (X 0 ω') (Z 0 ω')| ≤
        2 * C_m + 1 + (C_π + 1) := by linarith [hm0' hSω', hm1' hSω']
    have hpos1 : 0 ≤ 2 * C_π * (δ * ε)⁻¹ + ε⁻¹ := by positivity
    have hpos2 : 0 ≤ 1 + C_π * δ⁻¹ + ε⁻¹ := by positivity
    have hpos3 : 0 ≤ 1 + C_π * δ⁻¹ + 2 * C_π * (δ * ε)⁻¹ := by positivity
    have hmax_le : max (1 + C_π * δ⁻¹) (max (2 * C_π * |ry| * (δ * ε)⁻¹) (|ry| * ε⁻¹)) ≤
        ((1 + C_π * δ⁻¹) + 2 * C_π * (δ * ε)⁻¹ + ε⁻¹) * (1 + |ry|) :=
      max_le (by nlinarith [abs_nonneg ry, hpos1])
        (max_le (by nlinarith [abs_nonneg ry, hpos2]) (by nlinarith [abs_nonneg ry, hpos3]))
    have habs_le : |drScore πS (areaProb P (A 0)) m e πA j
          (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') true -
        drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
          (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') true| ≤ B_c * (1 + |ry|) := by
      calc _ ≤ (ε * areaProb P (A 0) j)⁻¹ *
            max (1 + C_π * δ⁻¹) (max (2 * C_π * |ry| * (δ * ε)⁻¹) (|ry| * ε⁻¹)) *
            (2 * C_m + 1 + (C_π + 1)) :=
          hpt.trans (mul_le_mul_of_nonneg_left hsum4 (by positivity))
        _ ≤ (ε * areaProb P (A 0) j)⁻¹ *
            (((1 + C_π * δ⁻¹) + 2 * C_π * (δ * ε)⁻¹ + ε⁻¹) * (1 + |ry|)) *
            (2 * C_m + 1 + (C_π + 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmax_le (by positivity)) (by positivity)
        _ = B_c * (1 + |ry|) := by dsimp [B_c]; ring
    rw [← sq_abs]
    calc _ ≤ (B_c * (1 + |ry|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ ≤ 2 * B_c ^ 2 + 2 * B_c ^ 2 * |ry| ^ 2 := sq_mul_one_add_le (by positivity) (abs_nonneg ry)
      _ = 2 * B_c ^ 2 + 2 * B_c ^ 2 * ry ^ 2 := by rw [sq_abs]

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜] in
/-- Pointwise Lipschitz bound on `|drScore m e πA - drScore m₀ e πA|` when only the outcome
regression changes (independent of the outcome value `y`). -/
theorem abs_drScore_sub_m_le (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (m m₀ : Bool → 𝒳 → 𝒵 → ℝ) (e : 𝒳 → 𝒵 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool)
    {ε pJ δ C_π : ℝ} (hε : 0 < ε) (hpJ : 0 < pJ) (hδ : 0 < δ) (hC_π : 0 ≤ C_π)
    (hp_eq : p j = pJ) (hπS_lb : ε ≤ πS x j)
    (he_ov : δ ≤ e x z ∧ e x z ≤ 1 - δ) (hπA_bd : |πA j x z| ≤ C_π) :
    |drScore πS p m e πA j y x z t a s - drScore πS p m₀ e πA j y x z t a s| ≤
      boolInd s * ((ε * pJ)⁻¹ * (C_π * (δ⁻¹ + 1) + (1 + C_π)) *
        (|m false x z - m₀ false x z| + |m true x z - m₀ true x z|)) := by
  cases s
  · simp [drScore_def]
  · simp only [boolInd_true, one_mul]
    have hpj_pos : 0 < p j := hp_eq ▸ hpJ
    have hden_pos : 0 < πS x j * p j := mul_pos (hε.trans_le hπS_lb) hpj_pos
    have hinv_le : |(πS x j * p j)⁻¹| ≤ (ε * pJ)⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hden_pos)]
      exact inv_anti₀ (mul_pos hε hpJ) (hp_eq ▸ mul_le_mul_of_nonneg_right hπS_lb hpj_pos.le)
    have ha_le : |areaInd j a - πA j x z| ≤ 1 + C_π :=
      (abs_sub _ _).trans (add_le_add (by
        rw [abs_of_nonneg (areaInd_nonneg j a)]; exact areaInd_le_one j a) hπA_bd)
    set dm0 := m false x z - m₀ false x z
    set dm1 := m true x z - m₀ true x z
    have hsub_le : |dm1 - dm0| ≤ |dm0| + |dm1| :=
      (abs_sub _ _).trans_eq (add_comm _ _)
    have he_pos : 0 < e x z := hδ.trans_le he_ov.1
    have h1e_pos : 0 < 1 - e x z := by linarith [he_ov.2]
    cases t
    · have hid : drScore πS p m e πA j y x z false a true -
          drScore πS p m₀ e πA j y x z false a true = (πS x j * p j)⁻¹ *
            (πA j x z * (dm0 / (1 - e x z) + dm1 - dm0) +
              (areaInd j a - πA j x z) * (dm1 - dm0)) := by
        simp only [drScore_def, boolInd_true, boolInd_false, sub_zero, zero_mul, zero_div, dm0,
          dm1]
        ring
      have hdm0_inv : |dm0 / (1 - e x z)| ≤ δ⁻¹ * |dm0| := by
        rw [abs_div, abs_of_pos h1e_pos, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (by linarith [he_ov.2])) (abs_nonneg _)
      have hterm1 : |πA j x z * (dm0 / (1 - e x z) + dm1 - dm0)| ≤
          C_π * (δ⁻¹ + 1) * (|dm0| + |dm1|) := by
        rw [abs_mul]
        have hbr : |dm0 / (1 - e x z) + dm1 - dm0| ≤ (δ⁻¹ + 1) * (|dm0| + |dm1|) := by
          have htri1 := abs_add_le (dm0 / (1 - e x z)) (dm1 - dm0)
          rw [show dm0 / (1 - e x z) + dm1 - dm0 = dm0 / (1 - e x z) + (dm1 - dm0) by ring]
          calc |dm0 / (1 - e x z) + (dm1 - dm0)|
              ≤ |dm0 / (1 - e x z)| + |dm1 - dm0| := htri1
            _ ≤ δ⁻¹ * |dm0| + (|dm0| + |dm1|) := add_le_add hdm0_inv hsub_le
            _ ≤ (δ⁻¹ + 1) * (|dm0| + |dm1|) := by
                nlinarith [inv_nonneg.mpr hδ.le, abs_nonneg dm1]
        calc |πA j x z| * |dm0 / (1 - e x z) + dm1 - dm0|
            ≤ C_π * ((δ⁻¹ + 1) * (|dm0| + |dm1|)) :=
                mul_le_mul hπA_bd hbr (abs_nonneg _) hC_π
          _ = C_π * (δ⁻¹ + 1) * (|dm0| + |dm1|) := by ring
      have hterm2 : |(areaInd j a - πA j x z) * (dm1 - dm0)| ≤
          (1 + C_π) * (|dm0| + |dm1|) := by
        rw [abs_mul]; exact mul_le_mul ha_le hsub_le (abs_nonneg _) (by positivity)
      rw [hid, abs_mul, mul_assoc]
      refine mul_le_mul hinv_le ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      exact (add_le_add hterm1 hterm2).trans_eq (by ring)
    · have hid : drScore πS p m e πA j y x z true a true -
          drScore πS p m₀ e πA j y x z true a true = (πS x j * p j)⁻¹ *
            (πA j x z * (-(dm1 / e x z) + dm1 - dm0) +
              (areaInd j a - πA j x z) * (dm1 - dm0)) := by
        simp only [drScore_def, boolInd_true, sub_self, zero_mul, zero_div, dm0, dm1]; ring
      have hdm1_inv : |dm1 / e x z| ≤ δ⁻¹ * |dm1| := by
        rw [abs_div, abs_of_pos he_pos, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ he_ov.1) (abs_nonneg _)
      have hterm1 : |πA j x z * (-(dm1 / e x z) + dm1 - dm0)| ≤
          C_π * (δ⁻¹ + 1) * (|dm0| + |dm1|) := by
        rw [abs_mul]
        have hbr : |-(dm1 / e x z) + dm1 - dm0| ≤ (δ⁻¹ + 1) * (|dm0| + |dm1|) := by
          rw [show -(dm1 / e x z) + dm1 - dm0 = -(dm1 / e x z) + (dm1 - dm0) by ring]
          calc |-(dm1 / e x z) + (dm1 - dm0)|
              ≤ |-(dm1 / e x z)| + |dm1 - dm0| := abs_add_le _ _
            _ = |dm1 / e x z| + |dm1 - dm0| := by rw [abs_neg]
            _ ≤ δ⁻¹ * |dm1| + (|dm0| + |dm1|) := add_le_add hdm1_inv hsub_le
            _ ≤ (δ⁻¹ + 1) * (|dm0| + |dm1|) := by
                nlinarith [inv_nonneg.mpr hδ.le, abs_nonneg dm0]
        calc |πA j x z| * |-(dm1 / e x z) + dm1 - dm0|
            ≤ C_π * ((δ⁻¹ + 1) * (|dm0| + |dm1|)) :=
                mul_le_mul hπA_bd hbr (abs_nonneg _) hC_π
          _ = C_π * (δ⁻¹ + 1) * (|dm0| + |dm1|) := by ring
      have hterm2 : |(areaInd j a - πA j x z) * (dm1 - dm0)| ≤
          (1 + C_π) * (|dm0| + |dm1|) := by
        rw [abs_mul]; exact mul_le_mul ha_le hsub_le (abs_nonneg _) (by positivity)
      rw [hid, abs_mul, mul_assoc]
      refine mul_le_mul hinv_le ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      exact (add_le_add hterm1 hterm2).trans_eq (by ring)

/-- $L^2$ integrability and survey-$L^2$ Lipschitz bound for `drScore m e πA - drScore m₀ e πA`
with fixed working nuisances `(e, πA)` and $L^2(P_{S=1})$ outcome regressions `m`, `m₀`. -/
theorem integrable_and_integral_drScore_m_diff_sq_le
    [MeasurableSingletonClass 𝒜]
    (hX₀ : Measurable (X 0)) (hZ₀ : Measurable (Z 0))
    (hA₀ : Measurable (A 0)) (hS₀ : Measurable (S 0)) (hT₀ : Measurable (T 0))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    {ε δ C_π : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hC_π : 0 ≤ C_π)
    (hπS_lb : ∀ x, ε ≤ πS x j)
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (hm₀_meas : ∀ t, Measurable (Function.uncurry (m₀ t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    (he_ov : ∀ᵐ ω' ∂(sampledMeasure P (S 0)),
      δ ≤ e (X 0 ω') (Z 0 ω') ∧ e (X 0 ω') (Z 0 ω') ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω' ∂(sampledMeasure P (S 0)), |πA j (X 0 ω') (Z 0 ω')| ≤ C_π)
    (hm_diff : ∀ t, MemLp (fun ω' ↦ m t (X 0 ω') (Z 0 ω') - m₀ t (X 0 ω') (Z 0 ω'))
      2 (sampledMeasure P (S 0)))
    (yfn : Ω → ℝ) :
    let C_m2 : ℝ := 2 * ((ε * areaProb P (A 0) j)⁻¹ * (C_π * (δ⁻¹ + 1) + (1 + C_π))) ^ 2
    Integrable (fun ω' ↦ (drScore πS (areaProb P (A 0)) m e πA j
        (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ e πA j
        (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2) P ∧
    ∫ ω', (drScore πS (areaProb P (A 0)) m e πA j
        (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ e πA j
        (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2 ∂P ≤
      P.real {ω | S 0 ω = true} * C_m2 *
        (l2SurveyNorm P (X 0) (Z 0) (S 0) (m false) (m₀ false) ^ 2 +
          l2SurveyNorm P (X 0) (Z 0) (S 0) (m true) (m₀ true) ^ 2) := by
  have hS0 : P {ω | S 0 ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX₀ hA₀ hS₀ hπS hov
  have hp_pos : 0 < areaProb P (A 0) j := areaProb_pos_of_overlap hX₀ hZ₀ hA₀ hS₀ hπS hπA₀ hov j
  set K_m : ℝ := (ε * areaProb P (A 0) j)⁻¹ * (C_π * (δ⁻¹ + 1) + (1 + C_π))
  set C_m2 : ℝ := 2 * K_m ^ 2
  have hae_le : ∀ᵐ ω' ∂P,
      (drScore πS (areaProb P (A 0)) m e πA j
          (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
        drScore πS (areaProb P (A 0)) m₀ e πA j
          (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2 ≤
      boolInd (S 0 ω') * (C_m2 *
        ((m false (X 0 ω') (Z 0 ω') - m₀ false (X 0 ω') (Z 0 ω')) ^ 2 +
          (m true (X 0 ω') (Z 0 ω') - m₀ true (X 0 ω') (Z 0 ω')) ^ 2)) := by
    filter_upwards [ae_imp_of_ae_sampledMeasure hS₀ he_ov,
      ae_imp_of_ae_sampledMeasure hS₀ hπA_bd] with ω' he' hπA'
    cases hSω' : S 0 ω'
    · simp [drScore_def]
    · simp only [boolInd_true, one_mul]
      have hpt := abs_drScore_sub_m_le πS (areaProb P (A 0)) m m₀ e πA j (yfn ω') (X 0 ω')
        (Z 0 ω') (T 0 ω') (A 0 ω') true hε hp_pos hδ hC_π rfl (hπS_lb (X 0 ω'))
        (he' hSω') (hπA' hSω')
      simp only [boolInd_true, one_mul] at hpt
      set a0 := m false (X 0 ω') (Z 0 ω') - m₀ false (X 0 ω') (Z 0 ω')
      set a1 := m true (X 0 ω') (Z 0 ω') - m₀ true (X 0 ω') (Z 0 ω')
      have hsq2 : (|a0| + |a1|) ^ 2 ≤ 2 * (a0 ^ 2 + a1 ^ 2) := by
        nlinarith [sq_nonneg (|a0| - |a1|), sq_abs a0, sq_abs a1]
      calc _ = |drScore πS (areaProb P (A 0)) m e πA j
              (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') true -
            drScore πS (areaProb P (A 0)) m₀ e πA j
              (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') true| ^ 2 := (sq_abs _).symm
        _ ≤ (K_m * (|a0| + |a1|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpt 2
        _ = K_m ^ 2 * (|a0| + |a1|) ^ 2 := by ring
        _ ≤ K_m ^ 2 * (2 * (a0 ^ 2 + a1 ^ 2)) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
        _ = C_m2 * (a0 ^ 2 + a1 ^ 2) := by dsimp [C_m2]; ring
  have hint_sq_mem : ∀ t, Integrable (fun ω' ↦ boolInd (S 0 ω') *
      (m t (X 0 ω') (Z 0 ω') - m₀ t (X 0 ω') (Z 0 ω')) ^ 2) P := fun t ↦ by
    refine (memLp_boolInd_mul_of_memLp_sampled hS₀ (hm_diff t)).integrable_sq.congr
      (Eventually.of_forall fun ω' ↦ ?_)
    dsimp only [Pi.pow_apply]; cases hSω' : S 0 ω' <;> simp
  have hint_maj : Integrable (fun ω' ↦ boolInd (S 0 ω') * (C_m2 *
      ((m false (X 0 ω') (Z 0 ω') - m₀ false (X 0 ω') (Z 0 ω')) ^ 2 +
        (m true (X 0 ω') (Z 0 ω') - m₀ true (X 0 ω') (Z 0 ω')) ^ 2))) P :=
    ((hint_sq_mem false).add (hint_sq_mem true)).const_mul C_m2 |>.congr
      (Eventually.of_forall fun ω' ↦ by dsimp only [Pi.add_apply]; ring)
  have heq_y0 : (fun ω' ↦ (drScore πS (areaProb P (A 0)) m e πA j
      (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
    drScore πS (areaProb P (A 0)) m₀ e πA j
      (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2) =
    fun ω' ↦ (drScore πS (areaProb P (A 0)) m e πA j
      0 (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
    drScore πS (areaProb P (A 0)) m₀ e πA j
      0 (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2 := by
    ext ω'; congr 1; cases S 0 ω' <;> cases T 0 ω' <;> simp [drScore_def] <;> ring
  have hdiff_meas : Measurable (fun ω' ↦ (drScore πS (areaProb P (A 0)) m e πA j
      0 (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
    drScore πS (areaProb P (A 0)) m₀ e πA j
      0 (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2) := by
    have hxz := hX₀.prodMk hZ₀
    have hm_0 := (hm_meas false).comp hxz; have hm_1 := (hm_meas true).comp hxz
    have hm0_0 := (hm₀_meas false).comp hxz; have hm0_1 := (hm₀_meas true).comp hxz
    have he1 := he_meas.comp hxz; have hπ1 := hπA_meas.comp hxz
    have hπS_m := (isSamplingProb_meas hπS j).comp hX₀
    have hbool_s := measurable_boolInd_comp hS₀
    have harea_a := measurable_areaInd_comp hA₀ j
    have hbool_t := measurable_boolInd_comp hT₀
    have hscore : ∀ m' : Bool → 𝒳 → 𝒵 → ℝ,
        Measurable (fun ω' ↦ m' false (X 0 ω') (Z 0 ω')) →
        Measurable (fun ω' ↦ m' true (X 0 ω') (Z 0 ω')) →
        Measurable (fun ω' ↦ drScore πS (areaProb P (A 0)) m' e πA j
          0 (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) := fun m' h0 h1 ↦ by
      simp only [drScore_def]
      exact (((hbool_s.div hπS_m).mul (hπ1.div measurable_const)).mul
        ((((((hbool_t.mul (measurable_const.sub h1)).div he1).sub
          (((measurable_const.sub hbool_t).mul (measurable_const.sub h0)).div
            (measurable_const.sub he1))).add h1).sub h0))).add
        (((hbool_s.div hπS_m).mul ((harea_a.sub hπ1).div measurable_const)).mul (h1.sub h0))
    exact ((hscore m hm_0 hm_1).sub (hscore m₀ hm0_0 hm0_1)).pow_const 2
  have hf_int : Integrable (fun ω' ↦ (drScore πS (areaProb P (A 0)) m e πA j
      (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
    drScore πS (areaProb P (A 0)) m₀ e πA j
      (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2) P := by
    rw [heq_y0]
    refine hint_maj.mono' hdiff_meas.aestronglyMeasurable ?_
    filter_upwards [hae_le] with ω' hω'
    rw [Real.norm_of_nonneg (sq_nonneg _), ← congr_fun heq_y0 ω']
    exact hω'
  have hint_eq : ∫ ω', boolInd (S 0 ω') * (C_m2 *
      ((m false (X 0 ω') (Z 0 ω') - m₀ false (X 0 ω') (Z 0 ω')) ^ 2 +
        (m true (X 0 ω') (Z 0 ω') - m₀ true (X 0 ω') (Z 0 ω')) ^ 2)) ∂P =
      P.real {ω | S 0 ω = true} * C_m2 *
        (l2SurveyNorm P (X 0) (Z 0) (S 0) (m false) (m₀ false) ^ 2 +
          l2SurveyNorm P (X 0) (Z 0) (S 0) (m true) (m₀ true) ^ 2) := by
    have hq_int : ∀ {f f₀ : 𝒳 → 𝒵 → ℝ},
        ∫ ω', (f (X 0 ω') (Z 0 ω') - f₀ (X 0 ω') (Z 0 ω')) ^ 2 ∂(sampledMeasure P (S 0)) =
          l2SurveyNorm P (X 0) (Z 0) (S 0) f f₀ ^ 2 := fun {_ _} ↦ by
      rw [l2SurveyNorm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hadd := integral_add (hm_diff false).integrable_sq (hm_diff true).integrable_sq
    rw [integral_boolInd_mul_eq hS₀ hS0, integral_const_mul]
    erw [hadd]
    rw [hq_int, hq_int]; ring
  exact ⟨hf_int, (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint_maj hae_le).trans_eq hint_eq⟩

/-- `L²` integrability of the survey-masked oracle outcome residual at unit `0`. -/
theorem memLp_resid_zero
    [StandardBorelSpace Ω]
    (hX₀ : Measurable (X 0)) (hZ₀ : Measurable (Z 0)) (hA₀ : Measurable (A 0))
    (hT₀ : Measurable (T 0)) (hS₀ : Measurable (S 0))
    (hY₀_meas : Measurable (Y 0 false)) (hY₁_meas : Measurable (Y 0 true))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) hX₀ hZ₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hSA1 : HasSecondMoments P (T 0) (Y 0)) :
    MemLp (fun ω' ↦ boolInd (S 0 ω') *
      (realizedOutcome (T 0) (Y 0) ω' - m₀ (T 0 ω') (X 0 ω') (Z 0 ω'))) 2 P := by
  have hY_real : MemLp (realizedOutcome (T 0) (Y 0)) 2 P := hSA1
  have hY_bd : MemLp (fun ω' ↦ boolInd (S 0 ω') * realizedOutcome (T 0) (Y 0) ω') 2 P := by
    rw [show (fun ω' ↦ boolInd (S 0 ω') * realizedOutcome (T 0) (Y 0) ω') =
        Set.indicator {ω | S 0 ω = true} (realizedOutcome (T 0) (Y 0)) from by
      ext ω'; cases hS0 : S 0 ω' <;> simp [hS0]]
    exact hY_real.indicator (hS₀ (measurableSet_singleton true)).nullMeasurableSet
  have hY_2Q : ∀ t, MemLp (Y 0 t) 2 (sampledMeasure P (S 0)) := fun t ↦
    memLp_two_potential_sampled_of_realized hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hSA1
      hπS he₀ hA2 hov t
  have hm0_2 : MemLp (fun ω' ↦ boolInd (S 0 ω') * m₀ (T 0 ω') (X 0 ω') (Z 0 ω')) 2 P := by
    have hm_t := fun t ↦ memLp_boolInd_mul_of_memLp_sampled hS₀
      (memLp_two_outcomeReg_of_sampled hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas
        (hY_2Q false) (hY_2Q true) hπS he₀ hm₀ hA2 hov t)
    have hrew : (fun ω' ↦ boolInd (S 0 ω') * m₀ (T 0 ω') (X 0 ω') (Z 0 ω')) =
        Set.indicator {ω | T 0 ω = true}
          (fun ω' ↦ boolInd (S 0 ω') * m₀ true (X 0 ω') (Z 0 ω')) +
        Set.indicator {ω | T 0 ω = false}
          (fun ω' ↦ boolInd (S 0 ω') * m₀ false (X 0 ω') (Z 0 ω')) := by
      ext ω'; cases hT0 : T 0 ω' <;> simp [hT0]
    rw [hrew]
    exact ((hm_t true).indicator (hT₀ (measurableSet_singleton true)).nullMeasurableSet).add
      ((hm_t false).indicator (hT₀ (measurableSet_singleton false)).nullMeasurableSet)
  exact (hY_bd.sub hm0_2).ae_eq (Eventually.of_forall fun ω' ↦ by dsimp; ring)

/-- Fold-level out-of-fold $L^2$ convergence of `drScore (mHat n k, eHat n k, πAHat n k) -
drScore (m₀, e₀, πA₀)` to `0` under `(SA1)`–`(SA2)` and a uniform survey-$L^2$ bound `C_m` on
`mHat - m₀`. -/
theorem tendsto_integral_drScore_diff_sq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    (hX₀ : Measurable (X 0)) (hZ₀ : Measurable (Z 0)) (hA₀ : Measurable (A 0))
    (hT₀ : Measurable (T 0)) (hS₀ : Measurable (S 0))
    (hY₀_meas : Measurable (Y 0 false)) (hY₁_meas : Measurable (Y 0 true))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) hX₀ hZ₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (hSA1 : HasSecondMoments P (T 0) (Y 0))
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    {C_m : ℝ} (hC_m : 0 ≤ C_m)
    (hm_l2_bd : ∀ n k ω t, l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω t) (m₀ t) ≤ C_m)
    (k : Fin K) :
    Tendsto (fun n ↦ ∫ ω, (∫ ω', (drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω)
        (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω')
          (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) (Y 0) ω')
        (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2 ∂P) ∂P) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hπS_Ioo, hπA₀_Ioo, he₀_Ioo⟩ := hasAreaCausalOverlap_iff.mp hov
  obtain ⟨δ, C_π, hδ, hC_π, hm_m, he_m, hπA_m, hm_2, he_ov, hπA_bd⟩ := hSA2.1
  have hp_pos : 0 < areaProb P (A 0) j := areaProb_pos_of_overlap hX₀ hZ₀ hA₀ hS₀ hπS hπA₀ hov j
  have hS0 : P {ω | S 0 ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX₀ hA₀ hS₀ hπS hov
  have hY_2Q : ∀ t, MemLp (Y 0 t) 2 (sampledMeasure P (S 0)) := fun t ↦
    memLp_two_potential_sampled_of_realized hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hSA1
      hπS he₀ hA2 hov t
  have hm₀_2Q : ∀ t, MemLp (fun ω' ↦ m₀ t (X 0 ω') (Z 0 ω')) 2 (sampledMeasure P (S 0)) := fun t ↦
    memLp_two_outcomeReg_of_sampled hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas (hY_2Q false) (hY_2Q true)
      hπS he₀ hm₀ hA2 hov t
  let r : Ω → ℝ := fun ω' ↦ boolInd (S 0 ω') *
    (realizedOutcome (T 0) (Y 0) ω' - m₀ (T 0 ω') (X 0 ω') (Z 0 ω'))
  have hr_meas : Measurable r := by
    have hbool_s := measurable_boolInd_comp hS₀
    have hbool_t := measurable_boolInd_comp hT₀
    have hy_m : Measurable (realizedOutcome (T 0) (Y 0)) := by
      have : realizedOutcome (T 0) (Y 0) = fun ω' ↦
          boolInd (T 0 ω') * Y 0 true ω' + (1 - boolInd (T 0 ω')) * Y 0 false ω' := by
        ext ω'; rw [realizedOutcome_apply]; cases _h : T 0 ω' <;> simp
      rw [this]; exact (hbool_t.mul hY₁_meas).add ((measurable_const.sub hbool_t).mul hY₀_meas)
    have hm_t_m : Measurable (fun ω' ↦ m₀ (T 0 ω') (X 0 ω') (Z 0 ω')) := by
      have : (fun ω' ↦ m₀ (T 0 ω') (X 0 ω') (Z 0 ω')) = fun ω' ↦
          boolInd (T 0 ω') * m₀ true (X 0 ω') (Z 0 ω') +
            (1 - boolInd (T 0 ω')) * m₀ false (X 0 ω') (Z 0 ω') := by
        ext ω'; cases _h : T 0 ω' <;> simp
      rw [this]
      exact (hbool_t.mul ((isOutcomeRegression_meas hm₀ true).comp (hX₀.prodMk hZ₀))).add
        ((measurable_const.sub hbool_t).mul
          ((isOutcomeRegression_meas hm₀ false).comp (hX₀.prodMk hZ₀)))
    exact hbool_s.mul (hy_m.sub hm_t_m)
  have hr_2 := memLp_resid_zero hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hπS he₀ hm₀ hA2 hov hSA1
  let B_const := (ε * areaProb P (A 0) j)⁻¹ *
    ((1 + C_π * δ⁻¹) + 2 * C_π * (δ * ε)⁻¹ + ε⁻¹) * (2 * 0 + 1 + (C_π + 1))
  let G_dom : Ω → ℝ := fun ω' ↦ 2 * B_const ^ 2 + 2 * B_const ^ 2 * r ω' ^ 2
  have hG_int : Integrable G_dom P := (integrable_const _).add (hr_2.integrable_sq.const_mul _)
  have htail_lim : Tendsto (fun M : ℕ ↦ ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P)
      atTop (𝓝 0) := by
    have hset : ∀ M : ℕ, {ω' | (M : ℝ) < |r ω'|} = {ω' | (M : ℝ) < ‖r ω'‖} := fun M ↦ by
      simp only [Real.norm_eq_abs]
    have hrew : ∀ M : ℕ, ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P =
        ∫ ω', {ω' | (M : ℝ) < |r ω'|}.indicator G_dom ω' ∂P := fun M ↦ by
      rw [hset]; exact (integral_indicator (measurableSet_Ioi.preimage hr_meas.norm)).symm
    simp_rw [hrew]
    have hdom := tendsto_integral_of_dominated_convergence
      (F := fun (M : ℕ) ω' ↦ {ω' | (M : ℝ) < |r ω'|}.indicator G_dom ω')
      (f := fun _ ↦ (0 : ℝ)) G_dom
      (fun M ↦ by
        have hm : MeasurableSet {ω' | (M : ℝ) < |r ω'|} := by
          rw [hset]; exact measurableSet_Ioi.preimage hr_meas.norm
        exact hG_int.aestronglyMeasurable.indicator hm)
      hG_int
      (fun M ↦ Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs]
        by_cases hMω : (M : ℝ) < |r ω'|
        · rw [Set.indicator_of_mem hMω, abs_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hMω, abs_zero]; positivity)
      (Eventually.of_forall fun ω' ↦ by
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt |r ω'|
        refine tendsto_atTop_of_eventually_const fun M (hM : M₀ ≤ M) ↦ ?_
        have hnot : ω' ∉ {ω' | (M : ℝ) < |r ω'|} := by
          simp only [Set.mem_ofPred_eq, not_lt]; exact hM₀.le.trans (Nat.cast_le.mpr hM)
        exact Set.indicator_of_notMem hnot G_dom)
    simpa only [integral_zero] using hdom
  have he_ae : ∀ n ω, ∀ᵐ ω' ∂(sampledMeasure P (S 0)),
      |eHat n k ω (X 0 ω') (Z 0 ω') - e₀ (X 0 ω') (Z 0 ω')| ≤ 1 := fun n ω ↦
    (he_ov n k ω).mono fun ω' hω' ↦ abs_le.mpr
      ⟨by linarith [hω'.1, (he₀_Ioo (X 0 ω') (Z 0 ω')).2, hε, hδ],
       by linarith [hω'.2, (he₀_Ioo (X 0 ω') (Z 0 ω')).1, hε, hδ]⟩
  have hπA_ae : ∀ n ω, ∀ᵐ ω' ∂(sampledMeasure P (S 0)),
      |πAHat n k ω j (X 0 ω') (Z 0 ω') - πA₀ j (X 0 ω') (Z 0 ω')| ≤ C_π + 1 := fun n ω ↦
    (hπA_bd n k ω).mono fun ω' hω' ↦ (abs_sub _ _).trans (add_le_add hω' (abs_le.mpr
      ⟨by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).1, hε],
       by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).2, hε]⟩))
  have hm0_m := l2SurveyNorm_measurable_of_prod (P := P) (S₀ := S 0) hX₀ hZ₀
    (f := fun n ω x z ↦ mHat n k ω false x z) (fun n ↦ hm_m n k false)
    (isOutcomeRegression_meas hm₀ false)
  have hm1_m := l2SurveyNorm_measurable_of_prod (P := P) (S₀ := S 0) hX₀ hZ₀
    (f := fun n ω x z ↦ mHat n k ω true x z) (fun n ↦ hm_m n k true)
    (isOutcomeRegression_meas hm₀ true)
  have he_m_m := l2SurveyNorm_measurable_of_prod (P := P) (S₀ := S 0) hX₀ hZ₀
    (fun n ↦ he_m n k) (isSamplePropensity_meas he₀)
  have hπA_m_m := l2SurveyNorm_measurable_of_prod (P := P) (S₀ := S 0) hX₀ hZ₀
    (f := fun n ω x z ↦ πAHat n k ω j x z) (fun n ↦ hπA_m n k)
    (isSampleAreaProb_meas hπA₀ j)
  have hm0_int : ∀ n, Integrable (fun ω ↦
      l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2) P := fun n ↦
    integrable_l2SurveyNorm_sq_of_bound (hm0_m n) (fun ω ↦ hm_l2_bd n k ω false)
  have hm1_int : ∀ n, Integrable (fun ω ↦
      l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2) P := fun n ↦
    integrable_l2SurveyNorm_sq_of_bound (hm1_m n) (fun ω ↦ hm_l2_bd n k ω true)
  have he_int : ∀ n, Integrable (fun ω ↦
      l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2) P := fun n ↦
    integrable_l2SurveyNorm_sq_of_bound (he_m_m n)
      (fun ω ↦ l2SurveyNorm_le_of_ae_bound zero_le_one (he_ae n ω))
  have hπA_int : ∀ n, Integrable (fun ω ↦
      l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) P := fun n ↦
    integrable_l2SurveyNorm_sq_of_bound (hπA_m_m n)
      (fun ω ↦ l2SurveyNorm_le_of_ae_bound (by positivity) (hπA_ae n ω))
  have hint_n : ∀ n, Integrable (fun ω ↦
      l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) P := fun n ↦
    (((hm0_int n).add (hm1_int n)).add (he_int n)).add (hπA_int n)
  have hnorm_sum_lim : Tendsto (fun n ↦ ∫ ω,
      (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) ∂P) atTop (𝓝 0) := by
    have hm0_lim := tendsto_integral_l2SurveyNorm_sq_zero hm0_m hC_m
      (fun n ω ↦ hm_l2_bd n k ω false)
      (tendstoInMeasure_l2SurveyNorm_of_quarter_rate (hSA2.2.1 k false))
    have hm1_lim := tendsto_integral_l2SurveyNorm_sq_zero hm1_m hC_m
      (fun n ω ↦ hm_l2_bd n k ω true)
      (tendstoInMeasure_l2SurveyNorm_of_quarter_rate (hSA2.2.1 k true))
    have he_lim := tendsto_integral_l2SurveyNorm_sq_zero he_m_m zero_le_one
      (fun n ω ↦ l2SurveyNorm_le_of_ae_bound zero_le_one (he_ae n ω))
      (tendstoInMeasure_l2SurveyNorm_of_quarter_rate (hSA2.2.2.1 k))
    have hπA_lim := tendsto_integral_l2SurveyNorm_sq_zero hπA_m_m (by positivity)
      (fun n ω ↦ l2SurveyNorm_le_of_ae_bound (by positivity) (hπA_ae n ω))
      (tendstoInMeasure_l2SurveyNorm_of_quarter_rate (hSA2.2.2.2 k))
    have hsplit : ∀ n, ∫ ω, (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) ∂P =
        (∫ ω, l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 ∂P) +
        (∫ ω, l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2 ∂P) +
        (∫ ω, l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 ∂P) +
        (∫ ω, l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2 ∂P) := fun n ↦ by
      have h1 := integral_add (((hm0_int n).add (hm1_int n)).add (he_int n)) (hπA_int n)
      have h2 := integral_add ((hm0_int n).add (hm1_int n)) (he_int n)
      have h3 := integral_add (hm0_int n) (hm1_int n)
      simp only [Pi.add_apply] at h1 h2 h3; rw [h1, h2, h3]
    simp_rw [hsplit]
    simpa using ((hm0_lim.add hm1_lim).add he_lim).add hπA_lim
  have hscore_eπ_meas : ∀ (n : ℕ) (ω : Ω) (yfn : Ω → ℝ), Measurable yfn →
      Measurable (fun ω' ↦ (drScore πS (areaProb P (A 0)) m₀ (eHat n k ω)
          (πAHat n k ω) j (yfn ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
        drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (yfn ω')
          (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2) := fun n ω yfn hyfn ↦ by
    have hxz := hX₀.prodMk hZ₀
    have he1 : Measurable (fun ω' ↦ eHat n k ω (X 0 ω') (Z 0 ω')) :=
      (he_m n k).comp (measurable_const.prodMk hxz)
    have hπ1 : Measurable (fun ω' ↦ πAHat n k ω j (X 0 ω') (Z 0 ω')) :=
      (hπA_m n k).comp (measurable_const.prodMk hxz)
    have hm0_0 : Measurable (fun ω' ↦ m₀ false (X 0 ω') (Z 0 ω')) :=
      (isOutcomeRegression_meas hm₀ false).comp hxz
    have hm0_1 : Measurable (fun ω' ↦ m₀ true (X 0 ω') (Z 0 ω')) :=
      (isOutcomeRegression_meas hm₀ true).comp hxz
    have he0_0 : Measurable (fun ω' ↦ e₀ (X 0 ω') (Z 0 ω')) :=
      (isSamplePropensity_meas he₀).comp hxz
    have hπ0_0 : Measurable (fun ω' ↦ πA₀ j (X 0 ω') (Z 0 ω')) :=
      (isSampleAreaProb_meas hπA₀ j).comp hxz
    have hπS_m := (isSamplingProb_meas hπS j).comp hX₀
    have hbool_s := measurable_boolInd_comp hS₀
    have harea_a := measurable_areaInd_comp hA₀ j
    have hbool_t := measurable_boolInd_comp hT₀
    simp only [drScore_def]
    have hs1 : Measurable (fun ω' ↦
        boolInd (S 0 ω') / πS (X 0 ω') j * (πAHat n k ω j (X 0 ω') (Z 0 ω') / areaProb P (A 0) j) *
            (boolInd (T 0 ω') * (yfn ω' - m₀ true (X 0 ω') (Z 0 ω')) /
                eHat n k ω (X 0 ω') (Z 0 ω') -
              (1 - boolInd (T 0 ω')) * (yfn ω' - m₀ false (X 0 ω') (Z 0 ω')) /
                (1 - eHat n k ω (X 0 ω') (Z 0 ω')) +
              m₀ true (X 0 ω') (Z 0 ω') - m₀ false (X 0 ω') (Z 0 ω')) +
          boolInd (S 0 ω') / πS (X 0 ω') j *
              ((areaInd j (A 0 ω') - πAHat n k ω j (X 0 ω') (Z 0 ω')) / areaProb P (A 0) j) *
            (m₀ true (X 0 ω') (Z 0 ω') - m₀ false (X 0 ω') (Z 0 ω'))) :=
      (((hbool_s.div hπS_m).mul (hπ1.div measurable_const)).mul
        ((((((hbool_t.mul (hyfn.sub hm0_1)).div he1).sub
          (((measurable_const.sub hbool_t).mul (hyfn.sub hm0_0)).div
            (measurable_const.sub he1))).add hm0_1).sub hm0_0))).add
        (((hbool_s.div hπS_m).mul ((harea_a.sub hπ1).div measurable_const)).mul (hm0_1.sub hm0_0))
    have hs0 : Measurable (fun ω' ↦
        boolInd (S 0 ω') / πS (X 0 ω') j * (πA₀ j (X 0 ω') (Z 0 ω') / areaProb P (A 0) j) *
            (boolInd (T 0 ω') * (yfn ω' - m₀ true (X 0 ω') (Z 0 ω')) / e₀ (X 0 ω') (Z 0 ω') -
              (1 - boolInd (T 0 ω')) * (yfn ω' - m₀ false (X 0 ω') (Z 0 ω')) /
                (1 - e₀ (X 0 ω') (Z 0 ω')) +
              m₀ true (X 0 ω') (Z 0 ω') - m₀ false (X 0 ω') (Z 0 ω')) +
          boolInd (S 0 ω') / πS (X 0 ω') j *
              ((areaInd j (A 0 ω') - πA₀ j (X 0 ω') (Z 0 ω')) / areaProb P (A 0) j) *
            (m₀ true (X 0 ω') (Z 0 ω') - m₀ false (X 0 ω') (Z 0 ω'))) :=
      (((hbool_s.div hπS_m).mul (hπ0_0.div measurable_const)).mul
        ((((((hbool_t.mul (hyfn.sub hm0_1)).div he0_0).sub
          (((measurable_const.sub hbool_t).mul (hyfn.sub hm0_0)).div
            (measurable_const.sub he0_0))).add hm0_1).sub hm0_0))).add
        (((hbool_s.div hπS_m).mul ((harea_a.sub hπ0_0).div measurable_const)).mul (hm0_1.sub hm0_0))
    exact (hs1.sub hs0).pow_const 2
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htail_lim) (η / 4) (by positivity))
  have hM_tail : ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P < η / 4 := by
    have h0 := hM M le_rfl
    have hmeas_M : MeasurableSet {ω' | (M : ℝ) < |r ω'|} := by
      have : {ω' | (M : ℝ) < |r ω'|} = {ω' | (M : ℝ) < ‖r ω'‖} := by simp [Real.norm_eq_abs]
      rw [this]; exact measurableSet_Ioi.preimage hr_meas.norm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
      hmeas_M fun _ _ ↦ by positivity)] at h0
  let L_M := drScoreLipschitzConst (P.real {ω | S 0 ω = true}) ε (areaProb P (A 0) j) δ C_π (M : ℝ)
  let C_m2 := 2 * ((ε * areaProb P (A 0) j)⁻¹ * (C_π * (δ⁻¹ + 1) + (1 + C_π))) ^ 2
  let K_tot : ℝ := 2 * max (P.real {ω | S 0 ω = true} * C_m2) L_M
  have hL_nonneg : 0 ≤ L_M := by dsimp [L_M]; rw [drScoreLipschitzConst_def]; dsimp; positivity
  have hK_nonneg : 0 ≤ K_tot := by dsimp [K_tot]; positivity
  let YM : Bool → Ω → ℝ := fun t ω' ↦
    if |Y 0 t ω' - m₀ t (X 0 ω') (Z 0 ω')| ≤ (M : ℝ) then Y 0 t ω' else m₀ t (X 0 ω') (Z 0 ω')
  have hYM_meas : ∀ t, Measurable (YM t) := fun t ↦ by
    have hYt : Measurable (Y 0 t) := by cases t <;> assumption
    classical
    exact Measurable.ite ((continuous_abs.measurable.comp
        (hYt.sub ((isOutcomeRegression_meas hm₀ t).comp (hX₀.prodMk hZ₀))))
      measurableSet_Iic) hYt ((isOutcomeRegression_meas hm₀ t).comp (hX₀.prodMk hZ₀))
  have hYM_res : ∀ ω',
      |realizedOutcome (T 0) YM ω' - m₀ (T 0 ω') (X 0 ω') (Z 0 ω')| ≤ (M : ℝ) := fun ω' ↦ by
    dsimp [realizedOutcome, YM]; split_ifs <;> simp_all
  have hYM_eq : ∀ ω', |r ω'| ≤ (M : ℝ) → S 0 ω' = true →
      realizedOutcome (T 0) YM ω' = realizedOutcome (T 0) (Y 0) ω' := fun ω' hle hS ↦ by
    dsimp only [r] at hle
    rw [hS, boolInd_true, one_mul] at hle
    rw [realizedOutcome_apply, realizedOutcome_apply]
    dsimp only [YM]
    split_ifs with hcond
    · rfl
    · exact absurd hle hcond
  have htrunc_le : ∀ n ω, (∫ ω', (drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω)
        (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω')
          (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) (Y 0) ω')
        (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2 ∂P) ≤
      K_tot * (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) +
      2 * ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P := fun n ω ↦ by
    let fm : Ω → ℝ := fun ω' ↦ (drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω)
        (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω')
          (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ (eHat n k ω) (πAHat n k ω) j
        (realizedOutcome (T 0) (Y 0) ω')
          (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2
    let fY : Ω → ℝ := fun ω' ↦ (drScore πS (areaProb P (A 0)) m₀ (eHat n k ω)
        (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω')
          (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) (Y 0) ω')
        (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2
    let fYM : Ω → ℝ := fun ω' ↦ (drScore πS (areaProb P (A 0)) m₀ (eHat n k ω)
        (πAHat n k ω) j (realizedOutcome (T 0) YM ω')
          (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) YM ω')
        (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2
    have hm_zero_bd : ∀ t, ∀ᵐ ω' ∂(sampledMeasure P (S 0)),
        |m₀ t (X 0 ω') (Z 0 ω') - m₀ t (X 0 ω') (Z 0 ω')| ≤ 0 := fun _ ↦
      Eventually.of_forall fun _ ↦ by simp
    have hdom_Y := drScore_diff_sq_ae_dom (T := T) hS₀ j hp_pos hε hδ hC_π le_rfl
      (fun x ↦ (hπS_Ioo j x).1.le) hπA₀_Ioo he₀_Ioo hm_zero_bd (he_ov n k ω) (hπA_bd n k ω)
      (realizedOutcome (T 0) (Y 0))
    have hdom_YM := drScore_diff_sq_ae_dom (T := T) hS₀ j hp_pos hε hδ hC_π le_rfl
      (fun x ↦ (hπS_Ioo j x).1.le) hπA₀_Ioo he₀_Ioo hm_zero_bd (he_ov n k ω) (hπA_bd n k ω)
      (realizedOutcome (T 0) YM)
    have hreal_m : ∀ Y' : Bool → Ω → ℝ, Measurable (Y' false) → Measurable (Y' true) →
        Measurable (realizedOutcome (T 0) Y') := fun Y' h0 h1 ↦ by
      have hbt := measurable_boolInd_comp hT₀
      have hrw : realizedOutcome (T 0) Y' = fun ω' ↦
          boolInd (T 0 ω') * Y' true ω' + (1 - boolInd (T 0 ω')) * Y' false ω' := by
        ext ω'; rw [realizedOutcome_apply]; cases _h : T 0 ω' <;> simp
      rw [hrw]; exact (hbt.mul h1).add ((measurable_const.sub hbt).mul h0)
    have hfY_int : Integrable fY P := hG_int.mono'
      (hscore_eπ_meas n ω _ (hreal_m (Y 0) hY₀_meas hY₁_meas)).aestronglyMeasurable
      (hdom_Y.mono fun ω' hω' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hω')
    have hm_int_bd := integrable_and_integral_drScore_m_diff_sq_le hX₀ hZ₀ hA₀ hS₀ hT₀
      hπS hπA₀ hov j hε hδ hC_π (fun x ↦ (hπS_Ioo j x).1.le)
      (m := mHat n k ω) (e := eHat n k ω) (πA := πAHat n k ω)
      (fun t ↦ (hm_m n k t).comp ((measurable_const (a := ω)).prodMk measurable_id))
      (isOutcomeRegression_meas hm₀)
      ((he_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id))
      ((hπA_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id))
      (he_ov n k ω) (hπA_bd n k ω)
      (fun t ↦ (hm_2 n k ω t).sub (hm₀_2Q t)) (realizedOutcome (T 0) (Y 0))
    have hfm_int : Integrable fm P := hm_int_bd.1
    have hfm_le : ∫ ω', fm ω' ∂P ≤ P.real {ω | S 0 ω = true} * C_m2 *
        (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
          l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2) := hm_int_bd.2
    have hE_meas : MeasurableSet {ω' | |r ω'| ≤ (M : ℝ)} := by
      have : {ω' | |r ω'| ≤ (M : ℝ)} = {ω' | ‖r ω'‖ ≤ (M : ℝ)} := by simp [Real.norm_eq_abs]
      rw [this]; exact measurableSet_Iic.preimage hr_meas.norm
    have hcompl : {ω' | |r ω'| ≤ (M : ℝ)}ᶜ = {ω' | (M : ℝ) < |r ω'|} := by
      ext ω'; simp [not_le]
    have hpart1 : ∫ ω' in {ω' | |r ω'| ≤ (M : ℝ)}, fY ω' ∂P ≤ ∫ ω', fYM ω' ∂P := by
      have hcongr_set : Set.EqOn fY fYM {ω' | |r ω'| ≤ (M : ℝ)} := fun ω' hω' ↦ by
        dsimp only [fY, fYM]
        cases hS : S 0 ω'
        · simp only [drScore_def, boolInd_false, zero_div, zero_mul, add_zero, sub_self]
        · rw [hYM_eq ω' hω' hS]
      rw [setIntegral_congr_fun hE_meas hcongr_set]
      have hfYM_int : Integrable fYM P := by
        refine (integrable_const (2 * B_const ^ 2 + 2 * B_const ^ 2 * (M : ℝ) ^ 2)).mono'
          (hscore_eπ_meas n ω _ (hreal_m YM (hYM_meas false) (hYM_meas true))).aestronglyMeasurable
          (hdom_YM.mono fun ω' hω' ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsq : (boolInd (S 0 ω') *
            (realizedOutcome (T 0) YM ω' - m₀ (T 0 ω') (X 0 ω') (Z 0 ω'))) ^ 2 ≤ (M : ℝ) ^ 2 := by
          cases hS : S 0 ω'
          · simp only [boolInd_false, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow]
            positivity
          · simp only [boolInd_true, one_mul]; rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hYM_res ω') 2
        have hbd : fYM ω' ≤ 2 * B_const ^ 2 + 2 * B_const ^ 2 *
            (boolInd (S 0 ω') *
              (realizedOutcome (T 0) YM ω' - m₀ (T 0 ω') (X 0 ω') (Z 0 ω'))) ^ 2 := hω'
        have hbd2 : 2 * B_const ^ 2 + 2 * B_const ^ 2 *
            (boolInd (S 0 ω') *
              (realizedOutcome (T 0) YM ω' - m₀ (T 0 ω') (X 0 ω') (Z 0 ω'))) ^ 2 ≤
            2 * B_const ^ 2 + 2 * B_const ^ 2 * (M : ℝ) ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity))
        exact hbd.trans hbd2
      exact setIntegral_le_integral hfYM_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hpart2 : ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, fY ω' ∂P ≤
        ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P :=
      setIntegral_mono_ae hfY_int.integrableOn hG_int.integrableOn
        (hdom_Y.mono fun ω' hω' ↦ show fY ω' ≤ G_dom ω' from hω')
    have : IsProbabilityMeasure (sampledMeasure P (S 0)) := isProbabilityMeasure_sampledMeasure hS0
    have hYM_lip := integral_drScore_sub_sq_le hX₀ hZ₀ hA₀ hS₀ hπS hπA₀ hov j
      hε hδ hC_π (Nat.cast_nonneg M) (fun x ↦ (hπS_Ioo j x).1.le)
      (fun x z ↦ ⟨(he₀_Ioo x z).1.le, (he₀_Ioo x z).2.le⟩)
      (he_ov n k ω) (hπA_bd n k ω) (Eventually.of_forall hYM_res)
      (fun t ↦ MemLp.zero.ae_eq (Eventually.of_forall fun ω' ↦ (sub_self _).symm))
      (memLp_survey_diff_of_ae_bound (P := P) (S₀ := S 0) hX₀ hZ₀
        (he_m n k) (isSamplePropensity_meas he₀) ω (he_ae n ω))
      (memLp_survey_diff_of_ae_bound (P := P) (S₀ := S 0) hX₀ hZ₀
        (f := fun ω x z ↦ πAHat n k ω j x z) (hπA_m n k) (isSampleAreaProb_meas hπA₀ j) ω
        (hπA_ae n ω))
    have hm0_self : l2SurveyNorm P (X 0) (Z 0) (S 0) (m₀ false) (m₀ false) = 0 := by
      simp [l2SurveyNorm_def]
    have hm1_self : l2SurveyNorm P (X 0) (Z 0) (S 0) (m₀ true) (m₀ true) = 0 := by
      simp [l2SurveyNorm_def]
    rw [hm0_self, hm1_self] at hYM_lip
    have hfY_le : ∫ ω', fY ω' ∂P ≤
        L_M * (l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
          l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) +
        ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P := by
      have hfull := (add_le_add hpart1 hpart2).trans (add_le_add hYM_lip le_rfl)
      rw [← hcompl, integral_add_compl hE_meas hfY_int, hcompl] at hfull
      simpa only [L_M, zero_pow (by norm_num : 2 ≠ 0), zero_add] using hfull
    have hsplit_pt : ∫ ω', (drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω)
          (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
        drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) (Y 0) ω')
          (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2 ∂P ≤
        2 * ∫ ω', fm ω' ∂P + 2 * ∫ ω', fY ω' ∂P := by
      calc ∫ ω', (drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω) (πAHat n k ω) j
              (realizedOutcome (T 0) (Y 0) ω')
                (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
            drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) (Y 0) ω')
              (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2 ∂P
          ≤ ∫ ω', (2 * fm ω' + 2 * fY ω') ∂P :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
                ((hfm_int.const_mul 2).add (hfY_int.const_mul 2))
                (Eventually.of_forall fun ω' ↦ by
                  dsimp only [fm, fY]
                  nlinarith [sq_nonneg ((drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω)
                    (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω')
                    (A 0 ω') (S 0 ω') - drScore πS (areaProb P (A 0)) m₀ (eHat n k ω) (πAHat n k ω)
                    j (realizedOutcome (T 0) (Y 0) ω')
                      (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) -
                    (drScore πS (areaProb P (A 0)) m₀ (eHat n k ω) (πAHat n k ω) j
                    (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
                    drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) (Y 0) ω')
                    (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')))])
        _ = 2 * ∫ ω', fm ω' ∂P + 2 * ∫ ω', fY ω' ∂P := by
            rw [integral_add (hfm_int.const_mul 2) (hfY_int.const_mul 2),
              integral_const_mul, integral_const_mul]
    have hm_bound1 : P.real {ω | S 0 ω = true} * C_m2 ≤ K_tot / 2 := by
      dsimp only [K_tot]; rw [mul_div_cancel_left₀ _ two_ne_zero]; exact le_max_left _ _
    have hL_bound1 : L_M ≤ K_tot / 2 := by
      dsimp only [K_tot]; rw [mul_div_cancel_left₀ _ two_ne_zero]; exact le_max_right _ _
    calc ∫ ω', (drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω)
            (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω')
              (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
          drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2 ∂P
        ≤ 2 * ∫ ω', fm ω' ∂P + 2 * ∫ ω', fY ω' ∂P := hsplit_pt
      _ ≤ 2 * (P.real {ω | S 0 ω = true} * C_m2 *
            (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
              l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2)) +
          2 * (L_M * (l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
            l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) +
            ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P) :=
          add_le_add (mul_le_mul_of_nonneg_left hfm_le zero_le_two)
            (mul_le_mul_of_nonneg_left hfY_le zero_le_two)
      _ ≤ K_tot * (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
            l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2 +
            l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
            l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) +
          2 * ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P := by
          have ha : 2 * (P.real {ω | S 0 ω = true} * C_m2 *
              (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
                l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2)) ≤
              K_tot * (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
                l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2) := by
            have h2 := mul_le_mul_of_nonneg_left hm_bound1 zero_le_two
            rw [mul_div_cancel₀ _ two_ne_zero] at h2
            nlinarith [sq_nonneg (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false)),
              sq_nonneg (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true))]
          have hb : 2 * (L_M * (l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
              l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2)) ≤
              K_tot * (l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
                l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) := by
            have h2 := mul_le_mul_of_nonneg_left hL_bound1 zero_le_two
            rw [mul_div_cancel₀ _ two_ne_zero] at h2
            nlinarith [sq_nonneg (l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀),
              sq_nonneg (l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j))]
          linarith
  have hL_lim : Tendsto (fun n ↦ K_tot * ∫ ω, (
      l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
      l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2 +
      l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
      l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) ∂P) atTop (𝓝 0) := by
    simpa using hnorm_sum_lim.const_mul K_tot
  filter_upwards [(Metric.tendsto_nhds.mp hL_lim) (η / 2) (half_pos hη)] with n hnL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg hK_nonneg (integral_nonneg fun _ ↦ by positivity))] at hnL
  have hmono := integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((hint_n n).const_mul K_tot |>.add (integrable_const _)) (Eventually.of_forall (htrunc_le n))
  have hrhs_eq : ∫ ω, (K_tot * (
        l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) +
      2 * ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P) ∂P =
      K_tot * ∫ ω, (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀ ^ 2 +
        l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2) ∂P +
      2 * ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P := by
    have hadd := integral_add ((hint_n n).const_mul K_tot)
      (integrable_const (2 * ∫ ω' in {ω' | (M : ℝ) < |r ω'|}, G_dom ω' ∂P))
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at hadd
    exact hadd
  linarith [hmono.trans_eq hrhs_eq]

/-- Joint `L²(P)` integrability of the cross-fitted score difference under `(SA1)`–`(SA3)` and
a uniform survey-$L^2$ bound `C_m` on `mHat - m₀`. -/
theorem memLp_drScore_diff_joint
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0))
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (hSA1 : HasSecondMoments P (T 0) (Y 0))
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    {C_m : ℝ} (hm_l2_bd : ∀ n k ω t, l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω t) (m₀ t) ≤ C_m)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) (unitTuple Y X Z T A S))
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hm_eq : ∀ n k ω, mHat n k ω = mEval (θHat n k ω))
    (he_eq : ∀ n k ω, eHat n k ω = eEval (θHat n k ω))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) (n : ℕ) (i : Fin n) :
    MemLp (fun ω ↦
      drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω) (eHat n (fold n i) ω)
        (πAHat n (fold n i) ω) j (realizedOutcome (T i.1) (Y i.1) ω)
        (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T i.1) (Y i.1) ω)
        (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω)) 2 P := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let Δ_m : Θ → 𝒲_t → ℝ := fun θ w ↦
    drScore πS (areaProb P (A 0)) (mEval θ) (eEval θ) (πAEval θ) j
      (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2 -
    drScore πS (areaProb P (A 0)) m₀ (eEval θ) (πAEval θ) j
      (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  let Δ_eπ : Θ → 𝒲_t → ℝ := fun θ w ↦
    drScore πS (areaProb P (A 0)) m₀ (eEval θ) (πAEval θ) j
      (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2 -
    drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
      (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  have hm0_const : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ m₀ false p.2.1 p.2.2) :=
    (isOutcomeRegression_meas hm₀ false).comp measurable_snd
  have hm1_const : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ m₀ true p.2.1 p.2.2) :=
    (isOutcomeRegression_meas hm₀ true).comp measurable_snd
  have hscore_m0 : Measurable (Function.uncurry fun θ (w : 𝒲_t) ↦
      drScore πS (areaProb P (A 0)) m₀ (eEval θ) (πAEval θ) j
        (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2) :=
    measurable_drScore_theta_w (mEval := fun _ ↦ m₀) hπS j (fun b ↦ by cases b <;> assumption)
      heEval hπAEval
  have hΔm_meas : Measurable (Function.uncurry Δ_m) :=
    (measurable_drScore_theta_w hπS j hmEval heEval hπAEval).sub hscore_m0
  have hΔeπ_meas : Measurable (Function.uncurry Δ_eπ) :=
    hscore_m0.sub ((measurable_drScore_w hπS hπA₀ he₀ hm₀ j).comp measurable_snd)
  obtain ⟨ε, hε, hπS_Ioo, hπA₀_Ioo, he₀_Ioo⟩ := hasAreaCausalOverlap_iff.mp hov
  obtain ⟨δ, C_π, hδ, hC_π, hm_m, he_m, hπA_m, hm_2, he_ov, hπA_bd⟩ := hSA2.1
  have hp_pos := areaProb_pos_of_overlap (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j
  have hY_2Q : ∀ t, MemLp (Y 0 t) 2 (sampledMeasure P (S 0)) := fun t ↦
    memLp_two_potential_sampled_of_realized (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
      (hY_meas 0 false) (hY_meas 0 true) hSA1 hπS he₀ hA2 hov t
  have hm₀_2Q : ∀ t, MemLp (fun ω' ↦ m₀ t (X 0 ω') (Z 0 ω')) 2 (sampledMeasure P (S 0)) := fun t ↦
    memLp_two_outcomeReg_of_sampled (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
      (hY_meas 0 false) (hY_meas 0 true) (hY_2Q false) (hY_2Q true) hπS he₀ hm₀ hA2 hov t
  have hr_2 := memLp_resid_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
    (hY_meas 0 false) (hY_meas 0 true) hπS he₀ hm₀ hA2 hov hSA1
  let k := fold n i
  have hy_eq : ∀ m ω', (if T m ω' = true then Y m true ω' else Y m false ω') = Y m (T m ω') ω' :=
    fun m ω' ↦ by cases T m ω' <;> rfl
  have hind_k : IndepFun (θHat n k) (unitTuple Y X Z T A S i.1) P := by
    simpa only [Function.comp_def, id_eq] using
      (hSA3 n k).comp measurable_id (measurable_pi_apply ⟨i, rfl⟩)
  have hmem_eπ := memLp_joint_of_indep_dom (hθ_meas n k)
    (measurable_unitTuple hX hZ hA hT hS hY_meas i.1)
    (measurable_unitTuple hX hZ hA hT hS hY_meas 0) hind_k (hident i.1) hΔeπ_meas
    ((integrable_const _).add (hr_2.integrable_sq.const_mul _)) fun ω ↦ by
      have hm_zero_bd : ∀ t, ∀ᵐ ω' ∂(sampledMeasure P (S 0)),
          |m₀ t (X 0 ω') (Z 0 ω') - m₀ t (X 0 ω') (Z 0 ω')| ≤ 0 := fun _ ↦
        Eventually.of_forall fun _ ↦ by simp
      have hdom := drScore_diff_sq_ae_dom (T := T) (hS 0) j hp_pos hε hδ hC_π le_rfl
        (fun x ↦ (hπS_Ioo j x).1.le) hπA₀_Ioo he₀_Ioo hm_zero_bd (he_ov n k ω)
        (hπA_bd n k ω) (realizedOutcome (T 0) (Y 0))
      filter_upwards [hdom] with ω' hω'
      dsimp only [Δ_eπ]; rw [unitTuple_def]; dsimp only
      rw [hy_eq 0 ω', ← he_eq, ← hπA_eq, ← realizedOutcome_apply (T 0) (Y 0) ω']
      simpa only [Pi.add_apply] using hω'
  let C_m2 : ℝ := 2 * ((ε * areaProb P (A 0) j)⁻¹ * (C_π * (δ⁻¹ + 1) + (1 + C_π))) ^ 2
  have hmem_m := memLp_joint_of_indep_uniform_integral_sq (hθ_meas n k)
    (measurable_unitTuple hX hZ hA hT hS hY_meas i.1)
    (measurable_unitTuple hX hZ hA hT hS hY_meas 0) hind_k (hident i.1) hΔm_meas
    (B := P.real {ω | S 0 ω = true} * C_m2 * (C_m ^ 2 + C_m ^ 2))
    (fun ω ↦ by
      have hm_bd := integrable_and_integral_drScore_m_diff_sq_le (hX 0) (hZ 0) (hA 0) (hS 0) (hT 0)
        hπS hπA₀ hov j hε hδ hC_π (fun x ↦ (hπS_Ioo j x).1.le)
        (m := mHat n k ω) (e := eHat n k ω) (πA := πAHat n k ω)
        (fun t ↦ (hm_m n k t).comp ((measurable_const (a := ω)).prodMk measurable_id))
        (isOutcomeRegression_meas hm₀)
        ((he_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id))
        ((hπA_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id))
        (he_ov n k ω) (hπA_bd n k ω)
        (fun t ↦ (hm_2 n k ω t).sub (hm₀_2Q t)) (realizedOutcome (T 0) (Y 0))
      refine hm_bd.1.congr (Eventually.of_forall fun ω' ↦ ?_)
      dsimp only [Δ_m]; rw [unitTuple_def]; dsimp only
      rw [hy_eq 0 ω', ← hm_eq, ← he_eq, ← hπA_eq, ← realizedOutcome_apply (T 0) (Y 0) ω'])
    (fun ω ↦ by
      have hm_bd := integrable_and_integral_drScore_m_diff_sq_le (hX 0) (hZ 0) (hA 0) (hS 0) (hT 0)
        hπS hπA₀ hov j hε hδ hC_π (fun x ↦ (hπS_Ioo j x).1.le)
        (m := mHat n k ω) (e := eHat n k ω) (πA := πAHat n k ω)
        (fun t ↦ (hm_m n k t).comp ((measurable_const (a := ω)).prodMk measurable_id))
        (isOutcomeRegression_meas hm₀)
        ((he_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id))
        ((hπA_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id))
        (he_ov n k ω) (hπA_bd n k ω)
        (fun t ↦ (hm_2 n k ω t).sub (hm₀_2Q t)) (realizedOutcome (T 0) (Y 0))
      have heq_int : ∫ ω', Δ_m (θHat n k ω) (unitTuple Y X Z T A S 0 ω') ^ 2 ∂P =
          ∫ ω', (drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω) (πAHat n k ω) j
              (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
            drScore πS (areaProb P (A 0)) m₀ (eHat n k ω) (πAHat n k ω) j
              (realizedOutcome (T 0) (Y 0) ω')
                (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω' ↦ by
          dsimp only [Δ_m]; rw [unitTuple_def]; dsimp only
          rw [hy_eq 0 ω', ← hm_eq, ← he_eq, ← hπA_eq, ← realizedOutcome_apply (T 0) (Y 0) ω'])
      rw [heq_int]
      refine hm_bd.2.trans ?_
      have hsq0 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm_l2_bd n k ω false) 2
      have hsq1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm_l2_bd n k ω true) 2
      exact mul_le_mul_of_nonneg_left (add_le_add hsq0 hsq1) (by positivity))
  refine (hmem_m.add hmem_eπ).ae_eq (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply, Δ_m, Δ_eπ, k]; rw [unitTuple_def]; dsimp only
  rw [hy_eq i.1 ω, ← hm_eq, ← he_eq, ← hπA_eq, ← realizedOutcome_apply (T i.1) (Y i.1) ω]
  ring

/-- Joint `L²(P)` integrability of the cross-fitted weight difference under `(SA2)`–`(SA3)`. -/
theorem memLp_drWeight₁_diff_joint
    [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) (unitTuple Y X Z T A S))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) (n : ℕ) (i : Fin n) :
    MemLp (fun ω ↦
      drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
      drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) 2 P := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let Δw : Θ → 𝒲_t → ℝ := fun θ w ↦
    drWeight₁ πS (areaProb P (A 0)) (πAEval θ) j w.2.1.1 w.2.1.2 w.2.2.2.2 -
    drWeight₁ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.2
  have hΔw_meas : Measurable (Function.uncurry Δw) :=
    (measurable_drWeight₁_theta_w hπS j hπAEval).sub
      ((measurable_drWeight₁_w hπS hπA₀ j).comp measurable_snd)
  obtain ⟨ε, hε, hπS_Ioo, hπA₀_Ioo, _⟩ := hasAreaCausalOverlap_iff.mp hov
  obtain ⟨_, C_π, _, hC_π, _, _, _, _, _, hπA_bd⟩ := hSA2.1
  have hp_pos := areaProb_pos_of_overlap (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j
  let k := fold n i
  have hmem := memLp_joint_of_indep_ae_bound (hθ_meas n k)
    (measurable_unitTuple hX hZ hA hT hS hY_meas i.1)
    (measurable_unitTuple hX hZ hA hT hS hY_meas 0)
    (by simpa only [Function.comp_def, id_eq] using
      (hSA3 n k).comp measurable_id (measurable_pi_apply ⟨i, rfl⟩))
    (hident i.1) hΔw_meas (by positivity : 0 ≤ (ε * areaProb P (A 0) j)⁻¹ * (C_π + 1)) fun ω ↦
      (ae_imp_of_ae_sampledMeasure (hS 0) (hπA_bd n k ω)).mono fun ω' hπA' ↦ by
        dsimp only [Δw]; rw [unitTuple_def]; dsimp only; rw [← hπA_eq]
        exact abs_drWeight₁_sub_le_pointwise j ω' hε hC_π hp_pos (fun x ↦ (hπS_Ioo j x).1.le)
          hπA₀_Ioo hπA'
  refine hmem.ae_eq (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Δw, k]; rw [unitTuple_def]; dsimp only; rw [hπA_eq]

end NuisanceL2

end

end Papers.arxiv_2605_03285
