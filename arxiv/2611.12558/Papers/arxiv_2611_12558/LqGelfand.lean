module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12558.LqGelfandAux
public import Papers.arxiv_2611_12558.LqGelfandUpper
public import Papers.arxiv_2611_12558.WienerGelfandSubtwo

import Papers.arxiv_2611_12558.Defs
import Papers.arxiv_2611_12558.Embeddings
import Papers.arxiv_2611_12558.HarmonicAnalysis
import Papers.arxiv_2611_12558.TrigApproxTail
import Papers.arxiv_2611_12558.HarmonicAndApprox
import Papers.arxiv_2611_12558.GelfandProps
import Papers.arxiv_2611_12558.GelfandBlocks
import Papers.arxiv_2611_12558.WienerGelfand
import Papers.arxiv_2611_12558.WienerGelfandSubtwoAux

/-!
# Gelfand Numbers of Weighted Wiener Spaces in $L_q(\mathbb{T}^d)$

This file formalizes Section 6 (`sec:gel_Lq`) of arXiv:2611.12558v1:
- `quasiGelfandNumber_wiener_lq_le_two` (`thm:gel_L_q<2`): for `1 ≤ θ ≤ 2`, `1 ≤ q ≤ 2`,
  and `r > 1 - 1/θ`, `c_m(A^r_θ)_{L_q} ≍ m^{-(r - 1/2 + 1/θ)} (log m)^{(d-1) r}`.
- `temlyakov_dyadicBlockSum_lp_le` (`lem:tem93`): Temlyakov's Littlewood--Paley hyperbolic-block
  $L_q$ inequality.
- `quasiGelfandNumber_wiener_lq_gt_two` (`thm:gel_L_q>2`): for `0 < θ ≤ 2 ≤ q < ∞` and
  `r > 1/2 - 1/q + (1 - 1/θ)_+`,
  `c_m(A^r_θ)_{L_q} ≍ m^{-(r - 1 + 1/q + 1/θ)} (log m)^{(d-1)(r - 1/2 + 1/q)}`.
- `quasiGelfandNumber_wiener_linfty` (`cor:gel_L_infty`): for `0 < θ ≤ 2` and `r > (1 - 1/θ)_+`,
  `c_m(A^r_θ)_{L_∞} ≍ m^{-(r - 1 + 1/θ)} (log m)^{(d-1) r}`.
-/

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

public section

/-! ### 1. Comparison Lemmas and Temlyakov's Block Inequality (`lem:tem93`) -/

private theorem quasiOpENorm_embedSpace_lt_top (d : ℕ) {r s : ℝ} (hs : 0 ≤ s) {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η (r - s)) :
    PaperLib.NormedSpace.quasiOpENorm (embedSpace d hθ hη hEmb) < ⊤ := by
  rw [← quasiGelfandNumber_zero_eq, quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb,
    quasiGelfandNumber_zero_eq]
  exact quasiOpENorm_diagOp_lt_top d (r - s) hθ hη hEmb

private theorem gelfandNumber_le_quasiGelfandNumber {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (m : ℕ) :
    ENNReal.ofReal (T.gelfandNumber m : ℝ) ≤
      PaperLib.NormedSpace.quasiGelfandNumber (T : E →ₗ[ℂ] F) m := by
  rw [PaperLib.NormedSpace.le_quasiGelfandNumber_iff]
  intro M hM
  have hfin : PaperLib.NormedSpace.quasiSubmoduleENorm (T : E →ₗ[ℂ] F) M < ⊤ := by
    refine lt_of_le_of_lt (b := PaperLib.NormedSpace.quasiOpENorm (T : E →ₗ[ℂ] F)) ?_ (by
      rw [PaperLib.NormedSpace.quasiOpENorm_clm_eq]
      exact ENNReal.ofReal_lt_top)
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def, PaperLib.NormedSpace.quasiOpENorm_def]
    exact iSup_le fun x ↦ le_iSup (fun y : {y : E // ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖T y.1‖)
      ⟨x.1, x.2.2⟩
  set r := (PaperLib.NormedSpace.quasiSubmoduleENorm (T : E →ₗ[ℂ] F) M).toReal
  have hop : ‖T ∘L M.subtypeL‖ ≤ r := by
    refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun x ↦ ?_
    by_cases hx0 : ‖x‖ = 0
    · have hTx0 : ‖(T ∘L M.subtypeL) x‖ = 0 := by
        have hle := (T ∘L M.subtypeL).le_opNorm x
        rw [hx0, mul_zero] at hle
        exact le_antisymm hle (norm_nonneg _)
      rw [hTx0, hx0, mul_zero]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      set c : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
      have hcx_norm : ‖c • x.1‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
        change ‖x‖⁻¹ * ‖x‖ ≤ 1
        rw [inv_mul_cancel₀ hx_pos.ne']
      have h1 : ENNReal.ofReal ‖(T : E →ₗ[ℂ] F) (c • x.1)‖ ≤
          PaperLib.NormedSpace.quasiSubmoduleENorm (T : E →ₗ[ℂ] F) M := by
        rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]
        exact le_iSup (fun y : {y : E // y ∈ M ∧ ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖T y.1‖)
          ⟨c • x.1, M.smul_mem c x.2, hcx_norm⟩
      have h2 := ENNReal.toReal_mono hfin.ne h1
      rw [ENNReal.toReal_ofReal (norm_nonneg _), map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] at h2
      have h3 : ‖x‖⁻¹ * ‖(T ∘L M.subtypeL) x‖ ≤ r := h2
      calc ‖(T ∘L M.subtypeL) x‖ ≤ ‖x‖ * r := (inv_mul_le_iff₀ hx_pos).mp h3
        _ = r * ‖x‖ := mul_comm _ _
  rw [← ENNReal.ofReal_toReal hfin.ne]
  exact ENNReal.ofReal_le_ofReal ((NNReal.coe_le_coe.mpr (T.gelfandNumber_le hM)).trans hop)

private theorem toCont_embedSpace_mixedSobolev_eq {d : ℕ} {r s : ℝ} {θ : ℝ≥0∞}
    (hs : 0 ≤ s) (hθ : 0 < θ) (hEmb : HasWeightedEmbedding θ 1 r)
    (hEmb_s : HasWeightedEmbedding 2 θ (s - r))
    (f : UnitAddTorus.MixedSobolevSpace d s) :
    toCont d r hθ hEmb
      (embedSpace d two_pos hθ hEmb_s (mixedSobolevToWiener d hs f)) = f.toFun := by
  let gCont := toCont d r hθ hEmb (embedSpace d two_pos hθ hEmb_s (mixedSobolevToWiener d hs f))
  let g1 : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d))) :=
    ContinuousMap.toLp 1 volume ℂ gCont
  let f1 : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d))) :=
    ContinuousMap.toLp 1 volume ℂ f.toFun
  have hg1f1 : g1 = f1 := by
    rw [← sub_eq_zero, ← mFourierCoeff_eq_zero_iff]
    intro k
    have hsub : ((g1 - f1 : Lp ℂ 1 volume) : _ → ℂ) =ᵐ[volume]
        (gCont : _ → ℂ) - (f.toFun : _ → ℂ) := by
      filter_upwards [Lp.coeFn_sub g1 f1,
        ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) gCont,
        ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) f.toFun] with x hx hg hf
      rw [hx, Pi.sub_apply, hg, hf]; rfl
    rw [WeightedWienerSpace.mFourierCoeff_ae_eq hsub k,
      mFourierCoeff_sub_eq
        (gCont.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (f.toFun.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k]
    have hgc : UnitAddTorus.mFourierCoeff (gCont : _ → ℂ) k =
        UnitAddTorus.mFourierCoeff f.toFun k := by
      rw [← WeightedWienerSpace.mFourierCoeff_ae_eq
        (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) gCont) k]
      dsimp only [gCont]
      rw [toLp_one_toCont, embedSpace_apply, mixedSobolevToWiener_toLpOne,
        WeightedWienerSpace.mFourierCoeff_ae_eq
          (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) f.toFun) k]
    rw [hgc, sub_self]
  have hae : (gCont : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] f.toFun := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) gCont,
      ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) f.toFun] with x hxg hxf
    have hx_eq : (g1 : _ → ℂ) x = (f1 : _ → ℂ) x := by rw [hg1f1]
    exact hxg.symm.trans (hx_eq.trans hxf)
  exact ContinuousMap.coe_injective (Continuous.ae_eq_iff_eq volume gCont.continuous
    f.toFun.continuous |>.mp hae)

private theorem asympLe_of_factorization_mixedSobolev {d : ℕ} {r s : ℝ} {θ : ℝ≥0∞}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hs : 0 ≤ s) (hθ : 0 < θ) (hθ2 : θ ≤ 2) (hr_pos : 0 < r)
    (hsr : PaperLib.NormedSpace.invExponent θ - 1 / 2 < s - r)
    (T_sob : UnitAddTorus.MixedSobolevSpace d s →L[ℂ] F)
    (T_wiener : WeightedWienerSpace d r θ →ₗ[ℂ] F)
    (h_op_lt : PaperLib.NormedSpace.quasiOpENorm T_wiener < ⊤)
    (hEmb_s : HasWeightedEmbedding 2 θ (s - r))
    (hfac : (T_sob : UnitAddTorus.MixedSobolevSpace d s →ₗ[ℂ] F) =
      T_wiener.comp ((embedSpace d two_pos hθ hEmb_s).comp (mixedSobolevToWiener d hs)))
    {α₁ β₁ α₂ β₂ : ℝ} (hd : 1 ≤ d)
    (hα₂_eq : α₂ = (s - r) - PaperLib.NormedSpace.invExponent θ + 1 / 2)
    (hβ₂_eq : β₂ = ((d - 1 : ℕ) : ℝ) * (s - r))
    (hsob_lo : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ m : ℕ, 2 ≤ m →
      c₁ * ((m : ℝ) ^ (-α₁) * (Real.log m) ^ β₁) ≤ (T_sob.gelfandNumber m : ℝ)) :
    AsympLe
      (fun m ↦ (m : ℝ) ^ (-(α₁ - α₂)) * (Real.log m) ^ (β₁ - β₂))
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber T_wiener m).toReal) := by
  obtain ⟨c₁, hc₁, hsob⟩ := hsob_lo
  have hinv2 : PaperLib.NormedSpace.invExponent 2 = 1 / 2 := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top (by norm_num)]; norm_num
  have hEmb_s_add : HasWeightedEmbedding 2 θ ((s - r + r) - r) := by
    simpa [sub_add_cancel] using hEmb_s
  have h_emb_eq : ∀ m : ℕ,
      PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d two_pos hθ hEmb_s) m =
        PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d two_pos hθ hEmb_s_add) m := fun m ↦ by
    rw [quasiGelfandNumber_embedSpace_eq d two_pos hθ hr_pos.le hEmb_s,
      quasiGelfandNumber_embedSpace_eq d two_pos hθ hr_pos.le hEmb_s_add]
    simp only [sub_add_cancel]
  have hE_asymp_add := ((asympEq_iff _ _).mp
    (quasiGelfandNumber_wiener_ge_eta hd (r := s - r) (s := r) hr_pos.le two_pos hθ hθ2
      (by rwa [hinv2]))).1
  have hE_asymp : AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d two_pos hθ hEmb_s) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-α₂) * (Real.log m) ^ β₂) := by
    have h1 : AsympLe
        (fun m ↦
          (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d two_pos hθ hEmb_s) m).toReal)
        (fun m ↦ (m : ℝ) ^ (-(s - r - PaperLib.NormedSpace.invExponent θ +
          PaperLib.NormedSpace.invExponent 2)) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (s - r))) := by
      simpa only [h_emb_eq] using hE_asymp_add
    exact AsympLe.trans h1 (AsympLe.of_forall_le fun m ↦ le_of_eq (by
      rw [hinv2, ← hα₂_eq, ← hβ₂_eq]))
  obtain ⟨c₂, hc₂, n₂, hcE⟩ := (asympLe_iff _ _).mp hE_asymp
  have hM_lt := quasiOpENorm_mixedSobolevToWiener_lt_top d hs
  let C_M : ℝ := (PaperLib.NormedSpace.quasiOpENorm (mixedSobolevToWiener d hs)).toReal + 1
  have hCM_pos : 0 < C_M := by positivity
  let c_pow : ℝ := (max 1 ((2 : ℝ) ^ (-α₁))⁻¹)⁻¹
  have hc_pow_pos : 0 < c_pow := by positivity
  let c_lo : ℝ := c₁ * c_pow * min 1 ((2 : ℝ) ^ β₁)
  have hc_lo_pos : 0 < c_lo := by positivity
  refine (asympLe_iff _ _).mpr ⟨c₂ * C_M / c_lo, by positivity, max n₂ 2, fun m hm ↦ ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hmn₂ : n₂ ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have h2m_ge : 2 ≤ 2 * m := by omega
  have hsob_2m : c₁ * (((2 * m : ℕ) : ℝ) ^ (-α₁) * (Real.log ((2 * m : ℕ) : ℝ)) ^ β₁) ≤
      (T_sob.gelfandNumber (2 * m) : ℝ) := hsob (2 * m) h2m_ge
  have hgn_sob : (T_sob.gelfandNumber (2 * m) : ℝ) ≤
      (PaperLib.NormedSpace.quasiGelfandNumber (T_sob : UnitAddTorus.MixedSobolevSpace d s →ₗ[ℂ] F)
        (2 * m)).toReal := by
    have hle := gelfandNumber_le_quasiGelfandNumber T_sob (2 * m)
    have hfin : PaperLib.NormedSpace.quasiGelfandNumber
        (T_sob : UnitAddTorus.MixedSobolevSpace d s →ₗ[ℂ] F) (2 * m) < ⊤ :=
      ((PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le _)).trans_eq
        (quasiGelfandNumber_zero_eq _)).trans_lt (by
        rw [PaperLib.NormedSpace.quasiOpENorm_clm_eq]; exact ENNReal.ofReal_lt_top)
    rw [← ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
    exact ENNReal.toReal_mono hfin.ne hle
  have hE_lt : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d two_pos hθ hEmb_s) m < ⊤ :=
    ((PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le _)).trans_eq
      (quasiGelfandNumber_zero_eq _)).trans_lt
      (quasiOpENorm_embedSpace_lt_top d hr_pos.le two_pos hθ hEmb_s)
  have hT_lt : PaperLib.NormedSpace.quasiGelfandNumber T_wiener m < ⊤ :=
    ((PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le _)).trans_eq
      (quasiGelfandNumber_zero_eq _)).trans_lt h_op_lt
  have h_comp_en :
      PaperLib.NormedSpace.quasiGelfandNumber (T_sob : UnitAddTorus.MixedSobolevSpace d s →ₗ[ℂ] F)
        (2 * m) ≤
      PaperLib.NormedSpace.quasiGelfandNumber T_wiener m *
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d two_pos hθ hEmb_s) m *
          PaperLib.NormedSpace.quasiOpENorm (mixedSobolevToWiener d hs)) := by
    have hW_s := WeightedWienerSpace.isQuasiNorm (d := d) (r := s) two_pos
    have hW_r := WeightedWienerSpace.isQuasiNorm (d := d) (r := r) hθ
    have hF_qn := NormedSpace.IsQuasiNorm.ofNormedSpace ℂ F
    have hEM_lt : PaperLib.NormedSpace.quasiGelfandNumber
        ((embedSpace d two_pos hθ hEmb_s).comp (mixedSobolevToWiener d hs)) m < ⊤ :=
      (quasiGelfandNumber_comp_le_right hW_s hW_r (embedSpace d two_pos hθ hEmb_s)
        (mixedSobolevToWiener d hs) m hE_lt hM_lt).trans_lt (ENNReal.mul_lt_top hE_lt hM_lt)
    rw [hfac, show 2 * m = m + m by ring]
    refine (quasiGelfandNumber_comp_add_le hW_r hF_qn T_wiener _ m m hT_lt hEM_lt).trans ?_
    exact mul_le_mul_of_nonneg_left (quasiGelfandNumber_comp_le_right hW_s hW_r
      (embedSpace d two_pos hθ hEmb_s) (mixedSobolevToWiener d hs) m hE_lt hM_lt) zero_le
  have h_comp_real :
      (PaperLib.NormedSpace.quasiGelfandNumber (T_sob : UnitAddTorus.MixedSobolevSpace d s →ₗ[ℂ] F)
        (2 * m)).toReal ≤
      (PaperLib.NormedSpace.quasiGelfandNumber T_wiener m).toReal *
        ((PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d two_pos hθ hEmb_s) m).toReal * C_M)
          := by
    have h_rhs_lt : PaperLib.NormedSpace.quasiGelfandNumber T_wiener m *
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d two_pos hθ hEmb_s) m *
          PaperLib.NormedSpace.quasiOpENorm (mixedSobolevToWiener d hs)) < ⊤ :=
      ENNReal.mul_lt_top hT_lt (ENNReal.mul_lt_top hE_lt hM_lt)
    have h_toReal := ENNReal.toReal_mono h_rhs_lt.ne h_comp_en
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h_toReal
    refine h_toReal.trans ?_
    gcongr
    dsimp [C_M]; linarith
  have hE_real :
      (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d two_pos hθ hEmb_s) m).toReal ≤
      c₂ * ((m : ℝ) ^ (-α₂) * (Real.log m) ^ β₂) := hcE m hmn₂
  have hlog2m_ge : Real.log m ≤ Real.log ((2 * m : ℕ) : ℝ) :=
    Real.log_le_log hm_pos (by push_cast; linarith)
  have hlog2m_le : Real.log ((2 * m : ℕ) : ℝ) ≤ 2 * Real.log m := by
    have hm2 : ((2 * m : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
      push_cast; nlinarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2]
    calc Real.log ((2 * m : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hm2
      _ = 2 * Real.log m := by rw [Real.log_pow]; norm_num
  have hpow2 : c_pow * (m : ℝ) ^ (-α₁) ≤ ((2 * m : ℕ) : ℝ) ^ (-α₁) := by
    push_cast
    rw [Real.mul_rpow zero_le_two hm_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm_pos.le _)
    dsimp [c_pow]
    rw [← one_div, div_le_iff₀ (by positivity), mul_comm]
    calc (1 : ℝ) = ((2 : ℝ) ^ (-α₁))⁻¹ * (2 : ℝ) ^ (-α₁) :=
          (inv_mul_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne').symm
      _ ≤ max 1 ((2 : ℝ) ^ (-α₁))⁻¹ * (2 : ℝ) ^ (-α₁) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg zero_le_two _)
  have hlog_pow : min 1 ((2 : ℝ) ^ β₁) * (Real.log m) ^ β₁ ≤
      (Real.log ((2 * m : ℕ) : ℝ)) ^ β₁ := by
    rcases le_or_gt 0 β₁ with hβ₁ | hβ₁
    · calc min 1 ((2 : ℝ) ^ β₁) * (Real.log m) ^ β₁
          ≤ 1 * (Real.log m) ^ β₁ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hlog_pos.le _)
        _ = (Real.log m) ^ β₁ := one_mul _
        _ ≤ (Real.log ((2 * m : ℕ) : ℝ)) ^ β₁ := Real.rpow_le_rpow hlog_pos.le hlog2m_ge hβ₁
    · have hlog2m_pos : 0 < Real.log ((2 * m : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * m))
      calc min 1 ((2 : ℝ) ^ β₁) * (Real.log m) ^ β₁
          ≤ (2 : ℝ) ^ β₁ * (Real.log m) ^ β₁ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hlog_pos.le _)
        _ = (2 * Real.log m) ^ β₁ := (Real.mul_rpow zero_le_two hlog_pos.le).symm
        _ ≤ (Real.log ((2 * m : ℕ) : ℝ)) ^ β₁ :=
            Real.rpow_le_rpow_of_nonpos hlog2m_pos hlog2m_le hβ₁.le
  have hm_low : c_lo * ((m : ℝ) ^ (-α₁) * (Real.log m) ^ β₁) ≤
      (T_sob.gelfandNumber (2 * m) : ℝ) := by
    calc c_lo * ((m : ℝ) ^ (-α₁) * (Real.log m) ^ β₁)
        = c₁ * ((c_pow * (m : ℝ) ^ (-α₁)) * (min 1 ((2 : ℝ) ^ β₁) * (Real.log m) ^ β₁)) := by
          dsimp [c_lo]; ring
      _ ≤ c₁ * (((2 * m : ℕ) : ℝ) ^ (-α₁) * (Real.log ((2 * m : ℕ) : ℝ)) ^ β₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpow2 hlog_pow (by positivity) (by positivity))
            hc₁.le
      _ ≤ (T_sob.gelfandNumber (2 * m) : ℝ) := hsob_2m
  have hchain : c_lo * ((m : ℝ) ^ (-α₁) * (Real.log m) ^ β₁) ≤
      (PaperLib.NormedSpace.quasiGelfandNumber T_wiener m).toReal *
        (c₂ * C_M * ((m : ℝ) ^ (-α₂) * (Real.log m) ^ β₂)) := by
    calc c_lo * ((m : ℝ) ^ (-α₁) * (Real.log m) ^ β₁)
        ≤ (T_sob.gelfandNumber (2 * m) : ℝ) := hm_low
      _ ≤ (PaperLib.NormedSpace.quasiGelfandNumber
            (T_sob : UnitAddTorus.MixedSobolevSpace d s →ₗ[ℂ] F) (2 * m)).toReal := hgn_sob
      _ ≤ (PaperLib.NormedSpace.quasiGelfandNumber T_wiener m).toReal *
            ((PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d two_pos hθ hEmb_s) m).toReal *
              C_M) :=
          h_comp_real
      _ ≤ (PaperLib.NormedSpace.quasiGelfandNumber T_wiener m).toReal *
            (c₂ * C_M * ((m : ℝ) ^ (-α₂) * (Real.log m) ^ β₂)) := by
          have hnn : 0 ≤ (PaperLib.NormedSpace.quasiGelfandNumber T_wiener m).toReal :=
            ENNReal.toReal_nonneg
          nlinarith [mul_le_mul_of_nonneg_right hE_real hCM_pos.le]
  have hden_pos : 0 < c₂ * C_M * ((m : ℝ) ^ (-α₂) * (Real.log m) ^ β₂) := by positivity
  have hdiv : (c_lo * ((m : ℝ) ^ (-α₁) * (Real.log m) ^ β₁)) /
      (c₂ * C_M * ((m : ℝ) ^ (-α₂) * (Real.log m) ^ β₂)) ≤
      (PaperLib.NormedSpace.quasiGelfandNumber T_wiener m).toReal :=
    (div_le_iff₀ hden_pos).mpr hchain
  have hm_pow_sub : (m : ℝ) ^ (-(α₁ - α₂)) = (m : ℝ) ^ (-α₁) / (m : ℝ) ^ (-α₂) := by
    rw [← Real.rpow_sub hm_pos]; congr 1; ring
  have hlog_pow_sub : (Real.log m) ^ (β₁ - β₂) = (Real.log m) ^ β₁ / (Real.log m) ^ β₂ :=
    Real.rpow_sub hlog_pos β₁ β₂
  calc (m : ℝ) ^ (-(α₁ - α₂)) * (Real.log m) ^ (β₁ - β₂)
      = ((m : ℝ) ^ (-α₁) / (m : ℝ) ^ (-α₂)) * ((Real.log m) ^ β₁ / (Real.log m) ^ β₂) := by
        rw [hm_pow_sub, hlog_pow_sub]
    _ = (c₂ * C_M / c_lo) * ((c_lo * ((m : ℝ) ^ (-α₁) * (Real.log m) ^ β₁)) /
          (c₂ * C_M * ((m : ℝ) ^ (-α₂) * (Real.log m) ^ β₂))) := by
        field_simp [hc_lo_pos.ne', hc₂.ne', hCM_pos.ne']
    _ ≤ (c₂ * C_M / c_lo) * (PaperLib.NormedSpace.quasiGelfandNumber T_wiener m).toReal :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)

/-- **Lemma `lem:tem93`** (Temlyakov 1993, Ch. 2, Lemma 2.1): Littlewood--Paley hyperbolic-block
`L_q` estimate for `1 < p < q < ∞`. -/
theorem temlyakov_dyadicBlockSum_lp_le (d : ℕ) {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ f : UnitAddTorus (Fin d) → ℂ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm f (ENNReal.ofReal q) volume ≤
          C * (∑' j : Fin d → ℤ,
            (eLpNorm (UnitAddTorus.dyadicBlockSum f j) (ENNReal.ofReal p) volume) ^ q *
              ENNReal.ofReal ((2 : ℝ) ^ ((UnitAddTorus.dyadicIndexNorm j : ℝ) * (q / p - 1)))) ^
                (1 / q) :=
  UnitAddTorus.temlyakov_eLpNorm_le_dyadicBlockSum d hp hpq

/-! ### 2. Gelfand Numbers in $L_q(\mathbb{T}^d)$ for $1 \leq q \leq 2$ (`thm:gel_L_q<2`) -/

/-- **Theorem `thm:gel_L_q<2`**: for `1 ≤ θ ≤ 2`, `1 ≤ q ≤ 2`, and `r > 1 - 1/θ`,
`c_m(A^r_θ)_{L_q} ≍ m^{-(r - 1/2 + 1/θ)} (log m)^{(d - 1) r}`. -/
theorem quasiGelfandNumber_wiener_lq_le_two {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {θ q : ℝ≥0∞} (h1θ : 1 ≤ θ) (hθ2 : θ ≤ 2) (h1q : 1 ≤ q) (hq2 : q ≤ 2)
    (hr : 1 - PaperLib.NormedSpace.invExponent θ < r) :
    have : Fact (1 ≤ q) := ⟨h1q⟩
    let hEmb : HasWeightedEmbedding θ 1 r := by
      rw [hasWeightedEmbedding_iff]
      have h1_nn : 0 ≤ 1 - PaperLib.NormedSpace.invExponent θ := by
        have hle : PaperLib.NormedSpace.invExponent θ ≤ 1 := by
          simpa [PaperLib.NormedSpace.invExponent_def] using invExponent_le_of_le zero_lt_one h1θ
        linarith
      rcases eq_or_lt_of_le h1θ with rfl | h1θ_lt
      · exact Or.inl ⟨le_rfl, (lt_of_le_of_lt h1_nn hr).le⟩
      · exact Or.inr ⟨h1θ_lt, by
          have hinv1 : PaperLib.NormedSpace.invExponent (1 : ℝ≥0∞) = 1 := by
            rw [PaperLib.NormedSpace.invExponent_of_ne_top ENNReal.one_ne_top]; norm_num
          rwa [hinv1]⟩
    AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r (lt_of_lt_of_le zero_lt_one h1θ)
        hEmb (q := q)) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 / 2 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
  intro _ hEmb
  have hθ : 0 < θ := lt_of_lt_of_le zero_lt_one h1θ
  have h2_pos : (0 : ℝ≥0∞) < 2 := by norm_num
  have hr_pos : 0 < r := by
    have hle : PaperLib.NormedSpace.invExponent θ ≤ 1 := by
      simpa [PaperLib.NormedSpace.invExponent_def] using invExponent_le_of_le zero_lt_one h1θ
    linarith
  have hEmb2 : HasWeightedEmbedding θ 2 ((r + 0) - 0) := by
    rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
    exact Or.inl ⟨hθ2, hr_pos.le⟩
  have hEmb2' : HasWeightedEmbedding θ 2 (r - 0) := by simpa using hEmb2
  let q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have hconj : q.HolderConjugate q' := by
    rw [ENNReal.holderConjugate_iff, inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr h1q)]
  have h2q' : 2 ≤ q' := by
    have h2inv : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ := ENNReal.inv_le_inv.mpr hq2
    have hsub : 1 - q⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
      have hhalf : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
        ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
      rw [← hhalf]
      exact tsub_le_tsub_left h2inv 1
    simpa [q'] using ENNReal.inv_le_inv.mpr hsub
  have hq' : 0 < q' := lt_of_lt_of_le h2_pos h2q'
  have hEmb_q' : HasWeightedEmbedding θ q' ((r + 0) - 0) := by
    rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
    exact Or.inl ⟨hθ2.trans h2q', hr_pos.le⟩
  have hEmb_q'' : HasWeightedEmbedding θ q' (r - 0) := by simpa using hEmb_q'
  have hinv2 : PaperLib.NormedSpace.invExponent 2 = 1 / 2 := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top (by norm_num)]; norm_num
  have h_emb2_eq : ∀ m : ℕ,
      PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ h2_pos hEmb2') m =
        PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ h2_pos hEmb2) m := fun m ↦ by
    rw [quasiGelfandNumber_embedSpace_eq d hθ h2_pos le_rfl hEmb2',
      quasiGelfandNumber_embedSpace_eq d hθ h2_pos le_rfl hEmb2]
    simp only [add_zero]
  have h_emb_q_eq : ∀ m : ℕ,
      PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hq' hEmb_q'') m =
        PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hq' hEmb_q') m := fun m ↦ by
    rw [quasiGelfandNumber_embedSpace_eq d hθ hq' le_rfl hEmb_q'',
      quasiGelfandNumber_embedSpace_eq d hθ hq' le_rfl hEmb_q']
    simp only [add_zero]
  have hup_asymp_raw := ((asympEq_iff _ _).mp (quasiGelfandNumber_wiener_lt_two hd (r := r) (s := 0)
    le_rfl hθ hθ2 le_rfl (by
      rw [hinv2]
      rcases eq_or_lt_of_le hθ2 with rfl | hlt
      · rw [hinv2]; norm_num [hr_pos]
      · have hθtop : θ ≠ ⊤ := (lt_of_le_of_lt hθ2 (by norm_num)).ne
        have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
        have hθ2_r : θ.toReal < 2 := by simpa using ENNReal.toReal_strict_mono (by norm_num) hlt
        have hne : PaperLib.NormedSpace.invExponent θ - 1 / 2 ≠ 0 := by
          rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop, sub_ne_zero]
          exact (one_div_lt_one_div_of_lt hθt hθ2_r).ne'
        rw [div_self hne, mul_one]
        exact max_lt hr_pos hr))).1
  have hup_asymp : AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ h2_pos hEmb2') m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 / 2 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
    have h1 : AsympLe
        (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ h2_pos hEmb2') m).toReal)
        (fun m ↦ (m : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent 2 +
          PaperLib.NormedSpace.invExponent θ)) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
      simpa only [h_emb2_eq] using hup_asymp_raw
    exact AsympLe.trans h1 (AsympLe.of_forall_le fun m ↦ le_of_eq (by rw [hinv2]))
  have hlo_asymp_raw := ((asympEq_iff _ _).mp
    (quasiGelfandNumber_wiener_one_le_two_le hd (r := r) (s := 0) le_rfl h1θ hθ2 h2q' hr)).2
  have hlo_asymp : AsympLe
      (fun m ↦ (m : ℝ) ^ (-(r - 1 / 2 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hq' hEmb_q'') m).toReal)
        := by
    simpa only [h_emb_q_eq] using hlo_asymp_raw
  have hnorm_up : ∀ f : WeightedWienerSpace d r θ,
      ‖toLp d r hθ hEmb (q := q) f‖ ≤ ‖embedSpace d hθ h2_pos hEmb2' f‖ := fun f ↦ by
    have hq_2 : ‖toLp d r hθ hEmb (q := q) f‖ ≤ ‖toLp d r hθ hEmb (q := 2) f‖ := by
      rw [toLp_apply, toLp_apply, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top ?_
      rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := q) (μ := volume) (𝕜 := ℂ) _),
        eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) _)]
      exact (eLpNorm_le_eLpNorm_of_exponent_le hq2).trans_eq (by simp)
    refine hq_2.trans ?_
    let f0 := embedSpace d hθ h2_pos hEmb2' f
    let f0Lp := (memLp_wienerZero d (q' := 2) one_le_two le_rfl f0).toLp (f0.toLpOne : _)
    have h2eq : toLp d r hθ hEmb (q := 2) f = f0Lp := by
      have h1 : (toLp d r hθ hEmb (q := 2) f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
          toCont d r hθ hEmb f := by
        rw [toLp_apply]; exact ContinuousMap.coeFn_toLp _ _
      have h2 : (f0Lp : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] (f0.toLpOne : _ → ℂ) :=
        (memLp_wienerZero d (q' := 2) one_le_two le_rfl f0).coeFn_toLp
      let lhs1 : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d))) :=
        ((Lp.memLp (toLp d r hθ hEmb (q := 2) f)).mono_exponent one_le_two).toLp _
      let rhs1 : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d))) :=
        ((Lp.memLp f0Lp).mono_exponent one_le_two).toLp _
      have hl1 : lhs1 = rhs1 := by
        rw [← sub_eq_zero, ← mFourierCoeff_eq_zero_iff]
        intro k
        have hsub : ((lhs1 - rhs1 : Lp ℂ 1 volume) : _ → ℂ) =ᵐ[volume]
            (toCont d r hθ hEmb f : _ → ℂ) - (f0.toLpOne : _ → ℂ) := by
          filter_upwards [Lp.coeFn_sub lhs1 rhs1,
            (((Lp.memLp (toLp d r hθ hEmb (q := 2) f)).mono_exponent one_le_two).coeFn_toLp),
            (((Lp.memLp f0Lp).mono_exponent one_le_two).coeFn_toLp),
            h1, h2] with x hx hl hr h1x h2x
          rw [hx, Pi.sub_apply, hl, hr, h1x, h2x]; rfl
        rw [WeightedWienerSpace.mFourierCoeff_ae_eq hsub k,
          mFourierCoeff_sub_eq ((toCont d r hθ hEmb f).continuous.integrable_of_hasCompactSupport
            (.of_compactSpace _)) ((Lp.memLp _).integrable le_rfl) k]
        have hc1 : UnitAddTorus.mFourierCoeff (toCont d r hθ hEmb f : _ → ℂ) k =
            UnitAddTorus.mFourierCoeff f.toLpOne k := by
          rw [← WeightedWienerSpace.mFourierCoeff_ae_eq
            (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) (toCont d r hθ hEmb f)) k,
            toLp_one_toCont]
        rw [hc1]; dsimp [f0]; rw [embedSpace_apply, sub_self]
      apply Lp.ext
      filter_upwards [
        (((Lp.memLp (toLp d r hθ hEmb (q := 2) f)).mono_exponent one_le_two).coeFn_toLp),
        (((Lp.memLp f0Lp).mono_exponent one_le_two).coeFn_toLp)] with x hx1 hx2
      dsimp only [lhs1, rhs1] at hl1
      rw [← hx1, ← hx2, hl1]
    rw [h2eq]
    exact norm_toLp_wienerZero_le d (q' := 2) one_le_two le_rfl f0
  have hnorm_lo : ∀ f : WeightedWienerSpace d r θ,
      ‖embedSpace d hθ hq' hEmb_q'' f‖ ≤ ‖toLp d r hθ hEmb (q := q) f‖ := fun f ↦ by
    obtain ⟨g, hg_lp, hg_norm⟩ :=
      wiener_zero_norm_le_eLpNorm d (q' := q') h1q hq2 (toLp d r hθ hEmb (q := q) f)
    have hge : g = embedSpace d hθ hq' hEmb_q'' f := by
      apply WeightedWienerSpace.ext
      rw [hg_lp, toLp_apply]
      set lp_q := ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (toCont d r hθ hEmb f)
      have h1 : (((((Lp.memLp lp_q).mono_exponent h1q).toLp _ : Lp ℂ 1 volume) : _ → ℂ)) =ᵐ[volume]
          (toCont d r hθ hEmb f : _ → ℂ) := by
        filter_upwards [((Lp.memLp lp_q).mono_exponent h1q).coeFn_toLp,
          ContinuousMap.coeFn_toLp (p := q) (μ := volume) (𝕜 := ℂ) (toCont d r hθ hEmb f)]
          with x hx1 hx2
        rw [hx1, hx2]
      rw [← sub_eq_zero, ← mFourierCoeff_eq_zero_iff]
      intro k
      have hsub : (((((Lp.memLp lp_q).mono_exponent h1q).toLp _ -
          (embedSpace d hθ hq' hEmb_q'' f).toLpOne : Lp ℂ 1 volume) : _ → ℂ)) =ᵐ[volume]
          (toCont d r hθ hEmb f : _ → ℂ) -
            ((embedSpace d hθ hq' hEmb_q'' f).toLpOne : _ → ℂ) := by
        filter_upwards [Lp.coeFn_sub (((Lp.memLp lp_q).mono_exponent h1q).toLp _ : Lp ℂ 1 volume)
          (embedSpace d hθ hq' hEmb_q'' f).toLpOne, h1] with x hx h1x
        rw [hx, Pi.sub_apply, h1x]; rfl
      rw [WeightedWienerSpace.mFourierCoeff_ae_eq hsub k,
        mFourierCoeff_sub_eq ((toCont d r hθ hEmb f).continuous.integrable_of_hasCompactSupport
          (.of_compactSpace _))
          ((Lp.memLp (embedSpace d hθ hq' hEmb_q'' f).toLpOne).integrable le_rfl) k]
      have hc1 : UnitAddTorus.mFourierCoeff (toCont d r hθ hEmb f : _ → ℂ) k =
          UnitAddTorus.mFourierCoeff f.toLpOne k := by
        rw [← WeightedWienerSpace.mFourierCoeff_ae_eq
          (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) (toCont d r hθ hEmb f)) k,
          toLp_one_toCont]
      rw [hc1, embedSpace_apply, sub_self]
    rw [← hge]
    refine (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (hg_norm.trans ?_)
    rw [toLp_apply, Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
  have hqn_up : ∀ m : ℕ,
      (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal ≤
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ h2_pos hEmb2') m).toReal :=
          fun m ↦ by
    have hlt : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ h2_pos hEmb2') m < ⊤ :=
      ((PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le _)).trans_eq
        (quasiGelfandNumber_zero_eq _)).trans_lt
        (quasiOpENorm_embedSpace_lt_top d le_rfl hθ h2_pos hEmb2')
    refine ENNReal.toReal_mono hlt.ne
      (PaperLib.NormedSpace.le_quasiGelfandNumber_iff.mpr fun M hM ↦ ?_)
    refine (PaperLib.NormedSpace.quasiGelfandNumber_le (toLp d r hθ hEmb (q := q)) hM).trans ?_
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def, PaperLib.NormedSpace.quasiSubmoduleENorm_def]
    refine iSup_le fun x ↦ le_trans (ENNReal.ofReal_le_ofReal (hnorm_up x.1)) ?_
    exact le_iSup (fun y : {y : WeightedWienerSpace d r θ // y ∈ M ∧ ‖y‖ ≤ 1} ↦
      ENNReal.ofReal ‖embedSpace d hθ h2_pos hEmb2' y.1‖) x
  have hqn_lo : ∀ m : ℕ,
      (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hq' hEmb_q'') m).toReal ≤
        (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal := fun m ↦ by
    obtain ⟨B, _, hB⟩ := exists_toCont_bound d r hθ hEmb
    have hlt : PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m < ⊤ := by
      refine ((PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le _)).trans_eq
        (quasiGelfandNumber_zero_eq _)).trans_lt ?_
      refine (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := max B 0) fun f hf ↦ ?_).trans_lt
        ENNReal.ofReal_lt_top
      rw [toLp_apply, Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ?_
      rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := q) (μ := volume) (𝕜 := ℂ) _)]
      exact (eLpNorm_le_eLpNorm_of_exponent_le (le_top : q ≤ ⊤)).trans (by
        rw [eLpNorm_exponent_top (toCont d r hθ hEmb f).continuous.aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (((ContinuousMap.norm_coe_le_norm _ x).trans
          (hB f)).trans ((mul_le_of_le_one_right (by positivity) hf).trans (le_max_left _ _))))
    refine ENNReal.toReal_mono hlt.ne
      (PaperLib.NormedSpace.le_quasiGelfandNumber_iff.mpr fun M hM ↦ ?_)
    refine (PaperLib.NormedSpace.quasiGelfandNumber_le (embedSpace d hθ hq' hEmb_q'') hM).trans ?_
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def, PaperLib.NormedSpace.quasiSubmoduleENorm_def]
    refine iSup_le fun x ↦ le_trans (ENNReal.ofReal_le_ofReal (hnorm_lo x.1)) ?_
    exact le_iSup (fun y : {y : WeightedWienerSpace d r θ // y ∈ M ∧ ‖y‖ ≤ 1} ↦
      ENNReal.ofReal ‖toLp d r hθ hEmb (q := q) y.1‖) x
  rw [asympEq_iff]
  refine ⟨?_, ?_⟩
  · exact AsympLe.trans (AsympLe.of_forall_le hqn_up) hup_asymp
  · exact AsympLe.trans hlo_asymp (AsympLe.of_forall_le hqn_lo)

/-! ### 3. Gelfand Numbers in $L_q(\mathbb{T}^d)$ for $2 \leq q < \infty$ (`thm:gel_L_q>2`) -/

/-- **Theorem `thm:gel_L_q>2`**: for `0 < θ ≤ 2 ≤ q < ∞` and `r > 1/2 - 1/q + (1 - 1/θ)_+`,
`c_m(A^r_θ)_{L_q} ≍ m^{-(r - 1 + 1/q + 1/θ)} (log m)^{(d - 1)(r - 1/2 + 1/q)}`. -/
theorem quasiGelfandNumber_wiener_lq_gt_two {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {θ q : ℝ≥0∞} (hθ : 0 < θ) (hθ2 : θ ≤ 2) (h2q : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hr : 1 / 2 - 1 / q.toReal + max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    have : Fact (1 ≤ q) := ⟨le_trans one_le_two h2q⟩
    let hEmb : HasWeightedEmbedding θ 1 r := by
      rw [hasWeightedEmbedding_iff]
      have h12 : 0 ≤ 1 / 2 - 1 / q.toReal := by
        have h2_le_qR : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop h2q
        have : 1 / q.toReal ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2_le_qR
        linarith
      rcases le_or_gt θ 1 with hθ1 | h1θ
      · exact Or.inl ⟨hθ1, (lt_of_le_of_lt (add_nonneg h12 (le_max_left _ _)) hr).le⟩
      · exact Or.inr ⟨h1θ, by
          have hinv1 : PaperLib.NormedSpace.invExponent (1 : ℝ≥0∞) = 1 := by
            rw [PaperLib.NormedSpace.invExponent_of_ne_top ENNReal.one_ne_top]; norm_num
          rw [hinv1]
          have hmr : 1 - PaperLib.NormedSpace.invExponent θ ≤
            max 0 (1 - PaperLib.NormedSpace.invExponent θ) :=
            le_max_right _ _
          linarith⟩
    AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal))) := by
  intro _ hEmb
  have hup := quasiGelfandNumber_wiener_lq_gt_two_upper hd hθ hθ2 h2q hqtop hr
  have h2_le_qR : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop h2q
  have h12 : 0 ≤ 1 / 2 - 1 / q.toReal := by
    have : 1 / q.toReal ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2_le_qR
    linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (add_nonneg h12 (le_max_left _ _)) hr
  set s : ℝ := max (r + PaperLib.NormedSpace.invExponent θ - 1 / 2) 0 + 1
  have hs0 : 0 ≤ s := by positivity
  have hs_half : 1 / 2 < s := by
    dsimp [s]; linarith [le_max_right (r + PaperLib.NormedSpace.invExponent θ - 1 / 2) 0]
  have hsr : PaperLib.NormedSpace.invExponent θ - 1 / 2 < s - r := by
    dsimp [s]; linarith [le_max_left (r + PaperLib.NormedSpace.invExponent θ - 1 / 2) 0]
  have hinv2 : PaperLib.NormedSpace.invExponent 2 = 1 / 2 := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top (by norm_num)]; norm_num
  have hEmb_s : HasWeightedEmbedding 2 θ (s - r) := by
    rw [hasWeightedEmbedding_iff]
    rcases eq_or_lt_of_le hθ2 with rfl | hlt
    · rw [hinv2, sub_self] at hsr
      exact Or.inl ⟨le_rfl, hsr.le⟩
    · exact Or.inr ⟨hlt, by rwa [hinv2]⟩
  have h_op_lt : PaperLib.NormedSpace.quasiOpENorm (toLp d r hθ hEmb (q := q)) < ⊤ := by
    obtain ⟨B, _, hB⟩ := exists_toCont_bound d r hθ hEmb
    refine (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := max B 0) fun f hf ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top
    rw [toLp_apply, Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ?_
    rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := q) (μ := volume) (𝕜 := ℂ) _)]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (le_top : q ≤ ⊤)).trans (by
      rw [eLpNorm_exponent_top (toCont d r hθ hEmb f).continuous.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (((ContinuousMap.norm_coe_le_norm _ x).trans
        (hB f)).trans ((mul_le_of_le_one_right (by positivity) hf).trans (le_max_left _ _))))
  have hq_ofReal : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hqtop
  have hq_real_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q.toReal := by
    rw [hq_ofReal]; exact le_trans one_le_two h2q
  have : Fact (1 ≤ ENNReal.ofReal q.toReal) := ⟨hq_real_ge1⟩
  let T_wiener_real := toLp d r hθ hEmb (q := ENNReal.ofReal q.toReal)
  have h_op_lt_real : PaperLib.NormedSpace.quasiOpENorm T_wiener_real < ⊤ := by
    rw [show T_wiener_real = toLp d r hθ hEmb (q := ENNReal.ofReal q.toReal) from rfl]
    obtain ⟨B, _, hB⟩ := exists_toCont_bound d r hθ hEmb
    refine (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := max B 0) fun f hf ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top
    rw [toLp_apply, Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ?_
    rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := ENNReal.ofReal q.toReal) (μ := volume)
      (𝕜 := ℂ) _)]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (le_top : ENNReal.ofReal q.toReal ≤ ⊤)).trans (by
      rw [eLpNorm_exponent_top (toCont d r hθ hEmb f).continuous.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (((ContinuousMap.norm_coe_le_norm _ x).trans
        (hB f)).trans ((mul_le_of_le_one_right (by positivity) hf).trans (le_max_left _ _))))
  let T_sob :=
    UnitAddTorus.MixedSobolevSpace.toLpCLM (d := d) (q := ENNReal.ofReal q.toReal) hs_half
  have hfac : (T_sob : UnitAddTorus.MixedSobolevSpace d s →ₗ[ℂ]
      Lp ℂ (ENNReal.ofReal q.toReal) volume) =
      T_wiener_real.comp
        ((embedSpace d two_pos hθ hEmb_s).comp (mixedSobolevToWiener d hs0)) := by
    ext f
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, T_sob,
      UnitAddTorus.MixedSobolevSpace.toLpCLM_apply, T_wiener_real, toLp_apply]
    rw [toCont_embedSpace_mixedSobolev_eq hs0 hθ hEmb hEmb_s f]
  have hsob := UnitAddTorus.mixedSobolev_gelfandNumber_lp_real hd h2_le_qR hs_half
  obtain ⟨c₁, _c₂, hc₁, _hc₂, hsob_bd⟩ := hsob
  have hlo := asympLe_of_factorization_mixedSobolev hs0 hθ hθ2 hr_pos hsr T_sob
    T_wiener_real h_op_lt_real hEmb_s hfac hd
    (α₁ := s - (1 / 2 - 1 / q.toReal))
    (β₁ := ((d - 1 : ℕ) : ℝ) * (s - (1 / 2 - 1 / q.toReal)))
    (α₂ := (s - r) - PaperLib.NormedSpace.invExponent θ + 1 / 2)
    (β₂ := ((d - 1 : ℕ) : ℝ) * (s - r))
    rfl rfl ⟨c₁, hc₁, fun m hm ↦ (hsob_bd m hm).1⟩
  have hlo' : AsympLe
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal)))
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal) := by
    have hexp1 : -((s - (1 / 2 - 1 / q.toReal)) - ((s - r) - PaperLib.NormedSpace.invExponent θ +
      1 / 2)) =
        -(r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ) := by ring
    have hexp2 : ((d - 1 : ℕ) : ℝ) * (s - (1 / 2 - 1 / q.toReal)) - ((d - 1 : ℕ) : ℝ) * (s - r) =
        ((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal) := by ring
    rw [hexp1, hexp2] at hlo
    have h_rw : ∀ (q' : ℝ≥0∞) (hq' : q' = q) (hF' : Fact (1 ≤ q')) (hF : Fact (1 ≤ q)) (m : ℕ),
        (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q')) m).toReal =
          (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal := by
      rintro _ rfl _ _ _; rfl
    have heq_qn : (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber T_wiener_real m).toReal) =
        (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q :=
          q)) m).toReal) := by
      ext m
      exact h_rw (ENNReal.ofReal q.toReal) hq_ofReal _ _ m
    rwa [heq_qn] at hlo
  exact (asympEq_iff _ _).mpr ⟨hup, hlo'⟩

/-! ### 4. Gelfand Numbers in $L_\infty(\mathbb{T}^d)$ (`cor:gel_L_infty`) -/

private theorem norm_toCont_le_embedSpace_one {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (hEmb : HasWeightedEmbedding θ 1 r) (hEmb1 : HasWeightedEmbedding θ 1 (r - 0))
    (f : WeightedWienerSpace d r θ) :
    ‖toCont d r hθ hEmb f‖ ≤ ‖embedSpace d hθ zero_lt_one hEmb1 f‖ := by
  refine (ContinuousMap.norm_le (toCont d r hθ hEmb f)
    ((WeightedWienerSpace.isQuasiNorm (d := d) (r := 0) zero_lt_one).norm_nonneg
      (embedSpace d hθ zero_lt_one hEmb1 f))).mpr fun z ↦ ?_
  have hf := summable_mFourierCoeff_of_mem hθ hEmb f
  rw [toCont_apply_eq_tsum]
  have hsum_z : Summable (fun k : Fin d → ℤ ↦
      ‖UnitAddTorus.mFourierCoeff f.toLpOne k * UnitAddTorus.mFourier k z‖) :=
    hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier k) z).trans_eq
          UnitAddTorus.mFourier_norm)
  refine (norm_tsum_le_tsum_norm hsum_z).trans ?_
  refine (hsum_z.tsum_le_tsum (fun k ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier k) z).trans_eq
        UnitAddTorus.mFourier_norm)) hf).trans_eq ?_
  rw [← WeightedWienerSpace.norm_coeffMap zero_lt_one, lp.norm_eq_tsum_rpow (by simp)]
  simp [embedSpace_apply]

/-- **Corollary `cor:gel_L_infty`**: for `0 < θ ≤ 2` and `r > (1 - 1/θ)_+`,
`c_m(A^r_θ)_{C(𝕋^d)} ≍ m^{-(r - 1 + 1/θ)} (log m)^{(d - 1) r}`. -/
theorem quasiGelfandNumber_wiener_linfty {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {θ : ℝ≥0∞} (hθ : 0 < θ) (hθ2 : θ ≤
      2) (hr : max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    let hEmb : HasWeightedEmbedding θ 1 r := by
      rw [hasWeightedEmbedding_iff]
      rcases le_or_gt θ 1 with hθ1 | h1θ
      · exact Or.inl ⟨hθ1, (lt_of_le_of_lt (le_max_left _ _) hr).le⟩
      · exact Or.inr ⟨h1θ, by
          have hinv1 : PaperLib.NormedSpace.invExponent (1 : ℝ≥0∞) = 1 := by
            rw [PaperLib.NormedSpace.invExponent_of_ne_top ENNReal.one_ne_top]; norm_num
          rw [hinv1]
          exact lt_of_le_of_lt (le_max_right _ _) hr⟩
    AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toCont d r hθ hEmb) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
  intro hEmb
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hinv1 : PaperLib.NormedSpace.invExponent (1 : ℝ≥0∞) = 1 := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top ENNReal.one_ne_top]; norm_num
  have hEmb1 : HasWeightedEmbedding θ 1 ((r + 0) - 0) := by simpa using hEmb
  have hEmb1' : HasWeightedEmbedding θ 1 (r - 0) := by simpa using hEmb
  have h_emb1_eq : ∀ m : ℕ,
      PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ zero_lt_one hEmb1') m =
        PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ zero_lt_one hEmb1) m := fun m ↦ by
    rw [quasiGelfandNumber_embedSpace_eq d hθ zero_lt_one le_rfl hEmb1',
      quasiGelfandNumber_embedSpace_eq d hθ zero_lt_one le_rfl hEmb1]
    simp only [add_zero]
  have hqn_up : ∀ m : ℕ,
      (PaperLib.NormedSpace.quasiGelfandNumber (toCont d r hθ hEmb) m).toReal ≤
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ zero_lt_one hEmb1') m).toReal :=
          fun m ↦ by
    have hlt : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ zero_lt_one hEmb1') m < ⊤ :=
      ((PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le _)).trans_eq
        (quasiGelfandNumber_zero_eq _)).trans_lt
        (quasiOpENorm_embedSpace_lt_top d le_rfl hθ zero_lt_one hEmb1')
    refine ENNReal.toReal_mono hlt.ne
      (PaperLib.NormedSpace.le_quasiGelfandNumber_iff.mpr fun M hM ↦ ?_)
    refine (PaperLib.NormedSpace.quasiGelfandNumber_le (toCont d r hθ hEmb) hM).trans ?_
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def, PaperLib.NormedSpace.quasiSubmoduleENorm_def]
    refine iSup_le fun x ↦ le_trans (ENNReal.ofReal_le_ofReal
        (norm_toCont_le_embedSpace_one hθ hEmb hEmb1' x.1)) ?_
    exact le_iSup (fun y : {y : WeightedWienerSpace d r θ // y ∈ M ∧ ‖y‖ ≤ 1} ↦
      ENNReal.ofReal ‖embedSpace d hθ zero_lt_one hEmb1' y.1‖) x
  have h_embed_up : AsympLe
      (fun m ↦
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ zero_lt_one hEmb1') m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
    rcases le_or_gt θ 1 with hθ1 | h1θ
    · have hr_lt : max 0 ((1 - PaperLib.NormedSpace.invExponent θ) *
          ((PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent 1) /
            (PaperLib.NormedSpace.invExponent θ - 1 / 2))) < r := by
        rw [hinv1]
        rcases eq_or_lt_of_le hθ1 with rfl | hlt
        · rw [hinv1]; norm_num [hr_pos]
        · have hθtop : θ ≠ ⊤ := (lt_trans hlt (by norm_num)).ne
          have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
          have hθ1_r : θ.toReal < 1 := by simpa using ENNReal.toReal_strict_mono (by norm_num) hlt
          have h1_lt : 1 < 1 / θ.toReal := one_lt_one_div hθt hθ1_r
          have hneg : (1 - PaperLib.NormedSpace.invExponent θ) *
              ((PaperLib.NormedSpace.invExponent θ - 1) / (PaperLib.NormedSpace.invExponent θ -
                1 / 2)) ≤ 0 := by
            rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
              (div_nonneg (by linarith) (by linarith))
          rw [max_eq_left hneg]; exact hr_pos
      have hup1 := ((asympEq_iff _ _).mp
        (quasiGelfandNumber_wiener_lt_two hd (r := r) (s := 0) (η := 1) le_rfl
          hθ hθ1 one_le_two hr_lt)).1
      have hup1' : AsympLe
          (fun m ↦
            (PaperLib.NormedSpace.quasiGelfandNumber
              (embedSpace d hθ zero_lt_one hEmb1') m).toReal)
          (fun m ↦ (m : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent 1 +
            PaperLib.NormedSpace.invExponent θ)) *
            (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
        simpa only [h_emb1_eq] using hup1
      exact AsympLe.trans hup1' (AsympLe.of_forall_le fun m ↦ le_of_eq (by rw [hinv1]))
    · have hr_ge : PaperLib.NormedSpace.invExponent 1 - PaperLib.NormedSpace.invExponent θ < r := by
        rw [hinv1]; exact lt_of_le_of_lt (le_max_right _ _) hr
      have hup2 := ((asympEq_iff _ _).mp
        (quasiGelfandNumber_wiener_ge_eta hd (r := r) (s := 0) le_rfl hθ zero_lt_one h1θ.le
          hr_ge)).1
      have hup2' : AsympLe
          (fun m ↦
            (PaperLib.NormedSpace.quasiGelfandNumber
              (embedSpace d hθ zero_lt_one hEmb1') m).toReal)
          (fun m ↦ (m : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent 1 +
            PaperLib.NormedSpace.invExponent θ)) *
            (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
        simpa only [h_emb1_eq] using hup2
      exact AsympLe.trans hup2' (AsympLe.of_forall_le fun m ↦ le_of_eq (by rw [hinv1]))
  have hup : AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toCont d r hθ hEmb) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) :=
    AsympLe.trans (AsympLe.of_forall_le hqn_up) h_embed_up
  set s : ℝ := max (r + PaperLib.NormedSpace.invExponent θ - 1 / 2) 0 + 2
  have hs0 : 0 ≤ s := by positivity
  have hs1 : 1 < s := by
    dsimp [s]; linarith [le_max_right (r + PaperLib.NormedSpace.invExponent θ - 1 / 2) 0]
  have hsr : PaperLib.NormedSpace.invExponent θ - 1 / 2 < s - r := by
    dsimp [s]; linarith [le_max_left (r + PaperLib.NormedSpace.invExponent θ - 1 / 2) 0]
  have hinv2 : PaperLib.NormedSpace.invExponent 2 = 1 / 2 := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top (by norm_num)]; norm_num
  have hEmb_s : HasWeightedEmbedding 2 θ (s - r) := by
    rw [hasWeightedEmbedding_iff]
    rcases eq_or_lt_of_le hθ2 with rfl | hlt
    · rw [hinv2, sub_self] at hsr
      exact Or.inl ⟨le_rfl, hsr.le⟩
    · exact Or.inr ⟨hlt, by rwa [hinv2]⟩
  have h_op_lt : PaperLib.NormedSpace.quasiOpENorm (toCont d r hθ hEmb) < ⊤ := by
    obtain ⟨B, _, hB⟩ := exists_toCont_bound d r hθ hEmb
    exact (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := max B 0) fun f hf ↦
      (hB f).trans ((mul_le_of_le_one_right (by positivity) hf).trans
        (le_max_left _ _))).trans_lt ENNReal.ofReal_lt_top
  let T_sob := UnitAddTorus.MixedSobolevSpace.toContCLM (d := d) (by linarith : 1 / 2 < s)
  have hfac : (T_sob : UnitAddTorus.MixedSobolevSpace d s →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) =
      (toCont d r hθ hEmb).comp
        ((embedSpace d two_pos hθ hEmb_s).comp (mixedSobolevToWiener d hs0)) := by
    ext f x
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, T_sob,
      UnitAddTorus.MixedSobolevSpace.toContCLM_apply]
    rw [toCont_embedSpace_mixedSobolev_eq hs0 hθ hEmb hEmb_s f]
  have hsob := UnitAddTorus.mixedSobolev_gelfandNumber_continuous_real hd hs1
  obtain ⟨c₁, _c₂, hc₁, _hc₂, hsob_bd⟩ := hsob
  have hlo := asympLe_of_factorization_mixedSobolev hs0 hθ hθ2 hr_pos hsr T_sob
    (toCont d r hθ hEmb) h_op_lt hEmb_s hfac hd
    (α₁ := s - 1 / 2)
    (β₁ := ((d - 1 : ℕ) : ℝ) * s)
    (α₂ := (s - r) - PaperLib.NormedSpace.invExponent θ + 1 / 2)
    (β₂ := ((d - 1 : ℕ) : ℝ) * (s - r))
    rfl rfl ⟨c₁, hc₁, fun m hm ↦ (hsob_bd m hm).1⟩
  have hlo' : AsympLe
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toCont d r hθ hEmb) m).toReal) := by
    have hexp1 : -((s - 1 / 2) - ((s - r) - PaperLib.NormedSpace.invExponent θ + 1 / 2)) =
        -(r - 1 + PaperLib.NormedSpace.invExponent θ) := by ring
    have hexp2 : ((d - 1 : ℕ) : ℝ) * s - ((d - 1 : ℕ) : ℝ) * (s - r) =
        ((d - 1 : ℕ) : ℝ) * r := by ring
    rw [hexp1, hexp2] at hlo
    exact hlo
  exact (asympEq_iff _ _).mpr ⟨hup, hlo'⟩

end

end Papers.arxiv_2611_12558
