module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import PaperLib.InformationTheory.VectorQuantization.SingularDecay
public import PaperLib.InformationTheory.VectorQuantization.Zador
public import Papers.arxiv_2604_02354.VoronoiHessian
public import Papers.arxiv_2604_02354.ZadorBregmanProxy
public import Papers.arxiv_2604_02354.ZadorBregmanProxyAsymptotics
public import Papers.arxiv_2604_02354.ZadorBregmanStep5
public import Papers.arxiv_2604_02354.ZadorMatrixFieldProxy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Papers.arxiv_2604_02354.BregmanDefs

/-!
# Compact-Support Matrix-Field Zador Theorem (`Section 6`, `Steps 5–7`)

Completes Steps 5–7 of the proof of `thm:ZadorFields` (`Zador_Article.tex:2466-2505`) of Boutoille
and Pagès (*Zador Theorem for optimal quantization with respect to Bregman divergences*,
`arXiv:2604.02354`) under minimal boundary/infinity escape control on `U`:

1. **Step 5 (`P` versus `P_m`)**: `step5_matrixField_proxy_asymptotic_comparison`.
2. **Step 6 (`m → ∞` for compactly supported `P ≪ volume`)**:
   `tendsto_realMatrixFieldOptQuantDistortion_compact_ac`.
3. **Step 7 (`P = P^a + P^s` on compact `K ⊆ U`)**: convex Euclidean comparison
   `matrixFieldOptQuantDistortion_le_rpow_mul_edist_convex`, singular decay
   `tendsto_realMatrixFieldOptQuantDistortion_compact_singular`, and general compact-support sharp
   asymptotics (`tendsto_realMatrixFieldOptQuantDistortion_of_isCompact_support` and
   `tendsto_realMatrixFieldOptQuantError_of_isCompact_support`).
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Step 5: `P` versus `P_m` Control for Matrix Fields -/

section MatrixFieldStep5

variable {d : ℕ}

private lemma continuous_finset_inf'_cost {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun ξ ↦ s.inf' hs (f · ξ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hs)
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun ξ ↦ (insert a t).inf' hs (f · ξ)) =
          fun ξ ↦ min (f a ξ) (t.inf' ht (f · ξ)) := funext fun ξ ↦ Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma exists_fine_matrixField_padding_codebook {U : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (x0 : EuclideanSpace ℝ (Fin d)) {L ε₀ : ℝ} (hL : 0 < L) (hε₀ : 0 < ε₀)
    (hKenv_ne : (boxClosed x0 L ∩ closure (epsInterior U ε₀)).Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ∃ (k₀ : ℕ) (C_pad : ℝ), 1 ≤ k₀ ∧ 0 ≤ C_pad ∧
      ∀ {k : ℕ}, k₀ ≤ k →
        let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
        let Γ_pad := (activeIdx K_env x0 L k).image (cellCenter x0 L k)
        Γ_pad.Nonempty ∧ Γ_pad.card ≤ k ^ d ∧ (Γ_pad : Set _) ⊆ U ∧
          ∀ ξ ∈ K_env, ∃ a ∈ Γ_pad, matrixFieldCost S ξ a ^ (r / 2) ≤ C_pad * (k : ℝ) ^ (-r) := by
  let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
  have hKenv_eps : K_env ⊆ epsInterior U (2 * (ε₀ / 4)) := fun x ⟨_, hxcl⟩ ↦
    closure_epsInterior_subset_of_lt (by linarith) (by positivity) hxcl
  obtain ⟨k₀, hk₀, hk₀_sub⟩ := exists_activeIdx_subset_compact_epsInterior x0 hL
    (by positivity : 0 < ε₀ / 4) hKenv_eps
  let K_pad := boxClosed x0 L ∩ closure (epsInterior U (ε₀ / 4))
  have hKpad_comp : IsCompact K_pad := (isCompact_boxClosed x0 L).inter_right isClosed_closure
  have hKpad_U : K_pad ⊆ U := fun x ⟨_, hxcl⟩ ↦
    (mem_epsInterior_iff.mp (closure_epsInterior_subset_of_lt
      (by positivity : 0 < ε₀ / 4) (by positivity) hxcl)).1
  obtain ⟨M, hM_nn, hM_le⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ K_pad, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S y)‖ ≤ M := by
    obtain ⟨ξ₀, hξ₀⟩ := hKenv_ne
    have hKpad_ne : K_pad.Nonempty := ⟨ξ₀, hξ₀.1,
      closure_mono (epsInterior_anti (by linarith)) hξ₀.2⟩
    obtain ⟨y₀, _, hmax⟩ := hKpad_comp.exists_isMaxOn hKpad_ne
      (continuous_norm.comp_continuousOn
        (continuous_toEuclideanCLM_matrix.comp_continuousOn (hS_cont.mono hKpad_U)))
    exact ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S y₀)‖, norm_nonneg _, fun y hy ↦ hmax hy⟩
  let C_pad : ℝ := (M * (Real.sqrt d * (L / 2)) ^ 2) ^ (r / 2)
  refine ⟨k₀, C_pad, hk₀, by positivity, fun {k} hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨ξ₀, hξ₀⟩ := hKenv_ne
  obtain ⟨j₀, hj₀_box, _⟩ := exists_cell_cover_of_mem_boxClosed' x0 hL hk1 hξ₀.1
  have hj₀_act : j₀ ∈ activeIdx K_env x0 L k := mem_activeIdx_iff.mpr ⟨ξ₀, hj₀_box, hξ₀⟩
  refine ⟨⟨cellCenter x0 L k j₀, Finset.mem_image_of_mem _ hj₀_act⟩,
    (Finset.card_image_le.trans (Finset.card_le_univ _)).trans_eq
      (by simp [Fintype.card_pi, Fintype.card_fin]),
    fun a ha ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨j, hj, rfl⟩
    exact hKpad_U (hk₀_sub hk j hj (cellCenter_mem_boxClosed x0 hL.le hk1 j))
  · obtain ⟨j, hj_box, hj_dist⟩ := exists_cell_cover_of_mem_boxClosed' x0 hL hk1 hξ.1
    have hj_act : j ∈ activeIdx K_env x0 L k := mem_activeIdx_iff.mpr ⟨ξ, hj_box, hξ⟩
    let a := cellCenter x0 L k j
    have ha_pad : a ∈ K_pad := hk₀_sub hk j hj_act (cellCenter_mem_boxClosed x0 hL.le hk1 j)
    have hcost_nn : 0 ≤ matrixFieldCost S ξ a :=
      matrixFieldCost_nonneg_of_posSemidef (hPos a (hKpad_U ha_pad)).posSemidef ξ
    have hcost_le : matrixFieldCost S ξ a ≤ M * ‖ξ - a‖ ^ 2 := by
      rw [matrixFieldCost_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hM_le a ha_pad) (norm_nonneg _))
            (norm_nonneg _)).trans_eq (by ring))))
    have hsq_le : M * ‖ξ - a‖ ^ 2 ≤
        (M * (Real.sqrt d * (L / 2)) ^ 2) * ((k : ℝ) ^ (-2 : ℝ)) := by
      have h1 : ‖ξ - a‖ ^ 2 ≤ (Real.sqrt d * (L / 2)) ^ 2 * ((k : ℝ) ^ (-2 : ℝ)) := by
        calc ‖ξ - a‖ ^ 2
          _ ≤ (Real.sqrt d * (L / (2 * (k : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hj_dist 2
          _ = (Real.sqrt d * (L / 2)) ^ 2 * ((k : ℝ) ^ (-2 : ℝ)) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le,
              Real.rpow_natCast]
            field_simp [hk_pos.ne']
      exact (mul_le_mul_of_nonneg_left h1 hM_nn).trans_eq (by ring)
    refine ⟨a, Finset.mem_image_of_mem _ hj_act,
      (Real.rpow_le_rpow hcost_nn (hcost_le.trans hsq_le) (by positivity)).trans_eq ?_⟩
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hk_pos.le _),
      ← Real.rpow_mul hk_pos.le, show (-2 : ℝ) * (r / 2) = -r by ring]

private lemma realMatrixFieldQuantDistortion_eq_integral_mul_density
    {U A : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPos : ∀ x ∈ U, (S x).PosDef) (hAcomp : IsCompact A)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμA : μ Aᶜ = 0)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_nn : ∀ ξ, 0 ≤ w ξ) (hw_meas : Measurable w)
    (hw_int : Integrable w volume) (hμ_eq : μ = volume.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {r C : ℝ} (hr : 0 < r) {Γ : Finset (EuclideanSpace ℝ (Fin d))}
    (hΓne : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U)
    (hbd : ∀ ξ ∈ A, (Γ.inf' hΓne fun a ↦ matrixFieldCost S ξ a) ^ (r / 2) ≤ C) :
    realMatrixFieldQuantDistortion S μ r Γ =
      ∫ ξ, A.indicator (fun y ↦ (Γ.inf' hΓne fun a ↦ matrixFieldCost S y a) ^ (r / 2)) ξ * w ξ := by
  let g_raw : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ (Γ.inf' hΓne fun a ↦ matrixFieldCost S ξ a) ^ (r / 2)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator g_raw
  have hg_cont : Continuous g_raw :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp
      (continuous_finset_inf'_cost hΓne fun a _ ↦ by
        simp_rw [matrixFieldCost_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
        exact (continuous_id.sub continuous_const).inner
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S a)).continuous.comp
            (continuous_id.sub continuous_const)))
  have hg_meas : Measurable g :=
    measurable_indicator_of_continuousOn_isClosed hAcomp.isClosed hg_cont.continuousOn
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ Set.indicator_nonneg (fun y _ ↦ Real.rpow_nonneg
    (Finset.le_inf' hΓne _ fun a ha ↦
      matrixFieldCost_nonneg_of_posSemidef (hPos a (hΓU ha)).posSemidef y) _) ξ
  have hg_le : ∀ ξ, g ξ ≤ max C 0 := fun ξ ↦ by
    by_cases hξ : ξ ∈ A
    · simp only [g, Set.indicator_of_mem hξ]; exact (hbd ξ hξ).trans (le_max_left C 0)
    · simp only [g, Set.indicator_of_notMem hξ]; exact le_max_right C 0
  have hgw_int : Integrable (fun ξ ↦ g ξ * w ξ) volume :=
    (hw_int.const_mul (max C 0)).mono' (hg_meas.mul hw_meas).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn ξ) (hw_nn ξ))]
        exact mul_le_mul_of_nonneg_right (hg_le ξ) (hw_nn ξ))
  have hlint : matrixFieldQuantDistortion S μ r Γ =
      ∫⁻ ξ, ENNReal.ofReal (g ξ * w ξ) ∂volume := by
    rw [matrixFieldQuantDistortion_eq_lintegral_rpow_div_two
      (fun x hx ↦ (hPos x hx).posSemidef) μ hr hΓU hΓne]
    have hae : ∀ᵐ ξ ∂μ, ENNReal.ofReal ((Γ.inf' hΓne fun a ↦ matrixFieldCost S ξ a) ^ (r / 2)) =
        ENNReal.ofReal (g ξ) := (ae_iff.mpr hμA).mono fun ξ hξA ↦ by
      simp only [g, g_raw, Set.indicator_of_mem hξA]
    rw [lintegral_congr_ae hae, hμ_eq,
      lintegral_withDensity_eq_lintegral_mul _ hw_meas.ennreal_ofReal hg_meas.ennreal_ofReal]
    exact lintegral_congr fun ξ ↦ by
      dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (hw_nn ξ), mul_comm]
  have hof := ofReal_integral_eq_lintegral_ofReal hgw_int
    (Eventually.of_forall fun ξ ↦ mul_nonneg (hg_nn ξ) (hw_nn ξ))
  rw [realMatrixFieldQuantDistortion_def, hlint, ← hof,
    ENNReal.toReal_ofReal (integral_nonneg fun ξ ↦ mul_nonneg (hg_nn ξ) (hw_nn ξ))]

private lemma abs_realMatrixFieldQuantDistortion_sub_proxy_le
    {U K : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPos : ∀ x ∈ U, (S x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (x0 : EuclideanSpace ℝ (Fin d)) {L ε₀ : ℝ} (hL : 0 < L)
    (hKeps : K ⊆ epsInterior U (2 * ε₀)) (hε₀ : 0 < ε₀) (hKbox : K ⊆ boxClosed x0 L)
    {m : ℕ} (hm : 1 ≤ m)
    (hsub : ∀ j ∈ activeIdx K x0 L m,
      boxClosed (cellCorner x0 L m j) (L / m) ⊆ boxClosed x0 L ∩ closure (epsInterior U ε₀))
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓne : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U)
    (hbound : ∀ ξ ∈ boxClosed x0 L ∩ closure (epsInterior U ε₀),
      ∃ a ∈ Γ, matrixFieldCost S ξ a ^ (r / 2) ≤ C) :
    |realMatrixFieldQuantDistortion S P r Γ -
        realMatrixFieldQuantDistortion S (proxyMeasure P x0 L m) r Γ| ≤
      C * ∫ ξ in boxClosed x0 L,
        |cubeAverage (fun y ↦ (P.rnDeriv volume y).toReal) x0 L m ξ -
          (P.rnDeriv volume ξ).toReal| := by
  let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
  have hKenv_comp : IsCompact K_env := (isCompact_boxClosed x0 L).inter_right isClosed_closure
  have hK_Kenv : K ⊆ K_env := fun ξ hξ ↦
    ⟨hKbox hξ, subset_closure (epsInterior_anti (by linarith) (hKeps hξ))⟩
  have hPKenv : P K_envᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hK_Kenv) hPK
  have hPm_Kenv : proxyMeasure P x0 L m K_envᶜ = 0 := proxyMeasure_compl_eq_zero hPK x0 hL hm hsub
  have hPbox : P (boxClosed x0 L)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hKbox) hPK
  have : IsProbabilityMeasure (proxyMeasure P x0 L m) :=
    isProbabilityMeasure_proxyMeasure hPac hL hPbox hm
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (P.rnDeriv volume y).toReal
  have hh_nn : ∀ y, 0 ≤ h y := fun _ ↦ ENNReal.toReal_nonneg
  let h_m : EuclideanSpace ℝ (Fin d) → ℝ := cubeAverage h x0 L m
  have hh_meas : Measurable h := (Measure.measurable_rnDeriv P volume).ennreal_toReal
  have hh_int : Integrable h volume :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv P volume).aemeasurable
      (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top P Set.univ)).ne
  have hP_wd : P = volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ)) := by
    have hae : (fun ξ ↦ ENNReal.ofReal (h ξ)) =ᵐ[volume] P.rnDeriv volume :=
      (Measure.rnDeriv_lt_top P volume).mono fun ξ hξ ↦ ENNReal.ofReal_toReal hξ.ne
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq P volume hPac]
  have hbd_inf : ∀ ξ ∈ K_env, (Γ.inf' hΓne fun a ↦ matrixFieldCost S ξ a) ^ (r / 2) ≤ C :=
    fun ξ hξ ↦ by
      obtain ⟨a, ha, ha_le⟩ := hbound ξ hξ
      exact (Real.rpow_le_rpow (Finset.le_inf' hΓne _ fun b hb ↦
        matrixFieldCost_nonneg_of_posSemidef (hPos b (hΓU hb)).posSemidef ξ)
        (Finset.inf'_le (fun b ↦ matrixFieldCost S ξ b) ha) (by positivity)).trans ha_le
  have h1 := realMatrixFieldQuantDistortion_eq_integral_mul_density hPos hKenv_comp
    hPKenv hh_nn hh_meas hh_int hP_wd hr hΓne hΓU hbd_inf
  have h2 := realMatrixFieldQuantDistortion_eq_integral_mul_density hPos hKenv_comp
    hPm_Kenv (cubeAverage_nonneg hh_nn x0 L m)
    (measurable_cubeAverage h x0 L m) (integrable_cubeAverage h x0 L m)
    (proxyMeasure_eq_withDensity_cubeAverage hPac x0 hL hm) hr hΓne hΓU hbd_inf
  let g := K_env.indicator fun y ↦ (Γ.inf' hΓne fun a ↦ matrixFieldCost S y a) ^ (r / 2)
  have hg_cont : Continuous (fun y ↦ (Γ.inf' hΓne fun a ↦ matrixFieldCost S y a) ^ (r / 2)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp
      (continuous_finset_inf'_cost hΓne fun a _ ↦ by
        simp_rw [matrixFieldCost_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
        exact (continuous_id.sub continuous_const).inner
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S a)).continuous.comp
            (continuous_id.sub continuous_const)))
  have hg_meas : Measurable g :=
    measurable_indicator_of_continuousOn_isClosed hKenv_comp.isClosed hg_cont.continuousOn
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ Set.indicator_nonneg (fun y _ ↦ Real.rpow_nonneg
    (Finset.le_inf' hΓne _ fun a ha ↦
      matrixFieldCost_nonneg_of_posSemidef (hPos a (hΓU ha)).posSemidef y) _) ξ
  have hg_le : ∀ ξ, g ξ ≤ C := fun ξ ↦ by
    by_cases hξ : ξ ∈ K_env
    · simp only [g, Set.indicator_of_mem hξ]; exact hbd_inf ξ hξ
    · simp only [g, Set.indicator_of_notMem hξ]; exact hC
  have hint_gh : Integrable (fun ξ ↦ g ξ * h ξ) volume :=
    (hh_int.const_mul C).mono' (hg_meas.mul hh_meas).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn ξ) (hh_nn ξ))]
        exact mul_le_mul_of_nonneg_right (hg_le ξ) (hh_nn ξ))
  have hint_ghm : Integrable (fun ξ ↦ g ξ * h_m ξ) volume :=
    ((integrable_cubeAverage h x0 L m).const_mul C).mono'
      (hg_meas.mul (measurable_cubeAverage h x0 L m)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn ξ)
          (cubeAverage_nonneg hh_nn x0 L m ξ))]
        exact mul_le_mul_of_nonneg_right (hg_le ξ) (cubeAverage_nonneg hh_nn x0 L m ξ))
  rw [h1, h2, ← integral_sub hint_gh hint_ghm]
  have hsupp_box : ∀ ξ ∉ boxClosed x0 L, g ξ * h ξ - g ξ * h_m ξ = 0 := fun ξ hξ ↦ by
    have hnot : ξ ∉ K_env := fun hmem ↦ hξ hmem.1
    simp [g, hnot]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_box]
  calc |∫ ξ in boxClosed x0 L, (g ξ * h ξ - g ξ * h_m ξ)|
    _ ≤ ∫ ξ in boxClosed x0 L, ‖g ξ * h ξ - g ξ * h_m ξ‖ :=
      (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ ξ in boxClosed x0 L, C * |h_m ξ - h ξ| := by
      refine setIntegral_mono_on (hint_gh.sub hint_ghm).norm.integrableOn
        (((integrable_cubeAverage h x0 L m).sub hh_int).abs.const_mul C).integrableOn
        (measurableSet_boxClosed x0 L) fun ξ _ ↦ ?_
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hg_nn ξ), abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hg_le ξ) (abs_nonneg _)
    _ = C * ∫ ξ in boxClosed x0 L, |h_m ξ - h ξ| := integral_const_mul C _

private lemma tendsto_nat_div_floor_rpow_root_mf {d : ℕ} (hd : 1 ≤ d) {ε r : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        ((Nat.floor ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) : ℕ) : ℝ) ^ (-r))
      atTop (𝓝 (ε ^ (-(r / (d : ℝ))))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let k : ℕ → ℕ := fun n ↦ Nat.floor ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
  have hk_atTop : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨m, hm⟩ := exists_nat_gt (max b 0)
    have hm_pos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    obtain ⟨N, hN⟩ := exists_nat_ge ((m : ℝ) ^ d / ε)
    refine ⟨N, fun n hn ↦ (le_max_left b 0).trans (hm.le.trans ?_)⟩
    exact_mod_cast Nat.le_floor (by
      have h1 : (m : ℝ) ^ d ≤ ε * (n : ℝ) :=
        ((div_le_iff₀ hε).mp (hN.trans (Nat.cast_le.mpr hn))).trans_eq (mul_comm _ _)
      calc (m : ℝ) = ((m : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_mul hm_pos, mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ = ((m : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hm_pos d) h1 (by positivity))
  have hratio : Tendsto (fun n : ℕ ↦ (ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / (k n : ℝ))
      atTop (𝓝 1) := by
    have hhi : Tendsto (fun n : ℕ ↦ 1 + 1 / (k n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hk_atTop)
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hk_atTop.eventually_gt_atTop 0] with n hkn
      exact (one_le_div hkn).mpr (Nat.floor_le (by positivity))
    · filter_upwards [hk_atTop.eventually_gt_atTop 0] with n hkn
      exact (div_le_div_of_nonneg_right (Nat.lt_floor_add_one _).le hkn.le).trans_eq
        (by rw [add_div, div_self hkn.ne'])
  have hpow := (hratio.rpow_const (Or.inl one_ne_zero) (p := r)).const_mul (ε ^ (-(r / (d : ℝ))))
  rw [Real.one_rpow, mul_one] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hk_atTop.eventually_gt_atTop 0] with n hn hkn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  change ε ^ (-(r / (d : ℝ))) * (((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / (k n : ℝ)) ^ r) =
    (n : ℝ) ^ (r / (d : ℝ)) * (k n : ℝ) ^ (-r)
  rw [Real.div_rpow (by positivity) hkn.le, Real.mul_rpow hε.le hn_pos.le,
    Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hε.le, ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div,
    div_eq_mul_inv (_ * _) ((k n : ℝ) ^ r), ← Real.rpow_neg hkn.le, ← mul_assoc,
    ← mul_assoc (ε ^ (-(r / (d : ℝ)))), ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero,
    one_mul]

/-- Uniform `O(n^{-r/d})` upper bound on normalized matrix-field optimal quantization distortion
for any probability measure supported inside `boxClosed x0 L ∩ closure (epsInterior U ε₀)`. -/
theorem isBoundedUnder_normalized_matrixFieldOptQuantDistortion {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (x0 : EuclideanSpace ℝ (Fin d)) {L ε₀ : ℝ} (hL : 0 < L) (hε₀ : 0 < ε₀)
    (hKenv_ne : (boxClosed x0 L ∩ closure (epsInterior U ε₀)).Nonempty)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : μ (boxClosed x0 L ∩ closure (epsInterior U ε₀))ᶜ = 0) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S μ U r n) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
  obtain ⟨k₀, C_pad, _, hC_nn, hpad⟩ :=
    exists_fine_matrixField_padding_codebook hS_cont hPos x0 hL hε₀ hKenv_ne hr
  have htend := tendsto_nat_div_floor_rpow_root_mf hd (r := r) zero_lt_one
  rw [Real.one_rpow] at htend
  have hev_t := htend.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
  refine ⟨C_pad * 2, Filter.eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (k₀ ^ d + 1), hev_t] with n hn hle2
  let k := Nat.floor ((1 * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
  have hk_ge : k₀ ≤ k := Nat.le_floor <| by
    have h1 : (k₀ : ℝ) ^ d ≤ 1 * (n : ℝ) := by rw [one_mul]; exact_mod_cast (by omega : k₀ ^ d ≤ n)
    calc (k₀ : ℝ) = ((k₀ : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg k₀), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      _ = ((k₀ : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ (1 * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg k₀) d) h1 (by positivity)
  have hk_card : k ^ d ≤ n := by
    have hfl : (k : ℝ) ^ d ≤ 1 * (n : ℝ) := by
      calc (k : ℝ) ^ d = (k : ℝ) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
        _ ≤ ((1 * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg k) (Nat.floor_le (by positivity)) hd_pos.le
        _ = 1 * (n : ℝ) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    rw [one_mul] at hfl; exact_mod_cast hfl
  obtain ⟨hΓ_ne, hΓ_c, hΓ_U, hΓ_bd⟩ := hpad hk_ge
  let Γ := (activeIdx K_env x0 L k).image (cellCenter x0 L k)
  have hopt_le : matrixFieldOptQuantDistortion S μ U r n ≤
      ENNReal.ofReal (C_pad * (k : ℝ) ^ (-r)) := by
    refine (matrixFieldOptQuantDistortion_le_of_subset S μ U r hΓ_U hΓ_ne
      (hΓ_c.trans hk_card)).trans ?_
    rw [matrixFieldQuantDistortion_eq_lintegral_rpow_div_two
      (fun x hx ↦ (hPos x hx).posSemidef) μ hr hΓ_U hΓ_ne]
    calc (∫⁻ ξ, ENNReal.ofReal ((Γ.inf' hΓ_ne fun a ↦ matrixFieldCost S ξ a) ^ (r / 2)) ∂μ)
      _ ≤ ∫⁻ _ξ, ENNReal.ofReal (C_pad * (k : ℝ) ^ (-r)) ∂μ := by
        refine lintegral_mono_ae ((ae_iff.mpr hμ).mono fun ξ hξ ↦ ?_)
        obtain ⟨a, ha, ha_le⟩ := hΓ_bd ξ hξ
        have hnn := Finset.le_inf' hΓ_ne _ fun b hb ↦
          matrixFieldCost_nonneg_of_posSemidef (hPos b (hΓ_U hb)).posSemidef ξ
        exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow hnn
          (Finset.inf'_le (fun b ↦ matrixFieldCost S ξ b) ha) (by positivity)).trans ha_le)
      _ = ENNReal.ofReal (C_pad * (k : ℝ) ^ (-r)) := by rw [lintegral_const, measure_univ, mul_one]
  have hreal_le : realMatrixFieldOptQuantDistortion S μ U r n ≤ C_pad * (k : ℝ) ^ (-r) := by
    rw [realMatrixFieldOptQuantDistortion_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hopt_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC_nn (Real.rpow_nonneg (Nat.cast_nonneg k) _)))
  calc (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S μ U r n
    _ ≤ (n : ℝ) ^ (r / (d : ℝ)) * (C_pad * (k : ℝ) ^ (-r)) :=
      mul_le_mul_of_nonneg_left hreal_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = C_pad * ((n : ℝ) ^ (r / (d : ℝ)) * (k : ℝ) ^ (-r)) := by ring
    _ ≤ C_pad * 2 := mul_le_mul_of_nonneg_left hle2 hC_nn

/-- **Step 5 (Matrix-Field `P` versus `P_m` Control)**: asymptotic comparison between `P` and
`proxyMeasure P x0 L m` in terms of `∫_{boxClosed x0 L} |h_m - h|`. -/
theorem step5_matrixField_proxy_asymptotic_comparison {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U K : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (x0 : EuclideanSpace ℝ (Fin d)) {L ε₀ : ℝ} (hL : 0 < L)
    (hKeps : K ⊆ epsInterior U (2 * ε₀)) (hε₀ : 0 < ε₀) (hKbox : K ⊆ boxClosed x0 L) :
    ∃ C_pad : ℝ, 0 ≤ C_pad ∧ ∀ {m : ℕ}, 1 ≤ m →
      (∀ j ∈ activeIdx K x0 L m,
        boxClosed (cellCorner x0 L m j) (L / m) ⊆ boxClosed x0 L ∩ closure (epsInterior U ε₀)) →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        let l1_err := ∫ ξ in boxClosed x0 L,
          |cubeAverage (fun y ↦ (P.rnDeriv volume y).toReal) x0 L m ξ -
            (P.rnDeriv volume ξ).toReal|
        Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
            realMatrixFieldOptQuantDistortion S P U r n) atTop ≤
          (1 - ε) ^ (-(r / (d : ℝ))) * Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
            realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n) atTop +
          C_pad * ε ^ (-(r / (d : ℝ))) * l1_err ∧
        (1 - ε) ^ (r / (d : ℝ)) * (Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
            realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n) atTop -
          C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) ≤
          Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
            realMatrixFieldOptQuantDistortion S P U r n) atTop := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
  have hKenv_comp : IsCompact K_env := (isCompact_boxClosed x0 L).inter_right isClosed_closure
  have hKenv_U : K_env ⊆ U := fun x ⟨_, hxcl⟩ ↦
    (mem_epsInterior_iff.mp (closure_epsInterior_subset_of_lt hε₀ hε₀ hxcl)).1
  have hK_Kenv : K ⊆ K_env := fun ξ hξ ↦
    ⟨hKbox hξ, subset_closure (epsInterior_anti (by linarith) (hKeps hξ))⟩
  have hPKenv : P K_envᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hK_Kenv) hPK
  have hKenv_ne : K_env.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hPKenv
  obtain ⟨k₀, C_pad, _, hC_nn, hpad⟩ :=
    exists_fine_matrixField_padding_codebook hS_cont hPos x0 hL hε₀ hKenv_ne hr
  refine ⟨C_pad, hC_nn, fun {m} hm hsub {ε} hε0 hε1 ↦ ?_⟩
  intro l1_err
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hPbox : P (boxClosed x0 L)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hKbox) hPK
  let P_m := proxyMeasure P x0 L m
  have : IsProbabilityMeasure P_m := isProbabilityMeasure_proxyMeasure hPac hL hPbox hm
  have hPm_Kenv : P_m K_envᶜ = 0 := proxyMeasure_compl_eq_zero hPK x0 hL hm hsub
  let k_fn : ℕ → ℕ := fun n ↦ Nat.floor ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
  let n1_fn : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * (1 - ε))
  obtain ⟨N_pad, hN_pad⟩ := exists_nat_ge (((k₀ : ℝ) ^ d) / ε)
  obtain ⟨N_1ε, hN_1ε⟩ := exists_nat_ge ((1 : ℝ) / (1 - ε))
  let N₀ := max (max N_pad N_1ε) 1
  have h_step_n : ∀ n ≥ N₀,
      1 ≤ n1_fn n ∧ k₀ ≤ k_fn n ∧ n1_fn n + (k_fn n) ^ d ≤ n ∧
      realMatrixFieldOptQuantDistortion S P U r n ≤
        realMatrixFieldOptQuantDistortion S P_m U r (n1_fn n) +
          C_pad * (k_fn n : ℝ) ^ (-r) * l1_err ∧
      realMatrixFieldOptQuantDistortion S P_m U r n ≤
        realMatrixFieldOptQuantDistortion S P U r (n1_fn n) +
          C_pad * (k_fn n : ℝ) ^ (-r) * l1_err := by
    intro n hn
    have hn1_pos : 1 ≤ n1_fn n := Nat.le_floor <| by
      have hle1 : (1 : ℝ) ≤ (n : ℝ) * (1 - ε) := (div_le_iff₀ h1ε).mp <|
        hN_1ε.trans (Nat.cast_le.mpr (((le_max_right N_pad N_1ε).trans (le_max_left _ 1)).trans hn))
      exact_mod_cast hle1
    have hk_ge : k₀ ≤ k_fn n := Nat.le_floor <| by
      have hle : (k₀ : ℝ) ^ d ≤ ε * (n : ℝ) := ((div_le_iff₀ hε0).mp <| hN_pad.trans
        (Nat.cast_le.mpr (((le_max_left N_pad N_1ε).trans (le_max_left _ 1)).trans hn))).trans_eq
          (mul_comm _ _)
      calc (k₀ : ℝ) = ((k₀ : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg k₀), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ = ((k₀ : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg k₀) d) hle (by positivity)
    have hsum_le : n1_fn n + (k_fn n) ^ d ≤ n := by
      have hfl1 : (n1_fn n : ℝ) ≤ (n : ℝ) * (1 - ε) := Nat.floor_le (by positivity)
      have hfl2 : (k_fn n : ℝ) ^ d ≤ ε * (n : ℝ) := by
        calc (k_fn n : ℝ) ^ d = (k_fn n : ℝ) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
          _ ≤ ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) hd_pos.le
          _ = ε * (n : ℝ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      exact_mod_cast (by linarith : (n1_fn n : ℝ) + (k_fn n : ℝ) ^ d ≤ (n : ℝ))
    obtain ⟨hΓp_ne, hΓp_card, hΓp_U, hΓp_bd⟩ := hpad hk_ge
    let Γ_pad := (activeIdx K_env x0 L (k_fn n)).image (cellCenter x0 L (k_fn n))
    have hC_k_nn : 0 ≤ C_pad * (k_fn n : ℝ) ^ (-r) :=
      mul_nonneg hC_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hswap : ∀ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₁]
        [IsProbabilityMeasure μ₂], μ₁ K_envᶜ = 0 → μ₂ K_envᶜ = 0 →
        (∀ Γ : Finset (EuclideanSpace ℝ (Fin d)), Γ.Nonempty → (Γ : Set _) ⊆ U → Γ_pad ⊆ Γ →
          realMatrixFieldQuantDistortion S μ₁ r Γ ≤
            realMatrixFieldQuantDistortion S μ₂ r Γ + C_pad * (k_fn n : ℝ) ^ (-r) * l1_err) →
        realMatrixFieldOptQuantDistortion S μ₁ U r n ≤
          realMatrixFieldOptQuantDistortion S μ₂ U r (n1_fn n) +
            C_pad * (k_fn n : ℝ) ^ (-r) * l1_err := by
      intro μ₁ μ₂ _ _ hμ₁ hμ₂ hcmp
      have htop₂ := matrixFieldOptQuantDistortion_proxy_lt_top S hKenv_comp hKenv_U hKenv_ne
        hμ₂ hr.le hn1_pos
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hlt : matrixFieldOptQuantDistortion S μ₂ U r (n1_fn n) <
          matrixFieldOptQuantDistortion S μ₂ U r (n1_fn n) + ENNReal.ofReal δ :=
        ENNReal.lt_add_right htop₂.ne (ENNReal.ofReal_pos.mpr hδ).ne'
      conv_lhs at hlt => rw [matrixFieldOptQuantDistortion_def, optQuantizationDistortion_def]
      have hex : ∃ Γ₁ : Finset (EuclideanSpace ℝ (Fin d)), (Γ₁ : Set _) ⊆ U ∧ Γ₁.Nonempty ∧
          Γ₁.card ≤ n1_fn n ∧
          matrixFieldQuantDistortion S μ₂ r Γ₁ <
            matrixFieldOptQuantDistortion S μ₂ U r (n1_fn n) + ENNReal.ofReal δ := by
        by_contra hnone; push Not at hnone
        exact not_lt_of_ge (le_iInf fun Γ₁ ↦ le_iInf fun hU₁ ↦ le_iInf fun hne₁ ↦
          le_iInf fun hc₁ ↦ matrixFieldQuantDistortion_def S μ₂ r Γ₁ ▸
            hnone Γ₁ hU₁ hne₁ hc₁) hlt
      obtain ⟨Γ₁, hΓ₁_U, hΓ₁_ne, hΓ₁_card, hΓ₁_lt⟩ := hex
      let Γ := Γ₁ ∪ Γ_pad
      have hΓ_ne : Γ.Nonempty := hΓ₁_ne.mono Finset.subset_union_left
      have hΓ_U : (Γ : Set _) ⊆ U := by
        rw [Finset.coe_union]; exact Set.union_subset hΓ₁_U hΓp_U
      have hΓ_card : Γ.card ≤ n :=
        ((Finset.card_union_le Γ₁ Γ_pad).trans (Nat.add_le_add hΓ₁_card hΓp_card)).trans hsum_le
      have htop_Γ₁ : matrixFieldQuantDistortion S μ₂ r Γ₁ ≠ ⊤ :=
        (lt_trans hΓ₁_lt (ENNReal.add_lt_top.mpr ⟨htop₂, ENNReal.ofReal_lt_top⟩)).ne
      have htop_Γ_μ₁ : matrixFieldQuantDistortion S μ₁ r Γ ≠ ⊤ := by
        obtain ⟨a₀, ha₀⟩ := hKenv_ne
        have hcont : Continuous (fun ξ ↦ (Γ.inf' hΓ_ne fun a ↦ matrixFieldCost S ξ a) ^ (r / 2)) :=
          (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp
            (continuous_finset_inf'_cost hΓ_ne fun a _ ↦ by
              simp_rw [matrixFieldCost_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
              exact (continuous_id.sub continuous_const).inner
                ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S a)).continuous.comp
                  (continuous_id.sub continuous_const)))
        obtain ⟨ξ₁, _, hξ₁_max⟩ := hKenv_comp.exists_isMaxOn ⟨a₀, ha₀⟩ hcont.continuousOn
        rw [matrixFieldQuantDistortion_eq_lintegral_rpow_div_two
          (fun x hx ↦ (hPos x hx).posSemidef) μ₁ hr hΓ_U hΓ_ne]
        have hconst_lt : ∫⁻ _ξ, ENNReal.ofReal ((Γ.inf' hΓ_ne fun a ↦ matrixFieldCost S ξ₁ a) ^
            (r / 2)) ∂μ₁ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ _)
        exact ((lintegral_mono_ae ((ae_iff.mpr hμ₁).mono fun ξ hξ ↦
          ENNReal.ofReal_le_ofReal (hξ₁_max hξ))).trans_lt hconst_lt).ne
      have h1 : realMatrixFieldOptQuantDistortion S μ₁ U r n ≤
          realMatrixFieldQuantDistortion S μ₁ r Γ := by
        rw [realMatrixFieldOptQuantDistortion_def, realMatrixFieldQuantDistortion_def]
        exact ENNReal.toReal_mono htop_Γ_μ₁
          (matrixFieldOptQuantDistortion_le_of_subset S μ₁ U r hΓ_U hΓ_ne hΓ_card)
      have h2 := hcmp Γ hΓ_ne hΓ_U Finset.subset_union_right
      have h3 : realMatrixFieldQuantDistortion S μ₂ r Γ ≤
          realMatrixFieldQuantDistortion S μ₂ r Γ₁ := by
        rw [realMatrixFieldQuantDistortion_def, realMatrixFieldQuantDistortion_def]
        exact ENNReal.toReal_mono htop_Γ₁ (by
          rw [matrixFieldQuantDistortion_def, matrixFieldQuantDistortion_def]
          exact quantizationDistortion_mono_finset (matrixFieldSqrtDist S) μ₂ hr.le hΓ₁_ne
            Finset.subset_union_left)
      have h4 : realMatrixFieldQuantDistortion S μ₂ r Γ₁ ≤
          realMatrixFieldOptQuantDistortion S μ₂ U r (n1_fn n) + δ := by
        rw [realMatrixFieldQuantDistortion_def, realMatrixFieldOptQuantDistortion_def]
        exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop₂.ne, ENNReal.ofReal_ne_top⟩)
          hΓ₁_lt.le).trans_eq (by rw [ENNReal.toReal_add htop₂.ne ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hδ.le])
      linarith
    have hbd_all : ∀ Γ : Finset (EuclideanSpace ℝ (Fin d)), Γ.Nonempty → (Γ : Set _) ⊆ U →
        Γ_pad ⊆ Γ → ∀ ξ ∈ K_env, ∃ a ∈ Γ,
          matrixFieldCost S ξ a ^ (r / 2) ≤ C_pad * (k_fn n : ℝ) ^ (-r) :=
      fun Γ _ _ hsub_pad ξ hξ ↦ by
        obtain ⟨a, ha, ha_le⟩ := hΓp_bd ξ hξ
        exact ⟨a, hsub_pad ha, ha_le⟩
    refine ⟨hn1_pos, hk_ge, hsum_le,
      hswap P P_m hPKenv hPm_Kenv fun Γ hne hU_Γ hsub_p ↦ by
        have habs := abs_realMatrixFieldQuantDistortion_sub_proxy_le hPos P hPac hPK
          x0 hL hKeps hε₀ hKbox hm hsub hr hC_k_nn hne hU_Γ (hbd_all Γ hne hU_Γ hsub_p)
        linarith [(abs_le.mp habs).2],
      hswap P_m P hPm_Kenv hPKenv fun Γ hne hU_Γ hsub_p ↦ by
        have habs := abs_realMatrixFieldQuantDistortion_sub_proxy_le hPos P hPac hPK
          x0 hL hKeps hε₀ hKbox hm hsub hr hC_k_nn hne hU_Γ (hbd_all Γ hne hU_Γ hsub_p)
        linarith [(abs_le.mp habs).1]⟩
  let u_P : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P U r n
  let u_Pm : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (r / (d : ℝ)) *
    realMatrixFieldOptQuantDistortion S P_m U r n
  have hbdd_P := isBoundedUnder_normalized_matrixFieldOptQuantDistortion hd hr hS_cont hPos
    x0 hL hε₀ hKenv_ne P hPKenv
  have hbdd_Pm := isBoundedUnder_normalized_matrixFieldOptQuantDistortion hd hr hS_cont hPos
    x0 hL hε₀ hKenv_ne P_m hPm_Kenv
  have hlow_P : Filter.IsBoundedUnder (· ≥ ·) atTop u_P := ⟨0, Filter.eventually_map.mpr
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realMatrixFieldOptQuantDistortion_nonneg _ _ _ _ _))⟩
  have hlow_Pm : Filter.IsBoundedUnder (· ≥ ·) atTop u_Pm := ⟨0, Filter.eventually_map.mpr
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realMatrixFieldOptQuantDistortion_nonneg _ _ _ _ _))⟩
  have hn1_atTop : Tendsto n1_fn atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨M, hM⟩ := exists_nat_ge ((b : ℝ) / (1 - ε))
    refine ⟨M, fun n hn ↦ Nat.le_floor <| (div_le_iff₀ h1ε).mp <| hM.trans (Nat.cast_le.mpr hn)⟩
  constructor
  · let L_Pm := Filter.limsup u_Pm atTop
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let η := δ / (2 * (1 - ε) ^ (-(r / (d : ℝ))))
    have hη : 0 < η := by positivity
    have hev_Pm : ∀ᶠ k in atTop, u_Pm k < L_Pm + η :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hbdd_Pm
    have htend_up : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / (n1_fn n : ℝ)) ^ (r / (d : ℝ)) * (L_Pm + η) +
          C_pad * ((n : ℝ) ^ (r / (d : ℝ)) * (k_fn n : ℝ) ^ (-r)) * l1_err) atTop
        (𝓝 ((1 - ε) ^ (-(r / (d : ℝ))) * (L_Pm + η) +
          C_pad * ε ^ (-(r / (d : ℝ))) * l1_err)) :=
      ((tendsto_nat_div_floor_rpow h1ε).mul_const (L_Pm + η)).add
        (((tendsto_nat_div_floor_rpow_root_mf hd hε0).const_mul C_pad).mul_const l1_err)
    have hlim_lt : (1 - ε) ^ (-(r / (d : ℝ))) * (L_Pm + η) +
        C_pad * ε ^ (-(r / (d : ℝ))) * l1_err <
        (1 - ε) ^ (-(r / (d : ℝ))) * L_Pm + C_pad * ε ^ (-(r / (d : ℝ))) * l1_err + δ := by
      have hmul : (1 - ε) ^ (-(r / (d : ℝ))) * η = δ / 2 := by
        dsimp only [η]; field_simp [(Real.rpow_pos_of_pos h1ε _).ne']
      linarith
    have hev_bound := htend_up.eventually (Iio_mem_nhds hlim_lt)
    refine Filter.limsup_le_of_le hlow_P.isCoboundedUnder_le ?_
    filter_upwards [eventually_ge_atTop N₀, hn1_atTop.eventually hev_Pm, hev_bound] with
      n hn hu_lt hup_lt
    obtain ⟨hn1_pos, _, _, hstep_P, _⟩ := h_step_n n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast ((le_max_right _ 1).trans hn)
    have hn1_cast : (0 : ℝ) < n1_fn n := by exact_mod_cast hn1_pos
    have hmul_step := mul_le_mul_of_nonneg_left hstep_P (Real.rpow_nonneg hn_pos.le (r / (d : ℝ)))
    have hsplit : (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P_m U r (n1_fn n) =
        ((n : ℝ) / (n1_fn n : ℝ)) ^ (r / (d : ℝ)) * u_Pm (n1_fn n) := by
      dsimp only [u_Pm]; rw [Real.div_rpow hn_pos.le hn1_cast.le]
      field_simp [(Real.rpow_pos_of_pos hn1_cast (r / (d : ℝ))).ne']
    have hle1 : u_P n ≤ ((n : ℝ) / (n1_fn n : ℝ)) ^ (r / (d : ℝ)) * (L_Pm + η) +
        C_pad * ((n : ℝ) ^ (r / (d : ℝ)) * (k_fn n : ℝ) ^ (-r)) * l1_err := by
      calc u_P n
        _ ≤ (n : ℝ) ^ (r / (d : ℝ)) * (realMatrixFieldOptQuantDistortion S P_m U r (n1_fn n) +
            C_pad * (k_fn n : ℝ) ^ (-r) * l1_err) := hmul_step
        _ = ((n : ℝ) / (n1_fn n : ℝ)) ^ (r / (d : ℝ)) * u_Pm (n1_fn n) +
            C_pad * ((n : ℝ) ^ (r / (d : ℝ)) * (k_fn n : ℝ) ^ (-r)) * l1_err := by
          rw [mul_add, hsplit]; ring
        _ ≤ ((n : ℝ) / (n1_fn n : ℝ)) ^ (r / (d : ℝ)) * (L_Pm + η) +
            C_pad * ((n : ℝ) ^ (r / (d : ℝ)) * (k_fn n : ℝ) ^ (-r)) * l1_err :=
          add_le_add_left (mul_le_mul_of_nonneg_left hu_lt.le
            (Real.rpow_nonneg (div_nonneg hn_pos.le hn1_cast.le) _)) _
    exact hle1.trans hup_lt.le
  · let I_Pm := Filter.liminf u_Pm atTop
    let n_inv : ℕ → ℕ := fun N ↦ Nat.ceil ((N : ℝ) / (1 - ε))
    have hn_inv_eq : ∀ N : ℕ, n1_fn (n_inv N) = N := fun N ↦ by
      refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
      · exact (div_le_iff₀ h1ε).mp (Nat.le_ceil _)
      · by_cases hN0 : N = 0
        · subst hN0; simp [n_inv]
        · have hlt := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg N) h1ε.le)
          have hmul := mul_lt_mul_of_pos_right hlt h1ε
          rw [add_mul, div_mul_cancel₀ _ h1ε.ne', one_mul] at hmul
          linarith
    have hn_inv_atTop : Tendsto n_inv atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b
      refine ⟨b, fun N hN ↦ ?_⟩
      have h1ε_le1 : 1 - ε ≤ 1 := by linarith
      have h1 : (b : ℝ) ≤ (N : ℝ) / (1 - ε) :=
        (Nat.cast_le.mpr hN).trans (le_div_self (Nat.cast_nonneg N) h1ε h1ε_le1)
      exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
    have hratio_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) / (n_inv N : ℝ)) ^ (r / (d : ℝ)))
        atTop (𝓝 ((1 - ε) ^ (r / (d : ℝ)))) := by
      have hbase : Tendsto (fun N : ℕ ↦ (N : ℝ) / (n_inv N : ℝ)) atTop (𝓝 (1 - ε)) := by
        have hlo : Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) / (1 - ε) + 1)))
            atTop (𝓝 (1 - ε)) := by
          have hev : ∀ᶠ N : ℕ in atTop,
              (N : ℝ) / ((N : ℝ) / (1 - ε) + 1) = (1 - ε) / (1 + (1 - ε) / (N : ℝ)) := by
            filter_upwards [eventually_ge_atTop 1] with N hN
            have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [h1ε.ne', hN0]
          rw [tendsto_congr' hev]
          have hden : Tendsto (fun N : ℕ ↦ 1 + (1 - ε) / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rw [add_zero] at hden
          have hdiv_t : Tendsto (fun N : ℕ ↦ (1 - ε) / (1 + (1 - ε) / (N : ℝ)))
              atTop (𝓝 ((1 - ε) / 1)) := Filter.Tendsto.div tendsto_const_nhds hden one_ne_zero
          rwa [div_one] at hdiv_t
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hceil_pos : (0 : ℝ) < n_inv N :=
            lt_of_lt_of_le (div_pos (by exact_mod_cast hN) h1ε) (Nat.le_ceil _)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) hceil_pos
            (Nat.ceil_lt_add_one (by positivity)).le
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hceil_pos : (0 : ℝ) < n_inv N :=
            lt_of_lt_of_le (div_pos (by exact_mod_cast hN) h1ε) (Nat.le_ceil _)
          exact (div_le_iff₀ hceil_pos).mpr
            (((div_le_iff₀ h1ε).mp (Nat.le_ceil _)).trans_eq (mul_comm _ _))
      exact hbase.rpow_const (Or.inl h1ε.ne')
    change (1 - ε) ^ (r / (d : ℝ)) * (I_Pm - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) ≤
      Filter.liminf u_P atTop
    suffices ∀ δ > 0, (1 - ε) ^ (r / (d : ℝ)) *
        (I_Pm - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) - δ ≤ Filter.liminf u_P atTop by
      by_contra hlt; push Not at hlt
      let δ := ((1 - ε) ^ (r / (d : ℝ)) *
        (I_Pm - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) - Filter.liminf u_P atTop) / 2
      have hδ_le := this δ (by dsimp only [δ]; linarith)
      dsimp only [δ] at hδ_le
      linarith
    intro δ hδ
    let η := δ / (2 * (1 - ε) ^ (r / (d : ℝ)))
    have hη : 0 < η := by positivity
    have hev_Pm : ∀ᶠ n in atTop, I_Pm - η < u_Pm n :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hlow_Pm
    have htend_lo : Tendsto (fun N : ℕ ↦ ((N : ℝ) / (n_inv N : ℝ)) ^ (r / (d : ℝ)) *
        (I_Pm - η - C_pad * ((n_inv N : ℝ) ^ (r / (d : ℝ)) *
          (k_fn (n_inv N) : ℝ) ^ (-r)) * l1_err)) atTop
        (𝓝 ((1 - ε) ^ (r / (d : ℝ)) *
          (I_Pm - η - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err))) :=
      hratio_inv.mul (tendsto_const_nhds.sub
        (((tendsto_nat_div_floor_rpow_root_mf hd hε0).comp hn_inv_atTop).const_mul C_pad
          |>.mul_const l1_err))
    have hlim_gt : (1 - ε) ^ (r / (d : ℝ)) *
        (I_Pm - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) - δ <
        (1 - ε) ^ (r / (d : ℝ)) * (I_Pm - η - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) := by
      have hmul : (1 - ε) ^ (r / (d : ℝ)) * η = δ / 2 := by
        dsimp only [η]; field_simp [(Real.rpow_pos_of_pos h1ε _).ne']
      linarith
    have hev_lo := htend_lo.eventually (Ioi_mem_nhds hlim_gt)
    refine Filter.le_liminf_of_le hbdd_P.isCoboundedUnder_ge ?_
    filter_upwards [eventually_ge_atTop 1, hn_inv_atTop.eventually (eventually_ge_atTop N₀),
      hn_inv_atTop.eventually hev_Pm, hev_lo] with N hN1 hn_ge hu_gt hlo_gt
    obtain ⟨_, _, _, _, hstep_Pm⟩ := h_step_n (n_inv N) hn_ge
    rw [hn_inv_eq N] at hstep_Pm
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hn_pos : (0 : ℝ) < n_inv N := by exact_mod_cast ((le_max_right _ 1).trans hn_ge)
    have hmul_step := mul_le_mul_of_nonneg_left hstep_Pm
      (Real.rpow_nonneg hn_pos.le (r / (d : ℝ)))
    have h1 : u_Pm (n_inv N) - C_pad * ((n_inv N : ℝ) ^ (r / (d : ℝ)) *
        (k_fn (n_inv N) : ℝ) ^ (-r)) * l1_err ≤
        ((n_inv N : ℝ) / (N : ℝ)) ^ (r / (d : ℝ)) * u_P N := by
      have hsplit : (n_inv N : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P U r N =
          ((n_inv N : ℝ) / (N : ℝ)) ^ (r / (d : ℝ)) * u_P N := by
        dsimp only [u_P]; rw [Real.div_rpow hn_pos.le hN_pos.le]
        field_simp [(Real.rpow_pos_of_pos hN_pos (r / (d : ℝ))).ne']
      linarith [show u_Pm (n_inv N) ≤ ((n_inv N : ℝ) / (N : ℝ)) ^ (r / (d : ℝ)) * u_P N +
        C_pad * ((n_inv N : ℝ) ^ (r / (d : ℝ)) * (k_fn (n_inv N) : ℝ) ^ (-r)) * l1_err by
          calc u_Pm (n_inv N)
            _ ≤ (n_inv N : ℝ) ^ (r / (d : ℝ)) * (realMatrixFieldOptQuantDistortion S P U r N +
                C_pad * (k_fn (n_inv N) : ℝ) ^ (-r) * l1_err) := hmul_step
            _ = _ := by rw [mul_add, hsplit]; ring]
    have h2 := mul_le_mul_of_nonneg_left
      ((sub_le_sub_right hu_gt.le _).trans h1)
      (Real.rpow_nonneg (div_nonneg hN_pos.le hn_pos.le) (r / (d : ℝ)))
    have hcancel : ((N : ℝ) / (n_inv N : ℝ)) ^ (r / (d : ℝ)) *
        (((n_inv N : ℝ) / (N : ℝ)) ^ (r / (d : ℝ)) * u_P N) = u_P N := by
      rw [← mul_assoc, ← Real.mul_rpow (div_nonneg hN_pos.le hn_pos.le)
        (div_nonneg hn_pos.le hN_pos.le), div_mul_div_cancel₀ hn_pos.ne',
        div_self hN_pos.ne', Real.one_rpow, one_mul]
    rw [hcancel] at h2
    exact hlo_gt.le.trans h2

end MatrixFieldStep5

end Papers.arxiv_2604_02354

end
