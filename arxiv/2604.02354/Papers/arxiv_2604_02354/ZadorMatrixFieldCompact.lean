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
public import Papers.arxiv_2604_02354.ZadorMatrixFieldStep5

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

/-! ### 2. Step 6: `m → ∞` Convergence for Compactly Supported `P ≪ volume` -/

section MatrixFieldStep6

variable {d : ℕ}

private lemma proxy_zador_sum_eq_integral_mf {d m : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hPac : P ≪ volume)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hPK : P Kᶜ = 0)
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) (hm : 1 ≤ m)
    (M : (Fin d → Fin m) → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ j ∈ activeIdx K x0 L m, (M j).PosDef) :
    let h := fun y ↦ (P.rnDeriv volume y).toReal
    let D_m := fun ξ ↦ ∑ j ∈ activeIdx K x0 L m,
      (boxCell x0 L m j).indicator (fun _ ↦ (M j).det ^ (r / (2 * (d : ℝ)))) ξ
    (L / (m : ℝ)) ^ r * (∑ j ∈ activeIdx K x0 L m,
        (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
          (M j).det ^ (r / (2 * ((d : ℝ) + r)))) ^ (((d : ℝ) + r) / (d : ℝ)) =
      (∫ ξ in boxClosed x0 L,
        (D_m ξ * cubeAverage h x0 L m ξ) ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / (d : ℝ)) := by
  classical
  intro h D_m
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let s : ℝ := L / m
  have hs : 0 < s := div_pos hL hm_pos
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  have hp_pos : 0 < p := by positivity
  have hh_nn : ∀ y, 0 ≤ h y := fun _ ↦ ENNReal.toReal_nonneg
  have hcell_int : ∀ j : Fin d → Fin m, ∫ y in boxCell x0 L m j, h y = P.real (boxCell x0 L m j) :=
    fun j ↦ by
      have hae : (fun y ↦ ENNReal.ofReal (h y)) =ᵐ[volume] P.rnDeriv volume :=
        (Measure.rnDeriv_lt_top P volume).mono fun y hy ↦ ENNReal.ofReal_toReal hy.ne
      have hlint : ∫⁻ y in boxCell x0 L m j, ENNReal.ofReal (h y) ∂volume =
          P (boxCell x0 L m j) := by
        rw [lintegral_congr_ae (ae_restrict_of_ae hae),
          ← withDensity_apply _ (measurableSet_boxCell x0 L m j),
          Measure.withDensity_rnDeriv_eq P volume hPac]
      have hint_j : IntegrableOn h (boxCell x0 L m j) volume :=
        ⟨(Measure.measurable_rnDeriv P volume).ennreal_toReal.aestronglyMeasurable,
          hasFiniteIntegral_iff_eNorm.mpr (by
            simp_rw [fun y ↦ show ‖h y‖ₑ = ENNReal.ofReal (h y) by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn y)]]
            exact hlint ▸ measure_lt_top P _)⟩
      have hof := ofReal_integral_eq_lintegral_ofReal hint_j (Eventually.of_forall hh_nn)
      rw [hlint] at hof
      rw [measureReal_def, ← hof, ENNReal.toReal_ofReal (integral_nonneg hh_nn)]
  have hbox_eq : ∫ ξ in boxClosed x0 L, (D_m ξ * cubeAverage h x0 L m ξ) ^ p =
      ∫ ξ in box x0 L, (D_m ξ * cubeAverage h x0 L m ξ) ^ p :=
    setIntegral_congr_set (box_ae_eq_boxClosed x0 L).symm
  have hf_int_on : IntegrableOn (fun ξ ↦ (D_m ξ * cubeAverage h x0 L m ξ) ^ p) (box x0 L)
      volume := by
    have hmeas_Dm : Measurable D_m := Finset.measurable_sum _ fun j _ ↦
      measurable_const.indicator (measurableSet_boxCell x0 L m j)
    let B_D := ∑ j ∈ activeIdx K x0 L m, |(M j).det ^ (r / (2 * (d : ℝ)))|
    let B_h := ∑ j : Fin d → Fin m, |(s ^ d)⁻¹ * ∫ y in boxCell x0 L m j, h y|
    have hB : ∀ ξ, |(D_m ξ * cubeAverage h x0 L m ξ) ^ p| ≤ (B_D * B_h) ^ p := fun ξ ↦ by
      have hD_nn : 0 ≤ D_m ξ := Finset.sum_nonneg fun j hj ↦ Set.indicator_nonneg
        (fun _ _ ↦ Real.rpow_nonneg (hM j hj).det_pos.le _) ξ
      have hh_avg_nn := cubeAverage_nonneg hh_nn x0 L m ξ
      have hD_le : D_m ξ ≤ B_D := Finset.sum_le_sum fun j _ ↦ by
        by_cases hξ : ξ ∈ boxCell x0 L m j
        · simp only [Set.indicator_of_mem hξ]; exact le_abs_self _
        · simp only [Set.indicator_of_notMem hξ]; exact abs_nonneg _
      have hh_le : cubeAverage h x0 L m ξ ≤ B_h := by
        rw [cubeAverage_def]; refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hξ : ξ ∈ boxCell x0 L m j
        · simp only [Set.indicator_of_mem hξ]; exact le_abs_self _
        · simp only [Set.indicator_of_notMem hξ]; exact abs_nonneg _
      rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hD_nn hh_avg_nn) p)]
      exact Real.rpow_le_rpow (mul_nonneg hD_nn hh_avg_nn)
        (mul_le_mul hD_le hh_le hh_avg_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hp_pos.le
    have hfin : volume (box x0 L) < ⊤ := by
      rw [volume_box x0 hL.le]; exact ENNReal.ofReal_lt_top
    exact IntegrableOn.of_bound hfin
      ((hmeas_Dm.mul (measurable_cubeAverage h x0 L m)).pow_const p).aestronglyMeasurable
      ((B_D * B_h) ^ p) (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hB ξ)
  have hpart : box x0 L = ⋃ j ∈ (Finset.univ : Finset (Fin d → Fin m)), boxCell x0 L m j := by
    simp [← iUnion_boxCell_eq x0 hL hm]
  have hsum_cells : ∫ ξ in box x0 L, (D_m ξ * cubeAverage h x0 L m ξ) ^ p =
      (s ^ d) ^ (1 - p) * ∑ j ∈ activeIdx K x0 L m,
        (P.real (boxCell x0 L m j)) ^ p * (M j).det ^ (r / (2 * ((d : ℝ) + r))) := by
    conv_lhs => rw [hpart]
    rw [integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_boxCell x0 L m j)
      (fun j₁ _ j₂ _ hne ↦ pairwiseDisjoint_boxCell x0 L m (Set.mem_univ j₁) (Set.mem_univ j₂) hne)
      (fun j _ ↦ hf_int_on.mono_set (boxCell_subset_box x0 hL.le hm j))]
    have hterm : ∀ j : Fin d → Fin m, ∫ ξ in boxCell x0 L m j,
        (D_m ξ * cubeAverage h x0 L m ξ) ^ p =
        if j ∈ activeIdx K x0 L m then
          (s ^ d) ^ (1 - p) * ((P.real (boxCell x0 L m j)) ^ p *
            (M j).det ^ (r / (2 * ((d : ℝ) + r))))
        else 0 := fun j ↦ by
      have hdisj : ∀ j' : Fin d → Fin m, j' ≠ j → ∀ ξ ∈ boxCell x0 L m j,
          ξ ∉ boxCell x0 L m j' := fun j' hj' ξ hξ ↦ Set.disjoint_left.mp
        (pairwiseDisjoint_boxCell x0 L m (Set.mem_univ j) (Set.mem_univ j') hj'.symm) hξ
      have hcube_j : ∀ ξ ∈ boxCell x0 L m j,
          cubeAverage h x0 L m ξ = (s ^ d)⁻¹ * P.real (boxCell x0 L m j) := fun ξ hξ ↦ by
        rw [cubeAverage_def, Finset.sum_eq_single j
          (fun j' _ hj' ↦ by simp [hdisj j' hj' ξ hξ])
          (fun h0 ↦ absurd (Finset.mem_univ j) h0), Set.indicator_of_mem hξ, hcell_int j]
      split_ifs with hj
      · have hDm_j : ∀ ξ ∈ boxCell x0 L m j, D_m ξ = (M j).det ^ (r / (2 * (d : ℝ))) :=
          fun ξ hξ ↦ by
            dsimp only [D_m]
            rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hdisj j' hj' ξ hξ])
              (fun h0 ↦ absurd hj h0), Set.indicator_of_mem hξ]
        have hcongr : ∫ ξ in boxCell x0 L m j, (D_m ξ * cubeAverage h x0 L m ξ) ^ p =
            ∫ _ξ in boxCell x0 L m j,
              ((M j).det ^ (r / (2 * (d : ℝ))) * ((s ^ d)⁻¹ * P.real (boxCell x0 L m j))) ^ p :=
          setIntegral_congr_fun (measurableSet_boxCell x0 L m j) fun ξ hξ ↦ by
            simp only [hDm_j ξ hξ, hcube_j ξ hξ]
        rw [hcongr, setIntegral_const, Measure.real, volume_boxCell x0 hL.le m j,
          ENNReal.toReal_ofReal (pow_nonneg hs.le d), smul_eq_mul]
        have hdet_pos := (hM j hj).det_pos
        rw [Real.mul_rpow (Real.rpow_nonneg hdet_pos.le _) (by positivity),
          Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hs.le d)) measureReal_nonneg,
          ← Real.rpow_mul hdet_pos.le,
          show (r / (2 * (d : ℝ))) * p = r / (2 * ((d : ℝ) + r)) by
            dsimp only [p]; field_simp [hd_pos.ne', (add_pos hd_pos hr).ne'],
          Real.inv_rpow (pow_nonneg hs.le d), ← Real.rpow_neg (pow_nonneg hs.le d)]
        have hs_exp : s ^ d * (s ^ d) ^ (-p) = (s ^ d) ^ (1 - p) := by
          rw [sub_eq_add_neg, Real.rpow_add (pow_pos hs d), Real.rpow_one]
        calc s ^ d * ((M j).det ^ (r / (2 * ((d : ℝ) + r))) *
              ((s ^ d) ^ (-p) * P.real (boxCell x0 L m j) ^ p))
          _ = (s ^ d * (s ^ d) ^ (-p)) *
              (P.real (boxCell x0 L m j) ^ p * (M j).det ^ (r / (2 * ((d : ℝ) + r)))) := by ring
          _ = _ := by rw [hs_exp]
      · have hP0 : P.real (boxCell x0 L m j) = 0 := by
          have hj_npos : j ∉ posIdx P x0 L m := fun hp ↦ hj (posIdx_subset_activeIdx hPK x0 L m hp)
          rw [mem_posIdx_iff, not_lt, nonpos_iff_eq_zero] at hj_npos
          simp [measureReal_def, hj_npos]
        have hz : ∫ ξ in boxCell x0 L m j, (D_m ξ * cubeAverage h x0 L m ξ) ^ p =
            ∫ _ξ in boxCell x0 L m j, (0 : ℝ) :=
          setIntegral_congr_fun (measurableSet_boxCell x0 L m j) fun ξ hξ ↦ by
            simp [hcube_j ξ hξ, hP0, Real.zero_rpow hp_pos.ne']
        exact hz.trans (by simp)
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  rw [hbox_eq, hsum_cells, Real.mul_rpow (by positivity)
    (Finset.sum_nonneg fun j hj ↦ mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_nonneg (hM j hj).det_pos.le _))]
  congr 1
  rw [← Real.rpow_natCast s d, ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le]
  congr 1
  dsimp only [p]
  field_simp [hd_pos.ne', (add_pos hd_pos hr).ne']
  ring

private lemma tendsto_matrixField_proxy_zador_rhs {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U K K_env : Set (EuclideanSpace ℝ (Fin d))} {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U) (hKenv_box : K_env ⊆ boxClosed x0 L)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (hK_Kenv : K ⊆ K_env) (hL : 0 < L) {m₁ : ℕ} (hm₁ : 1 ≤ m₁)
    (hsub : ∀ {m : ℕ}, m₁ ≤ m → ∀ j ∈ activeIdx K x0 L m,
      boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env)
    (sgn : ℝ)
    (hS_pos : ∀ {m : ℕ}, m₁ ≤ m → ∀ j ∈ activeIdx K x0 L m,
      (S (cellCenter x0 L m j) +
        (sgn * matrixFieldModulus S K_env (Real.sqrt d * (L / m))) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef) :
    Tendsto (fun m : ℕ ↦ hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (L / (m : ℝ)) ^ r * (∑ j ∈ activeIdx K x0 L m,
          (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
            (S (cellCenter x0 L m j) +
              (sgn * matrixFieldModulus S K_env (Real.sqrt d * (L / m))) •
                (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (r / (2 * ((d : ℝ) + r)))) ^
          (((d : ℝ) + r) / (d : ℝ)))
      atTop (𝓝 (realMatrixFieldZadorConst S P r)) := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (P.rnDeriv volume y).toReal
  have hh_nn : ∀ y, 0 ≤ h y := fun _ ↦ ENNReal.toReal_nonneg
  have hh_meas : Measurable h := (Measure.measurable_rnDeriv P volume).ennreal_toReal
  have hh_int : Integrable h volume :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv P volume).aemeasurable
      (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top P Set.univ)).ne
  let D₀ : EuclideanSpace ℝ (Fin d) → ℝ :=
    K_env.indicator fun y ↦ (S y).det ^ (r / (2 * (d : ℝ)))
  have hD₀_cont : ContinuousOn (fun y ↦ (S y).det ^ (r / (2 * (d : ℝ)))) K_env :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn
      (Continuous.matrix_det continuous_id |>.comp_continuousOn (hS_cont.mono hKenv_sub))
  have hD₀_meas : Measurable D₀ :=
    measurable_indicator_of_continuousOn_isClosed hKenv_comp.isClosed hD₀_cont
  have hD₀_nn : ∀ ξ, 0 ≤ D₀ ξ := fun ξ ↦ Set.indicator_nonneg
    (fun y hy ↦ Real.rpow_nonneg (hPos y (hKenv_sub hy)).det_pos.le _) ξ
  obtain ⟨C_D, _, hD₀_le⟩ : ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ ξ, D₀ ξ ≤ C_D := by
    by_cases hne : K_env.Nonempty
    · obtain ⟨y₀, hy₀, hmax⟩ := hKenv_comp.exists_isMaxOn hne hD₀_cont
      refine ⟨(S y₀).det ^ (r / (2 * (d : ℝ))),
        Real.rpow_nonneg (hPos y₀ (hKenv_sub hy₀)).det_pos.le _, fun ξ ↦ ?_⟩
      by_cases hξ : ξ ∈ K_env
      · simp only [D₀, Set.indicator_of_mem hξ]; exact hmax hξ
      · simp only [D₀, Set.indicator_of_notMem hξ]
        exact Real.rpow_nonneg (hPos y₀ (hKenv_sub hy₀)).det_pos.le _
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun ξ ↦ by simp [D₀, hne]⟩
  let M_fn (m : ℕ) (j : Fin d → Fin m) : Matrix (Fin d) (Fin d) ℝ :=
    S (cellCenter x0 L m j) +
      (sgn * matrixFieldModulus S K_env (Real.sqrt d * (L / m))) • (1 : Matrix (Fin d) (Fin d) ℝ)
  let D_m (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ j ∈ activeIdx K x0 L m,
      (boxCell x0 L m j).indicator (fun _ ↦ (M_fn m j).det ^ (r / (2 * (d : ℝ)))) ξ
  have hunif : ∀ ε > 0, ∃ M_u ≥ m₁, ∀ {m : ℕ}, M_u ≤ m → ∀ j ∈ activeIdx K x0 L m,
      ∀ ξ ∈ boxCell x0 L m j, |(M_fn m j).det ^ (r / (2 * (d : ℝ))) - D₀ ξ| ≤ ε := by
    let fromMat : Matrix (Fin d) (Fin d) ℝ → (Fin d × Fin d → ℝ) := fun A q ↦ A q.1 q.2
    let toMat : (Fin d × Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun g i k ↦ g (i, k)
    have hfrom_cont : Continuous fromMat :=
      continuous_pi fun q ↦ (continuous_apply q.2).comp (continuous_apply q.1)
    have hto_cont : Continuous toMat :=
      continuous_pi fun i ↦ continuous_pi fun k ↦ continuous_apply (i, k)
    have hS_flat_cont : ContinuousOn (fun y ↦ fromMat (S y)) K_env :=
      hfrom_cont.comp_continuousOn (hS_cont.mono hKenv_sub)
    obtain ⟨R_H, _, hS_bd⟩ : ∃ R_H : ℝ, 0 < R_H ∧
        ∀ y ∈ K_env, ‖fromMat (S y)‖ ≤ R_H := by
      by_cases hne : K_env.Nonempty
      · obtain ⟨y₀, _, hmax⟩ := hKenv_comp.exists_isMaxOn hne hS_flat_cont.norm
        exact ⟨max ‖fromMat (S y₀)‖ 1, by positivity,
          fun y hy ↦ (hmax hy).trans (le_max_left _ _)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun _ hy ↦ absurd (hne ▸ hy) (Set.notMem_empty _)⟩
    let B_mat := Metric.closedBall (0 : Fin d × Fin d → ℝ) (R_H + 1)
    have hdet_uc : UniformContinuousOn
        (fun g : Fin d × Fin d → ℝ ↦ (max 0 (toMat g).det) ^ (r / (2 * (d : ℝ)))) B_mat :=
      (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
        (((continuous_const.max (Continuous.matrix_det hto_cont)).rpow_const
          fun _ ↦ Or.inr (by positivity)).continuousOn)
    have hS_uc := hKenv_comp.uniformContinuousOn_of_continuous hS_flat_cont
    have hmod0 := tendsto_matrixFieldModulus_zero hS_cont hKenv_comp hKenv_sub L
    intro ε hε
    obtain ⟨η₁, hη₁, hdet_η₁⟩ := Metric.uniformContinuousOn_iff.mp hdet_uc ε hε
    obtain ⟨η₂, hη₂, hS_η₂⟩ := Metric.uniformContinuousOn_iff.mp hS_uc (η₁ / 2) (half_pos hη₁)
    obtain ⟨m₂, hm₂_gt⟩ := exists_nat_gt (Real.sqrt d * L / η₂)
    obtain ⟨m₃, hm₃_mod⟩ := eventually_atTop.mp (hmod0.eventually (Iio_mem_nhds
      (div_pos (lt_min (half_pos hη₁) zero_lt_one) (by positivity : 0 < |sgn| + 1))))
    refine ⟨max (max m₁ m₂) m₃, (le_max_left m₁ m₂).trans (le_max_left _ m₃),
      fun {m} hm j hj ξ hξ ↦ ?_⟩
    have hm_m₁ : m₁ ≤ m := ((le_max_left m₁ m₂).trans (le_max_left _ m₃)).trans hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm₁.trans hm_m₁
    have hdiam_lt : Real.sqrt d * (L / m) < η₂ := by
      have hgt : Real.sqrt d * L / η₂ < m := hm₂_gt.trans_le
        (Nat.cast_le.mpr (((le_max_right m₁ m₂).trans (le_max_left _ m₃)).trans hm))
      rw [show Real.sqrt d * (L / m) = Real.sqrt d * L / m by ring, div_lt_iff₀ hm_pos]
      exact ((div_mul_cancel₀ _ hη₂.ne').symm.trans_lt (mul_lt_mul_of_pos_right hgt hη₂)).trans_eq
        (mul_comm _ _)
    let c_sh := sgn * matrixFieldModulus S K_env (Real.sqrt d * (L / m))
    have hc_sh_lt : |c_sh| < min (η₁ / 2) 1 := by
      dsimp only [c_sh]
      rw [abs_mul, abs_of_nonneg (matrixFieldModulus_nonneg _ _ _)]
      refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (by positivity : 0 < |sgn| + 1)).mp
        (hm₃_mod m ((le_max_right _ m₃).trans hm)))
      exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (by linarith)
        (matrixFieldModulus_nonneg _ _ _))
    have hshift_norm : ‖fromMat (c_sh • (1 : Matrix (Fin d) (Fin d) ℝ))‖ ≤ |c_sh| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg c_sh)).mpr fun q ↦ by
        dsimp only [fromMat, Matrix.smul_apply, smul_eq_mul]
        by_cases hq : q.1 = q.2 <;> simp [Matrix.one_apply, hq]
    have hfrom_add : ∀ A B : Matrix (Fin d) (Fin d) ℝ, fromMat (A + B) = fromMat A + fromMat B :=
      fun _ _ ↦ rfl
    have hbox_sub := hsub hm_m₁ j hj
    have hξ_box : ξ ∈ boxClosed (cellCorner x0 L m j) (L / m) :=
      box_subset_boxClosed _ _ (boxCell_eq_box x0 L m j ▸ hξ)
    have hc_box := cellCenter_mem_boxClosed x0 hL.le (hm₁.trans hm_m₁) j
    have hξ_Kenv : ξ ∈ K_env := hbox_sub hξ_box; have hc_Kenv := hbox_sub hc_box
    have hS_diff : dist (fromMat (S (cellCenter x0 L m j))) (fromMat (S ξ)) < η₁ / 2 :=
      hS_η₂ _ hc_Kenv _ hξ_Kenv (by
        rw [dist_eq_norm]; exact (norm_sub_le_sqrt_mul_of_mem_boxClosed
          (div_nonneg hL.le hm_pos.le) hc_box hξ_box).trans_lt hdiam_lt)
    have hM_dist : dist (fromMat (M_fn m j)) (fromMat (S ξ)) < η₁ := by
      rw [dist_eq_norm] at hS_diff ⊢
      calc ‖fromMat (M_fn m j) - fromMat (S ξ)‖
        _ = ‖(fromMat (S (cellCenter x0 L m j)) - fromMat (S ξ)) +
            fromMat (c_sh • (1 : Matrix (Fin d) (Fin d) ℝ))‖ := by
          dsimp only [M_fn, c_sh]; rw [hfrom_add]; congr 1; abel
        _ ≤ ‖fromMat (S (cellCenter x0 L m j)) - fromMat (S ξ)‖ +
            ‖fromMat (c_sh • (1 : Matrix (Fin d) (Fin d) ℝ))‖ := norm_add_le _ _
        _ < η₁ / 2 + η₁ / 2 := add_lt_add hS_diff
            (hshift_norm.trans_lt (hc_sh_lt.trans_le (min_le_left _ _)))
        _ = η₁ := add_halves η₁
    have hM_B : fromMat (M_fn m j) ∈ B_mat := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [M_fn]; rw [hfrom_add]
      exact (norm_add_le _ _).trans (add_le_add (hS_bd _ hc_Kenv)
        (hshift_norm.trans (hc_sh_lt.le.trans (min_le_right _ _))))
    have hS_B : fromMat (S ξ) ∈ B_mat := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hS_bd _ hξ_Kenv).trans (by linarith)
    have hd_diff := hdet_η₁ _ hM_B _ hS_B hM_dist
    have hto_M : toMat (fromMat (M_fn m j)) = M_fn m j := rfl
    have hto_S : toMat (fromMat (S ξ)) = S ξ := rfl
    rw [Real.dist_eq, hto_M, hto_S, max_eq_right (hS_pos hm_m₁ j hj).det_pos.le,
      max_eq_right (hPos ξ (hKenv_sub hξ_Kenv)).det_pos.le] at hd_diff
    simpa only [D₀, Set.indicator_of_mem hξ_Kenv] using hd_diff.le
  let f (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
    if m₁ ≤ m then D_m m ξ * cubeAverage h x0 L m ξ else 0
  have hf_nn : ∀ m ξ, 0 ≤ f m ξ := fun m ξ ↦ by
    by_cases hm : m₁ ≤ m
    · simp only [f, hm, ↓reduceIte]
      exact mul_nonneg (Finset.sum_nonneg fun j hj ↦ Set.indicator_nonneg
        (fun _ _ ↦ Real.rpow_nonneg (hS_pos hm j hj).det_pos.le _) ξ)
        (cubeAverage_nonneg hh_nn x0 L m ξ)
    · simp [f, hm]
  have hf₀_int : IntegrableOn (fun ξ ↦ D₀ ξ * h ξ) (boxClosed x0 L) volume :=
    ((hh_int.const_mul C_D).mono' (hD₀_meas.mul hh_meas).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg (hD₀_nn ξ) (hh_nn ξ))]
        exact mul_le_mul_of_nonneg_right (hD₀_le ξ) (hh_nn ξ))).integrableOn
  have hf_int : ∀ m : ℕ, m₁ ≤ m → IntegrableOn (f m) (boxClosed x0 L) volume := fun m hm ↦ by
    have hDm_meas : Measurable (D_m m) := Finset.measurable_sum _ fun j _ ↦
      measurable_const.indicator (measurableSet_boxCell x0 L m j)
    let B_D := ∑ j ∈ activeIdx K x0 L m, |(M_fn m j).det ^ (r / (2 * (d : ℝ)))|
    have hDm_int : IntegrableOn (fun ξ ↦ D_m m ξ * cubeAverage h x0 L m ξ) (boxClosed x0 L)
        volume := (((integrable_cubeAverage h x0 L m).const_mul B_D).mono'
          (hDm_meas.mul (measurable_cubeAverage h x0 L m)).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ by
            have hDm_nn : 0 ≤ D_m m ξ := Finset.sum_nonneg fun j hj ↦ Set.indicator_nonneg
              (fun _ _ ↦ Real.rpow_nonneg (hS_pos hm j hj).det_pos.le _) ξ
            have havg_nn := cubeAverage_nonneg hh_nn x0 L m ξ
            rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg hDm_nn havg_nn)]
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) havg_nn
            by_cases hξ : ξ ∈ boxCell x0 L m j
            · simp only [Set.indicator_of_mem hξ]; exact le_abs_self _
            · simp only [Set.indicator_of_notMem hξ]; exact abs_nonneg _)).integrableOn
    simpa [f, hm] using hDm_int
  have hl1 : Tendsto (fun m : ℕ ↦ ∫ ξ in boxClosed x0 L, |f m ξ - D₀ ξ * h ξ|) atTop (𝓝 0) := by
    let I_h : ℝ := (∫ ξ, h ξ) + 1
    have hIh_pos : 0 < I_h := add_pos_of_nonneg_of_pos (integral_nonneg hh_nn) zero_lt_one
    have havg_tend := tendsto_integral_abs_sub_cubeAverage x0 hL hh_int.integrableOn
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M_u, hMu_m₁, hMu⟩ := hunif (ε / (3 * I_h)) (by positivity)
    obtain ⟨M_a, hMa⟩ := eventually_atTop.mp (havg_tend.eventually (Iio_mem_nhds
      (div_pos (show (0 : ℝ) < ε / 3 by positivity) (by positivity : 0 < C_D + 1))))
    refine ⟨max M_u M_a, fun m hm ↦ ?_⟩
    have hm_m₁ : m₁ ≤ m := hMu_m₁.trans ((le_max_left _ _).trans hm)
    have hm1 : 1 ≤ m := hm₁.trans hm_m₁
    have hpt_le : ∀ ξ ∈ boxClosed x0 L, |f m ξ - D₀ ξ * h ξ| ≤
        (ε / (3 * I_h)) * cubeAverage h x0 L m ξ + C_D * |cubeAverage h x0 L m ξ - h ξ| :=
      fun ξ _ ↦ by
        simp only [f, hm_m₁, ↓reduceIte]
        have htri : |D_m m ξ * cubeAverage h x0 L m ξ - D₀ ξ * h ξ| ≤
            |(D_m m ξ - D₀ ξ) * cubeAverage h x0 L m ξ| +
              |D₀ ξ * (cubeAverage h x0 L m ξ - h ξ)| := by
          rw [show D_m m ξ * cubeAverage h x0 L m ξ - D₀ ξ * h ξ =
              (D_m m ξ - D₀ ξ) * cubeAverage h x0 L m ξ +
                D₀ ξ * (cubeAverage h x0 L m ξ - h ξ) by ring]
          exact abs_add_le _ _
        refine htri.trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (cubeAverage_nonneg hh_nn x0 L m ξ)]
          by_cases hξ_box : ξ ∈ box x0 L
          · obtain ⟨j, hj_cell⟩ := Set.mem_iUnion.mp (iUnion_boxCell_eq x0 hL hm1 ▸ hξ_box)
            by_cases hj_act : j ∈ activeIdx K x0 L m
            · have hDm_eq : D_m m ξ = (M_fn m j).det ^ (r / (2 * (d : ℝ))) := by
                dsimp only [D_m]
                rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Set.disjoint_left.mp
                    (pairwiseDisjoint_boxCell x0 L m (Set.mem_univ j) (Set.mem_univ j') hj'.symm)
                      hj_cell]) (fun h0 ↦ absurd hj_act h0), Set.indicator_of_mem hj_cell]
              rw [hDm_eq]
              exact mul_le_mul_of_nonneg_right
                (hMu ((le_max_left _ _).trans hm) j hj_act ξ hj_cell)
                (cubeAverage_nonneg hh_nn x0 L m ξ)
            · have hP0 : P (boxCell x0 L m j) = 0 := by
                by_contra hne0
                exact hj_act (posIdx_subset_activeIdx hPK x0 L m
                  (mem_posIdx_iff.mpr (pos_iff_ne_zero.mpr hne0)))
              have hint0 : ∫ y in boxCell x0 L m j, h y = 0 := by
                have hae : (fun y ↦ ENNReal.ofReal (h y)) =ᵐ[volume] P.rnDeriv volume :=
                  (Measure.rnDeriv_lt_top P volume).mono fun y hy ↦ ENNReal.ofReal_toReal hy.ne
                have hlint : ∫⁻ y in boxCell x0 L m j, ENNReal.ofReal (h y) ∂volume = 0 := by
                  rw [lintegral_congr_ae (ae_restrict_of_ae hae),
                    ← withDensity_apply _ (measurableSet_boxCell x0 L m j),
                    Measure.withDensity_rnDeriv_eq P volume hPac, hP0]
                have hof := ofReal_integral_eq_lintegral_ofReal
                  (hh_int.integrableOn.mono_set (boxCell_subset_boxClosed x0 hL.le hm1 j))
                  (Eventually.of_forall hh_nn)
                rw [hlint] at hof
                exact le_antisymm (ENNReal.ofReal_eq_zero.mp hof) (integral_nonneg hh_nn)
              rw [cubeAverage_eq_of_mem_boxCell h x0 L m hj_cell, hint0, mul_zero, mul_zero,
                mul_zero]
          · rw [cubeAverage_eq_zero_of_notMem_box h x0 hL hm1 hξ_box, mul_zero, mul_zero]
        · rw [abs_mul, abs_of_nonneg (hD₀_nn ξ)]
          exact mul_le_mul_of_nonneg_right (hD₀_le ξ) (abs_nonneg _)
    have hint_diff : IntegrableOn (fun ξ ↦ |f m ξ - D₀ ξ * h ξ|) (boxClosed x0 L) volume :=
      ((hf_int m hm_m₁).sub hf₀_int).abs
    have hint_rhs : IntegrableOn (fun ξ ↦ (ε / (3 * I_h)) * cubeAverage h x0 L m ξ +
        C_D * |cubeAverage h x0 L m ξ - h ξ|) (boxClosed x0 L) volume :=
      (((integrable_cubeAverage h x0 L m).const_mul _).add
        (((integrable_cubeAverage h x0 L m).sub hh_int).abs.const_mul C_D)).integrableOn
    have havg_int_le : ∫ ξ in boxClosed x0 L, cubeAverage h x0 L m ξ ≤ I_h :=
      (setIntegral_le_integral (integrable_cubeAverage h x0 L m)
        (Eventually.of_forall (cubeAverage_nonneg hh_nn x0 L m))).trans
        ((integral_cubeAverage_eq x0 hL hm1 hh_int.integrableOn).trans_le
          ((setIntegral_le_integral hh_int (Eventually.of_forall hh_nn)).trans
            (by dsimp [I_h]; linarith)))
    have hlt_a := (lt_div_iff₀ (by positivity : 0 < C_D + 1)).mp
      (hMa m ((le_max_right _ _).trans hm))
    have hCD_lt : C_D * (∫ ξ in boxClosed x0 L, |cubeAverage h x0 L m ξ - h ξ|) < ε / 3 :=
      (mul_le_mul_of_nonneg_right (by linarith : C_D ≤ C_D + 1)
        (setIntegral_nonneg (measurableSet_boxClosed x0 L) fun _ _ ↦ abs_nonneg _)).trans_lt
        ((mul_comm _ _).trans_lt hlt_a)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg (measurableSet_boxClosed x0 L) fun _ _ ↦ abs_nonneg _)]
    calc ∫ ξ in boxClosed x0 L, |f m ξ - D₀ ξ * h ξ|
      _ ≤ ∫ ξ in boxClosed x0 L, ((ε / (3 * I_h)) * cubeAverage h x0 L m ξ +
            C_D * |cubeAverage h x0 L m ξ - h ξ|) :=
          setIntegral_mono_on hint_diff hint_rhs (measurableSet_boxClosed x0 L) hpt_le
      _ = (ε / (3 * I_h)) * (∫ ξ in boxClosed x0 L, cubeAverage h x0 L m ξ) +
            C_D * (∫ ξ in boxClosed x0 L, |cubeAverage h x0 L m ξ - h ξ|) := by
          have h1 : IntegrableOn (fun ξ ↦ (ε / (3 * I_h)) * cubeAverage h x0 L m ξ)
              (boxClosed x0 L) volume :=
            ((integrable_cubeAverage h x0 L m).const_mul _).integrableOn
          have h2 : IntegrableOn (fun ξ ↦ C_D * |cubeAverage h x0 L m ξ - h ξ|)
              (boxClosed x0 L) volume :=
            (((integrable_cubeAverage h x0 L m).sub hh_int).abs.const_mul C_D).integrableOn
          rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
      _ ≤ (ε / (3 * I_h)) * I_h + C_D * (∫ ξ in boxClosed x0 L, |cubeAverage h x0 L m ξ - h ξ|) :=
          add_le_add_left (mul_le_mul_of_nonneg_left havg_int_le (by positivity)) _
      _ < ε / 3 + ε / 3 := by
          rw [show (ε / (3 * I_h)) * I_h = ε / 3 by field_simp [hIh_pos.ne']]
          exact add_lt_add_right hCD_lt _
      _ < ε := by linarith
  have : IsFiniteMeasure (volume.restrict (boxClosed x0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_boxClosed x0 hL.le]; exact ENNReal.ofReal_lt_top⟩
  have hp_tend := tendsto_integral_rpow_of_tendsto_l1 (μ := volume.restrict (boxClosed x0 L))
    hp0 hp1 hf_nn (fun ξ ↦ mul_nonneg (hD₀_nn ξ) (hh_nn ξ)) hf₀_int
    ((eventually_ge_atTop m₁).mono hf_int) hl1
  have hint_eq : ∫ ξ in boxClosed x0 L, (D₀ ξ * h ξ) ^ p =
      ∫ ξ, ((S ξ).det ^ (r / (2 * (d : ℝ))) * h ξ) ^ p := by
    have hPKenv : P K_envᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hK_Kenv) hPK
    have hlint0 : ∫⁻ ξ in K_envᶜ, P.rnDeriv volume ξ ∂volume = 0 := by
      rw [← withDensity_apply _ hKenv_comp.isClosed.isOpen_compl.measurableSet,
        Measure.withDensity_rnDeriv_eq P volume hPac, hPKenv]
    have hae0 : ∀ᵐ ξ ∂volume, ξ ∉ K_env → P.rnDeriv volume ξ = 0 :=
      (ae_restrict_iff' hKenv_comp.isClosed.isOpen_compl.measurableSet).mp
        ((lintegral_eq_zero_iff (Measure.measurable_rnDeriv P volume)).mp hlint0)
    rw [← integral_indicator (measurableSet_boxClosed x0 L)]
    refine integral_congr_ae (hae0.mono fun ξ hξ0 ↦ ?_)
    by_cases hξ : ξ ∈ K_env
    · simp [Set.indicator_of_mem (hKenv_box hξ), D₀, Set.indicator_of_mem hξ]
    · have hh0 : h ξ = 0 := by simp [h, hξ0 hξ]
      by_cases hbox : ξ ∈ boxClosed x0 L <;> simp [hbox, D₀, hξ, hh0, Real.zero_rpow hp0.ne']
  rw [hint_eq] at hp_tend
  let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
  have hq_tend : Tendsto (fun m : ℕ ↦
      hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
      (∫ ξ in boxClosed x0 L, (f m ξ) ^ p) ^ q) atTop (𝓝 (realMatrixFieldZadorConst S P r)) := by
    rw [realMatrixFieldZadorConst_def]
    exact (((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ q)).tendsto _).comp
      hp_tend).const_mul _
  refine hq_tend.congr' ((eventually_ge_atTop m₁).mono fun m hm ↦ ?_)
  dsimp only
  rw [mul_assoc (hypercubeConstant d _ r),
    proxy_zador_sum_eq_integral_mf hd hr hPac hPK x0 hL (hm₁.trans hm) (M_fn m) (hS_pos hm)]
  congr 2
  exact setIntegral_congr_fun (measurableSet_boxClosed x0 L) fun ξ _ ↦ by
    dsimp only [f, D_m, h, p]; simp [hm]

/-- **Step 6 (`thm:ZadorFields` for compactly supported `P ≪ volume`)**: under boundary/infinity
escape control on `U`, if `P` is an absolutely continuous probability measure with `P Kᶜ = 0` for a
compact `K ⊆ U`, then `n^(r/d) * realMatrixFieldOptQuantDistortion S P U r n →
realMatrixFieldZadorConst S P r`. -/
theorem tendsto_realMatrixFieldOptQuantDistortion_compact_ac {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U K : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (hesc : ∀ K_c : Set (EuclideanSpace ℝ (Fin d)), IsCompact K_c → K_c ⊆ U →
      ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ U ∧
        ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ K_c, ∀ x ∈ U \ K', c ≤ matrixFieldCost S ξ x)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hKcomp : IsCompact K) (hKU : K ⊆ U) (hPK : P Kᶜ = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P U r n)
      atTop (𝓝 (realMatrixFieldZadorConst S P r)) := by
  obtain ⟨R₀, hKR₀⟩ := hKcomp.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1; let x0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ -R)
  let L : ℝ := 2 * R
  have hL : 0 < L := by dsimp [L, R]; positivity
  have hKbox : K ⊆ boxClosed x0 L := fun x hx ↦ by
    rw [← symmBox_eq_boxClosed d R, mem_symmBox_iff]; intro i
    have hnorm : |x i| ≤ R := (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans
      ((mem_closedBall_zero_iff.mp (hKR₀ hx)).trans (le_max_left R₀ 1))
    exact abs_le.mp hnorm
  obtain ⟨ε₀, hε₀, hKeps, hKenv_comp, hKenv_sub⟩ :=
    exists_epsInterior_cover_of_isCompact hU hKcomp hKU x0 L
  let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
  have hK_Kenv : K ⊆ K_env := fun ξ hξ ↦
    ⟨hKbox hξ, subset_closure (epsInterior_anti (by linarith) (hKeps hξ))⟩
  have hPKenv : P K_envᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hK_Kenv) hPK
  have hKenv_ne : K_env.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hPKenv
  obtain ⟨m₀, hm₀, hm₀_sub⟩ := exists_activeIdx_subset_compact_epsInterior x0 hL hε₀ hKeps
  obtain ⟨c_Kenv, hc_Kenv, hKenv_ellip⟩ :=
    exists_uniform_ellipticity_on_compact hS_cont hPos hKenv_comp hKenv_sub
  obtain ⟨m₂, hm₂⟩ := ((tendsto_matrixFieldModulus_zero hS_cont hKenv_comp hKenv_sub L).eventually
    (Iic_mem_nhds (half_pos hc_Kenv))).exists_forall_of_atTop
  let m₁ := max m₀ m₂
  have hm₁ : 1 ≤ m₁ := hm₀.trans (le_max_left _ _)
  have hsub_m₁ : ∀ {m : ℕ}, m₁ ≤ m → ∀ j ∈ activeIdx K x0 L m,
      boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env := fun hm ↦
    hm₀_sub ((le_max_left m₀ m₂).trans hm)
  have hS_plus : ∀ {m : ℕ}, m₁ ≤ m → ∀ j ∈ activeIdx K x0 L m,
      (S (cellCenter x0 L m j) +
        (1 * matrixFieldModulus S K_env (Real.sqrt d * (L / m))) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := fun hm j hj ↦ by
    have hc := hKenv_sub (hsub_m₁ hm j hj (cellCenter_mem_boxClosed x0 hL.le (hm₁.trans hm) j))
    rw [one_mul]; exact posDef_matrix_add_smul (hPos _ hc) (matrixFieldModulus_nonneg _ _ _)
  have hS_minus : ∀ {m : ℕ}, m₁ ≤ m → ∀ j ∈ activeIdx K x0 L m,
      (S (cellCenter x0 L m j) +
        ((-1 : ℝ) * matrixFieldModulus S K_env (Real.sqrt d * (L / m))) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := fun hm j hj ↦ by
    have hcm := hsub_m₁ hm j hj (cellCenter_mem_boxClosed x0 hL.le (hm₁.trans hm) j)
    have hc := hKenv_sub hcm
    rw [neg_one_mul, neg_smul, ← sub_eq_add_neg]
    exact posDef_matrix_sub_smul (hPos _ hc) hc_Kenv (hKenv_ellip _ hcm)
      (hm₂ _ ((le_max_right m₀ m₂).trans hm))
  obtain ⟨C_pad, _, hstep5⟩ := step5_matrixField_proxy_asymptotic_comparison hd hr hS_cont hPos
    P hPac hPK x0 hL hKeps hε₀ hKbox
  let h := fun y ↦ (P.rnDeriv volume y).toReal
  have hh_int : Integrable h volume := integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv P volume).aemeasurable
    (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top P Set.univ)).ne
  have hl1_zero := tendsto_integral_abs_sub_cubeAverage x0 hL hh_int.integrableOn
  have hrhs_plus := tendsto_matrixField_proxy_zador_rhs hd hr hS_cont hPos hKenv_comp hKenv_sub
    Set.inter_subset_left hPac hPK hK_Kenv hL hm₁ hsub_m₁ 1 hS_plus
  have hrhs_minus := tendsto_matrixField_proxy_zador_rhs hd hr hS_cont hPos hKenv_comp hKenv_sub
    Set.inter_subset_left hPac hPK hK_Kenv hL hm₁ hsub_m₁ (-1) hS_minus
  let u := fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P U r n
  let Z := realMatrixFieldZadorConst S P r
  have h_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      Filter.limsup u atTop ≤ (1 - ε) ^ (-(r / (d : ℝ))) * Z ∧
      (1 - ε) ^ (r / (d : ℝ)) * Z ≤ Filter.liminf u atTop := fun {ε} hε0 hε1 ↦ by
    have h1ε_nn : 0 ≤ (1 - ε) ^ (-(r / (d : ℝ))) := Real.rpow_nonneg (by linarith) _
    have h1ε_nn' : 0 ≤ (1 - ε) ^ (r / (d : ℝ)) := Real.rpow_nonneg (by linarith) _
    have ht_up : Tendsto (fun m : ℕ ↦ (1 - ε) ^ (-(r / (d : ℝ))) *
        (hypercubeConstant d (normSeminorm ℝ _) r * (L / (m : ℝ)) ^ r *
          (∑ j ∈ activeIdx K x0 L m, (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
            (S (cellCenter x0 L m j) +
              (1 * matrixFieldModulus S K_env (Real.sqrt d * (L / m))) • 1).det ^
                (r / (2 * ((d : ℝ) + r)))) ^ (((d : ℝ) + r) / (d : ℝ))) +
        C_pad * ε ^ (-(r / (d : ℝ))) * ∫ ξ in boxClosed x0 L, |cubeAverage h x0 L m ξ - h ξ|)
        atTop (𝓝 ((1 - ε) ^ (-(r / (d : ℝ))) * Z)) := by
      simpa using (hrhs_plus.const_mul ((1 - ε) ^ (-(r / (d : ℝ))))).add
        (hl1_zero.const_mul (C_pad * ε ^ (-(r / (d : ℝ)))))
    have ht_lo : Tendsto (fun m : ℕ ↦ (1 - ε) ^ (r / (d : ℝ)) *
        ((hypercubeConstant d (normSeminorm ℝ _) r * (L / (m : ℝ)) ^ r *
          (∑ j ∈ activeIdx K x0 L m, (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
            (S (cellCenter x0 L m j) +
              ((-1 : ℝ) * matrixFieldModulus S K_env (Real.sqrt d * (L / m))) • 1).det ^
                (r / (2 * ((d : ℝ) + r)))) ^ (((d : ℝ) + r) / (d : ℝ))) -
        C_pad * ε ^ (-(r / (d : ℝ))) * ∫ ξ in boxClosed x0 L, |cubeAverage h x0 L m ξ - h ξ|))
        atTop (𝓝 ((1 - ε) ^ (r / (d : ℝ)) * Z)) := by
      simpa using (hrhs_minus.sub (hl1_zero.const_mul (C_pad * ε ^ (-(r / (d : ℝ)))))).const_mul
        ((1 - ε) ^ (r / (d : ℝ)))
    refine ⟨ge_of_tendsto ht_up ((eventually_ge_atTop m₁).mono fun m hm ↦ ?_),
      le_of_tendsto ht_lo ((eventually_ge_atTop m₁).mono fun m hm ↦ ?_)⟩
    · obtain ⟨h5_up, _⟩ := hstep5 (hm₁.trans hm) (hsub_m₁ hm) hε0 hε1
      have h1 := tendsto_limsup_proxy_matrixFieldOptQuantDistortion_le hd hr hS_cont hPos
        hKenv_comp hKenv_sub P hPac hPK x0 hL hKbox (hm₁.trans hm) (hsub_m₁ hm)
      exact h5_up.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (by simpa [one_mul] using h1) h1ε_nn) _)
    · obtain ⟨_, h5_lo⟩ := hstep5 (hm₁.trans hm) (hsub_m₁ hm) hε0 hε1
      have h2 := le_liminf_proxy_matrixFieldOptQuantDistortion hd hr hS_cont hPos hKenv_comp
        hKenv_sub (hesc K_env hKenv_comp hKenv_sub) P hPac hPK x0 hL hKbox (hm₁.trans hm)
        (hsub_m₁ hm) fun j hj ↦ by
          simpa [neg_one_mul, neg_smul, sub_eq_add_neg] using hS_minus hm j hj
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right
        (by simpa [neg_one_mul, neg_smul, sub_eq_add_neg] using h2) _) h1ε_nn').trans h5_lo
  have h1k : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0))
  have hlimsup : Filter.limsup u atTop ≤ Z :=
    ge_of_tendsto (by simpa using (h1k.rpow_const (Or.inl one_ne_zero)).mul_const Z :
      Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) ^ (-(r / (d : ℝ))) * Z) atTop (𝓝 Z))
      (Eventually.of_forall fun k ↦ (h_eps (ε := 1 / ((k : ℝ) + 2)) (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])).1)
  have hliminf : Z ≤ Filter.liminf u atTop :=
    le_of_tendsto (by simpa using (h1k.rpow_const (Or.inl one_ne_zero)).mul_const Z :
      Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) ^ (r / (d : ℝ)) * Z) atTop (𝓝 Z))
      (Eventually.of_forall fun k ↦ (h_eps (ε := 1 / ((k : ℝ) + 2)) (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])).2)
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup
    (isBoundedUnder_normalized_matrixFieldOptQuantDistortion hd hr hS_cont hPos
      x0 hL hε₀ hKenv_ne P hPKenv)
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realMatrixFieldOptQuantDistortion_nonneg _ _ _ _ _))⟩

end MatrixFieldStep6

/-! ### 3. Step 7: Convex Euclidean Comparison, Singular Decay, and Compact Support -/

section MatrixFieldStep7

variable {d : ℕ}

/-- **Convex-Subset Euclidean Upper Comparison**: if `V` is a nonempty convex set with
`P (closure V)ᶜ = 0` and `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x)‖ ≤ M` (`0 < M`) on `V`, then
`matrixFieldOptQuantDistortion S P V r n ≤ ENNReal.ofReal (M ^ (r / 2)) *
optQuantizationDistortion edist P Set.univ r n`. -/
theorem matrixFieldOptQuantDistortion_le_rpow_mul_edist_convex
    {V : Set (EuclideanSpace ℝ (Fin d))} (hVne : V.Nonempty) (hVconv : Convex ℝ V)
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ x ∈ V, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x)‖ ≤ M)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPV : P (closure V)ᶜ = 0)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    matrixFieldOptQuantDistortion S P V r n ≤
      ENNReal.ofReal (M ^ (r / 2)) * optQuantizationDistortion edist P Set.univ r n := by
  let c : ℝ≥0∞ := ENNReal.ofReal (M ^ (r / 2))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM_pos _)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMr_eq : c = ENNReal.ofReal (Real.sqrt M) ^ r := by
    dsimp only [c]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg M) hr.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hM_pos.le, one_div_mul_eq_div]
  rw [← optQuantizationDistortion_edist_convex_eq P hVne hVconv hPV hr n]
  change matrixFieldOptQuantDistortion S P V r n ≤ c * optQuantizationDistortion edist P V r n
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop),
    optQuantizationDistortion_def]
  refine le_iInf fun Γ ↦ le_iInf fun hΓV ↦ le_iInf fun hΓne ↦ le_iInf fun hc ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), mul_comm]
  refine (matrixFieldOptQuantDistortion_le_of_subset S P V r hΓV hΓne hc).trans ?_
  rw [matrixFieldQuantDistortion_def, quantizationDistortion_of_nonempty _ _ _ hΓne,
    quantizationDistortion_of_nonempty _ _ _ hΓne,
    ← lintegral_const_mul' _ _ hctop, hMr_eq]
  refine lintegral_mono fun ξ ↦ ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  refine ENNReal.rpow_le_rpow ?_ hr.le
  obtain ⟨a, ha, ha_min⟩ := Finset.exists_mem_eq_inf' hΓne fun a ↦ edist ξ a
  rw [ha_min]
  refine (Finset.inf'_le (fun b ↦ matrixFieldSqrtDist S ξ b) ha).trans ?_
  have hcost : matrixFieldCost S ξ a ≤ M * ‖ξ - a‖ ^ 2 := by
    rw [matrixFieldCost_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
        (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hM a (hΓV ha)) (norm_nonneg _))
          (norm_nonneg _)).trans_eq (by ring))))
  rw [matrixFieldSqrtDist_def, edist_dist, dist_eq_norm,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg M)]
  exact ENNReal.ofReal_le_ofReal
    ((Real.sqrt_le_sqrt hcost).trans_eq
      (by rw [Real.sqrt_mul hM_pos.le, Real.sqrt_sq (norm_nonneg _)]))

/-- **Step 7 Matrix-Field Singular Decay**: if `ν ⟂ₘ volume` and `ν Kᶜ = 0` for a compact `K ⊆ U`,
then `n^(r/d) * realMatrixFieldOptQuantDistortion S ν U r n → 0`. -/
theorem tendsto_realMatrixFieldOptQuantDistortion_compact_singular {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U K : Set (EuclideanSpace ℝ (Fin d))}
    (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hS_cont : ContinuousOn S U)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (hν_sing : ν ⟂ₘ volume)
    (hKcomp : IsCompact K) (hKU : K ⊆ U) (hνK : ν Kᶜ = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S ν U r n)
      atTop (𝓝 0) := by
  by_cases hK_ne : K.Nonempty
  · obtain ⟨R₀, hKR₀⟩ := hKcomp.isBounded.subset_closedBall 0
    let R : ℝ := max R₀ 1 + 1
    let x0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ -R)
    let L : ℝ := 2 * R
    obtain ⟨ε₀, _, hKeps, hKenv_comp, hKenv_sub⟩ :=
      exists_epsInterior_cover_of_isCompact hU hKcomp hKU x0 L
    let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
    have hK_Kenv : K ⊆ K_env := fun x hx ↦ ⟨by
      rw [← symmBox_eq_boxClosed d R, mem_symmBox_iff]; intro i
      have hnorm : |x i| ≤ max R₀ 1 := (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans
        ((mem_closedBall_zero_iff.mp (hKR₀ hx)).trans (le_max_left R₀ 1))
      rcases abs_le.mp hnorm with ⟨hlo, hhi⟩
      exact ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩,
      subset_closure (epsInterior_anti (by linarith) (hKeps hx))⟩
    have hKenv_conv : Convex ℝ K_env :=
      (convex_boxClosed x0 L).inter (convex_epsInterior hU hUconv ε₀).closure
    obtain ⟨y₀, _, hM_max⟩ := hKenv_comp.exists_isMaxOn (hK_ne.mono hK_Kenv)
      (continuous_norm.comp_continuousOn
        (continuous_toEuclideanCLM_matrix.comp_continuousOn (hS_cont.mono hKenv_sub)))
    let M : ℝ := max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S y₀)‖ 1
    have hM_pos : 0 < M := by positivity
    have hν_cl : ν (closure K_env)ᶜ = 0 := by
      rw [hKenv_comp.isClosed.closure_eq]
      exact measure_mono_null (Set.compl_subset_compl.mpr hK_Kenv) hνK
    have hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + 1) ∂ν < ⊤ := by
      have hK_ball : ∀ ξ ∈ K, ‖ξ‖ₑ ≤ ENNReal.ofReal R := fun ξ hξ ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((mem_closedBall_zero_iff.mp (hKR₀ hξ)).trans
          ((le_max_left R₀ 1).trans (by dsimp [R]; linarith)))
      refine ((lintegral_mono_ae ((ae_iff.mpr hνK).mono fun ξ hξ ↦
        ENNReal.rpow_le_rpow (hK_ball ξ hξ) (by positivity))).trans_lt ?_)
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        (measure_lt_top ν _)
    let N := normSeminorm ℝ (EuclideanSpace ℝ (Fin d))
    have hsing_enn := tendsto_optQuantizationDistortion_singular_of_enorm hd N
      (fun _ h ↦ norm_eq_zero.mp h) hr zero_lt_one ν hν_sing hmom
    have hsing_mul := ENNReal.Tendsto.const_mul hsing_enn
      (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (M ^ (r / 2)) ≠ ⊤))
    rw [mul_zero] at hsing_mul
    have hle_enn : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * matrixFieldOptQuantDistortion S ν U r n ≤
          ENNReal.ofReal (M ^ (r / 2)) * (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            optQuantizationDistortion (seminormDist N) ν Set.univ r n) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      have hsub_Kenv : matrixFieldOptQuantDistortion S ν U r n ≤
          matrixFieldOptQuantDistortion S ν K_env r n := by
        simp_rw [matrixFieldOptQuantDistortion_def]
        exact optQuantizationDistortion_antitone_set (matrixFieldSqrtDist S) ν r n hKenv_sub
      have hcmp := matrixFieldOptQuantDistortion_le_rpow_mul_edist_convex (hK_ne.mono hK_Kenv)
        hKenv_conv hM_pos (fun x hx ↦ (hM_max hx).trans (le_max_left _ _)) ν hν_cl hr n
      rw [← seminormDist_normSeminorm_eq_edist] at hcmp
      exact (mul_le_mul_right (hsub_Kenv.trans hcmp) _).trans_eq (by ring)
    have hmf_enn : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * matrixFieldOptQuantDistortion S ν U r n)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsing_mul
        (Eventually.of_forall fun _ ↦ zero_le) hle_enn
    have hmf_real := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmf_enn
    rw [ENNReal.toReal_zero] at hmf_real
    refine hmf_real.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_def]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      realMatrixFieldOptQuantDistortion_def]
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp (by simpa [hK_ne] using hνK)
    obtain ⟨a₀, ha₀⟩ := hUne
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    have hopt0 : matrixFieldOptQuantDistortion S ν U r n = 0 := le_antisymm
      ((matrixFieldOptQuantDistortion_le_of_subset S ν U r (by simpa using ha₀)
        (Finset.singleton_nonempty a₀) (by simpa using hn)).trans
          (by simp [matrixFieldQuantDistortion_singleton, hν0])) zero_le
    simp [realMatrixFieldOptQuantDistortion_def, hopt0]

private lemma tendsto_realMatrixFieldOptQuantDistortion_compact_ac_finite {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U K : Set (EuclideanSpace ℝ (Fin d))}
    (hUne : U.Nonempty) (hU : IsOpen U)
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (hesc : ∀ K_c : Set (EuclideanSpace ℝ (Fin d)), IsCompact K_c → K_c ⊆ U →
      ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ U ∧
        ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ K_c, ∀ x ∈ U \ K', c ≤ matrixFieldCost S ξ x)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPac : P ≪ volume)
    (hKcomp : IsCompact K) (hKU : K ⊆ U) (hPK : P Kᶜ = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P U r n)
      atTop (𝓝 (realMatrixFieldZadorConst S P r)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hP0 : P Set.univ = 0
  · have hzero : P = 0 := Measure.measure_univ_eq_zero.mp hP0
    have hZ0 : realMatrixFieldZadorConst S P r = 0 := by
      have hae0 : P.rnDeriv volume =ᵐ[volume] 0 := by rw [hzero]; exact Measure.rnDeriv_zero volume
      rw [realMatrixFieldZadorConst_def]
      have hint0 : ∫ ξ, ((S ξ).det ^ (r / (2 * (d : ℝ))) *
          (P.rnDeriv volume ξ).toReal) ^ ((d : ℝ) / ((d : ℝ) + r)) =
          ∫ _ξ : EuclideanSpace ℝ (Fin d), (0 : ℝ) :=
        integral_congr_ae (hae0.mono fun ξ hξ ↦ by
          rw [Pi.zero_apply] at hξ
          simp [hξ, Real.zero_rpow (by positivity : (d : ℝ) / ((d : ℝ) + r) ≠ 0)])
      rw [hint0, integral_zero, Real.zero_rpow (by positivity), mul_zero]
    rw [hZ0]
    obtain ⟨a₀, ha₀⟩ := hUne
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    have hopt0 : matrixFieldOptQuantDistortion S P U r n = 0 := le_antisymm
      ((matrixFieldOptQuantDistortion_le_of_subset S P U r (by simpa using ha₀)
        (Finset.singleton_nonempty a₀) (by simpa using hn)).trans
          (by simp [matrixFieldQuantDistortion_singleton, hzero])) zero_le
    simp [realMatrixFieldOptQuantDistortion_def, hopt0]
  · let c : ℝ≥0∞ := P Set.univ
    have hc_top : c ≠ ⊤ := measure_ne_top P Set.univ
    let Q : Measure (EuclideanSpace ℝ (Fin d)) := c⁻¹ • P
    have : IsProbabilityMeasure Q := ⟨by simp [Q, c, ENNReal.inv_mul_cancel hP0 hc_top]⟩
    have hQac : Q ≪ volume := hPac.smul_left c⁻¹
    have hQK : Q Kᶜ = 0 := by simp [Q, hPK]
    have hP_eq : P = c • Q := by
      rw [show Q = c⁻¹ • P from rfl, smul_smul, ENNReal.mul_inv_cancel hP0 hc_top, one_smul]
    have ht_Q := tendsto_realMatrixFieldOptQuantDistortion_compact_ac hd hr hU hS_cont hPos
      hesc Q hQac hKcomp hKU hQK
    have hZ_eq : realMatrixFieldZadorConst S P r = c.toReal * realMatrixFieldZadorConst S Q r := by
      have hwd : P = volume.withDensity (fun ξ ↦ c * Q.rnDeriv volume ξ) := by
        refine Measure.ext fun s hs ↦ ?_
        rw [withDensity_apply _ hs, lintegral_const_mul _ (Measure.measurable_rnDeriv Q volume),
          ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq Q volume hQac, hP_eq,
          smul_apply, smul_eq_mul]
      have hrn : P.rnDeriv volume =ᵐ[volume] fun ξ ↦ c * Q.rnDeriv volume ξ := by
        have h1 := Measure.rnDeriv_withDensity volume
          ((Measure.measurable_rnDeriv Q volume).const_mul c)
        rwa [← hwd] at h1
      let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
      let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
      have hc_nn : 0 ≤ c.toReal := ENNReal.toReal_nonneg
      have hK_ae : ∀ᵐ ξ ∂volume, ξ ∉ K → Q.rnDeriv volume ξ = 0 := by
        have h0 : ∫⁻ y in Kᶜ, Q.rnDeriv volume y ∂volume = 0 := by
          rw [← withDensity_apply _ hKcomp.isClosed.isOpen_compl.measurableSet,
            Measure.withDensity_rnDeriv_eq Q volume hQac, hQK]
        exact (ae_restrict_iff' hKcomp.isClosed.isOpen_compl.measurableSet).mp
          ((lintegral_eq_zero_iff (Measure.measurable_rnDeriv Q volume)).mp h0)
      have hint : ∫ ξ, ((S ξ).det ^ (r / (2 * (d : ℝ))) *
          (P.rnDeriv volume ξ).toReal) ^ p = c.toReal ^ p *
            ∫ ξ, ((S ξ).det ^ (r / (2 * (d : ℝ))) *
              (Q.rnDeriv volume ξ).toReal) ^ p := by
        rw [← integral_const_mul]
        refine integral_congr_ae ((hrn.and hK_ae).mono fun ξ ⟨h1, h2⟩ ↦ ?_)
        dsimp only
        rw [h1, ENNReal.toReal_mul]
        by_cases hξK : ξ ∈ K
        · have hd_nn : 0 ≤ (S ξ).det ^ (r / (2 * (d : ℝ))) :=
            Real.rpow_nonneg (hPos ξ (hKU hξK)).det_pos.le _
          rw [show (S ξ).det ^ (r / (2 * (d : ℝ))) *
              (c.toReal * (Q.rnDeriv volume ξ).toReal) = c.toReal *
                ((S ξ).det ^ (r / (2 * (d : ℝ))) * (Q.rnDeriv volume ξ).toReal) by ring,
            Real.mul_rpow hc_nn (mul_nonneg hd_nn ENNReal.toReal_nonneg)]
        · simp [h2 hξK, Real.zero_rpow (by positivity : p ≠ 0)]
      rw [realMatrixFieldZadorConst_def, realMatrixFieldZadorConst_def]
      change hypercubeConstant d _ r * (∫ ξ, _ ^ p) ^ q =
        c.toReal * (hypercubeConstant d _ r * (∫ ξ, _ ^ p) ^ q)
      have hint_Q_nn : 0 ≤ ∫ ξ, ((S ξ).det ^ (r / (2 * (d : ℝ))) *
          (Q.rnDeriv volume ξ).toReal) ^ p := by
        refine integral_nonneg_of_ae (hK_ae.mono fun ξ hξ0 ↦ ?_)
        by_cases hξK : ξ ∈ K
        · exact Real.rpow_nonneg (mul_nonneg
            (Real.rpow_nonneg (hPos ξ (hKU hξK)).det_pos.le _) ENNReal.toReal_nonneg) p
        · simp [hξ0 hξK, Real.zero_rpow (by positivity : p ≠ 0)]
      rw [hint, Real.mul_rpow (Real.rpow_nonneg hc_nn p) hint_Q_nn, ← Real.rpow_mul hc_nn,
        show p * q = 1 by dsimp [p, q]; field_simp [hd_pos.ne', (add_pos hd_pos hr).ne'],
        Real.rpow_one]
      ring
    rw [hZ_eq]
    refine (ht_Q.const_mul c.toReal).congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    dsimp only
    rw [realMatrixFieldOptQuantDistortion_def, realMatrixFieldOptQuantDistortion_def,
      matrixFieldOptQuantDistortion_def, matrixFieldOptQuantDistortion_def]
    conv_rhs => rw [hP_eq, optQuantizationDistortion_smul_measure _ _ _ hP0 hc_top r n,
      ENNReal.toReal_mul]
    ring

/-- **Step 7 (`thm:ZadorFields(a)(i)` Distortion Form)**: under boundary/infinity escape control
on `U`, for any finite Borel measure `P` supported on a compact subset `K ⊆ U`,
`n^(r/d) * realMatrixFieldOptQuantDistortion S P U r n → realMatrixFieldZadorConst S P r`. -/
theorem tendsto_realMatrixFieldOptQuantDistortion_of_isCompact_support {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U K : Set (EuclideanSpace ℝ (Fin d))}
    (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (hesc : ∀ K_c : Set (EuclideanSpace ℝ (Fin d)), IsCompact K_c → K_c ⊆ U →
      ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ U ∧
        ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ K_c, ∀ x ∈ U \ K', c ≤ matrixFieldCost S ξ x)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hKcomp : IsCompact K) (hKU : K ⊆ U) (hPK : P Kᶜ = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P U r n)
      atTop (𝓝 (realMatrixFieldZadorConst S P r)) := by
  let P_s := P.singularPart volume
  let P_a := volume.withDensity (P.rnDeriv volume)
  have hdecomp : P = P_s + P_a := Measure.haveLebesgueDecomposition_add P volume
  have hPs_le : P_s ≤ P := Measure.le_iff.mpr fun s _ ↦ by
    rw [hdecomp, FunLike.coe_add, Pi.add_apply]; exact le_self_add
  have hPa_le : P_a ≤ P := Measure.le_iff.mpr fun s _ ↦ by
    rw [hdecomp, FunLike.coe_add, Pi.add_apply]; exact le_add_self
  have : IsFiniteMeasure P_s := ⟨(hPs_le Set.univ).trans_lt (measure_lt_top P _)⟩
  have : IsFiniteMeasure P_a := ⟨(hPa_le Set.univ).trans_lt (measure_lt_top P _)⟩
  have hPs_K : P_s Kᶜ = 0 := le_antisymm ((hPs_le Kᶜ).trans_eq hPK) zero_le
  have hPa_K : P_a Kᶜ = 0 := le_antisymm ((hPa_le Kᶜ).trans_eq hPK) zero_le
  have hPa_ac : P_a ≪ volume := withDensity_absolutelyContinuous volume _
  have hPs_sing : P_s ⟂ₘ volume := Measure.mutuallySingular_singularPart P volume
  have hZ_eq : realMatrixFieldZadorConst S P_a r = realMatrixFieldZadorConst S P r := by
    have hrn := Measure.rnDeriv_withDensity volume (Measure.measurable_rnDeriv P volume)
    rw [realMatrixFieldZadorConst_def, realMatrixFieldZadorConst_def]
    congr 2
    exact integral_congr_ae (hrn.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have ht_ac := tendsto_realMatrixFieldOptQuantDistortion_compact_ac_finite hd hr hUne hU
    hS_cont hPos hesc P_a hPa_ac hKcomp hKU hPa_K
  rw [hZ_eq] at ht_ac
  have ht_sing := tendsto_realMatrixFieldOptQuantDistortion_compact_singular hd hr hUne hU hUconv
    hS_cont P_s hPs_sing hKcomp hKU hPs_K
  let u := fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P U r n
  let Z := realMatrixFieldZadorConst S P r
  have htop_P : ∀ {n : ℕ}, 1 ≤ n → matrixFieldOptQuantDistortion S P U r n < ⊤ := fun {n} hn ↦ by
    by_cases hKne : K.Nonempty
    · exact matrixFieldOptQuantDistortion_proxy_lt_top S hKcomp hKU hKne hPK hr.le hn
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      have hP0 : P = 0 := Measure.measure_univ_eq_zero.mp (by simpa [hKne] using hPK)
      obtain ⟨a₀, ha₀⟩ := hUne
      exact (matrixFieldOptQuantDistortion_le_of_subset S P U r (by simpa using ha₀)
        (Finset.singleton_nonempty a₀) (by simpa using hn)).trans_lt
          (by simp [matrixFieldQuantDistortion_singleton, hP0])
  have hev_upper : ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      u n ≤ (1 - ε) ^ (-(r / (d : ℝ))) * Z + δ := fun {ε} hε0 hε1 δ hδ ↦ by
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    let n₁ : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * (1 - ε))
    let n₂ : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * ε)
    have hn₁_top : Tendsto n₁ atTop atTop :=
      tendsto_nat_floor_atTop.comp (Tendsto.atTop_mul_const h1ε tendsto_natCast_atTop_atTop)
    have hn₂_top : Tendsto n₂ atTop atTop :=
      tendsto_nat_floor_atTop.comp (Tendsto.atTop_mul_const hε0 tendsto_natCast_atTop_atTop)
    have ht_term1 : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / (n₁ n : ℝ)) ^ (r / (d : ℝ)) *
          ((n₁ n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P_a U r (n₁ n)))
        atTop (𝓝 ((1 - ε) ^ (-(r / (d : ℝ))) * Z)) :=
      (tendsto_nat_div_floor_rpow h1ε).mul (ht_ac.comp hn₁_top)
    have ht_term2 : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / (n₂ n : ℝ)) ^ (r / (d : ℝ)) *
          ((n₂ n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P_s U r (n₂ n)))
        atTop (𝓝 (ε ^ (-(r / (d : ℝ))) * 0)) :=
      (tendsto_nat_div_floor_rpow hε0).mul (ht_sing.comp hn₂_top)
    rw [mul_zero] at ht_term2
    have ht_sum := ht_term1.add ht_term2
    rw [add_zero] at ht_sum
    filter_upwards [eventually_ge_atTop 1, hn₁_top.eventually (eventually_ge_atTop 1),
      hn₂_top.eventually (eventually_ge_atTop 1),
      ht_sum.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ))] with n hn hn₁_pos hn₂_pos hlt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn₁_r : (0 : ℝ) < n₁ n := by exact_mod_cast hn₁_pos
    have hn₂_r : (0 : ℝ) < n₂ n := by exact_mod_cast hn₂_pos
    have hcard_le : n₁ n + n₂ n ≤ n := by
      have h1 : (n₁ n : ℝ) ≤ (n : ℝ) * (1 - ε) := Nat.floor_le (by positivity)
      have h2 : (n₂ n : ℝ) ≤ (n : ℝ) * ε := Nat.floor_le (by positivity)
      exact_mod_cast (by linarith : (n₁ n : ℝ) + (n₂ n : ℝ) ≤ (n : ℝ))
    have htop_a : matrixFieldOptQuantDistortion S P_a U r (n₁ n) < ⊤ := by
      by_cases hKne : K.Nonempty
      · exact matrixFieldOptQuantDistortion_proxy_lt_top S hKcomp hKU hKne hPa_K hr.le hn₁_pos
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        have h0 : P_a = 0 := Measure.measure_univ_eq_zero.mp (by simpa [hKne] using hPa_K)
        obtain ⟨a₀, ha₀⟩ := hUne
        exact (matrixFieldOptQuantDistortion_le_of_subset S P_a U r (by simpa using ha₀)
          (Finset.singleton_nonempty a₀) (by simpa using hn₁_pos)).trans_lt
            (by simp [matrixFieldQuantDistortion_singleton, h0])
    have htop_s : matrixFieldOptQuantDistortion S P_s U r (n₂ n) < ⊤ := by
      by_cases hKne : K.Nonempty
      · exact matrixFieldOptQuantDistortion_proxy_lt_top S hKcomp hKU hKne hPs_K hr.le hn₂_pos
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        have h0 : P_s = 0 := Measure.measure_univ_eq_zero.mp (by simpa [hKne] using hPs_K)
        obtain ⟨a₀, ha₀⟩ := hUne
        exact (matrixFieldOptQuantDistortion_le_of_subset S P_s U r (by simpa using ha₀)
          (Finset.singleton_nonempty a₀) (by simpa using hn₂_pos)).trans_lt
            (by simp [matrixFieldQuantDistortion_singleton, h0])
    have hsub_enn : matrixFieldOptQuantDistortion S P U r n ≤
        matrixFieldOptQuantDistortion S P_a U r (n₁ n) +
          matrixFieldOptQuantDistortion S P_s U r (n₂ n) := by
      rw [matrixFieldOptQuantDistortion_def, matrixFieldOptQuantDistortion_def,
        matrixFieldOptQuantDistortion_def]
      refine (optQuantizationDistortion_antitone_card _ P U r hcard_le).trans ?_
      rw [hdecomp, add_comm P_s P_a]
      exact optQuantizationDistortion_add_le (matrixFieldSqrtDist S) P_a P_s U hr.le (n₁ n) (n₂ n)
    have hsub_real : realMatrixFieldOptQuantDistortion S P U r n ≤
        realMatrixFieldOptQuantDistortion S P_a U r (n₁ n) +
          realMatrixFieldOptQuantDistortion S P_s U r (n₂ n) := by
      rw [realMatrixFieldOptQuantDistortion_def, realMatrixFieldOptQuantDistortion_def,
        realMatrixFieldOptQuantDistortion_def]
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop_a.ne, htop_s.ne⟩) hsub_enn).trans_eq
        (ENNReal.toReal_add htop_a.ne htop_s.ne)
    have hmul := mul_le_mul_of_nonneg_left hsub_real (Real.rpow_nonneg hn_pos.le (r / (d : ℝ)))
    have hrew : (n : ℝ) ^ (r / (d : ℝ)) * (realMatrixFieldOptQuantDistortion S P_a U r (n₁ n) +
        realMatrixFieldOptQuantDistortion S P_s U r (n₂ n)) =
        ((n : ℝ) / (n₁ n : ℝ)) ^ (r / (d : ℝ)) *
          ((n₁ n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P_a U r (n₁ n)) +
        ((n : ℝ) / (n₂ n : ℝ)) ^ (r / (d : ℝ)) *
          ((n₂ n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P_s U r (n₂ n)) := by
      rw [mul_add, Real.div_rpow hn_pos.le hn₁_r.le, Real.div_rpow hn_pos.le hn₂_r.le]
      field_simp [(Real.rpow_pos_of_pos hn₁_r (r / (d : ℝ))).ne',
        (Real.rpow_pos_of_pos hn₂_r (r / (d : ℝ))).ne']
    exact (hmul.trans_eq hrew).trans hlt.le
  have hlow_u : Filter.IsBoundedUnder (· ≥ ·) atTop u := ⟨0, Filter.eventually_map.mpr
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realMatrixFieldOptQuantDistortion_nonneg _ _ _ _ _))⟩
  have hbdd_u : Filter.IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨(1 - (1 / 2 : ℝ)) ^ (-(r / (d : ℝ))) * Z + 1,
      Filter.eventually_map.mpr (hev_upper (by norm_num) (by norm_num) 1 zero_lt_one)⟩
  have hliminf : Z ≤ Filter.liminf u atTop := by
    have hev_ge : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (r / (d : ℝ)) * realMatrixFieldOptQuantDistortion S P_a U r n ≤ u n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [realMatrixFieldOptQuantDistortion_def, realMatrixFieldOptQuantDistortion_def]
      exact ENNReal.toReal_mono (htop_P hn).ne (by
        simp_rw [matrixFieldOptQuantDistortion_def]
        exact optQuantizationDistortion_mono_measure (matrixFieldSqrtDist S) hPa_le U r n)
    exact ht_ac.liminf_eq.symm.trans_le
      (Filter.liminf_le_liminf hev_ge ht_ac.isBoundedUnder_ge hbdd_u.isCoboundedUnder_ge)
  have hlimsup : Filter.limsup u atTop ≤ Z := by
    have h_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        Filter.limsup u atTop ≤ (1 - ε) ^ (-(r / (d : ℝ))) * Z := fun {ε} hε0 hε1 ↦
      le_of_forall_pos_le_add fun δ hδ ↦
        Filter.limsup_le_of_le hlow_u.isCoboundedUnder_le (hev_upper hε0 hε1 δ hδ)
    have h1k : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
          Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0))
    exact ge_of_tendsto (by simpa using (h1k.rpow_const (Or.inl one_ne_zero)).mul_const Z :
      Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) ^ (-(r / (d : ℝ))) * Z) atTop (𝓝 Z))
      (Eventually.of_forall fun k ↦ h_eps (ε := 1 / ((k : ℝ) + 2)) (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]))
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup hbdd_u hlow_u

/-- **Step 7 (`thm:ZadorFields(a)(i)` `L^r`-Error Form)**: under boundary/infinity escape control on
`U`, for any finite Borel measure `P` supported on a compact subset `K ⊆ U`,
`n^(1/d) * realMatrixFieldOptQuantError S P U r n → realMatrixFieldZadorConst S P r ^ (1 / r)`. -/
theorem tendsto_realMatrixFieldOptQuantError_of_isCompact_support {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U K : Set (EuclideanSpace ℝ (Fin d))}
    (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (hesc : ∀ K_c : Set (EuclideanSpace ℝ (Fin d)), IsCompact K_c → K_c ⊆ U →
      ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ U ∧
        ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ K_c, ∀ x ∈ U \ K', c ≤ matrixFieldCost S ξ x)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hKcomp : IsCompact K) (hKU : K ⊆ U) (hPK : P Kᶜ = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realMatrixFieldOptQuantError S P U r n)
      atTop (𝓝 (realMatrixFieldZadorConst S P r ^ (1 / r))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdist := tendsto_realMatrixFieldOptQuantDistortion_of_isCompact_support hd hr hUne hU hUconv
    hS_cont hPos hesc P hKcomp hKU hPK
  have hpow := ((continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hr.le)).tendsto
    (realMatrixFieldZadorConst S P r)).comp hdist
  refine hpow.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def, id_eq]
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (realMatrixFieldOptQuantDistortion_nonneg _ _ _ _ _),
    ← Real.rpow_mul (Nat.cast_nonneg n),
    show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
    realMatrixFieldOptQuantDistortion_def, matrixFieldOptQuantDistortion_def, ENNReal.toReal_rpow,
    ← optQuantizationError_def, ← matrixFieldOptQuantError_def, ← realMatrixFieldOptQuantError_def]

end MatrixFieldStep7

end Papers.arxiv_2604_02354

end
