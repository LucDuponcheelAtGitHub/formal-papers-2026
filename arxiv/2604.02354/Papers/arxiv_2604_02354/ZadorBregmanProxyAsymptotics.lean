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
public import PaperLib.InformationTheory.VectorQuantization.Mahalanobis
public import Papers.arxiv_2604_02354.BregmanDefs
public import Papers.arxiv_2604_02354.VoronoiHessian
public import Papers.arxiv_2604_02354.ZadorBregmanProxy

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2604_02354.Firewall

/-!
# Proxy Asymptotic Upper and Lower Bounds (`Steps 1–4`)

Formalizes Steps 1–4 of Section 5.2 of Boutoille and Pagès (*Zador Theorem for optimal
quantization with respect to Bregman divergences*, `arXiv:2604.02354`) for the piecewise-uniform
proxy measure `P_m = proxyMeasure P x0 L m`:

- **Reusable auxiliary bounds**: `two_rpow_neg_half_rpow`, `measurable_finset_inf'`,
  `optQuantizationDistortion_mahalanobis_lt_top`, `bregmanOptQuantDistortion_proxy_lt_top`, and
  `tendsto_nat_div_floor_rpow`.
- **Step 1 (Proxy Upper Bound)**: `tendsto_limsup_proxy_bregmanOptQuantDistortion_le`.
- **Steps 2–4 (Proxy Lower Bound)**: `le_liminf_proxy_bregmanOptQuantDistortion`, combining
  the quadratic Hessian lower bound `S_j^- = S_j - ε_m • 1` with the uniform Firewall Lemma
  (`exists_uniform_bregman_firewall`) and reverse Hölder optimization.
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### Proxy Asymptotic Bounds (`Steps 1–4`) -/

section ProxyAsymptotics

variable {d : ℕ}

/-- Elementary identity `Real.sqrt (1 / 2) ^ r = 2 ^ (-(r / 2))`. -/
theorem two_rpow_neg_half_rpow (r : ℝ) : Real.sqrt (1 / 2) ^ r = (2 : ℝ) ^ (-(r / 2)) := by
  rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
    ← Real.rpow_mul zero_le_two]
  congr 1; ring

private lemma boxUniformMeasure_compl_eq_zero (x0 : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 < s) : boxUniformMeasure x0 s (boxClosed x0 s)ᶜ = 0 := by
  rw [boxUniformMeasure_eq_smul_volume_restrict x0 hs, smul_apply,
    Measure.restrict_apply' (measurableSet_boxClosed x0 s), Set.compl_inter_self,
    measure_empty, smul_zero]

/-- Measurability of a finite `Finset.inf'` of measurable `ℝ≥0∞`-valued functions. -/
theorem measurable_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable fun ξ ↦ s.inf' hs (f · ξ) := by
  classical induction s using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hs)
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · simpa [Finset.inf'_insert ht] using (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma sum_active_eq_sum_pos {d m : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hPK : P Kᶜ = 0)
    (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (M : (Fin d → Fin m) → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ j ∈ posIdx P x0 L m, (M j).PosDef) :
    ∑ j ∈ activeIdx K x0 L m, (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
        (M j).det ^ (r / (2 * ((d : ℝ) + r))) =
      ∑ j ∈ posIdx P x0 L m, (P.real (boxCell x0 L m j) *
        (M j).det ^ (r / (2 * (d : ℝ)))) ^ ((d : ℝ) / ((d : ℝ) + r)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : (d : ℝ) / ((d : ℝ) + r) ≠ 0 := (div_pos hd_pos (add_pos hd_pos hr)).ne'
  rw [← Finset.sum_subset (posIdx_subset_activeIdx hPK x0 L m) fun j _ hj_not ↦ by
    rw [mem_posIdx_iff, not_lt, nonpos_iff_eq_zero] at hj_not
    rw [measureReal_def, hj_not, ENNReal.toReal_zero, Real.zero_rpow hp0, zero_mul]]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hdet := (hM j hj).det_pos
  rw [Real.mul_rpow measureReal_nonneg (Real.rpow_nonneg hdet.le _), ← Real.rpow_mul hdet.le,
    show (r / (2 * (d : ℝ))) * ((d : ℝ) / ((d : ℝ) + r)) = r / (2 * ((d : ℝ) + r)) by
      field_simp [hd_pos.ne', (add_pos hd_pos hr).ne']]

/-- Finiteness of optimal Mahalanobis quantization distortion on a uniform hypercube. -/
theorem optQuantizationDistortion_mahalanobis_lt_top
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x0 : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    optQuantizationDistortion (mahalanobisDist S hS.posSemidef)
      (boxUniformMeasure x0 s) Set.univ r n < ⊤ := by
  refine (optQuantizationDistortion_le_of_subset _ _ _ r (Set.subset_univ _)
    (Finset.singleton_nonempty x0) (by simpa using hn)).trans_lt ?_
  rw [quantizationDistortion_singleton]
  have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
      mahalanobisSeminorm S hS.posSemidef (ξ - x0) :=
    (Seminorm.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const)
  obtain ⟨ξ₁, _, hξ₁_max⟩ := (isCompact_boxClosed x0 s).exists_isMaxOn
    ⟨x0, fun _ ↦ ⟨le_rfl, by linarith⟩⟩ hcont.continuousOn
  have hconst : ∫⁻ _ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (mahalanobisSeminorm S hS.posSemidef (ξ₁ - x0) ^ r)
        ∂(boxUniformMeasure x0 s) < ⊤ := by
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  refine (lintegral_mono_ae ?_).trans_lt hconst
  filter_upwards [ae_iff.mpr (boxUniformMeasure_compl_eq_zero x0 hs)] with ξ hξ
  rw [mahalanobisDist_apply, ENNReal.ofReal_rpow_of_nonneg (apply_nonneg _ _) hr]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (apply_nonneg _ _) (hξ₁_max hξ) hr)

/-- Finiteness of optimal Bregman quantization distortion for any finite measure supported on a
nonempty compact subset `K_env ⊆ U`. -/
theorem bregmanOptQuantDistortion_proxy_lt_top
    {U K_env : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hKenv_comp : IsCompact K_env)
    (hKenv_sub : K_env ⊆ U) (hKenv_ne : K_env.Nonempty)
    {P_m : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P_m]
    (hPm_supp : P_m K_envᶜ = 0) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    bregmanOptQuantDistortion F P_m U r n < ⊤ := by
  obtain ⟨a₀, ha₀⟩ := hKenv_ne
  refine (bregmanOptQuantDistortion_le_of_subset F P_m U r (by simpa using hKenv_sub ha₀)
    (Finset.singleton_nonempty a₀) (by simpa using hn)).trans_lt ?_
  rw [bregmanQuantDistortion_singleton]
  have hcont : ContinuousOn (fun ξ ↦ bregmanDiv F ξ a₀) K_env := fun ξ hξ ↦
    (((hF.continuousOn.continuousWithinAt (hKenv_sub hξ)).continuousAt
      (hU.mem_nhds (hKenv_sub hξ))).sub continuousAt_const |>.sub
      ((innerSL ℝ (gradient F a₀)).continuous.comp
        (continuous_id.sub continuous_const)).continuousAt).continuousWithinAt
  obtain ⟨ξ₁, _, hξ₁_max⟩ := hKenv_comp.exists_isMaxOn ⟨a₀, ha₀⟩ hcont
  have hconst : ∫⁻ _ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.sqrt (max 0 (bregmanDiv F ξ₁ a₀)) ^ r) ∂P_m < ⊤ := by
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P_m _)
  refine (lintegral_mono_ae ?_).trans_lt hconst
  filter_upwards [ae_iff.mpr hPm_supp] with ξ hξ
  rw [bregmanSqrtDist_def, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hr]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt ((hξ₁_max hξ).trans (le_max_right _ _))) hr)

/-- Budget-ratio limit `((n : ℝ) / ⌊n * x⌋) ^ c → x ^ (-c)` as `n → ∞` for `0 < x`. -/
theorem tendsto_nat_div_floor_rpow {x c : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((Nat.floor ((n : ℝ) * x) : ℕ) : ℝ)) ^ c)
      atTop (𝓝 (x ^ (-c))) := by
  have hlow : Tendsto (fun n : ℕ ↦ x - (1 : ℝ) / n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0))
  have hinv : Tendsto (fun n : ℕ ↦ ((Nat.floor ((n : ℝ) * x) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne', mul_comm x ↑n]
        exact (Nat.sub_one_lt_floor ((n : ℝ) * x)).le⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [div_le_iff₀ hn_pos]
        exact (Nat.floor_le (mul_nonneg hn_pos.le hx.le)).trans_eq (mul_comm _ _)⟩)
  have hquot : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((Nat.floor ((n : ℝ) * x) : ℕ) : ℝ))
      atTop (𝓝 x⁻¹) :=
    (hinv.inv₀ hx.ne').congr' (Eventually.of_forall fun n ↦ by simp [inv_div])
  exact (hquot.rpow_const (Or.inl (inv_pos.mpr hx).ne')).trans_eq
    (by rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le])

private lemma step1_cell_bregman_le_mahalanobis {U K_env : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    {j : Fin d → Fin m} (hbox : boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env)
    {r : ℝ} (hr : 0 < r) {S_j : Matrix (Fin d) (Fin d) ℝ}
    (hS_eq : S_j = hessianMatrix F (cellCenter x0 L m j) +
      hessianModulus F K_env (Real.sqrt d * (L / m)) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hSj : S_j.PosDef) {Γ_j Γ : Finset (EuclideanSpace ℝ (Fin d))}
    (hΓj_ne : Γ_j.Nonempty) (hΓj_sub : (Γ_j : Set _) ⊆ boxClosed (cellCorner x0 L m j) (L / m))
    (hΓj_Γ : Γ_j ⊆ Γ) :
    bregmanQuantDistortion F (boxUniformMeasure (cellCorner x0 L m j) (L / m)) r Γ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) * quantizationDistortion
        (mahalanobisDist S_j hSj.posSemidef) (boxUniformMeasure (cellCorner x0 L m j) (L / m))
        r Γ_j := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [bregmanQuantDistortion_def]
  refine (quantizationDistortion_mono_finset (bregmanSqrtDist F) _ hr.le hΓj_ne hΓj_Γ).trans ?_
  rw [quantizationDistortion_of_nonempty _ _ _ hΓj_ne,
    quantizationDistortion_of_nonempty _ _ _ hΓj_ne,
    show ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) = ENNReal.ofReal (Real.sqrt (1 / 2)) ^ r by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hr.le, two_rpow_neg_half_rpow],
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_iff.mpr (boxUniformMeasure_compl_eq_zero _ (div_pos hL hm_pos))] with ξ hξ
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hr.le]; refine ENNReal.rpow_le_rpow ?_ hr.le
  obtain ⟨a, ha, ha_min⟩ := Finset.exists_mem_eq_inf' hΓj_ne
    fun a ↦ mahalanobisDist S_j hSj.posSemidef ξ a
  rw [ha_min]
  refine (Finset.inf'_le (fun b ↦ bregmanSqrtDist F ξ b) ha).trans ?_
  have hcmp := bregmanDiv_le_half_mahalanobis_add hU hUconv hF hKenv_comp hKenv_sub
    hL.le hm hbox hξ (hΓj_sub ha)
  rw [← hS_eq] at hcmp
  rw [bregmanSqrtDist_def, mahalanobisDist_eq_ofReal_sqrt_inner,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    ((Real.sqrt_le_sqrt hcmp).trans_eq (Real.sqrt_mul (by norm_num) _))

private lemma step1_eventually_le_rhs {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U K K_env : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (hKbox : K ⊆ boxClosed x0 L) {m : ℕ} (hm : 1 ≤ m)
    (hsub : ∀ j ∈ activeIdx K x0 L m, boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env) :
    let ε_m := hessianModulus F K_env (Real.sqrt d * (L / m))
    let S_plus := fun j : Fin d → Fin m ↦
      hessianMatrix F (cellCenter x0 L m j) + ε_m • (1 : Matrix (Fin d) (Fin d) ℝ)
    let rhs := (2 : ℝ) ^ (-(r / 2)) *
      hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r * (L / (m : ℝ)) ^ r *
      (∑ j ∈ activeIdx K x0 L m, (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
        (S_plus j).det ^ (r / (2 * ((d : ℝ) + r)))) ^ (((d : ℝ) + r) / (d : ℝ))
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (r / (d : ℝ)) *
        realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n ≤ rhs + η := by
  classical
  intro ε_m S_plus rhs η hη
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs_pos : 0 < L / m := div_pos hL (by exact_mod_cast hm)
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hPbox : P (boxClosed x0 L)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hKbox) hPK
  let I_pos := posIdx P x0 L m
  have hIpos_ne : I_pos.Nonempty := posIdx_nonempty hPac hL hPbox hm
  have hIpos_sub : I_pos ⊆ activeIdx K x0 L m := posIdx_subset_activeIdx hPK x0 L m
  have hS_pos : ∀ j ∈ I_pos, (S_plus j).PosDef := fun j hj ↦ by
    have hc_mem := hKenv_sub (hsub j (hIpos_sub hj) (cellCenter_mem_boxClosed x0 hL.le hm j))
    exact posDef_hessianMatrix_add_smul hU hFd hc_mem (hPos _ hc_mem)
      (hessianModulus_nonneg F K_env _)
  have hP_pos : ∀ j ∈ I_pos, 0 < P.real (boxCell x0 L m j) := fun j hj ↦ by
    rw [measureReal_def]; exact ENNReal.toReal_pos (mem_posIdx_iff.mp hj).ne' (measure_ne_top P _)
  let dist_S (j : Fin d → Fin m) (hj : j ∈ I_pos) :=
    mahalanobisDist (S_plus j) (hS_pos j hj).posSemidef
  let μ_j (j : Fin d → Fin m) := boxUniformMeasure (cellCorner x0 L m j) (L / m)
  let Q_r := hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r
  let Q_scale : ℝ := (L / (m : ℝ)) ^ r * Q_r
  let y (j : Fin d → Fin m) : ℝ :=
    P.real (boxCell x0 L m j) * (S_plus j).det ^ (r / (2 * (d : ℝ)))
  have hy_pos : ∀ j ∈ I_pos, 0 < y j := fun j hj ↦
    mul_pos (hP_pos j hj) (Real.rpow_pos_of_pos (hS_pos j hj).det_pos _)
  let p_exp : ℝ := (d : ℝ) / ((d : ℝ) + r); let q_exp : ℝ := ((d : ℝ) + r) / (d : ℝ)
  let Z : ℝ := ∑ j ∈ I_pos, (y j) ^ p_exp
  have hZ_pos : 0 < Z := Finset.sum_pos (fun j hj ↦ Real.rpow_pos_of_pos (hy_pos j hj) _) hIpos_ne
  let x (j : Fin d → Fin m) : ℝ := (y j) ^ p_exp / Z
  have hx_pos : ∀ j ∈ I_pos, 0 < x j := fun j hj ↦
    div_pos (Real.rpow_pos_of_pos (hy_pos j hj) _) hZ_pos
  have hx_sum : ∑ j ∈ I_pos, x j = 1 := by
    simp only [x, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  let c₀ : ℝ := (2 : ℝ) ^ (-(r / 2)) *
    ∑ j ∈ I_pos, (x j) ^ (-r / (d : ℝ)) * P.real (boxCell x0 L m j)
  have hc₀_pos : 0 < c₀ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Finset.sum_pos (fun j hj ↦ mul_pos (Real.rpow_pos_of_pos (hx_pos j hj) _) (hP_pos j hj))
      hIpos_ne)
  let δ₀ : ℝ := η / (2 * c₀)
  have hδ₀_pos : 0 < δ₀ := div_pos hη (mul_pos zero_lt_two hc₀_pos)
  have hcell_tend : ∀ j (hj : j ∈ I_pos), Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (r / (d : ℝ)) *
      realOptQuantizationDistortion (dist_S j hj) (μ_j j) Set.univ r k)
      atTop (𝓝 (Q_scale * (S_plus j).det ^ (r / (2 * (d : ℝ))))) := fun j hj ↦
    tendsto_realOptQuantizationDistortion_mahalanobis_boxUniformMeasure hd (hS_pos j hj)
      (cellCorner x0 L m j) hs_pos hr
  have hZ_eq : ∑ j ∈ I_pos, (x j) ^ (-r / (d : ℝ)) * y j = Z ^ q_exp := by
    have hterm : ∀ j ∈ I_pos,
        (x j) ^ (-r / (d : ℝ)) * y j = Z ^ (r / (d : ℝ)) * (y j) ^ p_exp := fun j hj ↦ by
      have hyj := hy_pos j hj
      have hdiv : (x j) ^ (-r / (d : ℝ)) = (y j) ^ (-r / ((d : ℝ) + r)) * Z ^ (r / (d : ℝ)) := by
        simp only [x]; rw [Real.div_rpow (Real.rpow_nonneg hyj.le _) hZ_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hZ_pos.le, ← Real.rpow_mul hyj.le, neg_div, neg_neg]
        congr 2; simp only [p_exp]; field_simp [hd_pos.ne', (add_pos hd_pos hr).ne']
      rw [hdiv, mul_assoc, mul_comm (Z ^ (r / (d : ℝ))) (y j), ← mul_assoc,
        ← Real.rpow_add_one hyj.ne', show -r / ((d : ℝ) + r) + 1 = p_exp by
          simp only [p_exp]; field_simp [(add_pos hd_pos hr).ne']; ring, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change Z ^ (r / (d : ℝ)) * Z = Z ^ q_exp
    rw [← Real.rpow_add_one hZ_pos.ne',
      show r / (d : ℝ) + 1 = q_exp by simp only [q_exp]; field_simp [hd_pos.ne']; ring]
  have hsum_active_eq : (∑ j ∈ activeIdx K x0 L m, (P.real (boxCell x0 L m j)) ^ p_exp *
      (S_plus j).det ^ (r / (2 * ((d : ℝ) + r)))) = Z :=
    sum_active_eq_sum_pos hd hr hPK x0 L S_plus hS_pos
  let n_fl (n : ℕ) (j : Fin d → Fin m) : ℕ := Nat.floor ((n : ℝ) * x j)
  let upper (n : ℕ) : ℝ := (2 : ℝ) ^ (-(r / 2)) * ∑ j ∈ I_pos.attach,
    ((n : ℝ) / ((n_fl n j.1 : ℕ) : ℝ)) ^ (r / (d : ℝ)) *
      (P.real (boxCell x0 L m j.1) * (((n_fl n j.1 : ℕ) : ℝ) ^ (r / (d : ℝ)) *
        realOptQuantizationDistortion (dist_S j.1 j.2) (μ_j j.1) Set.univ r (n_fl n j.1) + δ₀))
  have hfloor_tend_nat : ∀ j ∈ I_pos, Tendsto (fun n : ℕ ↦ n_fl n j) atTop atTop := fun j hj ↦
    tendsto_nat_floor_atTop.comp
      (Tendsto.atTop_mul_const (hx_pos j hj) tendsto_natCast_atTop_atTop)
  have hupper_tend : Tendsto upper atTop (𝓝 (rhs + η / 2)) := by
    let lim_term : {j // j ∈ I_pos} → ℝ := fun j ↦ (x j.1) ^ (-r / (d : ℝ)) *
      (P.real (boxCell x0 L m j.1) * (Q_scale * (S_plus j.1).det ^ (r / (2 * (d : ℝ))) + δ₀))
    have hterm_tend : ∀ j ∈ I_pos.attach, Tendsto (fun n : ℕ ↦
        ((n : ℝ) / ((n_fl n j.1 : ℕ) : ℝ)) ^ (r / (d : ℝ)) *
          (P.real (boxCell x0 L m j.1) * (((n_fl n j.1 : ℕ) : ℝ) ^ (r / (d : ℝ)) *
            realOptQuantizationDistortion (dist_S j.1 j.2) (μ_j j.1) Set.univ r (n_fl n j.1) +
            δ₀))) atTop (𝓝 (lim_term j)) := fun j _ ↦ by
      dsimp only [lim_term]
      have hpow := tendsto_nat_div_floor_rpow (c := r / (d : ℝ)) (hx_pos j.1 j.2)
      rw [← neg_div] at hpow
      exact hpow.mul (tendsto_const_nhds.mul
        (((hcell_tend j.1 j.2).comp (hfloor_tend_nat j.1 j.2)).add tendsto_const_nhds))
    have hlim_eq : (2 : ℝ) ^ (-(r / 2)) * ∑ j ∈ I_pos.attach, lim_term j = rhs + η / 2 := by
      have hsplit : ∑ j ∈ I_pos.attach, lim_term j =
          (Q_scale * ∑ j ∈ I_pos, (x j) ^ (-r / (d : ℝ)) * y j) +
          δ₀ * ∑ j ∈ I_pos, (x j) ^ (-r / (d : ℝ)) * P.real (boxCell x0 L m j) := by
        simp only [lim_term, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_attach I_pos (fun j ↦ (x j) ^ (-r / (d : ℝ)) *
            (P.real (boxCell x0 L m j) * (Q_scale * (S_plus j).det ^ (r / (2 * (d : ℝ)))))),
          Finset.sum_attach I_pos (fun j ↦ (x j) ^ (-r / (d : ℝ)) *
            (P.real (boxCell x0 L m j) * δ₀)), Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [y]; ring
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, hZ_eq, mul_add]; congr 1
      · dsimp only [rhs, Q_scale, Q_r, q_exp]
        rw [show (∑ j ∈ activeIdx K x0 L m, (P.real (boxCell x0 L m j)) ^ ((d : ℝ) /
            ((d : ℝ) + r)) * (S_plus j).det ^ (r / (2 * ((d : ℝ) + r)))) = Z from hsum_active_eq]
        ring
      · rw [show (2 : ℝ) ^ (-(r / 2)) * (δ₀ * ∑ j ∈ I_pos, (x j) ^ (-r / (d : ℝ)) *
            P.real (boxCell x0 L m j)) = δ₀ * c₀ by dsimp only [c₀]; ring]
        dsimp only [δ₀]; field_simp [hc₀_pos.ne']
    have hsum := (tendsto_finsetSum I_pos.attach hterm_tend).const_mul ((2 : ℝ) ^ (-(r / 2)))
    rwa [hlim_eq] at hsum
  have hev_floor_ge1 : ∀ᶠ n : ℕ in atTop, ∀ j ∈ I_pos, 1 ≤ n_fl n j := by
    rw [Finset.eventually_all]; exact fun j hj ↦ (hfloor_tend_nat j hj).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hev_floor_ge1, hupper_tend.eventually
    (Iio_mem_nhds (by linarith : rhs + η / 2 < rhs + η))] with n hn_floor hn_ult
  refine le_trans ?_ hn_ult.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr <| Nat.pos_iff_ne_zero.mpr fun hn0 ↦ by
    obtain ⟨j₀, hj₀⟩ := hIpos_ne; have hfl1 := hn_floor j₀ hj₀; simp [n_fl, hn0] at hfl1
  have hcode : ∀ j (hj : j ∈ I_pos), ∃ Γ_j : Finset (EuclideanSpace ℝ (Fin d)),
      (Γ_j : Set _) ⊆ boxClosed (cellCorner x0 L m j) (L / m) ∧ Γ_j.Nonempty ∧
      Γ_j.card ≤ n_fl n j ∧ quantizationDistortion (dist_S j hj) (μ_j j) r Γ_j <
        optQuantizationDistortion (dist_S j hj) (μ_j j) Set.univ r (n_fl n j) +
        ENNReal.ofReal (δ₀ * (n_fl n j : ℝ) ^ (-r / (d : ℝ))) := fun j hj ↦ by
    have hnj_pos : (0 : ℝ) < n_fl n j := by exact_mod_cast hn_floor j hj
    have hopt_fin := optQuantizationDistortion_mahalanobis_lt_top (hS_pos j hj)
      (cellCorner x0 L m j) hs_pos hr.le (hn_floor j hj)
    have hlt := ENNReal.lt_add_right hopt_fin.ne
      (ENNReal.ofReal_pos.mpr (mul_pos hδ₀_pos
        (Real.rpow_pos_of_pos hnj_pos (-r / (d : ℝ))))).ne'
    have hlt' : (⨅ (Γ : Finset (EuclideanSpace ℝ (Fin d))),
        ⨅ (_ : (Γ : Set _) ⊆ boxClosed (cellCorner x0 L m j) (L / m)),
        ⨅ (_ : Γ.Nonempty), ⨅ (_ : Γ.card ≤ n_fl n j),
        quantizationDistortion (dist_S j hj) (μ_j j) r Γ) <
        optQuantizationDistortion (dist_S j hj) (μ_j j) Set.univ r (n_fl n j) +
        ENNReal.ofReal (δ₀ * (n_fl n j : ℝ) ^ (-r / (d : ℝ))) := by
      rw [← optQuantizationDistortion_def, optQuantizationDistortion_mahalanobis_boxClosed_eq_univ
        (hS_pos j hj) (cellCorner x0 L m j) hs_pos hr.le (n_fl n j)]
      exact hlt
    by_contra hnone; push Not at hnone
    exact not_lt_of_ge (le_iInf fun Γ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦
      le_iInf fun h3 ↦ hnone Γ h1 h2 h3) hlt'
  choose Γ_j hΓ_sub hΓ_ne hΓ_card hΓ_lt using hcode
  let Γ : Finset (EuclideanSpace ℝ (Fin d)) :=
    I_pos.biUnion fun j ↦ if hj : j ∈ I_pos then Γ_j j hj else ∅
  have hΓ_j_sub : ∀ j (hj : j ∈ I_pos), Γ_j j hj ⊆ Γ := fun j hj a ha ↦
    Finset.mem_biUnion.mpr ⟨j, hj, by simpa [hj] using ha⟩
  have hΓ_ne_all : Γ.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hIpos_ne; exact (hΓ_ne j₀ hj₀).mono (hΓ_j_sub j₀ hj₀)
  have hΓ_U : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := fun a ha ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp ha) with ⟨j, hj, ha'⟩
    simp only [hj, ↓reduceDIte] at ha'
    exact hKenv_sub (hsub j (hIpos_sub hj) (hΓ_sub j hj ha'))
  have hΓ_card : Γ.card ≤ n := by
    have hle : ((∑ j ∈ I_pos, n_fl n j : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_sum]
      exact (Finset.sum_le_sum fun j hj ↦ Nat.floor_le (mul_nonneg hn_pos.le
        (hx_pos j hj).le)).trans_eq (by rw [← Finset.mul_sum, hx_sum, mul_one])
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j hj ↦ by
      simpa [hj] using hΓ_card j hj).trans (by exact_mod_cast hle))
  have hΓ_bound : bregmanQuantDistortion F (proxyMeasure P x0 L m) r Γ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) * ∑ j ∈ I_pos.attach, P (boxCell x0 L m j.1) *
        quantizationDistortion (dist_S j.1 j.2) (μ_j j.1) r (Γ_j j.1 j.2) := by
    rw [bregmanQuantDistortion_proxyMeasure_eq_sum F P x0 L m r hΓ_ne_all,
      ← Finset.sum_attach I_pos, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2)))), mul_assoc]
    exact mul_le_mul_right (step1_cell_bregman_le_mahalanobis hU hUconv hF hKenv_comp hKenv_sub
      hL hm (hsub j.1 (hIpos_sub j.2)) hr rfl (hS_pos j.1 j.2) (hΓ_ne j.1 j.2)
      (hΓ_sub j.1 j.2) (hΓ_j_sub j.1 j.2)) _
  let cell_hi (j : {j // j ∈ I_pos}) : ℝ := P.real (boxCell x0 L m j.1) *
    (realOptQuantizationDistortion (dist_S j.1 j.2) (μ_j j.1) Set.univ r (n_fl n j.1) +
      δ₀ * (n_fl n j.1 : ℝ) ^ (-r / (d : ℝ)))
  have hcell_nn : ∀ j : {j // j ∈ I_pos}, 0 ≤ cell_hi j := fun j ↦
    mul_nonneg measureReal_nonneg (add_nonneg (realOptQuantizationDistortion_nonneg _ _ _ _ _)
      (mul_nonneg hδ₀_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have hcell_le : ∀ j ∈ I_pos.attach, P (boxCell x0 L m j.1) *
      quantizationDistortion (dist_S j.1 j.2) (μ_j j.1) r (Γ_j j.1 j.2) ≤
      ENNReal.ofReal (cell_hi j) := fun j _ ↦ by
    have hopt_fin := optQuantizationDistortion_mahalanobis_lt_top (hS_pos j.1 j.2)
      (cellCorner x0 L m j.1) hs_pos hr.le (hn_floor j.1 j.2)
    refine (mul_le_mul_right (hΓ_lt j.1 j.2).le (P (boxCell x0 L m j.1))).trans_eq ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top P (boxCell x0 L m j.1)),
      ← measureReal_def, ← ENNReal.ofReal_toReal hopt_fin.ne, ← realOptQuantizationDistortion_def]
    rw [← ENNReal.ofReal_add (realOptQuantizationDistortion_nonneg _ _ _ _ _)
        (mul_nonneg hδ₀_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
      ← ENNReal.ofReal_mul measureReal_nonneg]
  have hreal_le : realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n ≤
      (2 : ℝ) ^ (-(r / 2)) * ∑ j ∈ I_pos.attach, cell_hi j := by
    rw [realBregmanOptQuantDistortion_def]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (Finset.sum_nonneg fun j _ ↦ hcell_nn j)) ((bregmanOptQuantDistortion_le_of_subset F
        (proxyMeasure P x0 L m) U r hΓ_U hΓ_ne_all hΓ_card).trans (hΓ_bound.trans
        ((mul_le_mul_right (Finset.sum_le_sum hcell_le) _).trans_eq ?_)))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hcell_nn j),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
  have hscale : (n : ℝ) ^ (r / (d : ℝ)) *
      ((2 : ℝ) ^ (-(r / 2)) * ∑ j ∈ I_pos.attach, cell_hi j) = upper n := by
    rw [mul_left_comm, Finset.mul_sum]
    refine congrArg ((2 : ℝ) ^ (-(r / 2)) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hnj_pos : (0 : ℝ) < (n_fl n j.1 : ℕ) := by exact_mod_cast hn_floor j.1 j.2
    dsimp only [cell_hi]
    rw [neg_div, Real.rpow_neg hnj_pos.le, Real.div_rpow hn_pos.le hnj_pos.le]
    field_simp [(Real.rpow_pos_of_pos hnj_pos (r / (d : ℝ))).ne']
  exact (mul_le_mul_of_nonneg_left hreal_le (Real.rpow_nonneg hn_pos.le _)).trans_eq hscale

/-- **Step 1 (Proxy Upper Bound)**: asymptotic `limsup` upper bound for the piecewise-uniform
proxy measure `P_m = proxyMeasure P x0 L m` in terms of `S_j^+ = hessianMatrix F (cellCenter j) +
ε_m • 1`. -/
theorem tendsto_limsup_proxy_bregmanOptQuantDistortion_le {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U K K_env : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (hKbox : K ⊆ boxClosed x0 L) {m : ℕ} (hm : 1 ≤ m)
    (hsub : ∀ j ∈ activeIdx K x0 L m, boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env) :
    let ε_m := hessianModulus F K_env (Real.sqrt d * (L / m))
    let S_plus := fun j : Fin d → Fin m ↦
      hessianMatrix F (cellCenter x0 L m j) + ε_m • (1 : Matrix (Fin d) (Fin d) ℝ)
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n) atTop ≤
      (2 : ℝ) ^ (-(r / 2)) * hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (L / (m : ℝ)) ^ r * (∑ j ∈ activeIdx K x0 L m,
          (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
            (S_plus j).det ^ (r / (2 * ((d : ℝ) + r)))) ^ (((d : ℝ) + r) / (d : ℝ)) := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
      realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, Filter.eventually_map.mpr (Eventually.of_forall
      fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (realBregmanOptQuantDistortion_nonneg _ _ _ _ _))⟩
  exact le_of_forall_pos_le_add fun η hη ↦ Filter.limsup_le_of_le hcobdd
    (step1_eventually_le_rhs hd hr hU hUconv hF hPos hKenv_comp hKenv_sub P hPac hPK
      x0 hL hKbox hm hsub η hη)

private lemma contractedBox_mahalanobis_le_bregman {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U K_env : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    {j : Fin d → Fin m} (hbox : boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env)
    {S_j : Matrix (Fin d) (Fin d) ℝ}
    (hS_eq : S_j = hessianMatrix F (cellCenter x0 L m j) -
      hessianModulus F K_env (Real.sqrt d * (L / m)) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hSj : S_j.PosDef) {ϖ η : ℝ} (hϖ : 0 < ϖ) (hs_ϖ : 0 < L / m - 2 * ϖ)
    (hη1 : η < 1) {γ_j : Finset (EuclideanSpace ℝ (Fin d))} (hγ_ne : γ_j.Nonempty)
    (hγ_fr : (γ_j : Set _) ⊆ frontier (contractedBox (cellCorner x0 L m j) (L / m) ϖ))
    (hfw : ∀ ξ ∈ contractedBox (cellCorner x0 L m j) (L / m) ϖ,
      ∀ x ∈ U \ interior (boxClosed (cellCorner x0 L m j) (L / m)),
        ∃ a ∈ γ_j, bregmanDiv F ξ a ≤ bregmanDiv F ξ x)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓU : (Γ : Set _) ⊆ U) (hΓ_ne : Γ.Nonempty)
    [DecidablePred (· ∈ interior (boxClosed (cellCorner x0 L m j) (L / m)))]
    {β_j : ℕ} (hβ1 : 1 ≤ β_j)
    (hcard_le : (Γ.filter (· ∈ interior (boxClosed (cellCorner x0 L m j) (L / m))) ∪ γ_j).card ≤
      β_j)
    (hbd : (1 - η) * hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        S_j.det ^ (r / (2 * (d : ℝ))) ≤
      (β_j : ℝ) ^ (r / (d : ℝ)) * realOptQuantizationDistortion
        (mahalanobisDist S_j hSj.posSemidef) (unitCubeMeasure d) Set.univ r β_j) :
    ENNReal.ofReal ((1 - η) * ((L / (m : ℝ)) ^ d)⁻¹ * (L / m - 2 * ϖ) ^ ((d : ℝ) + r) *
        (2 : ℝ) ^ (-(r / 2)) *
        hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r) *
        ENNReal.ofReal (P.real (boxCell x0 L m j) * S_j.det ^ (r / (2 * (d : ℝ))) *
          (β_j : ℝ) ^ (-r / (d : ℝ))) ≤
      P (boxCell x0 L m j) *
        bregmanQuantDistortion F (boxUniformMeasure (cellCorner x0 L m j) (L / m)) r Γ := by
  let s : ℝ := L / m; let s_ϖ : ℝ := s - 2 * ϖ
  have hs_pos : 0 < s := div_pos hL (by exact_mod_cast hm)
  have h1η : 0 ≤ 1 - η := by linarith
  let Q_r := hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r
  have hQ_pos : 0 < Q_r := hypercubeConstant_pos hd
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) (fun _ h ↦ norm_eq_zero.mp h) hr
  let dist_S := mahalanobisDist S_j hSj.posSemidef
  let c_ϖ := cellCorner x0 L m j + WithLp.toLp 2 fun _ ↦ ϖ
  let μ_ϖ := boxUniformMeasure c_ϖ s_ϖ; let μ_j := boxUniformMeasure (cellCorner x0 L m j) s
  let Γ_j := Γ.filter (· ∈ interior (boxClosed (cellCorner x0 L m j) s)) ∪ γ_j
  have hΓj_ne : Γ_j.Nonempty := hγ_ne.mono Finset.subset_union_right
  have hΓj_box : (Γ_j : Set _) ⊆ boxClosed (cellCorner x0 L m j) s := fun a ha ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with ha_f | ha_γ
    · exact interior_subset (Finset.mem_filter.mp ha_f).2
    · exact frontier_contractedBox_subset_boxClosed _ s hϖ.le (hγ_fr ha_γ)
  have hpt_le : ∀ ξ ∈ contractedBox (cellCorner x0 L m j) s ϖ,
      ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) * (Γ_j.inf' hΓj_ne fun a ↦ dist_S ξ a) ^ r ≤
        (Γ.inf' hΓ_ne fun a ↦ bregmanSqrtDist F ξ a) ^ r := fun ξ hξ_con ↦ by
    rw [show ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) = ENNReal.ofReal (Real.sqrt (1 / 2)) ^ r by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hr.le, two_rpow_neg_half_rpow],
      ← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    refine ENNReal.rpow_le_rpow ?_ hr.le
    obtain ⟨b, hb, hb_min⟩ := Finset.exists_mem_eq_inf' hΓj_ne (fun x ↦ bregmanDiv F ξ x)
    obtain ⟨a, ha, ha_min⟩ := Finset.exists_mem_eq_inf' hΓ_ne (fun x ↦ bregmanSqrtDist F ξ x)
    have hdiv_le : bregmanDiv F ξ b ≤ bregmanDiv F ξ a := by
      rw [← hb_min]
      exact (bregman_inf'_filter_interior_le hγ_ne hfw hΓU hΓ_ne hξ_con).trans
        (Finset.inf'_le (fun x ↦ bregmanDiv F ξ x) ha)
    have hmah_le := half_mahalanobis_sub_le_bregmanDiv hU hUconv hF hKenv_comp hKenv_sub
      hL.le hm hbox (contractedBox_subset_boxClosed _ s hϖ.le hξ_con) (hΓj_box hb)
    rw [← hS_eq] at hmah_le
    refine (mul_le_mul_right (Finset.inf'_le (fun x ↦ dist_S ξ x) hb) _).trans ?_
    dsimp only [dist_S]
    rw [mahalanobisDist_eq_ofReal_sqrt_inner, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ha_min, bregmanSqrtDist_def]
    exact ENNReal.ofReal_le_ofReal (((Real.sqrt_mul (by norm_num) _).symm.trans_le
      (Real.sqrt_le_sqrt hmah_le)).trans (Real.sqrt_le_sqrt hdiv_le))
  have h1 : ENNReal.ofReal (s_ϖ ^ d) * quantizationDistortion dist_S μ_ϖ r Γ_j =
      ∫⁻ ξ in contractedBox (cellCorner x0 L m j) s ϖ,
        (Γ_j.inf' hΓj_ne fun a ↦ dist_S ξ a) ^ r ∂volume := by
    dsimp only [μ_ϖ, s_ϖ, s]
    rw [quantizationDistortion_of_nonempty _ _ _ hΓj_ne,
      boxUniformMeasure_eq_smul_volume_restrict c_ϖ hs_ϖ, lintegral_smul_measure, smul_eq_mul,
      ← contractedBox_def, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs_ϖ.le d),
      mul_inv_cancel₀ (pow_ne_zero d hs_ϖ.ne'), ENNReal.ofReal_one, one_mul]
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) *
      ∫⁻ ξ in contractedBox (cellCorner x0 L m j) s ϖ,
        (Γ_j.inf' hΓj_ne fun a ↦ dist_S ξ a) ^ r ∂volume ≤
      ∫⁻ ξ in boxClosed (cellCorner x0 L m j) s,
        (Γ.inf' hΓ_ne fun a ↦ bregmanSqrtDist F ξ a) ^ r ∂volume := by
    have hmeas : Measurable fun ξ ↦ (Γ_j.inf' hΓj_ne fun a ↦ dist_S ξ a) ^ r := by
      refine (measurable_finset_inf' hΓj_ne fun a _ ↦ ?_).pow_const r
      simp_rw [dist_S, mahalanobisDist_apply]
      exact ((Seminorm.continuous_of_finiteDimensional (mahalanobisSeminorm S_j
        hSj.posSemidef)).comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
    rw [← lintegral_const_mul _ hmeas]
    exact (setLIntegral_mono' (isClosed_contractedBox _ _ _).measurableSet hpt_le).trans
      (lintegral_mono_set (contractedBox_subset_boxClosed _ s hϖ.le))
  have hint_con : ENNReal.ofReal ((s ^ d)⁻¹ * s_ϖ ^ d * (2 : ℝ) ^ (-(r / 2))) *
      quantizationDistortion dist_S μ_ϖ r Γ_j ≤ bregmanQuantDistortion F μ_j r Γ := by
    calc ENNReal.ofReal ((s ^ d)⁻¹ * s_ϖ ^ d * (2 : ℝ) ^ (-(r / 2))) *
        quantizationDistortion dist_S μ_ϖ r Γ_j
      _ = ENNReal.ofReal (s ^ d)⁻¹ * (ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) *
          (ENNReal.ofReal (s_ϖ ^ d) * quantizationDistortion dist_S μ_ϖ r Γ_j)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ ENNReal.ofReal (s ^ d)⁻¹ * ∫⁻ ξ in boxClosed (cellCorner x0 L m j) s,
          (Γ.inf' hΓ_ne fun a ↦ bregmanSqrtDist F ξ a) ^ r ∂volume := by
        rw [h1]; exact mul_le_mul_right h2 _
      _ = bregmanQuantDistortion F μ_j r Γ := by
        dsimp only [μ_j, s]
        rw [bregmanQuantDistortion_def, quantizationDistortion_of_nonempty _ _ _ hΓ_ne,
          boxUniformMeasure_eq_smul_volume_restrict (cellCorner x0 L m j) hs_pos,
          lintegral_smul_measure, smul_eq_mul]
  have hβ_pos : (0 : ℝ) < β_j := by exact_mod_cast hβ1
  have hopt_low : ENNReal.ofReal ((1 - η) * Q_r * S_j.det ^ (r / (2 * (d : ℝ))) *
      (β_j : ℝ) ^ (-r / (d : ℝ))) ≤
      optQuantizationDistortion dist_S (unitCubeMeasure d) Set.univ r β_j := by
    have hmul : (1 - η) * Q_r * S_j.det ^ (r / (2 * (d : ℝ))) * (β_j : ℝ) ^ (-r / (d : ℝ)) ≤
        realOptQuantizationDistortion dist_S (unitCubeMeasure d) Set.univ r β_j := by
      have h1_eq : ((β_j : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion dist_S (unitCubeMeasure d) Set.univ r β_j) *
          (β_j : ℝ) ^ (-r / (d : ℝ)) =
          realOptQuantizationDistortion dist_S (unitCubeMeasure d) Set.univ r β_j := by
        rw [mul_comm ((β_j : ℝ) ^ (r / (d : ℝ))), mul_assoc, ← Real.rpow_add hβ_pos,
          neg_div, add_neg_cancel, Real.rpow_zero, mul_one]
      exact (mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hβ_pos.le _)).trans_eq h1_eq
    rw [realOptQuantizationDistortion_def] at hmul
    exact (ENNReal.ofReal_le_ofReal hmul).trans ENNReal.ofReal_toReal_le
  have hq_ge : ENNReal.ofReal (s_ϖ ^ r) *
      optQuantizationDistortion dist_S (unitCubeMeasure d) Set.univ r β_j ≤
      quantizationDistortion dist_S μ_ϖ r Γ_j := by
    rw [← optQuantizationDistortion_mahalanobisDist_boxUniformMeasure
      S_j hSj.posSemidef c_ϖ hs_ϖ hr.le β_j]
    exact optQuantizationDistortion_le_of_subset _ _ _ r (Set.subset_univ _) hΓj_ne hcard_le
  have hcomb := (mul_le_mul_right ((mul_le_mul_right hopt_low _).trans hq_ge)
    (ENNReal.ofReal ((s ^ d)⁻¹ * s_ϖ ^ d * (2 : ℝ) ^ (-(r / 2))))).trans hint_con
  refine le_trans ?_ (mul_le_mul_right hcomb (P (boxCell x0 L m j)))
  conv_rhs =>
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (boxCell x0 L m j)), ← measureReal_def]
  have hSdet_nn : 0 ≤ S_j.det := hSj.det_pos.le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul measureReal_nonneg]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.rpow_add hs_ϖ, Real.rpow_natCast]; ring

/-- **Steps 2–4 (Proxy Lower Bound)**: asymptotic `liminf` lower bound for the piecewise-uniform
proxy measure `P_m = proxyMeasure P x0 L m` in terms of `S_j^- = hessianMatrix F (cellCenter j) -
ε_m • 1` whenever each `S_j^-` is positive definite. -/
theorem le_liminf_proxy_bregmanOptQuantDistortion {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U K K_env : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (hKbox : K ⊆ boxClosed x0 L) {m : ℕ} (hm : 1 ≤ m)
    (hsub : ∀ j ∈ activeIdx K x0 L m, boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env)
    (hS_sub_pos : ∀ j ∈ activeIdx K x0 L m, (hessianMatrix F (cellCenter x0 L m j) -
      hessianModulus F K_env (Real.sqrt d * (L / m)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef) :
    let ε_m := hessianModulus F K_env (Real.sqrt d * (L / m))
    let S_minus := fun j : Fin d → Fin m ↦
      hessianMatrix F (cellCenter x0 L m j) - ε_m • (1 : Matrix (Fin d) (Fin d) ℝ)
    (2 : ℝ) ^ (-(r / 2)) * hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (L / (m : ℝ)) ^ r * (∑ j ∈ activeIdx K x0 L m,
          (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
            (S_minus j).det ^ (r / (2 * ((d : ℝ) + r)))) ^ (((d : ℝ) + r) / (d : ℝ)) ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n) atTop := by
  classical
  intro ε_m S_minus
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let s : ℝ := L / m; have hs_pos : 0 < s := div_pos hL (by exact_mod_cast hm)
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hFconv : ConvexOn ℝ U F :=
    (strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos).convexOn
  have hPbox : P (boxClosed x0 L)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hKbox) hPK
  have : IsFiniteMeasure (proxyMeasure P x0 L m) := by
    have := isProbabilityMeasure_proxyMeasure hPac hL hPbox hm; infer_instance
  let I_pos := posIdx P x0 L m
  have hIpos_ne : I_pos.Nonempty := posIdx_nonempty hPac hL hPbox hm
  have hIpos_sub : I_pos ⊆ activeIdx K x0 L m := posIdx_subset_activeIdx hPK x0 L m
  have hS_pos : ∀ j ∈ I_pos, (S_minus j).PosDef := fun j hj ↦ hS_sub_pos j (hIpos_sub hj)
  have hP_pos : ∀ j ∈ I_pos, 0 < P.real (boxCell x0 L m j) := fun j hj ↦ by
    rw [measureReal_def]; exact ENNReal.toReal_pos (mem_posIdx_iff.mp hj).ne' (measure_ne_top P _)
  let dist_S (j : Fin d → Fin m) (hj : j ∈ I_pos) :=
    mahalanobisDist (S_minus j) (hS_pos j hj).posSemidef
  let μ_j (j : Fin d → Fin m) := boxUniformMeasure (cellCorner x0 L m j) s
  let p_exp : ℝ := (d : ℝ) / ((d : ℝ) + r); let q_exp : ℝ := ((d : ℝ) + r) / (d : ℝ)
  let Q_r := hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r
  have hQ_pos : 0 < Q_r := hypercubeConstant_pos hd
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) (fun _ h ↦ norm_eq_zero.mp h) hr
  let sum_det : ℝ := ∑ j ∈ activeIdx K x0 L m,
    (P.real (boxCell x0 L m j)) ^ p_exp * (S_minus j).det ^ (r / (2 * ((d : ℝ) + r)))
  have hsum_eq_pos : sum_det = ∑ j ∈ I_pos,
      (P.real (boxCell x0 L m j) * (S_minus j).det ^ (r / (2 * (d : ℝ)))) ^ p_exp :=
    sum_active_eq_sum_pos hd hr hPK x0 L S_minus hS_pos
  have hsum_nn : 0 ≤ sum_det := by
    rw [hsum_eq_pos]
    exact Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg
      (mul_nonneg (hP_pos j hj).le (Real.rpow_nonneg (hS_pos j hj).det_pos.le _)) _
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
      realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n) :=
    Filter.IsCoboundedUnder.of_frequently_le (step1_eventually_le_rhs hd hr hU hUconv hF hPos
      hKenv_comp hKenv_sub P hPac hPK x0 hL hKbox hm hsub 1 zero_lt_one).frequently
  have hPosOp : ∀ y ∈ K_env, ∀ v ≠ 0, 0 < ⟪hessianOp F y v, v⟫_ℝ := fun y hy ↦
    (posDef_hessianMatrix_iff hU hFd (hKenv_sub hy)
      (differentiableAt_gradient_of_contDiffOn hU hF (hKenv_sub hy))).mp (hPos y (hKenv_sub hy))
  have hvarpi_bound : ∀ ϖ : ℝ, 0 < ϖ → ϖ < s / 2 → ∀ η : ℝ, 0 < η → η < 1 →
      (1 - η) * (s ^ d)⁻¹ * (s - 2 * ϖ) ^ ((d : ℝ) + r) * (2 : ℝ) ^ (-(r / 2)) *
        Q_r * sum_det ^ q_exp ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n) atTop := by
    intro ϖ hϖ hϖs η _ hη1
    have h1η : 0 ≤ 1 - η := by linarith
    let s_ϖ : ℝ := s - 2 * ϖ; have hs_ϖ : 0 < s_ϖ := by linarith
    obtain ⟨γ, ν, _, hγ_spec⟩ := exists_uniform_bregman_firewall hd hU hUconv hF hFconv
      hKenv_comp hKenv_sub hPosOp hs_pos hϖ hϖs.le
    have hK0_ex : ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ j (hj : j ∈ I_pos), ∀ k ≥ K₀,
        (1 - η) * Q_r * (S_minus j).det ^ (r / (2 * (d : ℝ))) ≤ (k : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion (dist_S j hj) (unitCubeMeasure d) Set.univ r k := by
      have hev_all : ∀ᶠ k : ℕ in atTop, ∀ j ∈ I_pos.attach,
          (1 - η) * (Q_r * (S_minus j.1).det ^ (r / (2 * (d : ℝ)))) ≤ (k : ℝ) ^ (r / (d : ℝ)) *
            realOptQuantizationDistortion (dist_S j.1 j.2) (unitCubeMeasure d) Set.univ r k := by
        rw [Finset.eventually_all]; intro j _
        exact (tendsto_realOptQuantizationDistortion_mahalanobis_unitCube hd (hS_pos j.1 j.2)
          hr).eventually (Ici_mem_nhds (mul_lt_of_lt_one_left (mul_pos hQ_pos
            (Real.rpow_pos_of_pos (hS_pos j.1 j.2).det_pos _)) (by linarith)))
      obtain ⟨K₀, hK₀⟩ := (hev_all.and (eventually_ge_atTop 1)).exists_forall_of_atTop
      exact ⟨max 1 K₀, le_max_left 1 _, fun j hj k hk ↦ by
        simpa only [mul_assoc] using (hK₀ k ((le_max_right 1 K₀).trans hk)).1 ⟨j, hj⟩
          (Finset.mem_attach _ _)⟩
    obtain ⟨K₀, hK0_1, hK0_bound⟩ := hK0_ex
    let C_pts : ℝ := (I_pos.card : ℝ) * ((K₀ : ℝ) + (ν : ℝ))
    have hC_nn : 0 ≤ C_pts := by positivity
    let pre_c : ℝ := (1 - η) * (s ^ d)⁻¹ * s_ϖ ^ ((d : ℝ) + r) * (2 : ℝ) ^ (-(r / 2)) *
      Q_r * sum_det ^ q_exp
    have hpre_nn : 0 ≤ pre_c := by positivity
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + C_pts)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 + C_pts / (n : ℝ))⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
      rw [add_zero, inv_one] at h1
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp [hn_pos.ne']
    have htend_factor : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / ((n : ℝ) + C_pts)) ^ (r / (d : ℝ)) * pre_c) atTop (𝓝 pre_c) := by
      simpa using (hdiv.rpow_const (p := r / (d : ℝ)) (Or.inl one_ne_zero)).mul_const pre_c
    have hev_g_le : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) / ((n : ℝ) + C_pts)) ^ (r / (d : ℝ)) * pre_c ≤ (n : ℝ) ^ (r / (d : ℝ)) *
          realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n := by
      filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hn⟩] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlow_opt : ENNReal.ofReal (((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) * pre_c) ≤
          bregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n := by
        rw [bregmanOptQuantDistortion_def, optQuantizationDistortion_def]
        refine le_iInf fun Γ ↦ le_iInf fun hΓU ↦ le_iInf fun hΓ_ne ↦ le_iInf fun hΓ_card ↦ ?_
        let F_cell (j : Fin d → Fin m) :=
          Γ.filter (· ∈ interior (boxClosed (cellCorner x0 L m j) s))
        let β_j (j : Fin d → Fin m) : ℕ := max K₀ ((F_cell j).card + ν)
        have hint_sub : ∀ j, interior (boxClosed (cellCorner x0 L m j) s) ⊆ boxCell x0 L m j := by
          intro j ξ hξ i; rw [interior_boxClosed_eq] at hξ; have hξi := hξ i
          simp only [cellCorner_apply, s, Set.mem_Ioo, Set.mem_Ico] at hξi ⊢; push_cast
          exact ⟨hξi.1.le, by linarith [hξi.2]⟩
        have hsum_β_le : ∑ j ∈ I_pos, (β_j j : ℝ) ≤ (n : ℝ) + C_pts := by
          have hdisj : (I_pos : Set (Fin d → Fin m)).PairwiseDisjoint F_cell := by
            intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro a ha1 ha2
            simp only [F_cell, Finset.mem_filter] at ha1 ha2
            exact Set.disjoint_left.mp (pairwiseDisjoint_boxCell x0 L m
              (Set.mem_univ j₁) (Set.mem_univ j₂) hne) (hint_sub j₁ ha1.2) (hint_sub j₂ ha2.2)
          have hfilt_le : ∑ j ∈ I_pos, (F_cell j).card ≤ n := by
            rw [← Finset.card_biUnion hdisj]
            exact (Finset.card_le_card fun a ha ↦ by
              rcases Finset.mem_biUnion.mp ha with ⟨j, _, ha'⟩
              exact (Finset.mem_filter.mp ha').1).trans hΓ_card
          have hnat : ∑ j ∈ I_pos, β_j j ≤ n + I_pos.card * (K₀ + ν) := by
            have hβ_le : ∀ j, β_j j ≤ (F_cell j).card + (K₀ + ν) := fun j ↦
              max_le (by omega) (by omega)
            refine (Finset.sum_le_sum fun j _ ↦ hβ_le j).trans ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
            exact Nat.add_le_add_right hfilt_le _
          dsimp only [C_pts]; exact_mod_cast hnat
        let a (j : Fin d → Fin m) : ℝ :=
          P.real (boxCell x0 L m j) * (S_minus j).det ^ (r / (2 * (d : ℝ)))
        let b (j : Fin d → Fin m) : ℝ := (β_j j : ℝ)
        have ha_nn : ∀ j ∈ I_pos, 0 ≤ a j := fun j hj ↦
          mul_nonneg (hP_pos j hj).le (Real.rpow_nonneg (hS_pos j hj).det_pos.le _)
        have hb_pos : ∀ j ∈ I_pos, 0 < b j := fun j _ ↦
          Nat.cast_pos.mpr (hK0_1.trans (le_max_left _ _))
        have hrev := finset_sum_rpow_le_reverse_holder I_pos ha_nn hb_pos hd_pos hr
        rw [show ∑ j ∈ I_pos, a j ^ p_exp = sum_det from hsum_eq_pos.symm] at hrev
        have hB_pos : 0 < (n : ℝ) + C_pts := add_pos_of_pos_of_nonneg hn_pos hC_nn
        have hrev2 : ((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) * sum_det ^ q_exp ≤
            ∑ j ∈ I_pos, a j * b j ^ (-r / (d : ℝ)) := by
          have h2 := mul_le_mul_of_nonneg_left (hrev.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Finset.sum_nonneg fun j hj ↦ (hb_pos j hj).le) hsum_β_le
              (div_nonneg hr.le hd_pos.le))
            (Finset.sum_nonneg fun j hj ↦ mul_nonneg (ha_nn j hj)
              (Real.rpow_nonneg (hb_pos j hj).le _))))
            (Real.rpow_nonneg hB_pos.le (-r / (d : ℝ)))
          rwa [mul_left_comm, show ((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) *
            ((n : ℝ) + C_pts) ^ (r / (d : ℝ)) = 1 by
              rw [← Real.rpow_add hB_pos, neg_div, neg_add_cancel, Real.rpow_zero], mul_one] at h2
        let const_pref : ℝ :=
          (1 - η) * (s ^ d)⁻¹ * s_ϖ ^ ((d : ℝ) + r) * (2 : ℝ) ^ (-(r / 2)) * Q_r
        have hpref_nn : 0 ≤ const_pref := by positivity
        rw [← bregmanQuantDistortion_def,
          bregmanQuantDistortion_proxyMeasure_eq_sum F P x0 L m r hΓ_ne]
        calc ENNReal.ofReal (((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) * pre_c)
          _ = ENNReal.ofReal (const_pref * (((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) *
              sum_det ^ q_exp)) :=
            congrArg ENNReal.ofReal (by dsimp only [pre_c, const_pref]; ring)
          _ ≤ ENNReal.ofReal (const_pref * ∑ j ∈ I_pos, a j * b j ^ (-r / (d : ℝ))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrev2 hpref_nn)
          _ = ∑ j ∈ I_pos.attach, ENNReal.ofReal const_pref *
              ENNReal.ofReal (a j.1 * b j.1 ^ (-r / (d : ℝ))) := by
            rw [ENNReal.ofReal_mul hpref_nn, ENNReal.ofReal_sum_of_nonneg fun j hj ↦
                mul_nonneg (ha_nn j hj) (Real.rpow_nonneg (hb_pos j hj).le _),
              Finset.mul_sum, ← Finset.sum_attach I_pos]
          _ ≤ ∑ j ∈ I_pos.attach,
              P (boxCell x0 L m j.1) * bregmanQuantDistortion F (μ_j j.1) r Γ :=
            Finset.sum_le_sum fun j _ ↦ by
              obtain ⟨hγ_ne, hγ_card, hγ_fr, hfw⟩ :=
                hγ_spec (cellCorner x0 L m j.1) (hsub j.1 (hIpos_sub j.2))
              exact contractedBox_mahalanobis_le_bregman hd hr hU hUconv hF hKenv_comp hKenv_sub
                P hL hm (hsub j.1 (hIpos_sub j.2)) rfl (hS_pos j.1 j.2) hϖ hs_ϖ hη1
                hγ_ne hγ_fr hfw hΓU hΓ_ne (hK0_1.trans (le_max_left _ _))
                ((Finset.card_union_le _ _).trans (by rw [hγ_card]; exact le_max_right _ _))
                (hK0_bound j.1 j.2 (β_j j.1) (le_max_left _ _))
          _ = ∑ j ∈ I_pos, P (boxCell x0 L m j) * bregmanQuantDistortion F (μ_j j) r Γ :=
            Finset.sum_attach I_pos (fun j ↦
              P (boxCell x0 L m j) * bregmanQuantDistortion F (μ_j j) r Γ)
      have htop_breg := bregmanOptQuantDistortion_proxy_lt_top hU hF hKenv_comp hKenv_sub
        ⟨cellCenter x0 L m hIpos_ne.choose, hsub _ (hIpos_sub hIpos_ne.choose_spec)
          (cellCenter_mem_boxClosed x0 hL.le hm _)⟩
        (proxyMeasure_compl_eq_zero hPK x0 hL hm hsub) hr.le hn
      have hreal_low : ((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) * pre_c ≤
          realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n := by
        rw [realBregmanOptQuantDistortion_def]
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
          (hlow_opt.trans_eq (ENNReal.ofReal_toReal htop_breg.ne).symm)
      have hfac : ((n : ℝ) / ((n : ℝ) + C_pts)) ^ (r / (d : ℝ)) =
          (n : ℝ) ^ (r / (d : ℝ)) * ((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) := by
        rw [Real.div_rpow hn_pos.le (add_pos_of_pos_of_nonneg hn_pos hC_nn).le, div_eq_mul_inv,
          ← Real.rpow_neg (add_pos_of_pos_of_nonneg hn_pos hC_nn).le, neg_div]
      rw [hfac, mul_assoc]
      exact mul_le_mul_of_nonneg_left hreal_low (Real.rpow_nonneg hn_pos.le (r / (d : ℝ)))
    have hbdd_g : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + C_pts)) ^ (r / (d : ℝ)) * pre_c) :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg
        (div_nonneg (Nat.cast_nonneg n) (add_nonneg (Nat.cast_nonneg n) hC_nn)) _) hpre_nn)⟩
    exact htend_factor.liminf_eq.symm.trans_le (Filter.liminf_le_liminf hev_g_le hbdd_g hcobdd)
  have hϖ_only : ∀ ϖ : ℝ, 0 < ϖ → ϖ < s / 2 →
      (s ^ d)⁻¹ * (s - 2 * ϖ) ^ ((d : ℝ) + r) * (2 : ℝ) ^ (-(r / 2)) * Q_r * sum_det ^ q_exp ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n) atTop := by
    intro ϖ hϖ hϖs
    have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hη_tend : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * (s ^ d)⁻¹ *
        (s - 2 * ϖ) ^ ((d : ℝ) + r) * (2 : ℝ) ^ (-(r / 2)) * Q_r * sum_det ^ q_exp)
        atTop (𝓝 ((s ^ d)⁻¹ * (s - 2 * ϖ) ^ ((d : ℝ) + r) * (2 : ℝ) ^ (-(r / 2)) *
          Q_r * sum_det ^ q_exp)) := by
      simpa using ((((h1.mul_const _).mul_const _).mul_const _).mul_const _).mul_const _
    exact le_of_tendsto hη_tend (Eventually.of_forall fun k ↦
      hvarpi_bound ϖ hϖ hϖs (1 / ((k : ℝ) + 2)) (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]))
  have h_lim_ϖ : Tendsto (fun k : ℕ ↦ (s ^ d)⁻¹ * (s - 2 * ((s / 2) / ((k : ℝ) + 2))) ^
      ((d : ℝ) + r) * (2 : ℝ) ^ (-(r / 2)) * Q_r * sum_det ^ q_exp)
      atTop (𝓝 ((2 : ℝ) ^ (-(r / 2)) * Q_r * s ^ r * sum_det ^ q_exp)) := by
    have h0 : Tendsto (fun k : ℕ ↦ s - 2 * ((s / 2) / ((k : ℝ) + 2))) atTop (𝓝 (s - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    rw [mul_zero, sub_zero] at h0
    have hrpow := h0.rpow_const (p := (d : ℝ) + r) (Or.inl hs_pos.ne')
    have hlim_val : (s ^ d)⁻¹ * s ^ ((d : ℝ) + r) * (2 : ℝ) ^ (-(r / 2)) * Q_r * sum_det ^ q_exp =
        (2 : ℝ) ^ (-(r / 2)) * Q_r * s ^ r * sum_det ^ q_exp := by
      rw [Real.rpow_add hs_pos, Real.rpow_natCast,
        show (s ^ d)⁻¹ * (s ^ d * s ^ r) = s ^ r by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hs_pos.ne'), one_mul]]; ring
    rw [← hlim_val]
    exact (((tendsto_const_nhds.mul hrpow).mul_const _).mul_const _).mul_const _
  exact le_of_tendsto h_lim_ϖ (Eventually.of_forall fun k ↦
    hϖ_only ((s / 2) / ((k : ℝ) + 2)) (by positivity)
      (div_lt_self (half_pos hs_pos) (by linarith [Nat.cast_nonneg (α := ℝ) k])))

end ProxyAsymptotics

end Papers.arxiv_2604_02354

end
