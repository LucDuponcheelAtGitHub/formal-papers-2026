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

public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import Papers.arxiv_2604_02354.BregmanDefs
public import Papers.arxiv_2604_02354.VoronoiHessian
public import Papers.arxiv_2604_02354.ZadorBregman
public import Papers.arxiv_2604_02354.ZadorBregmanStep5

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Convex `C^2` Bregman Zador Upper-Bound Corollary (`Corollary 5.1`)

Formalizes Corollary 5.1 (`Zador_Article.tex:2408-2444`) of Boutoille and Pagès (*Zador Theorem for
optimal quantization with respect to Bregman divergences*, `arXiv:2604.02354`): when `F : U → ℝ` is
convex and `C^2` on a nonempty open convex set `U` with bounded Hessian operator norm (without
assuming strict convexity or positive definiteness of `∇²F`), quadratic regularization
`F_ε(x) = F(x) + ε ‖x‖^2` and dominated convergence as `ε ↓ 0` yield the asymptotic upper bound
`limsup_{n → ∞} n^(1/d) * e_{r,n}(P, U, φ_F) ≤ Q_r(φ_F, P)^(1/r)`.
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

section ConvexUpperBoundCorollary

variable {d : ℕ}

private lemma gradient_add_eps_norm_sq {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    (ε : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    gradient (fun y ↦ F y + ε * ‖y‖ ^ 2) x = gradient F x + (2 * ε) • x := by
  have hFat : DifferentiableAt ℝ F x := hFd.differentiableAt (hU.mem_nhds hx)
  have hqat : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x :=
    (((contDiff_norm_sq ℝ).of_le (le_top : (2 : WithTop ℕ∞) ≤ ⊤)).differentiable two_ne_zero) x
  have hq_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    have hg := hqat.hasGradientAt
    have hval : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
      simpa using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x
    rwa [hval] at hg
  have hsum : HasGradientAt (fun y ↦ F y + ε * ‖y‖ ^ 2) (gradient F x + ε • ((2 : ℝ) • x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hasGradientAt_iff_hasFDerivAt.mp hFat.hasGradientAt
    have h2 := (hasGradientAt_iff_hasFDerivAt.mp hq_grad).const_mul ε
    convert h1.add h2 using 1
    ext v; simp
  rw [hsum.gradient, smul_smul, mul_comm ε 2]

private lemma hessianOp_add_eps_norm_sq {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (ε : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    hessianOp (fun y ↦ F y + ε * ‖y‖ ^ 2) x =
      hessianOp F x + (2 * ε) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hev : gradient (fun y ↦ F y + ε * ‖y‖ ^ 2) =ᶠ[𝓝 x]
      fun y ↦ gradient F y + ((2 * ε) • ContinuousLinearMap.id ℝ _) y :=
    (hU.eventually_mem hx).mono fun y hy ↦ by
      simp [gradient_add_eps_norm_sq hU hFd ε hy]
  have hg_diff : DifferentiableAt ℝ (gradient F) x :=
    ((hF.contDiffAt (hU.mem_nhds hx)).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [hessianOp_def, hev.fderiv_eq]
  exact (hg_diff.hasFDerivAt.add
    (((2 * ε) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt)).fderiv

private lemma hessianMatrix_add_eps_norm_sq {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (ε : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    hessianMatrix (fun y ↦ F y + ε * ‖y‖ ^ 2) x =
      hessianMatrix F x + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [hessianMatrix_def, hessianOp_add_eps_norm_sq hU hF ε hx, map_add, map_smul,
    ← hessianMatrix_def]
  congr 2
  exact map_one (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm

private lemma posDef_hessianMatrix_add_eps {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hFconv : ConvexOn ℝ U F) {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    (hessianMatrix (fun y ↦ F y + ε * ‖y‖ ^ 2) x).PosDef := by
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hFk_C2 : ContDiffOn ℝ 2 (fun y ↦ F y + ε * ‖y‖ ^ 2) U :=
    hF.add ((contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn)
  rw [posDef_hessianMatrix_iff hU (hFk_C2.differentiableOn two_ne_zero) hx
    (differentiableAt_gradient_of_contDiffOn hU hFk_C2 hx)]
  intro v hv
  rw [hessianOp_add_eps_norm_sq hU hF ε hx, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hnn : 0 ≤ ⟪hessianOp F x v, v⟫_ℝ := by
    simpa [RCLike.re_to_real] using (isPositive_hessianOp_of_convexOn hFconv hU hFd hx
      (differentiableAt_gradient_of_contDiffOn hU hF hx)).2 v
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have h2ε : 0 < 2 * ε * ‖v‖ ^ 2 := mul_pos (mul_pos zero_lt_two hε) hv_pos
  linarith

private lemma det_hessianMatrix_nonneg_of_convexOn {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hFconv : ConvexOn ℝ U F) :
    ∀ ξ ∈ U, 0 ≤ (hessianMatrix F ξ).det := fun ξ hξ ↦ by
  let ε_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have h0 : Tendsto (fun k : ℕ ↦ 2 * ε_seq k) atTop (𝓝 0) := by
    have h1 : Tendsto ε_seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h1.const_mul 2
  have hmat : Tendsto (fun k : ℕ ↦ hessianMatrix (fun y ↦ F y + ε_seq k * ‖y‖ ^ 2) ξ)
      atTop (𝓝 (hessianMatrix F ξ)) := by
    simp_rw [hessianMatrix_add_eps_norm_sq hU hF _ hξ]
    have hcont : Continuous (fun c : ℝ ↦
        hessianMatrix F ξ + c • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa [Function.comp_def] using (hcont.tendsto 0).comp h0
  exact ge_of_tendsto ((Continuous.matrix_det continuous_id).tendsto _ |>.comp hmat)
    (Eventually.of_forall fun k ↦
      (posDef_hessianMatrix_add_eps hU hF hFconv (by dsimp [ε_seq]; positivity) hξ).det_pos.le)

/-- **Corollary 5.1 (Distortion Form, `Zador_Article.tex:2408-2444`)**: if `F : U → ℝ` is convex
and `C^2` on nonempty open convex `U` (without assuming `PosDef` Hessian or strict convexity),
`‖hessianOp F x‖ ≤ M` on `U`, `P Uᶜ = 0`, and `∫ ‖ξ‖ₑ^(r + δ) ∂P < ⊤` (`δ > 0`), then
`n^(r/d) * realBregmanOptQuantDistortion F P U r n` is bounded above and its `limsup` is at most
`realBregmanZadorConst F P r`. -/
theorem limsup_realBregmanOptQuantDistortion_le_of_convex (hd : 1 ≤ d)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (hFconv : ConvexOn ℝ U F)
    {M : ℝ} (hM : ∀ x ∈ U, ‖hessianOp F x‖ ≤ M)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPU : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n) ∧
      Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realBregmanOptQuantDistortion F P U r n) atTop ≤ realBregmanZadorConst F P r := by
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  let δ' : ℝ := δ / r
  have hδ' : 0 < δ' := div_pos hδ hr
  have hmom' : ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ')) ∂P < ⊤ := by
    simpa [δ', show r * (1 + δ / r) = r + δ by field_simp [hr.ne']] using hmom
  let ε_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let F_k : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k y ↦ F y + ε_seq k * ‖y‖ ^ 2
  have hε_pos : ∀ k, 0 < ε_seq k := fun k ↦ by dsimp [ε_seq]; positivity
  have hε_le1 : ∀ k, ε_seq k ≤ 1 := fun k ↦ by
    dsimp [ε_seq]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hFk_C2 : ∀ k, ContDiffOn ℝ 2 (F_k k) U := fun k ↦
    hF.add ((contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn)
  have hFk_Pos : ∀ k, ∀ x ∈ U, (hessianMatrix (F_k k) x).PosDef := fun k x hx ↦
    posDef_hessianMatrix_add_eps hU hF hFconv (hε_pos k) hx
  have hFk_M : ∀ k, ∀ x ∈ U, ‖hessianOp (F_k k) x‖ ≤ max M 0 + 2 := fun k x hx ↦ by
    rw [hessianOp_add_eps_norm_sq hU hF (ε_seq k) hx]
    refine (norm_add_le _ _).trans (add_le_add ((hM x hx).trans (le_max_left M 0)) ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two (hε_pos k).le)]
    have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    nlinarith [hε_le1 k, norm_nonneg (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))]
  let u := fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n
  have hlow_u : Filter.IsBoundedUnder (· ≥ ·) atTop u := ⟨0, Filter.eventually_map.mpr
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realBregmanOptQuantDistortion_nonneg _ _ _ _ _))⟩
  have hk_step : ∀ k : ℕ,
      (∀ᶠ n : ℕ in atTop, u n ≤
        (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion (F_k k) P U r n) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion (F_k k) P U r n) ∧
      Filter.limsup u atTop ≤ realBregmanZadorConst (F_k k) P r := fun k ↦ by
    obtain ⟨hfin_k, hbdd_k, hlim_k⟩ := limsup_realBregmanOptQuantDistortion_le_on_convex_subset
      hd hr hδ' hUne hU hUconv hU Subset.rfl hUconv (hFk_C2 k) (hFk_Pos k) (hFk_M k) P hPU hmom'
    have hdiv_le : ∀ ξ ∈ U, ∀ a ∈ U, bregmanDiv F ξ a ≤ bregmanDiv (F_k k) ξ a :=
      fun ξ _ a ha ↦ by
        dsimp only [F_k]
        rw [bregmanDiv_def, bregmanDiv_def, gradient_add_eps_norm_sq hU hFd (ε_seq k) ha,
          inner_add_left, inner_smul_left, RCLike.conj_to_real]
        have hsq : ‖ξ‖ ^ 2 - ‖a‖ ^ 2 - 2 * ⟪a, ξ - a⟫_ℝ = ‖ξ - a‖ ^ 2 := by
          rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm a ξ]
          ring
        have hrew : F ξ + ε_seq k * ‖ξ‖ ^ 2 - (F a + ε_seq k * ‖a‖ ^ 2) -
            (⟪gradient F a, ξ - a⟫_ℝ + 2 * ε_seq k * ⟪a, ξ - a⟫_ℝ) =
            (F ξ - F a - ⟪gradient F a, ξ - a⟫_ℝ) +
              ε_seq k * (‖ξ‖ ^ 2 - ‖a‖ ^ 2 - 2 * ⟪a, ξ - a⟫_ℝ) := by ring
        rw [hrew, hsq]
        exact le_add_of_nonneg_right (mul_nonneg (hε_pos k).le (sq_nonneg _))
    have hev_le : ∀ᶠ n : ℕ in atTop, u n ≤
        (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion (F_k k) P U r n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [realBregmanOptQuantDistortion_def, realBregmanOptQuantDistortion_def]
      refine ENNReal.toReal_mono (hfin_k n hn).ne ?_
      rw [bregmanOptQuantDistortion_def, bregmanOptQuantDistortion_def,
        optQuantizationDistortion_def, optQuantizationDistortion_def]
      refine iInf₂_mono fun Γ hΓU ↦ iInf₂_mono fun hΓne _ ↦ ?_
      rw [quantizationDistortion_of_nonempty _ _ _ hΓne,
        quantizationDistortion_of_nonempty _ _ _ hΓne]
      refine lintegral_mono_ae ((ae_iff.mpr hPU).mono fun ξ hξU ↦ ?_)
      refine ENNReal.rpow_le_rpow ?_ hr.le
      obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hΓne fun a ↦ bregmanSqrtDist (F_k k) ξ a
      rw [ha_eq]
      exact (Finset.inf'_le (fun b ↦ bregmanSqrtDist F ξ b) ha).trans
        (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hdiv_le ξ hξU a (hΓU ha))))
    exact ⟨hev_le, hbdd_k,
      (Filter.limsup_le_limsup hev_le hlow_u.isCoboundedUnder_le hbdd_k).trans hlim_k⟩
  have hbdd_u : Filter.IsBoundedUnder (· ≤ ·) atTop u := by
    obtain ⟨hev0, ⟨B₀, hB₀⟩, _⟩ := hk_step 0
    exact ⟨B₀, Filter.eventually_map.mpr
      ((hev0.and (Filter.eventually_map.mp hB₀)).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2)⟩
  refine ⟨hbdd_u, ?_⟩
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (P.rnDeriv volume ξ).toReal
  have hh_int_p : Integrable (fun ξ ↦ h ξ ^ p) volume :=
    integrable_rnDeriv_rpow_of_moment hr hδ P hmom
  have hae_PU := rnDeriv_ae_zero_outside hU P hPU
  let B_det : ℝ := (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * (max M 0 + 2) ^ d
  have hdet_Fk_le : ∀ k : ℕ, ∀ ξ ∈ U, (hessianMatrix (F_k k) ξ).det ≤ B_det := fun k ξ hξ ↦
    (le_abs_self _).trans (abs_det_hessianMatrix_le_of_norm_hessianOp_le (hFk_M k ξ hξ))
  have h0_2ε : Tendsto (fun k : ℕ ↦ 2 * ε_seq k) atTop (𝓝 0) := by
    have h1 : Tendsto ε_seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h1.const_mul 2
  have hdet_tend : ∀ ξ ∈ U,
      Tendsto (fun k : ℕ ↦ (hessianMatrix (F_k k) ξ).det) atTop (𝓝 ((hessianMatrix F ξ).det)) :=
    fun ξ hξ ↦ by
      have hmat : Tendsto (fun k : ℕ ↦ hessianMatrix (F_k k) ξ) atTop (𝓝 (hessianMatrix F ξ)) := by
        simp_rw [F_k, hessianMatrix_add_eps_norm_sq hU hF _ hξ]
        have hcont : Continuous (fun c : ℝ ↦
            hessianMatrix F ξ + c • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa [Function.comp_def] using (hcont.tendsto 0).comp h0_2ε
      exact (Continuous.matrix_det continuous_id).tendsto _ |>.comp hmat
  let g_k : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k ξ ↦
    (((hessianMatrix (F_k k) ξ).det) ^ (r / (2 * (d : ℝ))) * h ξ) ^ p
  let g_0 : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    (((hessianMatrix F ξ).det) ^ (r / (2 * (d : ℝ))) * h ξ) ^ p
  have hgk_meas : ∀ k : ℕ, AEStronglyMeasurable (g_k k) volume := fun k ↦ by
    have hm : Measurable (fun ξ ↦ (U.indicator (fun y ↦
        (hessianMatrix (F_k k) y).det ^ (r / (2 * (d : ℝ)))) ξ * h ξ) ^ p) :=
      ((measurable_indicator_of_continuousOn_measurableSet hU.measurableSet
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn
          (Continuous.matrix_det continuous_id |>.comp_continuousOn
            (continuousOn_hessianMatrix hU (hFk_C2 k))))).mul
              (Measure.measurable_rnDeriv P volume).ennreal_toReal).pow_const p
    exact hm.aestronglyMeasurable.congr (hae_PU.mono fun ξ hξ0 ↦ by
      by_cases hξ : ξ ∈ U <;> simp [g_k, hξ, h, hξ0, Real.zero_rpow hp0.ne'])
  have hgk_bound : ∀ k : ℕ, ∀ᵐ ξ ∂volume,
      ‖g_k k ξ‖ ≤ (B_det ^ (r / (2 * (d : ℝ)))) ^ p * h ξ ^ p := fun k ↦
    hae_PU.mono fun ξ hξ0 ↦ by
      by_cases hξ : ξ ∈ U
      · have hd_pos' := (hFk_Pos k ξ hξ).det_pos
        dsimp only [g_k]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg
          (Real.rpow_nonneg hd_pos'.le _) ENNReal.toReal_nonneg) p),
          Real.mul_rpow (Real.rpow_nonneg hd_pos'.le _) ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Real.rpow_nonneg hd_pos'.le _)
          (Real.rpow_le_rpow hd_pos'.le (hdet_Fk_le k ξ hξ) (by positivity)) hp0.le)
          (Real.rpow_nonneg ENNReal.toReal_nonneg p)
      · simp [g_k, h, hξ0 hξ, Real.zero_rpow hp0.ne']
  have hgk_lim : ∀ᵐ ξ ∂volume, Tendsto (fun k : ℕ ↦ g_k k ξ) atTop (𝓝 (g_0 ξ)) :=
    hae_PU.mono fun ξ hξ0 ↦ by
      by_cases hξ : ξ ∈ U
      · dsimp only [g_k, g_0]
        have h1 : Tendsto (fun k : ℕ ↦ (hessianMatrix (F_k k) ξ).det ^ (r / (2 * (d : ℝ))))
            atTop (𝓝 ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))))) := by
          simpa [Function.comp_def] using ((continuous_id.rpow_const (p := r / (2 * (d : ℝ)))
            fun _ ↦ Or.inr (by positivity)).tendsto _).comp (hdet_tend ξ hξ)
        simpa [Function.comp_def] using
          ((continuous_id.rpow_const (p := p) fun _ ↦ Or.inr hp0.le).tendsto _).comp
            (h1.mul_const (h ξ))
      · exact tendsto_const_nhds.congr fun k ↦ by
          simp [g_k, g_0, h, hξ0 hξ, Real.zero_rpow hp0.ne']
  have hint_tend : Tendsto (fun k : ℕ ↦ ∫ ξ, g_k k ξ) atTop (𝓝 (∫ ξ, g_0 ξ)) :=
    tendsto_integral_of_dominated_convergence
      (fun ξ ↦ (B_det ^ (r / (2 * (d : ℝ)))) ^ p * h ξ ^ p) hgk_meas
      (hh_int_p.const_mul _) hgk_bound hgk_lim
  have hZ_tend : Tendsto (fun k : ℕ ↦ realBregmanZadorConst (F_k k) P r)
      atTop (𝓝 (realBregmanZadorConst F P r)) := by
    simp_rw [realBregmanZadorConst_def]
    exact (((continuous_id.rpow_const (p := q) fun _ ↦ Or.inr hq0.le).tendsto _).comp
      hint_tend).const_mul _
  exact ge_of_tendsto hZ_tend (Eventually.of_forall fun k ↦ (hk_step k).2.2)

/-- **Corollary 5.1 (`L^r`-Error Form, `Zador_Article.tex:2408-2444`)**: if `F : U → ℝ` is convex
and `C^2` on nonempty open convex `U` with bounded Hessian operator norm on `U`, `P Uᶜ = 0`, and
`∫ ‖ξ‖ₑ^(r + δ) ∂P < ⊤` (`δ > 0`), then
`limsup_{n → ∞} n^(1/d) * realBregmanOptQuantError F P U r n ≤ realBregmanZadorConst F P r ^ (1/r)`.
-/
theorem limsup_realBregmanOptQuantError_le_of_convex (hd : 1 ≤ d)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (hFconv : ConvexOn ℝ U F)
    {M : ℝ} (hM : ∀ x ∈ U, ‖hessianOp F x‖ ≤ M)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hPU : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
      realBregmanOptQuantError F P U r n) atTop ≤ realBregmanZadorConst F P r ^ (1 / r) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hbdd_d, hdist⟩ := limsup_realBregmanOptQuantDistortion_le_of_convex hd hr hδ hUne hU
    hUconv hF hFconv hM P hPU hmom
  have hdet_nn := det_hessianMatrix_nonneg_of_convexOn hU hF hFconv
  have hZ_nn : 0 ≤ realBregmanZadorConst F P r := by
    rw [realBregmanZadorConst_def]
    refine mul_nonneg (mul_nonneg (by positivity)
      (by rw [hypercubeConstant_def]; exact ENNReal.toReal_nonneg)) (Real.rpow_nonneg ?_ _)
    exact integral_nonneg_of_ae ((rnDeriv_ae_zero_outside hU P hPU).mono fun ξ hξ0 ↦ by
      by_cases hξ : ξ ∈ U
      · exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hdet_nn ξ hξ) _)
          ENNReal.toReal_nonneg) _
      · simp [hξ0 hξ, Real.zero_rpow (by positivity : (d : ℝ) / ((d : ℝ) + r) ≠ 0)])
  let u_e := fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realBregmanOptQuantError F P U r n
  have hcobdd_e : Filter.IsCoboundedUnder (· ≤ ·) atTop u_e :=
    Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, Filter.eventually_map.mpr
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (by rw [realBregmanOptQuantError_def]; exact ENNReal.toReal_nonneg))⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let B := (realBregmanZadorConst F P r ^ (1 / r) + η) ^ r
  have hB_gt : realBregmanZadorConst F P r < B := by
    have h1 : realBregmanZadorConst F P r = (realBregmanZadorConst F P r ^ (1 / r)) ^ r := by
      rw [← Real.rpow_mul hZ_nn, one_div_mul_cancel hr.ne', Real.rpow_one]
    rw [h1]
    exact Real.rpow_lt_rpow (Real.rpow_nonneg hZ_nn _) (lt_add_of_pos_right _ hη) hr
  have hev_d := Filter.eventually_lt_of_limsup_lt (hdist.trans_lt hB_gt) hbdd_d
  refine Filter.limsup_le_of_le hcobdd_e (hev_d.mono fun n hlt ↦ ?_)
  have hrpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (realBregmanOptQuantDistortion_nonneg _ _ _ _ _)) hlt.le (one_div_nonneg.mpr hr.le)
  have hbase_nn : 0 ≤ realBregmanZadorConst F P r ^ (1 / r) + η :=
    add_nonneg (Real.rpow_nonneg hZ_nn _) hη.le
  dsimp only [B] at hrpow
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (realBregmanOptQuantDistortion_nonneg _ _ _ _ _),
    ← Real.rpow_mul (Nat.cast_nonneg n),
    show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
    realBregmanOptQuantDistortion_def, bregmanOptQuantDistortion_def, ENNReal.toReal_rpow,
    ← optQuantizationError_def, ← bregmanOptQuantError_def, ← realBregmanOptQuantError_def,
    ← Real.rpow_mul hbase_nn, mul_one_div_cancel hr.ne', Real.rpow_one] at hrpow
  exact hrpow

end ConvexUpperBoundCorollary

end Papers.arxiv_2604_02354

end
