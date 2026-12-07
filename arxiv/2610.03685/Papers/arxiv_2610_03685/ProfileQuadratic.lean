module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.ProfileAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Uniform Quadratic Expansion of the Profile Log-Likelihood

Uniform quadratic expansion `ℓ_p(u / √n) - ℓ_p(0) = (u / √n) U_n(θ0_hat) -
(1/2)(u / √n)^2 J_n(θ0_hat) + o_P(1)` over `u ∈ [0, B]`.

## Source correspondence

* Section 2.1 and Appendix B.4 in
  `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

private abbrev P0 {m p : ℕ} (M : MakehamModel m p) (n : ℕ) := poissonExperiment M n 0 M.theta0
private abbrev Ep (p : ℕ) := EuclideanSpace ℝ (Fin p)
private abbrev toCLM {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Ep k →L[ℝ] Ep k :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A

private lemma contDiffAt_eventually_differentiableAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    {k : WithTop ℕ∞} (hk : 1 ≤ k) (hc : ContDiffAt ℝ k f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  let ⟨_, hU, hUc⟩ := (hc.of_le hk).contDiffOn le_rfl (by simp)
  let ⟨_, hV_sub, hV_open, hx_V⟩ := mem_nhds_iff.mp hU
  eventually_of_mem (hV_open.mem_nhds hx_V) fun _ hy ↦
    ((hUc.mono hV_sub).contDiffAt (hV_open.mem_nhds hy)).differentiableAt one_ne_zero

private lemma tendsto_zero_of_forall_eventually_lt {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf : ∀ δ > 0, ∀ᶠ n in atTop, f n < δ) : Tendsto f atTop (𝓝 0) :=
  Metric.tendsto_atTop.mpr fun δ hδ ↦ let ⟨N, hN⟩ := (hf δ hδ).exists_forall_of_atTop
  ⟨N, fun n hn ↦ by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn n)]; exact hN n hn⟩

private lemma tendsto_finset_sum {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {c : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s' ha ih => simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s')).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 5. Uniform Quadratic Profile Log-Likelihood Expansion -/

section ProfileQuadraticExpansion

variable {m p : ℕ}

private lemma abs_log_sub_log_le_of_le {ε₀ a b : ℝ} (hε₀ : 0 < ε₀) (ha : ε₀ ≤ a) (hb : ε₀ ≤ b) :
    |Real.log a - Real.log b| ≤ ε₀⁻¹ * |a - b| := by
  have h1 {x y : ℝ} (hx : ε₀ ≤ x) (hy : ε₀ ≤ y) : Real.log x - Real.log y ≤ ε₀⁻¹ * |x - y| :=
    have hxp := hε₀.trans_le hx; have hyp := hε₀.trans_le hy
    calc Real.log x - Real.log y = Real.log (x / y) := (Real.log_div hxp.ne' hyp.ne').symm
      _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hxp hyp)
      _ = (x - y) / y := by field_simp [hyp.ne']
      _ ≤ ε₀⁻¹ * |x - y| := by
        rw [← div_eq_inv_mul, div_le_div_iff₀ hyp hε₀]
        exact mul_le_mul (le_abs_self _) hy hε₀.le (abs_nonneg _)
  exact abs_le.mpr ⟨by have h := h1 hb ha; rw [abs_sub_comm] at h; linarith, h1 ha hb⟩

private lemma eventually_div_sqrt_lt (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, c / Real.sqrt (n : ℝ) < b :=
  (show Tendsto (fun n : ℕ ↦ c / Real.sqrt (n : ℝ)) atTop (𝓝 0) by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul c).eventually
    (gt_mem_nhds hb)

private lemma exists_profileLogLik_maximizer {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ} {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → Ep p}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) (n : ℕ) (d : Fin m → ℕ)
    {κ : ℝ} (hκ : κ ∈ Set.Icc 0 M.kappaBar) :
    ∃ θ_m ∈ M.paramSet, profileLogLik M n κ d = logLik M n κ θ_m d ∧
      ∀ θ ∈ M.paramSet, logLik M n κ θ d ≤ logLik M n κ θ_m d := by
  have hcont_ll : ContinuousOn (fun θ ↦ logLik M n κ θ d) M.paramSet := by
    rw [show (fun θ ↦ logLik M n κ θ d) = fun θ ↦ ∑ i : Fin m, ((d i : ℝ) *
        Real.log (κ + M.h i θ) - (n : ℝ) * M.eBar i * (κ + M.h i θ)) from
      funext fun _ ↦ by simp only [logLik_def, totalHazard_def]]
    refine fun θ hθ ↦ tendsto_finset_sum Finset.univ fun i _ ↦ ?_
    have hμ : ContinuousWithinAt (fun x ↦ κ + M.h i x) M.paramSet θ :=
      continuousWithinAt_const.add (hA.h_continuousOn i θ hθ)
    exact (continuousWithinAt_const.mul ((Real.continuousAt_log (by
      simpa only [totalHazard_def] using (hA.hazard_pos hκ hθ i).ne')).comp_continuousWithinAt
      hμ)).sub (continuousWithinAt_const.mul hμ)
  obtain ⟨θ_m, hmem, hmax⟩ :=
    hA.paramSet_compact.exists_isMaxOn ⟨M.theta0, hA.theta0_mem⟩ hcont_ll
  refine ⟨θ_m, hmem, ?_, fun θ hθ ↦ hmax hθ⟩; rw [profileLogLik_def]
  exact le_antisymm (csSup_le ⟨_, ⟨θ_m, hmem, rfl⟩⟩ (by rintro _ ⟨_, hθ, rfl⟩; exact hmax hθ))
    (le_csSup ⟨_, by rintro _ ⟨_, hθ, rfl⟩; exact hmax hθ⟩ ⟨θ_m, hmem, rfl⟩)

private lemma exists_profile_maximizer_tight_rate (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ} {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → Ep p}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ K_θ > 0, ∀ᶠ n : ℕ in atTop, (P0 M n).real {d : Fin m → ℕ | ∃ u ∈ Set.Icc 0 B,
      ∃ θ_u ∈ M.paramSet, (∀ θ ∈ M.paramSet, logLik M n (u / Real.sqrt (n : ℝ)) θ d ≤
        logLik M n (u / Real.sqrt (n : ℝ)) θ_u d) ∧
      K_θ ≤ Real.sqrt (n : ℝ) * ‖θ_u - M.theta0‖} < η := by
  have hh_pos := hA.h_theta0_pos; have hcont := hA.h_contDiff
  obtain ⟨c_curv, δ₀, hc_curv, _, hcurv⟩ :=
    exists_limitLogLik_local_curvature M hh_pos hcont hA.fisherInfo_posDef
  obtain ⟨r₀, _, _, C₃, hr₀, _, _, hC₃, _, _, _, hlim_bound⟩ :=
    exists_local_taylor_bounds M hh_pos hcont
  obtain ⟨ε₀, hε₀, hlow⟩ := hA.hazard_pos_lower; obtain ⟨U, hU_nhds, hU_cont⟩ := hcont
  obtain ⟨r_h, hr_h, hball_h⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr fun i ↦
    let hc3 := (hU_cont i).contDiffAt hU_nhds
    (contDiffAt_eventually_differentiableAt (by norm_num) hc3).and
      (((hc3.fderiv_right (m := 2) (by norm_num)).continuousAt.norm.eventually
        (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le))
  let L_tot := (∑ j : Fin m, ‖fderiv ℝ (M.h j) M.theta0‖) + 1
  have hm_or_h (i : Fin m) {φ : Ep p} (hφ : φ ∈ Metric.ball M.theta0 r_h) :
      |M.h i φ - M.h i M.theta0| ≤ L_tot * ‖φ - M.theta0‖ := by
    simpa only [Real.norm_eq_abs] using
      (convex_ball M.theta0 r_h).norm_image_sub_le_of_norm_fderiv_le
        (fun _ hx ↦ (hball_h hx i).1) (fun _ hx ↦ (hball_h hx i).2.trans (by
          have := Finset.single_le_sum (f := fun j : Fin m ↦ ‖fderiv ℝ (M.h j) M.theta0‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i); dsimp [L_tot]; linarith))
        (Metric.mem_ball_self hr_h) hφ
  let δ_loc := min (δ₀ / 2) r_h; have hδ_loc : 0 < δ_loc := lt_min (by positivity) hr_h
  have ⟨η₀, hη₀, hfar_lim⟩ : ∃ η₀ > 0,
      ∀ θ ∈ M.paramSet, δ_loc ≤ dist θ M.theta0 → limitLogLik M 0 θ ≤ -2 * η₀ := by
    by_cases hne : (M.paramSet ∩ {θ | δ_loc ≤ dist θ M.theta0}).Nonempty
    · obtain ⟨θ_f, hmem, hmax⟩ := (hA.paramSet_compact.inter_right
        (isClosed_le continuous_const (continuous_id.dist continuous_const))).exists_isMaxOn hne
        ((continuousOn_limitLogLik hA).comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hθ ↦ ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hθ.1⟩)
      have hlt := limitLogLik_lt_zero_of_ne hA ⟨le_rfl, M.kappaBar_pos.le⟩ hmem.1 fun h ↦ by
        have h1 := hmem.2; simp only [Set.mem_ofPred_eq, id_eq] at h1
        rw [(Prod.mk.inj h).2, dist_self] at h1; linarith
      exact ⟨-limitLogLik M 0 θ_f / 2, by linarith, fun θ hθ hd ↦ by
        have h1 : limitLogLik M 0 θ ≤ limitLogLik M 0 θ_f := hmax ⟨hθ, hd⟩; linarith⟩
    · exact ⟨1, zero_lt_one, fun θ hθ hd ↦ (hne ⟨θ, hθ, hd⟩).elim⟩
  obtain ⟨r_uc, hr_uc, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hA.paramSet_compact).uniformContinuousOn_of_continuous
      (continuousOn_limitLogLik hA)) (η₀ / 2) (by positivity)
  obtain ⟨K_R, _, hev_R⟩ := resid_norm_tight hh_pos (by positivity : 0 < η / 2)
  obtain ⟨C_env, _, hC_env_bnd⟩ := exists_uniform_logLik_envelope hA
  have hev_env := (tendsto_uniform_logLik_envelope hA ‹_›
    (by positivity : 0 < η₀ / 2)).eventually (gt_mem_nhds (by positivity : 0 < η / 2))
  let D := (1 / 2 * |infoKappaKappa M| + C₃ * r₀) * B ^ 2 + 1
  let A_bnd := (m : ℝ) * K_R * (ε₀⁻¹ * L_tot)
  let K_θ := A_bnd / c_curv + Real.sqrt (D / c_curv) + 1
  refine ⟨K_θ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_div_sqrt_lt B (lt_min M.kappaBar_pos
    (lt_min hδ_loc (lt_min hr_uc hr₀))), hev_R, hev_env] with n hn1 hB_n hR_n hE_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le (μ := P0 M n) _ _).trans_lt
    ((add_lt_add hR_n hE_n).trans_eq (add_halves η)))
  intro d ⟨u, hu, θ_u, hθu_mem, hθu_max, hge⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union]; by_contra! ⟨hR_lt, hE_lt⟩
  let κ := u / Real.sqrt (n : ℝ); have hκ_pos : 0 ≤ κ := div_nonneg hu.1 hs_pos.le
  have hκ_lt_B : κ < min M.kappaBar (min δ_loc (min r_uc r₀)) :=
    (div_le_div_of_nonneg_right hu.2 hs_pos.le).trans_lt hB_n
  have hκ_mem : κ ∈ Set.Icc 0 M.kappaBar := ⟨hκ_pos, hκ_lt_B.le.trans (min_le_left _ _)⟩
  have hθu_loc : dist θ_u M.theta0 < δ_loc := by
    by_contra! hfar; have h1 := hfar_lim θ_u hθu_mem hfar
    have huc_f (φ) (hφ : φ ∈ M.paramSet) : |limitLogLik M κ φ - limitLogLik M 0 φ| < η₀ / 2 :=
      Real.dist_eq _ _ ▸ huc (κ, φ) ⟨hκ_mem, hφ⟩ (0, φ) ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hφ⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
          abs_of_nonneg hκ_pos]; exact hκ_lt_B.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have huc0 := huc_f M.theta0 hA.theta0_mem; rw [limitLogLik_zero_theta0 M hh_pos] at huc0
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right (hθu_max M.theta0 hA.theta0_mem)
      (logLik M n 0 M.theta0 d)) (inv_nonneg.mpr hn_pos.le)
    linarith [(abs_lt.mp (huc_f θ_u hθu_mem)).2, (abs_lt.mp huc0).1,
      (abs_le.mp (hC_env_bnd n hn1 d κ hκ_mem θ_u hθu_mem)).2,
      (abs_le.mp (hC_env_bnd n hn1 d κ hκ_mem M.theta0 hA.theta0_mem)).1]
  have hlim_u : limitLogLik M κ θ_u ≤ -c_curv * ‖θ_u - M.theta0‖ ^ 2 := by
    have h1 := hcurv κ θ_u (by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hκ_pos]
      exact (max_lt (hκ_lt_B.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        hθu_loc).trans_le ((min_le_left _ _).trans (by linarith)))
    have h2 : ‖θ_u - M.theta0‖ ^ 2 ≤ dist (κ, θ_u) (0, M.theta0) ^ 2 := by
      rw [Prod.dist_eq, dist_eq_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
    nlinarith [hc_curv]
  have hlim_0 : -D / (n : ℝ) ≤ limitLogLik M κ M.theta0 := by
    let vκ := consVec κ (0 : Ep p)
    have hv_eq : ‖vκ‖ = κ := by
      rw [← Real.sqrt_sq (norm_nonneg vκ), EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [vκ, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hκ_pos]
    have hv_norm : ‖vκ‖ ≤ r₀ := hv_eq.symm ▸
      hκ_lt_B.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hqf : ⟪vκ, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) vκ⟫ =
        κ ^ 2 * infoKappaKappa M := by
      change ⟪consVec κ 0, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) (consVec κ 0)⟫ = _
      rw [fisherInfoMatrix_quadraticForm_block]; simp
    have hlb := hlim_bound vκ hv_norm; rw [hqf] at hlb
    simp only [vκ, consVec_zero, tailVec_consVec, add_zero] at hlb; rw [hv_eq] at hlb
    have hc3 : C₃ * κ ^ 3 ≤ C₃ * r₀ * κ ^ 2 := by
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hv_eq ▸ hv_norm) (sq_nonneg κ)) hC₃.le
    have hi : 1 / 2 * (κ ^ 2 * infoKappaKappa M) ≤ 1 / 2 * |infoKappaKappa M| * κ ^ 2 := by
      rw [mul_comm (κ ^ 2), ← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) (sq_nonneg κ)
    have hk_ub : 1 / 2 * |infoKappaKappa M| * κ ^ 2 + C₃ * r₀ * κ ^ 2 ≤ D / n := by
      have hκ_sq : κ ^ 2 ≤ B ^ 2 / n := (pow_le_pow_left₀ hκ_pos
        (div_le_div_of_nonneg_right hu.2 hs_pos.le) 2).trans_eq
        (by rw [div_pow, Real.sq_sqrt hn_pos.le])
      rw [← add_mul]; exact ((mul_le_mul_of_nonneg_left hκ_sq (by positivity)).trans_eq
        (mul_div_assoc _ _ _).symm).trans
        (div_le_div_of_nonneg_right (by dsimp [D]; linarith) hn_pos.le)
    rw [neg_div]; linarith [(abs_le.mp hlb).1]
  let t := Real.sqrt (n : ℝ) * ‖θ_u - M.theta0‖
  have hemp_bnd : ∑ i : Fin m, ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) *
      (Real.log (totalHazard M κ θ_u i / M.h i M.theta0) -
        Real.log (totalHazard M κ M.theta0 i / M.h i M.theta0)) ≤ A_bnd * t := by
    refine (Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans ((Finset.sum_le_card_nsmul
      Finset.univ _ (K_R * Real.sqrt (n : ℝ) * (ε₀⁻¹ * L_tot * ‖θ_u - M.theta0‖)) fun i _ ↦ ?_
      ).trans_eq (by simp [A_bnd, t]; ring))
    have hdi : |(d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0| ≤ K_R * Real.sqrt (n : ℝ) := by
      have h1 := (Finset.single_le_sum (f := fun j ↦ |((d j : ℝ) - (n : ℝ) * M.eBar j *
        M.h j M.theta0) / Real.sqrt (n : ℝ)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans hR_lt.le
      rwa [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos] at h1
    rw [abs_mul, Real.log_div (hε₀.trans_le (hlow i κ hκ_mem θ_u hθu_mem)).ne' (hh_pos i).ne',
      Real.log_div (hε₀.trans_le (hlow i κ hκ_mem M.theta0 hA.theta0_mem)).ne' (hh_pos i).ne',
      sub_sub_sub_cancel_right]
    refine mul_le_mul hdi ((abs_log_sub_log_le_of_le hε₀ (hlow i κ hκ_mem θ_u hθu_mem)
      (hlow i κ hκ_mem M.theta0 hA.theta0_mem)).trans ?_) (abs_nonneg _) (by positivity)
    rw [mul_assoc, totalHazard_def, totalHazard_def, add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_left (hm_or_h i (Metric.mem_ball.mpr
      (by simpa only [dist_eq_norm] using hθu_loc.trans_le (min_le_right _ _)))) (by positivity)
  have hquad_ineq : c_curv * t ^ 2 ≤ A_bnd * t + D := by
    have hdiff_ll := sub_nonneg.mpr (hθu_max M.theta0 hA.theta0_mem)
    have hsub_eq : logLik M n κ θ_u d - logLik M n κ M.theta0 d =
        ∑ i : Fin m, ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) *
          (Real.log (totalHazard M κ θ_u i / M.h i M.theta0) -
            Real.log (totalHazard M κ M.theta0 i / M.h i M.theta0)) +
        (n : ℝ) * (limitLogLik M κ θ_u - limitLogLik M κ M.theta0) := by
      rw [← sub_sub_sub_cancel_right _ _ (logLik M n 0 M.theta0 d),
        logLik_sub_null_eq M hn1 hh_pos (fun i ↦ hA.hazard_pos hκ_mem hθu_mem i) d,
        logLik_sub_null_eq M hn1 hh_pos (fun i ↦ hA.hazard_pos hκ_mem hA.theta0_mem i) d,
        add_sub_add_comm, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
    have h2a : (n : ℝ) * limitLogLik M κ θ_u ≤ -c_curv * t ^ 2 :=
      (mul_le_mul_of_nonneg_left hlim_u hn_pos.le).trans_eq
        (by dsimp [t]; rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring)
    have h2b : -(n : ℝ) * limitLogLik M κ M.theta0 ≤ D := by
      linarith [mul_le_mul_of_nonneg_left hlim_0 hn_pos.le,
        show (n : ℝ) * (-D / (n : ℝ)) = -D from by field_simp [hn_pos.ne']]
    linarith
  have hs_nn : 0 ≤ Real.sqrt (D / c_curv) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (D / c_curv) < t := by
    have := div_nonneg (by positivity : 0 ≤ A_bnd) hc_curv.le; dsimp [K_θ] at hge; linarith
  have hgt_c : c_curv * Real.sqrt (D / c_curv) < c_curv * t - A_bnd := by
    have h2 := mul_lt_mul_of_pos_left (show A_bnd / c_curv + Real.sqrt (D / c_curv) < t by
      dsimp [K_θ] at hge; linarith) hc_curv
    rw [mul_add, mul_div_cancel₀ _ hc_curv.ne'] at h2; linarith
  have hmul_gt :=
    mul_lt_mul' ht2.le hgt_c (mul_nonneg hc_curv.le hs_nn) (lt_of_le_of_lt hs_nn ht2)
  rw [mul_left_comm, ← sq, Real.sq_sqrt (div_nonneg (by positivity) hc_curv.le),
    mul_div_cancel₀ _ hc_curv.ne'] at hmul_gt
  linarith

private lemma norm_quadProfileMinimizer_le_const (M : MakehamModel m p) {B K_S : ℝ}
    {n : ℕ} {d : Fin m → ℕ} (hS : ‖normScore M n d‖ ≤ K_S) {u' : ℝ} (hu' : u' ∈ Set.Icc 0 B) :
    ‖quadProfileMinimizer M n d u'‖ ≤
      ‖toCLM (infoThetaTheta M)⁻¹‖ * (K_S + B * ‖infoThetaKappa M‖) := by
  rw [quadProfileMinimizer_def]
  refine ((toCLM (infoThetaTheta M)⁻¹).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _))
  · refine ((abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2).trans hS
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [Real.norm_eq_abs, sq_abs, tailVec_apply]; linarith [sq_nonneg (normScore M n d 0)]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu'.1]
    exact mul_le_mul_of_nonneg_right hu'.2 (norm_nonneg _)

private lemma norm_consVec_le_add {u : ℝ} (hu : 0 ≤ u) (t : Ep p) : ‖consVec u t‖ ≤ u + ‖t‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, add_pow_two, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, consVec_zero, consVec_succ, abs_of_nonneg hu]
  linarith [mul_nonneg hu (norm_nonneg t)]

/-- **Uniform quadratic expansion of the profile log-likelihood**:
for every `B > 0`, `ℓ_p(u / √n) - ℓ_p(0) = (u / √n) U_n(θ0_hat) - (1/2)(u / √n)^2 J_n(θ0_hat) +
o_P(1)` uniformly over `u ∈ [0, B]`. -/
theorem profileLogLik_sub_quadratic_uniform_tendstoInMeasure (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {B : ℝ} (hB : 0 < B) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ∃ u ∈ Set.Icc 0 B,
        ε ≤ |profileLogLik M n (u / Real.sqrt (n : ℝ)) d - profileLogLik M n 0 d -
          ((u / Real.sqrt (n : ℝ)) * profileScore M n d (θ0_hat n d) -
            (1 / 2) * (u / Real.sqrt (n : ℝ)) ^ 2 * obsProfileInfo M n d (θ0_hat n d))|})
      atTop (𝓝 0) :=
  tendsto_zero_of_forall_eventually_lt (fun _ ↦ measureReal_nonneg) fun η hη ↦ by
    have hh_pos := hA.h_theta0_pos; have hIθ := infoThetaTheta_posDef M hA.fisherInfo_posDef
    obtain ⟨_, hr_int, hball_int⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA.theta0_mem_interior)
    obtain ⟨K_θ, hKθ, hev_θ⟩ :=
      exists_profile_maximizer_tight_rate M hA hB (by positivity : 0 < η / 8)
    obtain ⟨K_S, _, hev_S⟩ := normScore_tight M hh_pos (by positivity : 0 < η / 8)
    obtain ⟨K_0, _, hev_0⟩ := theta0_hat_rate_sqrt_n M hA (by positivity : 0 < η / 8)
    let K_t := max K_θ (max K_0 (‖toCLM (infoThetaTheta M)⁻¹‖ * (K_S + B * ‖infoThetaKappa M‖)))
    let K_max := B + K_t
    have hlt8 {X : ℕ → (Fin m → ℕ) → ℝ} {ε' : ℝ} (h : ∀ ε > 0, Tendsto (fun n ↦
        (P0 M n).real {d | ε ≤ |X n d|}) atTop (𝓝 0)) (hε' : 0 < ε') :=
      (h ε' hε').eventually (gt_mem_nhds (by positivity : 0 < η / 8))
    have hev_lan := (tendsto_uniform_lan_remainder M hh_pos hA.h_contDiff (K := K_max)
      (add_pos hB (lt_max_of_lt_left hKθ)) (by positivity : 0 < ε / 16)).eventually
      (gt_mem_nhds (by positivity : 0 < η / 8))
    have hev_approx := (hA.θ0_hat_approxMax (ε / 16) (by positivity)).eventually
      (gt_mem_nhds (by positivity : 0 < η / 8))
    have hev_profU := hlt8 (fun _ hd ↦ by simpa only [Real.dist_eq] using
      inv_sqrt_mul_profileScore_sub_efficientScore_tendstoInMeasure M hA hd)
      (by positivity : 0 < ε / (4 * B))
    have hev_profJ := hlt8 (fun _ hd ↦ by simpa only [Real.dist_eq] using
      obsProfileInfo_div_nat_tendstoInMeasure M hA hd) (by positivity : 0 < ε / (2 * B ^ 2))
    filter_upwards [eventually_ge_atTop 1, eventually_div_sqrt_lt B M.kappaBar_pos,
      eventually_div_sqrt_lt K_max hr_int, hev_θ, hev_S, hev_0, hev_lan, hev_approx,
      hev_profU, hev_profJ] with n hn1 hB_n hK_n hθ_n hS_n h0_n hL_n hA_n hU_n hJ_n
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have hm {S T : Set (Fin m → ℕ)} {a b : ℝ} (hS : (P0 M n).real S < a)
        (hT : (P0 M n).real T < b) : (P0 M n).real (S ∪ T) < a + b :=
      (measureReal_union_le _ _).trans_lt (add_lt_add hS hT)
    have hunion := hm (hm (hm (hm (hm (hm hθ_n hS_n) h0_n) hL_n) hA_n) hU_n) hJ_n
    refine (measureReal_mono ?_).trans_lt (hunion.trans_le (by linarith))
    intro d ⟨u, hu, _⟩; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨⟨hθ_lt, hS_lt⟩, h0_lt⟩, hL_lt⟩, hA_lt⟩, hU_lt⟩, hJ_lt⟩
    obtain ⟨θ_u, hθu_mem, hprof_u, hθu_max⟩ := exists_profileLogLik_maximizer hA n d
      ⟨div_nonneg hu.1 hs_pos.le, (div_le_div_of_nonneg_right hu.2 hs_pos.le).trans hB_n.le⟩
    obtain ⟨θ_0m, hθ0m_mem, hprof_0, h0_max⟩ :=
      exists_profileLogLik_maximizer hA n d ⟨le_rfl, M.kappaBar_pos.le⟩
    have hL (u' : ℝ) (hu' : u' ∈ Set.Icc 0 B) {t : Ep p} (ht : ‖t‖ ≤ K_t) :=
      hL_lt (consVec u' t) ((norm_consVec_le_add hu'.1 t).trans (add_le_add hu'.2 ht))
    have hstar_le (u' : ℝ) (hu' : u' ∈ Set.Icc 0 B) : ‖quadProfileMinimizer M n d u'‖ ≤ K_t :=
      (norm_quadProfileMinimizer_le_const M hS_lt.le hu').trans
        (le_max_of_le_right (le_max_right K_0 _))
    have hsmul_id (φ : Ep p) : M.theta0 + (Real.sqrt n)⁻¹ • (Real.sqrt n • (φ - M.theta0)) = φ :=
      by simp [smul_smul, inv_mul_cancel₀ hs_pos.ne']
    have hLu := hL u hu (t := Real.sqrt (n : ℝ) • (θ_u - M.theta0)) (by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (hθ_lt u hu θ_u hθu_mem hθu_max).le.trans (le_max_left _ _))
    have hLsu := hL u hu (hstar_le u hu)
    have hL0 := hL 0 ⟨le_rfl, hB.le⟩ (t := Real.sqrt (n : ℝ) • (θ0_hat n d - M.theta0)) (by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← dist_eq_norm]
      exact h0_lt.le.trans (le_max_of_le_right (le_max_left _ _)))
    have hLs0 := hL 0 ⟨le_rfl, hB.le⟩ (hstar_le 0 ⟨le_rfl, hB.le⟩)
    simp only [consVec_zero, tailVec_consVec, zero_div, hsmul_id] at hLu hLsu hL0 hLs0
    have hmem_s (u' : ℝ) (hu' : u' ∈ Set.Icc 0 B) :
        M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • quadProfileMinimizer M n d u' ∈ M.paramSet :=
      hball_int (Metric.mem_ball.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hs_pos.le), ← div_eq_inv_mul]
        exact (div_le_div_of_nonneg_right ((hstar_le u' hu').trans
          (le_add_of_nonneg_left hB.le)) hs_pos.le).trans_lt hK_n))
    have hgain_bnd : |profileLogLik M n (u / Real.sqrt (n : ℝ)) d - profileLogLik M n 0 d -
        quadProfileGain M n d u| < 3 * (ε / 16) := by
      rw [quadProfileGain_def, hprof_u, hprof_0, abs_lt]; constructor <;>
        linarith [(abs_lt.mp hLu).1, (abs_lt.mp hLu).2, (abs_lt.mp hLsu).1, (abs_lt.mp hLsu).2,
          (abs_lt.mp hL0).1, (abs_lt.mp hL0).2, (abs_lt.mp hLs0).1, (abs_lt.mp hLs0).2,
          lanQuad_consVec_le_quadProfileMinimizer M n d hIθ u
            (Real.sqrt (n : ℝ) • (θ_u - M.theta0)),
          lanQuad_consVec_le_quadProfileMinimizer M n d hIθ 0
            (Real.sqrt (n : ℝ) • (θ0_hat n d - M.theta0)),
          hθu_max _ (hmem_s u hu), h0_max _ (hmem_s 0 ⟨le_rfl, hB.le⟩), hA_lt θ_0m hθ0m_mem]
    have hquad_bnd : |quadProfileGain M n d u -
        ((u / Real.sqrt (n : ℝ)) * profileScore M n d (θ0_hat n d) - (1 / 2) *
          (u / Real.sqrt (n : ℝ)) ^ 2 * obsProfileInfo M n d (θ0_hat n d))| < ε / 2 := by
      rw [quadProfileGain_eq M n d hIθ u, show u * efficientScore M n d -
          (1 / 2) * efficientInfo M * u ^ 2 - ((u / Real.sqrt (n : ℝ)) *
            profileScore M n d (θ0_hat n d) - (1 / 2) * (u / Real.sqrt (n : ℝ)) ^ 2 *
            obsProfileInfo M n d (θ0_hat n d)) =
          u * (efficientScore M n d - (Real.sqrt (n : ℝ))⁻¹ * profileScore M n d (θ0_hat n d)) +
          (1 / 2) * u ^ 2 * (obsProfileInfo M n d (θ0_hat n d) / (n : ℝ) - efficientInfo M) by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp [hs_pos.ne']; ring]
      have hu2 : (1 / 2) * u ^ 2 ≤ (1 / 2) * B ^ 2 := by nlinarith [pow_le_pow_left₀ hu.1 hu.2 2]
      refine (abs_add_le _ _).trans_lt
        ((add_lt_add ?_ ?_).trans_eq (by ring : ε / 4 + ε / 4 = ε / 2))
      · rw [abs_mul, abs_of_nonneg hu.1, abs_sub_comm]
        exact (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)).trans_lt
          ((mul_lt_mul_of_pos_left hU_lt hB).trans_eq (by field_simp [hB.ne']))
      · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * u ^ 2)]
        exact (mul_le_mul_of_nonneg_right hu2 (abs_nonneg _)).trans_lt
          ((mul_lt_mul_of_pos_left hJ_lt (by positivity : (0 : ℝ) < (1 / 2) * B ^ 2)).trans_eq
            (by field_simp [hB.ne']; norm_num))
    linarith [(abs_sub_le (profileLogLik M n (u / Real.sqrt (n : ℝ)) d - profileLogLik M n 0 d)
      (quadProfileGain M n d u) ((u / Real.sqrt (n : ℝ)) * profileScore M n d (θ0_hat n d) -
        (1 / 2) * (u / Real.sqrt (n : ℝ)) ^ 2 * obsProfileInfo M n d (θ0_hat n d))).trans_lt
      (add_lt_add hgain_bnd hquad_bnd)]

end ProfileQuadraticExpansion

end Papers.arxiv_2610_03685

end
