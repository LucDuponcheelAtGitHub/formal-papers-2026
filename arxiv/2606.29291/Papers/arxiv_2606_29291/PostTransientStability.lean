module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Jalil Ahmad, Animikh Biswas,
   Kathleen Hoffman, "A Data-Assimilation-Augmented Optimization Framework for Parameter
   Estimation in Dynamical Systems", arXiv:2606.29291, https://arxiv.org/abs/2606.29291. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2606_29291.AsymptoticRecovery
public import Papers.arxiv_2606_29291.Defs
public import Papers.arxiv_2606_29291.NudgedSmoothness
public import Papers.arxiv_2606_29291.PostTransient
public import Papers.arxiv_2606_29291.SensitivityGram

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Post-Transient Recovery, Eigenvalue Criterion, Algorithm 1 Bound, and Chaotic Witness

Theorem 7(iii), Remark 2 Gram-eigenvalue coercivity criterion, Algorithm 1 post-transient error
bound, and Section 5 chaotic-regime instantiation for the
`x`-nudged Lorenz-63 parameter-estimation framework of Ahmad, Biswas, and Hoffman
(`arXiv:2606.29291v1`) under standard Lean axioms.

## Main declarations

- `limsup_intervalIntegral_le_of_bounded`: Reverse Fatou inequality on `[0, 1]` over `atTop :
  Filter ℝ` for uniformly bounded `ContinuousOn` families.
- `exists_uniformBound_nudgedLorenzGlobalSol_of_compact`: `μ`-independent uniform trajectory
  bound `M ≥ K` for `nudgedLorenzGlobalSol` over any compact parameter neighborhood `U ⊆ {η | 0 <
  η 0 ∧ 0 < η 2}`.
- `lorenzPostTransientCost_param_sub_le_of_uniform`, `exists_muThreshold_postTransient_recovery`:
  Theorem 7(iii) post-transient stability bound `‖θ - θ*‖ ≤ (2 / α) √(C_{\mathrm{lim}}(θ))`.
- `liminf_fderiv_obsMismatch_ge_of_minEigenvalue`: Remark 2 post-transient coercivity criterion
  from uniform positivity of `λ_min(G_{τ, T})`.
- `alg1_postTransient_error_bound`: Algorithm 1 output error guarantee from
  post-transient stopping criterion `C_{\mathrm{lim}}(θ_e) ≤ δ`.
- `exists_chaotic_asymptotic_recovery_witness`: joint Section 5 chaotic-regime witness at
  `θ* = (10, 30, 8/3)`, `x₀ = (1, 1, 1)`, `x̃₀ = (1, 0, 0)`.

## Source correspondence

- `arXiv:2606.29291v1`, `main.tex` Section 3.2 (Algorithm 1), Section 4.3
  (`\label{thrm7}` (iii), Remark 2), and Section 5.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2606_29291

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Reverse Fatou Inequality on `[0, 1]` over `atTop : Filter ℝ` -/

private lemma coord_abs_le_norm (u : ℝ³) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  have h := PiLp.norm_apply_le u i; rwa [Real.norm_eq_abs] at h

private lemma limsup_comp_le_of_tendsto {α : Type*} [ConditionallyCompleteLinearOrder α]
    {F : Filter ℝ} {u : ℕ → ℝ} {f : ℝ → α} (hu : Tendsto u atTop atTop)
    (hbd_le : Filter.IsBoundedUnder (· ≤ ·) F f)
    (hbd_ge : Filter.IsBoundedUnder (· ≥ ·) F f) (hF : F = atTop) :
    Filter.limsup (fun n ↦ f (u n)) atTop ≤ Filter.limsup f F := by
  subst hF
  have hcomp_ge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ f (u n)) := by
    obtain ⟨b, hb⟩ := hbd_ge
    exact ⟨b, hu.eventually hb⟩
  refine Filter.limsSup_le_limsSup hcomp_ge.isCoboundedUnder_le hbd_le fun a ha ↦ ?_
  rw [Filter.eventually_map] at ha ⊢
  exact hu.eventually ha

/-- Reverse Fatou inequality on `[0, 1]` over `atTop : Filter ℝ` for uniformly bounded families of
nonnegative `ContinuousOn` functions. -/
theorem limsup_intervalIntegral_le_of_bounded {F : ℝ → ℝ → ℝ} {τ₀ B L : ℝ} (hL : 0 ≤ L)
    (hF_cont : ∀ τ ≥ τ₀, ContinuousOn (F τ) (Icc 0 1))
    (hF_nn : ∀ τ ≥ τ₀, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ F τ s)
    (hF_bd : ∀ τ ≥ τ₀, ∀ s ∈ Icc (0 : ℝ) 1, F τ s ≤ B)
    (hF_sup : ∀ s ∈ Icc (0 : ℝ) 1, Filter.limsup (fun τ ↦ F τ s) atTop ≤ L) :
    Filter.limsup (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..1, F τ s) atTop ≤ L := by
  let I_fn : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..1, F τ s
  have hI_mem : ∀ᶠ τ in atTop, I_fn τ ∈ Icc 0 B :=
    eventually_atTop.mpr ⟨τ₀, fun τ hτ ↦ by
      have hi : IntervalIntegrable (F τ) volume 0 1 :=
        (hF_cont τ hτ).intervalIntegrable_of_Icc zero_le_one
      have h0 : 0 ≤ I_fn τ :=
        intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hF_nn τ hτ s hs
      have h1 : I_fn τ ≤ B := by
        have hm := intervalIntegral.integral_mono_on zero_le_one hi
          (continuousOn_const.intervalIntegrable (μ := volume)) fun s hs ↦ hF_bd τ hτ s hs
        simpa [I_fn] using hm
      exact ⟨h0, h1⟩⟩
  set S : ℝ := Filter.limsup I_fn atTop
  have hS_bd := Filter.isBoundedUnder_le_of_eventually_mem_Icc hI_mem
  have hS_cobd := Filter.isCoboundedUnder_le_of_eventually_mem_Icc hI_mem
  have hex_seq : ∀ n : ℕ, ∃ τ : ℝ, max τ₀ n ≤ τ ∧ S - 1 / ((n : ℝ) + 1) < I_fn τ := fun n ↦ by
    have hlt : S - 1 / ((n : ℝ) + 1) < S := sub_lt_self S (by positivity)
    have hfreq := Filter.frequently_lt_of_lt_limsup hS_cobd hlt
    exact (hfreq.and_eventually (eventually_ge_atTop (max τ₀ n))).exists.elim fun τ ⟨h1, h2⟩ ↦
      ⟨τ, h2, h1⟩
  choose τ hτ_ge hτ_lt using hex_seq
  have hτ_top : Tendsto τ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right τ₀ n).trans (hτ_ge n)) tendsto_natCast_atTop_atTop
  have hS_le_lim : S ≤ Filter.limsup (fun n : ℕ ↦ I_fn (τ n)) atTop := by
    have hlim_sub : Tendsto (fun n : ℕ ↦ S - 1 / ((n : ℝ) + 1)) atTop (𝓝 S) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hsub_mem : ∀ᶠ n : ℕ in atTop, S - 1 / ((n : ℝ) + 1) ∈ Icc (S - 1) S :=
      Eventually.of_forall fun n ↦ ⟨by
        have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith, sub_le_self S (by positivity)⟩
    have hI_nat_mem : ∀ᶠ n : ℕ in atTop, I_fn (τ n) ∈ Icc 0 B :=
      Eventually.of_forall fun n ↦ by
        have hτ₀ : τ₀ ≤ τ n := (le_max_left τ₀ n).trans (hτ_ge n)
        have hi : IntervalIntegrable (F (τ n)) volume 0 1 :=
          (hF_cont (τ n) hτ₀).intervalIntegrable_of_Icc zero_le_one
        have hm := intervalIntegral.integral_mono_on zero_le_one hi
          (continuousOn_const.intervalIntegrable (μ := volume)) fun s hs ↦ hF_bd (τ n) hτ₀ s hs
        exact ⟨intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hF_nn (τ n) hτ₀ s hs,
          by simpa [I_fn] using hm⟩
    exact hlim_sub.limsup_eq ▸ Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc hsub_mem
      hI_nat_mem (Eventually.of_forall fun n ↦ (hτ_lt n).le)
  let μ₀ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hμ₀_one : μ₀ univ = 1 := by simp [μ₀]
  let G : ℕ → ℝ → ℝ := fun n s ↦ F (τ n) (projIcc 0 1 zero_le_one s)
  let f_enn : ℕ → ℝ → ℝ≥0∞ := fun n s ↦ ENNReal.ofReal (G n s)
  have hf_meas : ∀ n : ℕ, Measurable (f_enn n) := fun n ↦
    ENNReal.continuous_ofReal.measurable.comp <|
      ((hF_cont (τ n) ((le_max_left τ₀ n).trans (hτ_ge n))).comp_continuous
        (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
        fun s ↦ (projIcc 0 1 zero_le_one s).2).measurable
  have hf_bound : ∀ n : ℕ, f_enn n ≤ᵐ[μ₀] fun _ ↦ ENNReal.ofReal B := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [G, projIcc_of_mem zero_le_one hs_icc] using
      hF_bd (τ n) ((le_max_left τ₀ n).trans (hτ_ge n)) s hs_icc
  have hfin : ∫⁻ _ : ℝ, ENNReal.ofReal B ∂μ₀ ≠ ⊤ := by simp [hμ₀_one]
  have hfatou := MeasureTheory.limsup_lintegral_le (μ := μ₀) (fun _ ↦ ENNReal.ofReal B)
    hf_meas hf_bound hfin
  have hlhs : ∀ n : ℕ, ∫⁻ s, f_enn n s ∂μ₀ = ENNReal.ofReal (I_fn (τ n)) := fun n ↦ by
    have hτ₀ : τ₀ ≤ τ n := (le_max_left τ₀ n).trans (hτ_ge n)
    have hG_int : Integrable (G n) μ₀ := by
      have hcont : Continuous (G n) := (hF_cont (τ n) hτ₀).comp_continuous
        (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
        fun s ↦ (projIcc 0 1 zero_le_one s).2
      exact (hcont.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    have hG_nn : 0 ≤ᵐ[μ₀] G n := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      simpa [G, projIcc_of_mem zero_le_one hs_icc] using hF_nn (τ n) hτ₀ s hs_icc
    have hI_eq : I_fn (τ n) = ∫ s, G n s ∂μ₀ := by
      dsimp only [I_fn]; rw [intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp [G, projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hs)]
    rw [hI_eq, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hG_int hG_nn]
  simp_rw [hlhs] at hfatou
  have hI_nat_mem : ∀ᶠ n : ℕ in atTop, I_fn (τ n) ∈ Icc 0 B :=
    Eventually.of_forall fun n ↦ by
      have hτ₀ : τ₀ ≤ τ n := (le_max_left τ₀ n).trans (hτ_ge n)
      have hi : IntervalIntegrable (F (τ n)) volume 0 1 :=
        (hF_cont (τ n) hτ₀).intervalIntegrable_of_Icc zero_le_one
      have hm := intervalIntegral.integral_mono_on zero_le_one hi
        (continuousOn_const.intervalIntegrable (μ := volume)) fun s hs ↦ hF_bd (τ n) hτ₀ s hs
      exact ⟨intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hF_nn (τ n) hτ₀ s hs,
        by simpa [I_fn] using hm⟩
  have hmap_lhs := Monotone.map_limsup_of_continuousAt
    (fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal hxy) (fun n ↦ I_fn (τ n))
    ENNReal.continuous_ofReal.continuousAt
    (Filter.isBoundedUnder_le_of_eventually_mem_Icc hI_nat_mem)
    (Filter.isCoboundedUnder_le_of_eventually_mem_Icc hI_nat_mem)
  have hrhs_ae : (fun s ↦ Filter.limsup (fun n ↦ f_enn n s) atTop) ≤ᵐ[μ₀]
      fun _ ↦ ENNReal.ofReal L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    have hs_mem_nat : ∀ᶠ n : ℕ in atTop, G n s ∈ Icc 0 B :=
      Eventually.of_forall fun n ↦ by
        have hτ₀ : τ₀ ≤ τ n := (le_max_left τ₀ n).trans (hτ_ge n)
        simpa [G, projIcc_of_mem zero_le_one hs_icc] using
          ⟨hF_nn (τ n) hτ₀ s hs_icc, hF_bd (τ n) hτ₀ s hs_icc⟩
    have hs_mem_real : ∀ᶠ r : ℝ in atTop, F r s ∈ Icc 0 B :=
      eventually_atTop.mpr ⟨τ₀, fun r hr ↦ ⟨hF_nn r hr s hs_icc, hF_bd r hr s hs_icc⟩⟩
    have hmap_pt := Monotone.map_limsup_of_continuousAt
      (fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal hxy) (fun n ↦ G n s)
      ENNReal.continuous_ofReal.continuousAt
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc hs_mem_nat)
      (Filter.isCoboundedUnder_le_of_eventually_mem_Icc hs_mem_nat)
    have hG_lim : Filter.limsup (fun n : ℕ ↦ G n s) atTop ≤ L := by
      have hG_eq : (fun n : ℕ ↦ G n s) = fun n ↦ F (τ n) s := by
        ext n; simp [G, projIcc_of_mem zero_le_one hs_icc]
      rw [hG_eq]
      exact (limsup_comp_le_of_tendsto hτ_top
        (Filter.isBoundedUnder_le_of_eventually_mem_Icc hs_mem_real)
        (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hs_mem_real) rfl).trans (hF_sup s hs_icc)
    calc Filter.limsup (fun n ↦ f_enn n s) atTop
        = Filter.limsup ((fun x ↦ ENNReal.ofReal x) ∘ fun n ↦ G n s) atTop := rfl
      _ = ENNReal.ofReal (Filter.limsup (fun n ↦ G n s) atTop) := hmap_pt.symm
      _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hG_lim
  have htot : ENNReal.ofReal (Filter.limsup (fun n ↦ I_fn (τ n)) atTop) ≤ ENNReal.ofReal L := by
    calc ENNReal.ofReal (Filter.limsup (fun n ↦ I_fn (τ n)) atTop)
        = Filter.limsup ((fun x ↦ ENNReal.ofReal x) ∘ fun n ↦ I_fn (τ n)) atTop := hmap_lhs
      _ = Filter.limsup (fun n ↦ ENNReal.ofReal (I_fn (τ n))) atTop := rfl
      _ ≤ ∫⁻ s, Filter.limsup (fun n ↦ f_enn n s) atTop ∂μ₀ := hfatou
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal L ∂μ₀ := lintegral_mono_ae hrhs_ae
      _ = ENNReal.ofReal L := by simp [hμ₀_one]
  exact hS_le_lim.trans ((ENNReal.ofReal_le_ofReal_iff hL).mp htot)

/-! ### 2. Uniform `μ`-Independent Trajectory Bound on Compact Parameter Sets -/

private lemma nudgedYZ_bound_Ici {θTilde : ℝ³} {μ : ℝ} {xObs : ℝ → ℝ} {X : ℝ → ℝ³}
    (hβ : 0 < θTilde 2) (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Ici 0) X) {t : ℝ}
    (ht : 0 ≤ t) :
    (X t 1) ^ 2 + (X t 2 - θTilde 1) ^ 2 ≤
      ((X 0 1) ^ 2 + (X 0 2 - θTilde 1) ^ 2) * Real.exp (-(2 * min 1 (θTilde 2 / 2)) * t) +
        nudgedYZBound θTilde * (1 - Real.exp (-(2 * min 1 (θTilde 2 / 2)) * t)) := by
  set m := min 1 (θTilde 2 / 2)
  have hm : 0 < m := lt_min zero_lt_one (half_pos hβ)
  let U : ℝ → ℝ := fun s ↦ (X s 1) ^ 2 + (X s 2 - θTilde 1) ^ 2
  let U' : ℝ → ℝ := fun s ↦ 2 * (X s 1 * nudgedLorenzField θTilde μ xObs s (X s) 1 +
    (X s 2 - θTilde 1) * nudgedLorenzField θTilde μ xObs s (X s) 2)
  have hXc : ContinuousOn X (Ici 0) := fun s hs ↦ (hX s hs).continuousWithinAt
  have hUc : ContinuousOn U (Ici 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hXc |>.pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn hXc |>.sub
        continuousOn_const).pow 2)
  have hUd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt U (U' s) (Ici s) s := fun s hs ↦ by
    obtain ⟨_, hd1, hd2⟩ := hasDerivWithinAt_iff_coords.mp ((hX s hs).mono (Ici_subset_Ici.mpr hs))
    exact ((hd1.pow 2).add ((hd2.sub_const _).pow 2)).congr_deriv (by dsimp only [U']; ring)
  have hUle : ∀ s ∈ Ici (0 : ℝ), U' s ≤ -(2 * m) * U s + θTilde 2 * (θTilde 1) ^ 2 := fun s _ ↦ by
    have hm1 := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (θTilde 2 / 2)) (sq_nonneg (X s 1))
    have hm2 := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (θTilde 2 / 2))
      (sq_nonneg (X s 2 - θTilde 1))
    have hid : U' s = -2 * (X s 1) ^ 2 - θTilde 2 * (X s 2 - θTilde 1) ^ 2 -
        θTilde 2 * (X s 2) ^ 2 + θTilde 2 * (θTilde 1) ^ 2 := by
      dsimp only [U']; simp only [nudgedLorenzField_apply_one, nudgedLorenzField_apply_two]; ring
    dsimp only [U]; rw [hid]
    have h2 : 0 ≤ θTilde 2 * (X s 2) ^ 2 := mul_nonneg hβ.le (sq_nonneg (X s 2))
    linarith only [hm1, hm2, h2]
  simpa only [U, sub_zero, nudgedYZBound_def] using
    ODE.le_affine_exp_of_hasDerivWithinAt_le (by positivity : 0 < 2 * m) hUc hUd hUle ht

private lemma nudgedX_sq_bound_Ici {θTilde : ℝ³} {μ K M_y : ℝ} {xObs : ℝ → ℝ} {X : ℝ → ℝ³}
    (hσ : 0 < θTilde 0) (hμ : 0 ≤ μ) (hObs : ∀ t ∈ Ici (0 : ℝ), |xObs t| ≤ K)
    (hy : ∀ t ∈ Ici (0 : ℝ), |X t 1| ≤ M_y)
    (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Ici 0) X) {t : ℝ} (ht : 0 ≤ t) :
    (X t 0) ^ 2 ≤ (X 0 0) ^ 2 * Real.exp (-(θTilde 0 + μ) * t) +
      ((θTilde 0 * M_y + μ * K) ^ 2 / (θTilde 0 + μ) ^ 2) *
        (1 - Real.exp (-(θTilde 0 + μ) * t)) := by
  have hrate : 0 < θTilde 0 + μ := by linarith
  let W : ℝ → ℝ := fun s ↦ (X s 0) ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * X s 0 * nudgedLorenzField θTilde μ xObs s (X s) 0
  have hXc : ContinuousOn X (Ici 0) := fun s hs ↦ (hX s hs).continuousWithinAt
  have hWc : ContinuousOn W (Ici 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hXc).pow 2
  have hWd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
    obtain ⟨hd0, _, _⟩ := hasDerivWithinAt_iff_coords.mp ((hX s hs).mono (Ici_subset_Ici.mpr hs))
    exact (hd0.pow 2).congr_deriv (by dsimp only [W']; ring)
  let c : ℝ := (θTilde 0 * M_y + μ * K) ^ 2 / (θTilde 0 + μ)
  have hWle : ∀ s ∈ Ici (0 : ℝ), W' s ≤ -(θTilde 0 + μ) * W s + c := fun s hs ↦ by
    have h0 : W' s = -2 * (θTilde 0 + μ) * (X s 0) ^ 2 +
        2 * (θTilde 0 * X s 1 + μ * xObs s) * X s 0 := by
      dsimp only [W']; rw [nudgedLorenzField_apply_zero]; ring
    have hlin : |θTilde 0 * X s 1 + μ * xObs s| ≤ θTilde 0 * M_y + μ * K := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hσ, abs_of_nonneg hμ]; gcongr; exacts [hy s hs, hObs s hs]
    have hmul : (θTilde 0 * X s 1 + μ * xObs s) * X s 0 ≤
        (θTilde 0 * M_y + μ * K) * |X s 0| :=
      (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hlin (abs_nonneg _)
    have hsq : 0 ≤ ((θTilde 0 * M_y + μ * K) - (θTilde 0 + μ) * |X s 0|) ^ 2 / (θTilde 0 + μ) :=
      div_nonneg (sq_nonneg _) hrate.le
    have hid : ((θTilde 0 * M_y + μ * K) - (θTilde 0 + μ) * |X s 0|) ^ 2 / (θTilde 0 + μ) =
        c + (θTilde 0 + μ) * |X s 0| ^ 2 - 2 * ((θTilde 0 * M_y + μ * K) * |X s 0|) := by
      dsimp only [c]; field_simp [hrate.ne']; ring
    rw [sq_abs] at hid
    dsimp only [W]; linarith only [h0, hmul, hsq, hid]
  have hgr := ODE.le_affine_exp_of_hasDerivWithinAt_le hrate hWc hWd hWle ht
  simpa only [sub_zero, show c / (θTilde 0 + μ) = (θTilde 0 * M_y + μ * K) ^ 2 / (θTilde 0 + μ) ^ 2
    by dsimp only [c]; rw [div_div, ← sq]] using hgr

/-- For any compact parameter set `U ⊆ {η | 0 < η 0 ∧ 0 < η 2}`, bounded continuous observation
`xObs` (`|xObs t| ≤ K`), and initial state `x̃₀`, there exists a `μ`-independent uniform bound
`M ≥ K` for `nudgedLorenzGlobalSol xObs 0 x̃₀ η μ` over all `η ∈ U`, `μ ≥ 0`, and `t ≥ 0`. -/
theorem exists_uniformBound_nudgedLorenzGlobalSol_of_compact {K : ℝ} {U : Set ℝ³}
    {xObs : ℝ → ℝ} (hU_comp : IsCompact U) (hU_pos : ∀ η ∈ U, 0 < η 0 ∧ 0 < η 2)
    (hx_cont : ContinuousOn xObs (Ici 0)) (hx_bd : ∀ t ∈ Ici (0 : ℝ), |xObs t| ≤ K)
    (xTilde₀ : ℝ³) :
    ∃ M : ℝ, K ≤ M ∧ ∀ η ∈ U, ∀ μ ≥ (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      ‖nudgedLorenzGlobalSol xObs 0 xTilde₀ η μ t‖ ≤ M := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hx_bd 0 le_rfl)
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨K, le_rfl, fun _ h ↦ h.elim⟩
  have hc (i : Fin 3) : ContinuousOn (fun η : ℝ³ ↦ η i) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
  have hcont_init : ContinuousOn (fun η : ℝ³ ↦ (xTilde₀ 1) ^ 2 + (xTilde₀ 2 - η 1) ^ 2) U :=
    continuousOn_const.add ((continuousOn_const.sub (hc 1)).pow 2)
  have hcont_yzB : ContinuousOn nudgedYZBound U := by
    have hmin_pos : ∀ η ∈ U, 2 * min (1 : ℝ) (η 2 / 2) ≠ 0 := fun η hη ↦
      mul_ne_zero two_ne_zero (lt_min zero_lt_one (half_pos (hU_pos η hη).2)).ne'
    have hraw : ContinuousOn (fun η : ℝ³ ↦ η 2 * (η 1) ^ 2 / (2 * min 1 (η 2 / 2))) U :=
      ((hc 2).mul ((hc 1).pow 2)).div
        (continuousOn_const.mul (continuousOn_const.inf ((hc 2).div_const 2))) hmin_pos
    exact hraw.congr fun η _ ↦ nudgedYZBound_def η
  obtain ⟨R_init, hR_init⟩ := hU_comp.exists_bound_of_continuousOn hcont_init
  obtain ⟨R_yzB, hR_yzB⟩ := hU_comp.exists_bound_of_continuousOn hcont_yzB
  obtain ⟨R_rho, hR_rho⟩ := hU_comp.exists_bound_of_continuousOn (hc 1)
  let R_yz : ℝ := max (max R_init 0) (max R_yzB 0)
  have hR_yz_nn : 0 ≤ R_yz := (le_max_right R_init 0).trans (le_max_left _ _)
  let R_rho_nn : ℝ := max R_rho 0
  let B_x : ℝ := max ((xTilde₀ 0) ^ 2) (max R_yz (K ^ 2))
  have hBx_nn : 0 ≤ B_x := (sq_nonneg _).trans (le_max_left _ _)
  let M : ℝ := max K (Real.sqrt (B_x + R_yz + (Real.sqrt R_yz + R_rho_nn) ^ 2))
  refine ⟨M, le_max_left _ _, fun η hη μ hμ t ht ↦ ?_⟩
  obtain ⟨hσ, hβ⟩ := hU_pos η hη
  let Y := nudgedLorenzGlobalSol xObs 0 xTilde₀ η μ
  have hY : IsNudgedLorenzTrajectory η μ xObs (Ici 0) Y :=
    isNudgedLorenzTrajectory_nudgedLorenzGlobalSol hσ hβ hμ hx_cont
  have hY0 : Y 0 = xTilde₀ := nudgedLorenzGlobalSol_init xObs 0 xTilde₀ η μ
  have hyz_init : (Y 0 1) ^ 2 + (Y 0 2 - η 1) ^ 2 ≤ R_yz := by
    rw [hY0]
    exact ((le_abs_self _).trans (hR_init η hη)).trans
      ((le_max_left R_init 0).trans (le_max_left _ _))
  have hyz_B : nudgedYZBound η ≤ R_yz :=
    ((le_abs_self _).trans (hR_yzB η hη)).trans ((le_max_left R_yzB 0).trans (le_max_right _ _))
  have hyz_all : ∀ s ∈ Ici (0 : ℝ), (Y s 1) ^ 2 + (Y s 2 - η 1) ^ 2 ≤ R_yz := fun s hs ↦ by
    have hm : 0 < min 1 (η 2 / 2) := lt_min zero_lt_one (half_pos hβ)
    have hbd := nudgedYZ_bound_Ici hβ hY hs
    have hexp_pos : 0 < Real.exp (-(2 * min 1 (η 2 / 2)) * s) := Real.exp_pos _
    have hexp_le : Real.exp (-(2 * min 1 (η 2 / 2)) * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs)
    have h1 : ((Y 0 1) ^ 2 + (Y 0 2 - η 1) ^ 2) * Real.exp (-(2 * min 1 (η 2 / 2)) * s) ≤
        R_yz * Real.exp (-(2 * min 1 (η 2 / 2)) * s) :=
      mul_le_mul_of_nonneg_right hyz_init hexp_pos.le
    have h2 : nudgedYZBound η * (1 - Real.exp (-(2 * min 1 (η 2 / 2)) * s)) ≤
        R_yz * (1 - Real.exp (-(2 * min 1 (η 2 / 2)) * s)) :=
      mul_le_mul_of_nonneg_right hyz_B (by linarith only [hexp_le])
    linarith only [hbd, h1, h2]
  let M_y : ℝ := Real.sqrt R_yz
  have hy_bd : ∀ s ∈ Ici (0 : ℝ), |Y s 1| ≤ M_y := fun s hs ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith only [hyz_all s hs, sq_nonneg (Y s 2 - η 1)])
  have hx0_bd := nudgedX_sq_bound_Ici hσ hμ hx_bd hy_bd hY ht
  have hrat : (η 0 * M_y + μ * K) ^ 2 / (η 0 + μ) ^ 2 ≤ max R_yz (K ^ 2) := by
    have hrate : 0 < η 0 + μ := by linarith
    rw [div_le_iff₀ (sq_pos_of_pos hrate)]
    have hM_nn : 0 ≤ M_y := Real.sqrt_nonneg R_yz
    have hsq : (η 0 * M_y + μ * K) ^ 2 ≤ ((η 0 + μ) * max M_y K) ^ 2 :=
      sq_le_sq' (by nlinarith only [hσ, hμ, hM_nn, hK, le_max_left M_y K])
        (by nlinarith only [hσ, hμ, le_max_left M_y K, le_max_right M_y K])
    have hmax_sq : (max M_y K) ^ 2 ≤ max R_yz (K ^ 2) := by
      rcases le_total M_y K with hMK | hKM
      · rw [max_eq_right hMK]; exact le_max_right _ _
      · rw [max_eq_left hKM, Real.sq_sqrt hR_yz_nn]; exact le_max_left _ _
    rw [mul_pow] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left hmax_sq (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hx0_sq : (Y t 0) ^ 2 ≤ B_x := by
    have hrate : 0 < η 0 + μ := by linarith
    have hexp_pos : 0 < Real.exp (-(η 0 + μ) * t) := Real.exp_pos _
    have hexp_le : Real.exp (-(η 0 + μ) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) ht)
    have h0_le : (Y 0 0) ^ 2 ≤ B_x := by rw [hY0]; exact le_max_left _ _
    have hrat_le : (η 0 * M_y + μ * K) ^ 2 / (η 0 + μ) ^ 2 ≤ B_x :=
      hrat.trans (le_max_right _ _)
    have h1 : (Y 0 0) ^ 2 * Real.exp (-(η 0 + μ) * t) ≤ B_x * Real.exp (-(η 0 + μ) * t) :=
      mul_le_mul_of_nonneg_right h0_le hexp_pos.le
    have h2 : (η 0 * M_y + μ * K) ^ 2 / (η 0 + μ) ^ 2 * (1 - Real.exp (-(η 0 + μ) * t)) ≤
        B_x * (1 - Real.exp (-(η 0 + μ) * t)) :=
      mul_le_mul_of_nonneg_right hrat_le (by linarith only [hexp_le])
    linarith only [hx0_bd, h1, h2]
  have hy_sq : (Y t 1) ^ 2 ≤ R_yz := by
    linarith only [hyz_all t ht, sq_nonneg (Y t 2 - η 1)]
  have hz_sq : (Y t 2) ^ 2 ≤ (Real.sqrt R_yz + R_rho_nn) ^ 2 := by
    have hdiff : |Y t 2 - η 1| ≤ Real.sqrt R_yz := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith only [hyz_all t ht, sq_nonneg (Y t 1)])
    have heta1 : |η 1| ≤ R_rho_nn := by
      have h1 : |η 1| ≤ R_rho := hR_rho η hη
      exact h1.trans (le_max_left _ _)
    have hz_abs : |Y t 2| ≤ Real.sqrt R_yz + R_rho_nn := by
      have htri : |Y t 2| ≤ |Y t 2 - η 1| + |η 1| := by
        simpa [sub_add_cancel] using abs_add_le (Y t 2 - η 1) (η 1)
      linarith only [htri, hdiff, heta1]
    rw [← sq_abs (Y t 2)]
    exact sq_le_sq' (by linarith only [abs_nonneg (Y t 2), Real.sqrt_nonneg R_yz,
      (le_max_right R_rho 0 : 0 ≤ R_rho_nn)]) hz_abs
  refine le_trans ?_ (le_max_right K (Real.sqrt (B_x + R_yz + (Real.sqrt R_yz + R_rho_nn) ^ 2)))
  rw [← Real.sqrt_sq (norm_nonneg (Y t))]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_eq_sum_coords]
  linarith only [hx0_sq, hy_sq, hz_sq]

/-! ### 3. Theorem 7(iii) (`\label{thrm7}` (iii)), Remark 2, Algorithm 1 & Chaotic Witness -/

private lemma lorenzMuThreshold_mono_K {K M : ℝ} {η : ℝ³} (hK : 0 ≤ K) (hKM : K ≤ M)
    (hβ : 0 < η 2) : lorenzMuThreshold K η ≤ lorenzMuThreshold M η := by
  rw [lorenzMuThreshold_def, lorenzMuThreshold_def]
  have h1 : (|η 0 + η 1| + K) ^ 2 ≤ (|η 0 + η 1| + M) ^ 2 :=
    sq_le_sq' (by linarith only [abs_nonneg (η 0 + η 1), hK, hKM]) (by linarith only [hKM])
  have h2 : K ^ 2 / η 2 ≤ M ^ 2 / η 2 :=
    div_le_div_of_nonneg_right (sq_le_sq' (by linarith only [hK, hKM]) hKM) hβ.le
  linarith only [h1, h2]

private lemma nudgedLorenzFunc_eq_globalSol {K μ τ T : ℝ} {η : ℝ³} {xObs : ℝ → ℝ}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hxObs : ContinuousOn xObs (Ici 0))
    (hx_bd : ∀ t ∈ Ici (0 : ℝ), |xObs t| ≤ K) (hσ : 0 < η 0) (hβ : 0 < η 2) (hμ₀ : 0 ≤ μ)
    (hμ : lorenzMuThreshold K η < μ) (xTilde₀ : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 (τ + T)) :
    nudgedLorenzFunc xObs τ T μ xTilde₀ η t = nudgedLorenzGlobalSol xObs 0 xTilde₀ η μ t := by
  have hab : 0 ≤ τ + T := add_nonneg hτ hT.le
  have h1 := (isNudgedLorenzTrajectory_nudgedLorenzFunc hab (hxObs.mono Icc_subset_Ici_self)
    (fun s hs ↦ hx_bd s hs.1) xTilde₀ (mem_nudgedAdmissibleOpen_iff.mpr ⟨hσ, hβ, hμ⟩))
  have h2 : IsNudgedLorenzTrajectory η μ xObs (Icc 0 (τ + T))
      (nudgedLorenzGlobalSol xObs 0 xTilde₀ η μ) := fun s hs ↦
    ((isNudgedLorenzTrajectory_nudgedLorenzGlobalSol hσ hβ hμ₀ hxObs) s hs.1).mono
      Icc_subset_Ici_self
  have h0 : nudgedLorenzFunc xObs τ T μ xTilde₀ η 0 = nudgedLorenzGlobalSol xObs 0 xTilde₀ η μ 0 :=
    by rw [nudgedLorenzFunc_zero, nudgedLorenzGlobalSol_init]
  exact eqOn_Icc_of_isNudgedLorenzTrajectory η μ xObs h1 h2 h0 ht

private lemma uniformBound_fderiv_obsMismatch_of_compact {K M μ : ℝ} {U : Set ℝ³} {xObs : ℝ → ℝ}
    (hK : 0 ≤ K) (hKM : K ≤ M) (hU_comp : IsCompact U) (hU_pos : ∀ η ∈ U, 0 < η 0 ∧ 0 < η 2)
    (hμ₀ : 0 ≤ μ) (hμ_M : ∀ η ∈ U, lorenzMuThreshold M η < μ) (hxObs : ContinuousOn xObs (Ici 0))
    (hx_bd : ∀ t ∈ Ici (0 : ℝ), |xObs t| ≤ K) (xTilde₀ : ℝ³)
    (hSol_bd : ∀ η ∈ U, ∀ t ∈ Ici (0 : ℝ), ‖nudgedLorenzGlobalSol xObs 0 xTilde₀ η μ t‖ ≤ M) :
    ∃ B₀ ≥ (0 : ℝ), ∀ (τ T : ℝ) (hτ : 0 ≤ τ) (hT : 0 < T), ∀ η ∈ U, ∀ h : ℝ³,
      ‖fderiv ℝ (obsMismatchPath xObs τ T μ hτ hT.le (hxObs.mono fun _ hr ↦ hτ.trans hr.1)
        xTilde₀) η h‖ ≤ B₀ * ‖h‖ := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨0, le_rfl, fun _ _ _ _ _ h ↦ h.elim⟩
  have hc (i : Fin 3) : ContinuousOn (fun η : ℝ³ ↦ η i) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
  have hcont_den : ContinuousOn (fun η : ℝ³ ↦ min (1 / 4 : ℝ) (η 2)) U :=
    continuousOn_const.inf (hc 2)
  have hcont_ratio : ContinuousOn
      (fun η : ℝ³ ↦ (16 * M ^ 2 + 2 * M ^ 2 / η 2) / min (1 / 4 : ℝ) (η 2)) U :=
    (continuousOn_const.add (continuousOn_const.div (hc 2)
      fun η hη ↦ (hU_pos η hη).2.ne')).div hcont_den
      fun η hη ↦ (lt_min (by norm_num) (hU_pos η hη).2).ne'
  obtain ⟨R, hR⟩ := hU_comp.exists_bound_of_continuousOn hcont_ratio
  let B₀ : ℝ := Real.sqrt (max R 0)
  refine ⟨B₀, Real.sqrt_nonneg _, fun τ T hτ hT η hη h ↦ ?_⟩
  obtain ⟨hσ, hβ⟩ := hU_pos η hη
  have hμ_K : lorenzMuThreshold K η < μ := (lorenzMuThreshold_mono_K hK hKM hβ).trans_lt (hμ_M η hη)
  have hη_adm : η ∈ nudgedAdmissibleOpen K μ :=
    mem_nudgedAdmissibleOpen_iff.mpr ⟨hσ, hβ, hμ_K⟩
  have hx_icc : ContinuousOn xObs (Icc 0 (τ + T)) := hxObs.mono Icc_subset_Ici_self
  have hx_bd_icc : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K := fun t ht ↦ hx_bd t ht.1
  have hX_bd_icc : ∀ t ∈ Icc 0 (τ + T), ‖nudgedLorenzFunc xObs τ T μ xTilde₀ η t‖ ≤ M :=
    fun t ht ↦ by
      rw [nudgedLorenzFunc_eq_globalSol hτ hT hxObs hx_bd hσ hβ hμ₀ hμ_K xTilde₀ ht]
      exact hSol_bd η hη t ht.1
  have hderiv_eq := (contDiffOn_obsMismatchPath hτ hT hx_icc hx_bd_icc xTilde₀).2 η hη_adm h
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have ht_icc : t.1 ∈ Icc 0 (τ + T) := ⟨hτ.trans t.2.1, t.2.2⟩
  have hpt_sq := norm_sq_fderiv_nudgedLorenzPath_le (add_nonneg hτ hT.le) hx_icc hx_bd_icc
    xTilde₀ hη_adm hX_bd_icc (hμ_M η hη) h ht_icc
  have hcoord_sq : ‖(fderiv ℝ (obsMismatchPath xObs τ T μ hτ hT.le
      (hxObs.mono fun _ hr ↦ hτ.trans hr.1) xTilde₀) η h) t‖ ^ 2 ≤
      ((16 * M ^ 2 + 2 * M ^ 2 / η 2) / min (1 / 4 : ℝ) (η 2)) * ‖h‖ ^ 2 := by
    rw [hderiv_eq t, Real.norm_eq_abs, sq_abs, neg_sq]
    have h0 := (coord_abs_le_norm
      ((fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) η h) ⟨t.1, ht_icc⟩) 0)
    have h1 : ((fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) η h) ⟨t.1, ht_icc⟩ 0) ^ 2 ≤
        ‖(fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) η h) ⟨t.1, ht_icc⟩‖ ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith only [abs_nonneg ((fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀)
        η h) ⟨t.1, ht_icc⟩ 0), norm_nonneg ((fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) η h)
        ⟨t.1, ht_icc⟩)]) h0
    refine h1.trans (hpt_sq.trans_eq (by ring))
  have hR_le : (16 * M ^ 2 + 2 * M ^ 2 / η 2) / min (1 / 4 : ℝ) (η 2) ≤ max R 0 :=
    ((le_abs_self _).trans (hR η hη)).trans (le_max_left _ _)
  have hsq_le : ‖(fderiv ℝ (obsMismatchPath xObs τ T μ hτ hT.le
      (hxObs.mono fun _ hr ↦ hτ.trans hr.1) xTilde₀) η h) t‖ ^ 2 ≤ (B₀ * ‖h‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_max_right R 0)]
    exact hcoord_sq.trans (mul_le_mul_of_nonneg_right hR_le (sq_nonneg _))
  exact le_of_sq_le_sq hsq_le (by positivity)

private lemma continuousOn_coordZero_ici {θ : ℝ³} {X : ℝ → ℝ³}
    (hX : IsLorenzTrajectory θ (Ici 0) X) : ContinuousOn (fun s ↦ X s 0) (Ici 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
    fun s hs ↦ (hX s hs).continuousWithinAt

private lemma continuousOn_coordZero_win {θ : ℝ³} {X : ℝ → ℝ³}
    (hX : IsLorenzTrajectory θ (Ici 0) X) {τ T : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
  (continuousOn_coordZero_ici hX).mono fun _ hr ↦ hτ.trans hr.1

/-- Theorem 7(iii) (uniform-bound version, `\label{thrm7}` (iii)): on any compact convex
parameter neighborhood `U ⊆ {η | 0 < η 0 ∧ 0 < η 2}` with uniform forward nudged bound `M ≥ K`
and `μ > lorenzMuThreshold M η` on `U`, the post-transient linearized coercivity and variation
conditions imply `‖θ - θ*‖ ≤ (2 / α) * √(C_{\mathrm{lim}}(θ))` for all `θ ∈ U`. -/
theorem lorenzPostTransientCost_param_sub_le_of_uniform {K M μ T α : ℝ} {U : Set ℝ³} {θStar : ℝ³}
    {X : ℝ → ℝ³} (hμ₀ : 0 ≤ μ) (hT : 0 < T) (hα : 0 < α)
    (hX : IsLorenzTrajectory θStar (Ici 0) X) (hX_bd : ∀ t ∈ Ici (0 : ℝ), ‖X t‖ ≤ K)
    (hKM : K ≤ M) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (hθStar : θStar ∈ U)
    (hU_pos : ∀ η ∈ U, 0 < η 0 ∧ 0 < η 2) (hμ_M : ∀ η ∈ U, lorenzMuThreshold M η < μ)
    (xTilde₀ : ℝ³)
    (hSol_bd : ∀ η ∈ U, ∀ t ∈ Ici (0 : ℝ),
      ‖nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ η μ t‖ ≤ M)
    (hcoerc : ∀ h : ℝ³,
      α * ‖h‖ ≤ Filter.liminf (fun τ : ℝ ↦
        if hτ : 0 ≤ τ then
          let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
              fun s hs ↦ ((hX s (hτ.trans hs.1)).continuousWithinAt.mono
                fun _ (hr : _ ∈ Icc τ (τ + T)) ↦ hτ.trans hr.1))
          l2WindowNorm τ T (extendWindow τ T hT.le
            (fderiv ℝ (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀)
              θStar h))
        else 0) atTop)
    (hlip : ∀ η ∈ U, ∀ h : ℝ³,
      Filter.limsup (fun τ : ℝ ↦
        if hτ : 0 ≤ τ then
          let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
              fun s hs ↦ ((hX s (hτ.trans hs.1)).continuousWithinAt.mono
                fun _ (hr : _ ∈ Icc τ (τ + T)) ↦ hτ.trans hr.1))
          let Ψ := obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀
          l2WindowNorm τ T (extendWindow τ T hT.le ((fderiv ℝ Ψ η - fderiv ℝ Ψ θStar) h))
        else 0) atTop ≤ (α / 2) * ‖h‖)
    {θ : ℝ³} (hθ : θ ∈ U) :
    ‖θ - θStar‖ ≤ (2 / α) * Real.sqrt (lorenzPostTransientCost (fun t ↦ X t 0)
      (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) T) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hX_bd 0 le_rfl)
  have hxObs_ici := continuousOn_coordZero_ici hX
  have hx_bd_abs : ∀ t ∈ Ici (0 : ℝ), |X t 0| ≤ K :=
    fun t ht ↦ (coord_abs_le_norm (X t) 0).trans (hX_bd t ht)
  obtain ⟨B₀, hB₀, hB₀_bd⟩ := uniformBound_fderiv_obsMismatch_of_compact hK hKM hU_comp hU_pos
    hμ₀ hμ_M hxObs_ici hx_bd_abs xTilde₀ hSol_bd
  let h := θ - θStar
  let g₀ : ℝ → ℝ := fun τ ↦
    if hτ : 0 ≤ τ then
      let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
        continuousOn_coordZero_win hX hτ
      l2WindowNorm τ T (extendWindow τ T hT.le
        (fderiv ℝ (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀)
          θStar h))
    else 0
  let g₁ : ℝ → ℝ := fun τ ↦
    Real.sqrt (lorenzDelayedCost (fun t ↦ X t 0)
      (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) τ T)
  let g₂ : ℝ → ℝ := fun τ ↦
    if hτ : 0 ≤ τ then
      let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
        continuousOn_coordZero_win hX hτ
      l2WindowNorm τ T (extendWindow τ T hT.le
        (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀ θStar))
    else 0
  let F : ℝ → ℝ → ℝ := fun τ s ↦
    if hτ : 0 ≤ τ then
      let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
        continuousOn_coordZero_win hX hτ
      let Ψ := obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀
      l2WindowNorm τ T (extendWindow τ T hT.le
        ((fderiv ℝ Ψ (θStar + (projIcc 0 1 zero_le_one s : ℝ) • h) - fderiv ℝ Ψ θStar) h))
    else 0
  let g₃ : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..1, F τ s
  have hg₀_bd : ∀ᶠ τ in atTop, g₀ τ ∈ Icc 0 (B₀ * ‖h‖) :=
    eventually_atTop.mpr ⟨0, fun τ hτ ↦ by
      simp only [g₀, dite_eq_left hτ]
      refine ⟨l2WindowNorm_nonneg _ _ _, ?_⟩
      exact (l2WindowNorm_extendWindow_le_norm hT.le _).trans
        (hB₀_bd τ T hτ hT θStar hθStar h)⟩
  obtain ⟨hσ_th, hβ_th⟩ := hU_pos θ hθ
  have hμ_th : lorenzMuThreshold K θ < μ :=
    (lorenzMuThreshold_mono_K hK hKM hβ_th).trans_lt (hμ_M θ hθ)
  have hdel_mem : ∀ᶠ τ in atTop, lorenzDelayedCost (fun t ↦ X t 0)
      (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) τ T ∈
      Icc 0 ((M + K) ^ 2) :=
    eventually_atTop.mpr ⟨0, fun τ hτ ↦ ⟨lorenzDelayedCost_nonneg _ _ τ hT.le, by
      rw [lorenzDelayedCost_def]
      have hXc : ContinuousOn (fun t ↦ X t 0) (Icc τ (τ + T)) :=
        hxObs_ici.mono fun _ hr ↦ hτ.trans hr.1
      have hYc : ContinuousOn
          (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) (Icc τ (τ + T)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn fun s hs ↦
          ((isNudgedLorenzTrajectory_nudgedLorenzGlobalSol hσ_th hβ_th hμ₀ hxObs_ici) s
            (hτ.trans hs.1)).continuousWithinAt.mono fun _ (hr : _ ∈ Icc τ (τ + T)) ↦
              hτ.trans hr.1
      have hi : IntervalIntegrable (fun t ↦
          (nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0 - X t 0) ^ 2)
          volume τ (τ + T) := ((hYc.sub hXc).pow 2).intervalIntegrable_of_Icc (by linarith)
      have hpt : ∀ t ∈ Icc τ (τ + T),
          (nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0 - X t 0) ^ 2 ≤
            (M + K) ^ 2 := fun t ht ↦ by
        have h1 := (coord_abs_le_norm
          (nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t) 0).trans
          (hSol_bd θ hθ t (hτ.trans ht.1))
        have h2 := hx_bd_abs t (hτ.trans ht.1)
        rw [← sq_abs]
        exact sq_le_sq'
          (by linarith only [abs_nonneg (nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0 -
            X t 0), hK, hKM])
          ((abs_sub _ _).trans (add_le_add h1 h2))
      have hm := intervalIntegral.integral_mono_on (by linarith : τ ≤ τ + T) hi
        (continuousOn_const.intervalIntegrable (μ := volume)) hpt
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hm
      calc (1 / T) * ∫ t in τ..(τ + T),
            (nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0 - X t 0) ^ 2
          ≤ (1 / T) * (T * (M + K) ^ 2) :=
            mul_le_mul_of_nonneg_left hm (one_div_nonneg.mpr hT.le)
        _ = (M + K) ^ 2 := by field_simp [hT.ne']⟩⟩
  have hg₁_mem : ∀ᶠ τ in atTop, g₁ τ ∈ Icc 0 (M + K) :=
    hdel_mem.mono fun τ hτ ↦ ⟨Real.sqrt_nonneg _,
      (Real.sqrt_le_sqrt hτ.2).trans_eq (Real.sqrt_sq (by linarith only [hK, hKM]))⟩
  have hg₁_lim : Filter.limsup g₁ atTop = Real.sqrt (lorenzPostTransientCost (fun t ↦ X t 0)
      (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) T) := by
    rw [lorenzPostTransientCost_def]
    exact (Monotone.map_limsup_of_continuousAt (fun _ _ hxy ↦ Real.sqrt_le_sqrt hxy) _
      Real.continuous_sqrt.continuousAt
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc hdel_mem)
      (Filter.isCoboundedUnder_le_of_eventually_mem_Icc hdel_mem)).symm
  obtain ⟨hσ_s, hβ_s⟩ := hU_pos θStar hθStar
  have hμ_s : lorenzMuThreshold K θStar < μ :=
    (lorenzMuThreshold_mono_K hK hKM hβ_s).trans_lt (hμ_M θStar hθStar)
  have hg₂_lim : Tendsto g₂ atTop (𝓝 0) := by
    set γ := lorenzSyncRate K θStar μ
    have hγ : 0 < γ := lorenzSyncRate_pos hβ_s hμ_s
    let C₂ := Real.sqrt ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) * ‖X 0 - xTilde₀‖
    have hlim2 := Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ C₂
    refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun τ hτ ↦ by
      simp only [g₂, dite_eq_left hτ]; exact l2WindowNorm_nonneg _ _ _⟩)
      (eventually_atTop.mpr ⟨0, fun τ hτ ↦ ?_⟩) hlim2
    simp only [g₂, dite_eq_left hτ]
    have hbd := l2WindowNorm_obsMismatchPath_trueParam_le hτ hT
      (mem_nudgedAdmissibleOpen_iff.mpr ⟨hσ_s, hβ_s, hμ_s⟩)
      (fun t ht ↦ (hX t ht.1).mono Icc_subset_Ici_self)
      (fun t ht ↦ hX_bd t ht.1) xTilde₀
    refine hbd.trans_eq ?_
    dsimp only [C₂, γ]; ring
  have hg₂_mem : ∀ᶠ τ in atTop, g₂ τ ∈ Icc 0 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      (tendsto_order.mp hg₂_lim).2 1 zero_lt_one] with τ hτ hlt
    exact ⟨by simp only [g₂, dite_eq_left hτ]; exact l2WindowNorm_nonneg _ _ _, hlt.le⟩
  have hF_cont : ∀ τ ≥ (0 : ℝ), ContinuousOn (F τ) (Icc 0 1) := fun τ hτ ↦ by
    let Ψ := obsMismatchPath (fun r ↦ X r 0) τ T μ hτ hT.le (continuousOn_coordZero_win hX hτ)
      xTilde₀
    have hΨ_c1 := (contDiffOn_obsMismatchPath (μ := μ) hτ hT
      (hxObs_ici.mono Icc_subset_Ici_self) (fun t ht ↦ hx_bd_abs t ht.1) xTilde₀).1
    have hfderiv_cont : ContinuousOn (fderiv ℝ Ψ) (nudgedAdmissibleOpen K μ) :=
      hΨ_c1.continuousOn_fderiv_of_isOpen (isOpen_nudgedAdmissibleOpen K μ) le_rfl
    have hseg : ∀ s : Icc (0 : ℝ) 1, θStar + (s : ℝ) • h ∈ nudgedAdmissibleOpen K μ := fun s ↦ by
      have hm := hU_conv.add_smul_sub_mem hθStar hθ s.2
      obtain ⟨hs0, hs2⟩ := hU_pos _ hm
      exact mem_nudgedAdmissibleOpen_iff.mpr
        ⟨hs0, hs2, (lorenzMuThreshold_mono_K hK hKM hs2).trans_lt (hμ_M _ hm)⟩
    have hc_sub : Continuous (fun s : Icc (0 : ℝ) 1 ↦
        (fderiv ℝ Ψ (θStar + (s : ℝ) • h) - fderiv ℝ Ψ θStar) h) :=
      (ContinuousLinearMap.apply ℝ (C(Icc τ (τ + T), ℝ)) h).continuous.comp
        ((hfderiv_cont.comp_continuous
          (continuous_const.add (continuous_subtype_val.smul continuous_const)) hseg).sub
            continuous_const)
    have hc := continuous_l2WindowNorm_extendWindow_comp hT.le
      (hc_sub.comp (continuous_projIcc (h := zero_le_one)))
    exact hc.continuousOn.congr fun s _ ↦ by simp only [F, dite_eq_left hτ]; rfl
  have hF_nn : ∀ τ ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ F τ s := fun τ hτ s _ ↦ by
    simp only [F, dite_eq_left hτ]; exact l2WindowNorm_nonneg _ _ _
  have hF_bd : ∀ τ ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, F τ s ≤ 2 * (B₀ * ‖h‖) := fun τ hτ s hs ↦ by
    simp only [F, dite_eq_left hτ, projIcc_of_mem zero_le_one hs]
    have hη_s : θStar + s • h ∈ U := hU_conv.add_smul_sub_mem hθStar hθ hs
    let Ψ := obsMismatchPath (fun r ↦ X r 0) τ T μ hτ hT.le (continuousOn_coordZero_win hX hτ)
      xTilde₀
    refine (l2WindowNorm_extendWindow_le_norm hT.le _).trans ?_
    change ‖(fderiv ℝ Ψ (θStar + s • h) - fderiv ℝ Ψ θStar) h‖ ≤ 2 * (B₀ * ‖h‖)
    calc ‖(fderiv ℝ Ψ (θStar + s • h) - fderiv ℝ Ψ θStar) h‖
        ≤ ‖fderiv ℝ Ψ (θStar + s • h) h‖ + ‖fderiv ℝ Ψ θStar h‖ := by
          rw [sub_apply]; exact norm_sub_le _ _
      _ ≤ B₀ * ‖h‖ + B₀ * ‖h‖ :=
          add_le_add (hB₀_bd τ T hτ hT _ hη_s h) (hB₀_bd τ T hτ hT θStar hθStar h)
      _ = 2 * (B₀ * ‖h‖) := by ring
  have hg₃_lim : Filter.limsup g₃ atTop ≤ (α / 2) * ‖h‖ :=
    limsup_intervalIntegral_le_of_bounded (by positivity) hF_cont hF_nn hF_bd
      fun s hs ↦ by
        have hη_s : θStar + s • h ∈ U := hU_conv.add_smul_sub_mem hθStar hθ hs
        have hcongr : (fun τ : ℝ ↦ F τ s) =ᶠ[atTop] fun τ : ℝ ↦
            if hτ : 0 ≤ τ then
              let hxObs_win : ContinuousOn (fun r ↦ X r 0) (Icc τ (τ + T)) :=
                ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
                  fun r hr ↦ ((hX r (hτ.trans hr.1)).continuousWithinAt.mono
                    fun _ (hr' : _ ∈ Icc τ (τ + T)) ↦ hτ.trans hr'.1))
              let Ψ := obsMismatchPath (fun r ↦ X r 0) τ T μ hτ hT.le hxObs_win xTilde₀
              l2WindowNorm τ T (extendWindow τ T hT.le
                ((fderiv ℝ Ψ (θStar + s • h) - fderiv ℝ Ψ θStar) h))
            else 0 :=
          eventually_atTop.mpr ⟨0, fun τ hτ ↦ by
            simp only [F, dite_eq_left hτ, projIcc_of_mem zero_le_one hs]⟩
        rw [Filter.limsup_congr hcongr]
        exact hlip (θStar + s • h) hη_s h
  have hg₃_mem : ∀ᶠ τ in atTop, g₃ τ ∈ Icc 0 (2 * (B₀ * ‖h‖)) :=
    eventually_atTop.mpr ⟨0, fun τ hτ ↦ by
      have hi : IntervalIntegrable (F τ) volume 0 1 :=
        (hF_cont τ hτ).intervalIntegrable_of_Icc zero_le_one
      have hm := intervalIntegral.integral_mono_on zero_le_one hi
        (continuousOn_const.intervalIntegrable (μ := volume)) fun s hs ↦ hF_bd τ hτ s hs
      exact ⟨intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hF_nn τ hτ s hs,
        by simpa [g₃] using hm⟩⟩
  have hle_pt : ∀ᶠ τ in atTop, g₀ τ ≤ g₁ τ + g₂ τ + g₃ τ :=
    eventually_atTop.mpr ⟨0, fun τ hτ ↦ by
      have hlin := obsMismatch_linearization_ineq hτ hT
        (fun t ht ↦ (hX t ht.1).mono Icc_subset_Ici_self)
        (fun t ht ↦ hX_bd t ht.1)
        (fun η hη ↦ mem_nudgedAdmissibleOpen_iff.mpr ⟨(hU_pos η hη).1, (hU_pos η hη).2,
          (lorenzMuThreshold_mono_K hK hKM (hU_pos η hη).2).trans_lt (hμ_M η hη)⟩)
        hU_conv hθStar hθ xTilde₀
      have hcost_eq : lorenzDelayedCost (fun t ↦ X t 0)
            (fun t ↦ nudgedLorenzFunc (fun s ↦ X s 0) τ T μ xTilde₀ θ t 0) τ T =
          lorenzDelayedCost (fun t ↦ X t 0)
            (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) τ T := by
        rw [lorenzDelayedCost_def, lorenzDelayedCost_def]; congr 1
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith)] at ht
        rw [nudgedLorenzFunc_eq_globalSol hτ hT hxObs_ici hx_bd_abs hσ_th hβ_th hμ₀ hμ_th
          xTilde₀ ⟨hτ.trans ht.1, ht.2⟩]
      simp only [g₀, g₁, g₂, g₃, F, dite_eq_left hτ]
      rw [← hcost_eq]; exact hlin⟩
  have hg₁₂_mem : ∀ᶠ τ in atTop, (g₁ τ + g₂ τ) ∈ Icc 0 (M + K + 1) :=
    hg₁_mem.and hg₂_mem |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨add_nonneg h1.1 h2.1, add_le_add h1.2 h2.2⟩
  have hg_sum_mem : ∀ᶠ τ in atTop, (g₁ τ + g₂ τ + g₃ τ) ∈ Icc 0 (M + K + 1 + 2 * (B₀ * ‖h‖)) :=
    hg₁₂_mem.and hg₃_mem |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨add_nonneg h1.1 h2.1, add_le_add h1.2 h2.2⟩
  have hchain : α * ‖h‖ ≤
      Filter.limsup g₁ atTop + Filter.limsup g₂ atTop + Filter.limsup g₃ atTop := by
    calc α * ‖h‖ ≤ Filter.liminf g₀ atTop := hcoerc h
      _ ≤ Filter.limsup g₀ atTop := Filter.liminf_le_limsup_of_eventually_mem_Icc hg₀_bd
      _ ≤ Filter.limsup (fun τ ↦ g₁ τ + g₂ τ + g₃ τ) atTop :=
          Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc hg₀_bd hg_sum_mem hle_pt
      _ ≤ Filter.limsup (fun τ ↦ g₁ τ + g₂ τ) atTop + Filter.limsup g₃ atTop :=
          Filter.limsup_add_le_of_eventually_mem_Icc hg₁₂_mem hg₃_mem
      _ ≤ (Filter.limsup g₁ atTop + Filter.limsup g₂ atTop) + Filter.limsup g₃ atTop :=
          add_le_add (Filter.limsup_add_le_of_eventually_mem_Icc hg₁_mem hg₂_mem) le_rfl
  rw [hg₁_lim, hg₂_lim.limsup_eq, add_zero] at hchain
  have hhalf : (α / 2) * ‖h‖ ≤ Real.sqrt (lorenzPostTransientCost (fun t ↦ X t 0)
      (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) T) :=
    by linarith only [hchain, hg₃_lim]
  have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 / α)
  rwa [← mul_assoc, show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'], one_mul] at hmul

/-- Threshold existence for Theorem 7(iii): for any compact convex neighborhood
`U ⊆ {η | 0 < η 0 ∧ 0 < η 2}`, bounded Lorenz trajectory `X` on `[0, ∞)`, and `x̃₀`, there
exists `μ₀ ≥ 0` such that for all `μ > μ₀`, `T > 0`, `α > 0`, the post-transient nondegeneracy
hypotheses yield `‖θ - θ*‖ ≤ (2 / α) * √(C_{\mathrm{lim}}(θ))` for every `θ ∈ U`. -/
theorem exists_muThreshold_postTransient_recovery {K : ℝ} {U : Set ℝ³} {θStar : ℝ³}
    {X : ℝ → ℝ³} (hX : IsLorenzTrajectory θStar (Ici 0) X)
    (hX_bd : ∀ t ∈ Ici (0 : ℝ), ‖X t‖ ≤ K) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hθStar : θStar ∈ U) (hU_pos : ∀ η ∈ U, 0 < η 0 ∧ 0 < η 2) (xTilde₀ : ℝ³) :
    ∃ M μ₀ : ℝ, K ≤ M ∧ 0 ≤ μ₀ ∧
      (∀ η ∈ U, ∀ μ ≥ (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
        ‖nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ η μ t‖ ≤ M) ∧
      (∀ μ > μ₀, ∀ η ∈ U, lorenzMuThreshold M η < μ) ∧
      ∀ μ > μ₀, ∀ T : ℝ, ∀ hT : 0 < T, ∀ α > (0 : ℝ),
        (∀ h : ℝ³,
          α * ‖h‖ ≤ Filter.liminf (fun τ : ℝ ↦
            if hτ : 0 ≤ τ then
              let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
                ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
                  fun s hs ↦ ((hX s (hτ.trans hs.1)).continuousWithinAt.mono
                    fun _ (hr : _ ∈ Icc τ (τ + T)) ↦ hτ.trans hr.1))
              l2WindowNorm τ T (extendWindow τ T hT.le
                (fderiv ℝ (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le
                  hxObs_win xTilde₀) θStar h))
            else 0) atTop) →
        (∀ η ∈ U, ∀ h : ℝ³,
          Filter.limsup (fun τ : ℝ ↦
            if hτ : 0 ≤ τ then
              let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
                ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
                  fun s hs ↦ ((hX s (hτ.trans hs.1)).continuousWithinAt.mono
                    fun _ (hr : _ ∈ Icc τ (τ + T)) ↦ hτ.trans hr.1))
              let Ψ := obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀
              l2WindowNorm τ T (extendWindow τ T hT.le ((fderiv ℝ Ψ η - fderiv ℝ Ψ θStar) h))
            else 0) atTop ≤ (α / 2) * ‖h‖) →
        ∀ θ ∈ U, ‖θ - θStar‖ ≤ (2 / α) * Real.sqrt (lorenzPostTransientCost (fun t ↦ X t 0)
          (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) T) := by
  have hx_bd_abs : ∀ t ∈ Ici (0 : ℝ), |X t 0| ≤ K :=
    fun t ht ↦ (coord_abs_le_norm (X t) 0).trans (hX_bd t ht)
  obtain ⟨M, hKM, hSol_bd⟩ := exists_uniformBound_nudgedLorenzGlobalSol_of_compact
    hU_comp hU_pos (continuousOn_coordZero_ici hX) hx_bd_abs xTilde₀
  have hc (i : Fin 3) : ContinuousOn (fun η : ℝ³ ↦ η i) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
  have hcont_mu : ContinuousOn (lorenzMuThreshold M) U :=
    ((((((hc 0).add (hc 1)).abs.add continuousOn_const).pow 2).add
      (continuousOn_const.div (hc 2) fun η hη ↦ (hU_pos η hη).2.ne')).add
        continuousOn_const).sub (hc 0) |>.congr fun η _ ↦ lorenzMuThreshold_def M η
  obtain ⟨R_mu, hR_mu⟩ := hU_comp.exists_bound_of_continuousOn hcont_mu
  let μ₀ : ℝ := max R_mu 0
  have hμ_M : ∀ μ > μ₀, ∀ η ∈ U, lorenzMuThreshold M η < μ := fun μ hμ η hη ↦
    (((le_abs_self _).trans (hR_mu η hη)).trans (le_max_left R_mu 0)).trans_lt hμ
  refine ⟨M, μ₀, hKM, le_max_right _ _, hSol_bd, hμ_M,
    fun μ hμ T hT α hα hcoerc hlip θ hθ ↦ ?_⟩
  exact lorenzPostTransientCost_param_sub_le_of_uniform ((le_max_right _ _).trans hμ.le) hT hα
    hX hX_bd hKM hU_comp hU_conv hθStar hU_pos (hμ_M μ hμ) xTilde₀
    (fun η hη t ht ↦ hSol_bd η hη μ ((le_max_right _ _).trans hμ.le) t ht) hcoerc hlip hθ

/-- Remark 2 Gram-eigenvalue coercivity criterion: if `G_{τ, T}` is positive definite for all
`τ ≥ 0` and `liminf_{τ → ∞} λ_min(G_{τ, T}) ≥ λ₀ > 0`, while the nudged trajectory at `θ*` stays
bounded by `M` with `lorenzMuThreshold M θ* < μ`, then
`liminf_{τ → ∞} ‖Dℱ(θ*) h‖_{L²(τ, τ + T)} ≥ √(λ₀ / T) ‖h‖` for all `h ∈ ℝ³`. -/
theorem liminf_fderiv_obsMismatch_ge_of_minEigenvalue {K M μ T lam₀ : ℝ} {θStar : ℝ³}
    {X : ℝ → ℝ³} (hσ : 0 < θStar 0) (hβ : 0 < θStar 2) (hμ₀ : 0 ≤ μ) (hT : 0 < T)
    (hlam₀ : 0 < lam₀) (hX : IsLorenzTrajectory θStar (Ici 0) X)
    (hX_bd : ∀ t ∈ Ici (0 : ℝ), ‖X t‖ ≤ K) (hKM : K ≤ M)
    (hμ_M : lorenzMuThreshold M θStar < μ) (xTilde₀ : ℝ³)
    (hSol_bd : ∀ t ∈ Ici (0 : ℝ), ‖nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θStar μ t‖ ≤ M)
    (hG : ∀ τ ≥ (0 : ℝ), (nudgedSensitivityGramMatrix (fun t ↦ X t 0) τ T μ xTilde₀ θStar).PosDef)
    (hlim_eig : lam₀ ≤ Filter.liminf (fun τ : ℝ ↦
      if _hτ : 0 ≤ τ then
        (nudgedSensitivityGramMatrix_isHermitian (fun t ↦ X t 0) τ T μ xTilde₀ θStar).minEigenvalue
      else 0) atTop) (h : ℝ³) :
    Real.sqrt (lam₀ / T) * ‖h‖ ≤ Filter.liminf (fun τ : ℝ ↦
      if hτ : 0 ≤ τ then
        let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
            fun s hs ↦ ((hX s (hτ.trans hs.1)).continuousWithinAt.mono
              fun _ (hr : _ ∈ Icc τ (τ + T)) ↦ hτ.trans hr.1))
        l2WindowNorm τ T (extendWindow τ T hT.le
          (fderiv ℝ (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀)
            θStar h))
      else 0) atTop := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hX_bd 0 le_rfl)
  have hxObs_ici := continuousOn_coordZero_ici hX
  have hx_bd_abs : ∀ t ∈ Ici (0 : ℝ), |X t 0| ≤ K :=
    fun t ht ↦ (coord_abs_le_norm (X t) 0).trans (hX_bd t ht)
  obtain ⟨B₀, hB₀, hB₀_bd⟩ := uniformBound_fderiv_obsMismatch_of_compact hK hKM isCompact_singleton
    (fun η (hη : η = θStar) ↦ hη ▸ ⟨hσ, hβ⟩) hμ₀ (fun η (hη : η = θStar) ↦ hη ▸ hμ_M)
    hxObs_ici hx_bd_abs xTilde₀ (fun η (hη : η = θStar) ↦ hη ▸ hSol_bd)
  let f : ℝ → ℝ := fun τ ↦
    if hτ : 0 ≤ τ then
      let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
        continuousOn_coordZero_win hX hτ
      l2WindowNorm τ T (extendWindow τ T hT.le
        (fderiv ℝ (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀)
          θStar h))
    else 0
  let eig : ℝ → ℝ := fun τ ↦
    if _hτ : 0 ≤ τ then
      (nudgedSensitivityGramMatrix_isHermitian (fun t ↦ X t 0) τ T μ xTilde₀ θStar).minEigenvalue
    else 0
  have hf_mem : ∀ᶠ τ in atTop, f τ ∈ Icc 0 (B₀ * ‖h‖) :=
    eventually_atTop.mpr ⟨0, fun τ hτ ↦ ⟨by
        simp only [f, dite_eq_left hτ]; exact l2WindowNorm_nonneg _ _ _,
      by
        simp only [f, dite_eq_left hτ]
        exact (l2WindowNorm_extendWindow_le_norm hT.le _).trans
          (hB₀_bd τ T hτ hT θStar rfl h)⟩⟩
  have heig_bd : Filter.IsBoundedUnder (· ≥ ·) atTop eig := by
    refine ⟨0, eventually_atTop.mpr ⟨0, fun τ hτ ↦ ?_⟩⟩
    simp only [eig, dite_eq_left hτ]
    exact (hG τ hτ).minEigenvalue_pos.le
  refine le_of_forall_lt fun c hc ↦ ?_
  let c' : ℝ := (c + Real.sqrt (lam₀ / T) * ‖h‖) / 2
  have hcc' : c < c' := by dsimp [c']; linarith
  have hc' : c' < Real.sqrt (lam₀ / T) * ‖h‖ := by dsimp [c']; linarith
  rcases le_or_gt c' 0 with hc0 | hc_pos
  · refine hcc'.trans_le (hc0.trans (Filter.le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_eventually_mem_Icc hf_mem) (hf_mem.mono fun _ hh ↦ hh.1)))
  have hc_lt : c' < Real.sqrt (lam₀ / T) * ‖h‖ := hc'
  have hh_pos : 0 < ‖h‖ := by
    by_contra h0
    have h0' : ‖h‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg h)
    rw [h0', mul_zero] at hc_lt; linarith
  have hc_sq : (c' / ‖h‖) ^ 2 * T < lam₀ := by
    have h1 : c' / ‖h‖ < Real.sqrt (lam₀ / T) := (div_lt_iff₀ hh_pos).mpr hc_lt
    have h2 : (c' / ‖h‖) ^ 2 < lam₀ / T := by
      have hsq : (c' / ‖h‖) ^ 2 < (Real.sqrt (lam₀ / T)) ^ 2 :=
        sq_lt_sq' (by linarith [div_pos hc_pos hh_pos, Real.sqrt_nonneg (lam₀ / T)]) h1
      rwa [Real.sq_sqrt (div_nonneg hlam₀.le hT.le)] at hsq
    exact (lt_div_iff₀ hT).mp h2
  have hev_eig : ∀ᶠ τ in atTop, (c' / ‖h‖) ^ 2 * T < eig τ :=
    Filter.eventually_lt_of_lt_liminf (hc_sq.trans_le hlim_eig) heig_bd
  have hev_f : ∀ᶠ τ in atTop, c' ≤ f τ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hev_eig] with τ hτ hlt
    simp only [eig, dite_eq_left hτ] at hlt
    simp only [f, dite_eq_left hτ]
    have hlow := norm_fderiv_obsMismatch_ge_of_posDef hτ hT (hxObs_ici.mono Icc_subset_Ici_self)
      (fun t ht ↦ hx_bd_abs t ht.1) xTilde₀
      (mem_nudgedAdmissibleOpen_iff.mpr ⟨hσ, hβ, (lorenzMuThreshold_mono_K hK hKM hβ).trans_lt
        hμ_M⟩)
      (hG τ hτ) h
    have hsqrt : c' / ‖h‖ ≤ Real.sqrt ((hG τ hτ).isHermitian.minEigenvalue / T) := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (div_nonneg (hG τ hτ).minEigenvalue_pos.le hT.le)]
      exact ((lt_div_iff₀ hT).mpr hlt).le
    calc c' = (c' / ‖h‖) * ‖h‖ := (div_mul_cancel₀ c' hh_pos.ne').symm
      _ ≤ Real.sqrt ((hG τ hτ).isHermitian.minEigenvalue / T) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hsqrt (norm_nonneg h)
      _ ≤ _ := hlow
  exact hcc'.trans_le (Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_eventually_mem_Icc hf_mem) hev_f)

/-- Algorithm 1 post-transient parameter error guarantee: if Algorithm 1 outputs
an estimate `θ_e ∈ U` satisfying the stopping criterion `C_{\mathrm{lim}}(θ_e) ≤ δ` under the
hypotheses of Theorem 7(iii), then `‖θ_e - θ*‖ ≤ (2 / α) * √δ`. -/
theorem alg1_postTransient_error_bound {K M μ T α : ℝ} {U : Set ℝ³} {θStar : ℝ³}
    {X : ℝ → ℝ³} (hμ₀ : 0 ≤ μ) (hT : 0 < T) (hα : 0 < α)
    (hX : IsLorenzTrajectory θStar (Ici 0) X) (hX_bd : ∀ t ∈ Ici (0 : ℝ), ‖X t‖ ≤ K)
    (hKM : K ≤ M) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (hθStar : θStar ∈ U)
    (hU_pos : ∀ η ∈ U, 0 < η 0 ∧ 0 < η 2) (hμ_M : ∀ η ∈ U, lorenzMuThreshold M η < μ)
    (xTilde₀ : ℝ³)
    (hSol_bd : ∀ η ∈ U, ∀ t ∈ Ici (0 : ℝ),
      ‖nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ η μ t‖ ≤ M)
    (hcoerc : ∀ h : ℝ³,
      α * ‖h‖ ≤ Filter.liminf (fun τ : ℝ ↦
        if hτ : 0 ≤ τ then
          let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
              fun s hs ↦ ((hX s (hτ.trans hs.1)).continuousWithinAt.mono
                fun _ (hr : _ ∈ Icc τ (τ + T)) ↦ hτ.trans hr.1))
          l2WindowNorm τ T (extendWindow τ T hT.le
            (fderiv ℝ (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀)
              θStar h))
        else 0) atTop)
    (hlip : ∀ η ∈ U, ∀ h : ℝ³,
      Filter.limsup (fun τ : ℝ ↦
        if hτ : 0 ≤ τ then
          let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
              fun s hs ↦ ((hX s (hτ.trans hs.1)).continuousWithinAt.mono
                fun _ (hr : _ ∈ Icc τ (τ + T)) ↦ hτ.trans hr.1))
          let Ψ := obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀
          l2WindowNorm τ T (extendWindow τ T hT.le ((fderiv ℝ Ψ η - fderiv ℝ Ψ θStar) h))
        else 0) atTop ≤ (α / 2) * ‖h‖)
    {θ_e : ℝ³} (hθ : θ_e ∈ U) {δ : ℝ}
    (hstop : lorenzPostTransientCost (fun t ↦ X t 0)
      (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ_e μ t 0) T ≤ δ) :
    ‖θ_e - θStar‖ ≤ (2 / α) * Real.sqrt δ :=
  (lorenzPostTransientCost_param_sub_le_of_uniform hμ₀ hT hα hX hX_bd hKM hU_comp hU_conv
    hθStar hU_pos hμ_M xTilde₀ hSol_bd hcoerc hlip hθ).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hstop) (by positivity))

/-- Section 5 chaotic-regime joint witness: at `θ* = lorenzChaoticParam = (10, 30, 8/3)`,
`x₀ = (1, 1, 1)`, `x̃₀ = (1, 0, 0)`, and `U = closedBall θ* 1`, the semigroup trajectory
`X(t) = S_{θ*}(t) x₀` stays bounded by `K = lorenzAbsorbingRadius θ*`, `U` is compact convex
inside `{η | 0 < η 0 ∧ 0 < η 2}`, and there exist `M ≥ K` and `μ₀ ≥ 0` such that for all
`μ > μ₀` and `T > 0`: Theorem 7(i) gives `C_{\mathrm{lim}}(θ*) = 0`, Theorem 7(ii) gives the
sharp `lorenzMismatchConst` multiplicative-noise bound, and Theorem 7(iii) holds on `U`. -/
theorem exists_chaotic_asymptotic_recovery_witness :
    let θStar := lorenzChaoticParam
    let K := lorenzAbsorbingRadius θStar
    let x₀ : ℝ³ := vec3 1 1 1
    let xTilde₀ : ℝ³ := vec3 1 0 0
    let X : ℝ → ℝ³ := fun t ↦ lorenzSemigroup θStar t x₀
    let U : Set ℝ³ := closedBall θStar 1
    IsLorenzTrajectory θStar (Ici 0) X ∧ (∀ t ∈ Ici (0 : ℝ), ‖X t‖ ≤ K) ∧
      IsCompact U ∧ Convex ℝ U ∧ θStar ∈ U ∧ (∀ η ∈ U, 0 < η 0 ∧ 0 < η 2) ∧
      ∃ M μ₀ : ℝ, K ≤ M ∧ 0 ≤ μ₀ ∧
        (∀ η ∈ U, ∀ μ ≥ (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
          ‖nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ η μ t‖ ≤ M) ∧
        (∀ μ > μ₀, ∀ η ∈ U, lorenzMuThreshold M η < μ) ∧
        ∀ μ > μ₀, ∀ T : ℝ, ∀ hT : 0 < T,
          lorenzPostTransientCost (fun t ↦ X t 0)
            (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θStar μ t 0) T = 0 ∧
          (∀ (XTildeO : ℝ → ℝ³) (ε : ℝ → ℝ), BddAbove ((fun t ↦ |ε t|) '' Ici 0) →
            IsNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0 * (1 + ε t)) (Ici 0) XTildeO →
            lorenzPostTransientCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) T ≤
              lorenzMismatchConst K (θStar 2) * (sSup ((fun t ↦ |ε t|) '' Ici 0)) ^ 2) ∧
          ∀ α > (0 : ℝ),
            (∀ h : ℝ³,
              α * ‖h‖ ≤ Filter.liminf (fun τ : ℝ ↦
                if hτ : 0 ≤ τ then
                  let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
                    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
                      fun s hs ↦ ((hasDerivWithinAt_lorenzSemigroup
                        (by dsimp only [θStar]; rw [lorenzChaoticParam_def]; norm_num)
                        (by dsimp only [θStar]; rw [lorenzChaoticParam_def]; norm_num)
                        x₀ (hτ.trans hs.1)).mono
                        (fun _ (hr : _ ∈ Icc τ (τ + T)) ↦ hτ.trans hr.1)).continuousWithinAt)
                  l2WindowNorm τ T (extendWindow τ T hT.le
                    (fderiv ℝ (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le
                      hxObs_win xTilde₀) θStar h))
                else 0) atTop) →
            (∀ η ∈ U, ∀ h : ℝ³,
              Filter.limsup (fun τ : ℝ ↦
                if hτ : 0 ≤ τ then
                  let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
                    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
                      fun s hs ↦ ((hasDerivWithinAt_lorenzSemigroup
                        (by dsimp only [θStar]; rw [lorenzChaoticParam_def]; norm_num)
                        (by dsimp only [θStar]; rw [lorenzChaoticParam_def]; norm_num)
                        x₀ (hτ.trans hs.1)).mono
                        (fun _ (hr : _ ∈ Icc τ (τ + T)) ↦ hτ.trans hr.1)).continuousWithinAt)
                  let Ψ := obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀
                  l2WindowNorm τ T (extendWindow τ T hT.le
                    ((fderiv ℝ Ψ η - fderiv ℝ Ψ θStar) h))
                else 0) atTop ≤ (α / 2) * ‖h‖) →
            ∀ θ ∈ U, ‖θ - θStar‖ ≤ (2 / α) * Real.sqrt (lorenzPostTransientCost (fun t ↦ X t 0)
              (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) T) := by
  intro θStar K x₀ xTilde₀ X U
  have hσ : 0 < θStar 0 := by dsimp [θStar]; rw [lorenzChaoticParam_def]; norm_num
  have hρ : 0 ≤ θStar 1 := by dsimp [θStar]; rw [lorenzChaoticParam_def]; norm_num
  have hβ1 : 1 ≤ θStar 2 := by dsimp [θStar]; rw [lorenzChaoticParam_def]; norm_num
  have hβ : 0 < θStar 2 := by linarith
  have hX : IsLorenzTrajectory θStar (Ici 0) X := isLorenzTrajectory_lorenzSemigroup hσ hβ x₀
  have hx₀_ball : x₀ ∈ lorenzAbsorbingBall θStar := by
    rw [lorenzAbsorbingBall_def, mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_sq_eq_sum_coords]
    simp [x₀, θStar, lorenzChaoticParam_def]; norm_num
  have hX_bd : ∀ t ∈ Ici (0 : ℝ), ‖X t‖ ≤ K := fun t ht ↦ mem_closedBall_zero_iff.mp
    (lorenzAbsorbingBall_subset_closedBall θStar
      (isForwardInvariant_lorenzAbsorbingBall hσ hβ ht hx₀_ball))
  have hU_pos : ∀ η ∈ U, 0 < η 0 ∧ 0 < η 2 := fun η hη ↦ by
    rw [mem_closedBall, dist_eq_norm] at hη
    have h0 := abs_sub_le_iff.mp <| by
      simpa only [PiLp.sub_apply] using (coord_abs_le_norm (η - θStar) 0).trans hη
    have h2 := abs_sub_le_iff.mp <| by
      simpa only [PiLp.sub_apply] using (coord_abs_le_norm (η - θStar) 2).trans hη
    have hv0 : θStar 0 = 10 := by dsimp [θStar]; rw [lorenzChaoticParam_def]; norm_num
    have hv2 : θStar 2 = 8 / 3 := by dsimp [θStar]; rw [lorenzChaoticParam_def]; norm_num
    exact ⟨by linarith, by linarith⟩
  obtain ⟨M, μ₀, hKM, hμ₀_nn, hSol_bd, hμ_M, hrec⟩ :=
    exists_muThreshold_postTransient_recovery hX hX_bd (isCompact_closedBall _ _)
      (convex_closedBall _ _) (mem_closedBall_self zero_le_one) hU_pos xTilde₀
  refine ⟨hX, hX_bd, isCompact_closedBall _ _, convex_closedBall _ _,
    mem_closedBall_self zero_le_one, hU_pos, M, μ₀, hKM, hμ₀_nn, hSol_bd, hμ_M,
    fun μ hμ T hT ↦ ?_⟩
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hX_bd 0 le_rfl)
  have hμ_K : lorenzMuThreshold K θStar < μ :=
    (lorenzMuThreshold_mono_K hK_nn hKM hβ).trans_lt (hμ_M μ hμ θStar
      (mem_closedBall_self zero_le_one))
  have hμ_nn : 0 ≤ μ := hμ₀_nn.trans hμ.le
  have hObs_cont : ContinuousOn (fun s ↦ X s 0) (Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      fun s hs ↦ (hX s hs).continuousWithinAt
  have hth7i : lorenzPostTransientCost (fun t ↦ X t 0)
      (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θStar μ t 0) T = 0 :=
    lorenzPostTransientCost_trueParam_eq_zero hβ hμ_K hT hX
      (isNudgedLorenzTrajectory_nudgedLorenzGlobalSol hσ hβ hμ_nn hObs_cont) hX_bd
  have hth7ii : ∀ (XTildeO : ℝ → ℝ³) (ε : ℝ → ℝ), BddAbove ((fun t ↦ |ε t|) '' Ici 0) →
      IsNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0 * (1 + ε t)) (Ici 0) XTildeO →
      lorenzPostTransientCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) T ≤
        lorenzMismatchConst K (θStar 2) * (sSup ((fun t ↦ |ε t|) '' Ici 0)) ^ 2 :=
    fun XTildeO ε hε hXT ↦
      lorenzPostTransientCost_noisy_le_lorenzMismatchConst_of_nonneg_rho_one_le_beta
        hσ hρ hβ1 hμ_K hT hX hX_bd hε hXT
  exact ⟨hth7i, hth7ii, fun α hα hcoerc hlip θ hθ ↦ hrec μ hμ T hT α hα hcoerc hlip θ hθ⟩

end Papers.arxiv_2606_29291
