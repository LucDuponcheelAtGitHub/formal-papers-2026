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

public import Papers.arxiv_2606_29291.DeterminingMap
public import Papers.arxiv_2606_29291.SensitivityGram
public import Papers.arxiv_2606_29291.Synchronization
public import Papers.arxiv_2606_29291.WellPosedness

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nudging-Augmented Partial Uniqueness and Quantitative Time-Delayed Stability

Partial minimizer uniqueness with fixed Prandtl number and quantitative time-delayed inverse
stability estimates for the `x`-nudged Lorenz-63 system in `arXiv:2606.29291v1` (Muhammad Jalil
Ahmad, Animikh Biswas, and Kathleen Hoffman) under standard Lean axioms.

## Main declarations

- `eqOn_and_eq_rho_beta_of_delayedCost_eq_zero`, `eq_rho_beta_of_delayedCost_eq_zero`,
  `delayedCost_eq_zero_iff_eq_rho_beta_of_eq_init`,
  `delayedCost_determiningTrajectory_eq_zero_iff_eq_rho_beta`,
  `exists_counterexample_thm4_mismatched_init`: partial uniqueness of `(ρ, β)` recovery when `σ*`
  is fixed, repaired biconditionals for synchronized initializations and the entire-line
  determining trajectory, and a genuine-carrier counterexample for arbitrary initializations.
- `lorenzDelayedCost_le_exp_add_mismatch`, `l2WindowNorm_obsMismatchPath_trueParam_le`,
  `exists_counterexample_prop5_cest`, `norm_param_sub_le_of_obsMismatch_coercive`: repaired
  time-delayed cost upper bound, true-parameter `L²(τ, τ + T)` synchronization residual bound,
  counterexample to literal exponential decay of the parameter-mismatch term, and quantitative
  time-delayed parameter error bound under linearized coercivity.

## Source correspondence

- `arXiv:2606.29291v1`, `main.tex` Section 4.3 (`\label{pe1}`, Theorem 4
  `\label{Th2}`, Proposition 5 `\label{prop:quant_ident_shifted}`, and `\label{cest}`).

## Formalization Notes

1. **Reverse implication in Section 4.3, Theorem 4 (`\label{Th2}`, `main.tex` L1274–1351)**:
   For a non-equilibrium trajectory `X` on `lorenzGlobalAttractor θ*` and an arbitrarily
   initialized nudged trajectory `X̃`, the forward implication `C(σ*, ρ, β) = 0 ⇒ (ρ, β) =
   (ρ*, β*)` holds unconditionally (`eq_rho_beta_of_delayedCost_eq_zero`), whereas the reverse
   implication in L1350 cites asymptotic synchronization `lim_{t → ∞} ‖X̃(t) - X(t)‖ = 0` to
   conclude `(x̃, ỹ, z̃) ≡ (x, y, z)` on `[τ, τ + T]`. For any mismatched initial state `X̃(0) ≠
   X(0)` (demonstrated at `θ* = (10, 30, 8/3)` in `exists_counterexample_thm4_mismatched_init`),
   backward ODE uniqueness prevents finite-time state coincidence so `C(σ*, ρ*, β*) > 0` for all
   `τ ≥ 0`, `T > 0`, and `μ ≥ 0`. The exact biconditional holds when `X̃(0) = X(0)`
   (`delayedCost_eq_zero_iff_eq_rho_beta_of_eq_init`), for the entire-line bounded determining
   trajectory `nudgedDeterminingTrajectory`
   (`delayedCost_determiningTrajectory_eq_zero_iff_eq_rho_beta`), or in the post-transient limit
   `C_{\mathrm{lim}}` (`lorenzPostTransientCost_trueParam_eq_zero`).
2. **Time-delayed mismatch upper bound in Section 4.3, Proposition 5(i) (`\label{cest}`,
   `main.tex` L1393–1399 and L1436–1465)**:
   Equation `\eqref{cest}` multiplies the parameter-mismatch term `‖θ - θ*‖²` by `e^{-2 γ τ}`
   (and writes `2 K` in place of `‖X(0) - X̃(0)‖²`), which would force `C(θ) → 0` as `τ → ∞` even
   when `θ ≠ θ*`. As proved in `exists_counterexample_prop5_cest` at `θ* = (10, 30, 8/3)` along
   `X(t) ≡ lorenzEquilPos θ* ∈ lorenzGlobalAttractor θ*`, in every neighborhood `Metric.ball θ* r`
   (`r > 0`) there is `θ = (10, 30 - δ, 8/3) ≠ θ*` admitting a constant nudged trajectory
   `X̃(t) ≡ u_eq` inside the absorbing ball with strictly positive `τ`-independent cost `C(θ) > 0`,
   violating both the `(2 * K + ...)` and `‖X(0) - X̃(0)‖²` variants of `\eqref{cest}` for large
   `τ`. Integrating the authors' own mismatch estimate (`norm_sq_sub_le_exp_add_mismatch`) over
   `[τ, τ + T]` yields the sharp bound `lorenzDelayedCost_le_exp_add_mismatch` keeping
   `(C_K / γ) ‖θ - θ*‖²` outside the exponential transient factor.
-/

public section
namespace Papers.arxiv_2606_29291

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Matrix NNReal RealInnerProductSpace
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Partial Uniqueness of Parameter Recovery with Fixed Prandtl Number -/

private lemma coord_abs_le_norm (u : ℝ³) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i

private lemma eq_zero_on_Icc_of_intervalIntegral_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < f t₀ := lt_of_le_of_ne (hf_nn t₀ ht₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hf_cont t₀ ht₀ (f t₀ / 2) (half_pos hpos)
  let c : ℝ := max a (t₀ - δ / 2)
  let d : ℝ := min b (t₀ + δ / 2)
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hcd : c < d := by
    dsimp only [c, d]
    exact max_lt (lt_min hab (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
  have hlow_cd : ∀ t ∈ Icc c d, f t₀ / 2 ≤ f t := fun t ht ↦ by
    have ht_ab : t ∈ Icc a b := ⟨hac.trans ht.1, ht.2.trans hdb⟩
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right a (t₀ - δ / 2), ht.1],
        by linarith [min_le_right b (t₀ + δ / 2), ht.2]⟩
    have hlt := hball t ht_ab hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hi_ac : IntervalIntegrable f volume a c :=
    (hf_cont.mono (Icc_subset_Icc_right (hcd.le.trans hdb))).intervalIntegrable_of_Icc hac
  have hi_cd : IntervalIntegrable f volume c d :=
    (hf_cont.mono (Icc_subset_Icc hac hdb)).intervalIntegrable_of_Icc hcd.le
  have hi_db : IntervalIntegrable f volume d b :=
    (hf_cont.mono (Icc_subset_Icc_left (hac.trans hcd.le))).intervalIntegrable_of_Icc hdb
  have hsplit :
      (∫ t in a..c, f t) + (∫ t in c..d, f t) + (∫ t in d..b, f t) = ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi_ac hi_cd,
      intervalIntegral.integral_add_adjacent_intervals (hi_ac.trans hi_cd) hi_db]
  have h1 : 0 ≤ ∫ t in a..c, f t := intervalIntegral.integral_nonneg hac fun t ht ↦
    hf_nn t ⟨ht.1, ht.2.trans (hcd.le.trans hdb)⟩
  have h3 : 0 ≤ ∫ t in d..b, f t := intervalIntegral.integral_nonneg hdb fun t ht ↦
    hf_nn t ⟨(hac.trans hcd.le).trans ht.1, ht.2⟩
  have h2 : (d - c) * (f t₀ / 2) ≤ ∫ t in c..d, f t := by
    have hm := intervalIntegral.integral_mono_on hcd.le
      (continuousOn_const.intervalIntegrable_of_Icc hcd.le) hi_cd hlow_cd
    simpa [smul_eq_mul, mul_div_assoc] using hm
  have hprod_pos : 0 < (d - c) * (f t₀ / 2) := mul_pos (sub_pos.mpr hcd) (half_pos hpos)
  linarith

private lemma hasDerivAt_zero_of_eqOn_Ioo {a b : ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ s ∈ Ioo a b, g s = c) {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt g 0 t :=
  (hasDerivAt_const t c).congr_of_eventuallyEq
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hg s hs)

private lemma eqOn_Icc_of_eqOn_Ioo {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ t ∈ Ioo a b, f t = g t) : ∀ t ∈ Icc a b, f t = g t := fun t ht ↦ by
  have hmem : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  have hne : (𝓝[Ioo a b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hf_lim : Tendsto f (𝓝[Ioo a b] t) (𝓝 (f t)) := (hf t ht).mono Ioo_subset_Icc_self
  have hg_lim : Tendsto g (𝓝[Ioo a b] t) (𝓝 (g t)) := (hg t ht).mono Ioo_subset_Icc_self
  exact tendsto_nhds_unique hf_lim (hg_lim.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
    (hfg s hs).symm))

private lemma not_eqOn_zero_coord_zero_of_attractor {θStar : ℝ³} (hσ : 0 < θStar 0)
    (hβ : 0 < θStar 2) {X : ℝ → ℝ³} (hX : IsCompleteLorenzTrajectory θStar X)
    (hX_attr : ∀ t : ℝ, X t ∈ lorenzGlobalAttractor θStar)
    (hX_neq : ¬ IsLorenzEquilibrium θStar (X 0)) {a b : ℝ} (hab : a < b) :
    ¬ ∀ t ∈ Ioo a b, X t 0 = 0 := by
  intro hx_zero
  have hanX := analyticOnNhd_of_isCompleteLorenzTrajectory hX
  have han0 : AnalyticOnNhd ℝ (fun t ↦ X t 0) univ := fun t ht ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).analyticAt (X t)).comp (hanX t ht)
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hx_all : ∀ t : ℝ, X t 0 = 0 := fun t ↦
    han0.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ((a + b) / 2))
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) hx_zero) (mem_univ t)
  have hy_all : ∀ t : ℝ, X t 1 = 0 := fun t ↦ by
    have hd0 := (hasDerivAt_iff_coords.mp (hX t)).1
    have h0 := hd0.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hx_all))
    rw [lorenzField_apply_zero, hx_all t, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hσ.ne'
  let g : ℝ → ℝ := fun t ↦ X t 2 * Real.exp (θStar 2 * t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hd2 := (hasDerivAt_iff_coords.mp (hX t)).2.2
    have hexp : HasDerivAt (fun s ↦ Real.exp (θStar 2 * s))
        (θStar 2 * Real.exp (θStar 2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (θStar 2)).exp
    refine (hd2.mul hexp).congr_deriv ?_
    rw [lorenzField_apply_two, hx_all t, hy_all t]
    ring
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv)
      t 0
  have hz0 : X 0 2 = 0 := by
    by_contra hz_ne
    let K := lorenzAbsorbingRadius θStar
    have hK_nn : 0 ≤ K := (norm_nonneg (X 0)).trans
      (norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor hσ hβ (hX_attr 0))
    have hK_pos : 0 < (K + 1) / |X 0 2| := div_pos (by linarith) (abs_pos.mpr hz_ne)
    let t_bad : ℝ := -(Real.log ((K + 1) / |X 0 2|) + 1) / θStar 2
    have hgt := hg_const t_bad
    dsimp only [g] at hgt
    rw [mul_zero, Real.exp_zero, mul_one] at hgt
    have hzt : X t_bad 2 = X 0 2 * Real.exp (-θStar 2 * t_bad) := by
      have hmul := congrArg (· * Real.exp (-θStar 2 * t_bad)) hgt
      dsimp only at hmul
      rwa [mul_assoc, ← Real.exp_add, show θStar 2 * t_bad + -θStar 2 * t_bad = 0 by ring,
        Real.exp_zero, mul_one] at hmul
    have hexp_arg : -θStar 2 * t_bad = Real.log ((K + 1) / |X 0 2|) + 1 := by
      dsimp only [t_bad]; field_simp [hβ.ne']
    have habs_bd : |X t_bad 2| ≤ K :=
      (coord_abs_le_norm (X t_bad) 2).trans
        (norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor hσ hβ (hX_attr t_bad))
    have habs_gt : K + 1 < |X t_bad 2| := by
      rw [hzt, abs_mul, abs_of_pos (Real.exp_pos _), hexp_arg, Real.exp_add,
        Real.exp_log hK_pos]
      have hprod : |X 0 2| * ((K + 1) / |X 0 2|) = K + 1 :=
        mul_div_cancel₀ _ (abs_ne_zero.mpr hz_ne)
      have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      nlinarith
    linarith
  have hX0_zero : X 0 = 0 := ext_coords (hx_all 0) (hy_all 0) hz0
  exact hX_neq (hX0_zero ▸ isLorenzEquilibrium_zero θStar)

/-- Forward parameter uniqueness and state synchronization on `[τ, τ + T]` when `σ*` is fixed:
if `X` is a non-equilibrium complete trajectory on `lorenzGlobalAttractor θStar` and `XTilde` is
any `x`-nudged trajectory on `[τ, τ + T]` (`0 < T`) with parameters `(σ*, ρ, β)` and zero delayed
cost, then `EqOn XTilde X (Icc τ (τ + T))`, `ρ = θStar 1`, and `β = θStar 2`. -/
theorem eqOn_and_eq_rho_beta_of_delayedCost_eq_zero {θStar : ℝ³} (hσ : 0 < θStar 0)
    (hβ : 0 < θStar 2) (hρ : θStar 1 ≠ 0) {X : ℝ → ℝ³}
    (hX : IsCompleteLorenzTrajectory θStar X)
    (hX_attr : ∀ t : ℝ, X t ∈ lorenzGlobalAttractor θStar)
    (hX_neq : ¬ IsLorenzEquilibrium θStar (X 0)) {ρ β μ τ T : ℝ} (hT : 0 < T) {XTilde : ℝ → ℝ³}
    (hXTilde : IsNudgedLorenzTrajectory (vec3 (θStar 0) ρ β) μ (fun t ↦ X t 0) (Icc τ (τ + T))
      XTilde)
    (hcost : lorenzDelayedCost (fun t ↦ X t 0) (fun t ↦ XTilde t 0) τ T = 0) :
    EqOn XTilde X (Icc τ (τ + T)) ∧ ρ = θStar 1 ∧ β = θStar 2 := by
  set θTilde := vec3 (θStar 0) ρ β
  have hX_cont : Continuous X := continuous_iff_continuousAt.mpr fun t ↦ (hX t).continuousAt
  have hXT_cont : ContinuousOn XTilde (Icc τ (τ + T)) :=
    fun t ht ↦ (hXTilde t ht).continuousWithinAt
  have hint0 : ∫ t in τ..(τ + T), (XTilde t 0 - X t 0) ^ 2 = 0 := by
    rw [lorenzDelayedCost_def] at hcost
    exact (mul_eq_zero.mp hcost).resolve_left (one_div_ne_zero hT.ne')
  have hx_eq : ∀ t ∈ Icc τ (τ + T), XTilde t 0 = X t 0 := fun t ht ↦ by
    have hsq := eq_zero_on_Icc_of_intervalIntegral_eq_zero (by linarith : τ < τ + T)
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hXT_cont).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hX_cont).continuousOn).pow 2)
      (fun _ _ ↦ sq_nonneg _) hint0 t ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hXT_deriv : ∀ t ∈ Ioo τ (τ + T),
      HasDerivAt XTilde (nudgedLorenzField θTilde μ (fun s ↦ X s 0) t (XTilde t)) t :=
    fun t ht ↦ (hXTilde t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hy_oo : ∀ t ∈ Ioo τ (τ + T), XTilde t 1 = X t 1 := fun t ht ↦ by
    have hd_sub := ((hasDerivAt_iff_coords.mp (hXT_deriv t ht)).1.sub
      (hasDerivAt_iff_coords.mp (hX t)).1).unique
      (hasDerivAt_zero_of_eqOn_Ioo (c := 0) (fun s hs ↦ by
        simp [hx_eq s (Ioo_subset_Icc_self hs)]) ht)
    simp only [θTilde, nudgedLorenzField_apply_zero, lorenzField_apply_zero, vec3_zero_idx,
      hx_eq t (Ioo_subset_Icc_self ht), sub_self, mul_zero, add_zero] at hd_sub
    have hmul : θStar 0 * (XTilde t 1 - X t 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hσ.ne')
  have hy_eq : ∀ t ∈ Icc τ (τ + T), XTilde t 1 = X t 1 :=
    eqOn_Icc_of_eqOn_Ioo (by linarith : τ < τ + T)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hXT_cont)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hX_cont).continuousOn hy_oo
  have hprod_oo : ∀ t ∈ Ioo τ (τ + T), X t 0 * ((XTilde t 2 - X t 2) - (ρ - θStar 1)) = 0 :=
    fun t ht ↦ by
      have hd_sub := ((hasDerivAt_iff_coords.mp (hXT_deriv t ht)).2.1.sub
        (hasDerivAt_iff_coords.mp (hX t)).2.1).unique
        (hasDerivAt_zero_of_eqOn_Ioo (c := 0) (fun s hs ↦ by simp [hy_oo s hs]) ht)
      simp only [θTilde, nudgedLorenzField_apply_one, lorenzField_apply_one, vec3_one_idx,
        hx_eq t (Ioo_subset_Icc_self ht), hy_oo t ht] at hd_sub
      linarith
  have hz_diff_oo : ∀ t ∈ Ioo τ (τ + T), XTilde t 2 - X t 2 = ρ - θStar 1 := by
    intro t₀ ht₀
    by_contra hne
    let g : ℝ → ℝ := fun t ↦ (XTilde t 2 - X t 2) - (ρ - θStar 1)
    have hg_ne : g t₀ ≠ 0 := sub_ne_zero.mpr hne
    have hg_cont : ContinuousOn g (Icc τ (τ + T)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hXT_cont).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hX_cont).continuousOn).sub
        continuousOn_const
    have hg_at : ContinuousAt g t₀ := hg_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hg_at.eventually_ne hg_ne)
    let a := max τ (t₀ - δ / 2)
    let b := min (τ + T) (t₀ + δ / 2)
    have ht₀1 : τ < t₀ := ht₀.1
    have ht₀2 : t₀ < τ + T := ht₀.2
    have hab : a < b := max_lt (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))
    refine not_eqOn_zero_coord_zero_of_attractor hσ hβ hX hX_attr hX_neq hab fun s hs ↦ ?_
    have hs_oo : s ∈ Ioo τ (τ + T) :=
      ⟨(le_max_left _ _).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hgs : g s ≠ 0 := hball (y := s) <| by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right τ (t₀ - δ / 2), hs.1],
        by linarith [min_le_right (τ + T) (t₀ + δ / 2), hs.2]⟩
    exact (mul_eq_zero.mp (hprod_oo s hs_oo)).resolve_right hgs
  have heq24 : ∀ t ∈ Ioo τ (τ + T), β * (ρ - θStar 1) + (β - θStar 2) * X t 2 = 0 := fun t ht ↦ by
    have hd_sub := ((hasDerivAt_iff_coords.mp (hXT_deriv t ht)).2.2.sub
      (hasDerivAt_iff_coords.mp (hX t)).2.2).unique
      (hasDerivAt_zero_of_eqOn_Ioo hz_diff_oo ht)
    simp only [θTilde, nudgedLorenzField_apply_two, lorenzField_apply_two, vec3_two_idx,
      hx_eq t (Ioo_subset_Icc_self ht), hy_oo t ht] at hd_sub
    have hzt : XTilde t 2 = X t 2 + (ρ - θStar 1) := by linarith [hz_diff_oo t ht]
    rw [hzt] at hd_sub; linarith
  have hβ_eq : β = θStar 2 := by
    by_contra hβ_ne
    have hsub_ne : β - θStar 2 ≠ 0 := sub_ne_zero.mpr hβ_ne
    refine lorenz_z_not_const_of_isCompleteLorenzTrajectory hσ hβ hρ hX
      (fun ⟨e, he, hall⟩ ↦ hX_neq (hall 0 ▸ he)) (by linarith : τ < τ + T)
      ⟨-(β * (ρ - θStar 1)) / (β - θStar 2), fun t ht ↦ ?_⟩
    rw [eq_div_iff hsub_ne]
    linarith [heq24 t ht]
  have hρ_eq : ρ = θStar 1 := by
    have hmid := heq24 (τ + T / 2) ⟨by linarith, by linarith⟩
    rw [hβ_eq, sub_self, zero_mul, add_zero] at hmid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmid).resolve_left hβ.ne')
  have hz_eq : ∀ t ∈ Icc τ (τ + T), XTilde t 2 = X t 2 :=
    eqOn_Icc_of_eqOn_Ioo (by linarith : τ < τ + T)
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hXT_cont)
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hX_cont).continuousOn
      fun t ht ↦ by
        have h := hz_diff_oo t ht; rw [hρ_eq, sub_self] at h; exact sub_eq_zero.mp h
  exact ⟨fun t ht ↦ ext_coords (hx_eq t ht) (hy_eq t ht) (hz_eq t ht), hρ_eq, hβ_eq⟩

/-- Forward parameter uniqueness with fixed `σ*`: vanishing delayed cost `C(σ*, ρ, β) = 0` on
`[τ, τ + T]` (`0 < T`) along a non-equilibrium global-attractor trajectory implies
`ρ = θStar 1 ∧ β = θStar 2` for arbitrary nudged initial conditions. -/
theorem eq_rho_beta_of_delayedCost_eq_zero {θStar : ℝ³} (hσ : 0 < θStar 0)
    (hβ : 0 < θStar 2) (hρ : θStar 1 ≠ 0) {X : ℝ → ℝ³}
    (hX : IsCompleteLorenzTrajectory θStar X)
    (hX_attr : ∀ t : ℝ, X t ∈ lorenzGlobalAttractor θStar)
    (hX_neq : ¬ IsLorenzEquilibrium θStar (X 0)) {ρ β μ τ T : ℝ} (hT : 0 < T) {XTilde : ℝ → ℝ³}
    (hXTilde : IsNudgedLorenzTrajectory (vec3 (θStar 0) ρ β) μ (fun t ↦ X t 0) (Icc τ (τ + T))
      XTilde)
    (hcost : lorenzDelayedCost (fun t ↦ X t 0) (fun t ↦ XTilde t 0) τ T = 0) :
    ρ = θStar 1 ∧ β = θStar 2 :=
  (eqOn_and_eq_rho_beta_of_delayedCost_eq_zero hσ hβ hρ hX hX_attr hX_neq hT hXTilde hcost).2

/-- Synchronized-initialization biconditional for `(ρ, β)` recovery with `σ*` fixed: when
`XTilde 0 = X 0`, the delayed cost on `[τ, τ + T]` vanishes if and only if `(ρ, β) = (ρ*, β*)`. -/
theorem delayedCost_eq_zero_iff_eq_rho_beta_of_eq_init {θStar : ℝ³} (hσ : 0 < θStar 0)
    (hβ : 0 < θStar 2) (hρ : θStar 1 ≠ 0) {X : ℝ → ℝ³}
    (hX : IsCompleteLorenzTrajectory θStar X)
    (hX_attr : ∀ t : ℝ, X t ∈ lorenzGlobalAttractor θStar)
    (hX_neq : ¬ IsLorenzEquilibrium θStar (X 0)) {ρ β μ τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T)
    {XTilde : ℝ → ℝ³}
    (hXTilde : IsNudgedLorenzTrajectory (vec3 (θStar 0) ρ β) μ (fun t ↦ X t 0) (Icc 0 (τ + T))
      XTilde)
    (hinit : XTilde 0 = X 0) :
    lorenzDelayedCost (fun t ↦ X t 0) (fun t ↦ XTilde t 0) τ T = 0 ↔
      ρ = θStar 1 ∧ β = θStar 2 := by
  refine ⟨fun hcost ↦ eq_rho_beta_of_delayedCost_eq_zero hσ hβ hρ hX hX_attr hX_neq hT
    (fun t ht ↦ (hXTilde t (Icc_subset_Icc_left hτ ht)).mono (Icc_subset_Icc_left hτ)) hcost, ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [eq_vec3_coords θStar] at hXTilde
  have hX_nudged : IsNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0) (Icc 0 (τ + T)) X :=
    fun t _ ↦ by
      have heq : nudgedLorenzField θStar μ (fun s ↦ X s 0) t (X t) = lorenzField θStar (X t) := by
        rw [nudgedLorenzField_eq_lorenzField_add]; exact ext_coords (by simp) (by simp) (by simp)
      rw [heq]; exact (hX t).hasDerivWithinAt
  have heq := eqOn_Icc_of_isNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0) hXTilde hX_nudged hinit
  rw [lorenzDelayedCost_def]
  have hint0 : ∫ t in τ..(τ + T), (XTilde t 0 - X t 0) ^ 2 = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le (by linarith)] at ht
    rw [heq (Icc_subset_Icc_left hτ ht), sub_self, zero_pow two_ne_zero]
  rw [hint0, mul_zero]

/-- Entire-line determining-trajectory biconditional for `(ρ, β)` recovery with `σ*` fixed: for
`XTilde = nudgedDeterminingTrajectory (X · 0) (σ*, ρ, β) μ` and sufficiently large `μ`, the
delayed cost vanishes if and only if `(ρ, β) = (ρ*, β*)`. -/
theorem delayedCost_determiningTrajectory_eq_zero_iff_eq_rho_beta {θStar : ℝ³} (hσ : 0 < θStar 0)
    (hβ_star : 0 < θStar 2) (hρ : θStar 1 ≠ 0) {X : ℝ → ℝ³}
    (hX : IsCompleteLorenzTrajectory θStar X)
    (hX_attr : ∀ t : ℝ, X t ∈ lorenzGlobalAttractor θStar)
    (hX_neq : ¬ IsLorenzEquilibrium θStar (X 0)) {ρ β μ τ T : ℝ} (hβ : 0 < β) (hμ₀ : 0 ≤ μ)
    (hμ : lorenzMuThreshold
      (nudgedAbsorbingRadius (lorenzAbsorbingRadius θStar) (vec3 (θStar 0) ρ β))
      (vec3 (θStar 0) ρ β) < μ)
    (hT : 0 < T) :
    lorenzDelayedCost (fun t ↦ X t 0)
      (fun t ↦ nudgedDeterminingTrajectory (fun s ↦ X s 0) (vec3 (θStar 0) ρ β) μ t 0) τ T = 0 ↔
        ρ = θStar 1 ∧ β = θStar 2 := by
  let K := lorenzAbsorbingRadius θStar
  have hx_cont : Continuous (fun s ↦ X s 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      (continuous_iff_continuousAt.mpr fun s ↦ (hX s).continuousAt)
  have hX_bd : ∀ s : ℝ, ‖X s‖ ≤ K := fun s ↦
    norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor hσ hβ_star (hX_attr s)
  have hx_bd : ∀ s : ℝ, |X s 0| ≤ K := fun s ↦ (coord_abs_le_norm (X s) 0).trans (hX_bd s)
  refine ⟨fun hcost ↦ ?_, ?_⟩
  · have htraj : IsNudgedLorenzTrajectory (vec3 (θStar 0) ρ β) μ (fun s ↦ X s 0) (Icc τ (τ + T))
        (nudgedDeterminingTrajectory (fun s ↦ X s 0) (vec3 (θStar 0) ρ β) μ) := fun t _ ↦
      (hasDerivAt_nudgedDeterminingTrajectory (by simpa using hσ) (by simpa using hβ) hμ₀ hμ
        hx_cont hx_bd t).hasDerivWithinAt
    exact eq_rho_beta_of_delayedCost_eq_zero hσ hβ_star hρ hX hX_attr hX_neq hT htraj hcost
  · rintro ⟨rfl, rfl⟩
    rw [eq_vec3_coords θStar] at hμ ⊢
    have hdet_eq := nudgedDeterminingTrajectory_eq_of_isCompleteLorenzTrajectory hσ hβ_star hμ₀ hμ
      hX hX_bd
    simp [hdet_eq, lorenzDelayedCost_def]

private lemma contDiff_nudgedAutPart_neg (θTilde : ℝ³) (μ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ³ ↦ -(lorenzField θTilde u + vec3 (-μ * u 0) 0 0)) := by
  have heq : (fun u : ℝ³ ↦ vec3 (-μ * u 0) 0 0) =
      fun u ↦ (-μ * u 0) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) 1 := by
    ext u i; fin_cases i <;> simp
  refine ((contDiff_lorenzField_right θTilde).add ?_).neg
  rw [heq]
  exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul
    contDiff_const

private lemma eqOn_Icc_of_isNudgedLorenzTrajectory_of_eq_right (θTilde : ℝ³) (μ : ℝ)
    (xObs : ℝ → ℝ) {a b : ℝ} {X₁ X₂ : ℝ → ℝ³}
    (h₁ : IsNudgedLorenzTrajectory θTilde μ xObs (Icc a b) X₁)
    (h₂ : IsNudgedLorenzTrajectory θTilde μ xObs (Icc a b) X₂) (hb : X₁ b = X₂ b) :
    EqOn X₁ X₂ (Icc a b) := by
  intro t ht
  have hmap : MapsTo (fun s : ℝ ↦ b - s) (Icc 0 (b - a)) (Icc a b) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hY_cont {X : ℝ → ℝ³} (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Icc a b) X) :
      ContinuousOn (fun s ↦ X (b - s)) (Icc 0 (b - a)) :=
    (show ContinuousOn X (Icc a b) from fun r hr ↦ (hX r hr).continuousWithinAt).comp
      (continuous_const.sub continuous_id).continuousOn hmap
  have hc₁ := hY_cont h₁; have hc₂ := hY_cont h₂
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  let B : Set ℝ³ := closedBall 0 (max 0 (max R₁ R₂))
  obtain ⟨L, hLip⟩ := ((contDiff_nudgedAutPart_neg θTilde μ).contDiffOn
    (s := B)).exists_lipschitzOnWith (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  let v : ℝ → ℝ³ → ℝ³ := fun s u ↦ -nudgedLorenzField θTilde μ xObs (b - s) u
  have hLip_s (s : ℝ) : LipschitzOnWith L (v s) B := by
    have heq : v s = fun u ↦ -(lorenzField θTilde u + vec3 (-μ * u 0) 0 0) +
        (-vec3 (μ * xObs (b - s)) 0 0) := by
      ext u i; fin_cases i <;> simp [v, nudgedLorenzField_def, lorenzField_def]; ring
    rw [heq]; intro u hu w hw; simpa [edist_add_right] using hLip hu hw
  have hY_der {X : ℝ → ℝ³} (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Icc a b) X) :
      ∀ s ∈ Ico 0 (b - a), HasDerivWithinAt (fun r ↦ X (b - r)) (v s (X (b - s))) (Ici s) s :=
    fun s hs ↦ by
      have hd_sub : HasDerivWithinAt (fun r : ℝ ↦ b - r) (-1) (Icc 0 (b - a)) s := by
        simpa using ((hasDerivAt_id s).const_sub b).hasDerivWithinAt
      have hcomp := (hX (b - s) (hmap (Ico_subset_Icc_self hs))).scomp s hd_sub hmap
      have hcomp' : HasDerivWithinAt (fun r ↦ X (b - r)) (v s (X (b - s))) (Icc 0 (b - a)) s :=
        hcomp.congr_deriv (by simp [v])
      exact hcomp'.mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
  have hs_mem : b - t ∈ Icc 0 (b - a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hgr := dist_le_of_trajectories_ODE_of_mem (v := v) (s := fun _ ↦ B) (K := L)
    (a := 0) (b := b - a) (δ := 0) (fun s _ ↦ hLip_s s)
    (hc₁.mono (Icc_subset_Icc_right le_rfl)) (hY_der h₁)
    (fun s hs ↦ mem_closedBall_zero_iff.mpr <|
      (hR₁ s (Ico_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (hc₂.mono (Icc_subset_Icc_right le_rfl)) (hY_der h₂)
    (fun s hs ↦ mem_closedBall_zero_iff.mpr <|
      (hR₂ s (Ico_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (by simp [hb]) (b - t) hs_mem
  exact dist_le_zero.mp (by simpa using hgr)

/-- Genuine-carrier counterexample to the literal reverse implication for arbitrary initial states:
at `θ* = lorenzChaoticParam = (10, 30, 8/3)`, there exist a non-equilibrium complete trajectory `X`
on `lorenzGlobalAttractor θ*` and `x̃₀ ≠ X 0` such that for every `μ ≥ 0`, `τ ≥ 0`, and `T > 0`,
the forward nudged solution `nudgedLorenzGlobalSol (X · 0) 0 x̃₀ θ* μ` at the true parameter has
strictly positive delayed cost `0 < C(σ*, ρ*, β*)`. -/
theorem exists_counterexample_thm4_mismatched_init :
    ∃ (X : ℝ → ℝ³) (xTilde₀ : ℝ³),
      IsCompleteLorenzTrajectory lorenzChaoticParam X ∧
      (∀ t : ℝ, X t ∈ lorenzGlobalAttractor lorenzChaoticParam) ∧
      ¬ IsLorenzEquilibrium lorenzChaoticParam (X 0) ∧
      xTilde₀ ≠ X 0 ∧
      ∀ (μ τ T : ℝ), 0 ≤ μ → 0 ≤ τ → 0 < T →
        0 < lorenzDelayedCost (fun t ↦ X t 0)
          (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ lorenzChaoticParam μ t 0)
          τ T := by
  have hσ : 0 < lorenzChaoticParam 0 := by rw [lorenzChaoticParam_def]; norm_num
  have hβ : 0 < lorenzChaoticParam 2 := by rw [lorenzChaoticParam_def]; norm_num
  have hρ1 : 1 < lorenzChaoticParam 1 := by rw [lorenzChaoticParam_def]; norm_num
  have hρ_ne : lorenzChaoticParam 1 ≠ 0 := by linarith
  obtain ⟨X, hX, hX_attr, hX_neq, _⟩ :=
    exists_nonEquilibrium_completeTrajectory_mem_attractor hσ hβ hρ1
  let xTilde₀ : ℝ³ := X 0 + vec3 1 0 0
  have hx_ne : xTilde₀ ≠ X 0 := fun h ↦ by
    have h0 := congrArg (· (0 : Fin 3)) h
    simp [xTilde₀] at h0
  refine ⟨X, xTilde₀, hX, hX_attr, hX_neq, hx_ne, fun μ τ T hμ hτ hT ↦ ?_⟩
  let XTilde := nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ lorenzChaoticParam μ
  have hx_cont : ContinuousOn (fun s ↦ X s 0) (Ici 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      (continuous_iff_continuousAt.mpr fun s ↦ (hX s).continuousAt)).continuousOn
  have hXT_ici := isNudgedLorenzTrajectory_nudgedLorenzGlobalSol (xTilde₀ := xTilde₀)
    hσ hβ hμ hx_cont
  have hnn := lorenzDelayedCost_nonneg (fun t ↦ X t 0) (fun t ↦ XTilde t 0) τ hT.le
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hXT_win : IsNudgedLorenzTrajectory (vec3 (lorenzChaoticParam 0) (lorenzChaoticParam 1)
      (lorenzChaoticParam 2)) μ (fun t ↦ X t 0) (Icc τ (τ + T)) XTilde := by
    rw [eq_vec3_coords]
    exact fun t ht ↦ (hXT_ici t (hτ.trans ht.1)).mono
      ((Icc_subset_Icc_left hτ).trans Icc_subset_Ici_self)
  have heq_win := (eqOn_and_eq_rho_beta_of_delayedCost_eq_zero hσ hβ hρ_ne hX hX_attr hX_neq hT
    hXT_win hzero.symm).1
  have hτ_eq : XTilde τ = X τ := heq_win ⟨le_rfl, by linarith⟩
  have hX_nudged : IsNudgedLorenzTrajectory lorenzChaoticParam μ (fun t ↦ X t 0) (Icc 0 τ) X :=
    fun t _ ↦ by
      have heq : nudgedLorenzField lorenzChaoticParam μ (fun s ↦ X s 0) t (X t) =
          lorenzField lorenzChaoticParam (X t) := by
        rw [nudgedLorenzField_eq_lorenzField_add]; exact ext_coords (by simp) (by simp) (by simp)
      rw [heq]; exact (hX t).hasDerivWithinAt
  have h0_eq : XTilde 0 = X 0 := eqOn_Icc_of_isNudgedLorenzTrajectory_of_eq_right
    lorenzChaoticParam μ (fun t ↦ X t 0)
    (fun t ht ↦ (hXT_ici t ht.1).mono Icc_subset_Ici_self) hX_nudged hτ_eq ⟨le_rfl, hτ⟩
  dsimp only [XTilde] at h0_eq
  rw [nudgedLorenzGlobalSol_init] at h0_eq
  exact hx_ne h0_eq

/-! ### 2. Quantitative Time-Delayed Stability Estimates -/

private lemma integral_exp_neg_mul_window {a τ T : ℝ} (ha : 0 < a) :
    ∫ t in τ..(τ + T), Real.exp (-a * t) =
      Real.exp (-a * τ) * ((1 - Real.exp (-a * T)) / a) := by
  let F : ℝ → ℝ := fun t ↦ -(Real.exp (-a * t) / a)
  have hderiv : ∀ x ∈ uIcc τ (τ + T), HasDerivAt F (Real.exp (-a * x)) x := fun x _ ↦ by
    have hd : HasDerivAt (fun t ↦ -a * t) (-a) x := by simpa using (hasDerivAt_id x).const_mul (-a)
    exact ((hd.exp.div_const a).neg).congr_deriv (by field_simp [ha.ne'])
  have hint : IntervalIntegrable (fun x ↦ Real.exp (-a * x)) volume τ (τ + T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; rw [show -a * (τ + T) = -a * τ + -a * T by ring, Real.exp_add]
  field_simp [ha.ne']; ring

/-- Repaired time-delayed cost upper bound: integrating the exponential synchronization-mismatch
estimate over `[τ, τ + T]` separates the `e^{-2 γ τ}` initial-state transient from the persistent
`(C_K / γ) ‖θ - θ*‖²` parameter-mismatch floor. -/
theorem lorenzDelayedCost_le_exp_add_mismatch {K μ τ T : ℝ} {θStar θ : ℝ³} {X XTilde : ℝ → ℝ³}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hβ : 0 < θ 2) (hμ : lorenzMuThreshold K θ < μ)
    (hX : IsLorenzTrajectory θStar (Ici 0) X)
    (hXTilde : IsNudgedLorenzTrajectory θ μ (fun s ↦ X s 0) (Ici 0) XTilde)
    (hX_bd : ∀ t ∈ Ici (0 : ℝ), ‖X t‖ ≤ K) :
    let γ := lorenzSyncRate K θ μ
    lorenzDelayedCost (fun t ↦ X t 0) (fun t ↦ XTilde t 0) τ T ≤
      ‖X 0 - XTilde 0‖ ^ 2 * Real.exp (-2 * γ * τ) *
          ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) +
        (lorenzMismatchConst K (θ 2) / γ) * ‖θ - θStar‖ ^ 2 := by
  intro γ; have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  set A := ‖X 0 - XTilde 0‖ ^ 2; set B := (lorenzMismatchConst K (θ 2) / γ) * ‖θ - θStar‖ ^ 2
  have hpt : ∀ t ∈ Icc τ (τ + T), (XTilde t 0 - X t 0) ^ 2 ≤ A * Real.exp (-2 * γ * t) + B :=
    fun t ht ↦ by
      have hcoord : (XTilde t 0 - X t 0) ^ 2 ≤ ‖X t - XTilde t‖ ^ 2 := by
        rw [sub_sq_comm, ← sq_abs]
        exact sq_le_sq'
          (by linarith [abs_nonneg (X t 0 - XTilde t 0), norm_nonneg (X t - XTilde t)])
          (coord_abs_le_norm (X t - XTilde t) 0)
      have hsync := norm_sq_sub_le_exp_add_mismatch hβ hμ hX hXTilde hX_bd (hτ.trans ht.1)
      rw [sub_zero, norm_sub_rev θStar θ] at hsync; exact hcoord.trans hsync
  have hX_cont : ContinuousOn (fun t ↦ X t 0) (Icc τ (τ + T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn fun t ht ↦
      ((hX t (hτ.trans ht.1)).continuousWithinAt).mono
        ((Icc_subset_Icc_left hτ).trans Icc_subset_Ici_self)
  have hXT_cont : ContinuousOn (fun t ↦ XTilde t 0) (Icc τ (τ + T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn fun t ht ↦
      ((hXTilde t (hτ.trans ht.1)).continuousWithinAt).mono
        ((Icc_subset_Icc_left hτ).trans Icc_subset_Ici_self)
  have hi_lhs :=
    ((hXT_cont.sub hX_cont).pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have hi_exp : IntervalIntegrable (fun t ↦ A * Real.exp (-2 * γ * t)) volume τ (τ + T) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint_le := intervalIntegral.integral_mono_on (by linarith : τ ≤ τ + T) hi_lhs
    (hi_exp.add continuousOn_const.intervalIntegrable) hpt
  rw [intervalIntegral.integral_add hi_exp continuousOn_const.intervalIntegrable,
    intervalIntegral.integral_const_mul,
    show (fun x ↦ Real.exp (-2 * γ * x)) = (fun x ↦ Real.exp (-(2 * γ) * x)) by ext x; ring_nf,
    integral_exp_neg_mul_window (by positivity : 0 < 2 * γ),
    intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint_le
  rw [lorenzDelayedCost_def]
  calc (1 / T) * ∫ t in τ..(τ + T), (XTilde t 0 - X t 0) ^ 2
      ≤ (1 / T) * (A * (Real.exp (-(2 * γ) * τ) * ((1 - Real.exp (-(2 * γ) * T)) / (2 * γ))) +
          T * B) := mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hT.le)
    _ = A * Real.exp (-2 * γ * τ) * ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) + B := by
        rw [show -(2 * γ) * τ = -2 * γ * τ by ring, show -(2 * γ) * T = -2 * γ * T by ring]
        field_simp [hT.ne', hγ.ne']

private lemma mul_abs_le_young' (c a b M r : ℝ) (hr : 0 < r) (hc : |c| ≤ M) :
    c * a * b ≤ M ^ 2 / (2 * r) * a ^ 2 + r / 2 * b ^ 2 := by
  have h1 : c * a * b ≤ M * |a| * |b| :=
    (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (abs_nonneg a)) (abs_nonneg b)
  refine h1.trans ?_
  rw [← sq_abs a, ← sq_abs b, ← sub_nonneg, show M ^ 2 / (2 * r) * |a| ^ 2 + r / 2 * |b| ^ 2 -
      M * |a| * |b| = (M * |a| - r * |b|) ^ 2 / (2 * r) by field_simp [hr.ne']; ring]
  exact div_nonneg (sq_nonneg _) (by positivity)

private lemma norm_sq_sub_trueParam_le_Icc {K μ b : ℝ} {θStar : ℝ³} {X XTilde : ℝ → ℝ³}
    (hβ : 0 < θStar 2)
    (hX : IsLorenzTrajectory θStar (Icc 0 b) X)
    (hXTilde : IsNudgedLorenzTrajectory θStar μ (fun s ↦ X s 0) (Icc 0 b) XTilde)
    (hX_bd : ∀ t ∈ Icc 0 b, ‖X t‖ ≤ K) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖X t - XTilde t‖ ^ 2 ≤
      ‖X 0 - XTilde 0‖ ^ 2 * Real.exp (-2 * lorenzSyncRate K θStar μ * t) := by
  set γ := lorenzSyncRate K θStar μ
  let V : ℝ → ℝ := fun s ↦ ‖X s - XTilde s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * ⟪X s - XTilde s,
    lorenzField θStar (X s) - nudgedLorenzField θStar μ (fun r ↦ X r 0) s (XTilde s)⟫
  have hVc : ContinuousOn V (Icc 0 t) :=
    (((ContinuousOn.sub (fun s hs ↦ (hX s hs).continuousWithinAt)
      (fun s hs ↦ (hXTilde s hs).continuousWithinAt)).mono
        (Icc_subset_Icc_right ht.2)).norm).pow 2
  have hVd : ∀ s ∈ Ico 0 t, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hs_b : s ∈ Icc 0 b := Icc_subset_Icc_right ht.2 (Ico_subset_Icc_self hs)
    exact ODE.hasDerivWithinAt_norm_sq (((hX s hs_b).sub (hXTilde s hs_b)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE (hs.2.trans_le ht.2)) (Icc_subset_Icc_left hs.1)))
  have hVle : ∀ s ∈ Ico 0 t, V' s ≤ -(2 * γ) * V s := fun s hs ↦ by
    set u := X s; set v := XTilde s
    have hs_b : s ∈ Icc 0 b := Icc_subset_Icc_right ht.2 (Ico_subset_Icc_self hs)
    have huy : |u 1| ≤ K := (coord_abs_le_norm u 1).trans (hX_bd s hs_b)
    have huz : |u 2| ≤ K := (coord_abs_le_norm u 2).trans (hX_bd s hs_b)
    have hinner : ⟪u - v, lorenzField θStar u - nudgedLorenzField θStar μ (fun r ↦ X r 0) s v⟫ =
        -(θStar 0 + μ) * (u 0 - v 0) ^ 2 - (u 1 - v 1) ^ 2 - θStar 2 * (u 2 - v 2) ^ 2 +
          (θStar 0 + θStar 1 - u 2) * (u 0 - v 0) * (u 1 - v 1) +
          u 1 * (u 0 - v 0) * (u 2 - v 2) := by
      have hcancel := lorenz_nonlinear_cancel (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
      rw [inner_eq_sum_coords]
      simp only [PiLp.sub_apply, lorenzField_apply_zero, lorenzField_apply_one,
        lorenzField_apply_two, nudgedLorenzField_apply_zero, nudgedLorenzField_apply_one,
        nudgedLorenzField_apply_two, u]; linarith
    have hxy := mul_abs_le_young' (θStar 0 + θStar 1 - u 2) (u 0 - v 0) (u 1 - v 1)
      (|θStar 0 + θStar 1| + K) (1 / 2) (by norm_num)
      ((abs_sub _ _).trans (add_le_add le_rfl huz))
    rw [show (2 : ℝ) * (1 / 2) = 1 by ring, div_one, show (1 / 2 : ℝ) / 2 = 1 / 4 by ring] at hxy
    have hxz := mul_abs_le_young' (u 1) (u 0 - v 0) (u 2 - v 2) K (θStar 2 / 2) (half_pos hβ) huy
    rw [show 2 * (θStar 2 / 2) = θStar 2 by ring,
      show θStar 2 / 2 / 2 = θStar 2 / 4 by ring] at hxz
    have hg0_le : γ ≤ θStar 0 + μ - (|θStar 0 + θStar 1| + K) ^ 2 - K ^ 2 / θStar 2 - 1 / 4 :=
      min_le_left _ _
    have hg1_le : γ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hg2_le : γ ≤ θStar 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hg0 := mul_le_mul_of_nonneg_right hg0_le (sq_nonneg (u 0 - v 0))
    have hg1 := mul_le_mul_of_nonneg_right hg1_le (sq_nonneg (u 1 - v 1))
    have hg2 := mul_le_mul_of_nonneg_right hg2_le (sq_nonneg (u 2 - v 2))
    have he0 : 0 ≤ (u 0 - v 0) ^ 2 := sq_nonneg (u 0 - v 0)
    have he1 : 0 ≤ (u 1 - v 1) ^ 2 := sq_nonneg (u 1 - v 1)
    have hβe2 : 0 ≤ θStar 2 * (u 2 - v 2) ^ 2 := mul_nonneg hβ.le (sq_nonneg (u 2 - v 2))
    have h2div : θStar 2 / 2 * (u 2 - v 2) ^ 2 = (1 / 2) * (θStar 2 * (u 2 - v 2) ^ 2) := by ring
    have h4div : θStar 2 / 4 * (u 2 - v 2) ^ 2 = (1 / 4) * (θStar 2 * (u 2 - v 2) ^ 2) := by ring
    rw [h2div] at hg2; rw [h4div] at hxz
    have hV_eq : V s = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
      dsimp only [V, u, v]; rw [norm_sq_eq_sum_coords]; simp only [PiLp.sub_apply]
    dsimp only [V']
    change 2 * ⟪u - v, lorenzField θStar u - nudgedLorenzField θStar μ (fun r ↦ X r 0) s v⟫ ≤ _
    rw [hinner, hV_eq]; linarith
  simpa only [V, sub_zero, neg_mul] using
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 2 * γ) hVc hVd hVle ⟨ht.1, le_rfl⟩

/-- Exponential synchronization upper bound on the normalized `L²(τ, τ + T)` norm of
`obsMismatchPath` at the true parameter `θ*`. -/
theorem l2WindowNorm_obsMismatchPath_trueParam_le {K μ τ T : ℝ} {θStar : ℝ³} {X : ℝ → ℝ³}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hθStar : θStar ∈ nudgedAdmissibleOpen K μ)
    (hX : IsLorenzTrajectory θStar (Icc 0 (τ + T)) X)
    (hX_bd : ∀ t ∈ Icc 0 (τ + T), ‖X t‖ ≤ K) (xTilde₀ : ℝ³) :
    let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
        fun s hs ↦ (hX s hs).continuousWithinAt).mono (Icc_subset_Icc_left hτ)
    let γ := lorenzSyncRate K θStar μ
    l2WindowNorm τ T (extendWindow τ T hT.le
        (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀ θStar)) ≤
      Real.sqrt ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) *
        Real.exp (-γ * τ) * ‖X 0 - xTilde₀‖ := by
  intro hxObs_win γ
  obtain ⟨_, hβ, hμ⟩ := mem_nudgedAdmissibleOpen_iff.mp hθStar
  have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  have hxObs : ContinuousOn (fun s ↦ X s 0) (Icc 0 (τ + T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      fun s hs ↦ (hX s hs).continuousWithinAt
  have hObs_bd : ∀ t ∈ Icc 0 (τ + T), |X t 0| ≤ K :=
    fun t ht ↦ (coord_abs_le_norm (X t) 0).trans (hX_bd t ht)
  have hXT := isNudgedLorenzTrajectory_nudgedLorenzFunc (add_nonneg hτ hT.le) hxObs hObs_bd
    xTilde₀ hθStar
  set XTilde := nudgedLorenzFunc (fun s ↦ X s 0) τ T μ xTilde₀ θStar
  have h1_lt : Real.exp (-2 * γ * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hfac_nn : 0 ≤ (1 - Real.exp (-2 * γ * T)) / (2 * γ * T) :=
    div_nonneg (by linarith) (by positivity)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [l2WindowNorm_obsMismatchPath_sq_eq_delayedCost hτ hT.le hxObs_win xTilde₀ θStar,
    lorenzDelayedCost_def]
  have hpt : ∀ t ∈ Icc τ (τ + T), (XTilde t 0 - X t 0) ^ 2 ≤
      ‖X 0 - xTilde₀‖ ^ 2 * Real.exp (-(2 * γ) * t) := fun t ht ↦ by
    have hcoord : (XTilde t 0 - X t 0) ^ 2 ≤ ‖X t - XTilde t‖ ^ 2 := by
      rw [sub_sq_comm, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (X t 0 - XTilde t 0), norm_nonneg (X t - XTilde t)])
        (coord_abs_le_norm (X t - XTilde t) 0)
    have hbd := norm_sq_sub_trueParam_le_Icc hβ hX hXT hX_bd ⟨hτ.trans ht.1, ht.2⟩
    rw [show XTilde 0 = xTilde₀ from nudgedLorenzFunc_zero _ _ _ _ _ _,
      show -2 * γ * t = -(2 * γ) * t by ring] at hbd
    exact hcoord.trans hbd
  have hi_lhs : IntervalIntegrable (fun t ↦ (XTilde t 0 - X t 0) ^ 2) volume τ (τ + T) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      (continuous_nudgedLorenzFunc _ _ _ _ _ _)).continuousOn.sub hxObs_win).pow
        2).intervalIntegrable_of_Icc (by linarith)
  have hi_rhs : IntervalIntegrable (fun t ↦ ‖X 0 - xTilde₀‖ ^ 2 * Real.exp (-(2 * γ) * t))
      volume τ (τ + T) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint_le := intervalIntegral.integral_mono_on (by linarith : τ ≤ τ + T) hi_lhs hi_rhs hpt
  rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_window (by positivity : 0 < 2 * γ)]
    at hint_le
  calc (1 / T) * ∫ t in τ..(τ + T), (XTilde t 0 - X t 0) ^ 2
      ≤ (1 / T) * (‖X 0 - xTilde₀‖ ^ 2 *
          (Real.exp (-(2 * γ) * τ) * ((1 - Real.exp (-(2 * γ) * T)) / (2 * γ)))) :=
        mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hT.le)
    _ = (Real.sqrt ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) *
          Real.exp (-γ * τ) * ‖X 0 - xTilde₀‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hfac_nn,
          show (Real.exp (-γ * τ)) ^ 2 = Real.exp (-(2 * γ) * τ) by
            rw [sq, ← Real.exp_add]; congr 1; ring,
          show -(2 * γ) * T = -2 * γ * T by ring]
        field_simp [hT.ne', hγ.ne']

/-- Genuine-carrier counterexample to exponential decay of the parameter-mismatch term:
at `θ* = lorenzChaoticParam = (10, 30, 8/3)` along `X(t) ≡ lorenzEquilPos θ*` on
`lorenzGlobalAttractor θ*` (`‖X t‖ ≤ K` with `K = lorenzAbsorbingRadius θ*`), in **every**
neighborhood `Metric.ball θ* r` (`r > 0`) there exists `θ = (10, 30 - δ, 8/3) ≠ θ*` such that, for
every admissible `μ > lorenzMuThreshold K θ` and `T > 0`, there exist `x̃₀ ∈ closedBall 0 K` and
`τ ≥ 0` whose forward nudged trajectory `nudgedLorenzGlobalSol` strictly violates both the literal
`(2 * K + ...)` bound of `\eqref{cest}` and the `‖X 0 - x̃₀‖²` variant. -/
theorem exists_counterexample_prop5_cest :
    let θStar := lorenzChaoticParam
    let K := lorenzAbsorbingRadius θStar
    let X : ℝ → ℝ³ := fun _ ↦ lorenzEquilPos θStar
    IsCompleteLorenzTrajectory θStar X ∧
      (∀ t : ℝ, X t ∈ lorenzGlobalAttractor θStar) ∧
      (∀ t : ℝ, ‖X t‖ ≤ K) ∧
      ∀ r : ℝ, 0 < r →
        ∃ θ ∈ Metric.ball θStar r,
          θ ≠ θStar ∧ 0 < θ 0 ∧ 0 < θ 2 ∧
          ∀ (μ T : ℝ), lorenzMuThreshold K θ < μ → 0 < T →
            ∃ (xTilde₀ : ℝ³) (τ : ℝ),
              xTilde₀ ∈ closedBall (0 : ℝ³) K ∧ 0 ≤ τ ∧
              let γ := lorenzSyncRate K θ μ
              let cost := lorenzDelayedCost (fun t ↦ X t 0)
                (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) τ T
              Real.exp (-2 * γ * τ) * (2 * K + ‖θ - θStar‖ ^ 2 / (2 * γ)) *
                  ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) < cost ∧
                Real.exp (-2 * γ * τ) * (‖X 0 - xTilde₀‖ ^ 2 + ‖θ - θStar‖ ^ 2 / (2 * γ)) *
                  ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) < cost := by
  intro θStar K X
  have hσ_star : 0 < θStar 0 := by dsimp only [θStar]; rw [lorenzChaoticParam_def]; norm_num
  have hβ_star : 0 < θStar 2 := by dsimp only [θStar]; rw [lorenzChaoticParam_def]; norm_num
  have hρ_star : 1 < θStar 1 := by dsimp only [θStar]; rw [lorenzChaoticParam_def]; norm_num
  have heq_pos := isLorenzEquilibrium_pos hβ_star.le hρ_star.le
  have hX_traj : IsCompleteLorenzTrajectory θStar X := fun t ↦ by
    dsimp only [X]; rw [isLorenzEquilibrium_iff.mp heq_pos]; exact hasDerivAt_const t _
  have hX_attr : ∀ t : ℝ, X t ∈ lorenzGlobalAttractor θStar := fun _ ↦
    mem_lorenzGlobalAttractor_of_isLorenzEquilibrium hσ_star hβ_star heq_pos
  have hX_bd : ∀ t : ℝ, ‖X t‖ ≤ K := fun t ↦
    norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor hσ_star hβ_star (hX_attr t)
  refine ⟨hX_traj, hX_attr, hX_bd, fun r hr ↦ ?_⟩
  let δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hδ_le : δ ≤ 1 := min_le_right _ _
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let θ : ℝ³ := vec3 10 (30 - δ) (8 / 3)
  have hθ_ball : θ ∈ Metric.ball θStar r := by
    rw [Metric.mem_ball, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' hr,
      norm_sq_eq_sum_coords]
    have h0 : θ 0 - θStar 0 = 0 := by simp [θ, θStar, lorenzChaoticParam_def]
    have h1 : θ 1 - θStar 1 = -δ := by simp [θ, θStar, lorenzChaoticParam_def]
    have h2 : θ 2 - θStar 2 = 0 := by simp [θ, θStar, lorenzChaoticParam_def]
    simp only [PiLp.sub_apply]
    rw [h0, h1, h2]
    nlinarith [sq_nonneg δ]
  have hθ_ne : θ ≠ θStar := fun h ↦ by
    have h1 := congrArg (· (1 : Fin 3)) h
    dsimp only [θ, θStar] at h1; rw [lorenzChaoticParam_def] at h1; simp at h1; linarith
  have hθ0 : 0 < θ 0 := by simp [θ]
  have hθ2 : 0 < θ 2 := by simp [θ]
  refine ⟨θ, hθ_ball, hθ_ne, hθ0, hθ2, fun μ T hμ hT ↦ ?_⟩
  have hμ_pos : 0 < μ := by
    rw [lorenzMuThreshold_def] at hμ
    have hK_nn : 0 ≤ K := (norm_nonneg (X 0)).trans (hX_bd 0)
    have hsum : θ 0 + θ 1 = 40 - δ := by simp [θ]; ring
    have habs : 39 ≤ |θ 0 + θ 1| := by rw [hsum, abs_of_nonneg (by linarith)]; linarith
    have h1 : 39 ^ 2 ≤ (|θ 0 + θ 1| + K) ^ 2 := by nlinarith [hK_nn]
    have h2 : 0 ≤ K ^ 2 / θ 2 := div_nonneg (sq_nonneg K) hθ2.le
    have h0_val : θ 0 = 10 := by simp [θ]
    linarith
  let xStar : ℝ := lorenzEquilPos θStar 0
  have hxStar_sq : xStar ^ 2 = 232 / 3 := by
    dsimp only [xStar, θStar]; rw [lorenzEquilPos_apply_zero, lorenzChaoticParam_def]
    simp only [vec3_one_idx, vec3_two_idx]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hxStar_pos : 0 < xStar := by
    dsimp only [xStar, θStar]; rw [lorenzEquilPos_apply_zero, lorenzChaoticParam_def]
    exact Real.sqrt_pos.mpr (by norm_num)
  let yFn : ℝ → ℝ := fun x ↦ (8 / 3) * (30 - δ) * x / (8 / 3 + x ^ 2)
  let zFn : ℝ → ℝ := fun x ↦ (30 - δ) * x ^ 2 / (8 / 3 + x ^ 2)
  let f : ℝ → ℝ := fun x ↦ 10 * (yFn x - x) + μ * (xStar - x)
  have hden_pos : ∀ x : ℝ, 0 < 8 / 3 + x ^ 2 := fun x ↦ by nlinarith [sq_nonneg x]
  have hf_cont : ContinuousOn f (Icc 0 xStar) :=
    ((continuousOn_const.mul ((((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_id.pow 2)) fun x _ ↦ (hden_pos x).ne')).sub
        continuousOn_id)).add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
  have hf0 : 0 < f 0 := by rw [show f 0 = μ * xStar by dsimp [f, yFn]; norm_num]; positivity
  have hfxStar : f xStar < 0 := by
    have hval : f xStar = -(δ / 3) * xStar := by
      dsimp [f, yFn]; rw [show (8 / 3 : ℝ) + xStar ^ 2 = 80 by linarith [hxStar_sq]]; ring
    rw [hval]; nlinarith [hxStar_pos, hδ_pos]
  obtain ⟨xEq, hxEq_mem, hfxEq⟩ := intermediate_value_Icc' hxStar_pos.le hf_cont
    ⟨hfxStar.le, hf0.le⟩
  have hxEq_ne : xEq ≠ xStar := fun h ↦ by rw [h] at hfxEq; linarith
  let xTilde₀ : ℝ³ := vec3 xEq (yFn xEq) (zFn xEq)
  have hxTilde₀_ball : xTilde₀ ∈ closedBall (0 : ℝ³) K := by
    have hy_nn : 0 ≤ yFn xEq := div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hxEq_mem.1) (hden_pos xEq).le
    have hy_le : yFn xEq ≤ xStar := by
      have h0 : 10 * (yFn xEq - xEq) + μ * (xStar - xEq) = 0 := hfxEq
      linarith [hxEq_mem.2, mul_nonneg hμ_pos.le (by linarith [hxEq_mem.2] : 0 ≤ xStar - xEq)]
    have hz_nn : 0 ≤ zFn xEq :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg xEq)) (hden_pos xEq).le
    have hz_le : zFn xEq ≤ 29 := by
      dsimp [zFn]; rw [div_le_iff₀ (hden_pos xEq)]
      have hxEq_sq : xEq ^ 2 ≤ xStar ^ 2 := sq_le_sq' (by linarith [hxEq_mem.1]) hxEq_mem.2
      have hsub : (1 - δ) * xEq ^ 2 ≤ xEq ^ 2 := mul_le_of_le_one_left (sq_nonneg xEq) (by linarith)
      linarith [hxStar_sq, hxEq_sq, hsub]
    have hePos2 : lorenzEquilPos θStar 2 = 29 := by
      dsimp only [θStar]; rw [lorenzEquilPos_apply_two, lorenzChaoticParam_def]; norm_num
    have hnorm_le : ‖xTilde₀‖ ^ 2 ≤ ‖X 0‖ ^ 2 := by
      rw [norm_sq_eq_sum_coords, norm_sq_eq_sum_coords]
      dsimp only [xTilde₀, X]
      rw [vec3_zero_idx, vec3_one_idx, vec3_two_idx, hePos2,
        show lorenzEquilPos θStar 0 = xStar from rfl,
        show lorenzEquilPos θStar 1 = xStar by
          rw [lorenzEquilPos_apply_one, ← lorenzEquilPos_apply_zero]]
      nlinarith [hxEq_mem.1, hxEq_mem.2]
    rw [mem_closedBall_zero_iff]
    exact (le_of_sq_le_sq hnorm_le (norm_nonneg (X 0))).trans (hX_bd 0)
  have hfield0 : ∀ t : ℝ, nudgedLorenzField θ μ (fun s ↦ X s 0) t xTilde₀ = 0 := fun t ↦ by
    have hd_ne : (8 / 3 : ℝ) + xEq ^ 2 ≠ 0 := (hden_pos xEq).ne'
    refine ext_coords ?_ ?_ ?_
    · change 10 * (yFn xEq - xEq) + μ * (xStar - xEq) = 0; exact hfxEq
    · simp only [nudgedLorenzField_apply_one, θ, xTilde₀, vec3_zero_idx, vec3_one_idx,
        vec3_two_idx, PiLp.zero_apply]
      dsimp only [yFn, zFn]; field_simp [hd_ne]; ring
    · simp only [nudgedLorenzField_apply_two, θ, xTilde₀, vec3_zero_idx, vec3_one_idx,
        vec3_two_idx, PiLp.zero_apply]
      dsimp only [yFn, zFn]; field_simp [hd_ne]; ring
  have hsol_const : ∀ t ≥ (0 : ℝ),
      nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t = xTilde₀ := fun t ht ↦
    (eq_nudgedLorenzGlobalSol_of_isNudged (X := fun _ ↦ xTilde₀) hθ0 hθ2 hμ_pos.le
      continuousOn_const rfl (fun s _ ↦ by
        change HasDerivWithinAt (fun _ ↦ xTilde₀)
          (nudgedLorenzField θ μ (fun r ↦ X r 0) s xTilde₀) (Ici 0) s
        rw [hfield0 s]; exact hasDerivWithinAt_const s (Ici 0) xTilde₀) ht).symm
  have hcost_eq : ∀ τ ≥ (0 : ℝ),
      lorenzDelayedCost (fun t ↦ X t 0)
        (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0) τ T =
        (xEq - xStar) ^ 2 := fun τ hτ ↦ by
    rw [lorenzDelayedCost_def]
    have hint : ∫ t in τ..(τ + T),
        (nudgedLorenzGlobalSol (fun s ↦ X s 0) 0 xTilde₀ θ μ t 0 - X t 0) ^ 2 =
        ∫ _ in τ..(τ + T), (xEq - xStar) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht; rw [hsol_const t (hτ.trans ht.1)]; rfl
    rw [hint, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    field_simp [hT.ne']
  set γ := lorenzSyncRate K θ μ; have hγ : 0 < γ := lorenzSyncRate_pos hθ2 hμ
  let facT := (1 - Real.exp (-2 * γ * T)) / (2 * γ * T)
  have hfacT_nn : 0 ≤ facT :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by positivity)
  let C_rhs := max (2 * K + ‖θ - θStar‖ ^ 2 / (2 * γ))
      (‖X 0 - xTilde₀‖ ^ 2 + ‖θ - θStar‖ ^ 2 / (2 * γ)) * facT
  have hlim : Tendsto (fun τ : ℝ ↦ C_rhs * Real.exp (-(2 * γ) * τ)) atTop (𝓝 0) :=
    Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero (by positivity) C_rhs
  obtain ⟨τ₀, hτ₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 _
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hxEq_ne)))
  let τ := max τ₀ 0
  refine ⟨xTilde₀, τ, hxTilde₀_ball, le_max_right _ _, ?_⟩
  rw [hcost_eq τ (le_max_right _ _)]
  have hlt := hτ₀ τ (le_max_left _ _)
  have hexp_eq : Real.exp (-2 * γ * τ) = Real.exp (-(2 * γ) * τ) := by ring_nf
  have hexp_nn : 0 ≤ Real.exp (-2 * γ * τ) := (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · calc Real.exp (-2 * γ * τ) * (2 * K + ‖θ - θStar‖ ^ 2 / (2 * γ)) * facT
        ≤ Real.exp (-2 * γ * τ) *
            max (2 * K + ‖θ - θStar‖ ^ 2 / (2 * γ))
              (‖X 0 - xTilde₀‖ ^ 2 + ‖θ - θStar‖ ^ 2 / (2 * γ)) * facT := by
          gcongr; exact le_max_left _ _
      _ = C_rhs * Real.exp (-(2 * γ) * τ) := by rw [hexp_eq]; dsimp only [C_rhs]; ring
      _ < (xEq - xStar) ^ 2 := hlt
  · calc Real.exp (-2 * γ * τ) * (‖X 0 - xTilde₀‖ ^ 2 + ‖θ - θStar‖ ^ 2 / (2 * γ)) * facT
        ≤ Real.exp (-2 * γ * τ) *
            max (2 * K + ‖θ - θStar‖ ^ 2 / (2 * γ))
              (‖X 0 - xTilde₀‖ ^ 2 + ‖θ - θStar‖ ^ 2 / (2 * γ)) * facT := by
          gcongr; exact le_max_right _ _
      _ = C_rhs * Real.exp (-(2 * γ) * τ) := by rw [hexp_eq]; dsimp only [C_rhs]; ring
      _ < (xEq - xStar) ^ 2 := hlt

private lemma window_cauchy_schwarz {τ T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ (τ + T))) (hg : ContinuousOn g (Icc τ (τ + T))) :
    (1 / T) * ∫ t in τ..(τ + T), f t * g t ≤ l2WindowNorm τ T f * l2WindowNorm τ T g := by
  set A := l2WindowNorm τ T f; set B := l2WindowNorm τ T g
  have hA_nn : 0 ≤ A := l2WindowNorm_nonneg τ T f
  have hB_nn : 0 ≤ B := l2WindowNorm_nonneg τ T g
  by_contra hgt; push Not at hgt
  set δ := (1 / T) * (∫ t in τ..(τ + T), f t * g t) - A * B
  have hδ : 0 < δ := sub_pos.mpr hgt
  let ε : ℝ := min 1 (δ / (2 * (A + B + 1)))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  let A' := A + ε; let B' := B + ε
  have hA' : 0 < A' := by positivity
  have hB' : 0 < B' := by positivity
  have hpt : ∀ t ∈ Icc τ (τ + T),
      2 * A' * B' * (f t * g t) ≤ B' ^ 2 * (f t) ^ 2 + A' ^ 2 * (g t) ^ 2 := fun t _ ↦ by
    nlinarith [sq_nonneg (B' * f t - A' * g t)]
  have hi_fg : IntervalIntegrable (fun t ↦ f t * g t) volume τ (τ + T) :=
    (hf.mul hg).intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have hi_f2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume τ (τ + T) :=
    (hf.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have hi_g2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) volume τ (τ + T) :=
    (hg.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have hint := intervalIntegral.integral_mono_on (by linarith : τ ≤ τ + T)
    (hi_fg.const_mul (2 * A' * B')) ((hi_f2.const_mul (B' ^ 2)).add (hi_g2.const_mul (A' ^ 2))) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi_f2.const_mul _) (hi_g2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT.le)
  have hA_sq := (sq_l2WindowNorm (τ := τ) hT.le f).symm
  have hB_sq := (sq_l2WindowNorm (τ := τ) hT.le g).symm
  have hstep1 : 2 * A' * B' * ((1 / T) * ∫ t in τ..(τ + T), f t * g t) ≤ 2 * A' ^ 2 * B' ^ 2 := by
    have hcalc : (1 / T) * (B' ^ 2 * (∫ t in τ..(τ + T), (f t) ^ 2) +
        A' ^ 2 * (∫ t in τ..(τ + T), (g t) ^ 2)) = B' ^ 2 * A ^ 2 + A' ^ 2 * B ^ 2 := by
      rw [mul_add, ← mul_assoc, mul_comm (1 / T) (B' ^ 2), mul_assoc, hA_sq,
        ← mul_assoc, mul_comm (1 / T) (A' ^ 2), mul_assoc, hB_sq]
    have h1 : A ^ 2 ≤ A' ^ 2 := sq_le_sq' (by linarith) (by dsimp [A']; linarith)
    have h2 : B ^ 2 ≤ B' ^ 2 := sq_le_sq' (by linarith) (by dsimp [B']; linarith)
    nlinarith
  have hstep2 : (1 / T) * ∫ t in τ..(τ + T), f t * g t ≤ A' * B' := by
    have hpos : 0 < 2 * A' * B' := by positivity
    nlinarith
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε * (2 * (A + B + 1)) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 2 * (A + B + 1))).mp (min_le_right _ _)
  have hA'B' : A' * B' ≤ A * B + δ / 2 := by
    dsimp only [A', B']
    have h1 : ε * (A + B + ε) ≤ ε * (A + B + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  dsimp only [δ] at hA'B'; linarith

private lemma l2WindowNorm_congr_Icc {τ T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hfg : ∀ t ∈ Icc τ (τ + T), f t = g t) : l2WindowNorm τ T f = l2WindowNorm τ T g := by
  rw [l2WindowNorm_def, l2WindowNorm_def]; congr 2
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by linarith)] at ht; rw [hfg t ht]

private lemma l2WindowNorm_neg (τ T : ℝ) (f : ℝ → ℝ) :
    l2WindowNorm τ T (fun t ↦ -f t) = l2WindowNorm τ T f := by simp [l2WindowNorm_def]

private lemma l2WindowNorm_add_le {τ T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc τ (τ + T))) (hg : ContinuousOn g (Icc τ (τ + T))) :
    l2WindowNorm τ T (fun t ↦ f t + g t) ≤ l2WindowNorm τ T f + l2WindowNorm τ T g := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · rw [l2WindowNorm_def, l2WindowNorm_def, l2WindowNorm_def]; simp
  · refine le_of_sq_le_sq ?_ (add_nonneg (l2WindowNorm_nonneg _ _ _) (l2WindowNorm_nonneg _ _ _))
    rw [sq_l2WindowNorm hT]
    have hi_f2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume τ (τ + T) :=
      (hf.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hi_g2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) volume τ (τ + T) :=
      (hg.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hi_fg : IntervalIntegrable (fun t ↦ 2 * (f t * g t)) volume τ (τ + T) :=
      ((hf.mul hg).const_mul 2).intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hexp : ∫ t in τ..(τ + T), (f t + g t) ^ 2 =
        (∫ t in τ..(τ + T), (f t) ^ 2) + (∫ t in τ..(τ + T), 2 * (f t * g t)) +
          (∫ t in τ..(τ + T), (g t) ^ 2) := by
      rw [← intervalIntegral.integral_add hi_f2 hi_fg,
        ← intervalIntegral.integral_add (hi_f2.add hi_fg) hi_g2]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hexp, intervalIntegral.integral_const_mul]
    nlinarith [window_cauchy_schwarz hT_pos hf hg, sq_l2WindowNorm (τ := τ) hT f,
      sq_l2WindowNorm (τ := τ) hT g]

/-- Continuity of the normalized `L²(τ, τ + T)` norm along a continuous family of window functions
`Φ : X_top → C(Icc τ (τ + T), ℝ)`. -/
theorem continuous_l2WindowNorm_extendWindow_comp {X_top : Type*} [TopologicalSpace X_top]
    {τ T : ℝ} (hT : 0 ≤ T) {Φ : X_top → C(Icc τ (τ + T), ℝ)} (hΦ : Continuous Φ) :
    Continuous (fun x ↦ l2WindowNorm τ T (extendWindow τ T hT (Φ x))) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [(hΦ.continuousAt).eventually (Metric.ball_mem_nhds (Φ x₀) hε)] with x hx
  rw [Real.dist_eq, abs_lt]
  have hlt : ‖Φ x - Φ x₀‖ < ε := by simpa [dist_eq_norm] using hx
  have hstep (g₁ g₂ : C(Icc τ (τ + T), ℝ)) :
      l2WindowNorm τ T (extendWindow τ T hT g₁) ≤
        l2WindowNorm τ T (extendWindow τ T hT g₂) + ‖g₁ - g₂‖ := by
    rw [l2WindowNorm_congr_Icc hT (g := fun t ↦ extendWindow τ T hT g₂ t +
      extendWindow τ T hT (g₁ - g₂) t) fun t ht ↦ by simp [extendWindow_of_mem hT _ ht]]
    exact (l2WindowNorm_add_le hT (continuous_extendWindow hT g₂).continuousOn
      (continuous_extendWindow hT (g₁ - g₂)).continuousOn).trans
      (add_le_add le_rfl (l2WindowNorm_extendWindow_le_norm hT (g₁ - g₂)))
  have h1 := hstep (Φ x) (Φ x₀)
  have h2 := (hstep (Φ x₀) (Φ x)).trans (add_le_add le_rfl (norm_sub_rev (Φ x₀) (Φ x)).le)
  exact ⟨by linarith, by linarith⟩

private lemma l2WindowNorm_integral_Icc_le {τ T : ℝ} (hT : 0 < T)
    (Γ : C(Icc (0 : ℝ) 1, C(Icc τ (τ + T), ℝ))) :
    l2WindowNorm τ T (fun t ↦ ∫ s in (0 : ℝ)..1,
      extendWindow τ T hT.le (Γ (projIcc 0 1 zero_le_one s)) t) ≤
      ∫ s in (0 : ℝ)..1, l2WindowNorm τ T
        (extendWindow τ T hT.le (Γ (projIcc 0 1 zero_le_one s))) := by
  have hτT : τ ≤ τ + T := by linarith
  let H : ℝ → ℝ → ℝ := fun s t ↦ extendWindow τ T hT.le (Γ (projIcc 0 1 zero_le_one s)) t
  have hH_cont : Continuous (Function.uncurry H) := by
    have hH_eq : Function.uncurry H = fun p : ℝ × ℝ ↦
        (Γ (projIcc 0 1 zero_le_one p.1)) (projIcc τ (τ + T) hτT p.2) := by
      ext ⟨s, t⟩; simp [H, extendWindow_def]
    rw [hH_eq]
    exact continuous_eval.comp ((Γ.continuous.comp ((continuous_projIcc (a := 0) (b := 1)
      (h := zero_le_one)).comp continuous_fst)).prodMk
        ((continuous_projIcc (a := τ) (b := τ + T) (h := hτT)).comp continuous_snd))
  have hH_bd : ∀ s t : ℝ, |H s t| ≤ ‖Γ‖ := fun s t ↦ by
    dsimp only [H]; rw [extendWindow_def]
    have h1 := (Γ (projIcc 0 1 zero_le_one s)).norm_coe_le_norm (projIcc τ (τ + T) hτT t)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (Γ.norm_coe_le_norm (projIcc 0 1 zero_le_one s))
  let w : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, H s t
  have hw_cont : Continuous w :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s ↦ H s t) (hH_cont.comp continuous_swap) 0 1
  set L := l2WindowNorm τ T w
  have hnorm_cont : Continuous (fun s : ℝ ↦ l2WindowNorm τ T (H s)) :=
    continuous_l2WindowNorm_extendWindow_comp hT.le
      (Γ.continuous.comp (continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)))
  by_cases hL0 : L = 0
  · rw [hL0]; exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ l2WindowNorm_nonneg _ _ _
  have hL_pos : 0 < L := lt_of_le_of_ne (l2WindowNorm_nonneg τ T w) (Ne.symm hL0)
  have hL_sq : L ^ 2 = ∫ s in (0 : ℝ)..1, ((1 / T) * ∫ t in τ..(τ + T), w t * H s t) := by
    rw [sq_l2WindowNorm hT.le w]
    have h1 : ∫ t in τ..(τ + T), (w t) ^ 2 = ∫ t in τ..(τ + T), ∫ s in (0 : ℝ)..1, w t * H s t :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [sq, ← intervalIntegral.integral_const_mul]
    rw [h1, intervalIntegral.integral_of_le hτT,
      intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hτT]
    let μ_t := volume.restrict (Ioc τ (τ + T)); let μ_s := volume.restrict (Ioc (0 : ℝ) 1)
    have : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
    have : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
    have hint_prod : Integrable (Function.uncurry (fun t s : ℝ ↦ w t * H s t)) (μ_t.prod μ_s) := by
      obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hw_cont.continuousOn (s := Icc τ (τ + T)))
      have hcont_prod : Continuous (Function.uncurry (fun t s : ℝ ↦ w t * H s t)) :=
        (hw_cont.comp continuous_fst).mul (hH_cont.comp continuous_swap)
      have hae_meas : ∀ᵐ p : ℝ × ℝ ∂(μ_t.prod μ_s), p.1 ∈ Icc τ (τ + T) := by
        rw [Measure.ae_prod_iff_ae_ae]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact Eventually.of_forall fun _ ↦ Ioc_subset_Icc_self ht
        · exact isClosed_Icc.measurableSet.preimage measurable_fst
      refine Integrable.of_bound hcont_prod.aestronglyMeasurable (max M_w 0 * ‖Γ‖) ?_
      filter_upwards [hae_meas] with p hp
      change ‖w p.1 * H p.2 p.1‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (H p.2 p.1)]
      exact mul_le_mul ((hM_w p.1 hp).trans (le_max_left _ _)) (hH_bd p.2 p.1) (abs_nonneg _)
        (le_max_right _ _)
    rw [MeasureTheory.integral_integral_swap hint_prod, ← MeasureTheory.integral_const_mul]
  have hmono : ∫ s in (0 : ℝ)..1, ((1 / T) * ∫ t in τ..(τ + T), w t * H s t) ≤
      ∫ s in (0 : ℝ)..1, L * l2WindowNorm τ T (H s) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_
      ((hnorm_cont.const_mul L).intervalIntegrable _ _) fun s _ ↦
        window_cauchy_schwarz hT hw_cont.continuousOn
          (continuous_extendWindow hT.le _).continuousOn
    have hcont_inner : Continuous (fun s : ℝ ↦ (1 / T) * ∫ t in τ..(τ + T), w t * H s t) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t ↦ w t * H s t) ((hw_cont.comp continuous_snd).mul hH_cont) τ (τ + T))
    exact hcont_inner.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul L] at hmono
  have hle : L ^ 2 ≤ L * ∫ s in (0 : ℝ)..1, l2WindowNorm τ T (H s) := hL_sq ▸ hmono
  nlinarith

/-- Fundamental theorem of calculus and Minkowski integral bound for the observation-mismatch map
`Ψ = obsMismatchPath`: on any convex subset `U ⊆ nudgedAdmissibleOpen K μ`, the linearized
directional norm `‖DΨ(θ*) h‖_{L²(τ, τ + T)}` is bounded by `C(θ)^{1/2} + ‖Ψ(θ*)‖_{L²}` plus the
segment integral of `‖(DΨ(θ* + s h) - DΨ(θ*)) h‖_{L²}`. -/
theorem obsMismatch_linearization_ineq {K μ τ T : ℝ} {U : Set ℝ³} {θStar θ : ℝ³}
    {X : ℝ → ℝ³} (hτ : 0 ≤ τ) (hT : 0 < T)
    (hX : IsLorenzTrajectory θStar (Icc 0 (τ + T)) X)
    (hX_bd : ∀ t ∈ Icc 0 (τ + T), ‖X t‖ ≤ K)
    (hU : U ⊆ nudgedAdmissibleOpen K μ) (hU_conv : Convex ℝ U)
    (hθStar : θStar ∈ U) (hθ : θ ∈ U) (xTilde₀ : ℝ³) :
    let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
        fun s hs ↦ (hX s hs).continuousWithinAt).mono (Icc_subset_Icc_left hτ)
    let Ψ := obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀
    let h := θ - θStar
    l2WindowNorm τ T (extendWindow τ T hT.le (fderiv ℝ Ψ θStar h)) ≤
      Real.sqrt (lorenzDelayedCost (fun t ↦ X t 0)
        (fun t ↦ nudgedLorenzFunc (fun s ↦ X s 0) τ T μ xTilde₀ θ t 0) τ T) +
      l2WindowNorm τ T (extendWindow τ T hT.le (Ψ θStar)) +
      ∫ s in (0 : ℝ)..1, l2WindowNorm τ T (extendWindow τ T hT.le
        ((fderiv ℝ Ψ (θStar + (projIcc 0 1 zero_le_one s : ℝ) • h) - fderiv ℝ Ψ θStar) h)) := by
  intro hxObs_win Ψ h
  have hxObs : ContinuousOn (fun s ↦ X s 0) (Icc 0 (τ + T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      fun s hs ↦ (hX s hs).continuousWithinAt
  have hObs_bd : ∀ t ∈ Icc 0 (τ + T), |X t 0| ≤ K :=
    fun t ht ↦ (coord_abs_le_norm (X t) 0).trans (hX_bd t ht)
  have hΨ_c1 := (contDiffOn_obsMismatchPath (μ := μ) hτ hT hxObs hObs_bd xTilde₀).1
  have hseg_adm : ∀ s : Icc (0 : ℝ) 1, θStar + (s : ℝ) • h ∈ nudgedAdmissibleOpen K μ :=
    fun s ↦ hU (hU_conv.add_smul_sub_mem hθStar hθ s.2)
  have hfderiv_cont : ContinuousOn (fderiv ℝ Ψ) (nudgedAdmissibleOpen K μ) :=
    hΨ_c1.continuousOn_fderiv_of_isOpen (isOpen_nudgedAdmissibleOpen K μ) le_rfl
  let Γ : C(Icc (0 : ℝ) 1, C(Icc τ (τ + T), ℝ)) :=
    ⟨fun s ↦ (fderiv ℝ Ψ (θStar + (s : ℝ) • h) - fderiv ℝ Ψ θStar) h,
      (ContinuousLinearMap.apply ℝ (C(Icc τ (τ + T), ℝ)) h).continuous.comp <|
        (hfderiv_cont.comp_continuous
          (continuous_const.add (continuous_subtype_val.smul continuous_const)) hseg_adm).sub
          continuous_const⟩
  let R : ℝ → ℝ := fun t ↦
    ∫ s in (0 : ℝ)..1, extendWindow τ T hT.le (Γ (projIcc 0 1 zero_le_one s)) t
  have hftc_pt : ∀ t ∈ Icc τ (τ + T),
      extendWindow τ T hT.le (fderiv ℝ Ψ θStar h) t =
        (extendWindow τ T hT.le (Ψ θ) t + -extendWindow τ T hT.le (Ψ θStar) t) + -R t := by
    intro t ht
    let p : Icc τ (τ + T) := ⟨t, ht⟩
    let ev : C(Icc τ (τ + T), ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ p
    have hd_seg : ∀ r ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Ψ (θStar + s • h) p)
          ((fderiv ℝ Ψ (θStar + r • h) h) p) r := fun r hr ↦ by
      rw [uIcc_of_le zero_le_one] at hr
      have hdΨ := (hΨ_c1.contDiffAt ((isOpen_nudgedAdmissibleOpen K μ).mem_nhds
        (hseg_adm ⟨r, hr⟩))).differentiableAt one_ne_zero
      have hd_line : HasDerivAt (fun s : ℝ ↦ θStar + s • h) h r := by
        simpa [one_smul] using ((hasDerivAt_id r).smul_const h).const_add θStar
      exact (ev.hasFDerivAt.comp (θStar + r • h) hdΨ.hasFDerivAt).comp_hasDerivAt r hd_line
    have hint_seg : IntervalIntegrable (fun r : ℝ ↦ (fderiv ℝ Ψ (θStar + r • h) h) p)
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      have hc : Continuous (fun s : Icc (0 : ℝ) 1 ↦ (Γ s) p + (fderiv ℝ Ψ θStar h) p) :=
        (ev.continuous.comp Γ.continuous).add continuous_const
      refine ContinuousOn.congr
        (hc.comp (continuous_projIcc (a := 0) (b := 1) (h := zero_le_one))).continuousOn
        fun r hr ↦ ?_
      simp [Γ, projIcc_of_mem zero_le_one hr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_seg hint_seg
    rw [one_smul, add_sub_cancel, zero_smul, add_zero] at hftc
    have hR_eq : R t = (∫ r in (0 : ℝ)..1, (fderiv ℝ Ψ (θStar + r • h) h) p) -
        (fderiv ℝ Ψ θStar h) p := by
      have hcongr : R t = ∫ r in (0 : ℝ)..1,
          ((fderiv ℝ Ψ (θStar + r • h) h) p - (fderiv ℝ Ψ θStar h) p) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le zero_le_one] at hr
          simp [Γ, extendWindow_of_mem hT.le _ ht, projIcc_of_mem zero_le_one hr, p]
      rw [hcongr, intervalIntegral.integral_sub hint_seg
        (continuousOn_const.intervalIntegrable (μ := volume)),
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [extendWindow_of_mem hT.le _ ht, extendWindow_of_mem hT.le _ ht,
      extendWindow_of_mem hT.le _ ht, hR_eq, hftc]
    change (fderiv ℝ Ψ θStar h) p = _; ring
  have hR_cont : Continuous R := by
    have hGt : Continuous (fun p : ℝ × ℝ ↦
        extendWindow τ T hT.le (Γ (projIcc 0 1 zero_le_one p.2)) p.1) := by
      simp_rw [extendWindow_def]
      exact continuous_eval.comp
        ((Γ.continuous.comp ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp
          continuous_snd)).prodMk
          ((continuous_projIcc (a := τ) (b := τ + T) (h := by linarith)).comp continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s ↦ extendWindow τ T hT.le (Γ (projIcc 0 1 zero_le_one s)) t) hGt 0 1
  have htri1 := l2WindowNorm_congr_Icc (τ := τ) hT.le hftc_pt
  have htri2 := l2WindowNorm_add_le (τ := τ) hT.le
    (f := fun t ↦ extendWindow τ T hT.le (Ψ θ) t + -extendWindow τ T hT.le (Ψ θStar) t)
    (g := fun t ↦ -R t)
    ((continuous_extendWindow hT.le (Ψ θ)).add
      (continuous_extendWindow hT.le (Ψ θStar)).neg).continuousOn hR_cont.neg.continuousOn
  have htri3 := l2WindowNorm_add_le (τ := τ) hT.le
    (f := extendWindow τ T hT.le (Ψ θ))
    (g := fun t ↦ -extendWindow τ T hT.le (Ψ θStar) t)
    (continuous_extendWindow hT.le (Ψ θ)).continuousOn
    (continuous_extendWindow hT.le (Ψ θStar)).neg.continuousOn
  rw [l2WindowNorm_neg] at htri2 htri3
  have hcost_sqrt : l2WindowNorm τ T (extendWindow τ T hT.le (Ψ θ)) =
      Real.sqrt (lorenzDelayedCost (fun t ↦ X t 0)
        (fun t ↦ nudgedLorenzFunc (fun s ↦ X s 0) τ T μ xTilde₀ θ t 0) τ T) := by
    rw [← Real.sqrt_sq (l2WindowNorm_nonneg _ _ _),
      l2WindowNorm_obsMismatchPath_sq_eq_delayedCost hτ hT.le hxObs_win xTilde₀ θ]
  have hmink := l2WindowNorm_integral_Icc_le hT Γ
  calc l2WindowNorm τ T (extendWindow τ T hT.le (fderiv ℝ Ψ θStar h))
      = l2WindowNorm τ T (fun t ↦ (extendWindow τ T hT.le (Ψ θ) t +
          -extendWindow τ T hT.le (Ψ θStar) t) + -R t) := htri1
    _ ≤ l2WindowNorm τ T (fun t ↦ extendWindow τ T hT.le (Ψ θ) t +
          -extendWindow τ T hT.le (Ψ θStar) t) + l2WindowNorm τ T R := htri2
    _ ≤ (l2WindowNorm τ T (extendWindow τ T hT.le (Ψ θ)) +
          l2WindowNorm τ T (extendWindow τ T hT.le (Ψ θStar))) + l2WindowNorm τ T R :=
        add_le_add htri3 le_rfl
    _ = Real.sqrt (lorenzDelayedCost (fun t ↦ X t 0)
          (fun t ↦ nudgedLorenzFunc (fun s ↦ X s 0) τ T μ xTilde₀ θ t 0) τ T) +
        l2WindowNorm τ T (extendWindow τ T hT.le (Ψ θStar)) + l2WindowNorm τ T R := by
        rw [hcost_sqrt]
    _ ≤ Real.sqrt (lorenzDelayedCost (fun t ↦ X t 0)
          (fun t ↦ nudgedLorenzFunc (fun s ↦ X s 0) τ T μ xTilde₀ θ t 0) τ T) +
        l2WindowNorm τ T (extendWindow τ T hT.le (Ψ θStar)) +
        ∫ s in (0 : ℝ)..1, l2WindowNorm τ T (extendWindow τ T hT.le
          ((fderiv ℝ Ψ (θStar + (projIcc 0 1 zero_le_one s : ℝ) • h) - fderiv ℝ Ψ θStar) h)) :=
        add_le_add le_rfl hmink

/-- Quantitative time-delayed parameter stability estimate: under coercivity of `Dℱ(θ*)` and local
`(α / 2)`-variation of `Dℱ` on a convex admissible neighborhood `U` of `θ*`, the full parameter
error `‖θ - θ*‖` is bounded by `(2 / α) C(θ)^{1/2}` plus an `O(e^{-γ τ})` initial-state
synchronization transient. -/
theorem norm_param_sub_le_of_obsMismatch_coercive {K μ τ T α : ℝ} {U : Set ℝ³} {θStar : ℝ³}
    {X : ℝ → ℝ³} (hτ : 0 ≤ τ) (hT : 0 < T) (hα : 0 < α)
    (hX : IsLorenzTrajectory θStar (Icc 0 (τ + T)) X)
    (hX_bd : ∀ t ∈ Icc 0 (τ + T), ‖X t‖ ≤ K)
    (hU : U ⊆ nudgedAdmissibleOpen K μ) (hU_conv : Convex ℝ U) (hθStar : θStar ∈ U)
    (xTilde₀ : ℝ³)
    (hcoerc : ∀ h : ℝ³,
      let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
          fun s hs ↦ (hX s hs).continuousWithinAt).mono (Icc_subset_Icc_left hτ)
      α * ‖h‖ ≤ l2WindowNorm τ T (extendWindow τ T hT.le
        (fderiv ℝ (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀) θStar h)))
    (hlip : ∀ η ∈ U, ∀ h : ℝ³,
      let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
          fun s hs ↦ (hX s hs).continuousWithinAt).mono (Icc_subset_Icc_left hτ)
      l2WindowNorm τ T (extendWindow τ T hT.le
        ((fderiv ℝ (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀) η -
          fderiv ℝ (obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀) θStar) h)) ≤
        (α / 2) * ‖h‖)
    {θ : ℝ³} (hθ : θ ∈ U) :
    let γ := lorenzSyncRate K θStar μ
    ‖θ - θStar‖ ≤
      (2 / α) * Real.sqrt (lorenzDelayedCost (fun t ↦ X t 0)
        (fun t ↦ nudgedLorenzFunc (fun s ↦ X s 0) τ T μ xTilde₀ θ t 0) τ T) +
      (2 / α) * Real.sqrt ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) *
        Real.exp (-γ * τ) * ‖X 0 - xTilde₀‖ := by
  intro γ
  let hxObs_win : ContinuousOn (fun s ↦ X s 0) (Icc τ (τ + T)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      fun s hs ↦ (hX s hs).continuousWithinAt).mono (Icc_subset_Icc_left hτ)
  let Ψ := obsMismatchPath (fun s ↦ X s 0) τ T μ hτ hT.le hxObs_win xTilde₀
  let h := θ - θStar
  have hlin := obsMismatch_linearization_ineq hτ hT hX hX_bd hU hU_conv hθStar hθ xTilde₀
  have hlow : α * ‖h‖ ≤ l2WindowNorm τ T (extendWindow τ T hT.le (fderiv ℝ Ψ θStar h)) := hcoerc h
  have htrue := l2WindowNorm_obsMismatchPath_trueParam_le hτ hT (hU hθStar) hX hX_bd xTilde₀
  have hint_lip : ∫ s in (0 : ℝ)..1, l2WindowNorm τ T (extendWindow τ T hT.le
      ((fderiv ℝ Ψ (θStar + (projIcc 0 1 zero_le_one s : ℝ) • h) - fderiv ℝ Ψ θStar) h)) ≤
      (α / 2) * ‖h‖ := by
    have hΨ_c1 := (contDiffOn_obsMismatchPath (μ := μ) hτ hT
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
        fun s hs ↦ (hX s hs).continuousWithinAt)
      (fun t ht ↦ (coord_abs_le_norm (X t) 0).trans (hX_bd t ht)) xTilde₀).1
    have hfderiv_cont : ContinuousOn (fderiv ℝ Ψ) (nudgedAdmissibleOpen K μ) :=
      hΨ_c1.continuousOn_fderiv_of_isOpen (isOpen_nudgedAdmissibleOpen K μ) le_rfl
    have hcont_int := continuous_l2WindowNorm_extendWindow_comp hT.le
      (((ContinuousLinearMap.apply ℝ (C(Icc τ (τ + T), ℝ)) h).continuous.comp
        ((hfderiv_cont.comp_continuous
          (continuous_const.add (continuous_subtype_val.smul continuous_const))
          fun s : Icc (0 : ℝ) 1 ↦ hU (hU_conv.add_smul_sub_mem hθStar hθ s.2)).sub
            (continuous_const (y := fderiv ℝ Ψ θStar)))).comp
              (continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)))
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (hcont_int.intervalIntegrable _ _)
      (continuousOn_const.intervalIntegrable (μ := volume)) fun s _ ↦
        hlip _ (hU_conv.add_smul_sub_mem hθStar hθ (projIcc 0 1 zero_le_one s).2) h
    simpa using hm
  have half_ineq : (α / 2) * ‖h‖ ≤
      Real.sqrt (lorenzDelayedCost (fun t ↦ X t 0)
        (fun t ↦ nudgedLorenzFunc (fun s ↦ X s 0) τ T μ xTilde₀ θ t 0) τ T) +
      Real.sqrt ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) *
        Real.exp (-γ * τ) * ‖X 0 - xTilde₀‖ := by
    dsimp only [Ψ, h, hxObs_win, γ] at hlin hlow htrue hint_lip ⊢; linarith
  have hmul := mul_le_mul_of_nonneg_left half_ineq (by positivity : 0 ≤ 2 / α)
  have hcancel : (2 / α) * ((α / 2) * ‖h‖) = ‖θ - θStar‖ := by
    dsimp only [h]; field_simp [hα.ne']
  linarith [show (2 / α) * (Real.sqrt (lorenzDelayedCost (fun t ↦ X t 0)
      (fun t ↦ nudgedLorenzFunc (fun s ↦ X s 0) τ T μ xTilde₀ θ t 0) τ T) +
      Real.sqrt ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) *
        Real.exp (-γ * τ) * ‖X 0 - xTilde₀‖) =
      (2 / α) * Real.sqrt (lorenzDelayedCost (fun t ↦ X t 0)
        (fun t ↦ nudgedLorenzFunc (fun s ↦ X s 0) τ T μ xTilde₀ θ t 0) τ T) +
      (2 / α) * Real.sqrt ((1 - Real.exp (-2 * γ * T)) / (2 * γ * T)) *
        Real.exp (-γ * τ) * ‖X 0 - xTilde₀‖ by ring]

end Papers.arxiv_2606_29291
