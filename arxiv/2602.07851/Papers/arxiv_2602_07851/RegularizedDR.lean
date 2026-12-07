module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851v2,
   https://arxiv.org/abs/2602.07851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Geometry.Euclidean.MedialAxis

import Papers.arxiv_2602_07851.ProximalOperators
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Regularized Douglas–Rachford Shadow-Difference Convergence

General Hilbert-space convergence engine for the regularized Douglas–Rachford iteration
$u^{k+1} = u^k + 2\lambda (P_{\mathcal{A}}(2 P_{\mathcal{B}}(\gamma u^k) - u^k) -
P_{\mathcal{B}}(\gamma u^k))$ (Algorithm 1, lines 762 and 833–849) of
Burachik--Caldwell--Kaya--Moursi (*Best Approximation Optimal Control for Infeasible Double
Integrator and Douglas--Rachford Algorithm*, `arXiv:2602.07851v2`):

1. `regDRShadowDiff`, `regDRStep`, `regDRReflectedOp`, and `regDRStep_eq_convexCombo`.
2. Firm nonexpansiveness of `u ↦ P_B(γ • u)` (`isFirmlyNonexpansive_nearestPointProj_smul`) and
   `1`-Lipschitz nonexpansiveness of `regDRReflectedOp` and `regDRStep`.
3. `tendsto_regularizedDR_shadow_sub`: strong convergence of the shadow differences
   `regDRShadowDiff A B γ ((regDRStep A B γ lam)^[k] u₀) → v_star` and step increments
   `u^{k+1} - u^k → (2 * lam) • v_star` from arbitrary initial points `u₀`, without requiring
   nonemptiness of the primal attainment set `drPrimalSet`.

## Main declarations

* `Papers.arxiv_2602_07851.regDRShadowDiff`, `Papers.arxiv_2602_07851.regDRStep`,
  `Papers.arxiv_2602_07851.regDRReflectedOp`,
  `Papers.arxiv_2602_07851.regDRStep_eq_convexCombo`
* `Papers.arxiv_2602_07851.isFirmlyNonexpansive_nearestPointProj_smul`,
  `Papers.arxiv_2602_07851.lipschitzWith_one_regDRReflectedOp`,
  `Papers.arxiv_2602_07851.lipschitzWith_one_regDRStep`
* `Papers.arxiv_2602_07851.tendsto_regularizedDR_shadow_sub`

## Source correspondence

* `infeasible_DI.tex`, Section 4 (lines 762, 833–849):
  Algorithm 1 update step and shadow-difference convergence.
-/

public section

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2602_07851

/-! ### Regularized DR Shadow-Difference Convergence -/

section RegularizedDRShadowDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Shadow difference `P_A(2 • P_B(γ • u) - u) - P_B(γ • u)` for regularized Douglas–Rachford
splitting in Algorithm 1. -/
noncomputable def regDRShadowDiff (A_set B_set : Set X) (γ : ℝ) (u : X) : X :=
  Metric.nearestPointProj A_set ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) -
    Metric.nearestPointProj B_set (γ • u)

/-- Definitional unfolding of `regDRShadowDiff`. -/
theorem regDRShadowDiff_def (A_set B_set : Set X) (γ : ℝ) (u : X) :
    regDRShadowDiff A_set B_set γ u =
      Metric.nearestPointProj A_set ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) -
        Metric.nearestPointProj B_set (γ • u) := by
  unfold regDRShadowDiff; rfl

/-- Pointwise evaluation formula for `regDRShadowDiff`. -/
@[simp, grind =] theorem regDRShadowDiff_apply (A_set B_set : Set X) (γ : ℝ) (u : X) :
    regDRShadowDiff A_set B_set γ u =
      Metric.nearestPointProj A_set ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) -
        Metric.nearestPointProj B_set (γ • u) := by
  unfold regDRShadowDiff; rfl

/-- Single update step `u + (2 * lam) • regDRShadowDiff A_set B_set γ u` of regularized
Douglas–Rachford splitting. -/
noncomputable def regDRStep (A_set B_set : Set X) (γ lam : ℝ) (u : X) : X :=
  u + (2 * lam) • regDRShadowDiff A_set B_set γ u

/-- Definitional unfolding of `regDRStep`. -/
theorem regDRStep_def (A_set B_set : Set X) (γ lam : ℝ) (u : X) :
    regDRStep A_set B_set γ lam u = u + (2 * lam) • regDRShadowDiff A_set B_set γ u := by
  unfold regDRStep; rfl

/-- Pointwise evaluation formula for `regDRStep`. -/
@[simp, grind =] theorem regDRStep_apply (A_set B_set : Set X) (γ lam : ℝ) (u : X) :
    regDRStep A_set B_set γ lam u = u + (2 * lam) • regDRShadowDiff A_set B_set γ u := by
  unfold regDRStep; rfl

/-- The underlying reflected composition operator `R_A ∘ R_{B, γ}` whose convex combination with
`id` gives `regDRStep`. -/
noncomputable def regDRReflectedOp (A_set B_set : Set X) (γ : ℝ) (u : X) : X :=
  (2 : ℝ) • Metric.nearestPointProj A_set ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) -
    ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u)

/-- Definitional unfolding of `regDRReflectedOp`. -/
theorem regDRReflectedOp_def (A_set B_set : Set X) (γ : ℝ) (u : X) :
    regDRReflectedOp A_set B_set γ u =
      (2 : ℝ) • Metric.nearestPointProj A_set
          ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) -
        ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) := by
  unfold regDRReflectedOp; rfl

/-- Pointwise evaluation formula for `regDRReflectedOp`. -/
@[simp, grind =] theorem regDRReflectedOp_apply (A_set B_set : Set X) (γ : ℝ) (u : X) :
    regDRReflectedOp A_set B_set γ u =
      (2 : ℝ) • Metric.nearestPointProj A_set
          ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) -
        ((2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) := by
  unfold regDRReflectedOp; rfl

/-- Convex-combination representation `regDRStep = (1 - lam) • id + lam • regDRReflectedOp`. -/
theorem regDRStep_eq_convexCombo (A_set B_set : Set X) (γ lam : ℝ) (u : X) :
    regDRStep A_set B_set γ lam u = (1 - lam) • u + lam • regDRReflectedOp A_set B_set γ u := by
  rw [regDRStep_apply, regDRShadowDiff_apply, regDRReflectedOp_apply]; module

private lemma regDRReflectedOp_sub_self (A_set B_set : Set X) (γ : ℝ) (u : X) :
    regDRReflectedOp A_set B_set γ u - u = (2 : ℝ) • regDRShadowDiff A_set B_set γ u := by
  rw [regDRReflectedOp_apply, regDRShadowDiff_apply]; module

end RegularizedDRShadowDefs

section RegularizedDRShadowConvergence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- For nonempty closed convex `B_set` and `γ ∈ (0, 1]`, `u ↦ Metric.nearestPointProj B_set (γ • u)`
is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_nearestPointProj_smul {B_set : Set X}
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    IsFirmlyNonexpansive (fun u : X ↦ Metric.nearestPointProj B_set (γ • u)) := by
  rcases eq_or_lt_of_le hγ.2 with rfl | hγ_lt
  · have hres : (fun u : X ↦ Metric.nearestPointProj B_set ((1 : ℝ) • u)) =
        MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone B_set) 1 := by
      funext u
      rw [one_smul, MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj
        hB_ne hB_closed hB_conv zero_lt_one u]
    rw [hres]
    exact (MonotoneOperator.isMaximalMonotone_convexNormalCone hB_ne hB_closed
      hB_conv).isFirmlyNonexpansive_resolvent zero_lt_one
  · have hτ_pos : 0 < (1 - γ) / γ := div_pos (sub_pos.mpr hγ_lt) hγ.1
    let τ : ℝ≥0 := ⟨(1 - γ) / γ, hτ_pos.le⟩
    have hγ_eq : γ = 1 / ((τ : ℝ) + 1) := by
      change γ = 1 / ((1 - γ) / γ + 1); field_simp [hγ.1.ne']; ring
    rw [show (fun u : X ↦ Metric.nearestPointProj B_set (γ • u)) =
        proximalOp (fun x ↦ ((τ : ℝ) : EReal) * halfSqIndicatorEReal B_set x) 1 from
      funext fun u ↦ (proximalOp_coe_mul_halfSqIndicatorEReal_one
        hB_ne hB_closed hB_conv hτ_pos hγ_eq u).symm]
    exact isFirmlyNonexpansive_proximalOp
      (isProperPotential_coe_mul_of_pos (isProperPotential_halfSqIndicatorEReal hB_ne) hτ_pos)
      ((TauCeti.convex_epigraph_coe_mul_iff hτ_pos (halfSqIndicatorEReal B_set)).mpr
        (convex_epigraph_halfSqIndicatorEReal hB_conv))
      (lowerSemicontinuous_coe_mul_of_pos (lowerSemicontinuous_halfSqIndicatorEReal hB_closed)
        hτ_pos)
      zero_lt_one

/-- `regDRReflectedOp A_set B_set γ` is nonexpansive (`1`-Lipschitz) for nonempty closed convex
`A_set, B_set` and `γ ∈ (0, 1]`. -/
theorem lipschitzWith_one_regDRReflectedOp {A_set B_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    LipschitzWith 1 (regDRReflectedOp A_set B_set γ) := by
  have hRA := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp <| by
    simpa only [one_smul] using
      isFirmlyNonexpansive_nearestPointProj_smul hA_ne hA_closed hA_conv ⟨zero_lt_one, le_rfl⟩
  have hRB := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
    (isFirmlyNonexpansive_nearestPointProj_smul hB_ne hB_closed hB_conv hγ)
  rw [show regDRReflectedOp A_set B_set γ =
      (fun x ↦ (2 : ℝ) • Metric.nearestPointProj A_set x - x) ∘
        (fun u ↦ (2 : ℝ) • Metric.nearestPointProj B_set (γ • u) - u) from
      funext (regDRReflectedOp_def A_set B_set γ)]
  simpa only [mul_one] using (hRA.comp hRB : LipschitzWith (1 * 1) _)

/-- `regDRStep A_set B_set γ lam` is nonexpansive (`1`-Lipschitz) for `γ ∈ (0, 1]` and
`lam ∈ (0, 1)`. -/
theorem lipschitzWith_one_regDRStep {A_set B_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {γ lam : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    LipschitzWith 1 (regDRStep A_set B_set γ lam) := by
  have hN := lipschitzWith_one_regDRReflectedOp hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv hγ
  rw [show regDRStep A_set B_set γ lam =
      fun u ↦ (1 - lam) • u + lam • regDRReflectedOp A_set B_set γ u from
      funext (regDRStep_eq_convexCombo A_set B_set γ lam)]
  exact lipschitzWith_one_convexCombo hN hlam.1.le hlam.2.le

private lemma regDRShadowDiff_mem_sub {A_set B_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    (γ : ℝ) (u : X) : regDRShadowDiff A_set B_set γ u ∈ A_set - B_set :=
  Set.sub_mem_sub
    (Metric.nearestPointProj_mem_of_mem_unpSet
      ((Metric.unpSet_eq_univ_of_isClosed_convex hA_ne hA_closed hA_conv) ▸ Set.mem_univ _))
    (Metric.nearestPointProj_mem_of_mem_unpSet
      ((Metric.unpSet_eq_univ_of_isClosed_convex hB_ne hB_closed hB_conv) ▸ Set.mem_univ _))

private lemma antitone_norm_regDRShadowDiff_iterate {A_set B_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {γ lam : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (u₀ : X) :
    Antitone (fun k : ℕ ↦
      ‖regDRShadowDiff A_set B_set γ ((regDRStep A_set B_set γ lam)^[k] u₀)‖) := by
  have hT_lip := lipschitzWith_one_regDRStep hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv hγ hlam
  refine antitone_nat_of_succ_le fun k ↦ ?_
  set uk : X := (regDRStep A_set B_set γ lam)^[k] u₀
  have hstep_le : ‖regDRStep A_set B_set γ lam (regDRStep A_set B_set γ lam uk) -
      regDRStep A_set B_set γ lam uk‖ ≤ ‖regDRStep A_set B_set γ lam uk - uk‖ := by
    simpa [dist_eq_norm] using hT_lip.dist_le_mul (regDRStep A_set B_set γ lam uk) uk
  have hdiff (z : X) : ‖regDRStep A_set B_set γ lam z - z‖ =
      (2 * lam) * ‖regDRShadowDiff A_set B_set γ z‖ := by
    rw [regDRStep_apply, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith [hlam.1] : 0 ≤ 2 * lam)]
  rw [show (k + 1 : ℕ) = Nat.succ k from rfl, Function.iterate_succ_apply']
  rw [hdiff (regDRStep A_set B_set γ lam uk), hdiff uk] at hstep_le
  exact le_of_mul_le_mul_left hstep_le (by linarith [hlam.1] : 0 < 2 * lam)

private lemma tendsto_regDRShadowDiff_sub_of_orbits {A_set B_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {γ lam : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (u₀ y₀ : X) :
    Tendsto (fun k : ℕ ↦
      ‖regDRShadowDiff A_set B_set γ ((regDRStep A_set B_set γ lam)^[k] u₀) -
        regDRShadowDiff A_set B_set γ ((regDRStep A_set B_set γ lam)^[k] y₀)‖) atTop (𝓝 0) := by
  have hlam_pos : 0 < lam := hlam.1; have h1m : 0 < 1 - lam := sub_pos.mpr hlam.2
  set T : X → X := regDRStep A_set B_set γ lam; set N : X → X := regDRReflectedOp A_set B_set γ
  have hN_lip :=
    lipschitzWith_one_regDRReflectedOp hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv hγ
  let xk : ℕ → X := fun k ↦ T^[k] u₀; let yk : ℕ → X := fun k ↦ T^[k] y₀
  let e : ℕ → X := fun k ↦ regDRShadowDiff A_set B_set γ (xk k)
  let d : ℕ → X := fun k ↦ regDRShadowDiff A_set B_set γ (yk k)
  have hrec (k : ℕ) :
      ‖xk (k + 1) - yk (k + 1)‖ ^ 2 + 4 * lam * (1 - lam) * ‖e k - d k‖ ^ 2 ≤
        ‖xk k - yk k‖ ^ 2 := by
    have hcomb : xk (k + 1) - yk (k + 1) =
        (1 - lam) • (xk k - yk k) + lam • (N (xk k) - N (yk k)) := by
      dsimp only [xk, yk]
      rw [show (k + 1 : ℕ) = Nat.succ k from rfl, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      dsimp only [T]; rw [regDRStep_eq_convexCombo, regDRStep_eq_convexCombo]; module
    have hdiff_ed : (xk k - yk k) - (N (xk k) - N (yk k)) = -((2 : ℝ) • (e k - d k)) := by
      have hxN := regDRReflectedOp_sub_self A_set B_set γ (xk k)
      have hyN := regDRReflectedOp_sub_self A_set B_set γ (yk k)
      dsimp only [N, e, d, xk, yk] at hxN hyN ⊢; rw [smul_sub, ← hxN, ← hyN]; abel
    have hN_sq : ‖N (xk k) - N (yk k)‖ ^ 2 ≤ ‖xk k - yk k‖ ^ 2 := by
      have hd_lip : ‖N (xk k) - N (yk k)‖ ≤ ‖xk k - yk k‖ := by
        simpa only [← dist_eq_norm, NNReal.coe_one, one_mul] using
          hN_lip.dist_le_mul (xk k) (yk k)
      exact pow_le_pow_left₀ (norm_nonneg _) hd_lip 2
    rw [hcomb, norm_one_sub_smul_add_smul_sq, hdiff_ed, norm_neg, norm_smul, Real.norm_ofNat,
      mul_pow]
    linarith [mul_le_mul_of_nonneg_left hN_sq hlam_pos.le]
  have hqf := quasi_fejer_additive
    (u := fun k ↦ ‖xk k - yk k‖ ^ 2) (b := fun k ↦ 4 * lam * (1 - lam) * ‖e k - d k‖ ^ 2)
    (ε := fun _ ↦ 0) (fun _ ↦ sq_nonneg _)
    (fun k ↦ mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam_pos.le) h1m.le) (sq_nonneg _))
    (fun _ ↦ le_rfl) (fun k ↦ by linarith [hrec k]) summable_zero
  have hcoeff_pos : 0 < 4 * lam * (1 - lam) := mul_pos (mul_pos (by norm_num) hlam_pos) h1m
  have hsq_lim : Tendsto (fun k ↦ ‖e k - d k‖ ^ 2) atTop (𝓝 0) := by
    have hm := hqf.2.1.const_mul (4 * lam * (1 - lam))⁻¹; rw [mul_zero] at hm
    exact hm.congr fun k ↦ by field_simp [hcoeff_pos.ne']
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim

/-- Convergence of regularized Douglas–Rachford shadow differences and step increments for arbitrary
starting points `u₀ : X` toward the minimal-norm closure displacement `v_star`, without requiring
nonemptiness of the primal gap-attainment set. -/
theorem tendsto_regularizedDR_shadow_sub {A_set B_set : Set X}
    (hA_ne : A_set.Nonempty) (hA_closed : IsClosed A_set) (hA_conv : Convex ℝ A_set)
    (hB_ne : B_set.Nonempty) (hB_closed : IsClosed B_set) (hB_conv : Convex ℝ B_set)
    {γ lam : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {v_star : X} (hv_mem : v_star ∈ closure (A_set - B_set))
    (hv_min : ∀ w ∈ A_set - B_set, ‖v_star‖ ≤ ‖w‖)
    (hv_approx : ∀ ε > 0, ∃ y : X, ‖regDRShadowDiff A_set B_set γ y - v_star‖ < ε) (u₀ : X) :
    Tendsto (fun k : ℕ ↦ regDRShadowDiff A_set B_set γ ((regDRStep A_set B_set γ lam)^[k] u₀))
      atTop (𝓝 v_star) ∧
    Tendsto (fun k : ℕ ↦ (regDRStep A_set B_set γ lam)^[k + 1] u₀ -
      (regDRStep A_set B_set γ lam)^[k] u₀) atTop (𝓝 ((2 * lam) • v_star)) := by
  set T : X → X := regDRStep A_set B_set γ lam
  let e : ℕ → X := fun k ↦ regDRShadowDiff A_set B_set γ (T^[k] u₀)
  have he_anti :=
    antitone_norm_regDRShadowDiff_iterate hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv hγ hlam u₀
  have he_bdd : BddBelow (Set.range (fun k ↦ ‖e k‖)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  set L : ℝ := ⨅ k : ℕ, ‖e k‖
  have he_lim : Tendsto (fun k ↦ ‖e k‖) atTop (𝓝 L) := tendsto_atTop_ciInf he_anti he_bdd
  have hL_ge : ‖v_star‖ ≤ L := le_ciInf fun k ↦
    hv_min _ (regDRShadowDiff_mem_sub hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv γ (T^[k] u₀))
  have hL_le : L ≤ ‖v_star‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y₀, hy₀⟩ := hv_approx (ε / 2) (half_pos hε)
    let d : ℕ → X := fun k ↦ regDRShadowDiff A_set B_set γ (T^[k] y₀)
    have hd_anti := antitone_norm_regDRShadowDiff_iterate
      hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv hγ hlam y₀
    have hed_lim := tendsto_regDRShadowDiff_sub_of_orbits
      hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv hγ hlam u₀ y₀
    obtain ⟨k, hk⟩ := (hed_lim.eventually (gt_mem_nhds (half_pos hε))).exists
    have hdk_le : ‖d k‖ ≤ ‖d 0‖ := hd_anti (Nat.zero_le k)
    have hd0_le : ‖d 0‖ ≤ ‖v_star‖ + ε / 2 := by
      have htri : ‖d 0‖ ≤ ‖d 0 - v_star‖ + ‖v_star‖ := norm_le_norm_sub_add _ _
      have hd0_eq : d 0 = regDRShadowDiff A_set B_set γ y₀ := rfl
      rw [← hd0_eq] at hy₀; linarith
    have hek_le : ‖e k‖ ≤ ‖d k‖ + ‖e k - d k‖ := norm_le_norm_add_norm_sub' _ _
    exact (ciInf_le he_bdd k).trans (by linarith)
  rw [le_antisymm hL_le hL_ge] at he_lim
  have hcl_conv : Convex ℝ (closure (A_set - B_set)) := (hA_conv.sub hB_conv).closure
  have hv_closure_min : ∀ w ∈ closure (A_set - B_set), ‖v_star‖ ≤ ‖w‖ := fun w hw ↦ by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hw
    exact ge_of_tendsto ((continuous_norm.tendsto w).comp hu_lim)
      (Eventually.of_forall fun n ↦ hv_min (u n) (hu_mem n))
  have hsq_bound (k : ℕ) : ‖e k - v_star‖ ^ 2 ≤ 2 * (‖e k‖ ^ 2 - ‖v_star‖ ^ 2) := by
    have hek_mem : e k ∈ closure (A_set - B_set) :=
      subset_closure (regDRShadowDiff_mem_sub hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv γ _)
    have hmid_mem := hcl_conv hv_mem hek_mem (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmin_mid := pow_le_pow_left₀ (norm_nonneg v_star) (hv_closure_min _ hmid_mem) 2
    rw [norm_one_sub_smul_add_smul_sq, norm_sub_rev v_star (e k)] at hmin_mid; linarith
  have hrhs_lim : Tendsto (fun k ↦ 2 * (‖e k‖ ^ 2 - ‖v_star‖ ^ 2)) atTop (𝓝 0) := by
    have h0 := ((he_lim.pow 2).sub (tendsto_const_nhds (x := ‖v_star‖ ^ 2))).const_mul 2
    simpa only [sub_self, mul_zero] using h0
  have he_sq_lim : Tendsto (fun k ↦ ‖e k - v_star‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hsq_bound hrhs_lim
  have he_vec_lim : Tendsto e atTop (𝓝 v_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp he_sq_lim
  refine ⟨he_vec_lim, (he_vec_lim.const_smul (2 * lam)).congr fun k ↦ ?_⟩
  rw [show (k + 1 : ℕ) = Nat.succ k from rfl, Function.iterate_succ_apply']
  dsimp only [T, e]; rw [regDRStep_apply, add_sub_cancel_left]

end RegularizedDRShadowConvergence

end Papers.arxiv_2602_07851
