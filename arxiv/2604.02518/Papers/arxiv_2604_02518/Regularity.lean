module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2604_02518.ComparisonPrinciple
public import Papers.arxiv_2604_02518.LinearODEBVP

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Morse.OneDimensional

/-!
# Interior $C^2$ Regularity and Classical Solutions of the Boundary Value Problem

Regularity upgrade from viscosity solutions to classical $C^2((0, \infty))$ solutions
(`\label{sec:regularity}`, Theorem 5 `\label{thm:smoothness}`) and classical boundary value problem
consistency and uniqueness (Theorem 6):
1. Uniform continuity on $[0, \infty)$ of any continuous function admitting a finite limit at
   infinity, and uniform continuity of the shifted jump integral
   $f(u) = -\lambda \int_0^\infty w(u + y)\,\mathrm{d}F(y)$ (Step 2 of Theorem 5).
2. Local viscosity comparison principle on compact intervals $[u_1, u_2] \subset (0, \infty)$ for
   the linearized elliptic equation
   $\frac{\sigma^2 u^2}{2} v''(u) + (a u - c) v'(u) - \lambda v(u) = f(u)$, together with closed
   semijet bridges for non-local viscosity solutions and classical $C^2$ solutions (Step 3 of
   Theorem 5).
3. Upgrade of any right-continuous-at-zero viscosity BVP solution to $C^2((0, \infty))$ and to a
   pointwise classical BVP solution, plus uniqueness among classical BVP solutions.

## Main declarations

* `Papers.«arxiv-2604.02518».IsClassicalBVPSolution`,
  `Papers.«arxiv-2604.02518».isClassicalBVPSolution_def`: classical BVP solutions in
  $C^2((0, \infty)) \cap C_b([0, \infty))$ satisfying $\mathcal{L}w = 0$ pointwise on $(0, \infty)$
  and the boundary conditions $w(0) = 0$, $\lim_{u \to \infty} w(u) = 1$.
* `Papers.«arxiv-2604.02518».uniformContinuousOn_Ici_of_tendsto_atTop`,
  `Papers.«arxiv-2604.02518».uniformContinuousOn_jumpIntegral`: Step 2 of Theorem 5.
* `Papers.«arxiv-2604.02518».local_ode_viscosity_comparison`: local viscosity comparison on
  $[u_1, u_2] \subset (0, \infty)$ via Crandall–Ishii quadratic doubling.
* `Papers.«arxiv-2604.02518».closedUpperSemijet_localODE_of_viscositySubsolution`,
  `Papers.«arxiv-2604.02518».closedLowerSemijet_localODE_of_viscositySupersolution`,
  `Papers.«arxiv-2604.02518».closedUpperSemijet_localODE_of_classical`,
  `Papers.«arxiv-2604.02518».closedLowerSemijet_localODE_of_classical`: local ODE closed-semijet
  bridges for non-local viscosity solutions and classical $C^2$ solutions.
* `Papers.«arxiv-2604.02518».contDiffOn_two_of_isViscositySolution_bounded`,
  `Papers.«arxiv-2604.02518».contDiffOn_two_of_isViscosityBVPSolution`: Theorem 5
  (`\label{thm:smoothness}`) for bounded (`B([0, ∞))`) and `[0, 1]`-valued viscosity BVP solutions
  right-continuous at $0$.
* `Papers.«arxiv-2604.02518».isClassicalBVPSolution_of_isViscositySolution_bounded`,
  `Papers.«arxiv-2604.02518».isClassicalBVPSolution_of_isViscosityBVPSolution`,
  `Papers.«arxiv-2604.02518».isViscositySolution_of_isClassicalBVPSolution`,
  `Papers.«arxiv-2604.02518».unique_isClassicalBVPSolution`: classical BVP upgrade, consistency,
  and uniqueness (Theorem 6).

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:regularity}`):
  - `\label{eq:linearized_ode}` and Step 2 of `\label{thm:smoothness}`:
    `uniformContinuousOn_Ici_of_tendsto_atTop`, `uniformContinuousOn_jumpIntegral`.
  - Step 3 of `\label{thm:smoothness}`: `local_ode_viscosity_comparison`,
    `contDiffOn_two_of_isViscositySolution_bounded`, `contDiffOn_two_of_isViscosityBVPSolution`.
  - Theorem 6: `IsClassicalBVPSolution`, `isClassicalBVPSolution_of_isViscositySolution_bounded`,
    `isClassicalBVPSolution_of_isViscosityBVPSolution`,
    `isViscositySolution_of_isClassicalBVPSolution`, `unique_isClassicalBVPSolution`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ENNReal NNReal Gradient

namespace Papers.arxiv_2604_02518

/-! ### Section 1: Classical Boundary Value Problem Definition -/

/-- Classical solution of the boundary value problem (`\label{sec:regularity}`): a
function `w ∈ C^2((0, ∞)) ∩ C_b([0, ∞))` satisfying `L w(u) = 0` pointwise for all `u > 0` together
with the boundary conditions `w(0) = 0` and `lim_{u → ∞} w(u) = 1`. -/
def IsClassicalBVPSolution (p : ModelParams) (w : ℝ → ℝ) : Prop :=
  IsTestFunction w ∧
    (∀ u : ℝ, 0 < u → ideOperator p w u = 0) ∧
    SatisfiesBoundaryConditions w

/-- Definitional unfolding of `IsClassicalBVPSolution`. -/
theorem isClassicalBVPSolution_def (p : ModelParams) (w : ℝ → ℝ) :
    IsClassicalBVPSolution p w =
      (IsTestFunction w ∧
        (∀ u : ℝ, 0 < u → ideOperator p w u = 0) ∧
        SatisfiesBoundaryConditions w) := by
  rw [IsClassicalBVPSolution]

/-! ### Section 2: Uniform Continuity on `[0, ∞)` and Continuity of the Jump Term -/

/-- Any function continuous on `[0, ∞)` that converges to a finite limit at `+∞` is uniformly
continuous on `[0, ∞)` (`\label{thm:smoothness}`). -/
theorem uniformContinuousOn_Ici_of_tendsto_atTop {w : ℝ → ℝ} {L : ℝ}
    (hw_cont : ContinuousOn w (Ici 0)) (hw_lim : Tendsto w atTop (𝓝 L)) :
    UniformContinuousOn w (Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hw_lim (ε / 2) (half_pos hε)
  let R : ℝ := max R₀ 0
  have htail : ∀ x : ℝ, R ≤ x → dist (w x) L < ε / 2 := fun x hx ↦
    hR₀ x ((le_max_left R₀ 0).trans hx)
  have huc_cpt : UniformContinuousOn w (Icc 0 (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hw_cont.mono fun x hx ↦ hx.1)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc_cpt ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁_pos one_pos, fun x hx y hy hxy ↦ ?_⟩
  rcases le_or_gt x R with hxR | hxR
  · have hlt : |x - y| < 1 := (Real.dist_eq x y ▸ hxy).trans_le (min_le_right _ _)
    exact hδ₁ x ⟨hx, hxR.trans (by linarith)⟩ y ⟨hy, by linarith [(abs_lt.mp hlt).1]⟩
      (hxy.trans_le (min_le_left _ _))
  · rcases le_or_gt y R with hyR | hyR
    · have hlt : |x - y| < 1 := (Real.dist_eq x y ▸ hxy).trans_le (min_le_right _ _)
      exact hδ₁ x ⟨hx, by linarith [(abs_lt.mp hlt).2]⟩ y ⟨hy, hyR.trans (by linarith)⟩
        (hxy.trans_le (min_le_left _ _))
    · calc dist (w x) (w y) ≤ dist (w x) L + dist L (w y) := dist_triangle _ _ _
        _ = dist (w x) L + dist (w y) L := by rw [dist_comm L]
        _ < ε / 2 + ε / 2 := add_lt_add (htail x hxR.le) (htail y hyR.le)
        _ = ε := add_halves ε

private lemma exists_bound_Ici_of_continuousOn_tendsto_atTop {w : ℝ → ℝ} {L : ℝ}
    (hw_cont : ContinuousOn w (Ici 0)) (hw_lim : Tendsto w atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |w x| ≤ M := by
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hw_lim 1 one_pos
  let R : ℝ := max R₀ 0
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw_cont.mono (Icc_subset_Ici_self : Icc 0 R ⊆ Ici 0))
  refine ⟨max M₁ (|L| + 1), fun x hx ↦ ?_⟩
  rcases le_or_gt x R with hxR | hxR
  · exact (hM₁ x ⟨hx, hxR⟩).trans (le_max_left _ _)
  · have hd := hR₀ x ((le_max_left R₀ 0).trans hxR.le)
    rw [Real.dist_eq] at hd
    exact (by linarith [abs_sub_abs_le_abs_sub (w x) L] : |w x| ≤ |L| + 1).trans (le_max_right _ _)

/-- If `w` is continuous on `[0, ∞)` and converges to a finite limit as `u → ∞`, then the
jump-integral right-hand side `u ↦ -λ ∫_{(0, ∞)} w(u + y) dF(y)` is uniformly continuous on
`[0, ∞)` (`\label{thm:smoothness}`). -/
theorem uniformContinuousOn_jumpIntegral (p : ModelParams) {w : ℝ → ℝ} {L : ℝ}
    (hw_cont : ContinuousOn w (Ici 0)) (hw_lim : Tendsto w atTop (𝓝 L)) :
    UniformContinuousOn
      (fun u : ℝ ↦ -p.lam * ∫ y in Ioi (0 : ℝ), w (u + y) ∂p.jumpMeasure) (Ici 0) := by
  have hw_uc := uniformContinuousOn_Ici_of_tendsto_atTop hw_cont hw_lim
  obtain ⟨M, hM⟩ := exists_bound_Ici_of_continuousOn_tendsto_atTop hw_cont hw_lim
  have hμ_fin : IsFiniteMeasure (p.jumpMeasure.restrict (Ioi (0 : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top p.jumpMeasure _⟩
  have hμ_real : (p.jumpMeasure.restrict (Ioi (0 : ℝ))).real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, jumpMeasure_Ioi_eq_one p]; simp
  have hw_int : ∀ u : ℝ, 0 ≤ u →
      IntegrableOn (fun y : ℝ ↦ w (u + y)) (Ioi (0 : ℝ)) p.jumpMeasure := fun u hu ↦
    integrableOn_Ioi_of_continuousOn_bdd p
      (hw_cont.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦
        mem_Ici.mpr (add_nonneg hu hy))
      fun y hy ↦ hM (u + y) (add_nonneg hu hy)
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  have hε_lam : 0 < ε / (2 * p.lam) := div_pos hε (mul_pos zero_lt_two p.lam_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hw_uc (ε / (2 * p.lam)) hε_lam
  refine ⟨δ, hδ_pos, fun u hu v hv huv ↦ ?_⟩
  have hdiff_eq : (-p.lam * ∫ y in Ioi (0 : ℝ), w (u + y) ∂p.jumpMeasure) -
      (-p.lam * ∫ y in Ioi (0 : ℝ), w (v + y) ∂p.jumpMeasure) =
      -p.lam * ∫ y in Ioi (0 : ℝ), (w (u + y) - w (v + y)) ∂p.jumpMeasure := by
    rw [integral_sub (hw_int u hu) (hw_int v hv)]; ring
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_neg, abs_of_pos p.lam_pos, ← Real.norm_eq_abs]
  have hint_le : ‖∫ y in Ioi (0 : ℝ), (w (u + y) - w (v + y)) ∂p.jumpMeasure‖ ≤
      ε / (2 * p.lam) := by
    calc ‖∫ y in Ioi (0 : ℝ), (w (u + y) - w (v + y)) ∂p.jumpMeasure‖
        ≤ ∫ y in Ioi (0 : ℝ), ‖w (u + y) - w (v + y)‖ ∂p.jumpMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ in Ioi (0 : ℝ), (ε / (2 * p.lam)) ∂p.jumpMeasure := by
          refine integral_mono_ae ((hw_int u hu).sub (hw_int v hv)).norm
            (integrableOn_const (hs := measure_ne_top p.jumpMeasure _)
              (hC := ENNReal.coe_ne_top)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hδ (u + y) (add_nonneg hu (le_of_lt hy)) (v + y) (add_nonneg hv (le_of_lt hy))
            (by simpa [Real.dist_eq] using huv)).le
      _ = ε / (2 * p.lam) := by simp [integral_const, hμ_real]
  calc p.lam * ‖∫ y in Ioi (0 : ℝ), (w (u + y) - w (v + y)) ∂p.jumpMeasure‖
      ≤ p.lam * (ε / (2 * p.lam)) := mul_le_mul_of_nonneg_left hint_le p.lam_pos.le
    _ = ε / 2 := by field_simp [p.lam_pos.ne']
    _ < ε := half_lt_self hε

/-! ### Section 3: Closed Semijet Bridges and Local Viscosity Comparison on `[u₁, u₂]` -/

private lemma nhdsWithin_eq_of_open_mem {s t : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (ht : IsOpen t) (hxs : x ∈ s) (hxt : x ∈ t) :
    𝓝[s] x = 𝓝[t] x := by
  rw [hs.nhdsWithin_eq hxs, ht.nhdsWithin_eq hxt]

private lemma mem_upperSemijet_congr_open {s t : Set ℝ} {w : ℝ → ℝ} {x q : ℝ} {X : ℝ →L[ℝ] ℝ}
    (hs : IsOpen s) (ht : IsOpen t) (hxs : x ∈ s) (hxt : x ∈ t) :
    (q, X) ∈ upperSemijet s w x ↔ (q, X) ∈ upperSemijet t w x := by
  simp only [mem_upperSemijet_iff, nhdsWithin_eq_of_open_mem hs ht hxs hxt]
  exact ⟨fun h ↦ ⟨hxt, h.2⟩, fun h ↦ ⟨hxs, h.2⟩⟩

private lemma closedUpperSemijet_subset_of_open_subset {s t : Set ℝ}
    (hs : IsOpen s) (ht : IsOpen t) (hst : s ⊆ t) (w : ℝ → ℝ) {x : ℝ} (hxs : x ∈ s) :
    closedUpperSemijet s w x ⊆ closedUpperSemijet t w x := by
  rintro ⟨q, X⟩ hq
  rw [mem_closedUpperSemijet_iff] at hq ⊢
  rcases hq with ⟨_, hsym, xs, ps, Xs, hmem, hxs_lim, hws_lim, hps_lim, hXs_lim⟩
  refine ⟨hst hxs, hsym, xs, ps, Xs, fun k ↦ ?_, hxs_lim, hws_lim, hps_lim, hXs_lim⟩
  have hxk : xs k ∈ s := (mem_upperSemijet_iff.mp (hmem k)).1
  exact (mem_upperSemijet_congr_open hs ht hxk (hst hxk)).mp (hmem k)

private lemma closedLowerSemijet_subset_of_open_subset {s t : Set ℝ}
    (hs : IsOpen s) (ht : IsOpen t) (hst : s ⊆ t) (w : ℝ → ℝ) {x : ℝ} (hxs : x ∈ s) :
    closedLowerSemijet s w x ⊆ closedLowerSemijet t w x := by
  rintro ⟨q, Y⟩ hq
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet] at hq ⊢
  exact closedUpperSemijet_subset_of_open_subset hs ht hst (-w) hxs hq

/-- Local closed upper semijet ODE inequality on `(u₁, u₂)` for any bounded upper semicontinuous
viscosity subsolution `w` on `[0, ∞)`. -/
theorem closedUpperSemijet_localODE_of_viscositySubsolution (p : ModelParams) {w : ℝ → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |w u| ≤ M)
    (hw_usc : UpperSemicontinuousOn w (Ici 0)) (hw_sub : IsViscositySubsolution p w)
    {u₁ u₂ x q : ℝ} {X : ℝ →L[ℝ] ℝ} (hu₁ : 0 < u₁) (hx : x ∈ Ioo u₁ u₂)
    (hq : (q, X) ∈ closedUpperSemijet (Ioo u₁ u₂) w x) :
    -p.lam * ∫ z in Ioi (0 : ℝ), w (x + z) ∂p.jumpMeasure ≤
      (p.σ ^ 2 / 2) * x ^ 2 * X 1 + (p.a * x - p.c) * q - p.lam * w x := by
  have hsub_set : Ioo u₁ u₂ ⊆ Ioo 0 (u₂ + 1) := fun y hy ↦
    ⟨lt_trans hu₁ hy.1, by linarith [hy.2]⟩
  have hq' : (q, X) ∈ closedUpperSemijet (Ioo 0 (u₂ + 1)) w x :=
    closedUpperSemijet_subset_of_open_subset isOpen_Ioo isOpen_Ioo hsub_set w hx hq
  have hineq := closedUpperSemijet_ide_ineq p hw_bdd hw_usc hw_sub (lt_trans hu₁ hx.1) hq'
  linarith

/-- Local closed lower semijet ODE inequality on `(u₁, u₂)` for any bounded lower semicontinuous
viscosity supersolution `w` on `[0, ∞)`. -/
theorem closedLowerSemijet_localODE_of_viscositySupersolution (p : ModelParams) {w : ℝ → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |w u| ≤ M)
    (hw_lsc : LowerSemicontinuousOn w (Ici 0)) (hw_sup : IsViscositySupersolution p w)
    {u₁ u₂ y q : ℝ} {Y : ℝ →L[ℝ] ℝ} (hu₁ : 0 < u₁) (hy : y ∈ Ioo u₁ u₂)
    (hq : (q, Y) ∈ closedLowerSemijet (Ioo u₁ u₂) w y) :
    (p.σ ^ 2 / 2) * y ^ 2 * Y 1 + (p.a * y - p.c) * q - p.lam * w y ≤
      -p.lam * ∫ z in Ioi (0 : ℝ), w (y + z) ∂p.jumpMeasure := by
  have hsub_set : Ioo u₁ u₂ ⊆ Ioo 0 (u₂ + 1) := fun z hz ↦
    ⟨lt_trans hu₁ hz.1, by linarith [hz.2]⟩
  have hq' : (q, Y) ∈ closedLowerSemijet (Ioo 0 (u₂ + 1)) w y :=
    closedLowerSemijet_subset_of_open_subset isOpen_Ioo isOpen_Ioo hsub_set w hy hq
  have hineq := closedLowerSemijet_ide_ineq p hw_bdd hw_lsc hw_sup (lt_trans hu₁ hy.1) hq'
  linarith

private lemma eq_deriv_and_deriv2_le_of_mem_upperSemijet_Ioo {v : ℝ → ℝ} {u₁ u₂ x q : ℝ}
    {X : ℝ →L[ℝ] ℝ} (hv : ContDiffOn ℝ 2 v (Ioo u₁ u₂))
    (hq : (q, X) ∈ upperSemijet (Ioo u₁ u₂) v x) :
    q = deriv v x ∧ deriv (deriv v) x ≤ X 1 := by
  have hx : x ∈ Ioo u₁ u₂ := (mem_upperSemijet_iff.mp hq).1
  have hv_at : ContDiffAt ℝ 2 v x := hv.contDiffAt (isOpen_Ioo.mem_nhds hx)
  obtain ⟨hp, hhess⟩ := eq_gradient_and_le_hessianOperator_of_mem_upperSemijet isOpen_Ioo hv_at hq
  have hgrad : ∇ v x = deriv v x := by
    have h1 : ⟪∇ v x, (1 : ℝ)⟫_ℝ = deriv v x := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
        (hv_at.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.fderiv]
      simp
    simpa [RCLike.inner_apply] using h1
  have h2 := hhess 1
  rw [TauCeti.hessianOperator_real, iteratedDeriv_succ, iteratedDeriv_one] at h2
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, mul_one, one_mul] at h2
  exact ⟨hp.trans hgrad, h2⟩

private lemma eq_deriv_and_deriv2_le_of_mem_closedUpperSemijet_Ioo {v : ℝ → ℝ} {u₁ u₂ x q : ℝ}
    {X : ℝ →L[ℝ] ℝ} (hv : ContDiffOn ℝ 2 v (Ioo u₁ u₂))
    (hq : (q, X) ∈ closedUpperSemijet (Ioo u₁ u₂) v x) :
    q = deriv v x ∧ deriv (deriv v) x ≤ X 1 := by
  rw [mem_closedUpperSemijet_iff] at hq
  rcases hq with ⟨hx, _, xs, ps, Xs, hmem, hxs, _, hps, hXs⟩
  have hord : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hord0 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  have hd1_cont : ContinuousOn (deriv v) (Ioo u₁ u₂) :=
    (hv.deriv_of_isOpen isOpen_Ioo hord).continuousOn
  have hd2_cont : ContinuousOn (deriv (deriv v)) (Ioo u₁ u₂) :=
    ((hv.deriv_of_isOpen isOpen_Ioo hord).deriv_of_isOpen isOpen_Ioo hord0).continuousOn
  have hxs_mem : ∀ k : ℕ, xs k ∈ Ioo u₁ u₂ := fun k ↦ (mem_upperSemijet_iff.mp (hmem k)).1
  have hstep : ∀ k : ℕ, ps k = deriv v (xs k) ∧ deriv (deriv v) (xs k) ≤ Xs k 1 := fun k ↦
    eq_deriv_and_deriv2_le_of_mem_upperSemijet_Ioo hv (hmem k)
  have hxs_within : Tendsto xs atTop (𝓝[Ioo u₁ u₂] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs (.of_forall hxs_mem)
  have hd1_lim : Tendsto (fun k ↦ deriv v (xs k)) atTop (𝓝 (deriv v x)) :=
    (hd1_cont x hx).tendsto.comp hxs_within
  have hd2_lim : Tendsto (fun k ↦ deriv (deriv v) (xs k)) atTop (𝓝 (deriv (deriv v) x)) :=
    (hd2_cont x hx).tendsto.comp hxs_within
  have hps_eq : ps = fun k ↦ deriv v (xs k) := funext fun k ↦ (hstep k).1
  have hXs1_lim : Tendsto (fun k ↦ Xs k 1) atTop (𝓝 (X 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto X).comp hXs
  exact ⟨tendsto_nhds_unique hps (hps_eq ▸ hd1_lim),
    le_of_tendsto_of_tendsto hd2_lim hXs1_lim (.of_forall fun k ↦ (hstep k).2)⟩

/-- Every classical `C²` solution `v` of the local linearized ODE on `(u₁, u₂)` satisfies the
closed upper semijet subsolution inequality on `(u₁, u₂)`. -/
theorem closedUpperSemijet_localODE_of_classical (p : ModelParams) {f v : ℝ → ℝ}
    {u₁ u₂ x q : ℝ} {X : ℝ →L[ℝ] ℝ} (hv : ContDiffOn ℝ 2 v (Ioo u₁ u₂))
    (hode : ∀ u ∈ Ioo u₁ u₂,
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v) u + (p.a * u - p.c) * deriv v u -
        p.lam * v u = f u)
    (hx : x ∈ Ioo u₁ u₂) (hq : (q, X) ∈ closedUpperSemijet (Ioo u₁ u₂) v x) :
    f x ≤ (p.σ ^ 2 / 2) * x ^ 2 * X 1 + (p.a * x - p.c) * q - p.lam * v x := by
  obtain ⟨rfl, hd2⟩ := eq_deriv_and_deriv2_le_of_mem_closedUpperSemijet_Ioo hv hq
  have hcoeff : 0 ≤ (p.σ ^ 2 / 2) * x ^ 2 := by positivity
  have hmul : (p.σ ^ 2 / 2) * x ^ 2 * deriv (deriv v) x ≤ (p.σ ^ 2 / 2) * x ^ 2 * X 1 :=
    mul_le_mul_of_nonneg_left hd2 hcoeff
  have heq := hode x hx
  linarith [show (p.σ ^ 2 * x ^ 2 / 2) * deriv (deriv v) x =
    (p.σ ^ 2 / 2) * x ^ 2 * deriv (deriv v) x by ring]

/-- Every classical `C²` solution `v` of the local linearized ODE on `(u₁, u₂)` satisfies the
closed lower semijet supersolution inequality on `(u₁, u₂)`. -/
theorem closedLowerSemijet_localODE_of_classical (p : ModelParams) {f v : ℝ → ℝ}
    {u₁ u₂ y q : ℝ} {Y : ℝ →L[ℝ] ℝ} (hv : ContDiffOn ℝ 2 v (Ioo u₁ u₂))
    (hode : ∀ u ∈ Ioo u₁ u₂,
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v) u + (p.a * u - p.c) * deriv v u -
        p.lam * v u = f u)
    (hy : y ∈ Ioo u₁ u₂) (hq : (q, Y) ∈ closedLowerSemijet (Ioo u₁ u₂) v y) :
    (p.σ ^ 2 / 2) * y ^ 2 * Y 1 + (p.a * y - p.c) * q - p.lam * v y ≤ f y := by
  have hq_neg : (-q, -Y) ∈ closedUpperSemijet (Ioo u₁ u₂) (fun x ↦ -v x) y :=
    mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hq
  obtain ⟨hq_eq, hd2⟩ := eq_deriv_and_deriv2_le_of_mem_closedUpperSemijet_Ioo hv.neg hq_neg
  have hd1_neg : deriv (fun x ↦ -v x) = fun u ↦ -deriv v u := funext fun _ ↦ deriv.neg
  have hd2_neg : deriv (deriv (fun x ↦ -v x)) y = -deriv (deriv v) y := by
    rw [hd1_neg]; exact deriv.neg
  rw [hd1_neg] at hq_eq
  rw [hd2_neg, neg_apply] at hd2
  have hq' : q = deriv v y := neg_inj.mp hq_eq
  have hd2' : Y 1 ≤ deriv (deriv v) y := neg_le_neg_iff.mp hd2
  have hmul : (p.σ ^ 2 / 2) * y ^ 2 * Y 1 ≤ (p.σ ^ 2 / 2) * y ^ 2 * deriv (deriv v) y :=
    mul_le_mul_of_nonneg_left hd2' (by positivity)
  rw [hq']
  linarith [hode y hy, show (p.σ ^ 2 * y ^ 2 / 2) * deriv (deriv v) y =
    (p.σ ^ 2 / 2) * y ^ 2 * deriv (deriv v) y by ring]

private lemma local_ode_ishii_step (p : ModelParams) {u₁ u₂ x y α : ℝ} {f u v : ℝ → ℝ}
    (hα : 0 < α) (hu_cont : ContinuousOn u (Ioo u₁ u₂)) (hv_cont : ContinuousOn v (Ioo u₁ u₂))
    (hx : x ∈ Ioo u₁ u₂) (hy : y ∈ Ioo u₁ u₂)
    (hmax : ∀ z ∈ Icc u₁ u₂ ×ˢ Icc u₁ u₂,
      u z.1 - v z.2 - (α / 2) * (z.1 - z.2) ^ 2 ≤ u x - v y - (α / 2) * (x - y) ^ 2)
    (hsub : ∀ x' ∈ Ioo u₁ u₂, ∀ (q : ℝ) (X : ℝ →L[ℝ] ℝ),
      (q, X) ∈ closedUpperSemijet (Ioo u₁ u₂) u x' →
      f x' ≤ (p.σ ^ 2 / 2) * x' ^ 2 * X 1 + (p.a * x' - p.c) * q - p.lam * u x')
    (hsup : ∀ y' ∈ Ioo u₁ u₂, ∀ (q : ℝ) (Y : ℝ →L[ℝ] ℝ),
      (q, Y) ∈ closedLowerSemijet (Ioo u₁ u₂) v y' →
      (p.σ ^ 2 / 2) * y' ^ 2 * Y 1 + (p.a * y' - p.c) * q - p.lam * v y' ≤ f y') :
    f x - f y ≤ (p.σ ^ 2 / 2) * (3 * α * (x - y) ^ 2) +
      p.a * (α * (x - y) ^ 2) - p.lam * (u x - v y) := by
  have hε_pos : 0 < 1 / α := one_div_pos.mpr hα
  have hq_eq : ∀ s t : ℝ, ‖s - t‖ ^ 2 / (2 * (1 / α)) = (α / 2) * (s - t) ^ 2 := fun s t ↦ by
    rw [Real.norm_eq_abs, sq_abs]; field_simp [hα.ne']
  have hloc_max : IsLocalMaxOn
      (fun z : ℝ × ℝ ↦ u z.1 - v z.2 - ‖z.1 - z.2‖ ^ 2 / (2 * (1 / α)))
      (Ioo u₁ u₂ ×ˢ Ioo u₁ u₂) (x, y) := by
    refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
    dsimp only; rw [hq_eq, hq_eq]
    exact hmax z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  obtain ⟨X, Y, hX, hY, hquad⟩ := crandall_ishii_quadratic_of_isLocalMaxOn
    (E := ℝ) isOpen_Ioo hu_cont hv_cont hε_pos hx hy hloc_max
  rw [show (1 / (1 / α)) • (x - y) = α * (x - y) by simp [smul_eq_mul]] at hX hY
  have h1 := hsub x hx (α * (x - y)) X hX
  have h2 := hsup y hy (α * (x - y)) Y hY
  have hmat := (hquad x y).2
  have hXx : ⟪X x, x⟫_ℝ = x ^ 2 * X 1 := by
    have hx_smul : X x = x * X 1 := by simpa [smul_eq_mul] using X.map_smul x (1 : ℝ)
    simp only [hx_smul, RCLike.inner_apply, conj_trivial]; ring
  have hYy : ⟪Y y, y⟫_ℝ = y ^ 2 * Y 1 := by
    have hy_smul : Y y = y * Y 1 := by simpa [smul_eq_mul] using Y.map_smul y (1 : ℝ)
    simp only [hy_smul, RCLike.inner_apply, conj_trivial]; ring
  have h3 : (3 / (1 / α)) * ‖x - y‖ ^ 2 = 3 * α * (x - y) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; field_simp [hα.ne']
  rw [hXx, hYy, h3] at hmat
  have hσ_le : (p.σ ^ 2 / 2) * (x ^ 2 * X 1 - y ^ 2 * Y 1) ≤
      (p.σ ^ 2 / 2) * (3 * α * (x - y) ^ 2) :=
    mul_le_mul_of_nonneg_left hmat (by positivity)
  linarith [show (p.a * x - p.c) * (α * (x - y)) - (p.a * y - p.c) * (α * (x - y)) =
    p.a * (α * (x - y) ^ 2) by ring]

/-- **Local viscosity comparison principle for the linearized elliptic ODE**
(`\label{thm:smoothness}`): if `u, v` are continuous on `[u₁, u₂]` (`u₁ < u₂`) with `u ≤ v` at
both endpoints `u₁` and `u₂`, `f` is continuous on `[u₁, u₂]`, `u` satisfies the closed upper
semijet subsolution inequality on `(u₁, u₂)`, and `v` satisfies the closed lower semijet
supersolution inequality on `(u₁, u₂)`, then `u ≤ v` throughout `[u₁, u₂]`. -/
theorem local_ode_viscosity_comparison (p : ModelParams) {u₁ u₂ : ℝ} (hu : u₁ < u₂)
    {f u v : ℝ → ℝ} (hf : ContinuousOn f (Icc u₁ u₂))
    (hu_cont : ContinuousOn u (Icc u₁ u₂)) (hv_cont : ContinuousOn v (Icc u₁ u₂))
    (h1 : u u₁ ≤ v u₁) (h2 : u u₂ ≤ v u₂)
    (hsub : ∀ x ∈ Ioo u₁ u₂, ∀ (q : ℝ) (X : ℝ →L[ℝ] ℝ),
      (q, X) ∈ closedUpperSemijet (Ioo u₁ u₂) u x →
      f x ≤ (p.σ ^ 2 / 2) * x ^ 2 * X 1 + (p.a * x - p.c) * q - p.lam * u x)
    (hsup : ∀ y ∈ Ioo u₁ u₂, ∀ (q : ℝ) (Y : ℝ →L[ℝ] ℝ),
      (q, Y) ∈ closedLowerSemijet (Ioo u₁ u₂) v y →
      (p.σ ^ 2 / 2) * y ^ 2 * Y 1 + (p.a * y - p.c) * q - p.lam * v y ≤ f y) :
    ∀ x ∈ Icc u₁ u₂, u x ≤ v x := by
  intro x₀ hx₀
  by_contra hgt; push Not at hgt
  have hIcc_ne : (Icc u₁ u₂).Nonempty := ⟨u₁, left_mem_Icc.mpr hu.le⟩
  obtain ⟨x_star, hx_star_mem, hx_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne (hu_cont.sub hv_cont)
  set M : ℝ := u x_star - v x_star
  have hM_pos : 0 < M := lt_of_lt_of_le (sub_pos.mpr hgt) (hx_star_max hx₀)
  obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  obtain ⟨MV, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  set B : ℝ := max (MU + MV) 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hUV_bdd : ∀ x ∈ Icc u₁ u₂, ∀ y ∈ Icc u₁ u₂, u x - v y ≤ B := fun x hx y hy ↦ by
    linarith [(abs_le.mp (hMU x hx)).2, (abs_le.mp (hMV y hy)).1, le_max_left (MU + MV) 1]
  set α : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ by dsimp [α]; positivity
  have hmax_k : ∀ k : ℕ, ∃ xy ∈ Icc u₁ u₂ ×ˢ Icc u₁ u₂,
      ∀ z ∈ Icc u₁ u₂ ×ˢ Icc u₁ u₂,
        u z.1 - v z.2 - (α k / 2) * (z.1 - z.2) ^ 2 ≤
          u xy.1 - v xy.2 - (α k / 2) * (xy.1 - xy.2) ^ 2 := fun k ↦ by
    have hcont_u1 : ContinuousOn (fun z : ℝ × ℝ ↦ u z.1) (Icc u₁ u₂ ×ˢ Icc u₁ u₂) :=
      hu_cont.comp continuous_fst.continuousOn fun _ hz ↦ hz.1
    have hcont_v2 : ContinuousOn (fun z : ℝ × ℝ ↦ v z.2) (Icc u₁ u₂ ×ˢ Icc u₁ u₂) :=
      hv_cont.comp continuous_snd.continuousOn fun _ hz ↦ hz.2
    have hcont_obj : ContinuousOn
        (fun z : ℝ × ℝ ↦ u z.1 - v z.2 - (α k / 2) * (z.1 - z.2) ^ 2)
        (Icc u₁ u₂ ×ˢ Icc u₁ u₂) :=
      (hcont_u1.sub hcont_v2).sub
        (continuous_const.mul ((continuous_fst.sub continuous_snd).pow 2)).continuousOn
    obtain ⟨xy, hxy, hm⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn (hIcc_ne.prod hIcc_ne) hcont_obj
    exact ⟨xy, hxy, fun z hz ↦ hm hz⟩
  choose xys hxy_mem hxy_max using hmax_k
  set xk : ℕ → ℝ := fun k ↦ (xys k).1; set yk : ℕ → ℝ := fun k ↦ (xys k).2
  have hM_le_k : ∀ k : ℕ, M ≤ u (xk k) - v (yk k) - (α k / 2) * (xk k - yk k) ^ 2 := fun k ↦ by
    simpa [M, xk, yk] using hxy_max k (x_star, x_star) ⟨hx_star_mem, hx_star_mem⟩
  have hdiff_lim : Tendsto (fun k : ℕ ↦ xk k - yk k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hlim : Tendsto (fun k : ℕ ↦ 2 * B / α k) atTop (𝓝 0) := by
      simpa [α, div_eq_mul_inv] using
        (tendsto_const_nhds (x := 2 * B)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) (hα_pos k).le)] at h1
    have hsq_le : (xk k - yk k) ^ 2 ≤ 2 * B / α k := by
      rw [le_div_iff₀ (hα_pos k)]
      linarith [hM_le_k k, hUV_bdd (xk k) (hxy_mem k).1 (yk k) (hxy_mem k).2]
    rw [Real.dist_eq, sub_zero]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((sq_abs (xk k - yk k)).symm ▸ hsq_le.trans_lt h1)
  obtain ⟨⟨xhat, yhat⟩, hxhat_prod, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hxy_mem
  have hxφ_lim : Tendsto (fun j : ℕ ↦ xk (φ j)) atTop (𝓝 xhat) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hyφ_lim : Tendsto (fun j : ℕ ↦ yk (φ j)) atTop (𝓝 yhat) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hyhat_eq : yhat = xhat := by
    linarith [tendsto_nhds_unique (hdiff_lim.comp hφ_mono.tendsto_atTop) (hxφ_lim.sub hyφ_lim)]
  rw [hyhat_eq] at hyφ_lim
  have hxhat_mem : xhat ∈ Icc u₁ u₂ := hxhat_prod.1
  have hxφ_within : Tendsto (fun j : ℕ ↦ xk (φ j)) atTop (𝓝[Icc u₁ u₂] xhat) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxφ_lim
      (.of_forall fun j ↦ (hxy_mem (φ j)).1)
  have hyφ_within : Tendsto (fun j : ℕ ↦ yk (φ j)) atTop (𝓝[Icc u₁ u₂] xhat) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyφ_lim
      (.of_forall fun j ↦ (hxy_mem (φ j)).2)
  have huv_lim : Tendsto (fun j : ℕ ↦ u (xk (φ j)) - v (yk (φ j))) atTop
      (𝓝 (u xhat - v xhat)) :=
    ((hu_cont xhat hxhat_mem).tendsto.comp hxφ_within).sub
      ((hv_cont xhat hxhat_mem).tendsto.comp hyφ_within)
  have hxhat_eq : u xhat - v xhat = M := by
    refine le_antisymm (hx_star_max hxhat_mem) (ge_of_tendsto huv_lim (.of_forall fun j ↦ ?_))
    have hq_nn : 0 ≤ (α (φ j) / 2) * (xk (φ j) - yk (φ j)) ^ 2 :=
      mul_nonneg (half_pos (hα_pos (φ j))).le (sq_nonneg _)
    linarith [hM_le_k (φ j)]
  have hxhat_Ioo : xhat ∈ Ioo u₁ u₂ :=
    ⟨lt_of_le_of_ne hxhat_mem.1 fun h ↦ by rw [← h] at hxhat_eq; linarith,
      lt_of_le_of_ne hxhat_mem.2 fun h ↦ by rw [h] at hxhat_eq; linarith⟩
  have hpen_lim : Tendsto (fun j : ℕ ↦ α (φ j) * (xk (φ j) - yk (φ j)) ^ 2) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp huv_lim (ε / 2) (half_pos hε)] with j hj
    rw [Real.dist_eq, hxhat_eq, abs_lt] at hj
    have hnn : 0 ≤ α (φ j) * (xk (φ j) - yk (φ j)) ^ 2 :=
      mul_nonneg (hα_pos (φ j)).le (sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith [hM_le_k (φ j)]
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((hxφ_lim.eventually (isOpen_Ioo.mem_nhds hxhat_Ioo)).and
      (hyφ_lim.eventually (isOpen_Ioo.mem_nhds hxhat_Ioo)))
  have hstep_j : ∀ j : ℕ,
      f (xk (φ (j + J))) - f (yk (φ (j + J))) ≤
        (p.σ ^ 2 / 2) * (3 * α (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2) +
          p.a * (α (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2) -
          p.lam * (u (xk (φ (j + J))) - v (yk (φ (j + J)))) := fun j ↦ by
    obtain ⟨hxm, hym⟩ := hJ (j + J) (Nat.le_add_left J j)
    exact local_ode_ishii_step p (hα_pos (φ (j + J)))
      (hu_cont.mono Ioo_subset_Icc_self) (hv_cont.mono Ioo_subset_Icc_self)
      hxm hym (hxy_max (φ (j + J))) hsub hsup
  have hf_lhs_lim : Tendsto (fun j : ℕ ↦ f (xk (φ (j + J))) - f (yk (φ (j + J)))) atTop (𝓝 0) := by
    have hfx := ((hf xhat hxhat_mem).tendsto.comp hxφ_within).comp (tendsto_add_atTop_nat J)
    have hfy := ((hf xhat hxhat_mem).tendsto.comp hyφ_within).comp (tendsto_add_atTop_nat J)
    simpa using hfx.sub hfy
  have hrhs_lim : Tendsto (fun j : ℕ ↦
      (p.σ ^ 2 / 2) * (3 * α (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2) +
        p.a * (α (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2) -
        p.lam * (u (xk (φ (j + J))) - v (yk (φ (j + J))))) atTop (𝓝 (-p.lam * M)) := by
    have h0 : Tendsto (fun j : ℕ ↦ α (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2)
        atTop (𝓝 0) := hpen_lim.comp (tendsto_add_atTop_nat J)
    have h1a : Tendsto (fun j : ℕ ↦
        (p.σ ^ 2 / 2) * (3 * (α (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2)) +
          p.a * (α (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2)) atTop (𝓝 0) := by
      simpa using ((h0.const_mul 3).const_mul (p.σ ^ 2 / 2)).add (h0.const_mul p.a)
    have h1 : Tendsto (fun j : ℕ ↦
        (p.σ ^ 2 / 2) * (3 * α (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2) +
          p.a * (α (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2)) atTop (𝓝 0) :=
      h1a.congr fun _ ↦ by ring
    have h2 : Tendsto (fun j : ℕ ↦ p.lam * (u (xk (φ (j + J))) - v (yk (φ (j + J)))))
        atTop (𝓝 (p.lam * M)) :=
      hxhat_eq ▸ tendsto_const_nhds.mul (huv_lim.comp (tendsto_add_atTop_nat J))
    simpa [zero_sub, neg_mul] using h1.sub h2
  linarith [le_of_tendsto_of_tendsto hf_lhs_lim hrhs_lim (.of_forall hstep_j),
    mul_pos p.lam_pos hM_pos]

/-! ### Section 4: Smoothness Theorem (`C²((0, ∞))`) and Classical BVP Solutions -/

private lemma exists_local_contDiff_eqOn_of_isViscositySolution_bounded (p : ModelParams)
    (hsupp : p.HasFullPositiveSupport) {w : ℝ → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |w u| ≤ M)
    (hw_sol : IsViscositySolution p w) (hw_bc : SatisfiesBoundaryConditions w)
    (hw0 : ContinuousWithinAt w (Ici 0) 0)
    {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu : u₁ < u₂) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 2 v ∧ EqOn w v (Icc u₁ u₂) ∧ ∀ u ∈ Icc u₁ u₂,
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v) u + (p.a * u - p.c) * deriv v u -
        p.lam * v u = -p.lam * ∫ y in Ioi (0 : ℝ), w (u + y) ∂p.jumpMeasure := by
  have hw_cont : ContinuousOn w (Ici 0) :=
    continuousOn_of_isViscositySolution_bounded p hsupp hw_bdd hw_sol hw_bc hw0
  rw [isViscositySolution_def] at hw_sol
  rw [satisfiesBoundaryConditions_def] at hw_bc
  rcases hw_sol with ⟨hw_sub, hw_sup⟩
  set f : ℝ → ℝ := fun u ↦ -p.lam * ∫ y in Ioi (0 : ℝ), w (u + y) ∂p.jumpMeasure
  have hf_cont : ContinuousOn f (Icc u₁ u₂) :=
    (uniformContinuousOn_jumpIntegral p hw_cont hw_bc.2).continuousOn.mono
      fun _ hm ↦ hu₁.le.trans hm.1
  have hw_Icc : ContinuousOn w (Icc u₁ u₂) := hw_cont.mono fun _ hm ↦ hu₁.le.trans hm.1
  obtain ⟨v, hv_cd, hv₁, hv₂, hv_ode⟩ :=
    exists_contDiff_linearODE_dirichletBVP p hu₁ hu hf_cont (w u₁) (w u₂)
  have hv_oo : ContDiffOn ℝ 2 v (Ioo u₁ u₂) := hv_cd.contDiffOn
  have hv_ode_oo : ∀ u ∈ Ioo u₁ u₂,
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v) u + (p.a * u - p.c) * deriv v u -
        p.lam * v u = f u := fun u hu_oo ↦ hv_ode u (Ioo_subset_Icc_self hu_oo)
  have hw_le_v : ∀ u ∈ Icc u₁ u₂, w u ≤ v u :=
    local_ode_viscosity_comparison p hu hf_cont hw_Icc hv_cd.contDiffOn.continuousOn
      hv₁.symm.le hv₂.symm.le
      (fun x hx q X hq ↦ closedUpperSemijet_localODE_of_viscositySubsolution p hw_bdd
        hw_cont.upperSemicontinuousOn hw_sub hu₁ hx hq)
      (fun y hy q Y hq ↦ closedLowerSemijet_localODE_of_classical p hv_oo hv_ode_oo hy hq)
  have hv_le_w : ∀ u ∈ Icc u₁ u₂, v u ≤ w u :=
    local_ode_viscosity_comparison p hu hf_cont hv_cd.contDiffOn.continuousOn hw_Icc
      hv₁.le hv₂.le
      (fun x hx q X hq ↦ closedUpperSemijet_localODE_of_classical p hv_oo hv_ode_oo hx hq)
      (fun y hy q Y hq ↦ closedLowerSemijet_localODE_of_viscositySupersolution p hw_bdd
        hw_cont.lowerSemicontinuousOn hw_sup hu₁ hy hq)
  exact ⟨v, hv_cd, fun u hu_mem ↦ le_antisymm (hw_le_v u hu_mem) (hv_le_w u hu_mem), hv_ode⟩

/-- **Smoothness of bounded viscosity BVP solutions** (`\label{thm:smoothness}`): if `p` has
full positive jump support, then any bounded viscosity solution `w ∈ B([0, ∞))` satisfying
`w(0) = 0`, `lim_{u → ∞} w(u) = 1`, and right-continuity at `0` belongs to `C²((0, ∞))`. -/
theorem contDiffOn_two_of_isViscositySolution_bounded (p : ModelParams)
    (hsupp : p.HasFullPositiveSupport) {w : ℝ → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |w u| ≤ M)
    (hw_sol : IsViscositySolution p w) (hw_bc : SatisfiesBoundaryConditions w)
    (hw0 : ContinuousWithinAt w (Ici 0) 0) :
    ContDiffOn ℝ 2 w (Ioi 0) := by
  intro x hx
  have hx_pos : 0 < x := hx
  obtain ⟨v, hv_cd, heq_on, _⟩ :=
    exists_local_contDiff_eqOn_of_isViscositySolution_bounded p hsupp hw_bdd hw_sol hw_bc hw0
      (u₁ := x / 2) (u₂ := 2 * x) (half_pos hx_pos) (by linarith)
  have hev_eq : w =ᶠ[𝓝 x] v :=
    eventually_of_mem (Icc_mem_nhds (by linarith : x / 2 < x) (by linarith : x < 2 * x))
      fun y hy ↦ heq_on hy
  exact (hv_cd.contDiffAt.congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- **Smoothness of `[0, 1]`-valued viscosity BVP solutions** (`\label{thm:smoothness}`): if `p`
has full positive jump support, then any `[0, 1]`-valued viscosity BVP solution `w` right-continuous
at `0` belongs to `C²((0, ∞))`. -/
theorem contDiffOn_two_of_isViscosityBVPSolution (p : ModelParams)
    (hsupp : p.HasFullPositiveSupport) {w : ℝ → ℝ}
    (hw : IsViscosityBVPSolution p w) (hw0 : ContinuousWithinAt w (Ici 0) 0) :
    ContDiffOn ℝ 2 w (Ioi 0) := by
  rw [isViscosityBVPSolution_def] at hw
  exact contDiffOn_two_of_isViscositySolution_bounded p hsupp
    ⟨1, fun u hu ↦ abs_le.mpr ⟨by linarith [(hw.1 u hu).1], (hw.1 u hu).2⟩⟩
    hw.2.1 hw.2.2 hw0

/-- **Upgrade from bounded viscosity BVP solution to classical BVP solution**: if `p` has full
positive jump support, then any bounded viscosity solution `w ∈ B([0, ∞))` satisfying `w(0) = 0`,
`lim_{u → ∞} w(u) = 1`, and right-continuity at `0` is a classical `C²((0, ∞)) ∩ C_b([0, ∞))`
solution of the boundary value problem satisfying `L w(u) = 0` pointwise for all `u > 0`. -/
theorem isClassicalBVPSolution_of_isViscositySolution_bounded (p : ModelParams)
    (hsupp : p.HasFullPositiveSupport) {w : ℝ → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |w u| ≤ M)
    (hw_sol : IsViscositySolution p w) (hw_bc : SatisfiesBoundaryConditions w)
    (hw0 : ContinuousWithinAt w (Ici 0) 0) :
    IsClassicalBVPSolution p w := by
  have hw_c2 : ContDiffOn ℝ 2 w (Ioi 0) :=
    contDiffOn_two_of_isViscositySolution_bounded p hsupp hw_bdd hw_sol hw_bc hw0
  have hw_cont : ContinuousOn w (Ici 0) :=
    continuousOn_of_isViscositySolution_bounded p hsupp hw_bdd hw_sol hw_bc hw0
  have hw_tf : IsTestFunction w := by
    rw [isTestFunction_def]
    exact ⟨hw_c2, hw_cont, hw_bdd⟩
  rw [isClassicalBVPSolution_def]
  refine ⟨hw_tf, fun u hu ↦ ?_, hw_bc⟩
  obtain ⟨v, _, heq_on, hv_ode⟩ :=
    exists_local_contDiff_eqOn_of_isViscositySolution_bounded p hsupp hw_bdd hw_sol hw_bc hw0
      (u₁ := u / 2) (u₂ := 2 * u) (half_pos hu) (by linarith)
  have hu_Ioo : u ∈ Ioo (u / 2) (2 * u) := ⟨by linarith, by linarith⟩
  have hev_eq : w =ᶠ[𝓝 u] v :=
    eventually_of_mem (Icc_mem_nhds hu_Ioo.1 hu_Ioo.2) fun y hy ↦ heq_on hy
  have hd2_eq : deriv (deriv w) u = deriv (deriv v) u :=
    Filter.EventuallyEq.deriv_eq
      ((eventually_eventually_nhds.mpr hev_eq).mono fun _ hy ↦ Filter.EventuallyEq.deriv_eq hy)
  rw [ideOperator_eq_sub_lam p hw_tf hu.le, hev_eq.deriv_eq, hd2_eq,
    heq_on (Ioo_subset_Icc_self hu_Ioo)]
  linarith [hv_ode u (Ioo_subset_Icc_self hu_Ioo)]

/-- **Upgrade from `[0, 1]`-valued viscosity BVP solution to classical BVP solution**: if `p` has
full positive jump support, then any `[0, 1]`-valued viscosity BVP solution `w` right-continuous at
`0` is a classical `C²((0, ∞)) ∩ C_b([0, ∞))` solution of the boundary value problem satisfying
`L w(u) = 0` pointwise for all `u > 0`. -/
theorem isClassicalBVPSolution_of_isViscosityBVPSolution (p : ModelParams)
    (hsupp : p.HasFullPositiveSupport) {w : ℝ → ℝ}
    (hw : IsViscosityBVPSolution p w) (hw0 : ContinuousWithinAt w (Ici 0) 0) :
    IsClassicalBVPSolution p w := by
  rw [isViscosityBVPSolution_def] at hw
  exact isClassicalBVPSolution_of_isViscositySolution_bounded p hsupp
    ⟨1, fun u hu ↦ abs_le.mpr ⟨by linarith [(hw.1 u hu).1], (hw.1 u hu).2⟩⟩
    hw.2.1 hw.2.2 hw0

/-- Every classical BVP solution is a viscosity solution of `L w = 0` on `(0, ∞)`. -/
theorem isViscositySolution_of_isClassicalBVPSolution (p : ModelParams) {w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution p w) :
    IsViscositySolution p w := by
  rw [isClassicalBVPSolution_def] at hw
  exact isViscositySolution_of_classical p hw.1 hw.2.1

/-- **Uniqueness of classical BVP solutions**: under full positive jump support, any two classical
solutions `w₁, w₂ ∈ C²((0, ∞)) ∩ C_b([0, ∞))` of the boundary value problem coincide on `[0, ∞)`. -/
theorem unique_isClassicalBVPSolution (p : ModelParams) (hsupp : p.HasFullPositiveSupport)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : IsClassicalBVPSolution p w₁) (hw₂ : IsClassicalBVPSolution p w₂) :
    ∀ u : ℝ, 0 ≤ u → w₁ u = w₂ u := by
  have hvisc₁ := isViscositySolution_of_isClassicalBVPSolution p hw₁
  have hvisc₂ := isViscositySolution_of_isClassicalBVPSolution p hw₂
  rw [isClassicalBVPSolution_def, isTestFunction_def, satisfiesBoundaryConditions_def] at hw₁ hw₂
  rcases hw₁ with ⟨⟨_, hw₁_cont, hw₁_bdd⟩, _, hw₁_zero, hw₁_inf⟩
  rcases hw₂ with ⟨⟨_, hw₂_cont, hw₂_bdd⟩, _, hw₂_zero, hw₂_inf⟩
  rw [isViscositySolution_def] at hvisc₁ hvisc₂
  have hinf12 : Filter.limsup (fun u : ℝ ↦ w₁ u - w₂ u) atTop ≤ 0 := by
    have hdiff : Tendsto (fun u : ℝ ↦ w₁ u - w₂ u) atTop (𝓝 0) := by
      simpa using hw₁_inf.sub hw₂_inf
    rw [hdiff.limsup_eq]
  have hinf21 : Filter.limsup (fun u : ℝ ↦ w₂ u - w₁ u) atTop ≤ 0 := by
    have hdiff : Tendsto (fun u : ℝ ↦ w₂ u - w₁ u) atTop (𝓝 0) := by
      simpa using hw₂_inf.sub hw₁_inf
    rw [hdiff.limsup_eq]
  exact fun u hu ↦ le_antisymm
    (comparison_principle p hsupp hw₁_bdd hw₂_bdd hw₁_cont.upperSemicontinuousOn
      hw₂_cont.lowerSemicontinuousOn hvisc₁.1 hvisc₂.2 (by linarith) hinf12 u hu)
    (comparison_principle p hsupp hw₂_bdd hw₁_bdd hw₂_cont.upperSemicontinuousOn
      hw₁_cont.lowerSemicontinuousOn hvisc₂.1 hvisc₁.2 (by linarith) hinf21 u hu)

end Papers.arxiv_2604_02518
