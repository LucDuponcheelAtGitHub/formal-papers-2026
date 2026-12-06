module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2603_12713.PlanarClosure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Dynamics: Interior Jacobian, Counterexample, and Repaired Global Convergence

Formalization of the interior-equilibrium linearization, exact determinant identity
`det J(z*) = λ_P(W*) * W* * r'(W*)`, a compiling counterexample to the literal statement of
`thm:global_convergence`, a repaired global convergence theorem proved directly from cooperative
monotone subsolutions and supersolutions under standard Lean axioms, and complete existence,
uniqueness, and global convergence theorems for general quadratic-Hill (`mᵢ = 2`, `k₁ = k₂`)
families and the paper's reference and murine intestinal crypt parameterizations
(`arXiv:2603.12713v2`), inside `namespace Papers.arxiv_2603_12713`.

## Main declarations

* `interiorJacobian`, `hasFDerivAt_reducedField_interior`, `interiorJacobian_trace_eq_divergence`,
  `interiorJacobian_det_at_equilibrium_expanded`, `interiorJacobian_det_at_equilibrium`,
  `interiorEquilibrium_saddle_of_slopeDominance`,
  `interiorEquilibrium_locallyAsymptoticallyStable_of_deriv_pos`: exact Jacobian of
  `reducedField F δ`, trace--divergence identity, determinant formula
  `det J(z*) = λ_P(W*) * W* * r'(W*)`, saddle instability under `thm:unique_equilibrium_strong`,
  and local asymptotic stability when `0 < r'(W*)`.
* `instIsCompensatoryFeedbackUniqueEquilFeedback`, `uniqueEquilFeedback_extinction_regime`,
  `thm_global_convergence_counterexample`: compiling counterexample to the literal
  `thm:global_convergence` on `(uniqueEquilFeedback, δ = 1)`, where all hypotheses of
  `thm:no_cycles` and `thm:unique_equilibrium_strong` hold and a unique interior equilibrium `z*`
  exists, yet bounded trajectories starting in `(0, ∞)²` converge to `(0, 0) ≠ z*`.
* `global_convergence_of_growth_regime`, `global_convergence_of_deriv_pos`,
  `global_convergence_bounded_of_growth_regime`: repaired global convergence of trajectories in
  `(0, ∞)²` to the unique interior equilibrium `z*` under cooperativity and `Δp_crit < Δp`
  (unconditionally bounded + convergent when `r` is positive somewhere past `W*`, and convergent
  for all bounded interior trajectories without requiring `r > 0` past `W*`).
* `quadHill_existsUnique_and_global_convergence`,
  `refHillCoeffs_existsUnique_and_global_convergence`,
  `cryptHillCoeffs_existsUnique_and_global_convergence`: general existence, uniqueness, and global
  convergence for quadratic-Hill families (`mᵢ = 2`, `k₁ = k₂`) via an exact cubic reduction in
  `u = W̄²`, instantiated on `(refHillCoeffs, refDelta)` (with certified bracket
  `W* ∈ (337 / 100, 338 / 100)`) and `(cryptHillCoeffs, cryptDelta)` (with certified bracket
  `W* ∈ (277, 279)`).

## Source correspondence

* `subsec:comp_feedback_global` (`thm:global_convergence`, `arXiv:2603.12713v2`):
  `interiorJacobian`, `interiorJacobian_det_at_equilibrium`,
  `interiorEquilibrium_saddle_of_slopeDominance`, `thm_global_convergence_counterexample`,
  `global_convergence_of_growth_regime`, `global_convergence_of_deriv_pos`,
  `global_convergence_bounded_of_growth_regime`.
* `tab:params`, `subsubsec:scaling` (`tab:scaling`, `W* ≈ 3.3753`), and `sec:case_study`
  (`arXiv:2603.12713v2`): `quadHill_existsUnique_and_global_convergence`,
  `refHillCoeffs_existsUnique_and_global_convergence`,
  `cryptHillCoeffs_existsUnique_and_global_convergence`.
-/

public section

namespace Papers.arxiv_2603_12713

open Filter Matrix Metric Set Topology
open scoped NNReal

/-! ### Section 1: Interior-Equilibrium Jacobian and Exact Determinant Identity -/

section InteriorJacobian

/-- Jacobian matrix `J(P̄, W̄)` of the reduced planar vector field `reducedField F δ` at
`z = (P̄, W̄)`. -/
noncomputable def interiorJacobian (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 + deriv F.«λR» z.1 * z.2
      else ((deriv F.p₁ z.2 - deriv F.p₂ z.2) * F.«λP» z.2 +
          (F.p₁ z.2 - F.p₂ z.2) * deriv F.«λP» z.2) * z.1 + F.«λR» z.1
    else
      if j = 0 then (1 - F.p₁ z.2 + F.p₂ z.2) * F.«λP» z.2 - deriv F.«λR» z.1 * z.2
      else ((-deriv F.p₁ z.2 + deriv F.p₂ z.2) * F.«λP» z.2 +
          (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2) * z.1 - (δ + F.«λR» z.1)

/-- Definitional unfolding of `interiorJacobian`. -/
theorem interiorJacobian_def (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    interiorJacobian F δ z = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then (F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 + deriv F.«λR» z.1 * z.2
        else ((deriv F.p₁ z.2 - deriv F.p₂ z.2) * F.«λP» z.2 +
            (F.p₁ z.2 - F.p₂ z.2) * deriv F.«λP» z.2) * z.1 + F.«λR» z.1
      else
        if j = 0 then (1 - F.p₁ z.2 + F.p₂ z.2) * F.«λP» z.2 - deriv F.«λR» z.1 * z.2
        else ((-deriv F.p₁ z.2 + deriv F.p₂ z.2) * F.«λP» z.2 +
            (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2) * z.1 - (δ + F.«λR» z.1) := by rfl

/-- Entry evaluation lemma for `interiorJacobian`. -/
@[simp, grind =] theorem interiorJacobian_apply (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ)
    (i j : Fin 2) : interiorJacobian F δ z i j =
      if i = 0 then
        if j = 0 then (F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 + deriv F.«λR» z.1 * z.2
        else ((deriv F.p₁ z.2 - deriv F.p₂ z.2) * F.«λP» z.2 +
            (F.p₁ z.2 - F.p₂ z.2) * deriv F.«λP» z.2) * z.1 + F.«λR» z.1
      else
        if j = 0 then (1 - F.p₁ z.2 + F.p₂ z.2) * F.«λP» z.2 - deriv F.«λR» z.1 * z.2
        else ((-deriv F.p₁ z.2 + deriv F.p₂ z.2) * F.«λP» z.2 +
            (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2) * z.1 - (δ + F.«λR» z.1) := by rfl

/-- Fréchet derivative of `reducedField F δ` at `z` equals
`ODE.prodMatrixCLM (interiorJacobian F δ z)` whenever `p₁, p₂, λ_P` are differentiable at `z.2`
and `λ_R` is differentiable at `z.1`. -/
theorem hasFDerivAt_reducedField_interior {F : LineageFeedback} {δ : ℝ} {z : ℝ × ℝ}
    (hp₁ : DifferentiableAt ℝ F.p₁ z.2) (hp₂ : DifferentiableAt ℝ F.p₂ z.2)
    (hlamP : DifferentiableAt ℝ F.«λP» z.2) (hlamR : DifferentiableAt ℝ F.«λR» z.1) :
    HasFDerivAt (reducedField F δ) (ODE.prodMatrixCLM (interiorJacobian F δ z)) z := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hp₁_z := hp₁.hasDerivAt.comp_hasFDerivAt z hsnd
  have hp₂_z := hp₂.hasDerivAt.comp_hasFDerivAt z hsnd
  have hlamP_z := hlamP.hasDerivAt.comp_hasFDerivAt z hsnd
  have hlamR_z := hlamR.hasDerivAt.comp_hasFDerivAt z hfst
  have hd₁ := (((hp₁_z.sub hp₂_z).mul hlamP_z).mul hfst).add (hlamR_z.mul hsnd)
  have hd₂ := ((((hasFDerivAt_const (1 : ℝ) z).sub hp₁_z).add hp₂_z).mul hlamP_z |>.mul hfst).sub
    (((hasFDerivAt_const δ z).add hlamR_z).mul hsnd)
  refine ((hd₁.prodMk hd₂).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
    simp [reducedField_apply])).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; ext
  · simp [ODE.prodMatrixCLM_apply, interiorJacobian_apply]; ring
  · simp [ODE.prodMatrixCLM_apply, interiorJacobian_apply]; ring

/-- The trace of `interiorJacobian F δ z` equals `reducedFieldDivergence F δ z`. -/
theorem interiorJacobian_trace_eq_divergence (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    (interiorJacobian F δ z).trace = reducedFieldDivergence F δ z := by
  rw [Matrix.trace_fin_two, interiorJacobian_apply, interiorJacobian_apply,
    reducedFieldDivergence_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]; ring

/-- Expanded determinant identity at any interior equilibrium `z`:
`det J(z) = λ_P(z.2) * z.2 * (δ * Δ'(z.2) - λ_R'(z.1) * P̄'(z.2))`. -/
theorem interiorJacobian_det_at_equilibrium_expanded {F : LineageFeedback} {δ : ℝ} {z : ℝ × ℝ}
    (hδ : 0 < δ) (hz : IsInteriorEquilibrium F δ z) (hlamP_pos : 0 < F.«λP» z.2)
    (hp₁ : DifferentiableAt ℝ F.p₁ z.2) (hp₂ : DifferentiableAt ℝ F.p₂ z.2) :
    (interiorJacobian F δ z).det = F.«λP» z.2 * z.2 *
      (δ * deriv F.diffGap z.2 - deriv F.«λR» z.1 * ratioCurveDeriv F δ z.2) := by
  obtain ⟨_, _, heq_law, hratio⟩ :=
    (isInteriorEquilibrium_iff_equalization_ratio hδ hlamP_pos.ne').mp hz
  have hmul : F.«λP» z.2 * z.1 = δ * z.2 := by
    rw [hratio, ratioCurve_apply]; field_simp [hlamP_pos.ne']
  have hΔ_deriv : deriv F.diffGap z.2 = deriv F.p₂ z.2 - deriv F.p₁ z.2 := by
    rw [show F.diffGap = fun t ↦ F.p₂ t - F.p₁ t from funext (LineageFeedback.diffGap_apply F)]
    exact (hp₂.hasDerivAt.fun_sub hp₁.hasDerivAt).deriv
  rw [LineageFeedback.diffGap_apply] at heq_law
  rw [Matrix.det_fin_two, interiorJacobian_apply, interiorJacobian_apply,
    interiorJacobian_apply, interiorJacobian_apply, hΔ_deriv, ratioCurveDeriv_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  have hlamP_ne : F.«λP» z.2 ≠ 0 := hlamP_pos.ne'
  field_simp [hlamP_ne]
  have h1 : z.1 * F.«λP» z.2 = δ * z.2 := by linarith
  have h2 : F.«λR» z.1 = δ * (F.p₂ z.2 - F.p₁ z.2) := heq_law
  linear_combination
    (F.«λP» z.2 ^ 2 * (deriv F.p₂ z.2 - deriv F.p₁ z.2) +
      deriv F.«λR» z.1 * z.2 * deriv F.«λP» z.2) * h1 -
    F.«λP» z.2 ^ 2 * h2

/-- Exact determinant identity at an interior equilibrium `z`:
`det J(z) = λ_P(z.2) * z.2 * deriv (slopeReductionR F δ) z.2`. -/
theorem interiorJacobian_det_at_equilibrium {F : LineageFeedback} {δ : ℝ} {z : ℝ × ℝ}
    (hδ : 0 < δ) (hz : IsInteriorEquilibrium F δ z) (hlamP_pos : 0 < F.«λP» z.2)
    (hp₁ : DifferentiableAt ℝ F.p₁ z.2) (hp₂ : DifferentiableAt ℝ F.p₂ z.2)
    (hlamP : DifferentiableAt ℝ F.«λP» z.2) (hlamR : DifferentiableAt ℝ F.«λR» z.1) :
    (interiorJacobian F δ z).det = F.«λP» z.2 * z.2 * deriv (slopeReductionR F δ) z.2 := by
  obtain ⟨_, _, _, hratio⟩ :=
    (isInteriorEquilibrium_iff_equalization_ratio hδ hlamP_pos.ne').mp hz
  have hlamR' : DifferentiableAt ℝ F.«λR» (ratioCurve F δ z.2) := by rwa [← hratio]
  rw [interiorJacobian_det_at_equilibrium_expanded hδ hz hlamP_pos hp₁ hp₂,
    (hasDerivAt_slopeReductionR hp₁ hp₂ hlamP hlamP_pos.ne' hlamR').deriv, ← hratio]

private lemma contDiffAt_reducedField_interior {F : LineageFeedback} {δ : ℝ} {z : ℝ × ℝ}
    (hz₁ : 0 < z.1) (hz₂ : 0 < z.2)
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0)) (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0)) :
    ContDiffAt ℝ 1 (reducedField F δ) z := by
  let Ω : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  have hfst : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.1) Ω :=
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn
  have hsnd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.2) Ω :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn
  have hp₁_Ω := hp₁_c1.comp hsnd fun _ hq ↦ hq.2
  have hp₂_Ω := hp₂_c1.comp hsnd fun _ hq ↦ hq.2
  have hlamP_Ω := hlamP_c1.comp hsnd fun _ hq ↦ hq.2
  have hlamR_Ω := hlamR_c1.comp hfst fun _ hq ↦ hq.1
  have hc1 := (((hp₁_Ω.sub hp₂_Ω).mul hlamP_Ω).mul hfst).add (hlamR_Ω.mul hsnd)
  have hc2 := ((((contDiffOn_const (c := (1 : ℝ)).sub hp₁_Ω).add hp₂_Ω).mul hlamP_Ω).mul hfst).sub
    (((contDiffOn_const (c := δ)).add hlamR_Ω).mul hsnd)
  have hΩ : ContDiffOn ℝ 1 (reducedField F δ) Ω :=
    (hc1.prodMk hc2).congr fun q _ ↦ (reducedField_apply F δ q).symm
  exact hΩ.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hz₁, hz₂⟩)

/-- **Saddle instability under slope dominance**: at any `C¹` interior equilibrium `z` satisfying
the slope-dominance condition of `thm:unique_equilibrium_strong`, the Jacobian has strictly
negative determinant and `z` fails Lyapunov stability. -/
theorem interiorEquilibrium_saddle_of_slopeDominance {F : LineageFeedback} {δ : ℝ} {z : ℝ × ℝ}
    (hδ : 0 < δ) (hz : IsInteriorEquilibrium F δ z) (hlamP_pos : 0 < F.«λP» z.2)
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0)) (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0))
    (hdom : -deriv F.«λR» (ratioCurve F δ z.2) * ratioCurveDeriv F δ z.2 <
      -δ * deriv F.diffGap z.2) :
    (interiorJacobian F δ z).det < 0 ∧ ¬ ODE.IsLyapunovStable (reducedField F δ) z := by
  have hp₁ := ((hp₁_c1.differentiableOn one_ne_zero) z.2 hz.2.1).differentiableAt
    (Ioi_mem_nhds hz.2.1)
  have hp₂ := ((hp₂_c1.differentiableOn one_ne_zero) z.2 hz.2.1).differentiableAt
    (Ioi_mem_nhds hz.2.1)
  have hlamP := ((hlamP_c1.differentiableOn one_ne_zero) z.2 hz.2.1).differentiableAt
    (Ioi_mem_nhds hz.2.1)
  have hlamR := ((hlamR_c1.differentiableOn one_ne_zero) z.1 hz.1).differentiableAt
    (Ioi_mem_nhds hz.1)
  obtain ⟨_, _, _, hratio⟩ :=
    (isInteriorEquilibrium_iff_equalization_ratio hδ hlamP_pos.ne').mp hz
  have hdet : (interiorJacobian F δ z).det < 0 := by
    rw [interiorJacobian_det_at_equilibrium_expanded hδ hz hlamP_pos hp₁ hp₂, hratio]
    exact mul_neg_of_pos_of_neg (mul_pos hlamP_pos hz.2.1) (by linarith)
  exact ⟨hdet, ODE.not_isLyapunovStable_of_contDiffAt_det_neg hz.2.2
    (contDiffAt_reducedField_interior hz.1 hz.2.1 hp₁_c1 hp₂_c1 hlamP_c1 hlamR_c1)
    (hasFDerivAt_reducedField_interior hp₁ hp₂ hlamP hlamR) hdet⟩

/-- **Local asymptotic stability at a positively crossing interior equilibrium**: under standing
and compensatory feedback with `0 < δ`, `0 < λ_P(z.2)`, `λ_P'(z.2) < 0`, `λ_R'(z.1) < 0`, and
`0 < r'(z.2)`, the Jacobian is Hurwitz (`tr J < 0`, `det J > 0`) and `z` is locally
asymptotically stable for `reducedField F δ`. -/
theorem interiorEquilibrium_locallyAsymptoticallyStable_of_deriv_pos {F : LineageFeedback}
    [IsStandingFeedback F] [IsCompensatoryFeedback F] {δ : ℝ} {z : ℝ × ℝ}
    (hδ : 0 < δ) (hz : IsInteriorEquilibrium F δ z) (hlamP_pos : 0 < F.«λP» z.2)
    (hlamP' : deriv F.«λP» z.2 < 0) (hlamR' : deriv F.«λR» z.1 < 0)
    (hp₁ : DifferentiableAt ℝ F.p₁ z.2) (hp₂ : DifferentiableAt ℝ F.p₂ z.2)
    (hlamP : DifferentiableAt ℝ F.«λP» z.2) (hlamR : DifferentiableAt ℝ F.«λR» z.1)
    (hr' : 0 < deriv (slopeReductionR F δ) z.2) :
    (interiorJacobian F δ z).trace < 0 ∧ 0 < (interiorJacobian F δ z).det ∧
    ODE.IsLocallyAsymptoticallyStable (reducedField F δ) z := by
  have htr : (interiorJacobian F δ z).trace < 0 := by
    rw [interiorJacobian_trace_eq_divergence, reducedFieldDivergence_apply]
    have hlamR_nn := IsStandingFeedback.«λR_nonneg» (F := F) z.1 hz.1.le
    have hp₁_lt_p₂ := IsCompensatoryFeedback.diffGap_pos (F := F) z.2 hz.2.1
    have h1mp_pos : 0 < 1 - F.p₁ z.2 + F.p₂ z.2 := by
      have := IsStandingFeedback.p₂_nonneg (F := F) z.2 hz.2.1.le
      have := IsStandingFeedback.p₂_le_one (F := F) z.2 hz.2.1.le; linarith
    have ht1 := mul_neg_of_neg_of_pos (sub_neg.mpr hp₁_lt_p₂) hlamP_pos
    have ht2 := mul_neg_of_neg_of_pos hlamR' hz.2.1
    have ht3 := mul_neg_of_neg_of_pos
      (sub_neg.mpr (IsCompensatoryFeedback.deriv_diffGap_neg (F := F) z.2 hz.2.1)) hlamP_pos
    have ht4 := mul_neg_of_pos_of_neg h1mp_pos hlamP'
    have ht34 : ((deriv F.p₂ z.2 - deriv F.p₁ z.2) * F.«λP» z.2 +
        (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2) * z.1 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hz.1
    linarith
  have hdet : 0 < (interiorJacobian F δ z).det := by
    rw [interiorJacobian_det_at_equilibrium hδ hz hlamP_pos hp₁ hp₂ hlamP hlamR]
    exact mul_pos (mul_pos hlamP_pos hz.2.1) hr'
  exact ⟨htr, hdet, ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hz.2.2
    (hasFDerivAt_reducedField_interior hp₁ hp₂ hlamP hlamR) htr hdet⟩

end InteriorJacobian

/-! ### Section 2: Counterexample to the Literal `thm:global_convergence` -/

section GlobalConvergenceCounterexample

private lemma uef_p₁_eq (w : ℝ) : uniqueEquilFeedback.p₁ w = 0 + (1 / 8 : ℝ) / (1 + w) := by
  change (1 / 8 : ℝ) / (1 + w) = 0 + (1 / 8 : ℝ) / (1 + w); ring
private lemma uef_p₂_eq (w : ℝ) : uniqueEquilFeedback.p₂ w = 1 / 4 + (1 / 2 : ℝ) / (1 + w) := rfl
private lemma uef_lamP_eq (w : ℝ) : uniqueEquilFeedback.«λP» w = 0 + (1 : ℝ) / (1 + w) := by
  change (1 : ℝ) / (1 + w) = 0 + (1 : ℝ) / (1 + w); ring
private lemma uef_lamR_eq (p : ℝ) :
    uniqueEquilFeedback.«λR» p = 1 / 2 + (1 / 10 : ℝ) / (1 + p) := rfl

private lemma hasDerivAt_affine_inv (a b x : ℝ) (hx : 1 + x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ b + a / (1 + t)) (-a / (1 + x) ^ 2) x := by
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  exact ((((hden.inv hx).const_mul a).const_add b).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [div_eq_mul_inv])).congr_deriv (by ring)

private lemma contDiffOn_affine_inv (a b : ℝ) :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ b + a / (1 + t)) (Ioi 0) :=
  contDiffOn_const.add (contDiffOn_const.div (contDiffOn_const.add contDiffOn_id)
    fun x hx ↦ by linarith [mem_Ioi.mp hx])

private lemma uef_hasDerivAt_p₁ {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt uniqueEquilFeedback.p₁ (-(1 / 8 : ℝ) / (1 + w) ^ 2) w := by
  simpa only [show (fun t : ℝ ↦ (0 : ℝ) + (1 / 8) / (1 + t)) = uniqueEquilFeedback.p₁ from
    funext fun t ↦ (uef_p₁_eq t).symm] using hasDerivAt_affine_inv (1 / 8) 0 w (by linarith)

private lemma uef_hasDerivAt_p₂ {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt uniqueEquilFeedback.p₂ (-(1 / 2 : ℝ) / (1 + w) ^ 2) w := by
  simpa only [show (fun t : ℝ ↦ (1 / 4 : ℝ) + (1 / 2) / (1 + t)) = uniqueEquilFeedback.p₂ from
    funext fun t ↦ (uef_p₂_eq t).symm] using hasDerivAt_affine_inv (1 / 2) (1 / 4) w (by linarith)

private lemma uef_hasDerivAt_lamP {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt uniqueEquilFeedback.«λP» (-(1 : ℝ) / (1 + w) ^ 2) w := by
  simpa only [show (fun t : ℝ ↦ (0 : ℝ) + 1 / (1 + t)) = uniqueEquilFeedback.«λP» from
    funext fun t ↦ (uef_lamP_eq t).symm] using hasDerivAt_affine_inv 1 0 w (by linarith)

private lemma uef_hasDerivAt_lamR {p : ℝ} (hp : 0 ≤ p) :
    HasDerivAt uniqueEquilFeedback.«λR» (-(1 / 10 : ℝ) / (1 + p) ^ 2) p := by
  simpa only [show (fun t : ℝ ↦ (1 / 2 : ℝ) + (1 / 10) / (1 + t)) = uniqueEquilFeedback.«λR» from
    funext fun t ↦ (uef_lamR_eq t).symm] using
    hasDerivAt_affine_inv (1 / 10) (1 / 2) p (by linarith)

/-- Compensatory feedback instance for `uniqueEquilFeedback` (`Δ(W̄) > 0` and `Δ'(W̄) < 0` on
all of `[0, ∞)`). -/
instance instIsCompensatoryFeedbackUniqueEquilFeedback :
    IsCompensatoryFeedback uniqueEquilFeedback where
  differentiableOn_p₁ w hw :=
    (uef_hasDerivAt_p₁ (mem_Ioi.mp hw).le).differentiableAt.differentiableWithinAt
  differentiableOn_p₂ w hw :=
    (uef_hasDerivAt_p₂ (mem_Ioi.mp hw).le).differentiableAt.differentiableWithinAt
  deriv_diffGap_neg w hw := by
    have hw0 : 0 < w := hw
    rw [(uef_hasDerivAt_p₁ hw0.le).deriv, (uef_hasDerivAt_p₂ hw0.le).deriv]
    exact div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos (by linarith))
  diffGap_pos w hw := by
    have hw0 : 0 < w := hw
    rw [uef_p₁_eq, uef_p₂_eq, zero_add]
    have hlt : (1 / 8 : ℝ) / (1 + w) < (1 / 2) / (1 + w) :=
      div_lt_div_of_pos_right (by norm_num) (by linarith)
    linarith

/-- `uniqueEquilFeedback` at `δ = 1` lies strictly in the origin extinction regime
(`Δp = -5/8 < -3/5 = Δp_crit`), so `(0, 0)` is locally asymptotically stable for
`reducedFieldOriginExt uniqueEquilFeedback 1`. -/
theorem uniqueEquilFeedback_extinction_regime :
    uniqueEquilFeedback.renewalBias < dpCrit uniqueEquilFeedback 1 ∧
    (originJacobian uniqueEquilFeedback 1).trace < 0 ∧
    0 < (originJacobian uniqueEquilFeedback 1).det ∧
    ODE.IsLocallyAsymptoticallyStable (reducedFieldOriginExt uniqueEquilFeedback 1) (0, 0) := by
  have hcrit : uniqueEquilFeedback.renewalBias < dpCrit uniqueEquilFeedback 1 := by
    rw [LineageFeedback.renewalBias_def, dpCrit_apply, uef_p₁_eq, uef_p₂_eq, uef_lamR_eq]
    norm_num
  have hlamP : 0 < uniqueEquilFeedback.«λP» 0 := by rw [uef_lamP_eq]; norm_num
  have hlamR : 0 ≤ uniqueEquilFeedback.«λR» 0 := by rw [uef_lamR_eq]; norm_num
  have hreg := origin_extinction_regime one_pos hlamP hlamR hcrit
    (uef_hasDerivAt_p₁ le_rfl).hasDerivWithinAt (uef_hasDerivAt_p₂ le_rfl).hasDerivWithinAt
    (uef_hasDerivAt_lamP le_rfl).hasDerivWithinAt (uef_hasDerivAt_lamR le_rfl).hasDerivWithinAt
  exact ⟨hcrit, hreg.1, hreg.2.1, hreg.2.2.1⟩

/-- **Counterexample to the literal `thm:global_convergence`**: for `F = uniqueEquilFeedback` and
`δ = 1`, all hypotheses of `thm:no_cycles` hold (including `Δ'(0) < 0` at the boundary), a unique
interior equilibrium `z* ∈ (0, ∞)²` exists, and `z*` is an unstable saddle (`det J(z*) < 0`), yet
there is a bounded global forward ODE solution starting in `(0, ∞)²` that remains in `(0, ∞)²` and
converges to `(0, 0) ≠ z*`. -/
theorem thm_global_convergence_counterexample :
    let F := uniqueEquilFeedback
    ContDiffOn ℝ 1 F.p₁ (Ioi 0) ∧ ContDiffOn ℝ 1 F.p₂ (Ioi 0) ∧
    ContDiffOn ℝ 1 F.«λP» (Ioi 0) ∧ ContDiffOn ℝ 1 F.«λR» (Ioi 0) ∧
    (∀ w ∈ Ioi (0 : ℝ), deriv F.p₁ w < 0 ∧ deriv F.p₂ w < 0 ∧ deriv F.«λP» w < 0) ∧
    (∀ p ∈ Ioi (0 : ℝ), deriv F.«λR» p < 0) ∧
    deriv F.diffGap 0 < 0 ∧
    (∃! zStar : ℝ × ℝ, IsInteriorEquilibrium F 1 zStar) ∧
    (∀ zStar : ℝ × ℝ, IsInteriorEquilibrium F 1 zStar →
      (interiorJacobian F 1 zStar).det < 0 ∧ ¬ ODE.IsLyapunovStable (reducedField F 1) zStar ∧
      ∃ (z₀ : ℝ × ℝ) (z : ℝ → ℝ × ℝ), 0 < z₀.1 ∧ 0 < z₀.2 ∧
        ODE.IsGlobalForwardODESol (reducedField F 1) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z ∧
        (∀ t ≥ (0 : ℝ), 0 < (z t).1 ∧ 0 < (z t).2) ∧
        (∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ R) ∧
        Tendsto z atTop (𝓝 (0, 0)) ∧ ¬ Tendsto z atTop (𝓝 zStar)) := by
  intro F
  have hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0) :=
    (contDiffOn_affine_inv (1 / 8) 0).congr fun w _ ↦ uef_p₁_eq w
  have hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0) :=
    (contDiffOn_affine_inv (1 / 2) (1 / 4)).congr fun w _ ↦ uef_p₂_eq w
  have hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0) :=
    (contDiffOn_affine_inv 1 0).congr fun w _ ↦ uef_lamP_eq w
  have hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0) :=
    (contDiffOn_affine_inv (1 / 10) (1 / 2)).congr fun p _ ↦ uef_lamR_eq p
  have hneg_w : ∀ w ∈ Ioi (0 : ℝ), deriv F.p₁ w < 0 ∧ deriv F.p₂ w < 0 ∧ deriv F.«λP» w < 0 :=
    fun w hw ↦ by
      have hw0 : 0 < w := hw
      rw [(uef_hasDerivAt_p₁ hw0.le).deriv, (uef_hasDerivAt_p₂ hw0.le).deriv,
        (uef_hasDerivAt_lamP hw0.le).deriv]
      exact ⟨div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith)),
        div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith)),
        div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith))⟩
  have hneg_p : ∀ p ∈ Ioi (0 : ℝ), deriv F.«λR» p < 0 := fun p hp ↦ by
    have hp0 : 0 < p := hp
    rw [(uef_hasDerivAt_lamR hp0.le).deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith))
  have hΔ0 : deriv F.diffGap 0 < 0 := by
    rw [show F.diffGap = fun t ↦ F.p₂ t - F.p₁ t from funext (LineageFeedback.diffGap_apply F),
      ((uef_hasDerivAt_p₂ le_rfl).fun_sub (uef_hasDerivAt_p₁ le_rfl)).deriv]
    norm_num
  have hdom : ∀ w ∈ Ioi (0 : ℝ),
      -deriv F.«λR» (ratioCurve F 1 w) * ratioCurveDeriv F 1 w < -1 * deriv F.diffGap w :=
    fun w hw ↦ by
      have hw_pos : 0 < w := hw
      have hP_val : ratioCurve F 1 w = w * (1 + w) := by
        rw [ratioCurve_apply, uef_lamP_eq, zero_add]; field_simp [show 1 + w ≠ 0 by linarith]
      have hP_pos : 0 < ratioCurve F 1 w := by rw [hP_val]; positivity
      have hP'_val : ratioCurveDeriv F 1 w = 1 + 2 * w := by
        rw [ratioCurveDeriv_apply, (uef_hasDerivAt_lamP hw_pos.le).deriv, uef_lamP_eq, zero_add]
        field_simp [show 1 + w ≠ 0 by linarith]; ring
      have hlamR_d : deriv F.«λR» (ratioCurve F 1 w) = -(1 / 10) / (1 + w + w ^ 2) ^ 2 := by
        rw [(uef_hasDerivAt_lamR hP_pos.le).deriv, hP_val]; ring_nf
      have hΔ_d : deriv F.diffGap w = -(3 / 8) / (1 + w) ^ 2 := by
        rw [show F.diffGap = fun t ↦ F.p₂ t - F.p₁ t from funext (LineageFeedback.diffGap_apply F),
          ((uef_hasDerivAt_p₂ hw_pos.le).fun_sub (uef_hasDerivAt_p₁ hw_pos.le)).deriv]; ring
      rw [hlamR_d, hP'_val, hΔ_d,
        show -(-(1 / 10) / (1 + w + w ^ 2) ^ 2) * (1 + 2 * w) =
          (1 + 2 * w) / (10 * (1 + w + w ^ 2) ^ 2) by
          field_simp [show 1 + w + w ^ 2 ≠ 0 by positivity],
        show -1 * (-(3 / 8) / (1 + w) ^ 2) = 3 / (8 * (1 + w) ^ 2) by
          field_simp [show 1 + w ≠ 0 by positivity],
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have hw4 : 0 ≤ w ^ 4 := pow_nonneg hw_pos.le 4; nlinarith [sq_nonneg w]
  refine ⟨hp₁_c1, hp₂_c1, hlamP_c1, hlamR_c1, hneg_w, hneg_p, hΔ0,
    uniqueEquilFeedback_existsUnique_interiorEquilibrium, fun zStar hzStar ↦ ?_⟩
  have hlamP_pos : 0 < F.«λP» zStar.2 := by
    have hz2 : 0 < zStar.2 := hzStar.2.1; rw [uef_lamP_eq, zero_add]; positivity
  obtain ⟨hdet, hns⟩ := interiorEquilibrium_saddle_of_slopeDominance one_pos hzStar hlamP_pos
    hp₁_c1 hp₂_c1 hlamP_c1 hlamR_c1 (hdom zStar.2 hzStar.2.1)
  have hstab := uniqueEquilFeedback_extinction_regime.2.2.2
  obtain ⟨r₁, hr₁, hbound⟩ := hstab.isLyapunovStable.norm_lt_of_global one_pos
  obtain ⟨r₂, hr₂, hattr⟩ := hstab.2
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let z₀ : ℝ × ℝ := (r / 2, r / 2)
  have hz₀_pos : 0 < r / 2 := half_pos hr
  obtain ⟨z, hz, -, hz_pos, -⟩ := existsUnique_globalForwardODESol_reducedField (F := F) zero_le_one
    (z₀ := z₀) ⟨hz₀_pos.le, hz₀_pos.le⟩
  have hz_ext : ODE.IsGlobalForwardODESol (reducedFieldOriginExt F 1) univ (z 0) z := by
    rw [hz.apply_zero]; exact isGlobalForwardODESol_reducedFieldOriginExt hz
  have hz₀_norm : ‖z 0 - (0, 0)‖ = r / 2 := by
    rw [hz.apply_zero, Prod.mk_zero_zero, sub_zero]
    change max |r / 2| |r / 2| = r / 2
    rw [abs_of_pos hz₀_pos, max_self]
  have hlt1 : ‖z 0 - (0, 0)‖ < r₁ := by rw [hz₀_norm]; linarith [min_le_left r₁ r₂]
  have hlt2 : ‖z 0 - (0, 0)‖ < r₂ := by rw [hz₀_norm]; linarith [min_le_right r₁ r₂]
  have hlim0 : Tendsto z atTop (𝓝 (0, 0)) := hattr z hz_ext hlt2
  have hbd : ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ 1 := fun t ht ↦ by
    have h := hbound z hz_ext hlt1 t ht
    rw [Prod.mk_zero_zero, sub_zero] at h; exact h.le
  have hnot_lim : ¬ Tendsto z atTop (𝓝 zStar) := fun hlimS ↦ by
    have heq : ((0, 0) : ℝ × ℝ) = zStar := tendsto_nhds_unique hlim0 hlimS
    have h0 : (0 : ℝ) = zStar.1 := congrArg Prod.fst heq
    linarith [hzStar.1]
  exact ⟨hdet, hns, z₀, z, hz₀_pos, hz₀_pos, hz, hz_pos hz₀_pos hz₀_pos, ⟨1, hbd⟩, hlim0, hnot_lim⟩

end GlobalConvergenceCounterexample

/-! ### Section 3: Repaired Global Convergence Theorem -/

section RepairedGlobalConvergence

private lemma continuousOn_slopeReductionR {F : LineageFeedback} [IsStandingFeedback F] {δ : ℝ}
    (hδ : 0 < δ) (hlamP_pos : ∀ w ∈ Ici (0 : ℝ), 0 < F.«λP» w) :
    ContinuousOn (slopeReductionR F δ) (Ici 0) := by
  have hΔ : ContinuousOn F.diffGap (Ici 0) :=
    ((IsStandingFeedback.continuousOn_p₂ (F := F)).sub
      (IsStandingFeedback.continuousOn_p₁ (F := F))).congr
      fun w _ ↦ (LineageFeedback.diffGap_apply F w).symm
  have hP : ContinuousOn (ratioCurve F δ) (Ici 0) :=
    ((continuousOn_const.mul continuousOn_id).div (IsStandingFeedback.«continuousOn_λP» (F := F))
      fun w hw ↦ (hlamP_pos w hw).ne').congr fun w _ ↦ (ratioCurve_apply F δ w).symm
  have hP_nn : MapsTo (ratioCurve F δ) (Ici 0) (Ici 0) := fun w hw ↦ by
    rw [mem_Ici, ratioCurve_apply]; exact div_nonneg (mul_nonneg hδ.le hw) (hlamP_pos w hw).le
  exact ((continuousOn_const.mul hΔ).sub
    ((IsStandingFeedback.«continuousOn_λR» (F := F)).comp hP hP_nn)).congr
    fun w _ ↦ (slopeReductionR_apply F δ w).symm

private lemma diffGap_nonneg_zero {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] : 0 ≤ F.diffGap 0 := by
  have hcont : ContinuousOn F.diffGap (Ici 0) :=
    ((IsStandingFeedback.continuousOn_p₂ (F := F)).sub
      (IsStandingFeedback.continuousOn_p₁ (F := F))).congr
      fun w _ ↦ (LineageFeedback.diffGap_apply F w).symm
  have hanti : AntitoneOn F.diffGap (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · rw [interior_Ici] at hw
      have hp₁ := (IsCompensatoryFeedback.differentiableOn_p₁ (F := F) w hw).differentiableAt
        (Ioi_mem_nhds hw)
      have hp₂ := (IsCompensatoryFeedback.differentiableOn_p₂ (F := F) w hw).differentiableAt
        (Ioi_mem_nhds hw)
      rw [show F.diffGap = fun t ↦ F.p₂ t - F.p₁ t from funext (LineageFeedback.diffGap_apply F)]
      exact (hp₂.sub hp₁).differentiableWithinAt
    · rw [interior_Ici] at hw
      exact (IsCompensatoryFeedback.deriv_diffGap_neg' (F := F) w hw).le
  exact (IsCompensatoryFeedback.diffGap_pos' (F := F) 1 zero_lt_one).le.trans
    (hanti le_rfl zero_le_one zero_le_one)

private lemma exists_subsolution_init {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] {δ : ℝ} {z₀ zStar : ℝ × ℝ}
    (hδ : 0 < δ) (hlamP_pos : 0 < F.«λP» 0) (hgrowth : dpCrit F δ < F.renewalBias)
    (hz₀₁ : 0 < z₀.1) (hz₀₂ : 0 < z₀.2) (hzS₁ : 0 < zStar.1) (hzS₂ : 0 < zStar.2) :
    ∃ zSub₀ : ℝ × ℝ, 0 < zSub₀.1 ∧ 0 < zSub₀.2 ∧
      zSub₀.1 ≤ z₀.1 ∧ zSub₀.2 ≤ z₀.2 ∧ zSub₀.1 ≤ zStar.1 ∧ zSub₀.2 ≤ zStar.2 ∧
      0 < (reducedField F δ zSub₀).1 ∧ 0 < (reducedField F δ zSub₀).2 := by
  have hΔ0_nn : 0 ≤ F.diffGap 0 := diffGap_nonneg_zero (F := F)
  have hΔ0_le : F.diffGap 0 ≤ 1 := (abs_le.mp (IsStandingFeedback.abs_diffGap_le_one (F := F) 0
    le_rfl)).2
  have hlamR0_nn : 0 ≤ F.«λR» 0 := IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl
  have hgap : δ * F.diffGap 0 < F.«λR» 0 := by
    rw [dpCrit_apply, neg_div, LineageFeedback.renewalBias_def,
      show F.p₁ 0 - F.p₂ 0 = -F.diffGap 0 by rw [LineageFeedback.diffGap_apply]; ring,
      neg_lt_neg_iff, lt_div_iff₀ hδ] at hgrowth
    linarith
  let η : ℝ := (F.«λR» 0 - δ * F.diffGap 0) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  let α : ℝ := (δ + F.«λR» 0 + η) / ((1 + F.diffGap 0) * F.«λP» 0)
  have hden_pos : 0 < (1 + F.diffGap 0) * F.«λP» 0 := by positivity
  have hα : 0 < α := div_pos (by linarith) hden_pos
  let g₁ : ℝ → ℝ := fun w ↦ (F.p₁ w - F.p₂ w) * F.«λP» w * α + F.«λR» (α * w)
  let g₂ : ℝ → ℝ := fun w ↦ (1 - F.p₁ w + F.p₂ w) * F.«λP» w * α - (δ + F.«λR» (α * w))
  have h1d_ne : 1 + F.diffGap 0 ≠ 0 := by linarith
  have hmul : F.«λP» 0 * α = (δ + F.«λR» 0 + η) / (1 + F.diffGap 0) := by
    have hden_ne : (1 + F.diffGap 0) * F.«λP» 0 ≠ 0 := hden_pos.ne'
    dsimp only [α]
    rw [mul_div_assoc', mul_comm (F.«λP» 0), mul_div_mul_right _ _ hlamP_pos.ne']
  have hg₁0 : 0 < g₁ 0 := by
    have h1 : g₁ 0 = (2 - F.diffGap 0) * η / (1 + F.diffGap 0) := by
      dsimp only [g₁]; rw [mul_zero, mul_assoc, hmul,
        show F.p₁ 0 - F.p₂ 0 = -F.diffGap 0 by rw [LineageFeedback.diffGap_apply]; ring]
      rw [eq_div_iff h1d_ne, add_mul, mul_assoc (-F.diffGap 0), div_mul_cancel₀ _ h1d_ne]
      dsimp only [η]; ring
    rw [h1]; exact div_pos (mul_pos (by linarith) hη) (by linarith)
  have hg₂0 : 0 < g₂ 0 := by
    have h2 : g₂ 0 = η := by
      dsimp only [g₂]; rw [mul_zero, mul_assoc, hmul,
        show 1 - F.p₁ 0 + F.p₂ 0 = 1 + F.diffGap 0 by rw [LineageFeedback.diffGap_apply]; ring,
        mul_div_cancel₀ _ h1d_ne]
      ring
    rw [h2]; exact hη
  have hmul_cont : ContinuousOn (fun w : ℝ ↦ α * w) (Ici 0) :=
    continuousOn_const.mul continuousOn_id
  have hmul_maps : MapsTo (fun w : ℝ ↦ α * w) (Ici 0) (Ici 0) := fun w hw ↦ mul_nonneg hα.le hw
  have hlamR_c := (IsStandingFeedback.«continuousOn_λR» (F := F)).comp hmul_cont hmul_maps
  have hg₁_c : ContinuousWithinAt g₁ (Ici 0) 0 :=
    ((((((IsStandingFeedback.continuousOn_p₁ (F := F)).sub
      (IsStandingFeedback.continuousOn_p₂ (F := F))).mul
      (IsStandingFeedback.«continuousOn_λP» (F := F))).mul continuousOn_const).add hlamR_c) 0
      le_rfl)
  have hg₂_c : ContinuousWithinAt g₂ (Ici 0) 0 :=
    ((((((continuousOn_const.sub (IsStandingFeedback.continuousOn_p₁ (F := F))).add
      (IsStandingFeedback.continuousOn_p₂ (F := F))).mul
      (IsStandingFeedback.«continuousOn_λP» (F := F))).mul continuousOn_const).sub
      (continuousOn_const.add hlamR_c)) 0 le_rfl)
  obtain ⟨ε₁, hε₁, hg₁_pos⟩ := Metric.mem_nhdsWithin_iff.mp (hg₁_c.eventually (Ioi_mem_nhds hg₁0))
  obtain ⟨ε₂, hε₂, hg₂_pos⟩ := Metric.mem_nhdsWithin_iff.mp (hg₂_c.eventually (Ioi_mem_nhds hg₂0))
  let wLo : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (min (min z₀.1 zStar.1 / α) (min z₀.2 zStar.2))
  have hwLo : 0 < wLo := lt_min (lt_min (half_pos hε₁) (half_pos hε₂))
    (lt_min (div_pos (lt_min hz₀₁ hzS₁) hα) (lt_min hz₀₂ hzS₂))
  have hwLo_lt₁ : wLo < ε₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₁)
  have hwLo_lt₂ : wLo < ε₂ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε₂)
  have hwLo_mem₁ : wLo ∈ ball (0 : ℝ) ε₁ ∩ Ici 0 :=
    ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hwLo]; exact hwLo_lt₁, hwLo.le⟩
  have hwLo_mem₂ : wLo ∈ ball (0 : ℝ) ε₂ ∩ Ici 0 :=
    ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hwLo]; exact hwLo_lt₂, hwLo.le⟩
  have hαw_le : α * wLo ≤ min z₀.1 zStar.1 := by
    have h := ((min_le_right _ _).trans (min_le_left _ _) : wLo ≤ min z₀.1 zStar.1 / α)
    exact (le_div_iff₀' hα).mp h
  have hw_le : wLo ≤ min z₀.2 zStar.2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(α * wLo, wLo), mul_pos hα hwLo, hwLo, hαw_le.trans (min_le_left _ _),
    hw_le.trans (min_le_left _ _), hαw_le.trans (min_le_right _ _),
    hw_le.trans (min_le_right _ _), ?_, ?_⟩
  · rw [reducedField_fst, show (F.p₁ wLo - F.p₂ wLo) * F.«λP» wLo * (α * wLo) +
      F.«λR» (α * wLo) * wLo = wLo * g₁ wLo by dsimp only [g₁]; ring]
    exact mul_pos hwLo (hg₁_pos hwLo_mem₁)
  · rw [reducedField_snd, show (1 - F.p₁ wLo + F.p₂ wLo) * F.«λP» wLo * (α * wLo) -
      (δ + F.«λR» (α * wLo)) * wLo = wLo * g₂ wLo by dsimp only [g₂]; ring]
    exact mul_pos hwLo (hg₂_pos hwLo_mem₂)

private lemma exists_supersolution_init {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] {δ : ℝ} {z₀ zStar : ℝ × ℝ}
    (hlamR_anti : AntitoneOn F.«λR» (Ici 0)) (hδ : 0 < δ)
    (hlamP_pos : ∀ w ∈ Ici (0 : ℝ), 0 < F.«λP» w)
    (hzStar : IsInteriorEquilibrium F δ zStar)
    (huniq : ∀ z : ℝ × ℝ, IsInteriorEquilibrium F δ z → z = zStar)
    (hr_pos : ∃ w₁ > zStar.2, 0 < slopeReductionR F δ w₁)
    (hz₀₁ : 0 < z₀.1) :
    ∃ zSup₀ : ℝ × ℝ, 0 < zSup₀.1 ∧ 0 < zSup₀.2 ∧
      z₀.1 ≤ zSup₀.1 ∧ z₀.2 ≤ zSup₀.2 ∧ zStar.1 ≤ zSup₀.1 ∧ zStar.2 ≤ zSup₀.2 ∧
      (reducedField F δ zSup₀).1 < 0 ∧ (reducedField F δ zSup₀).2 < 0 := by
  have hr_cont := continuousOn_slopeReductionR (F := F) hδ hlamP_pos
  obtain ⟨w₁, hw₁_gt, hr₁_pos⟩ := hr_pos
  have hr_gt : ∀ w > zStar.2, 0 < slopeReductionR F δ w := fun w hw ↦ by
    by_contra hle; push Not at hle
    have hex_root : ∃ w' > zStar.2, slopeReductionR F δ w' = 0 := by
      rcases le_total w w₁ with hww₁ | hw₁w
      · obtain ⟨w', hw'_mem, hw'_root⟩ := intermediate_value_Icc hww₁
          (hr_cont.mono fun t ht ↦ (hzStar.2.1.trans hw).le.trans ht.1) ⟨hle, hr₁_pos.le⟩
        exact ⟨w', hw.trans_le hw'_mem.1, hw'_root⟩
      · obtain ⟨w', hw'_mem, hw'_root⟩ := intermediate_value_Icc' hw₁w
          (hr_cont.mono fun t ht ↦ (hzStar.2.1.trans hw₁_gt).le.trans ht.1) ⟨hle, hr₁_pos.le⟩
        exact ⟨w', hw₁_gt.trans_le hw'_mem.1, hw'_root⟩
    obtain ⟨w', hw'_gt, hw'_root⟩ := hex_root
    have hw'_pos : 0 < w' := hzStar.2.1.trans hw'_gt
    have heq' : IsInteriorEquilibrium F δ (ratioCurve F δ w', w') :=
      (isInteriorEquilibrium_iff_slopeReductionR hδ (hlamP_pos w' hw'_pos.le)).mpr
        ⟨hw'_pos, rfl, hw'_root⟩
    have hsame : w' = zStar.2 := congrArg Prod.snd (huniq _ heq')
    linarith
  obtain ⟨M_P, hM_P⟩ := IsStandingFeedback.«bdd_λP» (F := F)
  have hMP_pos : 0 < M_P := lt_of_lt_of_le (hlamP_pos 0 le_rfl) (hM_P 0 le_rfl)
  let M₁ : ℝ := max z₀.1 zStar.1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hz₀₁ (le_max_left _ _)
  let wHi : ℝ := max zStar.2 (max z₀.2 (2 * M_P / δ * M₁ + 1)) + 1
  have hwHi_gtS : zStar.2 < wHi := by
    dsimp only [wHi]; linarith [le_max_left zStar.2 (max z₀.2 (2 * M_P / δ * M₁ + 1))]
  have hwHi_pos : 0 < wHi := hzStar.2.1.trans hwHi_gtS
  have hwHi_ge0 : z₀.2 ≤ wHi := by
    dsimp only [wHi]
    linarith [(le_max_left z₀.2 (2 * M_P / δ * M₁ + 1)).trans (le_max_right zStar.2 _)]
  have hwHi_large : 2 * M_P / δ * M₁ < wHi := by
    dsimp only [wHi]
    linarith [(le_max_right z₀.2 (2 * M_P / δ * M₁ + 1)).trans (le_max_right zStar.2 _)]
  have hr_wHi : 0 < slopeReductionR F δ wHi := hr_gt wHi hwHi_gtS
  let PHi : ℝ := ratioCurve F δ wHi
  have hPHi_pos : 0 < PHi := by
    dsimp only [PHi]; rw [ratioCurve_apply]
    exact div_pos (mul_pos hδ hwHi_pos) (hlamP_pos wHi hwHi_pos.le)
  let ψ : ℝ → ℝ := fun p ↦ (reducedField F δ (p, wHi)).2
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    (((continuousOn_const (c := (1 - F.p₁ wHi + F.p₂ wHi) * F.«λP» wHi)).mul continuousOn_id).sub
      (((continuousOn_const (c := δ)).add (IsStandingFeedback.«continuousOn_λR» (F := F))).mul
        (continuousOn_const (c := wHi)))).congr fun p _ ↦ (reducedField_snd F δ (p, wHi))
  have hψ0 : ψ 0 < 0 := by
    dsimp only [ψ]; rw [reducedField_snd, mul_zero, zero_sub]
    exact neg_neg_of_pos (mul_pos (by linarith [IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl])
      hwHi_pos)
  have hψP : 0 < ψ PHi := by
    have hmul : F.«λP» wHi * PHi = δ * wHi := by
      dsimp only [PHi]; rw [ratioCurve_apply]; field_simp [(hlamP_pos wHi hwHi_pos.le).ne']
    have hψ_eq : ψ PHi = wHi * slopeReductionR F δ wHi := by
      dsimp only [ψ]; rw [reducedField_snd, slopeReductionR_apply, LineageFeedback.diffGap_apply]
      linear_combination (1 - F.p₁ wHi + F.p₂ wHi) * hmul
    rw [hψ_eq]; exact mul_pos hwHi_pos hr_wHi
  obtain ⟨p₀, hp₀_mem, hp₀_zero⟩ := intermediate_value_Icc hPHi_pos.le
    (hψ_cont.mono Icc_subset_Ici_self) ⟨hψ0.le, hψP.le⟩
  have hp₀_pos : 0 < p₀ := lt_of_le_of_ne hp₀_mem.1 fun h ↦ by rw [← h] at hp₀_zero; linarith
  have hp₀_ltP : p₀ < PHi := lt_of_le_of_ne hp₀_mem.2 fun h ↦ by rw [h] at hp₀_zero; linarith
  have hp₀_gtM₁ : M₁ < p₀ := by
    have h1 : (1 - F.p₁ wHi + F.p₂ wHi) * F.«λP» wHi * p₀ = (δ + F.«λR» p₀) * wHi := by
      dsimp only [ψ] at hp₀_zero; rw [reducedField_snd] at hp₀_zero; linarith
    have h2 : δ * wHi ≤ (δ + F.«λR» p₀) * wHi := by
      nlinarith [IsStandingFeedback.«λR_nonneg» (F := F) p₀ hp₀_pos.le]
    have hΔ_le : F.diffGap wHi ≤ 1 :=
      (abs_le.mp (IsStandingFeedback.abs_diffGap_le_one (F := F) wHi hwHi_pos.le)).2
    have h3 : (1 - F.p₁ wHi + F.p₂ wHi) * F.«λP» wHi ≤ 2 * M_P := by
      have h12 : 1 - F.p₁ wHi + F.p₂ wHi = 1 + F.diffGap wHi := by
        rw [LineageFeedback.diffGap_apply]; ring
      rw [h12]
      nlinarith [hM_P wHi hwHi_pos.le, hlamP_pos wHi hwHi_pos.le,
        IsCompensatoryFeedback.diffGap_pos' (F := F) wHi hwHi_pos]
    have h4 : 2 * M_P * M₁ < δ * wHi := by
      have := mul_lt_mul_of_pos_left hwHi_large hδ
      rwa [show δ * (2 * M_P / δ * M₁) = 2 * M_P * M₁ by field_simp [hδ.ne']] at this
    nlinarith
  have hfst_neg : (reducedField F δ (p₀, wHi)).1 < 0 := by
    have hsum := reducedField_fst_add_snd F δ (p₀, wHi)
    have hsnd0 : (reducedField F δ (p₀, wHi)).2 = 0 := hp₀_zero
    have hmul_lt : F.«λP» wHi * p₀ < δ * wHi := by
      have h := mul_lt_mul_of_pos_left hp₀_ltP (hlamP_pos wHi hwHi_pos.le)
      dsimp only [PHi] at h; rw [ratioCurve_apply] at h
      rwa [mul_div_cancel₀ _ (hlamP_pos wHi hwHi_pos.le).ne'] at h
    linarith
  have hψ_strictMono : StrictMonoOn ψ (Ici 0) := fun a ha b hb hab ↦ by
    dsimp only [ψ]; rw [reducedField_snd, reducedField_snd]
    have hcoef_pos : 0 < (1 - F.p₁ wHi + F.p₂ wHi) * F.«λP» wHi := by
      have h12 : 1 - F.p₁ wHi + F.p₂ wHi = 1 + F.diffGap wHi := by
        rw [LineageFeedback.diffGap_apply]; ring
      rw [h12]
      exact mul_pos (by linarith [IsCompensatoryFeedback.diffGap_pos' (F := F) wHi hwHi_pos])
        (hlamP_pos wHi hwHi_pos.le)
    have hR_le : F.«λR» b ≤ F.«λR» a := hlamR_anti ha hb hab.le
    nlinarith [mul_lt_mul_of_pos_left hab hcoef_pos]
  have hfst_cont : ContinuousAt (fun p : ℝ ↦ (reducedField F δ (p, wHi)).1) p₀ :=
    ((((continuousOn_const (c := (F.p₁ wHi - F.p₂ wHi) * F.«λP» wHi)).mul continuousOn_id).add
      ((IsStandingFeedback.«continuousOn_λR» (F := F)).mul (continuousOn_const (c := wHi)))).congr
      fun p _ ↦ reducedField_fst F δ (p, wHi)).continuousAt (Ici_mem_nhds hp₀_pos)
  obtain ⟨r, hr_pos', hr_neg⟩ :=
    Metric.mem_nhds_iff.mp (hfst_cont.eventually (Iio_mem_nhds hfst_neg))
  let δp : ℝ := min (r / 2) ((p₀ - M₁) / 2)
  have hδp : 0 < δp := lt_min (half_pos hr_pos') (half_pos (sub_pos.mpr hp₀_gtM₁))
  let pHi : ℝ := p₀ - δp
  have hpHi_gtM₁ : M₁ < pHi := by dsimp only [pHi]; linarith [min_le_right (r / 2) ((p₀ - M₁) / 2)]
  have hpHi_pos : 0 < pHi := hM₁_pos.trans hpHi_gtM₁
  have hpHi_lt : pHi < p₀ := by dsimp only [pHi]; linarith
  have hpHi_ball : pHi ∈ ball p₀ r := by
    rw [mem_ball, Real.dist_eq, show pHi - p₀ = -δp by dsimp only [pHi]; ring, abs_neg,
      abs_of_pos hδp]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos')
  exact ⟨(pHi, wHi), hpHi_pos, hwHi_pos, (le_max_left z₀.1 zStar.1).trans hpHi_gtM₁.le, hwHi_ge0,
    (le_max_right z₀.1 zStar.1).trans hpHi_gtM₁.le, hwHi_gtS.le, hr_neg hpHi_ball,
    by rw [← hp₀_zero]; exact hψ_strictMono hpHi_pos.le hp₀_pos.le hpHi_lt⟩

/-- **Repaired global convergence theorem (`thm:global_convergence`, repaired)**: under standing
and compensatory feedback with antitone `λ_P, λ_R` on `[0, ∞)`, positive `δ` and `λ_P` on
`[0, ∞)`, growth regime `Δp_crit < Δp`, a unique interior equilibrium `zStar`, and positivity of
`slopeReductionR F δ` somewhere past `zStar.2`, every global forward ODE solution starting in
`(0, ∞)²` converges to `zStar` as `t → ∞` and is uniformly bounded on `[0, ∞)`. -/
theorem global_convergence_of_growth_regime {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] {δ : ℝ} {zStar : ℝ × ℝ}
    (hlamP_anti : AntitoneOn F.«λP» (Ici 0)) (hlamR_anti : AntitoneOn F.«λR» (Ici 0))
    (hδ : 0 < δ) (hlamP_pos : ∀ w ∈ Ici (0 : ℝ), 0 < F.«λP» w)
    (hgrowth : dpCrit F δ < F.renewalBias)
    (hzStar : IsInteriorEquilibrium F δ zStar)
    (huniq : ∀ z : ℝ × ℝ, IsInteriorEquilibrium F δ z → z = zStar)
    (hr_pos : ∃ w₁ > zStar.2, 0 < slopeReductionR F δ w₁)
    {z₀ : ℝ × ℝ} (hz₀₁ : 0 < z₀.1) (hz₀₂ : 0 < z₀.2) {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z) :
    Tendsto z atTop (𝓝 zStar) ∧ ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ R := by
  obtain ⟨zSub₀, hSub₁, hSub₂, hSub_le0₁, hSub_le0₂, hSub_leS₁, hSub_leS₂, hSub_f₁, hSub_f₂⟩ :=
    exists_subsolution_init hδ (hlamP_pos 0 le_rfl) hgrowth hz₀₁ hz₀₂ hzStar.1 hzStar.2.1
  obtain ⟨zSup₀, hSup₁, hSup₂, h0_leSup₁, h0_leSup₂, hS_leSup₁, hS_leSup₂, hSup_f₁, hSup_f₂⟩ :=
    exists_supersolution_init hlamR_anti hδ hlamP_pos hzStar huniq hr_pos hz₀₁
  obtain ⟨zSub, hzSub, -, -, -⟩ :=
    existsUnique_globalForwardODESol_reducedField (F := F) hδ.le ⟨hSub₁.le, hSub₂.le⟩
  obtain ⟨zSup, hzSup, -, -, -⟩ :=
    existsUnique_globalForwardODESol_reducedField (F := F) hδ.le ⟨hSup₁.le, hSup₂.le⟩
  have hconst : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
      zStar (fun _ ↦ zStar) :=
    isGlobalForwardODESol_const_of_eq_zero ⟨hzStar.1.le, hzStar.2.1.le⟩ hzStar.2.2
  have hSub_leS : ∀ t ≥ (0 : ℝ), (zSub t).1 ≤ zStar.1 ∧ (zSub t).2 ≤ zStar.2 :=
    reducedField_comparison hlamP_anti hlamR_anti hzSub hconst hSub_leS₁ hSub_leS₂
  obtain ⟨z_inf, -, hge₁, hge₂, hlim_sub, heq_inf⟩ := tendsto_of_monotone_bddAbove_reducedField
    hlamP_anti hlamR_anti hzSub hSub_f₁ hSub_f₂ hSub_leS
  have hz_inf_eq : z_inf = zStar :=
    huniq z_inf ⟨hSub₁.trans_le hge₁, hSub₂.trans_le hge₂, heq_inf⟩
  rw [hz_inf_eq] at hlim_sub
  have hS_leSup : ∀ t ≥ (0 : ℝ), zStar.1 ≤ (zSup t).1 ∧ zStar.2 ≤ (zSup t).2 :=
    reducedField_comparison hlamP_anti hlamR_anti hconst hzSup hS_leSup₁ hS_leSup₂
  obtain ⟨z_sup, -, -, -, hlim_sup, heq_sup⟩ := tendsto_of_antitone_reducedField
    hlamP_anti hlamR_anti hzSup hSup_f₁ hSup_f₂
  have hz_sup₁ : zStar.1 ≤ z_sup.1 := ge_of_tendsto (continuous_fst.continuousAt.tendsto.comp
    hlim_sup) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hS_leSup t ht).1)
  have hz_sup₂ : zStar.2 ≤ z_sup.2 := ge_of_tendsto (continuous_snd.continuousAt.tendsto.comp
    hlim_sup) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hS_leSup t ht).2)
  have hz_sup_eq : z_sup = zStar :=
    huniq z_sup ⟨hzStar.1.trans_le hz_sup₁, hzStar.2.1.trans_le hz_sup₂, heq_sup⟩
  rw [hz_sup_eq] at hlim_sup
  have hcmp_lo := reducedField_comparison hlamP_anti hlamR_anti hzSub hz hSub_le0₁ hSub_le0₂
  have hcmp_hi := reducedField_comparison hlamP_anti hlamR_anti hz hzSup h0_leSup₁ h0_leSup₂
  have hlim₁ : Tendsto (fun t ↦ (z t).1) atTop (𝓝 zStar.1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (continuous_fst.continuousAt.tendsto.comp hlim_sub)
      (continuous_fst.continuousAt.tendsto.comp hlim_sup)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcmp_lo t ht).1)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcmp_hi t ht).1)
  have hlim₂ : Tendsto (fun t ↦ (z t).2) atTop (𝓝 zStar.2) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (continuous_snd.continuousAt.tendsto.comp hlim_sub)
      (continuous_snd.continuousAt.tendsto.comp hlim_sup)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcmp_lo t ht).2)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcmp_hi t ht).2)
  obtain ⟨ha₁, ha₂⟩ := antitone_of_reducedField_neg hlamP_anti hlamR_anti hzSup hSup_f₁ hSup_f₂
  refine ⟨hlim₁.prodMk_nhds hlim₂, max zSup₀.1 zSup₀.2, fun t ht ↦ ?_⟩
  have hz1_nn : 0 ≤ (z t).1 := (hz.mem_domain ht).1
  have hz2_nn : 0 ≤ (z t).2 := (hz.mem_domain ht).2
  have hz1_le : (z t).1 ≤ zSup₀.1 := (hcmp_hi t ht).1.trans (hzSup.apply_zero ▸ ha₁ le_rfl ht ht)
  have hz2_le : (z t).2 ≤ zSup₀.2 := (hcmp_hi t ht).2.trans (hzSup.apply_zero ▸ ha₂ le_rfl ht ht)
  change max |(z t).1| |(z t).2| ≤ max zSup₀.1 zSup₀.2
  rw [abs_of_nonneg hz1_nn, abs_of_nonneg hz2_nn]
  exact max_le (hz1_le.trans (le_max_left _ _)) (hz2_le.trans (le_max_right _ _))

/-- Corollary of `global_convergence_of_growth_regime` when `slopeReductionR F δ` crosses `0`
with strictly positive derivative `d > 0` at `zStar.2`. -/
theorem global_convergence_of_deriv_pos {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] {δ d : ℝ} {zStar : ℝ × ℝ}
    (hlamP_anti : AntitoneOn F.«λP» (Ici 0)) (hlamR_anti : AntitoneOn F.«λR» (Ici 0))
    (hδ : 0 < δ) (hlamP_pos : ∀ w ∈ Ici (0 : ℝ), 0 < F.«λP» w)
    (hgrowth : dpCrit F δ < F.renewalBias)
    (hzStar : IsInteriorEquilibrium F δ zStar)
    (huniq : ∀ z : ℝ × ℝ, IsInteriorEquilibrium F δ z → z = zStar)
    (hr_deriv : HasDerivAt (slopeReductionR F δ) d zStar.2) (hd : 0 < d)
    {z₀ : ℝ × ℝ} (hz₀₁ : 0 < z₀.1) (hz₀₂ : 0 < z₀.2) {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z) :
    Tendsto z atTop (𝓝 zStar) ∧ ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ R := by
  have hr0 : slopeReductionR F δ zStar.2 = 0 :=
    ((isInteriorEquilibrium_iff_slopeReductionR hδ (hlamP_pos zStar.2 hzStar.2.1.le)).mp hzStar).2.2
  have hsl : Tendsto (slope (slopeReductionR F δ) zStar.2) (𝓝[≠] zStar.2) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope.mp hr_deriv
  have hev := (hsl.mono_left (nhdsWithin_mono zStar.2 fun _ hw ↦ (mem_Ioi.mp hw).ne')).eventually
    (Ioi_mem_nhds hd)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let w₁ : ℝ := zStar.2 + ε / 2
  have hw₁_gt : zStar.2 < w₁ := by dsimp [w₁]; linarith
  have hw₁_mem : w₁ ∈ ball zStar.2 ε ∩ Ioi zStar.2 :=
    ⟨by rw [mem_ball, Real.dist_eq, show w₁ - zStar.2 = ε / 2 by dsimp [w₁]; ring,
      abs_of_pos (half_pos hε)]; exact half_lt_self hε, hw₁_gt⟩
  have hslope_pos : 0 < slope (slopeReductionR F δ) zStar.2 w₁ := hsub hw₁_mem
  rw [slope_def_field, hr0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hw₁_gt)] at hslope_pos
  exact global_convergence_of_growth_regime hlamP_anti hlamR_anti hδ hlamP_pos hgrowth hzStar huniq
    ⟨w₁, hw₁_gt, hslope_pos⟩ hz₀₁ hz₀₂ hz

private lemma tendsto_of_hasDerivAt_nonneg_bdd {f : ℝ → ℝ} {t₀ B : ℝ}
    (hcont : ContinuousOn f (Ici t₀))
    (hderiv : ∀ t > t₀, ∃ d ≥ (0 : ℝ), HasDerivAt f d t)
    (hbdd : ∀ t ≥ t₀, f t ≤ B) :
    ∃ L : ℝ, f t₀ ≤ L ∧ (∀ t ≥ t₀, f t ≤ L) ∧ Tendsto f atTop (𝓝 L) := by
  have hmono : MonotoneOn f (Ici t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici t₀) hcont
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        obtain ⟨_, _, hd⟩ := hderiv t ht
        exact hd.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        obtain ⟨d, hd0, hd⟩ := hderiv t ht
        rwa [hd.deriv])
  have hmono_all : Monotone (fun t : ℝ ↦ f (max t t₀)) := fun _ _ hst ↦
    hmono (le_max_right _ _) (le_max_right _ _) (max_le_max_right t₀ hst)
  have hbd : BddAbove (range fun t : ℝ ↦ f (max t t₀)) :=
    ⟨B, by rintro _ ⟨t, rfl⟩; exact hbdd _ (le_max_right t t₀)⟩
  refine ⟨⨆ t : ℝ, f (max t t₀), by simpa only [max_self] using le_ciSup hbd t₀, fun t ht ↦ ?_,
    (tendsto_atTop_ciSup hmono_all hbd).congr'
      ((eventually_ge_atTop t₀).mono fun t ht ↦ by rw [max_eq_left ht])⟩
  simpa only [max_eq_left ht] using le_ciSup hbd t

private lemma tendsto_of_hasDerivAt_nonpos_bdd {f : ℝ → ℝ} {t₀ A : ℝ}
    (hcont : ContinuousOn f (Ici t₀))
    (hderiv : ∀ t > t₀, ∃ d ≤ (0 : ℝ), HasDerivAt f d t)
    (hbdd : ∀ t ≥ t₀, A ≤ f t) :
    ∃ L : ℝ, L ≤ f t₀ ∧ (∀ t ≥ t₀, L ≤ f t) ∧ Tendsto f atTop (𝓝 L) := by
  obtain ⟨L, h0, hle, hlim⟩ := tendsto_of_hasDerivAt_nonneg_bdd (f := fun t ↦ -f t) (B := -A)
    hcont.neg (fun t ht ↦ by
      obtain ⟨d, hd0, hd⟩ := hderiv t ht; exact ⟨-d, neg_nonneg.mpr hd0, hd.neg⟩)
    (fun t ht ↦ neg_le_neg (hbdd t ht))
  exact ⟨-L, by linarith, fun t ht ↦ by linarith [hle t ht], by
    simpa only [neg_neg] using hlim.neg⟩

private lemma eq_zero_or_eq_zStar_of_reducedField_eq_zero {F : LineageFeedback}
    [IsStandingFeedback F] [IsCompensatoryFeedback F] {δ : ℝ} (hδ : 0 < δ)
    (hlamP_pos : ∀ w ∈ Ici (0 : ℝ), 0 < F.«λP» w) {zStar q : ℝ × ℝ}
    (huniq : ∀ z : ℝ × ℝ, IsInteriorEquilibrium F δ z → z = zStar)
    (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (heq : reducedField F δ q = 0) :
    q = (0, 0) ∨ q = zStar := by
  rcases hq₁.eq_or_lt with h1 | h1
  · rcases hq₂.eq_or_lt with h2 | h2
    · exact Or.inl (Prod.ext h1.symm h2.symm)
    · exfalso
      have hG₂ := congrArg Prod.snd heq
      rw [reducedField_snd, ← h1, mul_zero, zero_sub, Prod.snd_zero] at hG₂
      have hpos : 0 < (δ + F.«λR» 0) * q.2 :=
        mul_pos (by linarith [IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl]) h2
      linarith
  · rcases hq₂.eq_or_lt with h2 | h2
    · exfalso
      have hG₂ := congrArg Prod.snd heq
      rw [reducedField_snd, ← h2, mul_zero, sub_zero, Prod.snd_zero] at hG₂
      have hΔ0 : 0 < F.p₂ 0 - F.p₁ 0 := by
        have hcont : ContinuousOn F.diffGap (Ici 0) :=
          ((IsStandingFeedback.continuousOn_p₂ (F := F)).sub
            (IsStandingFeedback.continuousOn_p₁ (F := F))).congr
            fun w _ ↦ (LineageFeedback.diffGap_apply F w).symm
        have hanti : AntitoneOn F.diffGap (Ici 0) :=
          antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
            (fun w hw ↦ by
              rw [interior_Ici] at hw
              have hp₁ := (IsCompensatoryFeedback.differentiableOn_p₁ (F := F) w
                hw).differentiableAt (Ioi_mem_nhds hw)
              have hp₂ := (IsCompensatoryFeedback.differentiableOn_p₂ (F := F) w
                hw).differentiableAt (Ioi_mem_nhds hw)
              rw [show F.diffGap = fun t ↦ F.p₂ t - F.p₁ t from
                funext (LineageFeedback.diffGap_apply F)]
              exact (hp₂.sub hp₁).differentiableWithinAt)
            (fun w hw ↦ by
              rw [interior_Ici] at hw
              exact (IsCompensatoryFeedback.deriv_diffGap_neg' (F := F) w hw).le)
        have hlt := lt_of_lt_of_le (IsCompensatoryFeedback.diffGap_pos' (F := F) 1 zero_lt_one)
          (hanti le_rfl zero_le_one zero_le_one)
        rwa [LineageFeedback.diffGap_apply] at hlt
      have h12 : 0 < 1 - F.p₁ 0 + F.p₂ 0 := by linarith
      nlinarith [mul_pos (mul_pos h12 (hlamP_pos 0 le_rfl)) h1]
    · exact Or.inr (huniq q ⟨h1, h2, heq⟩)

/-- **Sharp bounded-trajectory global convergence theorem (`thm:global_convergence`, repaired)**:
under standing and compensatory feedback with antitone `λ_P, λ_R` on `[0, ∞)`, positive `δ` and
`λ_P` on `[0, ∞)`, growth regime `Δp_crit < Δp`, and a unique interior equilibrium `zStar`, every
**bounded** global forward ODE solution starting in `(0, ∞)²` converges to `zStar` as `t → ∞`
(without requiring `0 < slopeReductionR F δ w₁` past `zStar.2`). -/
theorem global_convergence_bounded_of_growth_regime {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] {δ : ℝ} {zStar : ℝ × ℝ}
    (hlamP_anti : AntitoneOn F.«λP» (Ici 0)) (hlamR_anti : AntitoneOn F.«λR» (Ici 0))
    (hδ : 0 < δ) (hlamP_pos : ∀ w ∈ Ici (0 : ℝ), 0 < F.«λP» w)
    (hgrowth : dpCrit F δ < F.renewalBias)
    (hzStar : IsInteriorEquilibrium F δ zStar)
    (huniq : ∀ z : ℝ × ℝ, IsInteriorEquilibrium F δ z → z = zStar)
    {z₀ : ℝ × ℝ} (hz₀₁ : 0 < z₀.1) (hz₀₂ : 0 < z₀.2) {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hbdd : ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ R) :
    Tendsto z atTop (𝓝 zStar) := by
  obtain ⟨R, hR⟩ := hbdd
  have hz_pos : ∀ t ≥ (0 : ℝ), 0 < (z t).1 ∧ 0 < (z t).2 :=
    reducedField_openQuadrant_pos_of_sol hz hz₀₁ hz₀₂
  have hbdd_coord : ∀ t ≥ (0 : ℝ), (z t).1 ≤ R ∧ (z t).2 ≤ R := fun t ht ↦ by
    have h1 : |(z t).1| ≤ ‖z t‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have h2 : |(z t).2| ≤ ‖z t‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    exact ⟨(le_abs_self _).trans (h1.trans (hR t ht)), (le_abs_self _).trans (h2.trans (hR t ht))⟩
  by_cases h_below : ∃ T ≥ (0 : ℝ), (z T).1 ≤ zStar.1 ∧ (z T).2 ≤ zStar.2
  · obtain ⟨T, hT, hT₁, hT₂⟩ := h_below
    obtain ⟨zSub₀, hSub₁, hSub₂, hSub_leT₁, hSub_leT₂, hSub_leS₁, hSub_leS₂, hSub_f₁, hSub_f₂⟩ :=
      exists_subsolution_init hδ (hlamP_pos 0 le_rfl) hgrowth (hz_pos T hT).1 (hz_pos T hT).2
        hzStar.1 hzStar.2.1
    obtain ⟨zSub, hzSub, -, -, -⟩ :=
      existsUnique_globalForwardODESol_reducedField (F := F) hδ.le ⟨hSub₁.le, hSub₂.le⟩
    have hconst : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
        zStar (fun _ ↦ zStar) :=
      isGlobalForwardODESol_const_of_eq_zero ⟨hzStar.1.le, hzStar.2.1.le⟩ hzStar.2.2
    have hSub_leS := reducedField_comparison hlamP_anti hlamR_anti hzSub hconst hSub_leS₁ hSub_leS₂
    obtain ⟨z_inf, -, hge₁, hge₂, hlim_sub, heq_inf⟩ := tendsto_of_monotone_bddAbove_reducedField
      hlamP_anti hlamR_anti hzSub hSub_f₁ hSub_f₂ hSub_leS
    rw [huniq z_inf ⟨hSub₁.trans_le hge₁, hSub₂.trans_le hge₂, heq_inf⟩] at hlim_sub
    have hshift := hz.shift hT
    have hcmp_lo := reducedField_comparison hlamP_anti hlamR_anti hzSub hshift hSub_leT₁ hSub_leT₂
    have hcmp_hi := reducedField_comparison hlamP_anti hlamR_anti hshift hconst hT₁ hT₂
    have hlim_shift : Tendsto (fun t ↦ z (t + T)) atTop (𝓝 zStar) :=
      (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (continuous_fst.continuousAt.tendsto.comp hlim_sub) tendsto_const_nhds
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcmp_lo t ht).1)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcmp_hi t ht).1)).prodMk_nhds
      (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (continuous_snd.continuousAt.tendsto.comp hlim_sub) tendsto_const_nhds
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcmp_lo t ht).2)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcmp_hi t ht).2))
    exact (hlim_shift.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).congr
      fun t ↦ by simp only [Function.comp_def, id_eq, neg_add_cancel_right]
  · push Not at h_below
    by_cases h_np : ∃ T ≥ (0 : ℝ), (reducedField F δ (z T)).1 ≤ 0 ∧ (reducedField F δ (z T)).2 ≤ 0
    · obtain ⟨T, hT, hG₁T, hG₂T⟩ := h_np
      obtain ⟨z_inf, hz_inf_mem, -, -, hlim_shift, heq_inf⟩ :=
        tendsto_of_antitone_reducedField_nonpos hlamP_anti hlamR_anti (hz.shift hT) hG₁T hG₂T
      rcases eq_zero_or_eq_zStar_of_reducedField_eq_zero hδ hlamP_pos huniq hz_inf_mem.1
          hz_inf_mem.2 heq_inf with rfl | rfl
      · exfalso
        have hev : ∀ᶠ t in atTop, (z (t + T)).1 < zStar.1 ∧ (z (t + T)).2 < zStar.2 :=
          ((continuous_fst.continuousAt.tendsto.comp hlim_shift).eventually
            (Iio_mem_nhds hzStar.1)).and
          ((continuous_snd.continuousAt.tendsto.comp hlim_shift).eventually
            (Iio_mem_nhds hzStar.2.1))
        obtain ⟨t, ht_lt, ht0⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
        exact absurd ht_lt.2.le (not_le.mpr (h_below (t + T) (by linarith) ht_lt.1.le))
      · exact (hlim_shift.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).congr
          fun t ↦ by simp only [Function.comp_def, id_eq, neg_add_cancel_right]
    · push Not at h_np
      have hd₁ : ∀ {t : ℝ}, 0 < t →
          HasDerivAt (fun s ↦ (z s).1) (reducedField F δ (z t)).1 t := fun {t} ht ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz.hasDerivAt ht)
      have hd₂ : ∀ {t : ℝ}, 0 < t →
          HasDerivAt (fun s ↦ (z s).2) (reducedField F δ (z t)).2 t := fun {t} ht ↦
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz.hasDerivAt ht)
      by_cases h_stay_le : ∀ t ≥ (0 : ℝ), (z t).2 ≤ zStar.2
      · have hz₁_gt : ∀ t ≥ (0 : ℝ), zStar.1 < (z t).1 := fun t ht ↦ by
          by_contra hle; push Not at hle
          exact absurd (h_stay_le t ht) (not_le.mpr (h_below t ht hle))
        have hG₁_neg : ∀ t ≥ (0 : ℝ), (reducedField F δ (z t)).1 < 0 := fun t ht ↦ by
          have h1 : (reducedField F δ (z t)).1 < (reducedField F δ (zStar.1, (z t).2)).1 := by
            rw [reducedField_fst, reducedField_fst,
              show F.p₁ (z t).2 - F.p₂ (z t).2 = -F.diffGap (z t).2 by
                rw [LineageFeedback.diffGap_apply]; ring]
            have hΔ := IsCompensatoryFeedback.diffGap_pos' (F := F) (z t).2 (hz_pos t ht).2
            have hlP := hlamP_pos (z t).2 (hz_pos t ht).2.le
            have hlR := hlamR_anti hzStar.1.le (hz_pos t ht).1.le (hz₁_gt t ht).le
            nlinarith [mul_lt_mul_of_pos_left (hz₁_gt t ht) (mul_pos hΔ hlP),
              mul_le_mul_of_nonneg_right hlR (hz_pos t ht).2.le]
          have h2 := reducedField_fst_mono_snd hlamP_anti δ hzStar.1.le (hz_pos t ht).2.le
            (h_stay_le t ht)
          have h3 : (reducedField F δ zStar).1 = 0 := congrArg Prod.fst hzStar.2.2
          linarith
        obtain ⟨L₁, -, -, hlim₁⟩ := tendsto_of_hasDerivAt_nonpos_bdd (t₀ := 0) (A := zStar.1)
          (continuous_fst.comp_continuousOn hz.continuousOn)
          (fun t ht ↦ ⟨_, (hG₁_neg t ht.le).le, hd₁ ht⟩)
          (fun t ht ↦ (hz₁_gt t ht).le)
        obtain ⟨L₂, hL₂_ge, -, hlim₂⟩ := tendsto_of_hasDerivAt_nonneg_bdd (t₀ := 0) (B := zStar.2)
          (continuous_snd.comp_continuousOn hz.continuousOn)
          (fun t ht ↦ ⟨_, (h_np t ht.le (hG₁_neg t ht.le).le).le, hd₂ ht⟩)
          h_stay_le
        have hlim : Tendsto z atTop (𝓝 (L₁, L₂)) := hlim₁.prodMk_nhds hlim₂
        have heq := tendsto_eq_of_monotone_reducedField hz hlim
        have hL₁_pos : 0 < L₁ := hzStar.1.trans_le (ge_of_tendsto hlim₁ <|
          (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hz₁_gt t ht).le)
        have hL₂_pos : 0 < L₂ := hz₀₂.trans_le (hz.apply_zero ▸ hL₂_ge)
        rwa [huniq (L₁, L₂) ⟨hL₁_pos, hL₂_pos, heq⟩] at hlim
      · push Not at h_stay_le
        obtain ⟨t_up, ht_up0, ht_up⟩ := h_stay_le
        have h_stay_above : ∀ t ≥ t_up, zStar.2 < (z t).2 := fun t ht ↦ by
          by_contra hle; push Not at hle
          let S : Set ℝ := {s : ℝ | s ∈ Icc t_up t ∧ (z s).2 ≤ zStar.2}
          have hS_closed : IsClosed S :=
            (hz.continuousOn.mono fun _ (hs : _ ∈ Icc t_up t) ↦
              ht_up0.trans hs.1).preimage_isClosed_of_isClosed
              isClosed_Icc (isClosed_Iic.preimage continuous_snd)
          let t₁ : ℝ := sInf S
          have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hle⟩
            ⟨t_up, fun _ hs ↦ hs.1.1⟩
          have ht₁_gt : t_up < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
            rw [← heq] at ht₁_mem; linarith [ht₁_mem.2]
          have ht₁_pos : 0 < t₁ := ht_up0.trans_lt ht₁_gt
          have hleft : ∀ s ∈ Ico t_up t₁, zStar.2 < (z s).2 := fun s hs ↦ by
            by_contra hle'; push Not at hle'
            exact absurd (csInf_le (s := S) ⟨t_up, fun _ hs' ↦ hs'.1.1⟩
              ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hle'⟩) (not_le.mpr hs.2)
          have hIco : ∀ᶠ s in 𝓝[<] t₁, s ∈ Ico t_up t₁ := Ico_mem_nhdsLT ht₁_gt
          have hzw_eq : (z t₁).2 = zStar.2 := le_antisymm ht₁_mem.2 <| ge_of_tendsto
            ((continuous_snd.continuousAt.comp
              (hz.hasDerivAt ht₁_pos).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
            (hIco.mono fun s hs ↦ (hleft s hs).le)
          have hz₁_gt : zStar.1 < (z t₁).1 := by
            by_contra hle'; push Not at hle'
            exact absurd ht₁_mem.2 (not_le.mpr (h_below t₁ ht₁_pos.le hle'))
          have hG₂_pos : 0 < (reducedField F δ (z t₁)).2 := by
            have h12 : 0 < 1 - F.p₁ zStar.2 + F.p₂ zStar.2 := by
              linarith [IsCompensatoryFeedback.diffGap_pos (F := F) zStar.2 hzStar.2.1]
            have hlP := hlamP_pos zStar.2 hzStar.2.1.le
            have hlR := hlamR_anti hzStar.1.le (hz_pos t₁ ht₁_pos.le).1.le hz₁_gt.le
            have hG₂_star : (reducedField F δ zStar).2 = 0 := congrArg Prod.snd hzStar.2.2
            rw [reducedField_snd] at hG₂_star ⊢
            rw [hzw_eq]
            nlinarith [mul_lt_mul_of_pos_left hz₁_gt (mul_pos h12 hlP),
              mul_le_mul_of_nonneg_right hlR hzStar.2.1.le]
          have hslope : Tendsto (slope (fun s ↦ (z s).2) t₁) (𝓝[<] t₁)
              (𝓝 (reducedField F δ (z t₁)).2) :=
            (hasDerivAt_iff_tendsto_slope.mp (hd₂ ht₁_pos)).mono_left
              (nhdsWithin_mono _ fun _ hs ↦ (mem_Iio.mp hs).ne)
          obtain ⟨s, hs_pos, hs_lt⟩ := ((hslope.eventually (Ioi_mem_nhds hG₂_pos)).and hIco).exists
          rw [slope_def_field, hzw_eq] at hs_pos
          linarith [div_neg_of_pos_of_neg (sub_pos.mpr (hleft s hs_lt)) (sub_neg.mpr hs_lt.2)]
        have h_not_nn : ∀ t ≥ t_up,
            ¬ (0 ≤ (reducedField F δ (z t)).1 ∧ 0 ≤ (reducedField F δ (z t)).2) := by
          intro t ht ⟨h1, h2⟩
          have ht0 : 0 ≤ t := ht_up0.trans ht
          obtain ⟨z_inf, -, hge₁, hge₂, -, heq_inf⟩ :=
            tendsto_of_monotone_bddAbove_reducedField_nonneg hlamP_anti hlamR_anti
              (hz.shift ht0) (by simpa only [zero_add] using h1) (by simpa only [zero_add] using h2)
              (fun s hs ↦ hbdd_coord (s + t) (by linarith))
          have hinf_eq : z_inf = zStar :=
            huniq z_inf ⟨(hz_pos t ht0).1.trans_le (by simpa only [zero_add] using hge₁),
              (hz_pos t ht0).2.trans_le (by simpa only [zero_add] using hge₂), heq_inf⟩
          have hgt : zStar.2 < z_inf.2 :=
            (h_stay_above t ht).trans_le (by simpa only [zero_add] using hge₂)
          rw [hinf_eq] at hgt; exact lt_irrefl _ hgt
        have hG₁_ne : ∀ t ≥ t_up, (reducedField F δ (z t)).1 ≠ 0 := fun t ht h0 ↦ by
          rcases le_total (reducedField F δ (z t)).2 0 with h2 | h2
          · exact not_le.mpr (h_np t (ht_up0.trans ht) h0.le) h2
          · exact h_not_nn t ht ⟨h0.symm.le, h2⟩
        have hz_cont_up : ContinuousOn z (Ici t_up) :=
          hz.continuousOn.mono fun _ hs ↦ ht_up0.trans hs
        have hG₁_cont : ContinuousOn (fun s ↦ (reducedField F δ (z s)).1) (Ici t_up) :=
          continuous_fst.comp_continuousOn <|
            (continuousOn_reducedField_nonnegQuad F δ).comp hz_cont_up
              fun s hs ↦ hz.mem_domain (ht_up0.trans hs)
        rcases lt_or_gt_of_ne (hG₁_ne t_up le_rfl) with h1_neg | h1_pos
        · have h1_all : ∀ t ≥ t_up, (reducedField F δ (z t)).1 < 0 := fun t ht ↦ by
            by_contra hnn; push Not at hnn
            obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht
              (hG₁_cont.mono fun _ h ↦ h.1) ⟨h1_neg.le, hnn⟩
            exact hG₁_ne s hs.1 hs0
          have h2_all : ∀ t ≥ t_up, 0 < (reducedField F δ (z t)).2 := fun t ht ↦
            h_np t (ht_up0.trans ht) (h1_all t ht).le
          obtain ⟨L₁, -, -, hlim₁⟩ := tendsto_of_hasDerivAt_nonpos_bdd (t₀ := t_up) (A := 0)
            (continuous_fst.comp_continuousOn hz_cont_up)
            (fun t ht ↦ ⟨_, (h1_all t ht.le).le, hd₁ (ht_up0.trans_lt ht)⟩)
            (fun t ht ↦ (hz_pos t (ht_up0.trans ht)).1.le)
          obtain ⟨L₂, hL₂_ge, -, hlim₂⟩ := tendsto_of_hasDerivAt_nonneg_bdd (t₀ := t_up) (B := R)
            (continuous_snd.comp_continuousOn hz_cont_up)
            (fun t ht ↦ ⟨_, (h2_all t ht.le).le, hd₂ (ht_up0.trans_lt ht)⟩)
            (fun t ht ↦ (hbdd_coord t (ht_up0.trans ht)).2)
          dsimp only [Function.comp_apply] at hL₂_ge
          have hlim : Tendsto z atTop (𝓝 (L₁, L₂)) := hlim₁.prodMk_nhds hlim₂
          have heq := tendsto_eq_of_monotone_reducedField hz hlim
          have hmem : (L₁, L₂) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
            (isClosed_Ici.prod isClosed_Ici).mem_of_tendsto hlim <|
              (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hz.mem_domain ht
          rcases eq_zero_or_eq_zStar_of_reducedField_eq_zero hδ hlamP_pos huniq hmem.1 hmem.2 heq
              with h0 | hz_eq
          · exfalso
            have hL₂_eq : L₂ = 0 := congrArg Prod.snd h0
            linarith [hzStar.2.1]
          · exfalso
            have hL₂_eq : L₂ = zStar.2 := congrArg Prod.snd hz_eq
            linarith
        · have h1_all : ∀ t ≥ t_up, 0 < (reducedField F δ (z t)).1 := fun t ht ↦ by
            by_contra hnp; push Not at hnp
            obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht
              (hG₁_cont.mono fun _ h ↦ h.1) ⟨hnp, h1_pos.le⟩
            exact hG₁_ne s hs.1 hs0
          have h2_all : ∀ t ≥ t_up, (reducedField F δ (z t)).2 < 0 := fun t ht ↦ by
            by_contra hnn; push Not at hnn
            exact h_not_nn t ht ⟨(h1_all t ht).le, hnn⟩
          obtain ⟨L₁, hL₁_ge, -, hlim₁⟩ := tendsto_of_hasDerivAt_nonneg_bdd (t₀ := t_up) (B := R)
            (continuous_fst.comp_continuousOn hz_cont_up)
            (fun t ht ↦ ⟨_, (h1_all t ht.le).le, hd₁ (ht_up0.trans_lt ht)⟩)
            (fun t ht ↦ (hbdd_coord t (ht_up0.trans ht)).1)
          obtain ⟨L₂, -, -, hlim₂⟩ := tendsto_of_hasDerivAt_nonpos_bdd (t₀ := t_up) (A := zStar.2)
            (continuous_snd.comp_continuousOn hz_cont_up)
            (fun t ht ↦ ⟨_, (h2_all t ht.le).le, hd₂ (ht_up0.trans_lt ht)⟩)
            (fun t ht ↦ (h_stay_above t ht).le)
          have hlim : Tendsto z atTop (𝓝 (L₁, L₂)) := hlim₁.prodMk_nhds hlim₂
          have heq := tendsto_eq_of_monotone_reducedField hz hlim
          have hL₁_pos : 0 < L₁ := (hz_pos t_up ht_up0).1.trans_le hL₁_ge
          have hL₂_pos : 0 < L₂ := hzStar.2.1.trans_le (ge_of_tendsto hlim₂ <|
            (eventually_ge_atTop t_up).mono fun t ht ↦ (h_stay_above t ht).le)
          rwa [huniq (L₁, L₂) ⟨hL₁_pos, hL₂_pos, heq⟩] at hlim

end RepairedGlobalConvergence

/-! ### Section 4: General Quadratic-Hill (`mᵢ = 2`, `k₁ = k₂`) Global Convergence & Witnesses -/

section QuadraticHillGlobalConvergence

private noncomputable def quadHillCubic (c : HillCoeffs) (δ u : ℝ) : ℝ :=
  δ * (c.pHat₂ - c.pHat₁) * (1 + (c.k₄ * δ / c.«λHatP») ^ 2 * u * (1 + c.k₃ ^ 2 * u) ^ 2) -
    c.«λHatR» * (1 + c.k₂ ^ 2 * u)

private lemma quadHill_slopeReductionR_eq (c : HillCoeffs) {δ : ℝ}
    (hlamP : 0 < c.«λHatP») (hk : c.k₁ = c.k₂)
    (hm₁ : c.m₁ = 2) (hm₂ : c.m₂ = 2) (hm₃ : c.m₃ = 2) (hm₄ : c.m₄ = 2) (w : ℝ) :
    slopeReductionR c.toFeedback δ w = quadHillCubic c δ (w ^ 2) /
      ((1 + c.k₂ ^ 2 * w ^ 2) *
        (1 + (c.k₄ * δ / c.«λHatP») ^ 2 * w ^ 2 * (1 + c.k₃ ^ 2 * w ^ 2) ^ 2)) := by
  have hΔ : c.toFeedback.diffGap w = (c.pHat₂ - c.pHat₁) / (1 + c.k₂ ^ 2 * w ^ 2) := by
    rw [LineageFeedback.diffGap_apply, HillCoeffs.toFeedback_p₁, HillCoeffs.toFeedback_p₂,
      hk, hm₁, hm₂, hillMap_def, hillMap_def, Real.rpow_two, mul_pow, ← sub_div]
  have hP : ratioCurve c.toFeedback δ w = (δ / c.«λHatP») * w * (1 + c.k₃ ^ 2 * w ^ 2) := by
    rw [ratioCurve_apply, HillCoeffs.«toFeedback_λP», hm₃, hillMap_def, Real.rpow_two, mul_pow]
    have hden : 1 + c.k₃ ^ 2 * w ^ 2 ≠ 0 := by positivity
    field_simp [hlamP.ne', hden]
  have hlamR : c.toFeedback.«λR» (ratioCurve c.toFeedback δ w) =
      c.«λHatR» / (1 + (c.k₄ * δ / c.«λHatP») ^ 2 * w ^ 2 * (1 + c.k₃ ^ 2 * w ^ 2) ^ 2) := by
    rw [HillCoeffs.«toFeedback_λR», hm₄, hillMap_def, Real.rpow_two, hP]
    congr 1; ring
  rw [slopeReductionR_apply, hΔ, hlamR, quadHillCubic]
  have hd1 : 1 + c.k₂ ^ 2 * w ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + (c.k₄ * δ / c.«λHatP») ^ 2 * w ^ 2 * (1 + c.k₃ ^ 2 * w ^ 2) ^ 2 ≠ 0 := by
    positivity
  field_simp [hd1, hd2]

private lemma quadHillCubic_factor (c : HillCoeffs) (δ u uStar : ℝ) :
    uStar * quadHillCubic c δ u - u * quadHillCubic c δ uStar = (u - uStar) *
      (δ * (c.pHat₂ - c.pHat₁) * (c.k₄ * δ / c.«λHatP») ^ 2 * c.k₃ ^ 4 * u * uStar * (u + uStar) +
        2 * δ * (c.pHat₂ - c.pHat₁) * (c.k₄ * δ / c.«λHatP») ^ 2 * c.k₃ ^ 2 * u * uStar +
        (c.«λHatR» - δ * (c.pHat₂ - c.pHat₁))) := by
  dsimp [quadHillCubic]; ring

private lemma quadHillCubic_root_unique_and_sign (c : HillCoeffs) [hc : IsAdmissibleHill c] {δ : ℝ}
    (hp : c.pHat₁ < c.pHat₂) (hlamP : 0 < c.«λHatP») (hδ : 0 < δ)
    (hgrowth : dpCrit c.toFeedback δ < c.toFeedback.renewalBias) :
    ∃ uStar > (0 : ℝ), quadHillCubic c δ uStar = 0 ∧
      (∀ u ≥ (0 : ℝ), quadHillCubic c δ u = 0 ↔ u = uStar) ∧
      (∀ u ≥ (0 : ℝ), quadHillCubic c δ u < 0 ↔ u < uStar) ∧
      (∀ u ≥ (0 : ℝ), 0 < quadHillCubic c δ u ↔ uStar < u) := by
  let Δ₀ : ℝ := c.pHat₂ - c.pHat₁
  have hΔ₀ : 0 < Δ₀ := sub_pos.mpr hp
  let β : ℝ := (c.k₄ * δ / c.«λHatP») ^ 2
  have hβ : 0 < β := sq_pos_of_pos (div_pos (mul_pos hc.k₄_pos hδ) hlamP)
  have hD : 0 < c.«λHatR» - δ * Δ₀ := by
    rw [dpCrit_apply, HillCoeffs.«toFeedback_λR_zero», HillCoeffs.toFeedback_renewalBias,
      neg_div, show c.pHat₁ - c.pHat₂ = -Δ₀ by dsimp [Δ₀]; ring, neg_lt_neg_iff,
      lt_div_iff₀ hδ] at hgrowth
    linarith
  let A : ℝ := δ * Δ₀ * β * c.k₃ ^ 4
  let B : ℝ := 2 * δ * Δ₀ * β * c.k₃ ^ 2
  let C : ℝ := δ * Δ₀ * β - c.«λHatR» * c.k₂ ^ 2
  let D : ℝ := c.«λHatR» - δ * Δ₀
  have hA : 0 < A := by dsimp [A]; have := hc.k₃_pos; positivity
  have hB : 0 < B := by dsimp [B]; have := hc.k₃_pos; positivity
  have hQ_poly : ∀ u : ℝ, quadHillCubic c δ u = A * u ^ 3 + B * u ^ 2 + C * u - D := fun u ↦ by
    dsimp [quadHillCubic, A, B, C, D, Δ₀, β]; ring
  have hQ0 : quadHillCubic c δ 0 < 0 := by rw [hQ_poly]; linarith
  let u₁ : ℝ := max 1 ((|C| + D + 1) / A)
  have hu₁_ge1 : 1 ≤ u₁ := le_max_left _ _
  have hu₁_pos : 0 < u₁ := zero_lt_one.trans_le hu₁_ge1
  have hQu₁ : 0 < quadHillCubic c δ u₁ := by
    rw [hQ_poly]
    have hAu₁ : |C| + D + 1 ≤ A * u₁ := (div_le_iff₀' hA).mp (le_max_right _ _)
    have hu₁_sq : u₁ ≤ u₁ ^ 2 := by nlinarith
    have hu₁_cu : u₁ ^ 2 ≤ u₁ ^ 3 := by nlinarith
    have hCu₁ : -|C| * u₁ ≤ C * u₁ := by nlinarith [neg_abs_le C]
    have h1 : (|C| + D + 1) * u₁ ≤ A * u₁ ^ 3 := by
      calc (|C| + D + 1) * u₁ ≤ (A * u₁) * u₁ := mul_le_mul_of_nonneg_right hAu₁ hu₁_pos.le
        _ = A * u₁ ^ 2 := by ring
        _ ≤ A * u₁ ^ 3 := mul_le_mul_of_nonneg_left hu₁_cu hA.le
    nlinarith [mul_nonneg hB.le (sq_nonneg u₁)]
  have hQ_cont : Continuous (quadHillCubic c δ) := by
    have : quadHillCubic c δ = fun u ↦ A * u ^ 3 + B * u ^ 2 + C * u - D := funext hQ_poly
    rw [this]; fun_prop
  obtain ⟨uStar, huStar_mem, huStar_zero⟩ := intermediate_value_Icc hu₁_pos.le
    hQ_cont.continuousOn ⟨hQ0.le, hQu₁.le⟩
  have huStar_pos : 0 < uStar :=
    lt_of_le_of_ne huStar_mem.1 fun h ↦ by rw [← h] at huStar_zero; linarith
  have hfactor : ∀ u ≥ (0 : ℝ), ∃ K > (0 : ℝ), uStar * quadHillCubic c δ u = (u - uStar) * K :=
    fun u hu ↦ by
      have hf := quadHillCubic_factor c δ u uStar
      rw [huStar_zero, mul_zero, sub_zero] at hf
      refine ⟨δ * (c.pHat₂ - c.pHat₁) * (c.k₄ * δ / c.«λHatP») ^ 2 * c.k₃ ^ 4 * u * uStar *
          (u + uStar) +
          2 * δ * (c.pHat₂ - c.pHat₁) * (c.k₄ * δ / c.«λHatP») ^ 2 * c.k₃ ^ 2 * u * uStar +
          (c.«λHatR» - δ * (c.pHat₂ - c.pHat₁)), ?_, hf⟩
      have h1 : 0 ≤ δ * Δ₀ * β * c.k₃ ^ 4 * u * uStar * (u + uStar) := by
        have := hc.k₃_pos; positivity
      have h2 : 0 ≤ 2 * δ * Δ₀ * β * c.k₃ ^ 2 * u * uStar := by
        have := hc.k₃_pos; positivity
      dsimp [Δ₀, β] at h1 h2 hD; linarith
  refine ⟨uStar, huStar_pos, huStar_zero, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨K, hK, hEq⟩ := hfactor u hu
    constructor
    · intro h0; rw [h0, mul_zero] at hEq
      rcases mul_eq_zero.mp hEq.symm with hsub | hK0
      · exact sub_eq_zero.mp hsub
      · exact False.elim (hK.ne' hK0)
    · rintro rfl; exact huStar_zero
  · obtain ⟨K, hK, hEq⟩ := hfactor u hu
    constructor
    · intro hneg
      have hprod : (u - uStar) * K < 0 := hEq ▸ mul_neg_of_pos_of_neg huStar_pos hneg
      have hsub : u - uStar < 0 := by nlinarith
      linarith
    · intro hlt
      have hprod : uStar * quadHillCubic c δ u < 0 :=
        hEq.symm ▸ mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hK
      nlinarith
  · obtain ⟨K, hK, hEq⟩ := hfactor u hu
    constructor
    · intro hpos
      have hprod : 0 < (u - uStar) * K := hEq ▸ mul_pos huStar_pos hpos
      have hsub : 0 < u - uStar := by nlinarith
      linarith
    · intro hgt
      have hprod : 0 < uStar * quadHillCubic c δ u :=
        hEq.symm ▸ mul_pos (sub_pos.mpr hgt) hK
      nlinarith

/-- **General quadratic-Hill existence, uniqueness, and global convergence**: for any admissible
quadratic-Hill parameterization (`m₁ = m₂ = m₃ = m₄ = 2`, `k₁ = k₂`) with `p̂₁ < p̂₂`, `λ̂_P > 0`,
`λ̂_R > 0`, `δ > 0`, and growth regime `Δp_crit < Δp`, the reduced planar ODE admits a unique
interior equilibrium `z* ∈ (0, ∞)²`, and every global forward ODE solution starting in `(0, ∞)²`
converges to `z*` (and is uniformly bounded on `[0, ∞)`). -/
theorem quadHill_existsUnique_and_global_convergence (c : HillCoeffs) [hc : IsAdmissibleHill c]
    {δ : ℝ} (hp : c.pHat₁ < c.pHat₂) (hlamP : 0 < c.«λHatP») (hlamR : 0 < c.«λHatR»)
    (hk : c.k₁ = c.k₂) (hm₁ : c.m₁ = 2) (hm₂ : c.m₂ = 2) (hm₃ : c.m₃ = 2) (hm₄ : c.m₄ = 2)
    (hδ : 0 < δ) (hgrowth : dpCrit c.toFeedback δ < c.toFeedback.renewalBias) :
    (∃! zStar : ℝ × ℝ, IsInteriorEquilibrium c.toFeedback δ zStar) ∧
    (∀ zStar : ℝ × ℝ, IsInteriorEquilibrium c.toFeedback δ zStar →
      ∀ (z₀ : ℝ × ℝ) (z : ℝ → ℝ × ℝ), 0 < z₀.1 → 0 < z₀.2 →
        ODE.IsGlobalForwardODESol (reducedField c.toFeedback δ)
          (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z →
        Tendsto z atTop (𝓝 zStar) ∧ ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ R) := by
  have : IsCompensatoryFeedback c.toFeedback :=
    isCompensatoryFeedback_of_hill_equal_gains c hp hk (hm₁.trans hm₂.symm)
  obtain ⟨uStar, huStar_pos, huStar_zero, hu_eq, _, hu_pos⟩ :=
    quadHillCubic_root_unique_and_sign c hp hlamP hδ hgrowth
  have hden_pos : ∀ w : ℝ, 0 < (1 + c.k₂ ^ 2 * w ^ 2) *
      (1 + (c.k₄ * δ / c.«λHatP») ^ 2 * w ^ 2 * (1 + c.k₃ ^ 2 * w ^ 2) ^ 2) := fun w ↦ by
    positivity
  have hlamP_pos : ∀ w ∈ Ici (0 : ℝ), 0 < c.toFeedback.«λP» w := fun w hw ↦ by
    rw [HillCoeffs.«toFeedback_λP»]; exact hillMap_pos hlamP hc.k₃_pos.le hw
  let wStar : ℝ := Real.sqrt uStar
  have hwStar_pos : 0 < wStar := Real.sqrt_pos.mpr huStar_pos
  have hwStar_sq : wStar ^ 2 = uStar := Real.sq_sqrt huStar_pos.le
  let zStar₀ : ℝ × ℝ := (ratioCurve c.toFeedback δ wStar, wStar)
  have hzStar₀ : IsInteriorEquilibrium c.toFeedback δ zStar₀ :=
    (isInteriorEquilibrium_iff_slopeReductionR hδ (hlamP_pos wStar hwStar_pos.le)).mpr
      ⟨hwStar_pos, rfl, by
        rw [quadHill_slopeReductionR_eq c hlamP hk hm₁ hm₂ hm₃ hm₄, hwStar_sq, huStar_zero,
          zero_div]⟩
  have huniq : ∀ z : ℝ × ℝ, IsInteriorEquilibrium c.toFeedback δ z → z = zStar₀ := fun z hz ↦ by
    obtain ⟨hw_pos, hratio, hr0⟩ :=
      (isInteriorEquilibrium_iff_slopeReductionR hδ (hlamP_pos z.2 hz.2.1.le)).mp hz
    rw [quadHill_slopeReductionR_eq c hlamP hk hm₁ hm₂ hm₃ hm₄,
      div_eq_zero_iff] at hr0
    have hQ0 : quadHillCubic c δ (z.2 ^ 2) = 0 :=
      hr0.resolve_right (hden_pos z.2).ne'
    have hsq : z.2 ^ 2 = wStar ^ 2 := ((hu_eq (z.2 ^ 2) (sq_nonneg _)).mp hQ0).trans hwStar_sq.symm
    have hw_eq : z.2 = wStar := by
      have hdiff : (z.2 - wStar) * (z.2 + wStar) = 0 := by nlinarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · linarith
    exact Prod.ext (by rw [hratio, hw_eq]) hw_eq
  have hr_w1 : 0 < slopeReductionR c.toFeedback δ (wStar + 1) := by
    rw [quadHill_slopeReductionR_eq c hlamP hk hm₁ hm₂ hm₃ hm₄]
    refine div_pos ((hu_pos _ (sq_nonneg _)).mpr ?_) (hden_pos _)
    rw [← hwStar_sq]; nlinarith
  have hlamP_anti : AntitoneOn c.toFeedback.«λP» (Ici 0) :=
    (HillCoeffs.«strictAntiOn_toFeedback_λP» c hlamP).antitoneOn
  have hlamR_anti : AntitoneOn c.toFeedback.«λR» (Ici 0) :=
    (HillCoeffs.«strictAntiOn_toFeedback_λR» c hlamR).antitoneOn
  refine ⟨⟨zStar₀, hzStar₀, huniq⟩, fun zStar hzStar z₀ z hz₀₁ hz₀₂ hz ↦ ?_⟩
  have hsame : zStar = zStar₀ := huniq zStar hzStar
  subst hsame
  exact global_convergence_of_growth_regime hlamP_anti hlamR_anti hδ hlamP_pos hgrowth hzStar₀
    huniq ⟨wStar + 1, by change wStar < wStar + 1; linarith, hr_w1⟩ hz₀₁ hz₀₂ hz

private lemma refHillCoeffs_params :
    refHillCoeffs.pHat₁ = 1 / 5 ∧ refHillCoeffs.pHat₂ = 2 / 5 ∧
    refHillCoeffs.«λHatP» = 1 ∧ refHillCoeffs.«λHatR» = 3 / 10 ∧
    refHillCoeffs.k₁ = 1 / 2 ∧ refHillCoeffs.k₂ = 1 / 2 ∧
    refHillCoeffs.k₃ = 1 / 2 ∧ refHillCoeffs.k₄ = 1 / 2 ∧
    refHillCoeffs.m₁ = 2 ∧ refHillCoeffs.m₂ = 2 ∧
    refHillCoeffs.m₃ = 2 ∧ refHillCoeffs.m₄ = 2 ∧ refDelta = 1 / 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Reference Hill global convergence and `tab:scaling` equilibrium bracket**: `(refHillCoeffs,
refDelta)` admits a unique interior equilibrium `z* ∈ (0, ∞)²` with
`337 / 100 < z*.2 < 338 / 100` (matching `tab:scaling`, `W* ≈ 3.3753`), and every global forward ODE
solution starting in `(0, ∞)²` converges to `z*` (and is uniformly bounded on `[0, ∞)`). -/
theorem refHillCoeffs_existsUnique_and_global_convergence :
    (∃! zStar : ℝ × ℝ, IsInteriorEquilibrium refHillCoeffs.toFeedback refDelta zStar) ∧
    (∀ zStar : ℝ × ℝ, IsInteriorEquilibrium refHillCoeffs.toFeedback refDelta zStar →
      (337 / 100 : ℝ) < zStar.2 ∧ zStar.2 < 338 / 100 ∧
      ∀ (z₀ : ℝ × ℝ) (z : ℝ → ℝ × ℝ), 0 < z₀.1 → 0 < z₀.2 →
        ODE.IsGlobalForwardODESol (reducedField refHillCoeffs.toFeedback refDelta)
          (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z →
        Tendsto z atTop (𝓝 zStar) ∧ ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ R) := by
  obtain ⟨hp₁, hp₂, hP, hR, hk₁, hk₂, hk₃, hk₄, hm₁, hm₂, hm₃, hm₄, hδ⟩ := refHillCoeffs_params
  have hgrowth :
      dpCrit refHillCoeffs.toFeedback refDelta < refHillCoeffs.toFeedback.renewalBias := by
    rw [refHillCoeffs_renewalBias, dpCrit_apply, HillCoeffs.«toFeedback_λR_zero», hR, hδ]
    norm_num
  obtain ⟨huniq, hconv⟩ := quadHill_existsUnique_and_global_convergence refHillCoeffs
    (by rw [hp₁, hp₂]; norm_num) (by rw [hP]; norm_num) (by rw [hR]; norm_num)
    (by rw [hk₁, hk₂]) hm₁ hm₂ hm₃ hm₄ refDelta_pos hgrowth
  obtain ⟨uStar, _, _, hu_eq, hu_neg, hu_pos⟩ := quadHillCubic_root_unique_and_sign refHillCoeffs
    (by rw [hp₁, hp₂]; norm_num) (by rw [hP]; norm_num) refDelta_pos hgrowth
  refine ⟨huniq, fun zStar hzStar ↦ ?_⟩
  have hlamP_pos : 0 < refHillCoeffs.toFeedback.«λP» zStar.2 := by
    rw [HillCoeffs.«toFeedback_λP»]
    exact hillMap_pos (by rw [hP]; norm_num) (by rw [hk₃]; norm_num) hzStar.2.1.le
  have hr0 := ((isInteriorEquilibrium_iff_slopeReductionR refDelta_pos hlamP_pos).mp hzStar).2.2
  rw [quadHill_slopeReductionR_eq refHillCoeffs (by rw [hP]; norm_num) (by rw [hk₁, hk₂])
    hm₁ hm₂ hm₃ hm₄, div_eq_zero_iff] at hr0
  have hQ0 : quadHillCubic refHillCoeffs refDelta (zStar.2 ^ 2) = 0 :=
    hr0.resolve_right (by positivity)
  have hu_eq_z : zStar.2 ^ 2 = uStar := (hu_eq (zStar.2 ^ 2) (sq_nonneg _)).mp hQ0
  have hlo_sq : ((337 / 100 : ℝ) ^ 2) < zStar.2 ^ 2 := by
    rw [hu_eq_z]; refine (hu_neg _ (by norm_num)).mp ?_
    dsimp [quadHillCubic]; rw [hp₁, hp₂, hP, hR, hk₂, hk₃, hk₄, hδ]; norm_num
  have hhi_sq : zStar.2 ^ 2 < ((338 / 100 : ℝ) ^ 2) := by
    rw [hu_eq_z]; refine (hu_pos _ (by norm_num)).mp ?_
    dsimp [quadHillCubic]; rw [hp₁, hp₂, hP, hR, hk₂, hk₃, hk₄, hδ]; norm_num
  have hlo : (337 / 100 : ℝ) < zStar.2 := by nlinarith [hzStar.2.1]
  have hhi : zStar.2 < 338 / 100 := by nlinarith [hzStar.2.1]
  exact ⟨hlo, hhi, hconv zStar hzStar⟩

private lemma cryptHillCoeffs_params :
    cryptHillCoeffs.pHat₁ = 76603 / 1000000 ∧ cryptHillCoeffs.pHat₂ = 222652 / 1000000 ∧
    cryptHillCoeffs.«λHatP» = 5884502 / 1000000 ∧ cryptHillCoeffs.«λHatR» = 39233 / 1000000 ∧
    cryptHillCoeffs.k₁ = 4260 / 1000000 ∧ cryptHillCoeffs.k₂ = 4260 / 1000000 ∧
    cryptHillCoeffs.k₃ = 1549 / 1000000 ∧ cryptHillCoeffs.k₄ = 89821 / 1000000 ∧
    cryptHillCoeffs.m₁ = 2 ∧ cryptHillCoeffs.m₂ = 2 ∧
    cryptHillCoeffs.m₃ = 2 ∧ cryptHillCoeffs.m₄ = 2 ∧ cryptDelta = 1 / 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Calibrated murine intestinal crypt global convergence**: `(cryptHillCoeffs, cryptDelta)`
admits a unique interior equilibrium `z* ∈ (0, ∞)²` with `277 < z*.2 < 279`, and every global
forward ODE solution starting in `(0, ∞)²` converges to `z*` (and is uniformly bounded on
`[0, ∞)`). -/
theorem cryptHillCoeffs_existsUnique_and_global_convergence :
    (∃! zStar : ℝ × ℝ, IsInteriorEquilibrium cryptHillCoeffs.toFeedback cryptDelta zStar) ∧
    (∀ zStar : ℝ × ℝ, IsInteriorEquilibrium cryptHillCoeffs.toFeedback cryptDelta zStar →
      (277 : ℝ) < zStar.2 ∧ zStar.2 < 279 ∧
      ∀ (z₀ : ℝ × ℝ) (z : ℝ → ℝ × ℝ), 0 < z₀.1 → 0 < z₀.2 →
        ODE.IsGlobalForwardODESol (reducedField cryptHillCoeffs.toFeedback cryptDelta)
          (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z →
        Tendsto z atTop (𝓝 zStar) ∧ ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ R) := by
  obtain ⟨hp₁, hp₂, hP, hR, hk₁, hk₂, hk₃, hk₄, hm₁, hm₂, hm₃, hm₄, hδ⟩ := cryptHillCoeffs_params
  have hgrowth :
      dpCrit cryptHillCoeffs.toFeedback cryptDelta < cryptHillCoeffs.toFeedback.renewalBias := by
    rw [cryptHillCoeffs_renewalBias, dpCrit_apply, HillCoeffs.«toFeedback_λR_zero», hR, hδ]
    norm_num
  obtain ⟨huniq, hconv⟩ := quadHill_existsUnique_and_global_convergence cryptHillCoeffs
    (by rw [hp₁, hp₂]; norm_num) (by rw [hP]; norm_num) (by rw [hR]; norm_num)
    (by rw [hk₁, hk₂]) hm₁ hm₂ hm₃ hm₄ cryptDelta_pos hgrowth
  obtain ⟨uStar, _, _, hu_eq, hu_neg, hu_pos⟩ := quadHillCubic_root_unique_and_sign cryptHillCoeffs
    (by rw [hp₁, hp₂]; norm_num) (by rw [hP]; norm_num) cryptDelta_pos hgrowth
  refine ⟨huniq, fun zStar hzStar ↦ ?_⟩
  have hlamP_pos : 0 < cryptHillCoeffs.toFeedback.«λP» zStar.2 := by
    rw [HillCoeffs.«toFeedback_λP»]
    exact hillMap_pos (by rw [hP]; norm_num) (by rw [hk₃]; norm_num) hzStar.2.1.le
  have hr0 := ((isInteriorEquilibrium_iff_slopeReductionR cryptDelta_pos hlamP_pos).mp hzStar).2.2
  rw [quadHill_slopeReductionR_eq cryptHillCoeffs (by rw [hP]; norm_num) (by rw [hk₁, hk₂])
    hm₁ hm₂ hm₃ hm₄, div_eq_zero_iff] at hr0
  have hQ0 : quadHillCubic cryptHillCoeffs cryptDelta (zStar.2 ^ 2) = 0 :=
    hr0.resolve_right (by positivity)
  have hu_eq_z : zStar.2 ^ 2 = uStar := (hu_eq (zStar.2 ^ 2) (sq_nonneg _)).mp hQ0
  have hlo_sq : ((277 : ℝ) ^ 2) < zStar.2 ^ 2 := by
    rw [hu_eq_z]; refine (hu_neg _ (by norm_num)).mp ?_
    dsimp [quadHillCubic]; rw [hp₁, hp₂, hP, hR, hk₂, hk₃, hk₄, hδ]; norm_num
  have hhi_sq : zStar.2 ^ 2 < ((279 : ℝ) ^ 2) := by
    rw [hu_eq_z]; refine (hu_pos _ (by norm_num)).mp ?_
    dsimp [quadHillCubic]; rw [hp₁, hp₂, hP, hR, hk₂, hk₃, hk₄, hδ]; norm_num
  have hlo : (277 : ℝ) < zStar.2 := by nlinarith [hzStar.2.1]
  have hhi : zStar.2 < 279 := by nlinarith [hzStar.2.1]
  exact ⟨hlo, hhi, hconv zStar hzStar⟩

end QuadraticHillGlobalConvergence

attribute [nolint defsWithUnderscore] interiorJacobian

end Papers.arxiv_2603_12713
end
