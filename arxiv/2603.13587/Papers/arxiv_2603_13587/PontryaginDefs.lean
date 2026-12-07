module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.Defs
public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# General Ensemble Pontryagin Assumptions `(A1)–(A6)` and Needle-Variation Primitives

Structural and regularity assumptions (`EnsemblePMPAssumption`, `main.tex:508-532`) together
with measurability, radial projection, Carath'eodory first-exit uniqueness, Picard measurability,
and needle control primitives for problem $(\mathbf{P})$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_13587.EnsemblePMPAssumption`,
  `Papers.arxiv_2603_13587.ensemblePMPAssumption_iff`.
* `Papers.arxiv_2603_13587.radialProj`, `Papers.arxiv_2603_13587.first_exit_uniqueness`,
  `Papers.arxiv_2603_13587.measurable_forwardSol_param`,
  `Papers.arxiv_2603_13587.needleControl`, `Papers.arxiv_2603_13587.isAdmissibleControl_needle`,
  `Papers.arxiv_2603_13587.fubini_Ioc_prob`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`, Section 3):
Assumptions `(A1)–(A6)` of Theorem 3.1 (`main.tex:508-532`).

## Formalization Notes

* In `main.tex:512` (Assumption `(A3)`), joint Borel measurability on `[0, T] × ℝⁿ × U × Ω`
  (resp. `ℝⁿ × Ω`) is required so compositions along arbitrary trajectories/controls remain
  measurable.
* In `main.tex:519,523` (Assumption `(A4)`), the spatial ball `B(x^*(t, ω), δ)` appears with `ω`
  independent of `ω', ω''`, matching `EnsemblePMPAssumption` verbatim.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal Interval InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Regularity Assumptions `(A1)–(A6)` for Problem $(\mathbf{P})$ -/

/-- Structural and regularity assumptions `(A1)–(A6)` for Pontryagin's maximum principle on the
general ensemble optimal control problem $(\mathbf{P})$ around `(u_star, x_star)` with tube radius
`δ > 0`, Lipschitz/norm bound `M > 0`, and modulus of continuity `θ`. -/
structure EnsemblePMPAssumption {n m : ℕ} {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (P : EnsembleProblem n m Ω)
    (u_star : ℝ → EuclideanSpace ℝ (Fin m)) (x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (δ M : ℝ) (θ : ℝ → ℝ) : Prop where
  /-- Tube radius `δ > 0`. -/
  hδ_pos : 0 < δ
  /-- Uniform bound and Lipschitz constant `M > 0`. -/
  hM_pos : 0 < M
  /-- `(A1)` `Ω` is complete and separable. -/
  complete_omega : CompleteSpace Ω
  separable_omega : TopologicalSpace.SeparableSpace Ω
  /-- `(A2)` `U` is nonempty and closed in `ℝ^m`. -/
  nonempty_U : P.U.Nonempty
  closed_U : IsClosed P.U
  /-- `(A3a)` Joint Borel measurability of `b`, `L`, and `g` on their domains. -/
  measurable_b : Measurable
    (fun q : Icc 0 P.T × EuclideanSpace ℝ (Fin n) × ↥P.U × Ω ↦
      P.b q.1.1 q.2.1 q.2.2.1.1 q.2.2.2)
  measurable_L : Measurable
    (fun q : Icc 0 P.T × EuclideanSpace ℝ (Fin n) × ↥P.U × Ω ↦
      P.L q.1.1 q.2.1 q.2.2.1.1 q.2.2.2)
  measurable_g : Measurable
    (fun q : EuclideanSpace ℝ (Fin n) × Ω ↦ P.g q.1 q.2)
  /-- `(A3b)` Local Lipschitz and uniform norm bounds `M` for `b`, `L`, `g` on `B(x^*, δ) × U`. -/
  lip_b : ∀ t ∈ Icc 0 P.T, ∀ ω,
    ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ x' ∈ Metric.ball (x_star t ω) δ,
    ∀ u ∈ P.U, ∀ u' ∈ P.U,
    ‖P.b t x u ω - P.b t x' u' ω‖ ≤ M * (‖x - x'‖ + ‖u - u'‖)
  bound_b : ∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ u ∈ P.U,
    ‖P.b t x u ω‖ ≤ M
  lip_L : ∀ t ∈ Icc 0 P.T, ∀ ω,
    ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ x' ∈ Metric.ball (x_star t ω) δ,
    ∀ u ∈ P.U, ∀ u' ∈ P.U,
    |P.L t x u ω - P.L t x' u' ω| ≤ M * (‖x - x'‖ + ‖u - u'‖)
  bound_L : ∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ u ∈ P.U,
    |P.L t x u ω| ≤ M
  lip_g : ∀ ω, ∀ x ∈ Metric.ball (x_star P.T ω) δ, ∀ x' ∈ Metric.ball (x_star P.T ω) δ,
    |P.g x ω - P.g x' ω| ≤ M * ‖x - x'‖
  bound_g : ∀ ω, ∀ x ∈ Metric.ball (x_star P.T ω) δ, |P.g x ω| ≤ M
  /-- `(A4)` Uniform continuity in `ω` via modulus `θ` in `L¹([0, T])` and terminal cost `g`. -/
  isModulus_theta : IsModulusOfContinuity θ
  cont_omega_b : ∀ ω ω' ω'',
    (∫ t in (0 : ℝ)..P.T,
      sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ‖P.b t p.1 p.2 ω' - P.b t p.1 p.2 ω''‖) '' (Metric.ball (x_star t ω) δ ×ˢ P.U))) ≤
      θ (dist ω' ω'')
  cont_omega_L : ∀ ω ω' ω'',
    (∫ t in (0 : ℝ)..P.T,
      sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        |P.L t p.1 p.2 ω' - P.L t p.1 p.2 ω''|) '' (Metric.ball (x_star t ω) δ ×ˢ P.U))) ≤
      θ (dist ω' ω'')
  cont_omega_g : ∀ ω ω' ω'',
    sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ |P.g x ω' - P.g x ω''|) ''
      Metric.ball (x_star P.T ω) δ) ≤ θ (dist ω' ω'')
  /-- `(A5)` Terminal differentiability of `g(·, ω)` on `B(x^*(T, ω), δ)` and continuity of
  `(x, ω) ↦ ∇_x g(x, ω)` on the tube. -/
  diff_g : ∀ ω, ∀ x ∈ Metric.ball (x_star P.T ω) δ, DifferentiableAt ℝ (fun y ↦ P.g y ω) x
  continuousOn_grad_g : ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × Ω ↦ gradient (fun y ↦ P.g y p.2) p.1)
    {p : EuclideanSpace ℝ (Fin n) × Ω | p.1 ∈ Metric.ball (x_star P.T p.2) δ}
  /-- `(A6)` Continuous differentiability in `x` of `b` and `L` on `B(x^*(t, ω), δ)` with uniform
  Lipschitz and norm bounds `M` on `∇_x b` and `∇_x L`. -/
  contDiff_x_b : ∀ t ∈ Icc 0 P.T, ∀ ω, ∀ u ∈ P.U,
    ContDiffOn ℝ 1 (fun y ↦ P.b t y u ω) (Metric.ball (x_star t ω) δ)
  contDiff_x_L : ∀ t ∈ Icc 0 P.T, ∀ ω, ∀ u ∈ P.U,
    ContDiffOn ℝ 1 (fun y ↦ P.L t y u ω) (Metric.ball (x_star t ω) δ)
  lip_grad_b : ∀ t ∈ Icc 0 P.T, ∀ ω,
    ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ x' ∈ Metric.ball (x_star t ω) δ,
    ∀ u ∈ P.U, ∀ u' ∈ P.U,
    ‖fderiv ℝ (fun y ↦ P.b t y u ω) x - fderiv ℝ (fun y ↦ P.b t y u' ω) x'‖ ≤
      M * (‖x - x'‖ + ‖u - u'‖)
  bound_grad_b : ∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ u ∈ P.U,
    ‖fderiv ℝ (fun y ↦ P.b t y u ω) x‖ ≤ M
  lip_grad_L : ∀ t ∈ Icc 0 P.T, ∀ ω,
    ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ x' ∈ Metric.ball (x_star t ω) δ,
    ∀ u ∈ P.U, ∀ u' ∈ P.U,
    ‖gradient (fun y ↦ P.L t y u ω) x - gradient (fun y ↦ P.L t y u' ω) x'‖ ≤
      M * (‖x - x'‖ + ‖u - u'‖)
  bound_grad_L : ∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ u ∈ P.U,
    ‖gradient (fun y ↦ P.L t y u ω) x‖ ≤ M

/-- Definitional characterization of `EnsemblePMPAssumption`. -/
@[grind =]
theorem ensemblePMPAssumption_iff {n m : ℕ} {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : EnsembleProblem n m Ω}
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    {δ M : ℝ} {θ : ℝ → ℝ} :
    EnsemblePMPAssumption P u_star x_star δ M θ ↔
      0 < δ ∧ 0 < M ∧ CompleteSpace Ω ∧ TopologicalSpace.SeparableSpace Ω ∧
      P.U.Nonempty ∧ IsClosed P.U ∧
      Measurable (fun q : Icc 0 P.T × EuclideanSpace ℝ (Fin n) × ↥P.U × Ω ↦
        P.b q.1.1 q.2.1 q.2.2.1.1 q.2.2.2) ∧
      Measurable (fun q : Icc 0 P.T × EuclideanSpace ℝ (Fin n) × ↥P.U × Ω ↦
        P.L q.1.1 q.2.1 q.2.2.1.1 q.2.2.2) ∧
      Measurable (fun q : EuclideanSpace ℝ (Fin n) × Ω ↦ P.g q.1 q.2) ∧
      (∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ x' ∈ Metric.ball (x_star t ω) δ,
        ∀ u ∈ P.U, ∀ u' ∈ P.U,
        ‖P.b t x u ω - P.b t x' u' ω‖ ≤ M * (‖x - x'‖ + ‖u - u'‖)) ∧
      (∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ u ∈ P.U,
        ‖P.b t x u ω‖ ≤ M) ∧
      (∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ x' ∈ Metric.ball (x_star t ω) δ,
        ∀ u ∈ P.U, ∀ u' ∈ P.U,
        |P.L t x u ω - P.L t x' u' ω| ≤ M * (‖x - x'‖ + ‖u - u'‖)) ∧
      (∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ u ∈ P.U,
        |P.L t x u ω| ≤ M) ∧
      (∀ ω, ∀ x ∈ Metric.ball (x_star P.T ω) δ, ∀ x' ∈ Metric.ball (x_star P.T ω) δ,
        |P.g x ω - P.g x' ω| ≤ M * ‖x - x'‖) ∧
      (∀ ω, ∀ x ∈ Metric.ball (x_star P.T ω) δ, |P.g x ω| ≤ M) ∧
      IsModulusOfContinuity θ ∧
      (∀ ω ω' ω'', (∫ t in (0 : ℝ)..P.T,
        sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          ‖P.b t p.1 p.2 ω' - P.b t p.1 p.2 ω''‖) '' (Metric.ball (x_star t ω) δ ×ˢ P.U))) ≤
        θ (dist ω' ω'')) ∧
      (∀ ω ω' ω'', (∫ t in (0 : ℝ)..P.T,
        sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          |P.L t p.1 p.2 ω' - P.L t p.1 p.2 ω''|) '' (Metric.ball (x_star t ω) δ ×ˢ P.U))) ≤
        θ (dist ω' ω'')) ∧
      (∀ ω ω' ω'', sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ |P.g x ω' - P.g x ω''|) ''
        Metric.ball (x_star P.T ω) δ) ≤ θ (dist ω' ω'')) ∧
      (∀ ω, ∀ x ∈ Metric.ball (x_star P.T ω) δ, DifferentiableAt ℝ (fun y ↦ P.g y ω) x) ∧
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × Ω ↦ gradient (fun y ↦ P.g y p.2) p.1)
        {p : EuclideanSpace ℝ (Fin n) × Ω | p.1 ∈ Metric.ball (x_star P.T p.2) δ} ∧
      (∀ t ∈ Icc 0 P.T, ∀ ω, ∀ u ∈ P.U,
        ContDiffOn ℝ 1 (fun y ↦ P.b t y u ω) (Metric.ball (x_star t ω) δ)) ∧
      (∀ t ∈ Icc 0 P.T, ∀ ω, ∀ u ∈ P.U,
        ContDiffOn ℝ 1 (fun y ↦ P.L t y u ω) (Metric.ball (x_star t ω) δ)) ∧
      (∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ x' ∈ Metric.ball (x_star t ω) δ,
        ∀ u ∈ P.U, ∀ u' ∈ P.U,
        ‖fderiv ℝ (fun y ↦ P.b t y u ω) x - fderiv ℝ (fun y ↦ P.b t y u' ω) x'‖ ≤
          M * (‖x - x'‖ + ‖u - u'‖)) ∧
      (∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ u ∈ P.U,
        ‖fderiv ℝ (fun y ↦ P.b t y u ω) x‖ ≤ M) ∧
      (∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ x' ∈ Metric.ball (x_star t ω) δ,
        ∀ u ∈ P.U, ∀ u' ∈ P.U,
        ‖gradient (fun y ↦ P.L t y u ω) x - gradient (fun y ↦ P.L t y u' ω) x'‖ ≤
          M * (‖x - x'‖ + ‖u - u'‖)) ∧
      (∀ t ∈ Icc 0 P.T, ∀ ω, ∀ x ∈ Metric.ball (x_star t ω) δ, ∀ u ∈ P.U,
        ‖gradient (fun y ↦ P.L t y u ω) x‖ ≤ M) := by
  constructor
  · intro h
    exact ⟨h.hδ_pos, h.hM_pos, h.complete_omega, h.separable_omega, h.nonempty_U, h.closed_U,
      h.measurable_b, h.measurable_L, h.measurable_g, h.lip_b, h.bound_b, h.lip_L, h.bound_L,
      h.lip_g, h.bound_g, h.isModulus_theta, h.cont_omega_b, h.cont_omega_L, h.cont_omega_g,
      h.diff_g, h.continuousOn_grad_g, h.contDiff_x_b, h.contDiff_x_L, h.lip_grad_b,
      h.bound_grad_b, h.lip_grad_L, h.bound_grad_L⟩
  · rintro ⟨hδ, hM, hcomp, hsep, hUne, hUc, hmb, hmL, hmg, hlb, hbb, hlL, hbL, hlg, hbg, hθ,
      hcb, hcL, hcg, hdg, hcg_cont, hcdb, hcdL, hlgb, hbgb, hlgL, hbgL⟩
    exact ⟨hδ, hM, hcomp, hsep, hUne, hUc, hmb, hmL, hmg, hlb, hbb, hlL, hbL, hlg, hbg, hθ,
      hcb, hcL, hcg, hdg, hcg_cont, hcdb, hcdL, hlgb, hbgb, hlgL, hbgL⟩

/-! ### 2. Measurability, Radial Projection, and First-Exit Uniqueness Helpers -/

section Helpers

/-- Joint Borel measurability on `[0, T] × Ω` for maps continuous in `t ∈ [0, T]` and
measurable in `ω`. -/
lemma measurable_of_continuousOn_measurable {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} (hT : 0 < T) (f : ℝ → Ω → E)
    (hf_cont : ∀ ω, ContinuousOn (fun t ↦ f t ω) (Icc 0 T))
    (hf_meas : ∀ t ∈ Icc 0 T, Measurable (fun ω ↦ f t ω)) :
    Measurable (fun q : Icc 0 T × Ω ↦ f q.1.1 q.2) := by
  let idx (k : ℕ) (t : ℝ) : ℕ := min k ⌊((k : ℝ) + 1) * (t / T)⌋₊
  let grid (k i : ℕ) : ℝ := ((i : ℝ) / ((k : ℝ) + 1)) * T
  have hgrid (k i : ℕ) (hi : i ≤ k) : grid k i ∈ Icc 0 T := by
    have hdiv : (i : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast hi.trans (Nat.le_succ k))
    exact ⟨by dsimp [grid]; positivity, by dsimp [grid]; nlinarith⟩
  let approx (k : ℕ) (q : Icc 0 T × Ω) : E :=
    ∑ i ∈ Finset.range (k + 1), if idx k q.1.1 = i then f (grid k i) q.2 else 0
  have happrox_eq (k : ℕ) (q : Icc 0 T × Ω) : approx k q = f (grid k (idx k q.1.1)) q.2 :=
    (Finset.sum_eq_single (idx k q.1.1) (fun i _ hi ↦ by simp [hi.symm])
      (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)))))).trans
      (by simp)
  have happrox_meas (k : ℕ) : Measurable (approx k) := Finset.measurable_sum _ fun i hi ↦ by
    have hidx : Measurable (fun q : Icc 0 T × Ω ↦ idx k q.1.1) := measurable_const.min
      (Nat.measurable_floor.comp (measurable_const.mul
        ((continuous_subtype_val.measurable.comp measurable_fst).div_const T)))
    exact Measurable.ite (hidx (measurableSet_singleton i))
      ((hf_meas _ (hgrid k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).comp
        measurable_snd) measurable_const
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun q ↦ ?_)
  have ht := q.1.2
  have hdist (k : ℕ) : ‖grid k (idx k q.1.1) - q.1.1‖ ≤ T / ((k : ℝ) + 1) := by
    set u : ℝ := ((k : ℝ) + 1) * (q.1.1 / T)
    have hu0 : 0 ≤ u := mul_nonneg (by positivity) (div_nonneg ht.1 hT.le)
    have hbnd : (idx k q.1.1 : ℝ) ≤ u ∧ u - (idx k q.1.1 : ℝ) ≤ 1 := by
      by_cases hfl : ⌊u⌋₊ ≤ k
      · rw [show idx k q.1.1 = ⌊u⌋₊ from min_eq_right hfl]
        exact ⟨Nat.floor_le hu0, by linarith [Nat.lt_floor_add_one u]⟩
      · have hfl' : k + 1 ≤ ⌊u⌋₊ := Nat.succ_le_of_lt (not_le.mp hfl)
        rw [show idx k q.1.1 = k from min_eq_left (Nat.le_of_succ_le hfl')]
        have hfl_r : (k : ℝ) + 1 ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hfl'
        have h1 : (k : ℝ) + 1 ≤ u := hfl_r.trans (Nat.floor_le hu0)
        have hu1 : u ≤ (k : ℝ) + 1 := by
          calc u ≤ ((k : ℝ) + 1) * (T / T) := by dsimp [u]; gcongr; exact ht.2
            _ = (k : ℝ) + 1 := by simp [hT.ne']
        exact ⟨by linarith, by linarith⟩
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hdiff : q.1.1 - grid k (idx k q.1.1) = (u - idx k q.1.1) * (T / ((k : ℝ) + 1)) := by
      dsimp only [grid, u]; field_simp [hT.ne', hk1]
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg
      (by rw [hdiff]; exact mul_nonneg (sub_nonneg.mpr hbnd.1) (by positivity)), hdiff]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbnd.2 (by positivity)
  have htend := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdist
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  exact ((hf_cont q.2 q.1.1 ht).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall fun k ↦ hgrid k (idx k q.1.1) (min_le_left _ _)))).congr
    fun k ↦ (happrox_eq k q).symm

/-- Measurability of parametric Fr'echet derivatives `a ↦ fderiv ℝ (b a) (x a)`.
-/
lemma measurable_fderiv_eval_param {n : ℕ} {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (b : α → EuclideanSpace ℝ (Fin n) → F) (x : α → EuclideanSpace ℝ (Fin n))
    (hb_meas : ∀ v : EuclideanSpace ℝ (Fin n), Measurable (fun a ↦ b a (x a + v)))
    (hb_diff : ∀ a, DifferentiableAt ℝ (b a) (x a)) :
    Measurable (fun a ↦ fderiv ℝ (b a) (x a)) := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hcol (i : Fin n) : Measurable (fun a ↦ fderiv ℝ (b a) (x a) (e i)) := by
    let dq (k : ℕ) (a : α) : F :=
      ((k : ℝ) + 1) • (b a (x a + ((1 : ℝ) / ((k : ℝ) + 1)) • e i) - b a (x a))
    have hdq_m (k : ℕ) : Measurable (dq k) :=
      (((hb_meas (((1 : ℝ) / ((k : ℝ) + 1)) • e i)).sub
        (by simpa using hb_meas 0))).const_smul ((k : ℝ) + 1)
    refine measurable_of_tendsto_metrizable hdq_m (tendsto_pi_nhds.mpr fun a ↦ ?_)
    have hfb : HasFDerivAt (b a) (fderiv ℝ (b a) (x a)) (x a + (0 : ℝ) • e i) := by
      simpa only [zero_smul, add_zero] using (hb_diff a).hasFDerivAt
    have hxs : HasDerivAt (fun s : ℝ ↦ x a + s • e i) (e i) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (e i)).const_add (x a)
    have hline : HasDerivAt (fun s : ℝ ↦ b a (x a + s • e i))
        (fderiv ℝ (b a) (x a) (e i)) (0 : ℝ) :=
      hfb.comp_hasDerivAt (0 : ℝ) hxs
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun k ↦ mem_Ioi.mpr (div_pos one_pos (Nat.cast_add_one_pos k)))
    refine (hline.tendsto_slope_zero_right.comp hinv).congr fun k ↦ ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, dq, one_div]; rw [inv_inv]
  have hrepr : (fun a ↦ fderiv ℝ (b a) (x a)) = fun a ↦ ∑ i : Fin n,
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
        (fderiv ℝ (b a) (x a) (e i)) := by
    ext a v
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    have hv : v = ∑ i : Fin n, v.ofLp i • e i := by
      ext k; simp [e, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul]; rfl
  rw [hrepr]
  exact Finset.measurable_sum _ fun i _ ↦ (ContinuousLinearMap.smulRightL ℝ
    (EuclideanSpace ℝ (Fin n)) F (EuclideanSpace.proj i)).continuous.measurable.comp (hcol i)

/-- Measurability of parametric gradients `a ↦ gradient (L a) (x a)`.
-/
lemma measurable_gradient_param {n : ℕ} {α : Type*} [MeasurableSpace α]
    (L : α → EuclideanSpace ℝ (Fin n) → ℝ) (x : α → EuclideanSpace ℝ (Fin n))
    (hL_meas : ∀ v : EuclideanSpace ℝ (Fin n), Measurable (fun a ↦ L a (x a + v)))
    (hL_diff : ∀ a, DifferentiableAt ℝ (L a) (x a)) :
    Measurable (fun a ↦ gradient (L a) (x a)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
    (measurable_fderiv_eval_param L x hL_meas hL_diff)

/-- Radial projection onto the closed ball `closedBall c r`.
-/
noncomputable def radialProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (r : ℝ) (x : E) : E :=
  if ‖x - c‖ ≤ r then x else c + (r / ‖x - c‖) • (x - c)

/-- Definitional formula for `radialProj`. -/
lemma radialProj_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (r : ℝ) (x : E) :
    radialProj c r x = if ‖x - c‖ ≤ r then x else c + (r / ‖x - c‖) • (x - c) := by
  rfl

/-- Translation equivariance of `radialProj`. -/
lemma radialProj_eq_add_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (r : ℝ) (x : E) :
    radialProj c r x = c + radialProj (0 : E) r (x - c) := by
  rw [radialProj_def, radialProj_def, sub_zero]
  split_ifs <;> simp [add_sub_cancel]

/-- Range bound `‖radialProj c r x - c‖ ≤ r` for `0 ≤ r`. -/
lemma radialProj_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 ≤ r) (x : E) : ‖radialProj c r x - c‖ ≤ r := by
  dsimp [radialProj]; split_ifs with h
  · exact h
  · have hpos : 0 < ‖x - c‖ := lt_of_le_of_lt hr (not_le.mp h)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le),
      div_mul_cancel₀ _ hpos.ne']

/-- `radialProj c r x = x` inside the closed ball `‖x - c‖ ≤ r`. -/
@[simp]
lemma radialProj_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c x : E} {r : ℝ} (hx : ‖x - c‖ ≤ r) : radialProj c r x = x := by simp [radialProj, hx]

/-- Radial projection onto a closed ball in an inner product space is 1-Lipschitz.
-/
lemma radialProj_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) : LipschitzWith 1 (radialProj c r) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hshift (z : E) : radialProj c r z - c =
      if ‖z - c‖ ≤ r then z - c else (r / ‖z - c‖) • (z - c) := by
    dsimp [radialProj]; split_ifs <;> simp [add_sub_cancel_left]
  rw [show radialProj c r x - radialProj c r y = (radialProj c r x - c) - (radialProj c r y - c)
      by abel, show x - y = (x - c) - (y - c) by abel, hshift x, hshift y]
  let p (w : E) : E := if ‖w‖ ≤ r then w else (r / ‖w‖) • w
  have hp_norm (w : E) : ‖p w‖ ≤ r := by
    dsimp [p]; split_ifs with hw
    · exact hw
    · have hpos : 0 < ‖w‖ := hr.trans (not_le.mp hw)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hpos.le), div_mul_cancel₀ _ hpos.ne']
  have hvar (z w : E) (hw : ‖w‖ ≤ r) : ⟪z - p z, w - p z⟫_ℝ ≤ 0 := by
    dsimp [p]; split_ifs with hz
    · simp
    · have hzpos : 0 < ‖z‖ := hr.trans (not_le.mp hz)
      rw [show z - (r / ‖z‖) • z = (1 - r / ‖z‖) • z by rw [sub_smul, one_smul],
        inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hsq : (r / ‖z‖) * ‖z‖ ^ 2 = r * ‖z‖ := by field_simp [hzpos.ne']
      exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr ((div_le_one hzpos).mpr (not_le.mp hz).le))
        (by linarith [(real_inner_le_norm z w).trans (mul_le_mul_of_nonneg_left hw hzpos.le)])
  have hsum : ‖p (x - c) - p (y - c)‖ ^ 2 ≤ ⟪(x - c) - (y - c), p (x - c) - p (y - c)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq (p (x - c) - p (y - c))]
    have hid : ⟪p (x - c) - p (y - c), p (x - c) - p (y - c)⟫_ℝ -
        ⟪(x - c) - (y - c), p (x - c) - p (y - c)⟫_ℝ =
        ⟪(x - c) - p (x - c), p (y - c) - p (x - c)⟫_ℝ +
        ⟪(y - c) - p (y - c), p (x - c) - p (y - c)⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [real_inner_comm (p (y - c)) (p (x - c)), inner_sub_left, inner_sub_right]; ring
    linarith [hvar (x - c) (p (y - c)) (hp_norm (y - c)),
      hvar (y - c) (p (x - c)) (hp_norm (x - c))]
  by_cases hp0 : ‖p (x - c) - p (y - c)‖ = 0
  · rw [hp0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsum.trans (real_inner_le_norm _ _))
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0))

/-- Local-Lipschitz Carath'eodory ODE uniqueness along a solution staying inside the `δ/2`-tube.
-/
lemma first_exit_uniqueness {n : ℕ} {T δ M : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hM : 0 ≤ M)
    {b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x_star x_sol y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_star_cont : ContinuousOn x_star (Icc 0 T)) (hx_star_0 : x_star 0 = x₀)
    (hx_sol_cont : ContinuousOn x_sol (Icc 0 T))
    (hx_sol_close : ∀ t ∈ Icc 0 T, ‖x_sol t - x_star t‖ ≤ δ / 2)
    (hx_sol_int : ∀ t ∈ Icc 0 T, x_sol t = x₀ + ∫ s in (0 : ℝ)..t, b s (x_sol s))
    (hx_sol_b_int : IntegrableOn (fun s ↦ b s (x_sol s)) (Icc 0 T))
    (hy_ac : AbsolutelyContinuousOnInterval y 0 T) (hy_0 : y 0 = x₀)
    (hy_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt y (b t (y t)) t)
    (hb_bound : ∀ t ∈ Icc 0 T, ∀ z ∈ Metric.ball (x_star t) δ, ‖b t z‖ ≤ M)
    (hb_lip : ∀ t ∈ Icc 0 T, ∀ z₁ ∈ Metric.ball (x_star t) δ,
      ∀ z₂ ∈ Metric.ball (x_star t) δ, ‖b t z₁ - b t z₂‖ ≤ M * ‖z₁ - z₂‖) :
    EqOn y x_sol (Icc 0 T) := by
  have hy_cont : ContinuousOn y (Icc 0 T) := uIcc_of_le hT.le ▸ hy_ac.continuousOn
  have h_eq (r₀ : ℝ) (hr₀ : r₀ ∈ Ioc 0 T)
      (hy_ball : ∀ s ∈ Ico 0 r₀, y s ∈ Metric.ball (x_star s) δ) : EqOn y x_sol (Icc 0 r₀) := by
    have hsub : Icc 0 r₀ ⊆ Icc 0 T := Icc_subset_Icc_right hr₀.2
    have hne : ∀ᵐ s : ℝ, s ≠ r₀ := by simp [ae_iff, measure_singleton]
    have hby_int : IntegrableOn (fun s ↦ b s (y s)) (Icc 0 r₀) := by
      refine IntegrableOn.of_bound measure_Icc_lt_top
        ((aestronglyMeasurable_deriv (f := y) (μ := volume.restrict (Icc 0 r₀))).congr
          ((ae_restrict_of_ae_restrict_of_subset hsub hy_deriv).mono fun s hs ↦ hs.deriv)) M ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne] with s hst hs
      exact hb_bound s (hsub hs) (y s) (hy_ball s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩)
    have hy_int_eq : ∀ t ∈ Icc 0 r₀, y t = x₀ + ∫ s in (0 : ℝ)..t, b s (y s) := fun t ht ↦ by
      rw [← hy_0]
      exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hr₀.1.le hby_int).mp
        ⟨hy_ac.mono (by rw [uIcc_of_le hr₀.1.le, uIcc_of_le hT.le]; exact hsub),
          ae_restrict_of_ae_restrict_of_subset hsub hy_deriv⟩ t ht
    have hgr : ∀ r ∈ Icc 0 r₀, ‖y r - x_sol r‖ ≤ 0 + ∫ s in (0 : ℝ)..r, M * ‖y s - x_sol s‖ := by
      intro r hr
      have h1 : IntervalIntegrable (fun s ↦ b s (y s)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hby_int.mono_set (Icc_subset_Icc_right hr.2))
      have h2 : IntervalIntegrable (fun s ↦ b s (x_sol s)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hx_sol_b_int.mono_set (Icc_subset_Icc_right (hr.2.trans hr₀.2)))
      have hku : IntervalIntegrable (fun s ↦ M * ‖y s - x_sol s‖) volume 0 r :=
        (((hy_cont.mono (Icc_subset_Icc_right (hr.2.trans hr₀.2))).sub
          (hx_sol_cont.mono (Icc_subset_Icc_right (hr.2.trans hr₀.2)))).norm.const_mul
            M).intervalIntegrable_of_Icc hr.1
      rw [zero_add, show y r - x_sol r = ∫ s in (0 : ℝ)..r, (b s (y s) - b s (x_sol s)) by
        rw [hy_int_eq r hr, hx_sol_int r (hsub hr), intervalIntegral.integral_sub h1 h2]; abel]
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hku
      filter_upwards [hne] with s hst hs
      have hs_Ico : s ∈ Ico 0 r₀ := ⟨hs.1.le, lt_of_le_of_ne (hs.2.trans hr.2) hst⟩
      exact hb_lip s (hsub ⟨hs_Ico.1, hs_Ico.2.le⟩) (y s) (hy_ball s hs_Ico) (x_sol s)
        (by rw [Metric.mem_ball, dist_eq_norm]
            exact (hx_sol_close s (hsub ⟨hs_Ico.1, hs_Ico.2.le⟩)).trans_lt (half_lt_self hδ))
    intro t ht
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      ((hy_cont.mono hsub).sub (hx_sol_cont.mono hsub)).norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hM) hgr t ht
    rw [zero_mul] at hres
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hres)
  let S : Set ℝ := {t ∈ Icc 0 T | δ ≤ ‖y t - x_star t‖}
  have hS_closed : IsClosed S :=
    (hy_cont.sub hx_star_cont).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_empty : S = ∅ := by
    by_contra hSne
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      (isCompact_Icc.of_isClosed_subset hS_closed (fun _ h ↦ h.1)).exists_isMinOn
        (nonempty_iff_ne_empty.mpr hSne) continuous_id.continuousOn
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
      have := ht₀_mem.2; rw [← h0, hy_0, hx_star_0, sub_self, norm_zero] at this; linarith
    have hy_eq := h_eq t₀ ⟨ht₀_pos, ht₀_mem.1.2⟩ (fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm]; by_contra hnot
      have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, not_lt.mp hnot⟩
      exact absurd hs.2 (not_lt.mpr (ht₀_min hs_mem)))
      (right_mem_Icc.mpr ht₀_pos.le)
    have hclose := hx_sol_close t₀ ht₀_mem.1; rw [← hy_eq] at hclose; linarith [ht₀_mem.2]
  exact h_eq T ⟨hT, le_rfl⟩ fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm]; by_contra hnot
    have htS : s ∈ S := ⟨⟨hs.1, hs.2.le⟩, not_lt.mp hnot⟩
    rw [hS_empty] at htS; exact htS

private noncomputable def picardIter {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → Ω → E) (x₀ : Ω → E) : ℕ → ℝ → Ω → E
  | 0 => fun _ ω ↦ x₀ ω
  | k + 1 => fun r ω ↦ x₀ ω + ∫ s in (0 : ℝ)..r, f s (picardIter f x₀ k s ω) ω

/-- Measurability in the parameter `ω` of forward Carath'eodory ODE solutions via Picard iteration.
-/
lemma measurable_forwardSol_param {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → Ω → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (hx₀_meas : Measurable x₀)
    (hf_meas_joint :
      Measurable (fun q : Icc 0 T × EuclideanSpace ℝ (Fin n) × Ω ↦ f q.1.1 q.2.1 q.2.2))
    (hf_bound : ∀ t ∈ Icc 0 T, ∀ x ω, ‖f t x ω‖ ≤ M)
    (hf_lip : ∀ t ∈ Icc 0 T, ∀ x y ω, ‖f t x ω - f t y ω‖ ≤ M * ‖x - y‖)
    (hf_car : ∀ ω, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x ω) 0 T (fun _ ↦ M)) :
    ∀ t ∈ Icc 0 T, Measurable (fun ω ↦ (hf_car ω).forwardSol (x₀ ω) t) := by
  have hpic_cont (k : ℕ) (ω : Ω) : ContinuousOn (fun r ↦ picardIter f x₀ k r ω) (Icc 0 T) := by
    induction k with
    | zero => exact continuousOn_const
    | succ k ih =>
      refine continuousOn_const.add ?_
      have hprim := intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le hT.le ▸ (hf_car ω).integrableOn_comp ih)
      rwa [uIcc_of_le hT.le] at hprim
  have hpic_meas (k : ℕ) : ∀ t ∈ Icc 0 T, Measurable (fun ω ↦ picardIter f x₀ k t ω) := by
    induction k with
    | zero => intro _ _; exact hx₀_meas
    | succ k ih =>
      have hjoint := measurable_of_continuousOn_measurable hT (picardIter f x₀ k) (hpic_cont k) ih
      have hf_comp := hf_meas_joint.comp (measurable_fst.prodMk (hjoint.prodMk measurable_snd))
      intro t ht; refine hx₀_meas.add ?_
      let proj := Set.projIcc 0 T hT.le
      let K : Ω × ℝ → EuclideanSpace ℝ (Fin n) := fun q ↦
        if q.2 ∈ Ioc 0 t then f (proj q.2).1 (picardIter f x₀ k (proj q.2).1 q.1) q.1 else 0
      have hK_m : Measurable K := Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
        (hf_comp.comp (((continuous_projIcc (a := (0 : ℝ)) (b := T)
          (h := hT.le)).measurable.comp measurable_snd).prodMk measurable_fst)) measurable_const
      have hint_eq (ω : Ω) : (∫ s in (0 : ℝ)..t, f s (picardIter f x₀ k s ω) ω) =
          ∫ s, K (ω, s) ∂(volume.restrict (Ioc 0 t)) := by
        rw [intervalIntegral.integral_of_le ht.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [K, hs, ↓reduceIte, proj, Set.projIcc_of_mem hT.le ⟨hs.1.le, hs.2.trans ht.2⟩]
      have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by simp⟩
      simpa only [hint_eq] using hK_m.stronglyMeasurable.integral_prod_right'.measurable
  have hind (m : ℕ) (ω : Ω) : ∀ r ∈ Icc 0 T,
      ‖picardIter f x₀ m r ω - (hf_car ω).forwardSol (x₀ ω) r‖ ≤
        (M * T) * (M * r) ^ m / (m.factorial : ℝ) := by
    induction m with
    | zero =>
      intro r hr
      rw [picardIter, (hf_car ω).forwardSol_eq_add_intervalIntegral (x₀ ω) r hr,
        show x₀ ω - (x₀ ω + ∫ s in (0 : ℝ)..r, f s ((hf_car ω).forwardSol (x₀ ω) s) ω) =
          -∫ s in (0 : ℝ)..r, f s ((hf_car ω).forwardSol (x₀ ω) s) ω by abel, norm_neg]
      calc ‖∫ s in (0 : ℝ)..r, f s ((hf_car ω).forwardSol (x₀ ω) s) ω‖
          ≤ ∫ _ in (0 : ℝ)..r, M := intervalIntegral.norm_integral_le_of_norm_le hr.1
              (Eventually.of_forall fun s hs ↦ hf_bound s ⟨hs.1.le, hs.2.trans hr.2⟩ _ ω)
              intervalIntegrable_const
        _ = r * M := by simp [mul_comm]
        _ ≤ M * T * (M * r) ^ 0 / ((0 : ℕ).factorial : ℝ) := by simp; nlinarith [hr.2]
    | succ m ih =>
      intro r hr
      have h1 : IntervalIntegrable (fun s ↦ f s (picardIter f x₀ m s ω) ω) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((hf_car ω).integrableOn_comp (hpic_cont m ω)).mono_set (Icc_subset_Icc_right hr.2))
      have h2 : IntervalIntegrable
          (fun s ↦ f s ((hf_car ω).forwardSol (x₀ ω) s) ω) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((hf_car ω).integrableOn_comp ((hf_car ω).continuousOn_forwardSol (x₀ ω))).mono_set
            (Icc_subset_Icc_right hr.2))
      have hdiff : picardIter f x₀ (m + 1) r ω - (hf_car ω).forwardSol (x₀ ω) r =
          ∫ s in (0 : ℝ)..r,
            (f s (picardIter f x₀ m s ω) ω - f s ((hf_car ω).forwardSol (x₀ ω) s) ω) := by
        dsimp only [picardIter]; rw [(hf_car ω).forwardSol_eq_add_intervalIntegral (x₀ ω) r hr,
          add_sub_add_left_eq_sub, intervalIntegral.integral_sub h1 h2]
      have hint_p : IntervalIntegrable
          (fun s ↦ M * ((M * T) * (M * s) ^ m / (m.factorial : ℝ))) volume 0 r :=
        (continuous_const.mul ((continuous_const.mul
          ((continuous_const.mul continuous_id).pow m)).div_const
          _)).continuousOn.intervalIntegrable_of_Icc hr.1
      rw [hdiff]
      calc ‖∫ s in (0 : ℝ)..r, _‖
          ≤ ∫ s in (0 : ℝ)..r, M * ((M * T) * (M * s) ^ m / (m.factorial : ℝ)) :=
            intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall fun s hs ↦
              (hf_lip s ⟨hs.1.le, hs.2.trans hr.2⟩ _ _ ω).trans
                (mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.trans hr.2⟩) hM)) hint_p
        _ = (M * T) / (m.factorial : ℝ) * (M ^ (m + 1) * ∫ s in (0 : ℝ)..r, s ^ m) := by
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        _ = (M * T) * (M * r) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
            have h1' : (1 : ℝ) + m ≠ 0 := by positivity
            have h2' : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            rw [integral_pow, Nat.factorial_succ]; push_cast
            rw [mul_pow, zero_pow (Nat.succ_ne_zero m)]; field_simp; ring
  intro t ht
  refine measurable_of_tendsto_metrizable (hpic_meas · t ht) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun k ↦ M * T * ((M * T) ^ k / (k.factorial : ℝ)))
    (fun k ↦ (hind k ω t ht).trans (by
      have _ := mul_nonneg hM ht.1
      have _ := mul_nonneg hM hT.le
      rw [mul_div_assoc]; gcongr; exact ht.2)) ?_)
  have hmul := (Real.summable_pow_div_factorial (M * T)).tendsto_atTop_zero.const_mul (M * T)
  simpa only [mul_zero] using hmul

/-- Operator-norm bound `‖fderiv ℝ f x‖ ≤ M` from local `M`-Lipschitz continuity on a ball.
-/
lemma norm_fderiv_le_of_lip_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hdiff : DifferentiableAt ℝ f x)
    (hlip : ∀ y ∈ Metric.ball x δ, ‖f y - f x‖ ≤ M * ‖y - x‖) :
    ‖fderiv ℝ f x‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hfb : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hxs : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have hline : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f x v) 0 :=
      hfb.comp_hasDerivAt (0 : ℝ) hxs
    refine le_of_tendsto hline.tendsto_slope_zero_right.norm ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ hvpos)] with s hs_ball hs_pos
    have hsnorm : ‖(x + s • v) - x‖ < δ := by
      have hs_abs : |s| < δ / ‖v‖ := by simpa [Real.dist_eq, sub_zero] using hs_ball
      rw [abs_of_nonneg hs_pos.le, lt_div_iff₀ hvpos] at hs_abs
      simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le] using hs_abs
    have hlip_s := hlip (x + s • v) (by rwa [Metric.mem_ball, dist_eq_norm])
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le] at hlip_s
    rw [zero_add, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    calc s⁻¹ * ‖f (x + s • v) - f x‖ ≤ s⁻¹ * (M * (s * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hlip_s (inv_nonneg.mpr hs_pos.le)
      _ = M * ‖v‖ := by field_simp [hs_pos.ne']

/-- Gradient-norm bound `‖gradient f x‖ ≤ M` from local `M`-Lipschitz continuity on a ball.
-/
lemma norm_gradient_le_of_lip_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E} {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hdiff : DifferentiableAt ℝ f x)
    (hlip : ∀ y ∈ Metric.ball x δ, |f y - f x| ≤ M * ‖y - x‖) :
    ‖gradient f x‖ ≤ M := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lip_ball hδ hM hdiff fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hlip y hy

/-- Needle control perturbation replacing `u_star` by `v` on `(τ - ε, τ]`.
-/
noncomputable def needleControl {m : ℕ} (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  if t ∈ Ioc (τ - ε) τ then v else u_star t

/-- Definitional formula for `needleControl`. -/
lemma needleControl_def {m : ℕ} (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (τ ε : ℝ) (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    needleControl u_star τ ε v t = if t ∈ Ioc (τ - ε) τ then v else u_star t := by
  rfl

/-- Evaluation of `needleControl` inside the needle interval `(τ - ε, τ]`. -/
@[simp]
lemma needleControl_of_mem {m : ℕ} (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    {τ ε : ℝ} (v : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∈ Ioc (τ - ε) τ) :
    needleControl u_star τ ε v t = v := by
  simp [needleControl, ht]

/-- Evaluation of `needleControl` outside the needle interval `(τ - ε, τ]`. -/
@[simp]
lemma needleControl_of_notMem {m : ℕ} (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    {τ ε : ℝ} (v : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∉ Ioc (τ - ε) τ) :
    needleControl u_star τ ε v t = u_star t := by
  simp [needleControl, ht]

/-- Admissibility of the needle perturbation `needleControl u_star τ ε v`.
-/
lemma isAdmissibleControl_needle {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (hu_star : IsAdmissibleControl P u_star) (τ ε : ℝ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ P.U) :
    IsAdmissibleControl P (needleControl u_star τ ε v) := by
  rw [isAdmissibleControl_iff] at hu_star ⊢
  refine ⟨?_, fun t ht ↦ by dsimp [needleControl]; split_ifs; exacts [hv, hu_star.2 t ht]⟩
  have hmeas_ite : Set.domRestrict (Icc 0 P.T) (needleControl u_star τ ε v) =
      fun t : ↥(Icc 0 P.T) ↦
        if t.1 ∈ Ioc (τ - ε) τ then v else Set.domRestrict (Icc 0 P.T) u_star t := by
    ext t i; simp [needleControl, Set.domRestrict]
  rw [hmeas_ite]
  exact Measurable.ite (continuous_subtype_val.measurable measurableSet_Ioc)
    measurable_const hu_star.1

/-- Quadratic Taylor remainder estimate on a ball with `M`-Lipschitz Fr'echet derivative.
-/
lemma mvt_linearized_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} {x₀ y : E} {δ M : ℝ} (hM : 0 ≤ M) (hy_ball : y ∈ Metric.ball x₀ δ)
    (hdiff : ContDiffOn ℝ 1 φ (Metric.ball x₀ δ))
    (hlip : ∀ z ∈ Metric.ball x₀ δ, ‖fderiv ℝ φ z - fderiv ℝ φ x₀‖ ≤ M * ‖z - x₀‖) :
    ‖φ y - φ x₀ - fderiv ℝ φ x₀ (y - x₀)‖ ≤ M * ‖y - x₀‖ ^ 2 := by
  have hδ : 0 < δ := lt_of_le_of_lt (norm_nonneg (y - x₀))
    (by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball)
  have hseg : segment ℝ x₀ y ⊆ Metric.ball x₀ δ :=
    (convex_ball x₀ δ).segment_subset (Metric.mem_ball_self hδ) hy_ball
  let ψ : E → F := fun z ↦ φ z - fderiv ℝ φ x₀ z
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (((hdiff.differentiableOn one_ne_zero z (hseg hz)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hseg hz))).hasFDerivAt.sub
      (fderiv ℝ φ x₀).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz ↦ by
      have hzb := hseg hz; rw [segment_eq_image] at hz; rcases hz with ⟨t, ht, rfl⟩
      have hzn : ‖((1 - t) • x₀ + t • y) - x₀‖ ≤ ‖y - x₀‖ := by
        rw [show ((1 - t) • x₀ + t • y) - x₀ = t • (y - x₀) by module,
          norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      exact (hlip _ hzb).trans (mul_le_mul_of_nonneg_left hzn hM))
    (convex_segment x₀ y) (left_mem_segment ℝ x₀ y) (right_mem_segment ℝ x₀ y)
  have hmv_eq : ψ y - ψ x₀ = φ y - φ x₀ - fderiv ℝ φ x₀ (y - x₀) := by
    simp only [ψ, map_sub]; abel
  change ‖ψ y - ψ x₀‖ ≤ _ at hmv
  rw [hmv_eq] at hmv
  exact hmv.trans_eq (by ring)

/-- Fubini-Tonelli integral swap over `[a, b] × Ω` for uniformly bounded measurable integrands.
-/
lemma fubini_Ioc_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (G : ℝ → Ω → ℝ) (hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioc a b)).prod μ))
    {C : ℝ} (hG_bound : ∀ t ∈ Ioc a b, ∀ ω, |G t ω| ≤ C) :
    (∫ t in a..b, ∫ ω, G t ω ∂μ) = ∫ ω, (∫ t in a..b, G t ω) ∂μ := by
  refine MeasureTheory.intervalIntegral_integral_swap ?_
  rw [uIoc_of_le hab]
  have : SFinite (volume.restrict (Ioc a b)) := inferInstance
  refine Integrable.of_bound hG_meas (max C 0) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with q hq
  exact (hG_bound q.1 hq q.2).trans (le_max_left C 0)

/-- Left-sided Lebesgue differentiation average limit `ε⁻¹ ∫_{τ-ε}^τ g(s) ds → g(τ)`.
-/
lemma tendsto_avg_Ioc_left_of_hasDerivAt {g : ℝ → ℝ} {a b τ : ℝ}
    (hg : IntervalIntegrable g volume a b) (hτ : τ ∈ Ioo a b)
    (hderiv : HasDerivAt (fun t ↦ ∫ s in a..t, g s) (g τ) τ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in (τ - ε)..τ, g s) (𝓝[>] (0 : ℝ)) (𝓝 (g τ)) := by
  have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [id_eq, neg_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).neg)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact neg_ne_zero.mpr (ne_of_gt hε))
  refine (hderiv.tendsto_slope_zero.comp hneg).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ.1)] with ε hε
  have hτ_ε : τ - ε ∈ Icc a b := ⟨by linarith [hε.2], by linarith [hε.1, hτ.2]⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (hτ.1.le.trans hτ.2.le) ▸ hτ_ε)))
    (hg.mono_set (uIcc_subset_uIcc (uIcc_of_le (hτ.1.le.trans hτ.2.le) ▸ hτ_ε)
      (uIcc_of_le (hτ.1.le.trans hτ.2.le) ▸ Ioo_subset_Icc_self hτ)))
  change (-ε)⁻¹ • ((∫ s in a..(τ + -ε), g s) - ∫ s in a..τ, g s) = _
  rw [← sub_eq_add_neg, ← hsplit, sub_add_cancel_left, inv_neg, smul_eq_mul]; ring

end Helpers

end Papers.arxiv_2603_13587
