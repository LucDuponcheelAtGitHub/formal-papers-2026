module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger, Thomas
   Schuster, "Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
   Materials", arXiv:2605.19896 (v1), https://arxiv.org/abs/2605.19896. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.PDE.SecondOrderHyperbolic.ParameterSensitivity
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2605_19896.StoredEnergy

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuous Inverse Problem, Adjoint Gradient, and Continuous IRGNM (`arXiv:2605.19896v1`)

Formalization of the continuous primal initial-boundary value problem (`\eqref{eq:weak_IBVP}`),
parameter-to-state sensitivity (`\mathcal{S}'`), full-state and boundary-sensor observation
operators (`\eqref{eq:full_data_obs_op}`, `\eqref{eq:sensor_data_obs_op}`), continuous tracking
objective `J(q)` (`\eqref{eq:minJ}`), backward weak adjoint state (`\eqref{eq:adjoint_eq}`),
adjoint gradient identity (`main.tex:555-556`), continuous IRGNM subproblem and projected-gradient
optimality (`\eqref{eq:IRGNMscheme_minimize}`, `\eqref{eq:projection_operator}`,
`\eqref{eq:lin_grad}`), adaptive `\alpha`, and discrepancy stopping criteria
(`\eqref{eq: choice of alpha}`, `\eqref{eq:discrepancy_principle}`) from *Adaptive Reduced-Basis
Trust-Region Methods for Defect Identification in Elastic Materials* (`arXiv:2605.19896v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19896.existsUnique_contPrimalStrongSol`,
  `Papers.arxiv_2605_19896.contPrimalSol`, `Papers.arxiv_2605_19896.contLinSolMap`,
  `Papers.arxiv_2605_19896.hasFDerivAt_contPrimalSol`: continuous $W(0, T)$ primal existence,
  uniqueness, parameter-to-state map, and Fréchet differentiability (`\eqref{eq:weak_IBVP}`).
* `Papers.arxiv_2605_19896.ObsTrajectory`, `Papers.arxiv_2605_19896.timeObsCLM`,
  `Papers.arxiv_2605_19896.fullObsOp`, `Papers.arxiv_2605_19896.pivotObsOp`,
  `Papers.arxiv_2605_19896.sensorObsOp`, `Papers.arxiv_2605_19896.sensorObsOp_integral_eq`:
  observation spaces, pointwise-in-time lift, full-data observation (`\eqref{eq:full_data_obs_op}`),
  and boundary sensor averaging operator (`\eqref{eq:sensor_data_obs_op}`).
* `Papers.arxiv_2605_19896.contForwardOp`, `Papers.arxiv_2605_19896.contJ`,
  `Papers.arxiv_2605_19896.hasFDerivAt_contForwardOp`,
  `Papers.arxiv_2605_19896.hasFDerivAt_contJ`,
  `Papers.arxiv_2605_19896.contGradJ`, `Papers.arxiv_2605_19896.contJ_exactData_le`:
  forward operator `\mathcal{F} = \mathcal{C} \circ \mathcal{S}`, continuous objective `J(q)`,
  Fréchet gradient, and exact-data discrepancy bound (`\eqref{eq:minJ}`, `\eqref{eq: IP}`).
* `Papers.arxiv_2605_19896.obsDualCLM`,
  `Papers.arxiv_2605_19896.existsUnique_contAdjointWeakSol`,
  `Papers.arxiv_2605_19896.existsUnique_contAdjointWeakSol_of_L2`,
  `Papers.arxiv_2605_19896.contAdjoint_reciprocity`,
  `Papers.arxiv_2605_19896.contGradJ_eq_adjoint_integral`: backward weak adjoint well-posedness
  (`\eqref{eq:adjoint_eq}`) and continuous adjoint gradient representation (`main.tex:555-556`).
* `Papers.arxiv_2605_19896.contLinJ`, `Papers.arxiv_2605_19896.contLinGrad`,
  `Papers.arxiv_2605_19896.hasFDerivAt_contLinJ`,
  `Papers.arxiv_2605_19896.strictConvexOn_contLinJ`,
  `Papers.arxiv_2605_19896.existsUnique_contIRGNMMinimizer`,
  `Papers.arxiv_2605_19896.isContIRGNMMinimizer_iff_proj`,
  `Papers.arxiv_2605_19896.contLinGrad_eq_adjoint_integral`,
  `Papers.arxiv_2605_19896.IsValidContAlpha`, `Papers.arxiv_2605_19896.IsContDiscrepancyIndex`:
  continuous IRGNM subproblem, exact projection fixed-point optimality, linearized adjoint gradient,
  adaptive `\alpha` choice, and discrepancy principle (`Sections 2.2-2.3`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19896v1`), Sections 2.1--2.3
(`main.tex:386-614`).

## Formalization Notes

None in the continuous formulation (`Sections 2.1-2.3`); note that coercivity on `StateV cfg` uses
`AffineElasticSystem.coercive_Qad` (derived via clamped Korn in `StoredEnergy.lean`, cf.
`README.md#formalization-notes` Item 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### Local Sobolev Inner Product and Separability Instances -/

/-- Inner product space instance on `StateV cfg` inherited from `SobolevH1Vec cfg.Ω`. -/
local instance instInnerProductSpaceStateVCont (cfg : ElasticBodyConfig) :
    InnerProductSpace ℝ (StateV cfg) :=
  @Submodule.innerProductSpace ℝ (TauCeti.PDE.SobolevH1Vec cfg.Ω) _ _ _ (StateV cfg)

/-- Separable space instance on `StateV cfg` derived via subtype second-countability. -/
local instance instSeparableSpaceStateVCont (cfg : ElasticBodyConfig) :
    TopologicalSpace.SeparableSpace (StateV cfg) := by
  have : SecondCountableTopology (TauCeti.W1p volume cfg.Ω 2) :=
    TauCeti.W1p.secondCountableTopology (by norm_num)
  have : SecondCountableTopology (TauCeti.PDE.SobolevH1Vec cfg.Ω) := inferInstance
  have : SecondCountableTopology (StateV cfg) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-! ### 1. Continuous Primal IBVP and Parameter-to-State Fréchet Sensitivity -/

section ContinuousPrimal

private lemma le_add_zero_mul_sq {a b : ℝ} (c : ℝ) (h : a ≤ b) :
    a ≤ b + (0 : ℝ) * c ^ 2 := by
  rw [zero_mul, add_zero]; exact h

/-- **Strong $W(0, T)$ existence and uniqueness for the continuous elastic wave IBVP**
(`\eqref{eq:weak_IBVP}`, `main.tex:413-425`) on `StateV cfg` / `PivotH cfg` for any admissible
parameter `q ∈ Qad sys.qa sys.qb`, compatible initial data `(u₀, u₁)`, and $H^1(0, T; H)$ body
force `t ↦ g₀ + ∫₀ᵗ g'`. -/
theorem existsUnique_contPrimalStrongSol {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q : ParamQ N_Q} (hq : q ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∃ w₀ : PivotH cfg, ∀ φ : StateV cfg,
      affineBilinForm sys q u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T))) :
    ∃ u v : ℝ → StateV cfg, ∃ aH : ℝ → PivotH cfg,
      SecondOrderHyperbolic.IsStrongSolution (pivotMap cfg) (affineBilinForm sys q) cfg.ρ T
        (fun t ↦ g₀ + ∫ s in (0 : ℝ)..t, g' s) u₀ u₁ u v aH ∧
      MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
      MemLp aH ∞ (volume.restrict (Ioc 0 T)) ∧
      (∀ w₀ : PivotH cfg,
        (∀ φ : StateV cfg, affineBilinForm sys q u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ) →
        ∀ s ∈ Icc (0 : ℝ) T,
          cfg.ρ * ‖aH s‖ ^ 2 + (sys.coercivityConst / 2) * ‖v s‖ ^ 2 ≤
            SecondOrderHyperbolic.energyEstimateConst ‖pivotMap cfg‖ ‖affineBilinForm sys q‖ cfg.ρ
              sys.coercivityConst 0 T *
              (cfg.ρ * ‖cfg.ρ⁻¹ • (g₀ - w₀)‖ ^ 2 + ‖u₁‖ ^ 2 +
                ∫ t in (0 : ℝ)..T, ‖g' t‖ ^ 2)) ∧
      (∀ u' v' aH',
        SecondOrderHyperbolic.IsStrongSolution (pivotMap cfg) (affineBilinForm sys q) cfg.ρ T
          (fun t ↦ g₀ + ∫ s in (0 : ℝ)..t, g' s) u₀ u₁ u' v' aH' →
        (∀ t ∈ Icc (0 : ℝ) T, u' t = u t) ∧
        (∀ t ∈ Icc (0 : ℝ) T, v' t = v t) ∧
        (aH' =ᵐ[volume.restrict (Ioc 0 T)] aH)) :=
  SecondOrderHyperbolic.existsUnique_isStrongSolution hT cfg.hρ_pos
    sys.hcoercivityConst_pos le_rfl (pivotMap_injective cfg) (pivotMap_denseRange cfg)
    (affineBilinForm_symm sys q)
    (fun x ↦ le_add_zero_mul_sq ‖pivotMap cfg x‖ (sys.coercive_Qad hq x))
    u₀ u₁ hw₀ g₀ hg'

/-- **Radius of the coercivity ball** around any `q₀ ∈ Qad sys.qa sys.qb` on which the affine
stiffness form `A(q)` remains uniformly coercive on `StateV cfg`. -/
def contCoercivityRadius {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) : ℝ :=
  (affineBilinForm_coercive_nbhd sys).choose_spec.choose

/-- **Uniform coercivity constant** of `A(q)` on `Metric.ball q₀ (contCoercivityRadius sys)` for
any `q₀ ∈ Qad sys.qa sys.qb`. -/
def contBallCoercivity {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) : ℝ :=
  (affineBilinForm_coercive_nbhd sys).choose

theorem contBallCoercivity_pos {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) : 0 < contBallCoercivity sys :=
  (affineBilinForm_coercive_nbhd sys).choose_spec.choose_spec.1

theorem contCoercivityRadius_pos {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) : 0 < contCoercivityRadius sys :=
  (affineBilinForm_coercive_nbhd sys).choose_spec.choose_spec.2.1

theorem contBall_coercive {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    {q : ParamQ N_Q} (hq : q ∈ Metric.ball q₀ (contCoercivityRadius sys)) (x : StateV cfg) :
    contBallCoercivity sys * ‖x‖ ^ 2 ≤
      (sys.A0 + affineBilinLinear sys q) x x + (0 : ℝ) * ‖pivotMap cfg x‖ ^ 2 := by
  have h1 : contBallCoercivity sys * ‖x‖ ^ 2 ≤ affineBilinForm sys q x x :=
    (affineBilinForm_coercive_nbhd sys).choose_spec.choose_spec.2.2 q
      ⟨q₀, hq₀, Metric.mem_ball.mp hq⟩ x
  have heq : affineBilinForm sys q x x = (sys.A0 + affineBilinLinear sys q) x x :=
    congr_fun (congr_arg DFunLike.coe (congr_fun (congr_arg DFunLike.coe
      (affineBilinForm_eq_add_linear sys q)) x)) x
  exact le_add_zero_mul_sq ‖pivotMap cfg x‖ (heq ▸ h1)

/-- **Continuous parameter-to-state solution operator `\mathcal{S}(q)`** (`main.tex:432-434`) into
`Lp (StateV cfg) 2 (volume.restrict (Ioc 0 T))` on the uniform coercivity neighborhood of
`q₀ ∈ Qad sys.qa sys.qb`. -/
def contPrimalSol {cfg : ElasticBodyConfig} {N_Q : ℕ} (sys : AffineElasticSystem cfg N_Q)
    {T : ℝ} (hT : 0 < T) {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T))) (q : ParamQ N_Q) :
    Lp (StateV cfg) 2 (volume.restrict (Ioc 0 T)) :=
  SecondOrderHyperbolic.affineStrongSolU hT cfg.hρ_pos (contBallCoercivity_pos sys) le_rfl
    (pivotMap_injective cfg) (pivotMap_denseRange cfg) sys.A0_symm (affineBilinLinear_symm sys)
    (contCoercivityRadius_pos sys) (fun _ hq x ↦ contBall_coercive sys hq₀ hq x) u₀ u₁ hw₀ g₀ hg' q

theorem contPrimalSol_def {cfg : ElasticBodyConfig} {N_Q : ℕ} (sys : AffineElasticSystem cfg N_Q)
    {T : ℝ} (hT : 0 < T) {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T))) (q : ParamQ N_Q) :
    contPrimalSol sys hT hq₀ u₀ u₁ hw₀ g₀ hg' q =
      SecondOrderHyperbolic.affineStrongSolU hT cfg.hρ_pos (contBallCoercivity_pos sys) le_rfl
        (pivotMap_injective cfg) (pivotMap_denseRange cfg) sys.A0_symm (affineBilinLinear_symm sys)
        (contCoercivityRadius_pos sys) (fun _ hq x ↦ contBall_coercive sys hq₀ hq x)
        u₀ u₁ hw₀ g₀ hg' q := by rfl

/-- **Continuous linearized state sensitivity operator `\mathcal{S}'(q_0)`** (`main.tex:577-583`)
sending `d : ParamQ N_Q` to the weak solution `\tilde{u}(d) ∈ L^2(0, T; V)` of
`\rho \partial_t^2 \tilde{u} + A(q_0)\tilde{u} = -\partial_q A(d) u(q_0)` with zero initial data. -/
def contLinSolMap {cfg : ElasticBodyConfig} {N_Q : ℕ} (sys : AffineElasticSystem cfg N_Q)
    {T : ℝ} (hT : 0 < T) {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T))) :
    ParamQ N_Q →L[ℝ] Lp (StateV cfg) 2 (volume.restrict (Ioc 0 T)) :=
  SecondOrderHyperbolic.linSolMap hT cfg.hρ_pos (contBallCoercivity_pos sys) le_rfl
    (pivotMap_injective cfg) (pivotMap_denseRange cfg) sys.A0_symm (affineBilinLinear_symm sys)
    (contCoercivityRadius_pos sys) (fun _ hq x ↦ contBall_coercive sys hq₀ hq x) u₀ u₁ hw₀ g₀ hg'

theorem contLinSolMap_def {cfg : ElasticBodyConfig} {N_Q : ℕ} (sys : AffineElasticSystem cfg N_Q)
    {T : ℝ} (hT : 0 < T) {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T))) :
    contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg' =
      SecondOrderHyperbolic.linSolMap hT cfg.hρ_pos (contBallCoercivity_pos sys) le_rfl
        (pivotMap_injective cfg) (pivotMap_denseRange cfg) sys.A0_symm (affineBilinLinear_symm sys)
        (contCoercivityRadius_pos sys) (fun _ hq x ↦ contBall_coercive sys hq₀ hq x)
        u₀ u₁ hw₀ g₀ hg' := by rfl

/-- Zero-initial-data compatibility witness `A(q) 0 = 0` on the coercivity neighborhood. -/
theorem zeroInitCompat {cfg : ElasticBodyConfig} {N_Q : ℕ} (sys : AffineElasticSystem cfg N_Q)
    (q₀ : ParamQ N_Q) :
    ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) 0 φ = ⟪w₀, pivotMap cfg φ⟫_ℝ :=
  fun _ _ ↦ ⟨0, fun _ ↦ by simp only [map_zero, zero_apply, inner_zero_left]⟩

/-- $L^2(0, T; H)$ membership of `t ↦ g₁ + ∫₀ᵗ g''` for $H^2(0, T; H)$ body forces. -/
theorem memLp_forcingDeriv_of_H2 {cfg : ElasticBodyConfig} {T : ℝ}
    (g₁ : PivotH cfg) {g'' : ℝ → PivotH cfg}
    (hg'' : MemLp g'' 2 (volume.restrict (Ioc 0 T))) :
    MemLp (fun t ↦ g₁ + ∫ s in (0 : ℝ)..t, g'' s) 2 (volume.restrict (Ioc 0 T)) :=
  SecondOrderHyperbolic.IsStrongSolution.memLp_displacement
    (ι := (0 : PivotH cfg →L[ℝ] PivotH cfg)) (aForm := 0) (ρ := 0) (f := 0) (u₁ := 0)
    ⟨hg'', MemLp.zero, fun _ _ ↦ rfl, fun _ _ ↦ by simp, Eventually.of_forall fun _ _ ↦ by simp⟩

/-- **Unconditional Fréchet differentiability of `contPrimalSol` into `L²(0, T; V)`**
(`main.tex:435-436`) at `q₀ ∈ Qad sys.qa sys.qb` for homogeneous initial conditions `(0, 0)` and
$H^2(0, T; H)$ forcing `l(t) = ∫₀ᵗ (g₁ + ∫₀ˢ g'')`. -/
theorem hasFDerivAt_contPrimalSol {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (g₁ : PivotH cfg) {g'' : ℝ → PivotH cfg}
    (hg'' : MemLp g'' 2 (volume.restrict (Ioc 0 T))) :
    HasFDerivAt
      (contPrimalSol sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0 (memLp_forcingDeriv_of_H2 g₁ hg''))
      (contLinSolMap sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0 (memLp_forcingDeriv_of_H2 g₁ hg''))
      q₀ :=
  SecondOrderHyperbolic.hasFDerivAt_affineStrongSol_V hT cfg.hρ_pos (contBallCoercivity_pos sys)
    le_rfl (pivotMap_injective cfg) (pivotMap_denseRange cfg) sys.A0_symm
    (affineBilinLinear_symm sys) (contCoercivityRadius_pos sys)
    (fun _ hq x ↦ contBall_coercive sys hq₀ hq x) g₁ hg''

end ContinuousPrimal

/-! ### 2. Observation Spaces, Pointwise-in-Time Lift, Full-State & Boundary Sensor Operators -/

section ObservationOperators

/-- Space-time observation Bochner space `\mathscr{C} = L^2(0, T; C)` (`main.tex:440`). -/
abbrev ObsTrajectory (T : ℝ) (ObsC : Type*) [NormedAddCommGroup ObsC] :=
  Lp ObsC 2 (volume.restrict (Set.Ioc 0 T))

/-- Pointwise-in-time bounded linear lift `\mathcal{C} : L^2(0, T; V) \to L^2(0, T; C)`
(`main.tex:442-443`). -/
def timeObsCLM {V ObsC : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (T : ℝ) (C_op : V →L[ℝ] ObsC) :
    ObsTrajectory T V →L[ℝ] ObsTrajectory T ObsC :=
  C_op.compLpL 2 (volume.restrict (Set.Ioc 0 T))

theorem timeObsCLM_def {V ObsC : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (T : ℝ) (C_op : V →L[ℝ] ObsC) :
    timeObsCLM T C_op = C_op.compLpL 2 (volume.restrict (Set.Ioc 0 T)) := by rfl

theorem coeFn_timeObsCLM {V ObsC : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (T : ℝ) (C_op : V →L[ℝ] ObsC) (u : ObsTrajectory T V) :
    (timeObsCLM T C_op u : ℝ → ObsC) =ᵐ[volume.restrict (Set.Ioc 0 T)] fun t ↦ C_op (u t) :=
  C_op.coeFn_compLpL u

theorem norm_timeObsCLM_le {V ObsC : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (T : ℝ) (C_op : V →L[ℝ] ObsC) :
    ‖timeObsCLM T C_op‖ ≤ ‖C_op‖ :=
  ContinuousLinearMap.norm_compLpL_le C_op

theorem norm_timeObsCLM_apply_le {V ObsC : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (T : ℝ) (C_op : V →L[ℝ] ObsC) (u : ObsTrajectory T V) :
    ‖timeObsCLM T C_op u‖ ≤ ‖C_op‖ * ‖u‖ :=
  ((timeObsCLM T C_op).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_timeObsCLM_le T C_op) (norm_nonneg u))

/-- Pointwise injectivity of `C_op : V →L[ℝ] ObsC` implies injectivity of `timeObsCLM T C_op` on
`L^2(0, T; V)` (`main.tex:442`). -/
theorem timeObsCLM_injective {V ObsC : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (T : ℝ) {C_op : V →L[ℝ] ObsC} (hC : Function.Injective C_op) :
    Function.Injective (timeObsCLM T C_op) := by
  intro u₁ u₂ heq
  rw [← sub_eq_zero, ← map_sub] at heq
  have hae : (timeObsCLM T C_op (u₁ - u₂) : ℝ → ObsC) =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mp heq
  have hu_ae : ((u₁ - u₂ : ObsTrajectory T V) : ℝ → V) =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
    filter_upwards [coeFn_timeObsCLM T C_op (u₁ - u₂), hae] with t hc h0
    exact hC (hc.symm.trans (h0.trans (map_zero C_op).symm))
  exact sub_eq_zero.mp (Lp.eq_zero_iff_ae_eq_zero.mpr hu_ae)

/-- Full-state displacement observation operator `\mathcal{C}_{\mathrm{id}} : V \to V`
(`\eqref{eq:full_data_obs_op}`, `main.tex:446-450`). -/
def fullObsOp (cfg : ElasticBodyConfig) : StateV cfg →L[ℝ] StateV cfg :=
  ContinuousLinearMap.id ℝ (StateV cfg)

@[simp]
theorem fullObsOp_apply (cfg : ElasticBodyConfig) (v : StateV cfg) :
    fullObsOp cfg v = v := by rfl

theorem fullObsOp_injective (cfg : ElasticBodyConfig) :
    Function.Injective (fullObsOp cfg) :=
  Function.injective_id

theorem norm_fullObsOp_le (cfg : ElasticBodyConfig) :
    ‖fullObsOp cfg‖ ≤ 1 :=
  ContinuousLinearMap.norm_id_le

/-- Pivot $L^2(\Omega; \mathbb{R}^3)$ displacement observation operator `pivotObsOp := pivotMap cfg`
(`main.tex:451-452`). -/
def pivotObsOp (cfg : ElasticBodyConfig) : StateV cfg →L[ℝ] PivotH cfg :=
  pivotMap cfg

@[simp]
theorem pivotObsOp_apply (cfg : ElasticBodyConfig) (v : StateV cfg) :
    pivotObsOp cfg v = pivotMap cfg v := by rfl

theorem pivotObsOp_injective (cfg : ElasticBodyConfig) :
    Function.Injective (pivotObsOp cfg) :=
  pivotMap_injective cfg

/-- Mixed-Dirichlet Poincaré gradient-to-pivot control (`main.tex:451-452`): `‖pivotObsOp cfg v‖_H`
and `‖∇v‖_{L^2}` are bounded above by `‖v‖_V` while `‖v‖_V` is controlled by `‖∇v‖_{L^2}`. -/
theorem exists_pivotObsOp_poincare_bound (cfg : ElasticBodyConfig) :
    ∃ cP : ℝ, 0 < cP ∧ ∀ v : StateV cfg,
      ‖pivotObsOp cfg v‖ ≤ ‖v‖ ∧
      cP * ‖v‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevGradL (v : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ ^ 2 := by
  obtain ⟨cP, hcP, hP⟩ := exists_mixedPoincare cfg
  exact ⟨cP, hcP, fun v ↦ ⟨norm_pivotMap_le cfg v, hP v⟩⟩

/-- Boundary surface `L^2(\partial\Omega; \mathbb{R}^3)` vector space for sensor weights (`g_c`). -/
abbrev BoundarySensorWeight (cfg : ElasticBodyConfig) :=
  PiLp 2 (fun _ : Fin 3 ↦
    Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))))

/-- **Boundary sensor averaging observation operator `\mathcal{C}_{\mathrm{sens}}`**
(`\eqref{eq:sensor_data_obs_op}`, `main.tex:456-470`) mapping `v ∈ StateV cfg` to the `N_c`-vector
of boundary `L^2(\partial\Omega; \mathbb{R}^3)` pairings against sensor weights `g_sens`. -/
def sensorObsOp (cfg : ElasticBodyConfig) {N_c : ℕ}
    (g_sens : Fin N_c → BoundarySensorWeight cfg) :
    StateV cfg →L[ℝ] EuclideanSpace ℝ (Fin N_c) :=
  let trL : StateV cfg →L[ℝ] BoundarySensorWeight cfg :=
    (TauCeti.PDE.vecFrontierTraceEuclidL (d := 3) (by omega) cfg.hbdd_lipschitz).comp
      (TauCeti.PDE.mixedDirichletSubmodule (d := 3) (by omega) cfg.hbdd_lipschitz cfg.ΓD).subtypeL
  ∑ c : Fin N_c,
    ((innerSL ℝ (g_sens c)).comp trL).smulRight (EuclideanSpace.single c (1 : ℝ))

@[simp]
theorem sensorObsOp_apply (cfg : ElasticBodyConfig) {N_c : ℕ}
    (g_sens : Fin N_c → BoundarySensorWeight cfg) (v : StateV cfg) (c : Fin N_c) :
    sensorObsOp cfg g_sens v c =
      ⟪g_sens c, TauCeti.PDE.vecFrontierTraceEuclidL (d := 3) (by omega) cfg.hbdd_lipschitz
        (v : TauCeti.PDE.SobolevH1Vec cfg.Ω)⟫_ℝ := by
  simp only [sensorObsOp, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply]
  change (Finset.sum Finset.univ (fun i : Fin N_c ↦ _ • EuclideanSpace.single i (1 : ℝ))).ofLp c = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single, PiLp.ofLp_single,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

theorem sensorObsOp_eq_toLp (cfg : ElasticBodyConfig) {N_c : ℕ}
    (g_sens : Fin N_c → BoundarySensorWeight cfg) (v : StateV cfg) :
    sensorObsOp cfg g_sens v =
      WithLp.toLp 2 (fun c ↦ ⟪g_sens c,
        TauCeti.PDE.vecFrontierTraceEuclidL (d := 3) (by omega) cfg.hbdd_lipschitz
          (v : TauCeti.PDE.SobolevH1Vec cfg.Ω)⟫_ℝ) := by
  ext c; exact sensorObsOp_apply cfg g_sens v c

/-- **Surface-integral formula for `sensorObsOp`** matching `\eqref{eq:sensor_data_obs_op}`
(`main.tex:463-466`). -/
theorem sensorObsOp_integral_eq (cfg : ElasticBodyConfig) {N_c : ℕ}
    (g_sens : Fin N_c → BoundarySensorWeight cfg) (v : StateV cfg) (c : Fin N_c) :
    sensorObsOp cfg g_sens v c =
      ∫ ξ, (∑ i : Fin 3, g_sens c i ξ *
        TauCeti.PDE.frontierTraceEuclidL (d := 3) (by omega) cfg.hbdd_lipschitz
          ((v : TauCeti.PDE.SobolevH1Vec cfg.Ω) i) ξ)
        ∂TauCeti.PDE.euclideanSurfaceMeasure (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))
  let tr_f : Fin 3 → Lp ℝ 2 σ := fun i ↦
    TauCeti.PDE.frontierTraceEuclidL (d := 3) (by omega) cfg.hbdd_lipschitz
      ((v : TauCeti.PDE.SobolevH1Vec cfg.Ω) i)
  rw [sensorObsOp_apply, PiLp.inner_apply]
  have hint : ∀ i : Fin 3, Integrable (fun ξ ↦ g_sens c i ξ * tr_f i ξ) σ := fun i ↦
    (Lp.memLp (g_sens c i)).integrable_mul (Lp.memLp (tr_f i))
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.PDE.vecFrontierTraceEuclidL_apply, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
    dsimp only [tr_f]; rw [RCLike.inner_apply, conj_trivial, mul_comm])

end ObservationOperators

/-! ### 3. Forward Operator, Continuous Objective `J(q)`, Fréchet Gradient & Noise Bound -/

section ForwardAndObjective

private lemma hasFDerivAt_half_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y_δ y₀ : H) :
    HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y - y_δ‖ ^ 2) (innerSL ℝ (y₀ - y_δ)) y₀ := by
  have hd : HasFDerivAt (fun y : H ↦ y - y_δ) (ContinuousLinearMap.id ℝ H) y₀ :=
    (hasFDerivAt_id y₀).sub_const y_δ
  have hin := (hd.inner ℝ hd).const_smul (1 / 2 : ℝ)
  have hfun : ((1 / 2 : ℝ) • fun y : H ↦ ⟪y - y_δ, y - y_δ⟫_ℝ) =
      fun y : H ↦ (1 / 2 : ℝ) * ‖y - y_δ‖ ^ 2 :=
    funext fun y ↦ by rw [Pi.smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  have hclm : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (y₀ - y_δ, y₀ - y_δ)).comp
      ((ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H))) =
      innerSL ℝ (y₀ - y_δ) := by
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm h (y₀ - y_δ)]; ring
  rwa [hfun, hclm] at hin

private lemma euclidean_eq_sum_single {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) :
    e = ∑ p : Fin n, e p • EuclideanSpace.single p (1 : ℝ) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single, PiLp.ofLp_single,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- **Continuous forward operator `\mathcal{F}(q) = \mathcal{C}(\mathcal{S}(q))`** (`main.tex:478`)
mapping `ParamQ N_Q` into `ObsTrajectory T ObsC = L^2(0, T; ObsC)`. -/
def contForwardOp {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) (q : ParamQ N_Q) :
    ObsTrajectory T ObsC :=
  timeObsCLM T C_op (contPrimalSol sys hT hq₀ u₀ u₁ hw₀ g₀ hg' q)

theorem contForwardOp_def {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) (q : ParamQ N_Q) :
    contForwardOp sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op q =
      timeObsCLM T C_op (contPrimalSol sys hT hq₀ u₀ u₁ hw₀ g₀ hg' q) := by rfl

/-- **Continuous tracking objective `J(q) = \frac{1}{2} \|\mathcal{F}(q) - y^\delta\|^2`**
(`\eqref{eq:minJ}`, `main.tex:476`). -/
def contJ {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) (y_δ : ObsTrajectory T ObsC) (q : ParamQ N_Q) : ℝ :=
  (1 / 2 : ℝ) * ‖contForwardOp sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op q - y_δ‖ ^ 2

theorem contJ_def {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) (y_δ : ObsTrajectory T ObsC) (q : ParamQ N_Q) :
    contJ sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op y_δ q =
      (1 / 2 : ℝ) * ‖contForwardOp sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op q - y_δ‖ ^ 2 := by rfl

theorem contJ_nonneg {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) (y_δ : ObsTrajectory T ObsC) (q : ParamQ N_Q) :
    0 ≤ contJ sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op y_δ q :=
  mul_nonneg (by norm_num) (sq_nonneg _)

/-- **Fréchet differentiability of `\mathcal{F} = \mathcal{C} \circ \mathcal{S}`**
(`main.tex:478`, `505`). -/
theorem hasFDerivAt_contForwardOp {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (g₁ : PivotH cfg) {g'' : ℝ → PivotH cfg}
    (hg'' : MemLp g'' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) :
    HasFDerivAt
      (contForwardOp sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0
        (memLp_forcingDeriv_of_H2 g₁ hg'') C_op)
      ((timeObsCLM T C_op).comp
        (contLinSolMap sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0
          (memLp_forcingDeriv_of_H2 g₁ hg'')))
      q₀ :=
  (timeObsCLM T C_op).hasFDerivAt.comp q₀ (hasFDerivAt_contPrimalSol sys hT hq₀ g₁ hg'')

/-- **Riesz gradient `\nabla J(q_0) ∈ \mathscr{Q}`** of the continuous objective `contJ` at `q₀`
(`main.tex:555`). -/
def contGradJ {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) (y_δ : ObsTrajectory T ObsC) : ParamQ N_Q :=
  ∑ p : Fin N_Q,
    ⟪contForwardOp sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op q₀ - y_δ,
      timeObsCLM T C_op (contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg'
        (EuclideanSpace.single p 1))⟫_ℝ •
      EuclideanSpace.single p 1

theorem inner_contGradJ_eq {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) (y_δ : ObsTrajectory T ObsC) (e : ParamQ N_Q) :
    ⟪contGradJ sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op y_δ, e⟫_ℝ =
      ⟪contForwardOp sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op q₀ - y_δ,
        timeObsCLM T C_op (contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg' e)⟫_ℝ := by
  let L : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC :=
    (timeObsCLM T C_op).comp (contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg')
  let r₀ : ObsTrajectory T ObsC :=
    contForwardOp sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op q₀ - y_δ
  have he : e = ∑ p : Fin N_Q, e p • EuclideanSpace.single p (1 : ℝ) :=
    euclidean_eq_sum_single e
  change ⟪∑ p : Fin N_Q, ⟪r₀, L (EuclideanSpace.single p 1)⟫_ℝ •
      EuclideanSpace.single p 1, e⟫_ℝ = ⟪r₀, L e⟫_ℝ
  conv_rhs => rw [he, map_sum, inner_sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsingle : ⟪EuclideanSpace.single p (1 : ℝ), e⟫_ℝ = e p := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [real_inner_smul_left, hsingle, map_smul, real_inner_smul_right, mul_comm]

/-- **Fréchet differentiability of `contJ`** with Riesz gradient `contGradJ` (`\eqref{eq:minJ}`,
`main.tex:476`, `555`). -/
theorem hasFDerivAt_contJ {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (g₁ : PivotH cfg) {g'' : ℝ → PivotH cfg}
    (hg'' : MemLp g'' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) (y_δ : ObsTrajectory T ObsC) :
    HasFDerivAt
      (contJ sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0
        (memLp_forcingDeriv_of_H2 g₁ hg'') C_op y_δ)
      (innerSL ℝ (contGradJ sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0
        (memLp_forcingDeriv_of_H2 g₁ hg'') C_op y_δ))
      q₀ := by
  have hcomp := (hasFDerivAt_half_norm_sub_sq y_δ
    (contForwardOp sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0
      (memLp_forcingDeriv_of_H2 g₁ hg'') C_op q₀)).comp q₀
    (hasFDerivAt_contForwardOp sys hT hq₀ g₁ hg'' C_op)
  have hclm : (innerSL ℝ (contForwardOp sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0
        (memLp_forcingDeriv_of_H2 g₁ hg'') C_op q₀ - y_δ)).comp
      ((timeObsCLM T C_op).comp (contLinSolMap sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0
        (memLp_forcingDeriv_of_H2 g₁ hg''))) =
      innerSL ℝ (contGradJ sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0
        (memLp_forcingDeriv_of_H2 g₁ hg'') C_op y_δ) := by
    ext e
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact (inner_contGradJ_eq sys hT hq₀ 0 0 (zeroInitCompat sys q₀) 0
      (memLp_forcingDeriv_of_H2 g₁ hg'') C_op y_δ e).symm
  rwa [hclm] at hcomp

/-- **Exact-data noise bound on `contJ`** (`\eqref{eq: IP}`, `main.tex:479-487`): if
`contForwardOp ... q_e = y_e` and `‖y_e - y_δ‖ ≤ δ`, then `contJ ... y_δ q_e ≤ (1 / 2) * δ ^ 2`,
and for `0 < δ` and `1 < τ`, `contJ ... y_δ q_e < (1 / 2) * (τ * δ) ^ 2`. -/
theorem contJ_exactData_le {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) {y_e y_δ : ObsTrajectory T ObsC} {q_e : ParamQ N_Q} {δ : ℝ}
    (hδ : 0 ≤ δ) (hexact : contForwardOp sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op q_e = y_e)
    (hnoise : ‖y_e - y_δ‖ ≤ δ) :
    contJ sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op y_δ q_e ≤ (1 / 2 : ℝ) * δ ^ 2 ∧
      ∀ τ : ℝ, 0 < δ → 1 < τ →
        contJ sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op y_δ q_e < (1 / 2 : ℝ) * (τ * δ) ^ 2 := by
  have hle : contJ sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op y_δ q_e ≤ (1 / 2 : ℝ) * δ ^ 2 := by
    rw [contJ_def, hexact]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnoise 2) (by norm_num)
  refine ⟨hle, fun τ hδ_pos hτ ↦ hle.trans_lt ?_⟩
  have hlt : δ < τ * δ := lt_mul_of_one_lt_left hδ_pos hτ
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hδ two_ne_zero) (by norm_num)

end ForwardAndObjective

/-! ### 4. Continuous Adjoint State and Adjoint Gradient Representation -/

section AdjointAndGradient

/-- Dual observation functional `r ↦ (v ↦ ⟪r, C_op v⟫_ℝ)` in `ObsC →L[ℝ] StrongDual ℝ V`
for `\eqref{eq:adjoint_eq}` (`main.tex:530`). -/
def obsDualCLM {V ObsC : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (C_op : V →L[ℝ] ObsC) : ObsC →L[ℝ] StrongDual ℝ V :=
  (C_op.precomp ℝ).comp (innerSL ℝ)

@[simp]
theorem obsDualCLM_apply {V ObsC : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (C_op : V →L[ℝ] ObsC) (r : ObsC) (v : V) :
    obsDualCLM C_op r v = ⟪r, C_op v⟫_ℝ := by rfl

/-- **Backward weak existence and uniqueness for the continuous adjoint equation**
(`\eqref{eq:adjoint_eq}`, `main.tex:528-541`) for any `q ∈ Qad sys.qa sys.qb`, zero terminal data,
and $H^1(0, T; C)$ observation residual `t ↦ r_T - ∫ₜᵀ r'`. -/
theorem existsUnique_contAdjointWeakSol {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q : ParamQ N_Q} (hq : q ∈ Qad sys.qa sys.qb)
    (C_op : StateV cfg →L[ℝ] ObsC) (r_T : ObsC) {r' : ℝ → ObsC}
    (hr' : MemLp r' 2 (volume.restrict (Ioc 0 T))) :
    ∃ p : ℝ → StateV cfg, ∃ v_p : ℝ → PivotH cfg, ∃ bDual : ℝ → StrongDual ℝ (StateV cfg),
      SecondOrderHyperbolic.IsBackwardWeakSolution (pivotMap cfg) (affineBilinForm sys q) cfg.ρ T
        (fun t ↦ (pivotMap cfg).gelfandDual ((0 : ℝ → PivotH cfg) t) +
          (-obsDualCLM C_op r_T - ∫ s in t..T, (-(obsDualCLM C_op ∘ r')) s))
        0 0 p v_p bDual ∧
      MemLp p ∞ (volume.restrict (Ioc 0 T)) ∧
      MemLp v_p ∞ (volume.restrict (Ioc 0 T)) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        cfg.ρ * ‖v_p s‖ ^ 2 + (sys.coercivityConst / 2) * ‖p s‖ ^ 2 ≤
          SecondOrderHyperbolic.energyEstimateConst ‖pivotMap cfg‖ ‖affineBilinForm sys q‖ cfg.ρ
            sys.coercivityConst 0 T *
            (cfg.ρ * ‖(0 : PivotH cfg)‖ ^ 2 + ‖(0 : StateV cfg)‖ ^ 2 +
              ‖-obsDualCLM C_op r_T‖ ^ 2 +
              (∫ t in (0 : ℝ)..T, ‖(0 : ℝ → PivotH cfg) t‖ ^ 2) +
              (∫ t in (0 : ℝ)..T, ‖(-(obsDualCLM C_op ∘ r')) t‖ ^ 2))) ∧
      (∀ p' v_p' bDual',
        SecondOrderHyperbolic.IsBackwardWeakSolution (pivotMap cfg) (affineBilinForm sys q) cfg.ρ T
          (fun t ↦ (pivotMap cfg).gelfandDual ((0 : ℝ → PivotH cfg) t) +
            (-obsDualCLM C_op r_T - ∫ s in t..T, (-(obsDualCLM C_op ∘ r')) s))
          0 0 p' v_p' bDual' →
        (∀ t ∈ Icc (0 : ℝ) T, p' t = p t) ∧
        (∀ t ∈ Icc (0 : ℝ) T, v_p' t = v_p t) ∧
        (bDual' =ᵐ[volume.restrict (Ioc 0 T)] bDual)) :=
  SecondOrderHyperbolic.existsUnique_isBackwardWeakSolution hT cfg.hρ_pos sys.hcoercivityConst_pos
    le_rfl (pivotMap_injective cfg) (pivotMap_denseRange cfg) (affineBilinForm_symm sys q)
    (fun x ↦ le_add_zero_mul_sq ‖pivotMap cfg x‖ (sys.coercive_Qad hq x))
    0 0 (MemLp.zero (ε := PivotH cfg)) (-obsDualCLM C_op r_T)
    ((obsDualCLM C_op).comp_memLp' hr').neg

/-- **Backward weak existence and uniqueness for $L^2(0, T; H)$ adjoint forcing** on
`StateV cfg` / `PivotH cfg`. -/
theorem existsUnique_contAdjointWeakSol_of_L2 {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q : ParamQ N_Q} (hq : q ∈ Qad sys.qa sys.qb)
    {g : ℝ → PivotH cfg} (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) :
    ∃ p : ℝ → StateV cfg, ∃ v_p : ℝ → PivotH cfg, ∃ bDual : ℝ → StrongDual ℝ (StateV cfg),
      SecondOrderHyperbolic.IsBackwardWeakSolution (pivotMap cfg) (affineBilinForm sys q) cfg.ρ T
        ((pivotMap cfg).gelfandDual ∘ g) 0 0 p v_p bDual ∧
      MemLp p ∞ (volume.restrict (Ioc 0 T)) ∧
      MemLp v_p ∞ (volume.restrict (Ioc 0 T)) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        cfg.ρ * ‖v_p s‖ ^ 2 + (sys.coercivityConst / 2) * ‖p s‖ ^ 2 ≤
          SecondOrderHyperbolic.energyEstimateConst ‖pivotMap cfg‖ ‖affineBilinForm sys q‖ cfg.ρ
            sys.coercivityConst 0 T *
            (cfg.ρ * ‖(0 : PivotH cfg)‖ ^ 2 + ‖(0 : StateV cfg)‖ ^ 2 +
              ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2)) ∧
      (∀ p' v_p' bDual',
        SecondOrderHyperbolic.IsBackwardWeakSolution (pivotMap cfg) (affineBilinForm sys q) cfg.ρ T
          ((pivotMap cfg).gelfandDual ∘ g) 0 0 p' v_p' bDual' →
        (∀ t ∈ Icc (0 : ℝ) T, p' t = p t) ∧
        (∀ t ∈ Icc (0 : ℝ) T, v_p' t = v_p t) ∧
        (bDual' =ᵐ[volume.restrict (Ioc 0 T)] bDual)) :=
  SecondOrderHyperbolic.existsUnique_isBackwardWeakSolution_of_L2 hT cfg.hρ_pos
    sys.hcoercivityConst_pos le_rfl (pivotMap_injective cfg) (pivotMap_denseRange cfg)
    (affineBilinForm_symm sys q)
    (fun x ↦ le_add_zero_mul_sq ‖pivotMap cfg x‖ (sys.coercive_Qad hq x))
    0 0 hg

/-- **Continuous weak–strong adjoint reciprocity (`main.tex:555-556`)**: pairing a strong
zero-initial-data linearized state solution `(u_lin, v_lin, aH_lin)` of
`\rho \partial_t^2 u_{\mathrm{lin}} + A(q_0) u_{\mathrm{lin}} = -\partial_q A(e) u` with a backward
weak adjoint solution `(p, v_p, bDual)` of `\eqref{eq:adjoint_eq}` yields
`\int_0^T \langle r(t), \mathcal{C} u_{\mathrm{lin}}(t)\rangle_C\,\mathrm{d}t =
\int_0^T \langle (\partial_q A(e))' u(t), p(t)\rangle_{V', V}\,\mathrm{d}t`. -/
theorem contAdjoint_reciprocity {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 ≤ T)
    (q₀ e : ParamQ N_Q) (C_op : StateV cfg →L[ℝ] ObsC)
    {u u_lin v_lin p : ℝ → StateV cfg} {f_lin aH_lin v_p : ℝ → PivotH cfg}
    {bDual : ℝ → StrongDual ℝ (StateV cfg)} {r : ℝ → ObsC}
    (hu_lin : SecondOrderHyperbolic.IsStrongSolution (pivotMap cfg) (affineBilinForm sys q₀) cfg.ρ T
      f_lin 0 0 u_lin v_lin aH_lin)
    (hf_lin : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : StateV cfg,
      ⟪f_lin t, pivotMap cfg φ⟫_ℝ = -(affineBilinLinear sys e (u t) φ))
    (hp : SecondOrderHyperbolic.IsBackwardWeakSolution (pivotMap cfg) (affineBilinForm sys q₀)
      cfg.ρ T (fun t ↦ -obsDualCLM C_op (r t)) 0 0 p v_p bDual) :
    ∫ t in (0 : ℝ)..T, ⟪r t, C_op (u_lin t)⟫_ℝ =
      ∫ t in (0 : ℝ)..T, affineBilinLinear sys e (u t) (p t) := by
  have hrec := SecondOrderHyperbolic.strong_weak_adjoint_reciprocity_zero hT hu_lin hp
  let lhsFn : ℝ → ℝ := fun t ↦ ⟪f_lin t, pivotMap cfg (p t)⟫_ℝ
  let rhsFn : ℝ → ℝ := fun t ↦ affineBilinLinear sys e (u t) (p t)
  have hpt : lhsFn =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ -(rhsFn t) :=
    hf_lin.mono fun t ht ↦ ht (p t)
  have hL_ae : (∫ t, lhsFn t ∂volume.restrict (Ioc 0 T)) =
      ∫ t, -(rhsFn t) ∂volume.restrict (Ioc 0 T) :=
    integral_congr_ae hpt
  have hL_neg : (∫ t, -(rhsFn t) ∂volume.restrict (Ioc 0 T)) =
      -(∫ t, rhsFn t ∂volume.restrict (Ioc 0 T)) :=
    integral_neg rhsFn
  have hL : (∫ t in (0 : ℝ)..T, lhsFn t) = -(∫ t in (0 : ℝ)..T, rhsFn t) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    exact hL_ae.trans hL_neg
  let obsFn : ℝ → ℝ := fun t ↦ ⟪r t, C_op (u_lin t)⟫_ℝ
  have hptR : (fun t ↦ (-obsDualCLM C_op (r t)) (u_lin t)) = fun t ↦ -(obsFn t) := rfl
  have hR : (∫ t in (0 : ℝ)..T, (-obsDualCLM C_op (r t)) (u_lin t)) =
      -(∫ t in (0 : ℝ)..T, obsFn t) := by
    rw [hptR]
    exact intervalIntegral.integral_neg (f := obsFn)
  have hneg : -(∫ t in (0 : ℝ)..T, rhsFn t) = -(∫ t in (0 : ℝ)..T, obsFn t) :=
    hL.symm.trans (hrec.trans hR)
  exact (neg_inj.mp hneg).symm

/-- **Continuous adjoint representation of `\langle \nabla J(q_0), e \rangle_{\mathscr{Q}}`**
(`main.tex:555-556`). -/
theorem contGradJ_eq_adjoint_integral {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) (y_δ : ObsTrajectory T ObsC) (e : ParamQ N_Q)
    {u u_lin v_lin p : ℝ → StateV cfg} {f_lin aH_lin v_p : ℝ → PivotH cfg}
    {bDual : ℝ → StrongDual ℝ (StateV cfg)}
    (hu_ae : (contPrimalSol sys hT hq₀ u₀ u₁ hw₀ g₀ hg' q₀ : ℝ → StateV cfg) =ᵐ[
      volume.restrict (Ioc 0 T)] u)
    (hulin_ae : (contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg' e : ℝ → StateV cfg) =ᵐ[
      volume.restrict (Ioc 0 T)] u_lin)
    (hu_lin : SecondOrderHyperbolic.IsStrongSolution (pivotMap cfg) (affineBilinForm sys q₀) cfg.ρ T
      f_lin 0 0 u_lin v_lin aH_lin)
    (hf_lin : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : StateV cfg,
      ⟪f_lin t, pivotMap cfg φ⟫_ℝ = -(affineBilinLinear sys e (u t) φ))
    (hp : SecondOrderHyperbolic.IsBackwardWeakSolution (pivotMap cfg) (affineBilinForm sys q₀)
      cfg.ρ T (fun t ↦ -obsDualCLM C_op (C_op (u t) - y_δ t)) 0 0 p v_p bDual) :
    ⟪contGradJ sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op y_δ, e⟫_ℝ =
      ∫ t in (0 : ℝ)..T, affineBilinLinear sys e (u t) (p t) := by
  let S₀ : Lp (StateV cfg) 2 (volume.restrict (Ioc 0 T)) :=
    contPrimalSol sys hT hq₀ u₀ u₁ hw₀ g₀ hg' q₀
  let Se : Lp (StateV cfg) 2 (volume.restrict (Ioc 0 T)) :=
    contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg' e
  let F₀ : ObsTrajectory T ObsC := timeObsCLM T C_op S₀
  let L_e : ObsTrajectory T ObsC := timeObsCLM T C_op Se
  have hinner : ⟪contGradJ sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op y_δ, e⟫_ℝ = ⟪F₀ - y_δ, L_e⟫_ℝ :=
    inner_contGradJ_eq sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op y_δ e
  have hF_ae : (F₀ : ℝ → ObsC) =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ C_op (S₀ t) :=
    coeFn_timeObsCLM T C_op S₀
  have hsub_ae : ((F₀ - y_δ : ObsTrajectory T ObsC) : ℝ → ObsC) =ᵐ[
      volume.restrict (Ioc 0 T)] fun t ↦ F₀ t - y_δ t := Lp.coeFn_sub F₀ y_δ
  have hL_ae : (L_e : ℝ → ObsC) =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ C_op (Se t) :=
    coeFn_timeObsCLM T C_op Se
  let d₀ : ObsTrajectory T ObsC := F₀ - y_δ
  have hpt : (fun t ↦ ⟪(d₀ : ℝ → ObsC) t, (L_e : ℝ → ObsC) t⟫_ℝ) =ᵐ[
      volume.restrict (Ioc 0 T)] fun t ↦ ⟪C_op (u t) - y_δ t, C_op (u_lin t)⟫_ℝ := by
    filter_upwards [hsub_ae, hF_ae, hu_ae, hL_ae, hulin_ae] with t hsub hF hu hL hulin
    have h1 : (d₀ : ℝ → ObsC) t = C_op (u t) - y_δ t := by
      have hs : (d₀ : ℝ → ObsC) t = (F₀ : ℝ → ObsC) t - (y_δ : ℝ → ObsC) t := hsub
      exact hs.trans (congrArg (· - (y_δ : ℝ → ObsC) t) (hF.trans (congrArg C_op hu)))
    have h2 : (L_e : ℝ → ObsC) t = C_op (u_lin t) := hL.trans (congrArg C_op hulin)
    exact congrArg₂ (inner ℝ) h1 h2
  have hL2_ae : ⟪d₀, L_e⟫_ℝ =
      ∫ t, ⟪C_op (u t) - y_δ t, C_op (u_lin t)⟫_ℝ ∂volume.restrict (Ioc 0 T) := by
    have hdef : ⟪d₀, L_e⟫_ℝ =
        ∫ t, ⟪(d₀ : ℝ → ObsC) t, (L_e : ℝ → ObsC) t⟫_ℝ ∂volume.restrict (Ioc 0 T) := by
      rw [L2.inner_def]
    exact hdef.trans (integral_congr_ae hpt)
  have hL2 : ⟪d₀, L_e⟫_ℝ = ∫ t in (0 : ℝ)..T, ⟪C_op (u t) - y_δ t, C_op (u_lin t)⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact hL2_ae
  have hrec := contAdjoint_reciprocity sys hT.le q₀ e C_op hu_lin hf_lin hp
  exact hinner.trans (hL2.trans hrec)

end AdjointAndGradient

/-! ### 5. Continuous IRGNM Subproblem, Projection Optimality, Adaptive `α` & Discrepancy -/

section ContinuousIRGNM

private lemma norm_affine_combo_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} (hab : a + b = 1) (x y : H) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have hb : b = 1 - a := by linarith
  rw [hb, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- **Continuous Tikhonov-regularized Gauss–Newton linearized objective**
`\tilde{J}(d; q, \alpha) = \frac{1}{2}\|\mathcal{F}(q) + \mathcal{F}'(q) d - y^\delta\|^2 +
\frac{\alpha}{2}\|q + d - q_\circ\|^2` (`\eqref{eq:IRGNMscheme_minimize}`, `main.tex:505`). -/
def contLinJ {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC] [NormedSpace ℝ ObsC]
    (F_val : ObsTrajectory T ObsC) (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC)
    (y_δ : ObsTrajectory T ObsC) (q_circ q : ParamQ N_Q) (α : ℝ) (d : ParamQ N_Q) : ℝ :=
  (1 / 2 : ℝ) * ‖F_val + F'_op d - y_δ‖ ^ 2 + (α / 2) * ‖q + d - q_circ‖ ^ 2

theorem contLinJ_def {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [NormedSpace ℝ ObsC] (F_val : ObsTrajectory T ObsC)
    (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ q : ParamQ N_Q) (α : ℝ) (d : ParamQ N_Q) :
    contLinJ F_val F'_op y_δ q_circ q α d =
      (1 / 2 : ℝ) * ‖F_val + F'_op d - y_δ‖ ^ 2 + (α / 2) * ‖q + d - q_circ‖ ^ 2 := by rfl

/-- **Riesz gradient `\nabla_d \tilde{J}(d; q, \alpha) ∈ \mathscr{Q}`** of `contLinJ`
(`\eqref{eq:lin_grad}`, `main.tex:568`, `607`). -/
def contLinGrad {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [InnerProductSpace ℝ ObsC] (F_val : ObsTrajectory T ObsC)
    (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ q : ParamQ N_Q) (α : ℝ) (d : ParamQ N_Q) : ParamQ N_Q :=
  (∑ p : Fin N_Q, ⟪F_val + F'_op d - y_δ, F'_op (EuclideanSpace.single p 1)⟫_ℝ •
    EuclideanSpace.single p 1) + α • (q + d - q_circ)

theorem inner_contLinGrad_eq {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [InnerProductSpace ℝ ObsC] (F_val : ObsTrajectory T ObsC)
    (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ q : ParamQ N_Q) (α : ℝ) (d e : ParamQ N_Q) :
    ⟪contLinGrad F_val F'_op y_δ q_circ q α d, e⟫_ℝ =
      ⟪F_val + F'_op d - y_δ, F'_op e⟫_ℝ + α * ⟪q + d - q_circ, e⟫_ℝ := by
  rw [contLinGrad, inner_add_left, real_inner_smul_left, sum_inner]
  congr 1
  have he : e = ∑ p : Fin N_Q, e p • EuclideanSpace.single p (1 : ℝ) :=
    euclidean_eq_sum_single e
  conv_rhs => rw [he, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsingle : ⟪EuclideanSpace.single p (1 : ℝ), e⟫_ℝ = e p := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [real_inner_smul_left, hsingle, map_smul, real_inner_smul_right, mul_comm]

/-- **Fréchet differentiability of `contLinJ`** with Riesz gradient `contLinGrad`. -/
theorem hasFDerivAt_contLinJ {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [InnerProductSpace ℝ ObsC] (F_val : ObsTrajectory T ObsC)
    (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ q : ParamQ N_Q) (α : ℝ) (d₀ : ParamQ N_Q) :
    HasFDerivAt (contLinJ F_val F'_op y_δ q_circ q α)
      (innerSL ℝ (contLinGrad F_val F'_op y_δ q_circ q α d₀)) d₀ := by
  have h1 := (hasFDerivAt_half_norm_sub_sq y_δ (F_val + F'_op d₀)).comp d₀
    (F'_op.hasFDerivAt.const_add F_val)
  have h2 := ((hasFDerivAt_half_norm_sub_sq q_circ (q + d₀)).comp d₀
    ((hasFDerivAt_id d₀).const_add q)).const_smul α
  have hclm : (innerSL ℝ (F_val + F'_op d₀ - y_δ)).comp F'_op +
      α • (innerSL ℝ (q + d₀ - q_circ)).comp (ContinuousLinearMap.id ℝ (ParamQ N_Q)) =
      innerSL ℝ (contLinGrad F_val F'_op y_δ q_circ q α d₀) := by
    ext e
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
    exact (inner_contLinGrad_eq F_val F'_op y_δ q_circ q α d₀ e).symm
  have hsum := (h1.add h2).congr_fderiv hclm
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun d ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, contLinJ_def, smul_eq_mul]
    ring)

/-- Exact quadratic Taylor identity for `contLinJ`. -/
theorem contLinJ_sub_eq {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [InnerProductSpace ℝ ObsC] (F_val : ObsTrajectory T ObsC)
    (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ q : ParamQ N_Q) (α : ℝ) (d d' : ParamQ N_Q) :
    contLinJ F_val F'_op y_δ q_circ q α d' - contLinJ F_val F'_op y_δ q_circ q α d =
      ⟪contLinGrad F_val F'_op y_δ q_circ q α d, d' - d⟫_ℝ +
        (1 / 2 : ℝ) * ‖F'_op (d' - d)‖ ^ 2 + (α / 2) * ‖d' - d‖ ^ 2 := by
  have hF : F_val + F'_op d' - y_δ = (F_val + F'_op d - y_δ) + F'_op (d' - d) := by
    rw [map_sub]; abel
  have hQ : q + d' - q_circ = (q + d - q_circ) + (d' - d) := by abel
  rw [contLinJ_def, contLinJ_def, inner_contLinGrad_eq, hF, hQ, norm_add_sq_real,
    norm_add_sq_real]
  ring

/-- **Strict convexity of `contLinJ`** for `0 < α` (`main.tex:565`). -/
theorem strictConvexOn_contLinJ {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [InnerProductSpace ℝ ObsC] (F_val : ObsTrajectory T ObsC)
    (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ q : ParamQ N_Q) {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ univ (contLinJ F_val F'_op y_δ q_circ q α) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have h1 : a • (F_val + F'_op x - y_δ) + b • (F_val + F'_op y - y_δ) =
      F_val + F'_op (a • x + b • y) - y_δ := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, smul_add, smul_add]
    calc a • F_val + a • F'_op x - a • y_δ + (b • F_val + b • F'_op y - b • y_δ)
        = (a + b) • F_val + (a • F'_op x + b • F'_op y) - (a + b) • y_δ := by
          rw [add_smul, add_smul]; abel
      _ = F_val + (a • F'_op x + b • F'_op y) - y_δ := by rw [hab, one_smul, one_smul]
  have h2 : a • (q + x - q_circ) + b • (q + y - q_circ) = q + (a • x + b • y) - q_circ := by
    calc a • (q + x - q_circ) + b • (q + y - q_circ)
        = (a + b) • q + (a • x + b • y) - (a + b) • q_circ := by
          simp only [smul_sub, smul_add, add_smul]; abel
      _ = q + (a • x + b • y) - q_circ := by rw [hab, one_smul, one_smul]
  have hc1 := norm_affine_combo_sq hab (F_val + F'_op x - y_δ) (F_val + F'_op y - y_δ)
  have hc2 := norm_affine_combo_sq hab (q + x - q_circ) (q + y - q_circ)
  rw [h1, show F_val + F'_op x - y_δ - (F_val + F'_op y - y_δ) = F'_op (x - y) by
    rw [map_sub]; abel] at hc1
  rw [h2, show q + x - q_circ - (q + y - q_circ) = x - y by abel] at hc2
  have hpos : 0 < (α / 2) * (a * b * ‖x - y‖ ^ 2) :=
    mul_pos (half_pos hα) (mul_pos (mul_pos ha hb)
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))))
  have hnn : 0 ≤ (1 / 2 : ℝ) * (a * b * ‖F'_op (x - y)‖ ^ 2) := by positivity
  rw [contLinJ_def, contLinJ_def, contLinJ_def, hc1, hc2]
  change _ < a * ((1 / 2 : ℝ) * ‖F_val + F'_op x - y_δ‖ ^ 2 +
      (α / 2) * ‖q + x - q_circ‖ ^ 2) +
    b * ((1 / 2 : ℝ) * ‖F_val + F'_op y - y_δ‖ ^ 2 + (α / 2) * ‖q + y - q_circ‖ ^ 2)
  linarith

/-- Constrained minimizer predicate for the continuous IRGNM subproblem
`\min_{q + d \in \mathscr{Q}_{\mathrm{ad}}} \tilde{J}(d; q, \alpha)`
(`\eqref{eq:IRGNMscheme_minimize}`, `main.tex:501`). -/
def IsContIRGNMMinimizer {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [NormedSpace ℝ ObsC] (qa qb : Fin N_Q → ℝ) (F_val : ObsTrajectory T ObsC)
    (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ q : ParamQ N_Q) (α : ℝ) (d : ParamQ N_Q) : Prop :=
  q + d ∈ Qad qa qb ∧ ∀ d' : ParamQ N_Q, q + d' ∈ Qad qa qb →
    contLinJ F_val F'_op y_δ q_circ q α d ≤ contLinJ F_val F'_op y_δ q_circ q α d'

theorem isContIRGNMMinimizer_iff {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [NormedSpace ℝ ObsC] (qa qb : Fin N_Q → ℝ) (F_val : ObsTrajectory T ObsC)
    (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ q : ParamQ N_Q) (α : ℝ) (d : ParamQ N_Q) :
    IsContIRGNMMinimizer qa qb F_val F'_op y_δ q_circ q α d ↔
      q + d ∈ Qad qa qb ∧ ∀ d' : ParamQ N_Q, q + d' ∈ Qad qa qb →
        contLinJ F_val F'_op y_δ q_circ q α d ≤ contLinJ F_val F'_op y_δ q_circ q α d' :=
  Iff.rfl

/-- **Exact projection fixed-point optimality theorem for the continuous IRGNM subproblem**
(`main.tex:568`, `\eqref{eq:projection_operator}`): for `∀ p, qa p ≤ qb p` and `0 ≤ α`, `d` solves
`\eqref{eq:IRGNMscheme_minimize}` if and only if `q + d ∈ Qad qa qb` and
`d = P_{\mathscr{Q}_{\mathrm{ad}}}(q + d - \nabla_d \tilde{J}(d; q, \alpha)) - q`. -/
theorem isContIRGNMMinimizer_iff_proj {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [InnerProductSpace ℝ ObsC] {qa qb : Fin N_Q → ℝ}
    (F_val : ObsTrajectory T ObsC) (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC)
    (y_δ : ObsTrajectory T ObsC) (q_circ q : ParamQ N_Q) {α : ℝ} (hα : 0 ≤ α)
    (d : ParamQ N_Q) :
    IsContIRGNMMinimizer qa qb F_val F'_op y_δ q_circ q α d ↔
      q + d ∈ Qad qa qb ∧
        d = Optimization.metricProj (Qad qa qb)
          (q + d - contLinGrad F_val F'_op y_δ q_circ q α d) - q := by
  let g := contLinGrad F_val F'_op y_δ q_circ q α d
  constructor
  · rintro ⟨hd_mem, hmin⟩
    refine ⟨hd_mem, ?_⟩
    have hvi : ∀ y ∈ Qad qa qb, 0 ≤ ⟪g, y - (q + d)⟫_ℝ := fun y hy ↦ by
      let φ : ℝ → ℝ := fun t ↦ contLinJ F_val F'_op y_δ q_circ q α (d + t • (y - (q + d)))
      have hline : HasDerivAt (fun t : ℝ ↦ d + t • (y - (q + d))) (y - (q + d)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - (q + d))).const_add d
      have hfd : HasFDerivAt (contLinJ F_val F'_op y_δ q_circ q α) (innerSL ℝ g)
          (d + (0 : ℝ) • (y - (q + d))) := by
        simpa only [zero_smul, add_zero] using hasFDerivAt_contLinJ F_val F'_op y_δ q_circ q α d
      have hcomp := hfd.comp_hasDerivAt 0 hline
      have hφ : HasDerivAt φ ⟪g, y - (q + d)⟫_ℝ 0 := by
        simpa only [φ, Function.comp_def, innerSL_apply_apply] using hcomp
      have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        have hmem : q + (d + t • (y - (q + d))) ∈ Qad qa qb := by
          rw [show q + (d + t • (y - (q + d))) = (1 - t) • (q + d) + t • y by
            rw [sub_smul, one_smul, smul_sub]; abel]
          exact convex_Qad qa qb hd_mem hy (by linarith [ht.2]) ht.1.le (by ring)
        rw [smul_eq_mul, inv_mul_eq_div, zero_add]
        exact div_nonneg (sub_nonneg.mpr (by simpa [φ] using hmin _ hmem)) ht.1.le
      exact ge_of_tendsto hφ.tendsto_slope_zero_right hnonneg
    have hproj : Optimization.metricProj (Qad qa qb) (q + d - g) = q + d :=
      ((Optimization.criticality_tfae (isClosed_Qad qa qb) (convex_Qad qa qb) hd_mem g).out
        1 2).mpr hvi
    rw [hproj]; abel
  · rintro ⟨hd_mem, hfp⟩
    refine ⟨hd_mem, fun d' hd' ↦ ?_⟩
    have hproj : Optimization.metricProj (Qad qa qb) (q + d - g) = q + d := by
      have h1 := congr_arg (q + ·) hfp
      change q + d = q + (Optimization.metricProj (Qad qa qb) (q + d - g) - q) at h1
      rw [add_sub_cancel] at h1
      exact h1.symm
    have hvi : ∀ y ∈ Qad qa qb, 0 ≤ ⟪g, y - (q + d)⟫_ℝ :=
      ((Optimization.criticality_tfae (isClosed_Qad qa qb) (convex_Qad qa qb) hd_mem g).out
        1 2).mp hproj
    have hd'_vi : 0 ≤ ⟪g, d' - d⟫_ℝ := by
      simpa only [show q + d' - (q + d) = d' - d by abel] using hvi (q + d') hd'
    have hquad := contLinJ_sub_eq F_val F'_op y_δ q_circ q α d d'
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * ‖F'_op (d' - d)‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (α / 2) * ‖d' - d‖ ^ 2 := mul_nonneg (div_nonneg hα zero_le_two) (sq_nonneg _)
    linarith

/-- **Existence and uniqueness of the continuous IRGNM step `d`** (`main.tex:501`, `565`) on
`{d | q + d ∈ Qad qa qb}` for `∀ p, qa p ≤ qb p` and `0 < α`. -/
theorem existsUnique_contIRGNMMinimizer {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [InnerProductSpace ℝ ObsC] {qa qb : Fin N_Q → ℝ} (hqa : ∀ p, qa p ≤ qb p)
    (F_val : ObsTrajectory T ObsC) (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC)
    (y_δ : ObsTrajectory T ObsC) (q_circ q : ParamQ N_Q) {α : ℝ} (hα : 0 < α) :
    ∃! d : ParamQ N_Q, IsContIRGNMMinimizer qa qb F_val F'_op y_δ q_circ q α d := by
  let S : Set (ParamQ N_Q) := (fun z ↦ z - q) '' Qad qa qb
  have hS_eq : S = {d | q + d ∈ Qad qa qb} := by
    ext d; simp only [S, mem_image, mem_ofPred_eq]
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa only [add_sub_cancel] using hz,
      fun hd ↦ ⟨q + d, hd, by abel⟩⟩
  have hS_ne : S.Nonempty := ((nonempty_Qad_iff qa qb).mpr hqa).image _
  have hS_comp : IsCompact S := (isCompact_Qad qa qb).image (continuous_id.sub continuous_const)
  have hcont : Continuous (contLinJ F_val F'_op y_δ q_circ q α) :=
    continuous_iff_continuousAt.mpr fun d ↦
      (hasFDerivAt_contLinJ F_val F'_op y_δ q_circ q α d).continuousAt
  obtain ⟨d, hdS, hd_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
  rw [hS_eq] at hdS
  have hmin : IsContIRGNMMinimizer qa qb F_val F'_op y_δ q_circ q α d :=
    ⟨hdS, fun d' hd' ↦ hd_min (by rwa [hS_eq])⟩
  refine ⟨d, hmin, fun d' hd' ↦ ?_⟩
  by_contra hne
  have hmid_eq : q + ((1 / 2 : ℝ) • d' + (1 / 2 : ℝ) • d) =
      (1 / 2 : ℝ) • (q + d') + (1 / 2 : ℝ) • (q + d) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul]
    norm_num
  have hmid_mem : q + ((1 / 2 : ℝ) • d' + (1 / 2 : ℝ) • d) ∈ Qad qa qb := by
    rw [hmid_eq]
    exact convex_Qad qa qb hd'.1 hmin.1 (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_contLinJ F_val F'_op y_δ q_circ q hα).2
    (mem_univ d') (mem_univ d) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hle1 := hmin.2 _ hmid_mem
  have hle2 := hd'.2 d hmin.1
  simp only [smul_eq_mul] at hstrict
  linarith

/-- **Linearized adjoint representation of `\langle \nabla_d \tilde{J}(d; q_0, \alpha), e \rangle`**
(`\eqref{eq:linearized_system}`, `\eqref{eq:lin_grad}`, `main.tex:606-613`). -/
theorem contLinGrad_eq_adjoint_integral {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (sys : AffineElasticSystem cfg N_Q) {T : ℝ} (hT : 0 < T)
    {q₀ : ParamQ N_Q} (hq₀ : q₀ ∈ Qad sys.qa sys.qb)
    (u₀ u₁ : StateV cfg)
    (hw₀ : ∀ q ∈ Metric.ball q₀ (contCoercivityRadius sys), ∃ w₀ : PivotH cfg,
      ∀ φ : StateV cfg, (sys.A0 + affineBilinLinear sys q) u₀ φ = ⟪w₀, pivotMap cfg φ⟫_ℝ)
    (g₀ : PivotH cfg) {g' : ℝ → PivotH cfg}
    (hg' : MemLp g' 2 (volume.restrict (Ioc 0 T)))
    (C_op : StateV cfg →L[ℝ] ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ d e : ParamQ N_Q) (α : ℝ)
    {u u_d u_e v_e p_lin : ℝ → StateV cfg} {f_e aH_e v_p : ℝ → PivotH cfg}
    {bDual : ℝ → StrongDual ℝ (StateV cfg)}
    (hu_ae : (contPrimalSol sys hT hq₀ u₀ u₁ hw₀ g₀ hg' q₀ : ℝ → StateV cfg) =ᵐ[
      volume.restrict (Ioc 0 T)] u)
    (hud_ae : (contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg' d : ℝ → StateV cfg) =ᵐ[
      volume.restrict (Ioc 0 T)] u_d)
    (hue_ae : (contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg' e : ℝ → StateV cfg) =ᵐ[
      volume.restrict (Ioc 0 T)] u_e)
    (hu_e : SecondOrderHyperbolic.IsStrongSolution (pivotMap cfg) (affineBilinForm sys q₀) cfg.ρ T
      f_e 0 0 u_e v_e aH_e)
    (hf_e : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : StateV cfg,
      ⟪f_e t, pivotMap cfg φ⟫_ℝ = -(affineBilinLinear sys e (u t) φ))
    (hp_lin : SecondOrderHyperbolic.IsBackwardWeakSolution (pivotMap cfg) (affineBilinForm sys q₀)
      cfg.ρ T (fun t ↦ -obsDualCLM C_op (C_op (u t + u_d t) - y_δ t)) 0 0 p_lin v_p bDual) :
    ⟪contLinGrad (contForwardOp sys hT hq₀ u₀ u₁ hw₀ g₀ hg' C_op q₀)
      ((timeObsCLM T C_op).comp (contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg'))
      y_δ q_circ q₀ α d, e⟫_ℝ =
      (∫ t in (0 : ℝ)..T, affineBilinLinear sys e (u t) (p_lin t)) +
        α * ⟪q₀ + d - q_circ, e⟫_ℝ := by
  let S₀ : Lp (StateV cfg) 2 (volume.restrict (Ioc 0 T)) :=
    contPrimalSol sys hT hq₀ u₀ u₁ hw₀ g₀ hg' q₀
  let Sd : Lp (StateV cfg) 2 (volume.restrict (Ioc 0 T)) :=
    contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg' d
  let Se : Lp (StateV cfg) 2 (volume.restrict (Ioc 0 T)) :=
    contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg' e
  let F₀ : ObsTrajectory T ObsC := timeObsCLM T C_op S₀
  let Fd : ObsTrajectory T ObsC := timeObsCLM T C_op Sd
  let Fe : ObsTrajectory T ObsC := timeObsCLM T C_op Se
  let L_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC :=
    (timeObsCLM T C_op).comp (contLinSolMap sys hT hq₀ u₀ u₁ hw₀ g₀ hg')
  have hinner : ⟪contLinGrad F₀ L_op y_δ q_circ q₀ α d, e⟫_ℝ =
      ⟪F₀ + Fd - y_δ, Fe⟫_ℝ + α * ⟪q₀ + d - q_circ, e⟫_ℝ :=
    inner_contLinGrad_eq F₀ L_op y_δ q_circ q₀ α d e
  have hF₀_ae : (F₀ : ℝ → ObsC) =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ C_op (S₀ t) :=
    coeFn_timeObsCLM T C_op S₀
  have hFd_ae : (Fd : ℝ → ObsC) =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ C_op (Sd t) :=
    coeFn_timeObsCLM T C_op Sd
  have hFe_ae : (Fe : ℝ → ObsC) =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ C_op (Se t) :=
    coeFn_timeObsCLM T C_op Se
  let Fsum : ObsTrajectory T ObsC := F₀ + Fd
  let d₀ : ObsTrajectory T ObsC := Fsum - y_δ
  have hsub_ae : (d₀ : ℝ → ObsC) =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ Fsum t - y_δ t :=
    Lp.coeFn_sub Fsum y_δ
  have hadd_ae : (Fsum : ℝ → ObsC) =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ F₀ t + Fd t :=
    Lp.coeFn_add F₀ Fd
  have hpt : (fun t ↦ ⟪(d₀ : ℝ → ObsC) t, (Fe : ℝ → ObsC) t⟫_ℝ) =ᵐ[
      volume.restrict (Ioc 0 T)] fun t ↦ ⟪C_op (u t + u_d t) - y_δ t, C_op (u_e t)⟫_ℝ := by
    filter_upwards [hsub_ae, hadd_ae, hF₀_ae, hFd_ae, hFe_ae, hu_ae, hud_ae, hue_ae] with
      t hsub hadd hF₀ hFd hFe hu hud hue
    have hFsum_t : (Fsum : ℝ → ObsC) t = C_op (u t) + C_op (u_d t) :=
      hadd.trans (congrArg₂ (· + ·) (hF₀.trans (congrArg C_op hu)) (hFd.trans (congrArg C_op hud)))
    have h1 : (d₀ : ℝ → ObsC) t = C_op (u t + u_d t) - y_δ t := by
      have hs : (d₀ : ℝ → ObsC) t = (Fsum : ℝ → ObsC) t - (y_δ : ℝ → ObsC) t := hsub
      exact hs.trans
        (congrArg (· - (y_δ : ℝ → ObsC) t) (hFsum_t.trans (map_add C_op (u t) (u_d t)).symm))
    have h2 : (Fe : ℝ → ObsC) t = C_op (u_e t) := hFe.trans (congrArg C_op hue)
    exact congrArg₂ (inner ℝ) h1 h2
  have hL2_ae : ⟪d₀, Fe⟫_ℝ =
      ∫ t, ⟪C_op (u t + u_d t) - y_δ t, C_op (u_e t)⟫_ℝ ∂volume.restrict (Ioc 0 T) := by
    have hdef : ⟪d₀, Fe⟫_ℝ =
        ∫ t, ⟪(d₀ : ℝ → ObsC) t, (Fe : ℝ → ObsC) t⟫_ℝ ∂volume.restrict (Ioc 0 T) := by
      rw [L2.inner_def]
    exact hdef.trans (integral_congr_ae hpt)
  have hL2 : ⟪d₀, Fe⟫_ℝ = ∫ t in (0 : ℝ)..T, ⟪C_op (u t + u_d t) - y_δ t, C_op (u_e t)⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact hL2_ae
  have hrec := contAdjoint_reciprocity sys hT.le q₀ e C_op hu_e hf_e hp_lin
  exact hinner.trans (congrArg (· + α * ⟪q₀ + d - q_circ, e⟫_ℝ) (hL2.trans hrec))

/-- A posteriori inexact Newton regularization acceptance criterion
`\theta J(q) \le 2\tilde{J}(d; q, 0) = \|\mathcal{F}'(q)d + \mathcal{F}(q) - y^\delta\|^2 \le
\Theta J(q)` with `0 < θ < Θ < 2` (`\eqref{eq: choice of alpha}`, `main.tex:509-511`). -/
def IsValidContAlpha {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [NormedSpace ℝ ObsC] (θ Θ J_val : ℝ) (F_val : ObsTrajectory T ObsC)
    (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ q d : ParamQ N_Q) : Prop :=
  (0 < θ ∧ θ < Θ ∧ Θ < 2) ∧
    θ * J_val ≤ 2 * contLinJ F_val F'_op y_δ q_circ q 0 d ∧
    2 * contLinJ F_val F'_op y_δ q_circ q 0 d ≤ Θ * J_val

theorem two_mul_contLinJ_zero_eq {N_Q : ℕ} {T : ℝ} {ObsC : Type*} [NormedAddCommGroup ObsC]
    [NormedSpace ℝ ObsC] (F_val : ObsTrajectory T ObsC)
    (F'_op : ParamQ N_Q →L[ℝ] ObsTrajectory T ObsC) (y_δ : ObsTrajectory T ObsC)
    (q_circ q d : ParamQ N_Q) :
    2 * contLinJ F_val F'_op y_δ q_circ q 0 d = ‖F_val + F'_op d - y_δ‖ ^ 2 := by
  rw [contLinJ_def]; ring

/-- Continuous Morozov discrepancy stopping index `i_*(\delta, y^\delta)`
(`\eqref{eq:discrepancy_principle}`, `main.tex:515-517`). -/
def IsContDiscrepancyIndex (J_fn : ℕ → ℝ) (τ δ : ℝ) (i_star : ℕ) : Prop :=
  1 < τ ∧ 0 < δ ∧
    J_fn i_star ≤ (1 / 2 : ℝ) * (τ * δ) ^ 2 ∧
    ∀ i < i_star, (1 / 2 : ℝ) * (τ * δ) ^ 2 ≤ J_fn i

@[simp]
theorem isContDiscrepancyIndex_iff (J_fn : ℕ → ℝ) (τ δ : ℝ) (i_star : ℕ) :
    IsContDiscrepancyIndex J_fn τ δ i_star ↔
      1 < τ ∧ 0 < δ ∧
        J_fn i_star ≤ (1 / 2 : ℝ) * (τ * δ) ^ 2 ∧
        ∀ i < i_star, (1 / 2 : ℝ) * (τ * δ) ^ 2 ≤ J_fn i := Iff.rfl

end ContinuousIRGNM

end Papers.arxiv_2605_19896

end
