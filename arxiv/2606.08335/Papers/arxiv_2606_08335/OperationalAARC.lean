module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Zhu, Yassine Bohafid, Omar Kadir,
   Dimitris Bertsimas, "Robust Optimization for Green Ammonia Production", arXiv:2606.08335,
   https://arxiv.org/abs/2606.08335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.EllipsoidalBox
public import Papers.arxiv_2606_08335.StrategicModel

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Operational Dispatch Model and Affinely Adaptive Robust Counterpart

This module formalizes Section 4 ("Operational Model") and Appendix B.2 ("Proof of
Proposition 4.1 (AARC derivation)") of *Robust Optimization for Green Ammonia Production*,
establishing the rolling-horizon operational dispatch formulation, affine and stage-wise affine
decision rules, the ellipsoidal--box forecast-error uncertainty set, epigraph and generic linear
constraint representations, the exact affinely adaptive robust counterpart (AARC) equivalence,
and a rank-deficient nighttime-solar witness under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Operational horizon, grid intake, and rolling-horizon objective**: `OperationalData`,
   `OperationalVars`, `tPred`, `OperationalNominalFeasible` (modifying energy balance with grid
   imports, carrying forward initial battery and hydrogen storage, retaining technological and
   minimum-load constraints, and removing the annual production target), `operationalObjective`,
   `minRequiredGridIntake`, and `operationalBalance_iff_minRequiredGridIntake_le`.
2. **Full and stage-wise affine decision rules**: `OperationalSource`, `OperationalIndex`,
   `FullAffineRule`, `StageWiseAffineRule`, `StageWiseAffineRule.toFull`, and evaluation
   identities `toFull_evalX` and `toFull_evalW`.
3. **Ellipsoidal--box uncertainty set**: `forecastVec`, `operationalUncertaintySet`,
   `mem_operationalUncertaintySet_iff`, `zero_mem_operationalUncertaintySet`,
   `convex_operationalUncertaintySet`, and `isCompact_operationalUncertaintySet`.
4. **Epigraph reformulation, generic constraint, and AARC duality**: `FullAffineRule.evalX`,
   `FullAffineRule.evalW`, `operationalEpigraphObjective`, `epigraph_min_ge_iff_forall_le`,
   `epigraph_iff_genericConstraintRobustFeasible`, `GenericConstraint`, `constraintKSource`,
   `constraintConstTerm`, `constraintUncertCoeff`, `GenericConstraintRobustFeasible`,
   `AARCFeasible`, `proposition_3_aarc_iff`, and `aarc_singular_nighttime_witness`.
-/

namespace Papers.arxiv_2606_08335

open scoped Matrix MatrixOrder

public section

/-! ### Operational index, rolling-horizon parameters, and affine rule structures -/

/-- Renewable generation sources (`s` for solar, `w` for wind) indexing operational forecasts. -/
inductive OperationalSource
  | solar | wind
  deriving DecidableEq, Repr

/-- Uncertainty vector index `(source, t)` over a rolling prediction horizon of length `T`. -/
abbrev OperationalIndex (T : ℕ) : Type := OperationalSource × Fin T

/-- Parameter bundle for the rolling-horizon operational dispatch model over horizon `T`. -/
@[ext]
structure OperationalData (T : ℕ) where
  /-- Nominal solar capacity-factor trajectory `\bar{v}^t_{\mathrm{solar}}`. -/
  vBarSolar : Fin T → ℝ
  /-- Nominal wind capacity-factor trajectory `\bar{v}^t_{\mathrm{wind}}`. -/
  vBarWind : Fin T → ℝ
  /-- Initial battery state of charge `x_b(0)` at the start of the horizon. -/
  xBInit : ℝ
  /-- Initial hydrogen storage inventory `w_{\mathrm{H}_2}(0)` at the start of the horizon. -/
  wH2Init : ℝ
  /-- Installed capacities `K_k` fixed from the strategic design problem. -/
  K : Component → ℝ
  /-- Yearly battery degradation factor `\delta_b`. -/
  deltaB : ℝ
  /-- Annual electrolyzer efficiency degradation factor `\delta_e`. -/
  deltaE : ℝ
  /-- Strategic horizon year index `y` for degradation scaling `\delta_e^y`. -/
  yearIdx : ℕ
  /-- Hours per year (`8760`) for hourly capacity scaling. -/
  hoursYear : ℝ
  /-- Battery round-trip efficiency `\eta_{\mathrm{RTE}}`. -/
  etaRTE : ℝ
  /-- Battery heat-loss efficiency `\eta_{\mathrm{heat}}`. -/
  etaHeat : ℝ
  /-- Maximum fractional state of charge `S^{\max}_b` of the battery. -/
  sBMax : ℝ
  /-- Maximum fractional inventory `S^{\max}_{\mathrm{H}_2}` of hydrogen storage. -/
  sH2Max : ℝ
  /-- Battery C-rate power-to-energy ratio `\lambda_b`. -/
  lambdaB : ℝ
  /-- Hydrogen storage injection/withdrawal rate ratio `\lambda_{\mathrm{H}_2}`. -/
  lambdaH2 : ℝ
  /-- Compressor specific electricity consumption `\phi^e_{\mathrm{H}_2,\mathrm{comp}}`. -/
  phiEH2Comp : ℝ
  /-- Electrolyzer specific electricity consumption `\phi^e_{\mathrm{H}_2}`. -/
  phiEH2 : ℝ
  /-- Air-separation specific electricity consumption `\phi^e_{\mathrm{N}_2}`. -/
  phiEN2 : ℝ
  /-- Desalination specific electricity consumption `\phi^e_{\mathrm{H}_2\mathrm{O}}`. -/
  phiEH2O : ℝ
  /-- Haber-Bosch synthesis specific electricity consumption `\phi^e_{\mathrm{NH}_3}`. -/
  phiENH3 : ℝ
  /-- Electrolyzer specific water consumption `\phi^m_{\mathrm{H}_2,\mathrm{H}_2\mathrm{O}}`. -/
  phiMH2H2O : ℝ
  /-- Haber-Bosch stoichiometric nitrogen ratio `\phi^m_{\mathrm{NH}_3,\mathrm{N}_2}`. -/
  phiMNH3N2 : ℝ
  /-- Haber-Bosch stoichiometric hydrogen ratio `\phi^m_{\mathrm{NH}_3,\mathrm{H}_2}`. -/
  phiMNH3H2 : ℝ
  /-- Haber-Bosch minimum operating load fraction `\lambda^{\min}_{\mathrm{HB}}`. -/
  lambdaHBMin : ℝ
  /-- Haber-Bosch electric heater ratio `\lambda^e_{\mathrm{HB}}`. -/
  lambdaHBE : ℝ
  /-- Battery storage reward coefficient `k_B` in the rolling-horizon objective. -/
  kB : ℝ
  /-- Hydrogen storage reward coefficient `k_H` in the rolling-horizon objective. -/
  kH : ℝ
  /-- Grid-import penalty `M_{\mathrm{grid}}` in the rolling-horizon objective. -/
  mGrid : ℝ
  /-- Joint forecast-error covariance matrix `\Sigma` over `(source, t)`. -/
  sigma : Matrix (OperationalIndex T) (OperationalIndex T) ℝ
  /-- Ellipsoidal uncertainty radius `\Omega`. -/
  omega : ℝ

/-- Flow and grid-intake decision variables `(x, w, xGrid)` over operational horizon `T`. -/
@[ext]
structure OperationalVars (T : ℕ) where
  /-- Electricity flow rates `x^t_i` for flow `i` and hour `t`. -/
  x : ElecFlow → Fin T → ℝ
  /-- Mass flow rates `w^t_j` for flow `j` and hour `t`. -/
  w : MassFlow → Fin T → ℝ
  /-- Emergency grid electricity import `x^t_{\mathrm{grid}}` at hour `t`. -/
  xGrid : Fin T → ℝ

/-- Full affine decision rule `x(u) = z_x + V_x u`, `w(u) = z_w + V_w u` over horizon `T`. -/
@[ext]
structure FullAffineRule (T : ℕ) where
  /-- Nominal electricity flow intercept `z^x_{i,t}`. -/
  zX : ElecFlow → Fin T → ℝ
  /-- Electricity flow recourse sensitivity `V^x_{i,t,(s,\tau)}`. -/
  vX : ElecFlow → Fin T → OperationalIndex T → ℝ
  /-- Nominal mass flow intercept `z^w_{j,t}`. -/
  zW : MassFlow → Fin T → ℝ
  /-- Mass flow recourse sensitivity `V^w_{j,t,(s,\tau)}`. -/
  vW : MassFlow → Fin T → OperationalIndex T → ℝ

/-- Stage-wise affine decision rule restricting time-`t` flows to time-`t` forecast errors. -/
@[ext]
structure StageWiseAffineRule (T : ℕ) where
  /-- Nominal electricity flow intercept `z^x_{i,t}`. -/
  zX : ElecFlow → Fin T → ℝ
  /-- Contemporaneous solar recourse sensitivity `V^{x,\mathrm{solar}}_{i,t}`. -/
  vXSolar : ElecFlow → Fin T → ℝ
  /-- Contemporaneous wind recourse sensitivity `V^{x,\mathrm{wind}}_{i,t}`. -/
  vXWind : ElecFlow → Fin T → ℝ
  /-- Nominal mass flow intercept `z^w_{j,t}`. -/
  zW : MassFlow → Fin T → ℝ
  /-- Contemporaneous solar mass recourse sensitivity `V^{w,\mathrm{solar}}_{j,t}`. -/
  vWSolar : MassFlow → Fin T → ℝ
  /-- Contemporaneous wind mass recourse sensitivity `V^{w,\mathrm{wind}}_{j,t}`. -/
  vWWind : MassFlow → Fin T → ℝ

/-- Generic operational linear constraint row `l` for the AARC derivation. -/
@[ext]
structure GenericConstraint (T : ℕ) where
  /-- Nominal capacity coefficient vector `\bar{a}_l`. -/
  aBar : Component → ℝ
  /-- Epigraph indicator `\delta^\psi_l` (`1` for the epigraph objective row, `0` otherwise). -/
  deltaPsi : ℝ
  /-- Energy-balance indicator `\delta^e_l` (`1` / signed for energy balance, `0` otherwise). -/
  deltaE : ℝ
  /-- Hour index `t` at which the uncertainty perturbation acts. -/
  tEnergy : Fin T
  /-- Linear coefficients `d^x_{l,i,t}` on electricity flows. -/
  dX : ElecFlow → Fin T → ℝ
  /-- Linear coefficients `d^w_{l,j,t}` on mass flows. -/
  dW : MassFlow → Fin T → ℝ
  /-- Right-hand side constant `b_l`. -/
  b : ℝ

end

public section

/-! ### Finite instances and rolling-horizon predecessor index -/

instance instFintypeOperationalSource : Fintype OperationalSource :=
  ⟨{.solar, .wind}, fun s ↦ by cases s <;> simp⟩

@[simp]
lemma sum_operationalSource (f : OperationalSource → ℝ) :
    ∑ s : OperationalSource, f s = f .solar + f .wind := by
  have huniv : (Finset.univ : Finset OperationalSource) = {.solar, .wind} := by
    ext s; cases s <;> simp
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Predecessor step `t - 1` within the operational prediction horizon `Fin T`. -/
def tPred {T : ℕ} (t : Fin T) (_ht : 0 < t.val) : Fin T :=
  ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

@[simp]
lemma tPred_val {T : ℕ} (t : Fin T) (ht : 0 < t.val) :
    (tPred t ht).val = t.val - 1 := by rw [tPred]

/-! ### Operational feasibility, rolling-horizon objective, and implicit grid intake -/

/-- Operational dispatch feasibility under realized solar and wind capacity factors
`(vSolar, vWind)`: enforces the grid-buffered energy balance, carried-forward initial battery and
hydrogen inventories, storage transitions and bounds, conversion and capacity limits, minimum HB
load and power bounds, and variable nonnegativity, with the strategic annual target omitted. -/
def OperationalNominalFeasible {T : ℕ} (D : OperationalData T)
    (vSolar vWind : Fin T → ℝ) (V : OperationalVars T) : Prop :=
  (∀ t : Fin T, (∑ i ∈ outflowSet, V.x i t) - V.xGrid t ≤
    vSolar t * D.K .solar + vWind t * D.K .wind) ∧
  (∀ t : Fin T, t.val = 0 → V.x .bStore t = D.xBInit) ∧
  (∀ t : Fin T, t.val = 0 → V.w .h2Store t = D.wH2Init) ∧
  (∀ (t : Fin T) (ht : 0 < t.val),
    V.x .bStore t ≤ V.x .bStore (tPred t ht) + Real.sqrt D.etaRTE * V.x .bIn t -
      (1 / Real.sqrt D.etaRTE) * V.x .bOut t) ∧
  (∀ t : Fin T,
    V.x .bOutE t + V.x .bOutHB t + V.x .bOutD t + V.x .bOutA t + V.x .bOutH2Comp t ≤
      D.etaHeat * V.x .bOut t) ∧
  (∀ (t : Fin T) (ht : 0 < t.val),
    V.w .h2Store t ≤ V.w .h2Store (tPred t ht) + V.w .h2In t - V.w .h2Out t) ∧
  (∀ t : Fin T, V.x .bStore t ≤ D.deltaB ^ D.yearIdx * D.sBMax * D.K .battery) ∧
  (∀ t : Fin T, V.w .h2Store t ≤ D.sH2Max * D.K .h2) ∧
  (∀ t : Fin T, V.x .bOut t ≤ D.deltaB ^ D.yearIdx * D.lambdaB * D.K .battery) ∧
  (∀ t : Fin T, V.w .h2In t ≤ D.lambdaH2 ∧ V.w .h2Out t ≤ D.lambdaH2) ∧
  (∀ t : Fin T, V.w .hbH2 t ≤ V.w .h2 t + V.w .h2Out t - V.w .h2In t) ∧
  (∀ t : Fin T, V.w .h2Out t ≤ D.phiEH2Comp * (V.x .h2Comp t + V.x .bOutH2Comp t)) ∧
  (∀ t : Fin T, V.w .h2 t ≤ D.phiEH2 * (V.x .e t + V.x .bOutE t)) ∧
  (∀ t : Fin T, V.w .h2 t ≤ D.phiMH2H2O * V.w .h2o t) ∧
  (∀ t : Fin T, V.w .n2 t ≤ D.phiEN2 * (V.x .a t + V.x .bOutA t)) ∧
  (∀ t : Fin T, V.w .h2o t ≤ D.phiEH2O * (V.x .d t + V.x .bOutD t)) ∧
  (∀ t : Fin T, V.w .nh3 t ≤ D.phiENH3 * (V.x .hb t + V.x .bOutHB t)) ∧
  (∀ t : Fin T, V.w .nh3 t ≤ D.phiMNH3N2 * V.w .n2 t) ∧
  (∀ t : Fin T, V.w .nh3 t ≤ D.phiMNH3H2 * V.w .hbH2 t) ∧
  (∀ t : Fin T, V.x .e t + V.x .bOutE t ≤ D.deltaE ^ D.yearIdx * D.K .electrolyzer) ∧
  (∀ t : Fin T, V.w .h2o t ≤ D.K .desalination / D.hoursYear) ∧
  (∀ t : Fin T, V.w .nh3 t ≤ D.K .hb / D.hoursYear) ∧
  (∀ t : Fin T, D.lambdaHBMin * D.K .hb / D.hoursYear ≤ V.w .nh3 t) ∧
  (∀ t : Fin T, D.lambdaHBMin * D.K .hb / (D.hoursYear * D.phiENH3) + D.lambdaHBE * D.K .hb ≤
    V.x .hb t + V.x .bOutHB t) ∧
  ((∀ i t, 0 ≤ V.x i t) ∧ (∀ j t, 0 ≤ V.w j t) ∧ (∀ t, 0 ≤ V.xGrid t))

theorem OperationalNominalFeasible_def {T : ℕ} (D : OperationalData T)
    (vSolar vWind : Fin T → ℝ) (V : OperationalVars T) :
    OperationalNominalFeasible D vSolar vWind V ↔
      (∀ t : Fin T, (∑ i ∈ outflowSet, V.x i t) - V.xGrid t ≤
        vSolar t * D.K .solar + vWind t * D.K .wind) ∧
      (∀ t : Fin T, t.val = 0 → V.x .bStore t = D.xBInit) ∧
      (∀ t : Fin T, t.val = 0 → V.w .h2Store t = D.wH2Init) ∧
      (∀ (t : Fin T) (ht : 0 < t.val),
        V.x .bStore t ≤ V.x .bStore (tPred t ht) + Real.sqrt D.etaRTE * V.x .bIn t -
          (1 / Real.sqrt D.etaRTE) * V.x .bOut t) ∧
      (∀ t : Fin T,
        V.x .bOutE t + V.x .bOutHB t + V.x .bOutD t + V.x .bOutA t + V.x .bOutH2Comp t ≤
          D.etaHeat * V.x .bOut t) ∧
      (∀ (t : Fin T) (ht : 0 < t.val),
        V.w .h2Store t ≤ V.w .h2Store (tPred t ht) + V.w .h2In t - V.w .h2Out t) ∧
      (∀ t : Fin T, V.x .bStore t ≤ D.deltaB ^ D.yearIdx * D.sBMax * D.K .battery) ∧
      (∀ t : Fin T, V.w .h2Store t ≤ D.sH2Max * D.K .h2) ∧
      (∀ t : Fin T, V.x .bOut t ≤ D.deltaB ^ D.yearIdx * D.lambdaB * D.K .battery) ∧
      (∀ t : Fin T, V.w .h2In t ≤ D.lambdaH2 ∧ V.w .h2Out t ≤ D.lambdaH2) ∧
      (∀ t : Fin T, V.w .hbH2 t ≤ V.w .h2 t + V.w .h2Out t - V.w .h2In t) ∧
      (∀ t : Fin T, V.w .h2Out t ≤ D.phiEH2Comp * (V.x .h2Comp t + V.x .bOutH2Comp t)) ∧
      (∀ t : Fin T, V.w .h2 t ≤ D.phiEH2 * (V.x .e t + V.x .bOutE t)) ∧
      (∀ t : Fin T, V.w .h2 t ≤ D.phiMH2H2O * V.w .h2o t) ∧
      (∀ t : Fin T, V.w .n2 t ≤ D.phiEN2 * (V.x .a t + V.x .bOutA t)) ∧
      (∀ t : Fin T, V.w .h2o t ≤ D.phiEH2O * (V.x .d t + V.x .bOutD t)) ∧
      (∀ t : Fin T, V.w .nh3 t ≤ D.phiENH3 * (V.x .hb t + V.x .bOutHB t)) ∧
      (∀ t : Fin T, V.w .nh3 t ≤ D.phiMNH3N2 * V.w .n2 t) ∧
      (∀ t : Fin T, V.w .nh3 t ≤ D.phiMNH3H2 * V.w .hbH2 t) ∧
      (∀ t : Fin T, V.x .e t + V.x .bOutE t ≤ D.deltaE ^ D.yearIdx * D.K .electrolyzer) ∧
      (∀ t : Fin T, V.w .h2o t ≤ D.K .desalination / D.hoursYear) ∧
      (∀ t : Fin T, V.w .nh3 t ≤ D.K .hb / D.hoursYear) ∧
      (∀ t : Fin T, D.lambdaHBMin * D.K .hb / D.hoursYear ≤ V.w .nh3 t) ∧
      (∀ t : Fin T, D.lambdaHBMin * D.K .hb / (D.hoursYear * D.phiENH3) + D.lambdaHBE * D.K .hb ≤
        V.x .hb t + V.x .bOutHB t) ∧
      ((∀ i t, 0 ≤ V.x i t) ∧ (∀ j t, 0 ≤ V.w j t) ∧ (∀ t, 0 ≤ V.xGrid t)) :=
  (Iff.rfl : OperationalNominalFeasible D vSolar vWind V ↔ _)

/-- Rolling-horizon operational objective rewarding ammonia production and battery/hydrogen
storage inventories throughout the horizon while penalizing external grid electricity imports. -/
noncomputable def operationalObjective {T : ℕ} (D : OperationalData T) (V : OperationalVars T) :
    ℝ :=
  ∑ t : Fin T,
    (V.w .nh3 t + D.kB * V.x .bStore t + D.kH * V.w .h2Store t - D.mGrid * V.xGrid t)

theorem operationalObjective_def {T : ℕ} (D : OperationalData T) :
    operationalObjective D = fun V ↦ ∑ t : Fin T,
      (V.w .nh3 t + D.kB * V.x .bStore t + D.kH * V.w .h2Store t - D.mGrid * V.xGrid t) := by
  ext V; exact (by rw [operationalObjective] : operationalObjective D V = _)

@[simp, grind =]
theorem operationalObjective_apply {T : ℕ} (D : OperationalData T) (V : OperationalVars T) :
    operationalObjective D V = ∑ t : Fin T,
      (V.w .nh3 t + D.kB * V.x .bStore t + D.kH * V.w .h2Store t - D.mGrid * V.xGrid t) := by
  exact (by rw [operationalObjective] : operationalObjective D V = _)

/-- Minimum nonnegative grid electricity import required to satisfy the operational energy balance
at time `t` under realized capacity factors `(vSolar, vWind)`. -/
noncomputable def minRequiredGridIntake {T : ℕ} (D : OperationalData T) (vSolar vWind : Fin T → ℝ)
    (x : ElecFlow → Fin T → ℝ) (t : Fin T) : ℝ :=
  max 0 ((∑ i ∈ outflowSet, x i t) - (vSolar t * D.K .solar + vWind t * D.K .wind))

theorem minRequiredGridIntake_def {T : ℕ} (D : OperationalData T) (vSolar vWind : Fin T → ℝ)
    (x : ElecFlow → Fin T → ℝ) :
    minRequiredGridIntake D vSolar vWind x = fun t ↦
      max 0 ((∑ i ∈ outflowSet, x i t) - (vSolar t * D.K .solar + vWind t * D.K .wind)) := by
  ext t; exact (by rw [minRequiredGridIntake] : minRequiredGridIntake D vSolar vWind x t = _)

@[simp, grind =]
theorem minRequiredGridIntake_apply {T : ℕ} (D : OperationalData T) (vSolar vWind : Fin T → ℝ)
    (x : ElecFlow → Fin T → ℝ) (t : Fin T) :
    minRequiredGridIntake D vSolar vWind x t =
      max 0 ((∑ i ∈ outflowSet, x i t) - (vSolar t * D.K .solar + vWind t * D.K .wind)) := by
  exact (by rw [minRequiredGridIntake] : minRequiredGridIntake D vSolar vWind x t = _)

/-- Satisfying both the operational energy-balance inequality and nonnegativity `0 ≤ xg` at time
`t` is equivalent to `minRequiredGridIntake D vSolar vWind x t ≤ xg`. -/
theorem operationalBalance_iff_minRequiredGridIntake_le {T : ℕ} (D : OperationalData T)
    (vSolar vWind : Fin T → ℝ) (x : ElecFlow → Fin T → ℝ) (t : Fin T) (xg : ℝ) :
    ((∑ i ∈ outflowSet, x i t) - xg ≤ vSolar t * D.K .solar + vWind t * D.K .wind ∧ 0 ≤ xg) ↔
      minRequiredGridIntake D vSolar vWind x t ≤ xg := by
  rw [minRequiredGridIntake_apply, max_le_iff]
  exact ⟨fun ⟨hbal, hnn⟩ ↦ ⟨hnn, by linarith⟩, fun ⟨hnn, hdiff⟩ ↦ ⟨by linarith, hnn⟩⟩

/-! ### Affine decision rules and stage-wise restriction -/

/-- Evaluates the electricity-flow affine decision rule `z_x + V_x u` at perturbation `u`. -/
noncomputable def FullAffineRule.evalX {T : ℕ} (rule : FullAffineRule T)
    (u : OperationalIndex T → ℝ) (i : ElecFlow) (t : Fin T) : ℝ :=
  rule.zX i t + ∑ idx : OperationalIndex T, rule.vX i t idx * u idx

theorem FullAffineRule.evalX_def {T : ℕ} (rule : FullAffineRule T) :
    rule.evalX = fun u i t ↦
      rule.zX i t + ∑ idx : OperationalIndex T, rule.vX i t idx * u idx := by
  ext u i t; exact (by rw [FullAffineRule.evalX] : rule.evalX u i t = _)

@[simp, grind =]
theorem FullAffineRule.evalX_apply {T : ℕ} (rule : FullAffineRule T)
    (u : OperationalIndex T → ℝ) (i : ElecFlow) (t : Fin T) :
    rule.evalX u i t = rule.zX i t + ∑ idx : OperationalIndex T, rule.vX i t idx * u idx := by
  exact (by rw [FullAffineRule.evalX] : rule.evalX u i t = _)

/-- Evaluates the mass-flow affine decision rule `z_w + V_w u` at perturbation `u`. -/
noncomputable def FullAffineRule.evalW {T : ℕ} (rule : FullAffineRule T)
    (u : OperationalIndex T → ℝ) (j : MassFlow) (t : Fin T) : ℝ :=
  rule.zW j t + ∑ idx : OperationalIndex T, rule.vW j t idx * u idx

theorem FullAffineRule.evalW_def {T : ℕ} (rule : FullAffineRule T) :
    rule.evalW = fun u j t ↦
      rule.zW j t + ∑ idx : OperationalIndex T, rule.vW j t idx * u idx := by
  ext u j t; exact (by rw [FullAffineRule.evalW] : rule.evalW u j t = _)

@[simp, grind =]
theorem FullAffineRule.evalW_apply {T : ℕ} (rule : FullAffineRule T)
    (u : OperationalIndex T → ℝ) (j : MassFlow) (t : Fin T) :
    rule.evalW u j t = rule.zW j t + ∑ idx : OperationalIndex T, rule.vW j t idx * u idx := by
  exact (by rw [FullAffineRule.evalW] : rule.evalW u j t = _)

/-- Embeds a stage-wise affine policy into `FullAffineRule T` by setting off-stage entries of
`V_x` and `V_w` (`t' ≠ t`) to zero. -/
def StageWiseAffineRule.toFull {T : ℕ} (sw : StageWiseAffineRule T) : FullAffineRule T where
  zX := sw.zX
  vX i t idx := if idx.2 = t then
    match idx.1 with | .solar => sw.vXSolar i t | .wind => sw.vXWind i t else 0
  zW := sw.zW
  vW j t idx := if idx.2 = t then
    match idx.1 with | .solar => sw.vWSolar j t | .wind => sw.vWWind j t else 0

@[simp]
theorem StageWiseAffineRule.toFull_zX {T : ℕ} (sw : StageWiseAffineRule T) :
    sw.toFull.zX = sw.zX := by
  exact (by rw [StageWiseAffineRule.toFull] : sw.toFull.zX = _)

@[simp]
theorem StageWiseAffineRule.toFull_zW {T : ℕ} (sw : StageWiseAffineRule T) :
    sw.toFull.zW = sw.zW := by
  exact (by rw [StageWiseAffineRule.toFull] : sw.toFull.zW = _)

/-- Stage-wise electricity evaluation recovers `z_i^t + V_x^{(i,t),(s,t)} u_s^t +
V_x^{(i,t),(w,t)} u_w^t`. -/
theorem StageWiseAffineRule.toFull_evalX {T : ℕ} (sw : StageWiseAffineRule T)
    (u : OperationalIndex T → ℝ) (i : ElecFlow) (t : Fin T) :
    sw.toFull.evalX u i t =
      sw.zX i t + sw.vXSolar i t * u (.solar, t) + sw.vXWind i t * u (.wind, t) := by
  rw [FullAffineRule.evalX_apply sw.toFull, StageWiseAffineRule.toFull, Fintype.sum_prod_type]
  simp only [sum_operationalSource, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

/-- Stage-wise mass-flow evaluation recovers `z_j^t + V_w^{(j,t),(s,t)} u_s^t +
V_w^{(j,t),(w,t)} u_w^t`. -/
theorem StageWiseAffineRule.toFull_evalW {T : ℕ} (sw : StageWiseAffineRule T)
    (u : OperationalIndex T → ℝ) (j : MassFlow) (t : Fin T) :
    sw.toFull.evalW u j t =
      sw.zW j t + sw.vWSolar j t * u (.solar, t) + sw.vWWind j t * u (.wind, t) := by
  rw [FullAffineRule.evalW_apply sw.toFull, StageWiseAffineRule.toFull, Fintype.sum_prod_type]
  simp only [sum_operationalSource, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

/-! ### Forecast vector and ellipsoidal--box uncertainty set -/

/-- Point-forecast vector `\overline{v} = (\overline{v}_s^1, …, \overline{v}_s^T,
\overline{v}_w^1, …, \overline{v}_w^T)` indexed by `OperationalIndex T`. -/
def forecastVec {T : ℕ} (D : OperationalData T) : OperationalIndex T → ℝ
  | (.solar, t) => D.vBarSolar t
  | (.wind, t) => D.vBarWind t

theorem forecastVec_def {T : ℕ} (D : OperationalData T) :
    forecastVec D = fun idx ↦
      match idx with | (.solar, t) => D.vBarSolar t | (.wind, t) => D.vBarWind t := by
  ext ⟨s, t⟩; cases s <;> rw [forecastVec]

@[simp, grind =]
theorem forecastVec_solar {T : ℕ} (D : OperationalData T) (t : Fin T) :
    forecastVec D (.solar, t) = D.vBarSolar t := by
  exact (by rw [forecastVec] : forecastVec D (.solar, t) = _)

@[simp, grind =]
theorem forecastVec_wind {T : ℕ} (D : OperationalData T) (t : Fin T) :
    forecastVec D (.wind, t) = D.vBarWind t := by
  exact (by rw [forecastVec] : forecastVec D (.wind, t) = _)

/-- Operational ellipsoidal--box uncertainty set `\mathcal{U}` intersecting the capacity-factor
box `[-\overline{v}, 1 - \overline{v}]` with the centered covariance ellipsoid of radius `Ω`. -/
def operationalUncertaintySet {T : ℕ} (D : OperationalData T) : Set (OperationalIndex T → ℝ) :=
  Optimization.ellipsoidalBoxSet D.sigma D.omega (-forecastVec D) (1 - forecastVec D)

theorem operationalUncertaintySet_def {T : ℕ} (D : OperationalData T) :
    operationalUncertaintySet D =
      Optimization.ellipsoidalBoxSet D.sigma D.omega (-forecastVec D) (1 - forecastVec D) := by
  exact (by rw [operationalUncertaintySet] : operationalUncertaintySet D = _)

/-- Membership in `operationalUncertaintySet D` is equivalent to `0 ≤ \overline{v} + u ≤ 1`
coordinate-wise together with `u ∈ Optimization.ellipsoidSet D.sigma D.omega`. -/
@[grind =]
theorem mem_operationalUncertaintySet_iff {T : ℕ} {D : OperationalData T}
    {u : OperationalIndex T → ℝ} :
    u ∈ operationalUncertaintySet D ↔
      (∀ idx : OperationalIndex T,
        0 ≤ forecastVec D idx + u idx ∧ forecastVec D idx + u idx ≤ 1) ∧
      u ∈ Optimization.ellipsoidSet D.sigma D.omega := by
  rw [operationalUncertaintySet_def, Optimization.mem_ellipsoidalBoxSet_iff]
  refine ⟨fun ⟨hL, hU, hell⟩ ↦ ⟨fun idx ↦ ?_, hell⟩,
    fun ⟨hbox, hell⟩ ↦ ⟨fun idx ↦ ?_, fun idx ↦ ?_, hell⟩⟩
  · have h1 := hL idx; have h2 := hU idx
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.one_apply] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · simp only [Pi.neg_apply]; linarith [(hbox idx).1]
  · simp only [Pi.sub_apply, Pi.one_apply]; linarith [(hbox idx).2]

/-- Zero forecast error belongs to `operationalUncertaintySet D` whenever forecasts lie in
`[0, 1]` and `0 ≤ D.omega`. -/
theorem zero_mem_operationalUncertaintySet {T : ℕ} {D : OperationalData T}
    (hv0 : 0 ≤ forecastVec D) (hv1 : forecastVec D ≤ 1) (hΩ : 0 ≤ D.omega) :
    (0 : OperationalIndex T → ℝ) ∈ operationalUncertaintySet D := by
  rw [operationalUncertaintySet_def, Optimization.zero_mem_ellipsoidalBoxSet_iff]
  refine ⟨fun idx ↦ ?_, fun idx ↦ ?_, hΩ⟩
  · simp only [Pi.neg_apply, Pi.zero_apply, Left.neg_nonpos_iff]; exact hv0 idx
  · simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply, sub_nonneg]; exact hv1 idx

/-- The operational uncertainty set `operationalUncertaintySet D` is convex. -/
theorem convex_operationalUncertaintySet {T : ℕ} (D : OperationalData T) :
    Convex ℝ (operationalUncertaintySet D) := by
  rw [operationalUncertaintySet_def]
  exact Optimization.convex_ellipsoidalBoxSet D.sigma D.omega (-forecastVec D) (1 - forecastVec D)

/-- The operational uncertainty set `operationalUncertaintySet D` is compact. -/
theorem isCompact_operationalUncertaintySet {T : ℕ} (D : OperationalData T) :
    IsCompact (operationalUncertaintySet D) := by
  rw [operationalUncertaintySet_def]
  exact Optimization.isCompact_ellipsoidalBoxSet D.sigma D.omega
    (-forecastVec D) (1 - forecastVec D)

/-! ### Epigraph reformulation and generic constraint representation -/

/-- Evaluates an affine decision rule (with grid-import schedule `xGrid`) into `OperationalVars T`
at perturbation `u`. -/
noncomputable def FullAffineRule.toOperationalVars {T : ℕ} (rule : FullAffineRule T)
    (xGrid : Fin T → ℝ) (u : OperationalIndex T → ℝ) : OperationalVars T where
  x i t := rule.evalX u i t
  w j t := rule.evalW u j t
  xGrid := xGrid

/-- Operational objective `f(z_x, z_w, V_x, V_w, u)` after substituting affine decision rules for
`x(u)` and `w(u)` (with grid imports `xGrid`). -/
noncomputable def operationalEpigraphObjective {T : ℕ} (D : OperationalData T)
    (rule : FullAffineRule T) (xGrid : Fin T → ℝ) (u : OperationalIndex T → ℝ) : ℝ :=
  operationalObjective D (rule.toOperationalVars xGrid u)

theorem operationalEpigraphObjective_def {T : ℕ} (D : OperationalData T)
    (rule : FullAffineRule T) (xGrid : Fin T → ℝ) :
    operationalEpigraphObjective D rule xGrid =
      fun u ↦ operationalObjective D (rule.toOperationalVars xGrid u) := by
  ext u
  exact (by rw [operationalEpigraphObjective] : operationalEpigraphObjective D rule xGrid u = _)

@[simp, grind =]
theorem operationalEpigraphObjective_apply {T : ℕ} (D : OperationalData T)
    (rule : FullAffineRule T) (xGrid : Fin T → ℝ) (u : OperationalIndex T → ℝ) :
    operationalEpigraphObjective D rule xGrid u = ∑ t : Fin T,
      (rule.evalW u .nh3 t + D.kB * rule.evalX u .bStore t +
        D.kH * rule.evalW u .h2Store t - D.mGrid * xGrid t) := by
  exact (by
    rw [operationalEpigraphObjective, operationalObjective_apply,
      FullAffineRule.toOperationalVars] :
    operationalEpigraphObjective D rule xGrid u = _)

/-- Epigraph reformulation: when `operationalUncertaintySet D` is nonempty, the worst-case
objective over `u ∈ operationalUncertaintySet D` is attained and satisfies `min_{u ∈ U} f(u) ≥ ψ`
if and only if `∀ u ∈ operationalUncertaintySet D, -f(u) + ψ ≤ 0`. -/
theorem epigraph_min_ge_iff_forall_le {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (xGrid : Fin T → ℝ) (psi : ℝ) (hne : (operationalUncertaintySet D).Nonempty) :
    (∃ uMin ∈ operationalUncertaintySet D,
      IsMinOn (operationalEpigraphObjective D rule xGrid) (operationalUncertaintySet D) uMin ∧
      psi ≤ operationalEpigraphObjective D rule xGrid uMin) ↔
    (∀ u ∈ operationalUncertaintySet D,
      -operationalEpigraphObjective D rule xGrid u + psi ≤ 0) := by
  have hcont : Continuous (operationalEpigraphObjective D rule xGrid) := by
    have hfun : operationalEpigraphObjective D rule xGrid = fun u ↦ ∑ t : Fin T,
        (rule.evalW u .nh3 t + D.kB * rule.evalX u .bStore t +
          D.kH * rule.evalW u .h2Store t - D.mGrid * xGrid t) := by
      ext u; exact operationalEpigraphObjective_apply D rule xGrid u
    rw [hfun]
    simp only [FullAffineRule.evalW_apply, FullAffineRule.evalX_apply]
    fun_prop
  obtain ⟨u₀, hu₀, hmin⟩ :=
    (isCompact_operationalUncertaintySet D).exists_isMinOn hne hcont.continuousOn
  refine ⟨fun ⟨uMin, _, hMin, hpsi⟩ u hu ↦ ?_, fun hall ↦ ⟨u₀, hu₀, hmin, ?_⟩⟩
  · linarith [isMinOn_iff.mp hMin u hu]
  · linarith [hall u₀ hu₀]

/-- Renewable capacity-coefficient vector `K_source^t` supported on `(.solar, t)` and
`(.wind, t)`. -/
def constraintKSource {T : ℕ} (D : OperationalData T) (t : Fin T) : OperationalIndex T → ℝ
  | (.solar, t') => if t' = t then D.K .solar else 0
  | (.wind, t') => if t' = t then D.K .wind else 0

theorem constraintKSource_def {T : ℕ} (D : OperationalData T) (t : Fin T) :
    constraintKSource D t = fun idx ↦ match idx with
      | (.solar, t') => if t' = t then D.K .solar else 0
      | (.wind, t') => if t' = t then D.K .wind else 0 := by
  ext ⟨s, t'⟩; cases s <;> rw [constraintKSource]

@[simp, grind =]
theorem constraintKSource_solar {T : ℕ} (D : OperationalData T) (t t' : Fin T) :
    constraintKSource D t (.solar, t') = if t' = t then D.K .solar else 0 := by
  rw [constraintKSource]

@[simp, grind =]
theorem constraintKSource_wind {T : ℕ} (D : OperationalData T) (t t' : Fin T) :
    constraintKSource D t (.wind, t') = if t' = t then D.K .wind else 0 := by
  rw [constraintKSource]

@[simp]
theorem dotProduct_constraintKSource {T : ℕ} (D : OperationalData T) (t : Fin T)
    (u : OperationalIndex T → ℝ) :
    u ⬝ᵥ constraintKSource D t = u (.solar, t) * D.K .solar + u (.wind, t) * D.K .wind := by
  simp only [dotProduct, Fintype.sum_prod_type, sum_operationalSource, constraintKSource_solar,
    constraintKSource_wind, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Left-hand side of the generic operational constraint `(20)` evaluated at perturbation `u`:
`\overline{a}_l^\top K + δ_l^ψ ψ + δ_l^e u^\top K_{\mathrm{source}}^t + d_{x,l}^\top x(u) +
d_{w,l}^\top w(u)`. -/
noncomputable def genericConstraintLHS {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (psi : ℝ) (C : GenericConstraint T) (u : OperationalIndex T → ℝ) : ℝ :=
  C.aBar ⬝ᵥ D.K + C.deltaPsi * psi + C.deltaE * (u ⬝ᵥ constraintKSource D C.tEnergy) +
    (∑ i : ElecFlow, ∑ t : Fin T, C.dX i t * rule.evalX u i t) +
    (∑ j : MassFlow, ∑ t : Fin T, C.dW j t * rule.evalW u j t)

theorem genericConstraintLHS_def {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (psi : ℝ) (C : GenericConstraint T) :
    genericConstraintLHS D rule psi C = fun u ↦
      C.aBar ⬝ᵥ D.K + C.deltaPsi * psi + C.deltaE * (u ⬝ᵥ constraintKSource D C.tEnergy) +
        (∑ i : ElecFlow, ∑ t : Fin T, C.dX i t * rule.evalX u i t) +
        (∑ j : MassFlow, ∑ t : Fin T, C.dW j t * rule.evalW u j t) := by
  ext u; exact (by rw [genericConstraintLHS] : genericConstraintLHS D rule psi C u = _)

@[simp, grind =]
theorem genericConstraintLHS_apply {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (psi : ℝ) (C : GenericConstraint T) (u : OperationalIndex T → ℝ) :
    genericConstraintLHS D rule psi C u =
      C.aBar ⬝ᵥ D.K + C.deltaPsi * psi + C.deltaE * (u ⬝ᵥ constraintKSource D C.tEnergy) +
        (∑ i : ElecFlow, ∑ t : Fin T, C.dX i t * rule.evalX u i t) +
        (∑ j : MassFlow, ∑ t : Fin T, C.dW j t * rule.evalW u j t) := by
  exact (by rw [genericConstraintLHS] : genericConstraintLHS D rule psi C u = _)

/-- Constant term `c_l = \overline{a}_l^\top K + δ_l^ψ ψ + d_{x,l}^\top z_x + d_{w,l}^\top z_w`
in the AARC derivation (Appendix B.2). -/
noncomputable def constraintConstTerm {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (psi : ℝ) (C : GenericConstraint T) : ℝ :=
  C.aBar ⬝ᵥ D.K + C.deltaPsi * psi +
    (∑ i : ElecFlow, ∑ t : Fin T, C.dX i t * rule.zX i t) +
    (∑ j : MassFlow, ∑ t : Fin T, C.dW j t * rule.zW j t)

theorem constraintConstTerm_def {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (psi : ℝ) (C : GenericConstraint T) :
    constraintConstTerm D rule psi C =
      C.aBar ⬝ᵥ D.K + C.deltaPsi * psi +
        (∑ i : ElecFlow, ∑ t : Fin T, C.dX i t * rule.zX i t) +
        (∑ j : MassFlow, ∑ t : Fin T, C.dW j t * rule.zW j t) := by
  exact (by rw [constraintConstTerm] : constraintConstTerm D rule psi C = _)

/-- Uncertainty coefficient vector `q_l = δ_l^e K_{\mathrm{source}}^t + V_x^\top d_{x,l} +
V_w^\top d_{w,l}` in the AARC derivation (Appendix B.2). -/
noncomputable def constraintUncertCoeff {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (C : GenericConstraint T) : OperationalIndex T → ℝ :=
  fun idx ↦ C.deltaE * constraintKSource D C.tEnergy idx +
    (∑ i : ElecFlow, ∑ t : Fin T, C.dX i t * rule.vX i t idx) +
    (∑ j : MassFlow, ∑ t : Fin T, C.dW j t * rule.vW j t idx)

theorem constraintUncertCoeff_def {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (C : GenericConstraint T) :
    constraintUncertCoeff D rule C = fun idx ↦ C.deltaE * constraintKSource D C.tEnergy idx +
      (∑ i : ElecFlow, ∑ t : Fin T, C.dX i t * rule.vX i t idx) +
      (∑ j : MassFlow, ∑ t : Fin T, C.dW j t * rule.vW j t idx) := by
  ext idx; exact (by rw [constraintUncertCoeff] : constraintUncertCoeff D rule C idx = _)

@[simp, grind =]
theorem constraintUncertCoeff_apply {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (C : GenericConstraint T) (idx : OperationalIndex T) :
    constraintUncertCoeff D rule C idx = C.deltaE * constraintKSource D C.tEnergy idx +
      (∑ i : ElecFlow, ∑ t : Fin T, C.dX i t * rule.vX i t idx) +
      (∑ j : MassFlow, ∑ t : Fin T, C.dW j t * rule.vW j t idx) := by
  exact (by rw [constraintUncertCoeff] : constraintUncertCoeff D rule C idx = _)

/-- Linear decomposition `genericConstraintLHS D rule psi C u = c_l + q_l ⬝ᵥ u` from Appendix B.2.
-/
theorem genericConstraintLHS_eq_const_add_dotProduct {T : ℕ} (D : OperationalData T)
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T) (u : OperationalIndex T → ℝ) :
    genericConstraintLHS D rule psi C u =
      constraintConstTerm D rule psi C + constraintUncertCoeff D rule C ⬝ᵥ u := by
  rw [genericConstraintLHS_apply, constraintConstTerm_def]
  simp only [FullAffineRule.evalX_apply, FullAffineRule.evalW_apply, dotProduct,
    constraintUncertCoeff_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hx : (∑ i : ElecFlow, ∑ t : Fin T, ∑ idx : OperationalIndex T,
        C.dX i t * (rule.vX i t idx * u idx)) =
      ∑ idx : OperationalIndex T, (∑ i : ElecFlow, ∑ t : Fin T, C.dX i t * rule.vX i t idx) *
        u idx := by
    calc (∑ i, ∑ t, ∑ idx, C.dX i t * (rule.vX i t idx * u idx))
        = ∑ idx, ∑ i, ∑ t, C.dX i t * (rule.vX i t idx * u idx) :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.sum_mul, mul_assoc]
  have hw : (∑ j : MassFlow, ∑ t : Fin T, ∑ idx : OperationalIndex T,
        C.dW j t * (rule.vW j t idx * u idx)) =
      ∑ idx : OperationalIndex T, (∑ j : MassFlow, ∑ t : Fin T, C.dW j t * rule.vW j t idx) *
        u idx := by
    calc (∑ j, ∑ t, ∑ idx, C.dW j t * (rule.vW j t idx * u idx))
        = ∑ idx, ∑ j, ∑ t, C.dW j t * (rule.vW j t idx * u idx) :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.sum_mul, mul_assoc]
  have hdot : (∑ idx : OperationalIndex T, (C.deltaE * constraintKSource D C.tEnergy idx +
          (∑ i : ElecFlow, ∑ t : Fin T, C.dX i t * rule.vX i t idx) +
          (∑ j : MassFlow, ∑ t : Fin T, C.dW j t * rule.vW j t idx)) * u idx) =
      (∑ idx, C.deltaE * (u idx * constraintKSource D C.tEnergy idx)) +
        (∑ idx, (∑ i, ∑ t, C.dX i t * rule.vX i t idx) * u idx) +
        (∑ idx, (∑ j, ∑ t, C.dW j t * rule.vW j t idx) * u idx) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hx, hw, hdot]; ring

/-- Robust feasibility of a generic operational constraint `(20)` across all forecast errors in
`operationalUncertaintySet D`. -/
def GenericConstraintRobustFeasible {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (psi : ℝ) (C : GenericConstraint T) : Prop :=
  ∀ u ∈ operationalUncertaintySet D, genericConstraintLHS D rule psi C u ≤ C.b

theorem GenericConstraintRobustFeasible_def {T : ℕ} (D : OperationalData T)
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T) :
    GenericConstraintRobustFeasible D rule psi C ↔
      ∀ u ∈ operationalUncertaintySet D, genericConstraintLHS D rule psi C u ≤ C.b :=
  (Iff.rfl : GenericConstraintRobustFeasible D rule psi C ↔ _)

/-- Instantiation of `GenericConstraint T` for the epigraph objective constraint `(19)` with
`δ_l^ψ = 1` and `δ_l^e = 0` (for horizon `0 < T` supplying `tEnergy := ⟨0, hT⟩`). -/
noncomputable def epigraphGenericConstraint {T : ℕ} (hT : 0 < T) (D : OperationalData T)
    (xGrid : Fin T → ℝ) : GenericConstraint T where
  aBar := 0; deltaPsi := 1; deltaE := 0; tEnergy := ⟨0, hT⟩
  dX i _ := if i = .bStore then -D.kB else 0
  dW j _ := if j = .nh3 then -1 else if j = .h2Store then -D.kH else 0
  b := -(∑ t : Fin T, D.mGrid * xGrid t)

/-- The epigraph inequality `-f(u) + ψ ≤ 0` for all `u ∈ operationalUncertaintySet D` is
equivalent to `GenericConstraintRobustFeasible D rule psi (epigraphGenericConstraint hT D xGrid)`.
-/
theorem epigraph_iff_genericConstraintRobustFeasible {T : ℕ} (hT : 0 < T)
    (D : OperationalData T) (rule : FullAffineRule T) (xGrid : Fin T → ℝ) (psi : ℝ) :
    (∀ u ∈ operationalUncertaintySet D,
      -operationalEpigraphObjective D rule xGrid u + psi ≤ 0) ↔
    GenericConstraintRobustFeasible D rule psi (epigraphGenericConstraint hT D xGrid) := by
  rw [GenericConstraintRobustFeasible_def]
  have hlhs : ∀ u : OperationalIndex T → ℝ,
      genericConstraintLHS D rule psi (epigraphGenericConstraint hT D xGrid) u =
        psi - ∑ t : Fin T, (rule.evalW u .nh3 t + D.kB * rule.evalX u .bStore t +
          D.kH * rule.evalW u .h2Store t) := by
    intro u; rw [genericConstraintLHS_apply]
    simp only [epigraphGenericConstraint, zero_dotProduct, one_mul, zero_mul, add_zero, zero_add]
    have hx : (∑ i : ElecFlow, ∑ t : Fin T, (if i = .bStore then -D.kB else 0) *
        rule.evalX u i t) = ∑ t : Fin T, (-D.kB * rule.evalX u .bStore t) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [ite_mul, zero_mul]
    have hw : (∑ j : MassFlow, ∑ t : Fin T,
        (if j = .nh3 then -1 else if j = .h2Store then -D.kH else 0) * rule.evalW u j t) =
        ∑ t : Fin T, (-rule.evalW u .nh3 t - D.kH * rule.evalW u .h2Store t) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have huniv : (Finset.univ : Finset MassFlow) =
          {.hbH2, .h2, .h2In, .h2Out, .h2Store, .nh3, .n2, .h2o} := by ext j; cases j <;> simp
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num; ring
    rw [hx, hw]
    have hsum : (∑ t : Fin T, (-D.kB * rule.evalX u .bStore t)) +
        (∑ t : Fin T, (-rule.evalW u .nh3 t - D.kH * rule.evalW u .h2Store t)) =
        -(∑ t : Fin T, (rule.evalW u .nh3 t + D.kB * rule.evalX u .bStore t +
          D.kH * rule.evalW u .h2Store t)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  refine forall₂_congr fun u _ ↦ ?_
  rw [hlhs u, operationalEpigraphObjective_apply]
  simp only [epigraphGenericConstraint, Finset.sum_sub_distrib]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Instantiation of `GenericConstraint T` for the operational energy-balance constraint `(15)` at
time `t` with grid intake `xg` (`δ_l^ψ = 0`, `δ_l^e = -1`). -/
def energyBalanceGenericConstraint {T : ℕ} (D : OperationalData T) (t : Fin T) (xg : ℝ) :
    GenericConstraint T where
  aBar | .solar => -D.vBarSolar t | .wind => -D.vBarWind t | _ => 0
  deltaPsi := 0; deltaE := -1; tEnergy := t
  dX i t' := if i ∈ outflowSet ∧ t' = t then 1 else 0
  dW _ _ := 0; b := xg

/-- Energy-balance robust feasibility at time `t` (with grid intake `xg`) is equivalent to
`GenericConstraintRobustFeasible D rule psi (energyBalanceGenericConstraint D t xg)`. -/
theorem energyBalance_iff_genericConstraintRobustFeasible {T : ℕ} (D : OperationalData T)
    (rule : FullAffineRule T) (psi : ℝ) (t : Fin T) (xg : ℝ) :
    (∀ u ∈ operationalUncertaintySet D,
      (∑ i ∈ outflowSet, rule.evalX u i t) - xg ≤
        (D.vBarSolar t + u (.solar, t)) * D.K .solar +
          (D.vBarWind t + u (.wind, t)) * D.K .wind) ↔
    GenericConstraintRobustFeasible D rule psi (energyBalanceGenericConstraint D t xg) := by
  rw [GenericConstraintRobustFeasible_def]
  refine forall₂_congr fun u _ ↦ ?_
  rw [genericConstraintLHS_apply]
  simp only [energyBalanceGenericConstraint, dotProduct_constraintKSource, zero_mul, add_zero,
    Finset.sum_const_zero]
  have ha : (fun k : Component ↦
      match k with | .solar => -D.vBarSolar t | .wind => -D.vBarWind t | _ => 0) ⬝ᵥ D.K =
      -(D.vBarSolar t * D.K .solar + D.vBarWind t * D.K .wind) := by
    simp only [dotProduct, sum_component]; ring
  have hx : (∑ i : ElecFlow, ∑ t' : Fin T,
      (if i ∈ outflowSet ∧ t' = t then (1 : ℝ) else 0) * rule.evalX u i t') =
      ∑ i ∈ outflowSet, rule.evalX u i t := by
    calc (∑ i, ∑ t', (if i ∈ outflowSet ∧ t' = t then (1 : ℝ) else 0) * rule.evalX u i t')
        = ∑ i, (if i ∈ outflowSet then rule.evalX u i t else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ outflowSet <;> simp [hi]
      _ = ∑ i ∈ outflowSet, rule.evalX u i t := by
          rw [← Finset.sum_filter]; congr 1; ext i; simp
  rw [ha, hx]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Proposition 4.1: Affinely Adaptive Robust Counterpart (AARC) -/

/-- Affinely adaptive robust counterpart (`(21)`) of a generic operational constraint `(20)` with
`L = -forecastVec D` and `U = 1 - forecastVec D`. -/
def AARCFeasible {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T) (psi : ℝ)
    (C : GenericConstraint T) : Prop :=
  ∃ α β : OperationalIndex T → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
    constraintConstTerm D rule psi C +
      (1 - forecastVec D) ⬝ᵥ β - (-forecastVec D) ⬝ᵥ α +
      D.omega * ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ (constraintUncertCoeff D rule C - β + α))‖ ≤
        C.b

theorem AARCFeasible_def {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T) (psi : ℝ)
    (C : GenericConstraint T) :
    AARCFeasible D rule psi C ↔
      ∃ α β : OperationalIndex T → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        constraintConstTerm D rule psi C +
          (1 - forecastVec D) ⬝ᵥ β - (-forecastVec D) ⬝ᵥ α +
          D.omega *
            ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ (constraintUncertCoeff D rule C - β + α))‖ ≤
            C.b :=
  (Iff.rfl : AARCFeasible D rule psi C ↔ _)

/-- **Proposition 4.1 (AARC derivation)**: for positive-semidefinite covariance `D.sigma`,
robustness parameter `0 ≤ D.omega`, and point forecasts satisfying `0 ≤ forecastVec D ≤ 1` (so
`L = -forecastVec D ≤ 0 ≤ 1 - forecastVec D = U`), the generic operational robust constraint
`(20)` holds over `operationalUncertaintySet D` if and only if the second-order cone AARC `(21)`
holds for some nonnegative auxiliary multipliers `α, β ≥ 0`. -/
theorem proposition_3_aarc_iff {T : ℕ} {D : OperationalData T} (hSigma : D.sigma.PosSemidef)
    (hOmega : 0 ≤ D.omega) (hv0 : 0 ≤ forecastVec D) (hv1 : forecastVec D ≤ 1)
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T) :
    GenericConstraintRobustFeasible D rule psi C ↔ AARCFeasible D rule psi C := by
  have hL : -forecastVec D ≤ 0 := fun idx ↦ by
    simp only [Pi.neg_apply, Pi.zero_apply, Left.neg_nonpos_iff]; exact hv0 idx
  have hU : 0 ≤ 1 - forecastVec D := fun idx ↦ by
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.one_apply, sub_nonneg]; exact hv1 idx
  rw [GenericConstraintRobustFeasible_def, AARCFeasible_def, operationalUncertaintySet_def]
  have hrew :
      (∀ u ∈ Optimization.ellipsoidalBoxSet D.sigma D.omega (-forecastVec D) (1 - forecastVec D),
        genericConstraintLHS D rule psi C u ≤ C.b) ↔
      (∀ u ∈ Optimization.ellipsoidalBoxSet D.sigma D.omega (-forecastVec D) (1 - forecastVec D),
        constraintUncertCoeff D rule C ⬝ᵥ u ≤ C.b - constraintConstTerm D rule psi C) := by
    refine forall₂_congr fun u _ ↦ ?_
    rw [genericConstraintLHS_eq_const_add_dotProduct]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hrew, Optimization.forall_mem_ellipsoidalBoxSet_dotProduct_le_iff hSigma hOmega hL hU]
  refine exists_congr fun α ↦ exists_congr fun β ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Nighttime-solar rank-deficient covariance witness -/

private noncomputable def nighttimeSigma :
    Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ match idx₁.1, idx₂.1 with | .wind, .wind => 1 / 4 | _, _ => 0

private noncomputable def nighttimeSqrtSigma :
    Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ match idx₁.1, idx₂.1 with | .wind, .wind => 1 / 2 | _, _ => 0

private lemma nighttimeSigma_posSemidef : nighttimeSigma.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext ⟨s₁, t₁⟩ ⟨s₂, t₂⟩
    fin_cases t₁; fin_cases t₂; cases s₁ <;> cases s₂ <;> simp [nighttimeSigma]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_unique,
      sum_operationalSource, nighttimeSigma, Matrix.of_apply]
    have hnn : 0 ≤ (1 / 4 : ℝ) * x (.wind, default) ^ 2 := by positivity
    linarith

private lemma nighttimeSigma_not_posDef : ¬ nighttimeSigma.PosDef := by
  intro hpd
  let eSolar : OperationalIndex 1 → ℝ := fun idx ↦
    match idx.1 with | .solar => 1 | .wind => 0
  have hne : eSolar ≠ 0 := fun h0 ↦ by simpa [eSolar] using congrFun h0 (.solar, 0)
  have hpos := hpd.dotProduct_mulVec_pos hne
  simp [eSolar, nighttimeSigma, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    sum_operationalSource] at hpos

private lemma cfcSqrt_nighttimeSigma : CFC.sqrt nighttimeSigma = nighttimeSqrtSigma := by
  let R := CFC.sqrt nighttimeSigma
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg nighttimeSigma)
  have hS_nn : (0 : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ) ≤ nighttimeSigma :=
    Matrix.nonneg_iff_posSemidef.mpr nighttimeSigma_posSemidef
  have hsq : R * R = nighttimeSigma := CFC.sqrt_mul_sqrt_self nighttimeSigma hS_nn
  have hsym : R (.solar, 0) (.wind, 0) = R (.wind, 0) (.solar, 0) :=
    hR_psd.isHermitian.isSymm.apply (.wind, 0) (.solar, 0)
  have hd : (default : Fin 1) = 0 := rfl
  have h00_eq : R (.solar, 0) (.solar, 0) * R (.solar, 0) (.solar, 0) +
      R (.wind, 0) (.solar, 0) * R (.wind, 0) (.solar, 0) = 0 := by
    have h := congrFun (congrFun hsq (.solar, 0)) (.solar, 0)
    simp only [nighttimeSigma, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      sum_operationalSource, Matrix.of_apply, hd, hsym] at h
    exact h
  have hss : R (.solar, 0) (.solar, 0) = 0 := by
    nlinarith [sq_nonneg (R (.solar, 0) (.solar, 0)), sq_nonneg (R (.wind, 0) (.solar, 0))]
  have hws : R (.wind, 0) (.solar, 0) = 0 := by
    nlinarith [sq_nonneg (R (.solar, 0) (.solar, 0)), sq_nonneg (R (.wind, 0) (.solar, 0))]
  have hsw : R (.solar, 0) (.wind, 0) = 0 := hsym.trans hws
  have hww_sq : R (.wind, 0) (.wind, 0) * R (.wind, 0) (.wind, 0) = 1 / 4 := by
    have h := congrFun (congrFun hsq (.wind, 0)) (.wind, 0)
    simp only [nighttimeSigma, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      sum_operationalSource, Matrix.of_apply, hd, hsw, hws] at h
    linarith
  have hww_nn : 0 ≤ R (.wind, 0) (.wind, 0) := hR_psd.diag_nonneg
  have hww : R (.wind, 0) (.wind, 0) = 1 / 2 := by nlinarith
  ext ⟨s₁, t₁⟩ ⟨s₂, t₂⟩
  have ht₁ : t₁ = 0 := Subsingleton.elim t₁ 0
  have ht₂ : t₂ = 0 := Subsingleton.elim t₂ 0
  subst ht₁ ht₂
  cases s₁ <;> cases s₂
  · simpa [nighttimeSqrtSigma] using hss
  · simpa [nighttimeSqrtSigma] using hsw
  · simpa [nighttimeSqrtSigma] using hws
  · simpa [nighttimeSqrtSigma] using hww

private noncomputable def nighttimeData : OperationalData 1 where
  vBarSolar := fun _ ↦ 0; vBarWind := fun _ ↦ 1 / 2
  xBInit := 1 / 2; wH2Init := 1 / 2
  K | .solar => 1 | .wind => 2 | _ => 1
  deltaB := 1; deltaE := 1; yearIdx := 0; hoursYear := 1
  etaRTE := 1; etaHeat := 1; sBMax := 1; sH2Max := 1
  lambdaB := 1; lambdaH2 := 1
  phiEH2Comp := 1; phiEH2 := 1; phiEN2 := 1; phiEH2O := 1; phiENH3 := 1
  phiMH2H2O := 1; phiMNH3N2 := 1; phiMNH3H2 := 1
  lambdaHBMin := 1 / 10; lambdaHBE := 0
  kB := 1 / 10; kH := 1 / 10; mGrid := 10
  sigma := nighttimeSigma; omega := 1

/-- **Non-vacuity witness (`T = 1` nighttime solar with singular covariance)**: at night
(`vBarSolar = 0`, `vBarWind = 1/2`), with `Ω = 1` and rank-deficient covariance
`Σ = diag(0, 1/4)` (zero solar forecast variance, positive wind forecast variance `1/4`), all
hypotheses of `proposition_3_aarc_iff` hold jointly, `Σ` is positive semidefinite but not positive
definite, and a concrete stage-wise affine rule and energy-balance constraint satisfy both
`GenericConstraintRobustFeasible` and `AARCFeasible` (while also admitting a strictly feasible
`OperationalNominalFeasible` dispatch). -/
theorem aarc_singular_nighttime_witness :
    ∃ (D : OperationalData 1) (sw : StageWiseAffineRule 1) (C : GenericConstraint 1)
      (V : OperationalVars 1),
      D.sigma.PosSemidef ∧ ¬ D.sigma.PosDef ∧
      0 < D.omega ∧ (∀ k, 0 < D.K k) ∧
      D.vBarSolar 0 = 0 ∧ 0 < D.vBarWind 0 ∧
      0 ≤ forecastVec D ∧ forecastVec D ≤ 1 ∧
      OperationalNominalFeasible D D.vBarSolar D.vBarWind V ∧
      GenericConstraintRobustFeasible D sw.toFull 0 C ∧
      AARCFeasible D sw.toFull 0 C := by
  let D := nighttimeData
  let sw : StageWiseAffineRule 1 :=
    { zX := fun i _ ↦ if i = .hb then 1 / 4 else 0, vXSolar := fun _ _ ↦ 0,
      vXWind := fun i _ ↦ if i = .hb then 1 else 0, zW := fun _ _ ↦ 0,
      vWSolar := fun _ _ ↦ 0, vWWind := fun _ _ ↦ 0 }
  let C : GenericConstraint 1 := energyBalanceGenericConstraint D 0 0
  let V : OperationalVars 1 :=
    { x := fun i _ ↦ match i with
        | .hb => 1 / 5 | .d => 1 / 5 | .e => 1 / 5 | .a => 1 / 5 | .bStore => 1 / 2 | _ => 0,
      w := fun j _ ↦ match j with
        | .hbH2 => 1 / 5 | .h2 => 1 / 5 | .h2Store => 1 / 2 | .nh3 => 1 / 5
        | .n2 => 1 / 5 | .h2o => 1 / 5 | _ => 0,
      xGrid := fun _ ↦ 0 }
  have hv0 : 0 ≤ forecastVec D := by
    rintro ⟨s, t⟩; fin_cases t; cases s <;> norm_num [D, nighttimeData, forecastVec]
  have hv1 : forecastVec D ≤ 1 := by
    rintro ⟨s, t⟩; fin_cases t; cases s <;> norm_num [D, nighttimeData, forecastVec]
  have hnom : OperationalNominalFeasible D D.vBarSolar D.vBarWind V := by
    rw [OperationalNominalFeasible_def]
    refine ⟨fun t ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_,
      fun t ht ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_, fun t ↦ ?_, ⟨fun i t ↦ ?_, fun j t ↦ ?_, fun t ↦ ?_⟩⟩
    all_goals try exact absurd ht (by fin_cases t; simp)
    all_goals fin_cases t
    all_goals try (norm_num [D, nighttimeData, V]; done)
    · cases i <;> norm_num [V]
    · cases j <;> norm_num [V]
  have hrc : GenericConstraintRobustFeasible D sw.toFull 0 C := by
    rw [← energyBalance_iff_genericConstraintRobustFeasible]
    intro u hu
    rw [mem_operationalUncertaintySet_iff, Optimization.mem_ellipsoidSet_iff] at hu
    rcases hu with ⟨hbox, ξ, hξ, hmul⟩
    have hus : 0 ≤ u (.solar, 0) := by simpa [D, nighttimeData] using (hbox (.solar, 0)).1
    have hd : (default : Fin 1) = 0 := rfl
    have huw_eq : u (.wind, 0) = (1 / 2 : ℝ) * ξ (.wind, 0) := by
      have h := congrFun hmul (.wind, 0)
      have hsig : D.sigma = nighttimeSigma := rfl
      rw [hsig, cfcSqrt_nighttimeSigma] at h
      simp only [nighttimeSqrtSigma, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_unique, sum_operationalSource, Matrix.of_apply, hd] at h
      linarith
    have hξw_abs : |ξ (.wind, 0)| ≤ 1 := by
      have hsq : ∑ idx : OperationalIndex 1, ‖ξ idx‖ ^ 2 ≤ 1 ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
        simpa [D, nighttimeData] using h1
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, sum_operationalSource,
        Real.norm_eq_abs, sq_abs, hd] at hsq
      have hle : ξ (.wind, 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ξ (.solar, 0))]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have huw : -1 / 2 ≤ u (.wind, 0) := by rw [huw_eq]; linarith [(abs_le.mp hξw_abs).1]
    simp only [sum_outflowSet, StageWiseAffineRule.toFull_evalX, sw, D, nighttimeData]
    norm_num; linarith
  have haarc : AARCFeasible D sw.toFull 0 C :=
    (proposition_3_aarc_iff nighttimeSigma_posSemidef (by norm_num [D, nighttimeData])
      hv0 hv1 sw.toFull 0 C).mp hrc
  refine ⟨D, sw, C, V, nighttimeSigma_posSemidef, nighttimeSigma_not_posDef,
    by norm_num [D, nighttimeData], fun k ↦ by cases k <;> norm_num [D, nighttimeData],
    rfl, by norm_num [D, nighttimeData], hv0, hv1, hnom, hrc, haarc⟩

end

end Papers.arxiv_2606_08335
