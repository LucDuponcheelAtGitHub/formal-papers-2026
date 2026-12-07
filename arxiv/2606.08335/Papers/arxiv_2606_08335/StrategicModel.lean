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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strategic Green Ammonia Capacity Planning Model

This module formalizes Section 2 ("Strategic Model") and Appendix A (`Table 2`) of
*Robust Optimization for Green Ammonia Production*, establishing the infrastructure sets,
horizon indexing, model parameters, LCOA objective, perfect-foresight linear optimization (LO)
formulation, hot-idling and shutdown mixed-integer linear optimization (MILO) extension,
warm-start equivalence, bilinear strengthening cuts, LP-relaxation tightening separation,
shutdown-state binary invariant, and non-vacuity under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Sets, horizon indexing, and parameters**: `Component`, `ElecFlow`, `outflowSet`,
   `MassFlow`, chronological indexing `intraYearTime`, `globalTime`, `τPred`, `yearOf` over
   `(H D Y : ℕ)` (specializing to `24 × 365 × 15`), `StrategicParams`,
   `StrategicParams.WellPosed`, and `table2BaseParams`.
2. **Decision variables and LCOA objective**: `StrategicVars`, `capex`, `opex`, `lcoa`, and
   affine linearity `lcoa_affine_in_K` via `AffineMap ℝ (Component → ℝ) ℝ`.
3. **LO and MILO formulations**: `StrategicLOFeasible` encoding `(2a)–(2z)` (using `phiEH2Comp`
   in `(2l)`, matching Table 1/2 where the source equation misprinted `\phi^e_{H_2}`),
   `HBModeVars`, `extMode`, and `StrategicMILOFeasible` encoding `(3a)–(3q)` plus retained LO
   constraints `(2a)–(2u)`, `(2y)`, `(2z)`.
4. **Formulation strengthening and invariants**: `zeroModeVars`, `warmStart_feasible_milo_of_lo`,
   `milo_zeroModeVars_iff_lo`, `BilinearCutsFeasible` (`(2v')–(2x')`), `bilinearCuts_of_milo`,
   `milo_of_bilinearCuts`, `StrategicLPRelaxedFeasible`,
   `lpRelaxation_bilinearCuts_strictly_tighter`, `shutdown_state_binary_of_transitions`, and
   positive-capacity witness `exists_strategicLO_and_milo_feasible`.
-/

namespace Papers.arxiv_2606_08335

public section

/-! ### Infrastructure, electricity flow, and mass flow sets -/

/-- The 7 infrastructure components subject to strategic capacity planning (`\mathcal{K}`). -/
inductive Component
  | solar | wind | battery | desalination | electrolyzer | h2 | hb
  deriving DecidableEq, Repr

/-- The 13 electricity flow variables (`\mathcal{I}`). Note: the Section 2.1 list omits the
minus superscript on `b_{H_2^comp}`, matching `b^-_{H_2^comp}` in prose and `(2e)`. -/
inductive ElecFlow
  | hb | d | e | a | h2Comp | bIn | bOut
  | bOutE | bOutHB | bOutD | bOutA | bOutH2Comp | bStore
  deriving DecidableEq, Repr

/-- The 8 mass flow variables (`\mathcal{J}`). -/
inductive MassFlow
  | hbH2 | h2 | h2In | h2Out | h2Store | nh3 | n2 | h2o
  deriving DecidableEq, Repr

/-- Parameter bundle for the strategic green ammonia model over horizon `(H, D, Y)`. -/
@[ext]
structure StrategicParams (H D Y : ℕ) where
  /-- Capital expenditure coefficient `C_k` per unit capacity of component `k`. -/
  C : Component → ℝ
  /-- Annual fixed O&M cost coefficient `c_k` per unit capacity of component `k`. -/
  c : Component → ℝ
  /-- Transmission capital expenditure `C_{\mathrm{trans}}`. -/
  cTrans : ℝ
  /-- Port infrastructure capital expenditure `C_{\mathrm{port}}`. -/
  cPort : ℝ
  /-- Development cost markup fraction `C_{\mathrm{dev}}`. -/
  cDev : ℝ
  /-- Contingency cost markup fraction `C_{\mathrm{cont}}`. -/
  cCont : ℝ
  /-- Annual transmission O&M expenditure `\mathrm{OP}_{\mathrm{trans}}`. -/
  opTrans : ℝ
  /-- Annual port O&M expenditure `\mathrm{OP}_{\mathrm{port}}`. -/
  opPort : ℝ
  /-- Annual development O&M markup fraction `\mathrm{OP}_{\mathrm{dev}}`. -/
  opDev : ℝ
  /-- Annual contingency O&M markup fraction `\mathrm{OP}_{\mathrm{cont}}`. -/
  opCont : ℝ
  /-- Real discount rate `d` for present-value discounting. -/
  discountRate : ℝ
  /-- Annual green ammonia production target `\kappa_y` in year `y`. -/
  kappa : Fin Y → ℝ
  /-- Hourly solar capacity factor `\dot{v}^\tau_{\mathrm{solar}}`. -/
  vDotSolar : Fin (H * D * Y) → ℝ
  /-- Hourly wind capacity factor `\dot{v}^\tau_{\mathrm{wind}}`. -/
  vDotWind : Fin (H * D * Y) → ℝ
  /-- Battery round-trip efficiency `\eta_{\mathrm{RTE}}`. -/
  etaRTE : ℝ
  /-- Battery heat-loss efficiency `\eta_{\mathrm{heat}}`. -/
  etaHeat : ℝ
  /-- Initial battery fractional state of charge `S^{\mathrm{init}}_b`. -/
  sBInit : ℝ
  /-- Initial hydrogen storage fractional inventory `S^{\mathrm{init}}_{\mathrm{H}_2}`. -/
  sH2Init : ℝ
  /-- Maximum battery fractional state of charge `S^{\max}_b`. -/
  sBMax : ℝ
  /-- Maximum hydrogen storage fractional inventory `S^{\max}_{\mathrm{H}_2}`. -/
  sH2Max : ℝ
  /-- Battery power-to-energy C-rate `\Lambda_b`. -/
  lambdaB : ℝ
  /-- Hydrogen storage injection/withdrawal rate `\Lambda_{\mathrm{H}_2}`. -/
  lambdaH2 : ℝ
  /-- Yearly battery degradation factor `\delta_b`. -/
  deltaB : ℝ
  /-- Annual electrolyzer efficiency retention factor `\delta_e`. -/
  deltaE : ℝ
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
  /-- Haber-Bosch idle heater electricity ratio `\lambda^{\mathrm{idle}}_{\mathrm{HB}}`. -/
  lambdaHBIdle : ℝ
  /-- Cold-startup delay duration `L` in hours. -/
  lDelay : ℕ
  /-- Maximum allowable annual Haber-Bosch shutdowns `N_{\mathrm{shutdowns}}`. -/
  nShutdowns : ℕ

/-- Capacity and hourly flow decision variables `(K, x, w)` for the strategic model. -/
@[ext]
structure StrategicVars (H D Y : ℕ) where
  /-- Installed component capacities `K_k`. -/
  K : Component → ℝ
  /-- Hourly electricity flow rates `x^\tau_i`. -/
  x : ElecFlow → Fin (H * D * Y) → ℝ
  /-- Hourly mass flow rates `w^\tau_j`. -/
  w : MassFlow → Fin (H * D * Y) → ℝ

/-- Binary/continuous HB operating-mode variables `(o, p, q, r, s)` indexed by `(t, y)`. -/
@[ext]
structure HBModeVars (H D Y : ℕ) where
  /-- Haber-Bosch hot-idle state indicator `o_{t,y} \in \{0, 1\}`. -/
  o : Fin (H * D) → Fin Y → ℝ
  /-- Haber-Bosch shutdown state indicator `p_{t,y} \in \{0, 1\}`. -/
  p : Fin (H * D) → Fin Y → ℝ
  /-- Haber-Bosch hot-idle or shutdown indicator `q_{t,y} \in \{0, 1\}`. -/
  q : Fin (H * D) → Fin Y → ℝ
  /-- Haber-Bosch restart-initiation indicator `r_{t,y} \in \{0, 1\}`. -/
  r : Fin (H * D) → Fin Y → ℝ
  /-- Haber-Bosch shutdown-initiation indicator `s_{t,y} \in \{0, 1\}`. -/
  s : Fin (H * D) → Fin Y → ℝ

end

public section

/-! ### Finite set instances, outflows, and horizon indexing -/

instance instFintypeComponent : Fintype Component :=
  ⟨{.solar, .wind, .battery, .desalination, .electrolyzer, .h2, .hb},
    fun k ↦ by cases k <;> simp⟩

instance instFintypeElecFlow : Fintype ElecFlow :=
  ⟨{.hb, .d, .e, .a, .h2Comp, .bIn, .bOut, .bOutE, .bOutHB, .bOutD, .bOutA,
    .bOutH2Comp, .bStore}, fun i ↦ by cases i <;> simp⟩

instance instFintypeMassFlow : Fintype MassFlow :=
  ⟨{.hbH2, .h2, .h2In, .h2Out, .h2Store, .nh3, .n2, .h2o}, fun j ↦ by cases j <;> simp⟩

/-- Set of electricity outflows from renewable generation (`\mathcal{I}_{out}`). -/
def outflowSet : Finset ElecFlow := {.a, .bIn, .d, .e, .h2Comp, .hb}

lemma outflowSet_def :
    outflowSet = ({.a, .bIn, .d, .e, .h2Comp, .hb} : Finset ElecFlow) := (rfl)

@[simp, grind =]
lemma mem_outflowSet_iff (i : ElecFlow) :
    i ∈ outflowSet ↔ i = .a ∨ i = .bIn ∨ i = .d ∨ i = .e ∨ i = .h2Comp ∨ i = .hb := by
  simp [outflowSet_def]

@[simp]
lemma sum_outflowSet (f : ElecFlow → ℝ) :
    ∑ i ∈ outflowSet, f i = f .a + f .bIn + f .d + f .e + f .h2Comp + f .hb := by
  rw [outflowSet_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

@[simp]
lemma sum_component (f : Component → ℝ) :
    ∑ k : Component, f k = f .solar + f .wind + f .battery + f .desalination +
      f .electrolyzer + f .h2 + f .hb := by
  have huniv : (Finset.univ : Finset Component) =
      {.solar, .wind, .battery, .desalination, .electrolyzer, .h2, .hb} := by
    ext k; cases k <;> simp
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

/-- Default hours per day (`24`) in the paper's strategic model. -/
def paperHours : ℕ := 24
/-- Default days per year (`365`) in the paper's strategic model. -/
def paperDays : ℕ := 365
/-- Default planning horizon in years (`15`) in the paper's strategic model. -/
def paperYears : ℕ := 15
/-- Total number of hours `H \cdot D` in one operating year. -/
def hoursPerYear (H D : ℕ) : ℝ := (H * D : ℝ)
lemma paperHours_def : paperHours = 24 := (rfl)
lemma paperDays_def : paperDays = 365 := (rfl)
lemma paperYears_def : paperYears = 15 := (rfl)
lemma hoursPerYear_def (H D : ℕ) : hoursPerYear H D = (H * D : ℝ) := (rfl)
lemma hoursPerYear_paper : hoursPerYear paperHours paperDays = 8760 := by
  norm_num [hoursPerYear_def, paperHours_def, paperDays_def]

/-- Chronological intra-year hour index `H \cdot d + h` in `Fin (H * D)`. -/
def intraYearTime {H D : ℕ} (h : Fin H) (d : Fin D) : Fin (H * D) :=
  ⟨H * d.val + h.val, by
    calc H * d.val + h.val < H * d.val + H := Nat.add_lt_add_left h.isLt _
      _ = H * (d.val + 1) := by ring
      _ ≤ H * D := Nat.mul_le_mul_left H d.isLt⟩

/-- Chronological global hour index `(H \cdot D) \cdot y + t` in `Fin (H * D * Y)`. -/
def globalTime {H D Y : ℕ} (t : Fin (H * D)) (y : Fin Y) : Fin (H * D * Y) :=
  ⟨(H * D) * y.val + t.val, by
    calc (H * D) * y.val + t.val < (H * D) * y.val + H * D := Nat.add_lt_add_left t.isLt _
      _ = (H * D) * (y.val + 1) := by ring
      _ ≤ H * D * Y := Nat.mul_le_mul_left (H * D) y.isLt⟩

/-- Preceding global hour index `\tau - 1` for `0 < \tau`. -/
def τPred {H D Y : ℕ} (τ : Fin (H * D * Y)) (_hτ : 0 < τ.val) : Fin (H * D * Y) :=
  ⟨τ.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) τ.isLt⟩

/-- Planning year index `y = \lfloor \tau / (H \cdot D) \rfloor` of global hour `\tau`. -/
def yearOf {H D Y : ℕ} (τ : Fin (H * D * Y)) : Fin Y :=
  ⟨τ.val / (H * D), Nat.div_lt_of_lt_mul τ.isLt⟩

/-- Intra-year hour index `t = \tau \bmod (H \cdot D)` of global hour `\tau`. -/
def intraHourOf {H D Y : ℕ} (τ : Fin (H * D * Y)) : Fin (H * D) :=
  ⟨τ.val % (H * D), Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by
    have hlt := τ.isLt; simp [h0] at hlt)⟩

lemma intraYearTime_val {H D : ℕ} (h : Fin H) (d : Fin D) :
    (intraYearTime h d).val = H * d.val + h.val := (rfl)
lemma globalTime_val {H D Y : ℕ} (t : Fin (H * D)) (y : Fin Y) :
    (globalTime t y).val = H * D * y.val + t.val := (rfl)
lemma τPred_val {H D Y : ℕ} (τ : Fin (H * D * Y)) (hτ : 0 < τ.val) :
    (τPred τ hτ).val = τ.val - 1 := (rfl)
lemma yearOf_val {H D Y : ℕ} (τ : Fin (H * D * Y)) :
    (yearOf τ).val = τ.val / (H * D) := (rfl)

@[simp] lemma yearOf_globalTime {H D Y : ℕ} (t : Fin (H * D)) (y : Fin Y) :
    yearOf (globalTime t y) = y := by
  ext; have hHD : 0 < H * D := Nat.zero_lt_of_lt t.isLt
  simp [yearOf_val, globalTime_val, Nat.add_comm, Nat.add_mul_div_left _ _ hHD,
    Nat.div_eq_of_lt t.isLt]

@[simp] lemma intraHourOf_globalTime {H D Y : ℕ} (t : Fin (H * D)) (y : Fin Y) :
    intraHourOf (globalTime t y) = t := by
  ext; simp [intraHourOf, globalTime_val, Nat.mod_eq_of_lt t.isLt]

@[simp] lemma globalTime_intraHourOf_yearOf {H D Y : ℕ} (τ : Fin (H * D * Y)) :
    globalTime (intraHourOf τ) (yearOf τ) = τ := by
  ext; simp [globalTime_val, intraHourOf, yearOf_val, Nat.div_add_mod]

/-! ### Well-posedness and Appendix A Table 2 parameters -/

/-- Standing positivity, nonnegativity, and regularity assumptions on `StrategicParams`. -/
def StrategicParams.WellPosed {H D Y : ℕ} (P : StrategicParams H D Y) : Prop :=
  0 < H ∧ 0 < D ∧ 0 < Y ∧ (∀ k, 0 ≤ P.C k) ∧ (∀ k, 0 ≤ P.c k) ∧
  0 ≤ P.cTrans ∧ 0 ≤ P.cPort ∧ 0 ≤ P.cDev ∧ 0 ≤ P.cCont ∧
  0 ≤ P.opTrans ∧ 0 ≤ P.opPort ∧ 0 ≤ P.opDev ∧ 0 ≤ P.opCont ∧
  0 ≤ P.discountRate ∧ (∀ y, 0 ≤ P.kappa y) ∧
  0 < (∑ y : Fin Y, P.kappa y / (1 + P.discountRate) ^ (y.val + 1)) ∧
  (∀ τ, 0 ≤ P.vDotSolar τ) ∧ (∀ τ, 0 ≤ P.vDotWind τ) ∧
  0 < P.etaRTE ∧ P.etaRTE ≤ 1 ∧ 0 ≤ P.etaHeat ∧ P.etaHeat ≤ 1 ∧
  0 ≤ P.sBInit ∧ P.sBInit ≤ P.sBMax ∧ P.sBMax ≤ 1 ∧
  0 ≤ P.sH2Init ∧ P.sH2Init ≤ P.sH2Max ∧ P.sH2Max ≤ 1 ∧
  0 ≤ P.lambdaB ∧ 0 ≤ P.lambdaH2 ∧ 0 ≤ P.deltaB ∧ P.deltaB ≤ 1 ∧
  0 ≤ P.deltaE ∧ P.deltaE ≤ 1 ∧
  0 < P.phiEH2Comp ∧ 0 < P.phiEH2 ∧ 0 < P.phiEN2 ∧ 0 < P.phiEH2O ∧ 0 < P.phiENH3 ∧
  0 < P.phiMH2H2O ∧ 0 < P.phiMNH3N2 ∧ 0 < P.phiMNH3H2 ∧
  0 ≤ P.lambdaHBMin ∧ P.lambdaHBMin ≤ 1 ∧ 0 ≤ P.lambdaHBE ∧
  0 ≤ P.lambdaHBIdle ∧ P.lambdaHBIdle ≤ 1 ∧ 1 ≤ P.lDelay

lemma StrategicParams.wellPosed_def {H D Y : ℕ} (P : StrategicParams H D Y) :
    P.WellPosed ↔
      0 < H ∧ 0 < D ∧ 0 < Y ∧ (∀ k, 0 ≤ P.C k) ∧ (∀ k, 0 ≤ P.c k) ∧
      0 ≤ P.cTrans ∧ 0 ≤ P.cPort ∧ 0 ≤ P.cDev ∧ 0 ≤ P.cCont ∧
      0 ≤ P.opTrans ∧ 0 ≤ P.opPort ∧ 0 ≤ P.opDev ∧ 0 ≤ P.opCont ∧
      0 ≤ P.discountRate ∧ (∀ y, 0 ≤ P.kappa y) ∧
      0 < (∑ y : Fin Y, P.kappa y / (1 + P.discountRate) ^ (y.val + 1)) ∧
      (∀ τ, 0 ≤ P.vDotSolar τ) ∧ (∀ τ, 0 ≤ P.vDotWind τ) ∧
      0 < P.etaRTE ∧ P.etaRTE ≤ 1 ∧ 0 ≤ P.etaHeat ∧ P.etaHeat ≤ 1 ∧
      0 ≤ P.sBInit ∧ P.sBInit ≤ P.sBMax ∧ P.sBMax ≤ 1 ∧
      0 ≤ P.sH2Init ∧ P.sH2Init ≤ P.sH2Max ∧ P.sH2Max ≤ 1 ∧
      0 ≤ P.lambdaB ∧ 0 ≤ P.lambdaH2 ∧ 0 ≤ P.deltaB ∧ P.deltaB ≤ 1 ∧
      0 ≤ P.deltaE ∧ P.deltaE ≤ 1 ∧
      0 < P.phiEH2Comp ∧ 0 < P.phiEH2 ∧ 0 < P.phiEN2 ∧ 0 < P.phiEH2O ∧ 0 < P.phiENH3 ∧
      0 < P.phiMH2H2O ∧ 0 < P.phiMNH3N2 ∧ 0 < P.phiMNH3H2 ∧
      0 ≤ P.lambdaHBMin ∧ P.lambdaHBMin ≤ 1 ∧ 0 ≤ P.lambdaHBE ∧
      0 ≤ P.lambdaHBIdle ∧ P.lambdaHBIdle ≤ 1 ∧ 1 ≤ P.lDelay := (Iff.rfl : P.WellPosed ↔ _)

/-- Appendix A Table 2 base parameters (`L = 24`, `N_shutdowns = 10`; unit conversions
`C_d = 4/365`, `C_trans = 253e6`, `C_port = 200e6`, `λ^e_{HB} = 60e-6`, `Λ_{H2} = 17.46/24`). -/
noncomputable def table2BaseParams
    (vDotSolar vDotWind : Fin (paperHours * paperDays * paperYears) → ℝ) :
    StrategicParams paperHours paperDays paperYears where
  C
    | .solar => 605000 | .wind => 1100000 | .battery => 275000
    | .desalination => 4 / 365 | .electrolyzer => 1650000 | .h2 => 660000 | .hb => 816
  c
    | .solar => 0.015 * 605000 | .wind => 0.025 * 1100000 | .battery => 0.042 * 275000
    | .desalination => 0 | .electrolyzer => 0.035 * 1650000 | .h2 => 0.02 * 660000
    | .hb => 0.02 * 816
  cTrans := 253000000; cPort := 200000000; cDev := 0; cCont := 0
  opTrans := 0; opPort := 0; opDev := 0; opCont := 0
  discountRate := 0.06; kappa := fun _ ↦ 1000000
  vDotSolar := vDotSolar; vDotWind := vDotWind
  etaRTE := 0.85; etaHeat := 0.99; sBInit := 0.50; sH2Init := 0.50
  sBMax := 0.90; sH2Max := 0.90; lambdaB := 0.20; lambdaH2 := 17.46 / 24
  deltaB := 0.98; deltaE := 0.987
  phiEH2Comp := 0.741; phiEH2 := 0.0192; phiEN2 := 2.78; phiEH2O := 285.7; phiENH3 := 2.27
  phiMH2H2O := 0.04; phiMNH3N2 := 0.833; phiMNH3H2 := 0.179
  lambdaHBMin := 0.10; lambdaHBE := 60 / 1000000; lambdaHBIdle := 0.75
  lDelay := 24; nShutdowns := 10

lemma table2BaseParams_def
    (vDotSolar vDotWind : Fin (paperHours * paperDays * paperYears) → ℝ) :
    table2BaseParams vDotSolar vDotWind =
      { C := fun
          | .solar => 605000 | .wind => 1100000 | .battery => 275000
          | .desalination => 4 / 365 | .electrolyzer => 1650000 | .h2 => 660000 | .hb => 816
        c := fun
          | .solar => 0.015 * 605000 | .wind => 0.025 * 1100000 | .battery => 0.042 * 275000
          | .desalination => 0 | .electrolyzer => 0.035 * 1650000 | .h2 => 0.02 * 660000
          | .hb => 0.02 * 816
        cTrans := 253000000, cPort := 200000000, cDev := 0, cCont := 0
        opTrans := 0, opPort := 0, opDev := 0, opCont := 0
        discountRate := 0.06, kappa := fun _ ↦ 1000000
        vDotSolar := vDotSolar, vDotWind := vDotWind
        etaRTE := 0.85, etaHeat := 0.99, sBInit := 0.50, sH2Init := 0.50
        sBMax := 0.90, sH2Max := 0.90, lambdaB := 0.20, lambdaH2 := 17.46 / 24
        deltaB := 0.98, deltaE := 0.987
        phiEH2Comp := 0.741, phiEH2 := 0.0192, phiEN2 := 2.78, phiEH2O := 285.7
        phiENH3 := 2.27, phiMH2H2O := 0.04, phiMNH3N2 := 0.833, phiMNH3H2 := 0.179
        lambdaHBMin := 0.10, lambdaHBE := 60 / 1000000, lambdaHBIdle := 0.75
        lDelay := 24, nShutdowns := 10 } := (rfl)

theorem table2BaseParams_wellPosed
    {vDotSolar vDotWind : Fin (paperHours * paperDays * paperYears) → ℝ}
    (hvS : ∀ τ, 0 ≤ vDotSolar τ) (hvW : ∀ τ, 0 ≤ vDotWind τ) :
    (table2BaseParams vDotSolar vDotWind).WellPosed := by
  rw [StrategicParams.wellPosed_def]
  refine ⟨by decide, by decide, by decide,
    fun k ↦ by cases k <;> norm_num [table2BaseParams],
    fun k ↦ by cases k <;> norm_num [table2BaseParams],
    by norm_num [table2BaseParams], by norm_num [table2BaseParams],
    by norm_num [table2BaseParams], by norm_num [table2BaseParams],
    by norm_num [table2BaseParams], by norm_num [table2BaseParams],
    by norm_num [table2BaseParams], by norm_num [table2BaseParams],
    by norm_num [table2BaseParams], fun _ ↦ by norm_num [table2BaseParams], ?_, hvS, hvW, ?_⟩
  · have : Nonempty (Fin paperYears) := ⟨⟨0, by rw [paperYears_def]; decide⟩⟩
    simp only [table2BaseParams]
    exact Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty
  · simp only [table2BaseParams]; norm_num

/-! ### LCOA objective and affine linearity in capacities -/

/-- Total capital expenditure `\mathrm{CAPEX}` including development and contingency markups. -/
noncomputable def capex {H D Y : ℕ} (P : StrategicParams H D Y) (V : StrategicVars H D Y) : ℝ :=
  ((∑ k : Component, P.C k * V.K k) + P.cTrans + P.cPort) * (1 + P.cDev) * (1 + P.cCont)

/-- Annual operating expenditure `\mathrm{OPEX}` including development and contingency markups. -/
noncomputable def opex {H D Y : ℕ} (P : StrategicParams H D Y) (V : StrategicVars H D Y) : ℝ :=
  ((∑ k : Component, P.c k * V.K k) + P.opTrans + P.opPort) * (1 + P.opDev) * (1 + P.opCont)

/-- Levelized Cost of Ammonia `\mathrm{LCOA}` (equation `(1)`). -/
noncomputable def lcoa {H D Y : ℕ} (P : StrategicParams H D Y) (V : StrategicVars H D Y) : ℝ :=
  (capex P V + ∑ y : Fin Y, opex P V / (1 + P.discountRate) ^ (y.val + 1)) /
    (∑ y : Fin Y, P.kappa y / (1 + P.discountRate) ^ (y.val + 1))

lemma capex_def {H D Y : ℕ} (P : StrategicParams H D Y) (V : StrategicVars H D Y) :
    capex P V = ((∑ k : Component, P.C k * V.K k) + P.cTrans + P.cPort) *
      (1 + P.cDev) * (1 + P.cCont) := by
  exact (by rw [capex] : capex P V = _)
lemma opex_def {H D Y : ℕ} (P : StrategicParams H D Y) (V : StrategicVars H D Y) :
    opex P V = ((∑ k : Component, P.c k * V.K k) + P.opTrans + P.opPort) *
      (1 + P.opDev) * (1 + P.opCont) := by
  exact (by rw [opex] : opex P V = _)
lemma lcoa_def {H D Y : ℕ} (P : StrategicParams H D Y) (V : StrategicVars H D Y) :
    lcoa P V = (capex P V + ∑ y : Fin Y, opex P V / (1 + P.discountRate) ^ (y.val + 1)) /
      (∑ y : Fin Y, P.kappa y / (1 + P.discountRate) ^ (y.val + 1)) := by
  exact (by rw [lcoa] : lcoa P V = _)

/-- Discounted LCOA marginal cost coefficient of component `k`. -/
noncomputable def lcoaCoeff {H D Y : ℕ} (P : StrategicParams H D Y) (k : Component) : ℝ :=
  (P.C k * ((1 + P.cDev) * (1 + P.cCont)) +
    P.c k * ((1 + P.opDev) * (1 + P.opCont)) *
      (∑ y : Fin Y, 1 / (1 + P.discountRate) ^ (y.val + 1))) /
    (∑ y : Fin Y, P.kappa y / (1 + P.discountRate) ^ (y.val + 1))

/-- Discounted LCOA fixed infrastructure constant term. -/
noncomputable def lcoaConst {H D Y : ℕ} (P : StrategicParams H D Y) : ℝ :=
  ((P.cTrans + P.cPort) * ((1 + P.cDev) * (1 + P.cCont)) +
    (P.opTrans + P.opPort) * ((1 + P.opDev) * (1 + P.opCont)) *
      (∑ y : Fin Y, 1 / (1 + P.discountRate) ^ (y.val + 1))) /
    (∑ y : Fin Y, P.kappa y / (1 + P.discountRate) ^ (y.val + 1))

lemma lcoaCoeff_def {H D Y : ℕ} (P : StrategicParams H D Y) (k : Component) :
    lcoaCoeff P k = (P.C k * ((1 + P.cDev) * (1 + P.cCont)) +
      P.c k * ((1 + P.opDev) * (1 + P.opCont)) *
        (∑ y : Fin Y, 1 / (1 + P.discountRate) ^ (y.val + 1))) /
      (∑ y : Fin Y, P.kappa y / (1 + P.discountRate) ^ (y.val + 1)) := by
  exact (by rw [lcoaCoeff] : lcoaCoeff P k = _)

lemma lcoaConst_def {H D Y : ℕ} (P : StrategicParams H D Y) :
    lcoaConst P = ((P.cTrans + P.cPort) * ((1 + P.cDev) * (1 + P.cCont)) +
      (P.opTrans + P.opPort) * ((1 + P.opDev) * (1 + P.opCont)) *
        (∑ y : Fin Y, 1 / (1 + P.discountRate) ^ (y.val + 1))) /
      (∑ y : Fin Y, P.kappa y / (1 + P.discountRate) ^ (y.val + 1)) := by
  exact (by rw [lcoaConst] : lcoaConst P = _)

/-- Linear part of `\mathrm{LCOA}` as a function of the capacity vector `K`. -/
noncomputable def lcoaLinearPart {H D Y : ℕ} (P : StrategicParams H D Y) :
    (Component → ℝ) →ₗ[ℝ] ℝ where
  toFun K := ∑ k : Component, lcoaCoeff P k * K k
  map_add' K₁ K₂ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a K := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact affine map `K \mapsto \mathrm{LCOA}(K)` expressing `(1)` as an affine functional. -/
noncomputable def lcoaAffineMap {H D Y : ℕ} (P : StrategicParams H D Y) :
    (Component → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun K ↦ lcoaLinearPart P K + lcoaConst P) (lcoaLinearPart P) 0 (fun _ ↦ by
    simp [map_zero])

@[simp] lemma lcoaLinearPart_apply {H D Y : ℕ} (P : StrategicParams H D Y) (K : Component → ℝ) :
    lcoaLinearPart P K = ∑ k : Component, lcoaCoeff P k * K k := by
  change (lcoaLinearPart P).toFun K = _; rw [lcoaLinearPart]
@[simp] lemma lcoaAffineMap_apply {H D Y : ℕ} (P : StrategicParams H D Y) (K : Component → ℝ) :
    lcoaAffineMap P K = lcoaLinearPart P K + lcoaConst P := by
  change (lcoaAffineMap P).toFun K = _; rw [lcoaAffineMap]; rfl

/-- `LCOA` equals `lcoaAffineMap P V.K`, is independent of `(V.x, V.w)`, and reduces to
`lcoaLinearPart P V.K` when fixed transport and port costs vanish. -/
theorem lcoa_affine_in_K {H D Y : ℕ} (P : StrategicParams H D Y) :
    (∀ V : StrategicVars H D Y, lcoa P V = lcoaAffineMap P V.K) ∧
    (∀ V₁ V₂ : StrategicVars H D Y, V₁.K = V₂.K → lcoa P V₁ = lcoa P V₂) ∧
    (P.cTrans = 0 → P.cPort = 0 → P.opTrans = 0 → P.opPort = 0 →
      ∀ V : StrategicVars H D Y, lcoa P V = lcoaLinearPart P V.K) := by
  have hmain : ∀ V : StrategicVars H D Y, lcoa P V = lcoaAffineMap P V.K := by
    intro V
    rw [lcoa_def, capex_def, opex_def, lcoaAffineMap_apply, lcoaLinearPart_apply]
    simp only [lcoaCoeff, lcoaConst]
    set S_y := ∑ y : Fin Y, 1 / (1 + P.discountRate) ^ (y.val + 1)
    set D_y := ∑ y : Fin Y, P.kappa y / (1 + P.discountRate) ^ (y.val + 1)
    have hsum : (∑ y : Fin Y,
          ((∑ k : Component, P.c k * V.K k) + P.opTrans + P.opPort) *
            (1 + P.opDev) * (1 + P.opCont) / (1 + P.discountRate) ^ (y.val + 1)) =
        (((∑ k : Component, P.c k * V.K k) + P.opTrans + P.opPort) *
            ((1 + P.opDev) * (1 + P.opCont))) * S_y := by
      simp only [S_y, div_eq_mul_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    simp only [div_eq_mul_inv]
    have hterm : ∀ k : Component,
        (P.C k * V.K k * ((1 + P.cDev) * (1 + P.cCont)) * D_y⁻¹ +
          P.c k * V.K k * ((1 + P.opDev) * (1 + P.opCont)) * S_y * D_y⁻¹) =
        (P.C k * ((1 + P.cDev) * (1 + P.cCont)) +
          P.c k * ((1 + P.opDev) * (1 + P.opCont)) * S_y) * D_y⁻¹ * V.K k := fun k ↦ by ring
    calc (((∑ k, P.C k * V.K k) + P.cTrans + P.cPort) * (1 + P.cDev) * (1 + P.cCont) +
            ((∑ k, P.c k * V.K k) + P.opTrans + P.opPort) *
              ((1 + P.opDev) * (1 + P.opCont)) * S_y) * D_y⁻¹
        = (∑ k, P.C k * V.K k) * ((1 + P.cDev) * (1 + P.cCont)) * D_y⁻¹ +
          (∑ k, P.c k * V.K k) * ((1 + P.opDev) * (1 + P.opCont)) * S_y * D_y⁻¹ +
          ((P.cTrans + P.cPort) * ((1 + P.cDev) * (1 + P.cCont)) +
            (P.opTrans + P.opPort) * ((1 + P.opDev) * (1 + P.opCont)) * S_y) * D_y⁻¹ := by
          ring
      _ = (∑ k, (P.C k * V.K k * ((1 + P.cDev) * (1 + P.cCont)) * D_y⁻¹ +
            P.c k * V.K k * ((1 + P.opDev) * (1 + P.opCont)) * S_y * D_y⁻¹)) +
          ((P.cTrans + P.cPort) * ((1 + P.cDev) * (1 + P.cCont)) +
            (P.opTrans + P.opPort) * ((1 + P.opDev) * (1 + P.opCont)) * S_y) * D_y⁻¹ := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul]
      _ = _ := by
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ hterm k
  refine ⟨hmain, fun V₁ V₂ hK ↦ ?_, fun h1 h2 h3 h4 V ↦ ?_⟩
  · rw [hmain V₁, hmain V₂, hK]
  · rw [hmain V, lcoaAffineMap_apply]
    have hc : lcoaConst P = 0 := by simp [lcoaConst, h1, h2, h3, h4]
    rw [hc, add_zero]

/-! ### Perfect foresight LO `(2a)–(2z)` and MILO `(3a)–(3q)` formulations -/

/-- Shared core constraints `(2a)–(2u)`, `(2y)`, `(2z)` (using `phiEH2Comp` in `(2l)`). -/
def StrategicCoreFeasible {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) : Prop :=
  (∀ τ : Fin (H * D * Y),
    ∑ i ∈ outflowSet, V.x i τ ≤ P.vDotSolar τ * V.K .solar + P.vDotWind τ * V.K .wind) ∧
  (∀ τ : Fin (H * D * Y), τ.val = 0 → V.x .bStore τ = P.sBInit * V.K .battery) ∧
  (∀ τ : Fin (H * D * Y), τ.val = 0 → V.w .h2Store τ = P.sH2Init * V.K .h2) ∧
  (∀ (τ : Fin (H * D * Y)) (hτ : 0 < τ.val),
    V.x .bStore τ ≤ V.x .bStore (τPred τ hτ) + Real.sqrt P.etaRTE * V.x .bIn τ -
      (1 / Real.sqrt P.etaRTE) * V.x .bOut τ) ∧
  (∀ τ : Fin (H * D * Y),
    V.x .bOutE τ + V.x .bOutHB τ + V.x .bOutD τ + V.x .bOutA τ + V.x .bOutH2Comp τ ≤
      P.etaHeat * V.x .bOut τ) ∧
  (∀ (τ : Fin (H * D * Y)) (hτ : 0 < τ.val),
    V.w .h2Store τ ≤ V.w .h2Store (τPred τ hτ) + V.w .h2In τ - V.w .h2Out τ) ∧
  (∀ τ : Fin (H * D * Y),
    V.x .bStore τ ≤ P.deltaB ^ (yearOf τ).val * P.sBMax * V.K .battery) ∧
  (∀ τ : Fin (H * D * Y), V.w .h2Store τ ≤ P.sH2Max * V.K .h2) ∧
  (∀ τ : Fin (H * D * Y),
    V.x .bOut τ ≤ P.deltaB ^ (yearOf τ).val * P.lambdaB * V.K .battery) ∧
  (∀ τ : Fin (H * D * Y), V.w .h2In τ ≤ P.lambdaH2 ∧ V.w .h2Out τ ≤ P.lambdaH2) ∧
  (∀ τ : Fin (H * D * Y), V.w .hbH2 τ ≤ V.w .h2 τ + V.w .h2Out τ - V.w .h2In τ) ∧
  (∀ τ : Fin (H * D * Y),
    V.w .h2Out τ ≤ P.phiEH2Comp * (V.x .h2Comp τ + V.x .bOutH2Comp τ)) ∧
  (∀ τ : Fin (H * D * Y), V.w .h2 τ ≤ P.phiEH2 * (V.x .e τ + V.x .bOutE τ)) ∧
  (∀ τ : Fin (H * D * Y), V.w .h2 τ ≤ P.phiMH2H2O * V.w .h2o τ) ∧
  (∀ τ : Fin (H * D * Y), V.w .n2 τ ≤ P.phiEN2 * (V.x .a τ + V.x .bOutA τ)) ∧
  (∀ τ : Fin (H * D * Y), V.w .h2o τ ≤ P.phiEH2O * (V.x .d τ + V.x .bOutD τ)) ∧
  (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ P.phiENH3 * (V.x .hb τ + V.x .bOutHB τ)) ∧
  (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ P.phiMNH3N2 * V.w .n2 τ) ∧
  (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ P.phiMNH3H2 * V.w .hbH2 τ) ∧
  (∀ τ : Fin (H * D * Y),
    V.x .e τ + V.x .bOutE τ ≤ P.deltaE ^ (yearOf τ).val * V.K .electrolyzer) ∧
  (∀ τ : Fin (H * D * Y), V.w .h2o τ ≤ V.K .desalination / hoursPerYear H D) ∧
  (∀ y : Fin Y, P.kappa y ≤ ∑ t : Fin (H * D), V.w .nh3 (globalTime t y)) ∧
  ((∀ k, 0 ≤ V.K k) ∧ (∀ i τ, 0 ≤ V.x i τ) ∧ (∀ j τ, 0 ≤ V.w j τ))

lemma StrategicCoreFeasible_def {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) :
    StrategicCoreFeasible P V ↔
      (∀ τ : Fin (H * D * Y),
        ∑ i ∈ outflowSet, V.x i τ ≤ P.vDotSolar τ * V.K .solar + P.vDotWind τ * V.K .wind) ∧
      (∀ τ : Fin (H * D * Y), τ.val = 0 → V.x .bStore τ = P.sBInit * V.K .battery) ∧
      (∀ τ : Fin (H * D * Y), τ.val = 0 → V.w .h2Store τ = P.sH2Init * V.K .h2) ∧
      (∀ (τ : Fin (H * D * Y)) (hτ : 0 < τ.val),
        V.x .bStore τ ≤ V.x .bStore (τPred τ hτ) + Real.sqrt P.etaRTE * V.x .bIn τ -
          (1 / Real.sqrt P.etaRTE) * V.x .bOut τ) ∧
      (∀ τ : Fin (H * D * Y),
        V.x .bOutE τ + V.x .bOutHB τ + V.x .bOutD τ + V.x .bOutA τ + V.x .bOutH2Comp τ ≤
          P.etaHeat * V.x .bOut τ) ∧
      (∀ (τ : Fin (H * D * Y)) (hτ : 0 < τ.val),
        V.w .h2Store τ ≤ V.w .h2Store (τPred τ hτ) + V.w .h2In τ - V.w .h2Out τ) ∧
      (∀ τ : Fin (H * D * Y),
        V.x .bStore τ ≤ P.deltaB ^ (yearOf τ).val * P.sBMax * V.K .battery) ∧
      (∀ τ : Fin (H * D * Y), V.w .h2Store τ ≤ P.sH2Max * V.K .h2) ∧
      (∀ τ : Fin (H * D * Y),
        V.x .bOut τ ≤ P.deltaB ^ (yearOf τ).val * P.lambdaB * V.K .battery) ∧
      (∀ τ : Fin (H * D * Y), V.w .h2In τ ≤ P.lambdaH2 ∧ V.w .h2Out τ ≤ P.lambdaH2) ∧
      (∀ τ : Fin (H * D * Y), V.w .hbH2 τ ≤ V.w .h2 τ + V.w .h2Out τ - V.w .h2In τ) ∧
      (∀ τ : Fin (H * D * Y),
        V.w .h2Out τ ≤ P.phiEH2Comp * (V.x .h2Comp τ + V.x .bOutH2Comp τ)) ∧
      (∀ τ : Fin (H * D * Y), V.w .h2 τ ≤ P.phiEH2 * (V.x .e τ + V.x .bOutE τ)) ∧
      (∀ τ : Fin (H * D * Y), V.w .h2 τ ≤ P.phiMH2H2O * V.w .h2o τ) ∧
      (∀ τ : Fin (H * D * Y), V.w .n2 τ ≤ P.phiEN2 * (V.x .a τ + V.x .bOutA τ)) ∧
      (∀ τ : Fin (H * D * Y), V.w .h2o τ ≤ P.phiEH2O * (V.x .d τ + V.x .bOutD τ)) ∧
      (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ P.phiENH3 * (V.x .hb τ + V.x .bOutHB τ)) ∧
      (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ P.phiMNH3N2 * V.w .n2 τ) ∧
      (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ P.phiMNH3H2 * V.w .hbH2 τ) ∧
      (∀ τ : Fin (H * D * Y),
        V.x .e τ + V.x .bOutE τ ≤ P.deltaE ^ (yearOf τ).val * V.K .electrolyzer) ∧
      (∀ τ : Fin (H * D * Y), V.w .h2o τ ≤ V.K .desalination / hoursPerYear H D) ∧
      (∀ y : Fin Y, P.kappa y ≤ ∑ t : Fin (H * D), V.w .nh3 (globalTime t y)) ∧
      ((∀ k, 0 ≤ V.K k) ∧ (∀ i τ, 0 ≤ V.x i τ) ∧ (∀ j τ, 0 ≤ V.w j τ)) :=
  (Iff.rfl : StrategicCoreFeasible P V ↔ _)

/-- Perfect-foresight LO feasibility encoding `(2a)–(2z)`. -/
def StrategicLOFeasible {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) : Prop :=
  StrategicCoreFeasible P V ∧
  (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ V.K .hb / hoursPerYear H D) ∧
  (∀ τ : Fin (H * D * Y), P.lambdaHBMin * V.K .hb / hoursPerYear H D ≤ V.w .nh3 τ) ∧
  (∀ τ : Fin (H * D * Y),
    P.lambdaHBMin * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb ≤
      V.x .hb τ + V.x .bOutHB τ)

lemma StrategicLOFeasible_def {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) :
    StrategicLOFeasible P V ↔ StrategicCoreFeasible P V ∧
      (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ V.K .hb / hoursPerYear H D) ∧
      (∀ τ : Fin (H * D * Y), P.lambdaHBMin * V.K .hb / hoursPerYear H D ≤ V.w .nh3 τ) ∧
      (∀ τ : Fin (H * D * Y),
        P.lambdaHBMin * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb ≤
          V.x .hb τ + V.x .bOutHB τ) := (Iff.rfl : StrategicLOFeasible P V ↔ _)

lemma StrategicCoreFeasible.nonneg_K {H D Y : ℕ} {P : StrategicParams H D Y}
    {V : StrategicVars H D Y} (h : StrategicCoreFeasible P V) (k : Component) : 0 ≤ V.K k :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
lemma StrategicCoreFeasible.nonneg_w {H D Y : ℕ} {P : StrategicParams H D Y}
    {V : StrategicVars H D Y} (h : StrategicCoreFeasible P V) (j : MassFlow)
    (τ : Fin (H * D * Y)) : 0 ≤ V.w j τ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j τ
lemma StrategicLOFeasible.core {H D Y : ℕ} {P : StrategicParams H D Y}
    {V : StrategicVars H D Y} (h : StrategicLOFeasible P V) : StrategicCoreFeasible P V := h.1

/-- Zero-boundary temporal extension (`0` for `τ < 0`), matching `p^{0,y}=0`, `s^{τ,y}=r^{τ,y}=0`.
-/
def extMode {H D Y : ℕ} (f : Fin (H * D) → Fin Y → ℝ) (τ : ℤ) (y : Fin Y) : ℝ :=
  if h : 0 ≤ τ ∧ τ < (H * D : ℤ) then f ⟨τ.toNat, by omega⟩ y else 0

lemma extMode_of_neg {H D Y : ℕ} (f : Fin (H * D) → Fin Y → ℝ)
    {τ : ℤ} (hτ : τ < 0) (y : Fin Y) : extMode f τ y = 0 := by simp [extMode, not_le.mpr hτ]

lemma extMode_of_mem {H D Y : ℕ} (f : Fin (H * D) → Fin Y → ℝ)
    {τ : ℤ} (h0 : 0 ≤ τ) (h1 : τ < (H * D : ℤ)) (y : Fin Y) :
    extMode f τ y = f ⟨τ.toNat, by omega⟩ y := by simp [extMode, h0, h1]

@[simp] lemma extMode_zero {H D Y : ℕ} (τ : ℤ) (y : Fin Y) :
    extMode (fun (_ : Fin (H * D)) (_ : Fin Y) ↦ (0 : ℝ)) τ y = 0 := by
  by_cases h : 0 ≤ τ ∧ τ < (H * D : ℤ) <;> simp [extMode, h]

/-- Continuous mode consistency and transition constraints `(3a)–(3d)` and `(3j)–(3p)`. -/
def HBModeContinuousFeasible {H D Y : ℕ}
    (P : StrategicParams H D Y) (M : HBModeVars H D Y) : Prop :=
  (∀ t y, M.o t y + M.p t y ≤ 1) ∧ (∀ t y, M.o t y ≤ M.q t y) ∧
  (∀ t y, M.p t y ≤ M.q t y) ∧ (∀ t y, M.q t y ≤ M.o t y + M.p t y) ∧
  (∀ t y, M.s t y + M.r t y ≤ 1) ∧ (∀ t y, M.s t y ≤ 1 - M.p t y) ∧
  (∀ t y, M.r t y ≤ M.p t y) ∧
  (∀ (t : Fin (H * D)) (y : Fin Y),
    ∑ l ∈ Finset.range P.lDelay,
      (extMode M.s ((t.val : ℤ) - l) y + extMode M.r ((t.val : ℤ) - l) y) ≤ 1) ∧
  (∀ (t : Fin (H * D)) (y : Fin Y),
    M.p t y = extMode M.p ((t.val : ℤ) - 1) y +
      extMode M.s ((t.val : ℤ) - P.lDelay) y - extMode M.r ((t.val : ℤ) - P.lDelay) y) ∧
  (∀ t y, H * D - P.lDelay < t.val + 1 → M.s t y = 0 ∧ M.r t y = 0) ∧
  (∀ y : Fin Y, ∑ t : Fin (H * D), M.s t y ≤ (P.nShutdowns : ℝ))

lemma HBModeContinuousFeasible_def {H D Y : ℕ}
    (P : StrategicParams H D Y) (M : HBModeVars H D Y) :
    HBModeContinuousFeasible P M ↔
      (∀ t y, M.o t y + M.p t y ≤ 1) ∧ (∀ t y, M.o t y ≤ M.q t y) ∧
      (∀ t y, M.p t y ≤ M.q t y) ∧ (∀ t y, M.q t y ≤ M.o t y + M.p t y) ∧
      (∀ t y, M.s t y + M.r t y ≤ 1) ∧ (∀ t y, M.s t y ≤ 1 - M.p t y) ∧
      (∀ t y, M.r t y ≤ M.p t y) ∧
      (∀ (t : Fin (H * D)) (y : Fin Y),
        ∑ l ∈ Finset.range P.lDelay,
          (extMode M.s ((t.val : ℤ) - l) y + extMode M.r ((t.val : ℤ) - l) y) ≤ 1) ∧
      (∀ (t : Fin (H * D)) (y : Fin Y),
        M.p t y = extMode M.p ((t.val : ℤ) - 1) y +
          extMode M.s ((t.val : ℤ) - P.lDelay) y - extMode M.r ((t.val : ℤ) - P.lDelay) y) ∧
      (∀ t y, H * D - P.lDelay < t.val + 1 → M.s t y = 0 ∧ M.r t y = 0) ∧
      (∀ y : Fin Y, ∑ t : Fin (H * D), M.s t y ≤ (P.nShutdowns : ℝ)) :=
  (Iff.rfl : HBModeContinuousFeasible P M ↔ _)

/-- Binary integrality `(3q)` and indicator constraints `(3e)–(3i)`. -/
def HBModeBinary {H D Y : ℕ} (M : HBModeVars H D Y) : Prop :=
  ∀ t y, (M.o t y = 0 ∨ M.o t y = 1) ∧ (M.p t y = 0 ∨ M.p t y = 1) ∧
    (M.q t y = 0 ∨ M.q t y = 1) ∧ (M.r t y = 0 ∨ M.r t y = 1) ∧ (M.s t y = 0 ∨ M.s t y = 1)

lemma HBModeBinary_def {H D Y : ℕ} (M : HBModeVars H D Y) :
    HBModeBinary M ↔
      ∀ t y, (M.o t y = 0 ∨ M.o t y = 1) ∧ (M.p t y = 0 ∨ M.p t y = 1) ∧
        (M.q t y = 0 ∨ M.q t y = 1) ∧ (M.r t y = 0 ∨ M.r t y = 1) ∧
        (M.s t y = 0 ∨ M.s t y = 1) :=
  (Iff.rfl : HBModeBinary M ↔ _)

/-- Indicator constraints `(3e)–(3i)` governing normal, hot-idle, and shutdown HB modes. -/
def HBModeIndicatorFeasible {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) (M : HBModeVars H D Y) : Prop :=
  (∀ t y, M.q t y = 0 → P.lambdaHBMin * V.K .hb / hoursPerYear H D ≤ V.w .nh3 (globalTime t y) ∧
    V.w .nh3 (globalTime t y) ≤ V.K .hb / hoursPerYear H D) ∧
  (∀ t y, M.q t y = 0 →
    P.lambdaHBMin * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb ≤
      V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y)) ∧
  (∀ t y, M.o t y = 1 → V.w .nh3 (globalTime t y) = 0) ∧
  (∀ t y, M.o t y = 1 →
    P.lambdaHBIdle * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb ≤
      V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y)) ∧
  (∀ t y, M.p t y = 1 →
    V.w .nh3 (globalTime t y) = 0 ∧ V.x .hb (globalTime t y) = 0 ∧ V.x .bOutHB (globalTime t y) = 0)

lemma HBModeIndicatorFeasible_def {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) (M : HBModeVars H D Y) :
    HBModeIndicatorFeasible P V M ↔
      (∀ t y, M.q t y = 0 →
        P.lambdaHBMin * V.K .hb / hoursPerYear H D ≤ V.w .nh3 (globalTime t y) ∧
        V.w .nh3 (globalTime t y) ≤ V.K .hb / hoursPerYear H D) ∧
      (∀ t y, M.q t y = 0 →
        P.lambdaHBMin * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb ≤
          V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y)) ∧
      (∀ t y, M.o t y = 1 → V.w .nh3 (globalTime t y) = 0) ∧
      (∀ t y, M.o t y = 1 →
        P.lambdaHBIdle * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb ≤
          V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y)) ∧
      (∀ t y, M.p t y = 1 →
        V.w .nh3 (globalTime t y) = 0 ∧ V.x .hb (globalTime t y) = 0 ∧
        V.x .bOutHB (globalTime t y) = 0) :=
  (Iff.rfl : HBModeIndicatorFeasible P V M ↔ _)

/-- MILO feasibility encoding `(3a)–(3q)` plus `(2a)–(2u)`, `(2y)`, `(2z)`. -/
def StrategicMILOFeasible {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) (M : HBModeVars H D Y) : Prop :=
  StrategicCoreFeasible P V ∧ HBModeContinuousFeasible P M ∧
  HBModeBinary M ∧ HBModeIndicatorFeasible P V M

lemma StrategicMILOFeasible_def {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) (M : HBModeVars H D Y) :
    StrategicMILOFeasible P V M ↔ StrategicCoreFeasible P V ∧ HBModeContinuousFeasible P M ∧
      HBModeBinary M ∧ HBModeIndicatorFeasible P V M :=
  (Iff.rfl : StrategicMILOFeasible P V M ↔ _)

lemma StrategicMILOFeasible.core {H D Y : ℕ} {P : StrategicParams H D Y}
    {V : StrategicVars H D Y} {M : HBModeVars H D Y}
    (h : StrategicMILOFeasible P V M) : StrategicCoreFeasible P V := h.1
lemma StrategicMILOFeasible.continuousModes {H D Y : ℕ} {P : StrategicParams H D Y}
    {V : StrategicVars H D Y} {M : HBModeVars H D Y}
    (h : StrategicMILOFeasible P V M) : HBModeContinuousFeasible P M := h.2.1
lemma StrategicMILOFeasible.binary {H D Y : ℕ} {P : StrategicParams H D Y}
    {V : StrategicVars H D Y} {M : HBModeVars H D Y}
    (h : StrategicMILOFeasible P V M) : HBModeBinary M := h.2.2.1
lemma StrategicMILOFeasible.indicators {H D Y : ℕ} {P : StrategicParams H D Y}
    {V : StrategicVars H D Y} {M : HBModeVars H D Y}
    (h : StrategicMILOFeasible P V M) : HBModeIndicatorFeasible P V M := h.2.2.2

/-- Every MILO feasible solution also satisfies the hourly HB ammonia capacity cap `(2v)`. -/
theorem StrategicMILOFeasible.nh3_cap {H D Y : ℕ}
    {P : StrategicParams H D Y} {V : StrategicVars H D Y} {M : HBModeVars H D Y}
    (h : StrategicMILOFeasible P V M) :
    ∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ V.K .hb / hoursPerYear H D := by
  intro τ; rw [← globalTime_intraHourOf_yearOf τ]
  set t := intraHourOf τ; set y := yearOf τ
  have hK : 0 ≤ V.K .hb / hoursPerYear H D :=
    div_nonneg (h.core.nonneg_K .hb) (by rw [hoursPerYear_def]; positivity)
  rcases h.binary t y with ⟨ho, hp, hq, _, _⟩
  rcases hq with hq0 | hq1
  · exact (h.indicators.1 t y hq0).2
  · have hsum : (1 : ℝ) ≤ M.o t y + M.p t y := hq1 ▸ h.continuousModes.2.2.2.1 t y
    rcases ho with ho0 | ho1
    · rcases hp with hp0 | hp1
      · linarith
      · rw [(h.indicators.2.2.2.2 t y hp1).1]; exact hK
    · rw [h.indicators.2.2.1 t y ho1]; exact hK

/-! ### Warm start, bilinear cuts `(2v')–(2x')`, and LP-relaxation tightening -/

/-- All-zero HB operating mode assignment (`o = p = q = r = s = 0`). -/
def zeroModeVars (H D Y : ℕ) : HBModeVars H D Y where
  o _ _ := 0; p _ _ := 0; q _ _ := 0; r _ _ := 0; s _ _ := 0

@[simp] lemma zeroModeVars_o {H D Y : ℕ} (t : Fin (H * D)) (y : Fin Y) :
    (zeroModeVars H D Y).o t y = 0 := (rfl)
@[simp] lemma zeroModeVars_p {H D Y : ℕ} (t : Fin (H * D)) (y : Fin Y) :
    (zeroModeVars H D Y).p t y = 0 := (rfl)
@[simp] lemma zeroModeVars_q {H D Y : ℕ} (t : Fin (H * D)) (y : Fin Y) :
    (zeroModeVars H D Y).q t y = 0 := (rfl)
@[simp] lemma zeroModeVars_r {H D Y : ℕ} (t : Fin (H * D)) (y : Fin Y) :
    (zeroModeVars H D Y).r t y = 0 := (rfl)
@[simp] lemma zeroModeVars_s {H D Y : ℕ} (t : Fin (H * D)) (y : Fin Y) :
    (zeroModeVars H D Y).s t y = 0 := (rfl)

private lemma hbModeContinuous_zeroModeVars {H D Y : ℕ} (P : StrategicParams H D Y) :
    HBModeContinuousFeasible P (zeroModeVars H D Y) := by
  refine ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by simp [zeroModeVars],
    fun _ _ ↦ by simp [zeroModeVars], fun _ _ _ ↦ ⟨rfl, rfl⟩,
    fun _ ↦ by simp [zeroModeVars]⟩

/-- Fixing all mode variables to `0` recovers `StrategicLOFeasible` from `StrategicMILOFeasible`. -/
theorem milo_zeroModeVars_iff_lo {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) :
    StrategicMILOFeasible P V (zeroModeVars H D Y) ↔ StrategicLOFeasible P V := by
  constructor
  · intro h
    refine ⟨h.core, fun τ ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
    · rw [← globalTime_intraHourOf_yearOf τ]; exact (h.indicators.1 _ _ rfl).2
    · rw [← globalTime_intraHourOf_yearOf τ]; exact (h.indicators.1 _ _ rfl).1
    · rw [← globalTime_intraHourOf_yearOf τ]; exact h.indicators.2.1 _ _ rfl
  · intro h
    refine ⟨h.core, hbModeContinuous_zeroModeVars P, fun _ _ ↦ by simp,
      fun t y _ ↦ ⟨h.2.2.1 (globalTime t y), h.2.1 (globalTime t y)⟩,
      fun t y _ ↦ h.2.2.2 (globalTime t y), fun _ _ h1 ↦ ?_, fun _ _ h1 ↦ ?_,
      fun _ _ h1 ↦ ?_⟩ <;> simp at h1

/-- Warm-start theorem: every LO feasible point is MILO feasible with `zeroModeVars`. -/
theorem warmStart_feasible_milo_of_lo {H D Y : ℕ}
    {P : StrategicParams H D Y} {V : StrategicVars H D Y} (h : StrategicLOFeasible P V) :
    StrategicMILOFeasible P V (zeroModeVars H D Y) :=
  (milo_zeroModeVars_iff_lo P V).mpr h

/-- Bilinear strengthening cuts `(2v')–(2x')` corresponding to `(2v)–(2x)`. -/
def BilinearCutsFeasible {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) (M : HBModeVars H D Y) : Prop :=
  (∀ t y, V.w .nh3 (globalTime t y) ≤ (1 - M.q t y) * (V.K .hb / hoursPerYear H D)) ∧
  (∀ t y, (1 - M.q t y) * (P.lambdaHBMin * V.K .hb / hoursPerYear H D) ≤
    V.w .nh3 (globalTime t y)) ∧
  (∀ t y,
    (P.lambdaHBMin * (1 - M.p t y) + (P.lambdaHBIdle - P.lambdaHBMin) * M.o t y) *
        V.K .hb / (hoursPerYear H D * P.phiENH3) +
      (1 - M.p t y) * (P.lambdaHBE * V.K .hb) ≤
    V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y))

lemma BilinearCutsFeasible_def {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) (M : HBModeVars H D Y) :
    BilinearCutsFeasible P V M ↔
      (∀ t y, V.w .nh3 (globalTime t y) ≤ (1 - M.q t y) * (V.K .hb / hoursPerYear H D)) ∧
      (∀ t y, (1 - M.q t y) * (P.lambdaHBMin * V.K .hb / hoursPerYear H D) ≤
        V.w .nh3 (globalTime t y)) ∧
      (∀ t y,
        (P.lambdaHBMin * (1 - M.p t y) + (P.lambdaHBIdle - P.lambdaHBMin) * M.o t y) *
            V.K .hb / (hoursPerYear H D * P.phiENH3) +
          (1 - M.p t y) * (P.lambdaHBE * V.K .hb) ≤
        V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y)) :=
  (Iff.rfl : BilinearCutsFeasible P V M ↔ _)

/-- Every `StrategicMILOFeasible` solution satisfies the bilinear cuts `(2v')–(2x')`. -/
theorem bilinearCuts_of_milo {H D Y : ℕ}
    {P : StrategicParams H D Y} {V : StrategicVars H D Y} {M : HBModeVars H D Y}
    (h : StrategicMILOFeasible P V M) : BilinearCutsFeasible P V M := by
  refine ⟨fun t y ↦ ?_, fun t y ↦ ?_, fun t y ↦ ?_⟩
  all_goals
    have hsum1 := h.continuousModes.1 t y
    have hqop := h.continuousModes.2.2.2.1 t y
    rcases h.binary t y with ⟨ho, hp, hq, _, _⟩
  · rcases hq with hq0 | hq1
    · rw [hq0, sub_zero, one_mul]; exact (h.indicators.1 t y hq0).2
    · rw [hq1, sub_self, zero_mul]
      rcases ho with ho0 | ho1
      · rcases hp with hp0 | hp1
        · linarith
        · rw [(h.indicators.2.2.2.2 t y hp1).1]
      · rw [h.indicators.2.2.1 t y ho1]
  · rcases hq with hq0 | hq1
    · rw [hq0, sub_zero, one_mul]; exact (h.indicators.1 t y hq0).1
    · rw [hq1, sub_self, zero_mul]; exact h.core.nonneg_w .nh3 (globalTime t y)
  · rcases hp with hp0 | hp1
    · rcases ho with ho0 | ho1
      · have hq0 : M.q t y = 0 := by
          linarith [h.continuousModes.2.1 t y, h.continuousModes.2.2.1 t y]
        have hf := h.indicators.2.1 t y hq0; rw [hp0, ho0]
        calc (P.lambdaHBMin * (1 - 0) + (P.lambdaHBIdle - P.lambdaHBMin) * 0) *
              V.K .hb / (hoursPerYear H D * P.phiENH3) + (1 - 0) * (P.lambdaHBE * V.K .hb)
            = P.lambdaHBMin * V.K .hb / (hoursPerYear H D * P.phiENH3) +
                P.lambdaHBE * V.K .hb := by ring
          _ ≤ V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y) := hf
      · have hf := h.indicators.2.2.2.1 t y ho1; rw [hp0, ho1]
        calc (P.lambdaHBMin * (1 - 0) + (P.lambdaHBIdle - P.lambdaHBMin) * 1) *
              V.K .hb / (hoursPerYear H D * P.phiENH3) + (1 - 0) * (P.lambdaHBE * V.K .hb)
            = P.lambdaHBIdle * V.K .hb / (hoursPerYear H D * P.phiENH3) +
                P.lambdaHBE * V.K .hb := by ring
          _ ≤ V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y) := hf
    · have ho0 : M.o t y = 0 := by rcases ho with h0 | h1 <;> linarith
      have hs := h.indicators.2.2.2.2 t y hp1
      rw [hp1, ho0, hs.2.1, hs.2.2]; norm_num

/-- Under `(3a)–(3d)`, nonnegativity `(2z)` / `0 ≤ o, p`, and bilinear cuts `(2v')–(2x')`,
the MILO indicator constraints `(3e)–(3h)` and capacity bound `(2v)` hold. -/
theorem miloIndicators_and_cap_of_bilinearCuts {H D Y : ℕ}
    {P : StrategicParams H D Y} {V : StrategicVars H D Y} {M : HBModeVars H D Y}
    (hK : 0 ≤ V.K .hb) (hw : ∀ τ, 0 ≤ V.w .nh3 τ)
    (ho : ∀ t y, 0 ≤ M.o t y) (hp : ∀ t y, 0 ≤ M.p t y)
    (h3a : ∀ t y, M.o t y + M.p t y ≤ 1) (h3b : ∀ t y, M.o t y ≤ M.q t y)
    (h3c : ∀ t y, M.p t y ≤ M.q t y) (h3d : ∀ t y, M.q t y ≤ M.o t y + M.p t y)
    (hcuts : BilinearCutsFeasible P V M) :
    (∀ t y, M.q t y = 0 →
      P.lambdaHBMin * V.K .hb / hoursPerYear H D ≤ V.w .nh3 (globalTime t y) ∧
      V.w .nh3 (globalTime t y) ≤ V.K .hb / hoursPerYear H D) ∧
    (∀ t y, M.q t y = 0 →
      P.lambdaHBMin * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb ≤
        V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y)) ∧
    (∀ t y, M.o t y = 1 → V.w .nh3 (globalTime t y) = 0) ∧
    (∀ t y, M.o t y = 1 →
      P.lambdaHBIdle * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb ≤
        V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y)) ∧
    (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ V.K .hb / hoursPerYear H D) := by
  refine ⟨fun t y hq0 ↦ ?_, fun t y hq0 ↦ ?_, fun t y ho1 ↦ ?_, fun t y ho1 ↦ ?_, fun τ ↦ ?_⟩
  · have h2v' := hcuts.1 t y; have h2w' := hcuts.2.1 t y
    rw [hq0, sub_zero, one_mul] at h2v' h2w'; exact ⟨h2w', h2v'⟩
  · have ho0 : M.o t y = 0 := le_antisymm (hq0 ▸ h3b t y) (ho t y)
    have hp0 : M.p t y = 0 := le_antisymm (hq0 ▸ h3c t y) (hp t y)
    have h2x' := hcuts.2.2 t y; rw [ho0, hp0] at h2x'
    calc P.lambdaHBMin * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb
        = (P.lambdaHBMin * (1 - 0) + (P.lambdaHBIdle - P.lambdaHBMin) * 0) *
            V.K .hb / (hoursPerYear H D * P.phiENH3) + (1 - 0) * (P.lambdaHBE * V.K .hb) := by
          ring
      _ ≤ V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y) := h2x'
  · have hp0 : M.p t y = 0 := le_antisymm (by linarith [h3a t y]) (hp t y)
    have hq1 : M.q t y = 1 := le_antisymm (by linarith [h3d t y]) (by linarith [h3b t y])
    have h2v' := hcuts.1 t y; rw [hq1, sub_self, zero_mul] at h2v'
    exact le_antisymm h2v' (hw (globalTime t y))
  · have hp0 : M.p t y = 0 := le_antisymm (by linarith [h3a t y]) (hp t y)
    have h2x' := hcuts.2.2 t y; rw [ho1, hp0] at h2x'
    calc P.lambdaHBIdle * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb
        = (P.lambdaHBMin * (1 - 0) + (P.lambdaHBIdle - P.lambdaHBMin) * 1) *
            V.K .hb / (hoursPerYear H D * P.phiENH3) + (1 - 0) * (P.lambdaHBE * V.K .hb) := by
          ring
      _ ≤ V.x .hb (globalTime t y) + V.x .bOutHB (globalTime t y) := h2x'
  · rw [← globalTime_intraHourOf_yearOf τ]
    have hq0 : 0 ≤ M.q (intraHourOf τ) (yearOf τ) := le_trans (ho _ _) (h3b _ _)
    have hK' : 0 ≤ V.K .hb / hoursPerYear H D :=
      div_nonneg hK (by rw [hoursPerYear_def]; positivity)
    calc V.w .nh3 (globalTime (intraHourOf τ) (yearOf τ))
        ≤ (1 - M.q (intraHourOf τ) (yearOf τ)) * (V.K .hb / hoursPerYear H D) :=
          hcuts.1 (intraHourOf τ) (yearOf τ)
      _ ≤ 1 * (V.K .hb / hoursPerYear H D) := mul_le_mul_of_nonneg_right (by linarith) hK'
      _ = V.K .hb / hoursPerYear H D := one_mul _

/-- Full equivalence converse: core constraints, `(3a)–(3d),(3j)–(3q)`, `(3i)`, and
`BilinearCutsFeasible` imply `StrategicMILOFeasible`. -/
theorem milo_of_bilinearCuts {H D Y : ℕ}
    {P : StrategicParams H D Y} {V : StrategicVars H D Y} {M : HBModeVars H D Y}
    (hcore : StrategicCoreFeasible P V)
    (hcont : HBModeContinuousFeasible P M) (hbin : HBModeBinary M)
    (h3i : ∀ t y, M.p t y = 1 →
      V.w .nh3 (globalTime t y) = 0 ∧ V.x .hb (globalTime t y) = 0 ∧
        V.x .bOutHB (globalTime t y) = 0)
    (hcuts : BilinearCutsFeasible P V M) :
    StrategicMILOFeasible P V M := by
  have ho : ∀ t y, 0 ≤ M.o t y := fun t y ↦ by rcases (hbin t y).1 with h | h <;> linarith
  have hp : ∀ t y, 0 ≤ M.p t y := fun t y ↦ by rcases (hbin t y).2.1 with h | h <;> linarith
  have hind := miloIndicators_and_cap_of_bilinearCuts (hcore.nonneg_K .hb)
    (fun τ ↦ hcore.nonneg_w .nh3 τ) ho hp hcont.1 hcont.2.1 hcont.2.2.1 hcont.2.2.2.1 hcuts
  exact ⟨hcore, hcont, hbin, hind.1, hind.2.1, hind.2.2.1, hind.2.2.2.1, h3i⟩

/-- Continuous `[0, 1]` LP relaxation of the MILO model. -/
def StrategicLPRelaxedFeasible {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) (M : HBModeVars H D Y) : Prop :=
  StrategicCoreFeasible P V ∧
  (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ V.K .hb / hoursPerYear H D) ∧
  HBModeContinuousFeasible P M ∧
  (∀ t y, M.o t y ∈ Set.Icc 0 1 ∧ M.p t y ∈ Set.Icc 0 1 ∧ M.q t y ∈ Set.Icc 0 1 ∧
    M.r t y ∈ Set.Icc 0 1 ∧ M.s t y ∈ Set.Icc 0 1)

lemma StrategicLPRelaxedFeasible_def {H D Y : ℕ}
    (P : StrategicParams H D Y) (V : StrategicVars H D Y) (M : HBModeVars H D Y) :
    StrategicLPRelaxedFeasible P V M ↔ StrategicCoreFeasible P V ∧
      (∀ τ : Fin (H * D * Y), V.w .nh3 τ ≤ V.K .hb / hoursPerYear H D) ∧
      HBModeContinuousFeasible P M ∧
      (∀ t y, M.o t y ∈ Set.Icc 0 1 ∧ M.p t y ∈ Set.Icc 0 1 ∧ M.q t y ∈ Set.Icc 0 1 ∧
        M.r t y ∈ Set.Icc 0 1 ∧ M.s t y ∈ Set.Icc 0 1) :=
  (Iff.rfl : StrategicLPRelaxedFeasible P V M ↔ _)

private lemma mem_Icc_of_zero_or_one {x : ℝ} (h : x = 0 ∨ x = 1) : x ∈ Set.Icc 0 1 := by
  rcases h with rfl | rfl <;> norm_num

/-! ### Shutdown-state binary invariant -/

private lemma extMode_sub_nat {H D Y : ℕ} (f : Fin (H * D) → Fin Y → ℝ)
    {k m : ℕ} (hk : k < H * D) (hm : m ≤ k) (y : Fin Y) :
    extMode f ((k : ℤ) - (m : ℤ)) y = f ⟨k - m, by omega⟩ y := by
  rw [extMode_of_mem f (by omega) (by omega)]
  exact congrArg (fun x ↦ f x y) (Fin.ext (by change ((k : ℤ) - (m : ℤ)).toNat = k - m; omega))

private lemma extMode_sub_one {H D Y : ℕ} (f : Fin (H * D) → Fin Y → ℝ)
    {k : ℕ} (hk : k < H * D) (h1 : 1 ≤ k) (y : Fin Y) :
    extMode f ((k : ℤ) - 1) y = f ⟨k - 1, by omega⟩ y :=
  extMode_sub_nat f hk h1 y

private lemma extMode_sub_zero {H D Y : ℕ} (f : Fin (H * D) → Fin Y → ℝ)
    {k : ℕ} (hk : k < H * D) (y : Fin Y) :
    extMode f ((k : ℤ) - (0 : ℕ)) y = f ⟨k, hk⟩ y := by
  simpa using extMode_sub_nat f hk (Nat.zero_le k) y

private lemma sum_range_eq_zero_of_le_one {n : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hsum : ∑ i ∈ Finset.range n, (f i + g i) ≤ 1)
    {k : ℕ} (hk : k < n) (heq : f k = 1 ∨ g k = 1) :
    ∀ l ∈ Finset.range n, l ≠ k → f l = 0 ∧ g l = 0 := by
  intro l hl hlk
  have hle : (f k + g k) + (f l + g l) ≤ ∑ i ∈ Finset.range n, (f i + g i) := by
    have hsub : ({k, l} : Finset ℕ) ⊆ Finset.range n := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr hk
      · rw [Finset.mem_singleton.mp hx]; exact hl
    calc (f k + g k) + (f l + g l)
        = ∑ i ∈ ({k, l} : Finset ℕ), (f i + g i) := by rw [Finset.sum_pair hlk.symm]
      _ ≤ ∑ i ∈ Finset.range n, (f i + g i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ add_nonneg (hf i) (hg i))
  have h1 : 1 ≤ f k + g k := by rcases heq with h | h <;> [linarith [hg k]; linarith [hf k]]
  exact ⟨le_antisymm (by linarith [hg l]) (hf l), le_antisymm (by linarith [hf l]) (hg l)⟩

/-- Induction on intra-year time `t`: `(3k)–(3n)` + `s, r ∈ {0, 1}` + `1 ≤ L` forces `p ∈ {0, 1}`.
-/
theorem shutdown_state_binary_of_transitions {H D Y : ℕ}
    (P : StrategicParams H D Y) (M : HBModeVars H D Y) (hL : 1 ≤ P.lDelay)
    (hs : ∀ t y, M.s t y = 0 ∨ M.s t y = 1) (hr : ∀ t y, M.r t y = 0 ∨ M.r t y = 1)
    (h3k : ∀ t y, M.s t y ≤ 1 - M.p t y) (h3l : ∀ t y, M.r t y ≤ M.p t y)
    (h3m : ∀ (t : Fin (H * D)) (y : Fin Y),
      ∑ l ∈ Finset.range P.lDelay,
        (extMode M.s ((t.val : ℤ) - l) y + extMode M.r ((t.val : ℤ) - l) y) ≤ 1)
    (h3n : ∀ (t : Fin (H * D)) (y : Fin Y),
      M.p t y = extMode M.p ((t.val : ℤ) - 1) y +
        extMode M.s ((t.val : ℤ) - P.lDelay) y - extMode M.r ((t.val : ℤ) - P.lDelay) y) :
    ∀ t y, M.p t y = 0 ∨ M.p t y = 1 := by
  have hnn : ∀ (g : Fin (H * D) → Fin Y → ℝ),
      (∀ t y, g t y = 0 ∨ g t y = 1) → ∀ τ y, 0 ≤ extMode g τ y := by
    intro g hg τ y
    by_cases h : 0 ≤ τ ∧ τ < (H * D : ℤ)
    · rw [extMode_of_mem g h.1 h.2]; rcases hg ⟨τ.toNat, by omega⟩ y with h0 | h1 <;> linarith
    · simp [extMode, h]
  have hs_nn := hnn M.s hs; have hr_nn := hnn M.r hr
  intro t y
  suffices h : ∀ (k : ℕ) (hk : k < H * D), M.p ⟨k, hk⟩ y = 0 ∨ M.p ⟨k, hk⟩ y = 1 from
    h t.val t.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hkL : k < P.lDelay
    · have hrec := h3n ⟨k, hk⟩ y; dsimp only at hrec
      rw [extMode_of_neg M.s (by omega) y, extMode_of_neg M.r (by omega) y] at hrec
      by_cases hk0 : k = 0
      · rw [extMode_of_neg M.p (by omega) y] at hrec; left; linarith
      · have hkm1_lt : k - 1 < H * D := by omega
        rw [extMode_sub_one M.p hk (by omega : 1 ≤ k) y] at hrec
        rcases ih (k - 1) (by omega) hkm1_lt with h0 | h1 <;> [left; right] <;> linarith
    · have hk_ge_L : P.lDelay ≤ k := Nat.le_of_not_lt hkL
      have hk1_lt : k - 1 < H * D := by omega
      have hbase_lt : k - P.lDelay < H * D := by omega
      have hrec := h3n ⟨k, hk⟩ y; dsimp only at hrec
      rw [extMode_sub_one M.p hk (by omega : 1 ≤ k) y,
        extMode_sub_nat M.s hk hk_ge_L y, extMode_sub_nat M.r hk hk_ge_L y] at hrec
      have ih_prev := ih (k - 1) (by omega) hk1_lt
      have ih_base := ih (k - P.lDelay) (by omega) hbase_lt
      have hsr_sum : M.s ⟨k - P.lDelay, hbase_lt⟩ y + M.r ⟨k - P.lDelay, hbase_lt⟩ y ≤ 1 := by
        have hsingle := (Finset.single_le_sum (fun l _ ↦ add_nonneg (hs_nn _ y) (hr_nn _ y))
          (Finset.mem_range.mpr hL)).trans (h3m ⟨k - P.lDelay, hbase_lt⟩ y)
        dsimp only at hsingle
        rwa [extMode_sub_zero M.s hbase_lt y, extMode_sub_zero M.r hbase_lt y] at hsingle
      have hconst_of_one :
          M.s ⟨k - P.lDelay, hbase_lt⟩ y = 1 ∨ M.r ⟨k - P.lDelay, hbase_lt⟩ y = 1 →
          M.p ⟨k - 1, hk1_lt⟩ y = M.p ⟨k - P.lDelay, hbase_lt⟩ y := by
        intro h1
        have hzero_l := sum_range_eq_zero_of_le_one
          (fun l ↦ hs_nn (((k - P.lDelay : ℕ) : ℤ) - l) y)
          (fun l ↦ hr_nn (((k - P.lDelay : ℕ) : ℤ) - l) y)
          (by simpa [Nat.cast_sub hk_ge_L] using h3m ⟨k - P.lDelay, hbase_lt⟩ y) hL (by
            rcases h1 with hs1 | hr1
            · left; rwa [extMode_sub_zero M.s hbase_lt y]
            · right; rwa [extMode_sub_zero M.r hbase_lt y])
        have hstep : ∀ j ≤ P.lDelay - 1, ∀ hj : k - P.lDelay + j < H * D,
              M.p ⟨k - P.lDelay + j, hj⟩ y = M.p ⟨k - P.lDelay, hbase_lt⟩ y := by
          intro j; induction j with
          | zero => intro _ hj; simp
          | succ j ihj =>
            intro hj_le hj_lt
            have hj_prev_lt : k - P.lDelay + j < H * D := by omega
            have hzr := hzero_l (P.lDelay - 1 - j) (Finset.mem_range.mpr (by omega)) (by omega)
            have hidx : (((k - P.lDelay + (j + 1) : ℕ) : ℤ) - P.lDelay) =
                ((k - P.lDelay : ℕ) : ℤ) - ((P.lDelay - 1 - j : ℕ) : ℤ) := by omega
            have hrec_u := h3n ⟨k - P.lDelay + (j + 1), hj_lt⟩ y; dsimp only at hrec_u
            rw [extMode_sub_one M.p hj_lt (by omega : 1 ≤ k - P.lDelay + (j + 1)) y,
              hidx, hzr.1, hzr.2] at hrec_u
            have hfin : (⟨k - P.lDelay + (j + 1) - 1, by omega⟩ : Fin (H * D)) =
                ⟨k - P.lDelay + j, hj_prev_lt⟩ := Fin.ext (by simp)
            rw [hfin] at hrec_u
            linarith [ihj (by omega) hj_prev_lt]
        have hcast : (⟨k - P.lDelay + (P.lDelay - 1), by omega⟩ : Fin (H * D)) =
            ⟨k - 1, hk1_lt⟩ := Fin.ext (by simp; omega)
        simpa [hcast] using hstep (P.lDelay - 1) le_rfl (by omega)
      rcases hs ⟨k - P.lDelay, hbase_lt⟩ y with hs0 | hs1
      · rcases hr ⟨k - P.lDelay, hbase_lt⟩ y with hr0 | hr1
        · rcases ih_prev with hp0 | hp1 <;> [left; right] <;> linarith
        · have hconst := hconst_of_one (Or.inr hr1)
          have hr_le := h3l ⟨k - P.lDelay, hbase_lt⟩ y
          rcases ih_base with hb0 | hb1 <;> [linarith; (left; linarith)]
      · have hr0 : M.r ⟨k - P.lDelay, hbase_lt⟩ y = 0 := by
          rcases hr ⟨k - P.lDelay, hbase_lt⟩ y with h0 | h1 <;> linarith
        have hconst := hconst_of_one (Or.inl hs1)
        have hs_le := h3k ⟨k - P.lDelay, hbase_lt⟩ y
        rcases ih_base with hb0 | hb1 <;> [(right; linarith); linarith]

/-! ### Non-vacuity witness and strict LP-relaxation tightening -/

private noncomputable def witnessParams (H D Y : ℕ) : StrategicParams H D Y where
  C := fun _ ↦ 1; c := fun _ ↦ 1; cTrans := 1; cPort := 1; cDev := 0; cCont := 0
  opTrans := 1; opPort := 1; opDev := 0; opCont := 0; discountRate := 0.06
  kappa := fun _ ↦ (H * D : ℝ); vDotSolar := fun _ ↦ 1; vDotWind := fun _ ↦ 1
  etaRTE := 1; etaHeat := 1; sBInit := 1 / 2; sH2Init := 1 / 2; sBMax := 1; sH2Max := 1
  lambdaB := 1; lambdaH2 := 1; deltaB := 1; deltaE := 1
  phiEH2Comp := 1; phiEH2 := 1; phiEN2 := 1; phiEH2O := 1; phiENH3 := 1
  phiMH2H2O := 1; phiMNH3N2 := 1; phiMNH3H2 := 1
  lambdaHBMin := 1 / 2; lambdaHBE := 1 / 2; lambdaHBIdle := 3 / 4; lDelay := 1; nShutdowns := 1

private noncomputable def witnessVars (H D Y : ℕ) : StrategicVars H D Y where
  K
    | .solar => 10 + (H * D : ℝ) | .wind => 10 | .battery => 1
    | .desalination => (H * D : ℝ) | .electrolyzer => 2 | .h2 => 1 | .hb => (H * D : ℝ)
  x
    | .hb, _ => 1 + (H * D : ℝ) / 2 | .d, _ => 1 | .e, _ => 1 | .a, _ => 1
    | .bStore, _ => 1 / 2 | _, _ => 0
  w
    | .hbH2, _ => 1 | .h2, _ => 1 | .h2Store, _ => 1 / 2 | .nh3, _ => 1
    | .n2, _ => 1 | .h2o, _ => 1 | _, _ => 0

private lemma witnessParams_wellPosed {H D Y : ℕ} (hH : 0 < H) (hD : 0 < D) (hY : 0 < Y) :
    (witnessParams H D Y).WellPosed := by
  rw [StrategicParams.wellPosed_def]
  have hHD : (0 : ℝ) < (H * D : ℝ) := by positivity
  refine ⟨hH, hD, hY, fun _ ↦ by norm_num [witnessParams], fun _ ↦ by norm_num [witnessParams],
    by norm_num [witnessParams], by norm_num [witnessParams], by norm_num [witnessParams],
    by norm_num [witnessParams], by norm_num [witnessParams], by norm_num [witnessParams],
    by norm_num [witnessParams], by norm_num [witnessParams], by norm_num [witnessParams],
    fun _ ↦ hHD.le, ?_, fun _ ↦ by norm_num [witnessParams],
    fun _ ↦ by norm_num [witnessParams], ?_⟩
  · have : Nonempty (Fin Y) := ⟨⟨0, hY⟩⟩
    exact Finset.sum_pos (fun _ _ ↦ by simp only [witnessParams]; positivity) Finset.univ_nonempty
  · simp only [witnessParams]; norm_num

private lemma witness_loFeasible {H D Y : ℕ} (hH : 0 < H) (hD : 0 < D) :
    StrategicLOFeasible (witnessParams H D Y) (witnessVars H D Y) := by
  have hHD : (0 : ℝ) < (H * D : ℝ) := by positivity
  have hHD_ne : (H * D : ℝ) ≠ 0 := hHD.ne'
  refine ⟨⟨fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_,
    fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ⟨?_, ?_⟩,
    fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    ⟨fun k ↦ ?_, fun i _ ↦ ?_, fun j _ ↦ ?_⟩⟩, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  all_goals try first
    | (simp [witnessParams, witnessVars]; done)
    | (simp [witnessParams, witnessVars]; linarith)
  · simp only [witnessVars, hoursPerYear_def, div_self hHD_ne, le_refl]
  · cases k <;> simp only [witnessVars] <;> positivity
  · cases i <;> simp only [witnessVars] <;> positivity
  · cases j <;> simp only [witnessVars] <;> positivity
  · simp only [witnessVars, hoursPerYear_def, div_self hHD_ne, le_refl]
  · simp only [witnessParams, witnessVars, hoursPerYear_def]
    rw [mul_div_cancel_right₀ _ hHD_ne]; norm_num
  · simp only [witnessParams, witnessVars, hoursPerYear_def, mul_one]
    rw [mul_div_cancel_right₀ _ hHD_ne]; ring_nf; norm_num

/-- Non-vacuity witness: for any positive horizon `(H, D, Y)`, there exist well-posed parameters,
strictly positive capacities across all 7 components, positive production targets, and modes
jointly satisfying `StrategicLOFeasible`, `StrategicMILOFeasible`, and `BilinearCutsFeasible`. -/
theorem exists_strategicLO_and_milo_feasible {H D Y : ℕ}
    (hH : 0 < H) (hD : 0 < D) (hY : 0 < Y) :
    ∃ (P : StrategicParams H D Y) (V : StrategicVars H D Y) (M : HBModeVars H D Y),
      P.WellPosed ∧ (∀ k, 0 < V.K k) ∧ (∀ y, 0 < P.kappa y) ∧
      StrategicLOFeasible P V ∧ StrategicMILOFeasible P V M ∧ BilinearCutsFeasible P V M := by
  have hlo := witness_loFeasible (Y := Y) hH hD
  have hmilo := warmStart_feasible_milo_of_lo hlo
  refine ⟨witnessParams H D Y, witnessVars H D Y, zeroModeVars H D Y,
    witnessParams_wellPosed hH hD hY, fun k ↦ ?_, fun _ ↦ ?_,
    hlo, hmilo, bilinearCuts_of_milo hmilo⟩
  · have hHD : (0 : ℝ) < (H * D : ℝ) := by positivity
    cases k <;> simp only [witnessVars] <;> linarith
  · simp only [witnessParams]; positivity

/-- Adding bilinear cuts `(2v')–(2x')` to the continuous `[0, 1]` LP relaxation preserves every
MILO-feasible point while strictly separating fractional relaxed points (`0 < q < 1`) where
ammonia flow violates `(2v')`. -/
theorem lpRelaxation_bilinearCuts_strictly_tighter :
    (∀ {H D Y : ℕ} (P : StrategicParams H D Y) (V : StrategicVars H D Y) (M : HBModeVars H D Y),
      StrategicMILOFeasible P V M → StrategicLPRelaxedFeasible P V M ∧ BilinearCutsFeasible P V M) ∧
    (∃ (P : StrategicParams 1 1 1) (V : StrategicVars 1 1 1) (M : HBModeVars 1 1 1),
      P.WellPosed ∧ StrategicLPRelaxedFeasible P V M ∧
      (∀ t y, 0 < M.q t y ∧ M.q t y < 1) ∧ ¬ BilinearCutsFeasible P V M) := by
  refine ⟨fun P V M h ↦ ?_, ?_⟩
  · refine ⟨⟨h.core, h.nh3_cap, h.continuousModes, fun t y ↦ ?_⟩, bilinearCuts_of_milo h⟩
    rcases h.binary t y with ⟨ho, hp, hq, hr, hs⟩
    exact ⟨mem_Icc_of_zero_or_one ho, mem_Icc_of_zero_or_one hp, mem_Icc_of_zero_or_one hq,
      mem_Icc_of_zero_or_one hr, mem_Icc_of_zero_or_one hs⟩
  · let P := witnessParams 1 1 1
    let V := witnessVars 1 1 1
    let M : HBModeVars 1 1 1 :=
      { o := fun _ _ ↦ 1 / 2, p := fun _ _ ↦ 0, q := fun _ _ ↦ 1 / 2,
        r := fun _ _ ↦ 0, s := fun _ _ ↦ 0 }
    have hlo := witness_loFeasible (H := 1) (D := 1) (Y := 1) one_pos one_pos
    refine ⟨P, V, M, witnessParams_wellPosed one_pos one_pos one_pos, ?_,
      fun _ _ ↦ by norm_num [M], fun hcuts ↦ ?_⟩
    · refine ⟨hlo.core, hlo.2.1, ⟨fun _ _ ↦ by norm_num [M], fun _ _ ↦ by norm_num [M],
        fun _ _ ↦ by norm_num [M], fun _ _ ↦ by norm_num [M], fun _ _ ↦ by norm_num [M],
        fun _ _ ↦ by norm_num [M], fun _ _ ↦ by norm_num [M], fun _ _ ↦ ?_,
        fun _ _ ↦ ?_, fun _ _ _ ↦ by simp [M], fun _ ↦ ?_⟩,
        fun _ _ ↦ by norm_num [M]⟩ <;> simp [P, M, witnessParams]
    · have h2v' := hcuts.1 0 0
      simp [V, M, witnessVars, hoursPerYear_def] at h2v'
      norm_num at h2v'

end

end Papers.arxiv_2606_08335
