module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Relay Hysteresis, Valve Solver, Incoherence Geometry, and Scheme Definitions

Definitions for the pressure-independent one-way valve with relay hysteresis, its associated
c-function and c-Riemann solver, reference states and incoherence cross-sections, exact area
constants and shape functions, Random Choice Method discretization, and open delayed-relay sets,
formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».lowerHistorySet`, `upperHistorySet`, `relayGraphSet`,
  `relayHysteresis`, `valveFlowLaw`: Visintin closed delayed-relay excursion sets
  $\mathcal{T}_t^\pm$, admissible graph $\mathcal{L}$, causal-memory relay operator $H$, and
  valve flow law $q^0$.
* `Papers.«arxiv-2610.18242».valveCouplingMode`, `valveCouplingFlow`, `couplingLeftTrace`,
  `couplingRightTrace`, `valveCouplingFunction`, `valveCRiemannSolver`: Riemann coupling mode
  $h_{\mathrm{c}}$, flow $q_{\mathrm{c}}^0$, boundary traces $u_{\mathrm{c}}^\pm$, valve
  coupling function $C$, and solver $\mathcal{RS}_{\mathrm{c}}$.
* `Papers.«arxiv-2610.18242».uStarAPlus`, `uStarZeroPlus`, `uStarA0Plus`, `uStarA0Minus`,
  `incoherenceLeftZero`, `incoherenceLeftOne`, `areaAuxS`, `areaShapeA`, `areaConst1`,
  `areaConst2`, `totalIncoherenceArea`: reference states, incoherence cross-sections
  $\mathsf{CH}_{\ell, 0}^\complement$ and $\mathsf{CH}_{\ell, 1}^\complement$, and area
  functionals.
* `Papers.«arxiv-2610.18242».vanDerCorput`, `cflTimeStep`, `rcmCellUpdate`, `rcmModeUpdate`,
  `relativeL1Error`, `fluxDeviationFunctional`, `openRelayGraphSet`: Random Choice Method
  discretization, error and deviation functionals, and open delayed-relay sets.

## Source correspondence

* `arXiv:2610.18242v1`, Section 4 (`\label{s:valve-relay}`): `\label{e:TT}`, `\label{e:L}`,
  `\label{e:hrelay}`, `\label{e:h=H}`, `\label{e:valveA02}`, `\label{e:hc}`, `\label{e:qc}`,
  `\label{e:InFlames}`.
* `arXiv:2610.18242v1`, Section 5 (`\label{s:main}`): `\label{e:NIN}`, `\label{e:CH123}`,
  `\label{e:A}`.
* `arXiv:2610.18242v1`, Sections 6–7 (`\label{s:num}`, `\label{s:final}`): Random Choice
  Method scheme, `\label{e:relerr}`, deviation functional $F$, and open delayed-relay sets.

## Formalization notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter

/-! ### Section 4: Delayed-relay hysteresis and pressure-independent valve solver -/

/-- Lower threshold excursion times $\mathcal{T}_t^-[\eta] = \{\tau \in [0, t] : \eta(\tau) <
q_*^-\}$. -/
def lowerHistorySet (qStarMinus : ℝ) (η : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {τ ∈ Icc 0 t | η τ < qStarMinus}

theorem lowerHistorySet_def (qStarMinus : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    lowerHistorySet qStarMinus η t = {τ ∈ Icc 0 t | η τ < qStarMinus} := by rfl

@[simp]
theorem mem_lowerHistorySet_iff (qStarMinus : ℝ) (η : ℝ → ℝ) (t τ : ℝ) :
    τ ∈ lowerHistorySet qStarMinus η t ↔ τ ∈ Icc 0 t ∧ η τ < qStarMinus := by rfl

/-- Upper threshold excursion times $\mathcal{T}_t^+[\eta] = \{\tau \in [0, t] : \eta(\tau) >
q_*^+\}$. -/
def upperHistorySet (qStarPlus : ℝ) (η : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {τ ∈ Icc 0 t | qStarPlus < η τ}

theorem upperHistorySet_def (qStarPlus : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    upperHistorySet qStarPlus η t = {τ ∈ Icc 0 t | qStarPlus < η τ} := by rfl

@[simp]
theorem mem_upperHistorySet_iff (qStarPlus : ℝ) (η : ℝ → ℝ) (t τ : ℝ) :
    τ ∈ upperHistorySet qStarPlus η t ↔ τ ∈ Icc 0 t ∧ qStarPlus < η τ := by rfl

/-- Extended-real supremum $\sup S \in [-\infty, +\infty]$ implementing the convention
$\sup \emptyset = -\infty$ via `EReal`. -/
def historySup (S : Set ℝ) : EReal :=
  sSup ((fun τ : ℝ ↦ (τ : EReal)) '' S)

theorem historySup_def (S : Set ℝ) :
    historySup S = sSup ((fun τ : ℝ ↦ (τ : EReal)) '' S) := by rfl

@[simp]
theorem historySup_empty : historySup ∅ = ⊥ := by
  simp [historySup_def]

/-- Admissible input-output set $\mathcal{L} = ([0, q_*^+] \times \{0\}) \cup
([q_*^-, +\infty) \times \{1\}) \subseteq \mathbb{R}^2$ of the closed delayed relay. -/
def relayGraphSet (qStarMinus qStarPlus : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 qStarPlus ×ˢ ({0} : Set ℝ)) ∪ (Ici qStarMinus ×ˢ ({1} : Set ℝ))

theorem relayGraphSet_def (qStarMinus qStarPlus : ℝ) :
    relayGraphSet qStarMinus qStarPlus =
      (Icc 0 qStarPlus ×ˢ ({0} : Set ℝ)) ∪ (Ici qStarMinus ×ˢ ({1} : Set ℝ)) := by rfl

@[simp]
theorem mem_relayGraphSet_iff (qStarMinus qStarPlus : ℝ) (p : ℝ × ℝ) :
    p ∈ relayGraphSet qStarMinus qStarPlus ↔
      (p.1 ∈ Icc 0 qStarPlus ∧ p.2 = 0) ∨ (qStarMinus ≤ p.1 ∧ p.2 = 1) := by
  simp [relayGraphSet_def]

/-- Closed delayed-relay hysteresis operator $H[\eta, h_o](t)$. -/
def relayHysteresis (qStarMinus qStarPlus : ℝ) (η : ℝ → ℝ) (h₀ t : ℝ) : ℝ :=
  let tMinus := lowerHistorySet qStarMinus η t
  let tPlus := upperHistorySet qStarPlus η t
  if tMinus = ∅ ∧ tPlus = ∅ then h₀
  else if historySup tMinus < historySup tPlus then 1
  else 0

theorem relayHysteresis_def (qStarMinus qStarPlus : ℝ) (η : ℝ → ℝ) (h₀ t : ℝ) :
    relayHysteresis qStarMinus qStarPlus η h₀ t =
      let tMinus := lowerHistorySet qStarMinus η t
      let tPlus := upperHistorySet qStarPlus η t
      if tMinus = ∅ ∧ tPlus = ∅ then h₀
      else if historySup tMinus < historySup tPlus then 1
      else 0 := by rfl

/-- Dynamic flow through the hysteretic valve $q^0(t) = h(t) \min\{q_*, \overline{Q}(u_\ell^0(t))\}$
driven by `relayHysteresis`. -/
def valveFlowLaw (a qStarMinus qStar qStarPlus : ℝ) (uL0 : ℝ → ℝ × ℝ) (h₀ t : ℝ) : ℝ :=
  relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ t *
    min qStar (demandFlow a (uL0 t))

theorem valveFlowLaw_def (a qStarMinus qStar qStarPlus : ℝ) (uL0 : ℝ → ℝ × ℝ) (h₀ t : ℝ) :
    valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t =
      relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ t *
        min qStar (demandFlow a (uL0 t)) := by rfl

/-- Riemann valve mode function $h_{\mathrm{c}}(u_\ell, h_o)$. -/
def valveCouplingMode (a qStarMinus qStarPlus : ℝ) (uL : ℝ × ℝ) (h₀ : ℝ) : ℝ :=
  if demandFlow a uL ∈ Icc qStarMinus qStarPlus then h₀
  else if qStarPlus < demandFlow a uL then 1
  else 0

theorem valveCouplingMode_def (a qStarMinus qStarPlus : ℝ) (uL : ℝ × ℝ) (h₀ : ℝ) :
    valveCouplingMode a qStarMinus qStarPlus uL h₀ =
      if demandFlow a uL ∈ Icc qStarMinus qStarPlus then h₀
      else if qStarPlus < demandFlow a uL then 1
      else 0 := by rfl

/-- Riemann valve flow function $q_{\mathrm{c}}^0(u_\ell, h_o) = h_{\mathrm{c}}(u_\ell, h_o)
\min\{q_*, \overline{Q}(u_\ell)\}$. -/
def valveCouplingFlow (a qStarMinus qStar qStarPlus : ℝ) (uL : ℝ × ℝ) (h₀ : ℝ) : ℝ :=
  valveCouplingMode a qStarMinus qStarPlus uL h₀ * min qStar (demandFlow a uL)

theorem valveCouplingFlow_def (a qStarMinus qStar qStarPlus : ℝ) (uL : ℝ × ℝ) (h₀ : ℝ) :
    valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀ =
      valveCouplingMode a qStarMinus qStarPlus uL h₀ * min qStar (demandFlow a uL) := by rfl

/-- Canonical upstream trace $u_{\mathrm{c}}^- \in \Gamma^-(u_\ell)$ determined by a target flow
$q_{\mathrm{c}}^0 \in [0, \overline{Q}(u_\ell)]$. -/
def couplingLeftTrace (a qc : ℝ) (uL : ℝ × ℝ) : ℝ × ℝ :=
  if a < velocity uL ∧ qc = uL.2 then uL else hatState a qc uL

theorem couplingLeftTrace_def (a qc : ℝ) (uL : ℝ × ℝ) :
    couplingLeftTrace a qc uL =
      if a < velocity uL ∧ qc = uL.2 then uL else hatState a qc uL := by rfl

/-- Canonical downstream trace $u_{\mathrm{c}}^+ \in \Gamma^+(u_r)$ determined by a target flow
$q_{\mathrm{c}}^0 \ge 0$. -/
def couplingRightTrace (a qc : ℝ) (uR : ℝ × ℝ) : ℝ × ℝ :=
  if qc ≤ sonicQ a uR then checkState a qc uR else (qc / a, qc)

theorem couplingRightTrace_def (a qc : ℝ) (uR : ℝ × ℝ) :
    couplingRightTrace a qc uR =
      if qc ≤ sonicQ a uR then checkState a qc uR else (qc / a, qc) := by rfl

/-- Coupling function $C : \mathsf{D} \times \{0, 1\} \to \mathsf{D} \times \{0, 1\}$ associated to
the one-way pressure-independent valve with relay hysteresis. -/
def valveCouplingFunction (a qStarMinus qStar qStarPlus : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) × ℝ :=
  let uL := p.1
  let uR := p.2.1
  let h₀ := p.2.2
  let hc := valveCouplingMode a qStarMinus qStarPlus uL h₀
  let qc := valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀
  (couplingLeftTrace a qc uL, couplingRightTrace a qc uR, hc)

theorem valveCouplingFunction_def (a qStarMinus qStar qStarPlus : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    valveCouplingFunction a qStarMinus qStar qStarPlus p =
      (couplingLeftTrace a (valveCouplingFlow a qStarMinus qStar qStarPlus p.1 p.2.2) p.1,
       couplingRightTrace a (valveCouplingFlow a qStarMinus qStar qStarPlus p.1 p.2.2) p.2.1,
       valveCouplingMode a qStarMinus qStarPlus p.1 p.2.2) := by rfl

/-- Coupled Riemann solver $\mathcal{RS}_{\mathrm{c}}$ associated to the hysteretic valve. -/
def valveCRiemannSolver (a qStarMinus qStar qStarPlus : ℝ)
    (uL uR : ℝ × ℝ) (h₀ ξ : ℝ) : (ℝ × ℝ) × ℝ :=
  cRiemannSolver a (valveCouplingFunction a qStarMinus qStar qStarPlus) uL uR h₀ ξ

theorem valveCRiemannSolver_def (a qStarMinus qStar qStarPlus : ℝ)
    (uL uR : ℝ × ℝ) (h₀ ξ : ℝ) :
    valveCRiemannSolver a qStarMinus qStar qStarPlus uL uR h₀ ξ =
      cRiemannSolver a (valveCouplingFunction a qStarMinus qStar qStarPlus) uL uR h₀ ξ := by rfl

/-! ### Section 5: Reference states, incoherence cross-sections, and area functions -/

/-- Sonic upper-threshold state $u_{*a}^+ = (q_*^+ / a, q_*^+)$. -/
def uStarAPlus (a qStarPlus : ℝ) : ℝ × ℝ :=
  (qStarPlus / a, qStarPlus)

@[simp]
theorem uStarAPlus_fst (a qStarPlus : ℝ) : (uStarAPlus a qStarPlus).1 = qStarPlus / a := by rfl

@[simp]
theorem uStarAPlus_snd (a qStarPlus : ℝ) : (uStarAPlus a qStarPlus).2 = qStarPlus := by rfl

/-- Density coordinate $\rho_{*0}^+$ of the unique state $u_{*0}^+$ on $\mathsf{BL}_1^{u_{*a}^+}$
with $q = 0$. -/
def uStarZeroPlusRho (a qStarPlus : ℝ) : ℝ :=
  sSup {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarAPlus a qStarPlus) ρ = 0}

theorem uStarZeroPlusRho_def (a qStarPlus : ℝ) :
    uStarZeroPlusRho a qStarPlus =
      sSup {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarAPlus a qStarPlus) ρ = 0} := by rfl

/-- Zero-flow reference state $u_{*0}^+ = (\rho_{*0}^+, 0)$ on $\mathsf{BL}_1^{u_{*a}^+}$. -/
def uStarZeroPlus (a qStarPlus : ℝ) : ℝ × ℝ :=
  (uStarZeroPlusRho a qStarPlus, 0)

@[simp]
theorem uStarZeroPlus_fst (a qStarPlus : ℝ) :
    (uStarZeroPlus a qStarPlus).1 = uStarZeroPlusRho a qStarPlus := by rfl

@[simp]
theorem uStarZeroPlus_snd (a qStarPlus : ℝ) : (uStarZeroPlus a qStarPlus).2 = 0 := by rfl

/-- Smallest density coordinate $\rho_{*a0}^+$ in $\mathsf{BL}_1^{u_{*0}^+} \cap \{q = q_*^+\}$. -/
def uStarA0PlusRho (a qStarPlus : ℝ) : ℝ :=
  sInf {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ = qStarPlus}

theorem uStarA0PlusRho_def (a qStarPlus : ℝ) :
    uStarA0PlusRho a qStarPlus =
      sInf {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ = qStarPlus} := by
  rfl

/-- Reference state $u_{*a0}^+ = (\rho_{*a0}^+, q_*^+)$ on $\mathsf{BL}_1^{u_{*0}^+}$. -/
def uStarA0Plus (a qStarPlus : ℝ) : ℝ × ℝ :=
  (uStarA0PlusRho a qStarPlus, qStarPlus)

@[simp]
theorem uStarA0Plus_fst (a qStarPlus : ℝ) :
    (uStarA0Plus a qStarPlus).1 = uStarA0PlusRho a qStarPlus := by rfl

@[simp]
theorem uStarA0Plus_snd (a qStarPlus : ℝ) : (uStarA0Plus a qStarPlus).2 = qStarPlus := by rfl

/-- Smallest density coordinate $\rho_{*a0}^-$ in $\mathsf{BL}_1^{u_{*0}^+} \cap \{q = q_*^-\}$. -/
def uStarA0MinusRho (a qStarMinus qStarPlus : ℝ) : ℝ :=
  sInf {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ = qStarMinus}

theorem uStarA0MinusRho_def (a qStarMinus qStarPlus : ℝ) :
    uStarA0MinusRho a qStarMinus qStarPlus =
      sInf {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ = qStarMinus} := by
  rfl

/-- Reference state $u_{*a0}^- = (\rho_{*a0}^-, q_*^-)$ on $\mathsf{BL}_1^{u_{*0}^+}$. -/
def uStarA0Minus (a qStarMinus qStarPlus : ℝ) : ℝ × ℝ :=
  (uStarA0MinusRho a qStarMinus qStarPlus, qStarMinus)

@[simp]
theorem uStarA0Minus_fst (a qStarMinus qStarPlus : ℝ) :
    (uStarA0Minus a qStarMinus qStarPlus).1 = uStarA0MinusRho a qStarMinus qStarPlus := by rfl

@[simp]
theorem uStarA0Minus_snd (a qStarMinus qStarPlus : ℝ) :
    (uStarA0Minus a qStarMinus qStarPlus).2 = qStarMinus := by rfl

/-- Upstream incoherence slice $\mathsf{CH}_{\ell, 0}^\complement(q_*^+)$ for an initially closed
valve ($h_o = 0$). -/
def incoherenceLeftZero (a qStarPlus : ℝ) : Set (ℝ × ℝ) :=
  {u ∈ stateDomain |
    u.1 < uStarA0PlusRho a qStarPlus ∧
      backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) u.1 < u.2 ∧
      u.2 ≤ qStarPlus}

@[simp]
theorem mem_incoherenceLeftZero_iff (a qStarPlus : ℝ) (u : ℝ × ℝ) :
    u ∈ incoherenceLeftZero a qStarPlus ↔
      0 < u.1 ∧
        u.1 < uStarA0PlusRho a qStarPlus ∧
        backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) u.1 < u.2 ∧
        u.2 ≤ qStarPlus := by
  simp [incoherenceLeftZero]

/-- Upstream incoherence slice $\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)$ for an initially
open valve ($h_o = 1$). -/
def incoherenceLeftOne (a qStarMinus qStarPlus : ℝ) : Set (ℝ × ℝ) :=
  {u ∈ stateDomain |
    u.1 < uStarA0MinusRho a qStarMinus qStarPlus ∧
      backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) u.1 < u.2 ∧
      u.2 < qStarMinus}

@[simp]
theorem mem_incoherenceLeftOne_iff (a qStarMinus qStarPlus : ℝ) (u : ℝ × ℝ) :
    u ∈ incoherenceLeftOne a qStarMinus qStarPlus ↔
      0 < u.1 ∧
        u.1 < uStarA0MinusRho a qStarMinus qStarPlus ∧
        backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) u.1 < u.2 ∧
        u.2 < qStarMinus := by
  simp [incoherenceLeftOne]

/-- Decomposition set $\mathsf{CH}_1^\complement(q_*^-, q_*^+)$. -/
def incoherenceDecomp1 (a qStarMinus qStarPlus : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) :=
  {p | (p.1, p.2.1) ∈ riemannDomain ∧ p.2.2 = 0 ∧
    demandFlow a p.1 ∈ Icc qStarMinus qStarPlus}

@[simp]
theorem mem_incoherenceDecomp1_iff (a qStarMinus qStarPlus : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    p ∈ incoherenceDecomp1 a qStarMinus qStarPlus ↔
      (p.1 ∈ stateDomain ∧ p.2.1 ∈ stateDomain) ∧ p.2.2 = 0 ∧
        demandFlow a p.1 ∈ Icc qStarMinus qStarPlus := by
  simp [incoherenceDecomp1]

/-- Decomposition set $\mathsf{CH}_2^\complement(q_*^-)$. -/
def incoherenceDecomp2 (a qStarMinus : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) :=
  {p | (p.1, p.2.1) ∈ riemannDomain ∧ p.2.2 ∈ valveModes ∧ demandFlow a p.1 < qStarMinus}

@[simp]
theorem mem_incoherenceDecomp2_iff (a qStarMinus : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    p ∈ incoherenceDecomp2 a qStarMinus ↔
      (p.1 ∈ stateDomain ∧ p.2.1 ∈ stateDomain) ∧ p.2.2 ∈ valveModes ∧
        demandFlow a p.1 < qStarMinus := by
  simp [incoherenceDecomp2]

/-- Decomposition set $\mathsf{CH}_3^\complement(q_*^+)$. -/
def incoherenceDecomp3 (a qStarPlus : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) :=
  {p | (p.1, p.2.1) ∈ riemannDomain ∧ p.2.2 ∈ valveModes ∧
    qStarPlus < demandFlow a (hatState a 0 p.1)}

@[simp]
theorem mem_incoherenceDecomp3_iff (a qStarPlus : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    p ∈ incoherenceDecomp3 a qStarPlus ↔
      (p.1 ∈ stateDomain ∧ p.2.1 ∈ stateDomain) ∧ p.2.2 ∈ valveModes ∧
        qStarPlus < demandFlow a (hatState a 0 p.1) := by
  simp [incoherenceDecomp3]

/-- Projection $\pi_\ell(u_\ell, u_r, h_o) = u_\ell$ onto the upstream fluid state. -/
def projLeftState (p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  p.1

@[simp]
theorem projLeftState_apply (p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) : projLeftState p = p.1 := by rfl

/-- Auxiliary trigonometric factor $S(z) = \sin(\arccos(1 - 27 z^2 / (2 e^2)) / 6)$. -/
def areaAuxS (z : ℝ) : ℝ :=
  Real.sin (Real.arccos (1 - 27 * z ^ 2 / (2 * Real.exp 1 ^ 2)) / 6)

theorem areaAuxS_def (z : ℝ) :
    areaAuxS z = Real.sin (Real.arccos (1 - 27 * z ^ 2 / (2 * Real.exp 1 ^ 2)) / 6) := by rfl

/-- Dimensionless area shape function $A(z)$ governing $|\mathsf{CH}_{\ell, 1}^\complement|$. -/
def areaShapeA (z : ℝ) : ℝ :=
  areaAuxS z ^ 2 *
    ((16 / Real.sqrt 3) * areaAuxS z ^ 3 -
      (20 / Real.sqrt 3) * areaAuxS z +
      (15 / Real.exp 1) * z)

theorem areaShapeA_def (z : ℝ) :
    areaShapeA z =
      areaAuxS z ^ 2 *
        ((16 / Real.sqrt 3) * areaAuxS z ^ 3 -
          (20 / Real.sqrt 3) * areaAuxS z +
          (15 / Real.exp 1) * z) := by rfl

/-- Dimensionless Mach ratio $\kappa = v(u_{*a0}^+) / a$, independent of $a$ and $q_*^+$. -/
def kappaConst : ℝ :=
  1 / (Real.exp 1 * ((4 / 3 : ℝ) * areaAuxS 1 ^ 2))

theorem kappaConst_def :
    kappaConst = 1 / (Real.exp 1 * ((4 / 3 : ℝ) * areaAuxS 1 ^ 2)) := by rfl

/-- Dimensionless area constant $C_1 = \frac{1}{\kappa} - \frac{2 \sqrt{e}}{3 \kappa^{3/2}} +
\frac{2}{5 \sqrt{e} \kappa^{5/2}}$. -/
def areaConst1 : ℝ :=
  1 / kappaConst -
    2 * Real.sqrt (Real.exp 1) / (3 * kappaConst * Real.sqrt kappaConst) +
    2 / (5 * Real.sqrt (Real.exp 1) * kappaConst ^ 2 * Real.sqrt kappaConst)

theorem areaConst1_def :
    areaConst1 =
      1 / kappaConst -
        2 * Real.sqrt (Real.exp 1) / (3 * kappaConst * Real.sqrt kappaConst) +
        2 / (5 * Real.sqrt (Real.exp 1) * kappaConst ^ 2 * Real.sqrt kappaConst) := by rfl

/-- Dimensionless area constant $C_2 = 4 e^2 / 45$. -/
def areaConst2 : ℝ :=
  4 * Real.exp 1 ^ 2 / 45

theorem areaConst2_def : areaConst2 = 4 * Real.exp 1 ^ 2 / 45 := by rfl

/-- Total incoherence area functional $\mathcal{A}(q_*^-, q_*^+) = \frac{C_1}{a} (q_*^+)^2 +
\frac{C_2}{a} A(q_*^- / q_*^+) (q_*^+)^2$. -/
def totalIncoherenceArea (a qStarMinus qStarPlus : ℝ) : ℝ :=
  (areaConst1 / a) * qStarPlus ^ 2 +
    (areaConst2 / a) * areaShapeA (qStarMinus / qStarPlus) * qStarPlus ^ 2

theorem totalIncoherenceArea_def (a qStarMinus qStarPlus : ℝ) :
    totalIncoherenceArea a qStarMinus qStarPlus =
      (areaConst1 / a) * qStarPlus ^ 2 +
        (areaConst2 / a) * areaShapeA (qStarMinus / qStarPlus) * qStarPlus ^ 2 := by rfl

/-! ### Sections 6–7: Random Choice Method discretization and open delayed relay -/

/-- Base-2 van der Corput quasi-random number $\theta^n = \sum_{k} i_k 2^{-(k+1)} \in [0, 1)$. -/
def vanDerCorput (n : ℕ) : ℝ :=
  let digits := Nat.digits 2 n
  ∑ k ∈ Finset.range digits.length, (digits.getD k 0 : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ))

theorem vanDerCorput_def (n : ℕ) :
    vanDerCorput n =
      let digits := Nat.digits 2 n
      ∑ k ∈ Finset.range digits.length, (digits.getD k 0 : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by rfl

/-- Spatial grid interface $x_{j+1/2} = j \Delta x$. -/
def gridFace (Δx : ℝ) (j : ℤ) : ℝ :=
  (j : ℝ) * Δx

theorem gridFace_def (Δx : ℝ) (j : ℤ) : gridFace Δx j = (j : ℝ) * Δx := by rfl

/-- Spatial cell $K_j = [x_{j-1/2}, x_{j+1/2})$. -/
def gridCell (Δx : ℝ) (j : ℤ) : Set ℝ :=
  Ico (gridFace Δx (j - 1)) (gridFace Δx j)

theorem gridCell_def (Δx : ℝ) (j : ℤ) :
    gridCell Δx j = Ico (gridFace Δx (j - 1)) (gridFace Δx j) := by rfl

/-- Spatial cell center $x_j = (j - 1/2) \Delta x$. -/
def gridCenter (Δx : ℝ) (j : ℤ) : ℝ :=
  ((j : ℝ) - 1 / 2) * Δx

theorem gridCenter_def (Δx : ℝ) (j : ℤ) : gridCenter Δx j = ((j : ℝ) - 1 / 2) * Δx := by rfl

/-- Maximum absolute characteristic speed $\sup_{j \in \mathbb{Z}} \max_{i \in \{1, 2\}}
|\lambda_i(u_j)|$ of a spatial grid state. -/
def maxAbsCharSpeed (a : ℝ) (u : ℤ → ℝ × ℝ) : ℝ :=
  ⨆ j : ℤ, max |charSpeed a 1 (u j)| |charSpeed a 2 (u j)|

theorem maxAbsCharSpeed_def (a : ℝ) (u : ℤ → ℝ × ℝ) :
    maxAbsCharSpeed a u = ⨆ j : ℤ, max |charSpeed a 1 (u j)| |charSpeed a 2 (u j)| := by rfl

/-- Adaptive CFL time step $\Delta t_{n+1} = C_{\mathrm{CFL}} \Delta x / \sup_j \max_i
|\lambda_i(u_j^n)|$. -/
def cflTimeStep (a cCFL Δx : ℝ) (u : ℤ → ℝ × ℝ) : ℝ :=
  cCFL * Δx / maxAbsCharSpeed a u

theorem cflTimeStep_def (a cCFL Δx : ℝ) (u : ℤ → ℝ × ℝ) :
    cflTimeStep a cCFL Δx u = cCFL * Δx / maxAbsCharSpeed a u := by rfl

/-- Random Choice Method cell update at step $n$ with valve located at interface $j_{\mathrm{c}} +
1/2$. -/
def rcmCellUpdate (a Δx Δt : ℝ) (ucMinusApprox : (ℝ × ℝ) × ℝ → ℝ × ℝ)
    (ucPlusApprox : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → ℝ × ℝ) (jc : ℤ) (n : ℕ)
    (u : ℤ → ℝ × ℝ) (hn : ℝ) (j : ℤ) : ℝ × ℝ :=
  let θ := vanDerCorput n
  if j = jc then
    if θ ≤ 1 / 2 then standardRiemannSolver a (u (jc - 1)) (u jc) (θ * (Δx / Δt))
    else standardRiemannSolver a (u jc) (ucMinusApprox (u jc, hn)) ((θ - 1) * (Δx / Δt))
  else if j = jc + 1 then
    if θ ≤ 1 / 2 then
      standardRiemannSolver a (ucPlusApprox (u jc, u (jc + 1), hn)) (u (jc + 1)) (θ * (Δx / Δt))
    else standardRiemannSolver a (u (jc + 1)) (u (jc + 2)) ((θ - 1) * (Δx / Δt))
  else
    if θ ≤ 1 / 2 then standardRiemannSolver a (u (j - 1)) (u j) (θ * (Δx / Δt))
    else standardRiemannSolver a (u j) (u (j + 1)) ((θ - 1) * (Δx / Δt))

/-- Random Choice Method discrete valve mode update $h^{n+1} = h_{\mathrm{c}}(u_{j_{\mathrm{c}}}^n,
h^n)$. -/
def rcmModeUpdate (a qStarMinus qStarPlus : ℝ) (jc : ℤ) (u : ℤ → ℝ × ℝ) (hn : ℝ) : ℝ :=
  valveCouplingMode a qStarMinus qStarPlus (u jc) hn

theorem rcmModeUpdate_def (a qStarMinus qStarPlus : ℝ) (jc : ℤ) (u : ℤ → ℝ × ℝ) (hn : ℝ) :
    rcmModeUpdate a qStarMinus qStarPlus jc u hn =
      valveCouplingMode a qStarMinus qStarPlus (u jc) hn := by rfl

/-- Relative $\mathbf{L^1}(I)$ error between a numerical approximation $u_\Delta$ and exact
solution $u$ at time $t$ on interval $I = [x_1, x_2]$. -/
def relativeL1Error (uApprox uExact : ℝ → ℝ → ℝ × ℝ) (x₁ x₂ t : ℝ) : ℝ :=
  (∫ x in x₁..x₂, ‖uApprox t x - uExact t x‖) / (∫ x in x₁..x₂, ‖uExact t x‖)

theorem relativeL1Error_def (uApprox uExact : ℝ → ℝ → ℝ × ℝ) (x₁ x₂ t : ℝ) :
    relativeL1Error uApprox uExact x₁ x₂ t =
      (∫ x in x₁..x₂, ‖uApprox t x - uExact t x‖) / (∫ x in x₁..x₂, ‖uExact t x‖) := by rfl

/-- Cumulative open-valve flux deviation functional
$F(t) = \int_0^t h(s) |q_* - q_{\mathrm{c}}^0(s)| \, ds$. -/
def fluxDeviationFunctional (qStar : ℝ) (h qc0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, h s * |qStar - qc0 s|

theorem fluxDeviationFunctional_def (qStar : ℝ) (h qc0 : ℝ → ℝ) (t : ℝ) :
    fluxDeviationFunctional qStar h qc0 t = ∫ s in (0 : ℝ)..t, h s * |qStar - qc0 s| := by rfl

/-- Open delayed-relay admissible graph $\mathcal{L}^\circ = ([0, q_*^+) \times \{0\}) \cup
((q_*^-, +\infty) \times \{1\})$. -/
def openRelayGraphSet (qStarMinus qStarPlus : ℝ) : Set (ℝ × ℝ) :=
  (Ico 0 qStarPlus ×ˢ ({0} : Set ℝ)) ∪ (Ioi qStarMinus ×ˢ ({1} : Set ℝ))

theorem openRelayGraphSet_def (qStarMinus qStarPlus : ℝ) :
    openRelayGraphSet qStarMinus qStarPlus =
      (Ico 0 qStarPlus ×ˢ ({0} : Set ℝ)) ∪ (Ioi qStarMinus ×ˢ ({1} : Set ℝ)) := by rfl

/-- Open delayed-relay lower threshold set $(\mathcal{T}_t^-)^\circ = \{\tau \in [0, t] :
\eta(\tau) \le q_*^-\}$. -/
def openLowerHistorySet (qStarMinus : ℝ) (η : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {τ ∈ Icc 0 t | η τ ≤ qStarMinus}

theorem openLowerHistorySet_def (qStarMinus : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    openLowerHistorySet qStarMinus η t = {τ ∈ Icc 0 t | η τ ≤ qStarMinus} := by rfl

/-- Open delayed-relay upper threshold set $(\mathcal{T}_t^+)^\circ = \{\tau \in [0, t] :
\eta(\tau) \ge q_*^+\}$. -/
def openUpperHistorySet (qStarPlus : ℝ) (η : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {τ ∈ Icc 0 t | qStarPlus ≤ η τ}

theorem openUpperHistorySet_def (qStarPlus : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    openUpperHistorySet qStarPlus η t = {τ ∈ Icc 0 t | qStarPlus ≤ η τ} := by rfl

end Papers.arxiv_2610_18242

end
