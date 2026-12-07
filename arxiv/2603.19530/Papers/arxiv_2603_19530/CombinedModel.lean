module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Cote, Andy Sun, "On Locational Marginal
   Emissions in Electricity Markets: A Two-Layered Dispatch Mechanism and Its Fundamental
   Theorems", arXiv:2603.19530v1, https://arxiv.org/abs/2603.19530v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_19530.DCOPF
public import TauCeti.Topology.PL.Map

import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.Optimization.LinearProgramming.TwoLevelLP
import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Combined Model Duality, LME/SCI Definitions, and Emissions Continuity

Formalization of the Combined Model, its exact Lagrangian dual, strong duality,
dual ray invariance, Locational Marginal Emissions,
Shadow Carbon Intensity, carbon accounts (Eqs. (31)–(34)), and
piecewise-affinity and continuity of the nodal emissions function from
`arXiv:2603.19530v1` (*On Locational Marginal Emissions in Electricity Markets: A Two-Layered
Dispatch Mechanism and Its Fundamental Theorems*):

1. **Combined Model Primal (Eq. (Combined Model), Eqs. (10)–(21))**:
   - `CombinedFeasible`, `CombinedOptimal`, `LexDCOPFOptimal`, and exact equivalences
     `exists_combinedFeasible_iff_dcopfOptimal` and `exists_combinedOptimal_iff_lexDCOPFOptimal`.
2. **Combined Model Dual (Eqs. (37)–(41))**:
   - `CombinedDual`, `CombinedDualFeasible`, `combinedDualObj`, `CombinedDualOptimal`.
   - `combined_duality_gap_eq`, `combined_weak_duality`, `combined_complementary_slackness_iff`,
     `combined_strong_duality_of_primalOptimal`, `combined_emissions_eq_dualObj_of_optimal`, and
     `combinedDualRayShift` / `combinedDualOptimal_rayShift`.
3. **Emissions Function, LMEs, SCI, Carbon Accounts & Proposition 1**:
   - `emissionsDomain`, `emissionsValue`, `nodalEmissions`, `nodalEmissionsDomain`, `classicalLME`,
     `extendedLME`, `shadowCarbonIntensity`, `loadCarbonAccount`, `genCarbonAccount`,
     `lineCarbonAccount`, and `nodalEmissions_piecewiseAffine_and_continuousOn`.

## Main declarations

- `Papers.arxiv_2603_19530.CombinedFeasible`, `Papers.arxiv_2603_19530.CombinedOptimal`,
  `Papers.arxiv_2603_19530.LexDCOPFOptimal`,
  `Papers.arxiv_2603_19530.exists_combinedFeasible_iff_dcopfOptimal`,
  `Papers.arxiv_2603_19530.exists_combinedOptimal_iff_lexDCOPFOptimal`.
- `Papers.arxiv_2603_19530.CombinedDual`, `Papers.arxiv_2603_19530.CombinedDualFeasible`,
  `Papers.arxiv_2603_19530.combinedDualObj`, `Papers.arxiv_2603_19530.CombinedDualOptimal`,
  `Papers.arxiv_2603_19530.combined_duality_gap_eq`,
  `Papers.arxiv_2603_19530.combined_weak_duality`,
  `Papers.arxiv_2603_19530.combined_complementary_slackness_iff`,
  `Papers.arxiv_2603_19530.combined_strong_duality_of_primalOptimal`,
  `Papers.arxiv_2603_19530.combined_emissions_eq_dualObj_of_optimal`,
  `Papers.arxiv_2603_19530.combinedDualRayShift`,
  `Papers.arxiv_2603_19530.combinedDualOptimal_rayShift`.
- `Papers.arxiv_2603_19530.emissionsDomain`, `Papers.arxiv_2603_19530.emissionsValue`,
  `Papers.arxiv_2603_19530.emissionsValue_eq_of_lexOptimal`,
  `Papers.arxiv_2603_19530.emissionsValue_eq_of_combinedOptimal`,
  `Papers.arxiv_2603_19530.nodalEmissions`, `Papers.arxiv_2603_19530.nodalEmissionsDomain`,
  `Papers.arxiv_2603_19530.classicalLME`, `Papers.arxiv_2603_19530.extendedLME`,
  `Papers.arxiv_2603_19530.shadowCarbonIntensity`, `Papers.arxiv_2603_19530.loadCarbonAccount`,
  `Papers.arxiv_2603_19530.genCarbonAccount`, `Papers.arxiv_2603_19530.lineCarbonAccount`,
  `Papers.arxiv_2603_19530.nodalEmissions_piecewiseAffine_and_continuousOn`.

## Source correspondence

- `managment_science_paper.tex` (`arXiv:2603.19530v1`):
  Section 2.2 (Eq. (Combined Model), Eqs. (10)–(21), Proposition 1), Sections 2.3–2.4
  (Definitions 1–2, Eqs. (31)–(34)), and Section 3.2 (Eqs. (37)–(41)).

## Formalization Notes

None.
-/

open scoped Matrix BigOperators

namespace Papers.arxiv_2603_19530

public section

/-! ### Combined Model Primal (Eq. (Combined Model), Eqs. (10)–(21)) -/

section LexPrimal
variable {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]

/-- Lexicographic (two-layered) DC-OPF optimality: `x` minimizes generation cost and, among all
cost-optimal dispatches, minimizes total carbon emissions `dcopfEmissions net x`. -/
def LexDCOPFOptimal (net : GridNetwork N G L) (load : N → ℝ) (x : DCOPFPrimal N G L) : Prop :=
  DCOPFOptimal net load x ∧
    ∀ x', DCOPFOptimal net load x' → dcopfEmissions net x ≤ dcopfEmissions net x'

lemma lexDCOPFOptimal_def (net : GridNetwork N G L) (load : N → ℝ) (x : DCOPFPrimal N G L) :
    LexDCOPFOptimal net load x = (DCOPFOptimal net load x ∧
      ∀ x', DCOPFOptimal net load x' → dcopfEmissions net x ≤ dcopfEmissions net x') := by rfl

@[grind =]
lemma lexDCOPFOptimal_iff (net : GridNetwork N G L) (load : N → ℝ) (x : DCOPFPrimal N G L) :
    LexDCOPFOptimal net load x ↔ (DCOPFOptimal net load x ∧
      ∀ x', DCOPFOptimal net load x' → dcopfEmissions net x ≤ dcopfEmissions net x') := by rfl

end LexPrimal

section CombinedPrimal
variable {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]

/-- Combined Model primal feasibility (Eqs. (10)–(21)): `x` is DC-OPF primal feasible,
`d` is DC-OPF dual feasible, and strong duality holds (`cᵀ P^G - dualObj ≤ 0`). -/
def CombinedFeasible (net : GridNetwork N G L) (load : N → ℝ)
    (x : DCOPFPrimal N G L) (d : DCOPFDual N G L) : Prop :=
  DCOPFFeasible net load x ∧ DCOPFDualFeasible net d ∧ dcopfCost net x - dcopfDualObj net load d ≤ 0

lemma combinedFeasible_def (net : GridNetwork N G L) (load : N → ℝ)
    (x : DCOPFPrimal N G L) (d : DCOPFDual N G L) :
    CombinedFeasible net load x d = (DCOPFFeasible net load x ∧ DCOPFDualFeasible net d ∧
      dcopfCost net x - dcopfDualObj net load d ≤ 0) := by rfl

@[grind =]
lemma combinedFeasible_iff (net : GridNetwork N G L) (load : N → ℝ)
    (x : DCOPFPrimal N G L) (d : DCOPFDual N G L) :
    CombinedFeasible net load x d ↔ (DCOPFFeasible net load x ∧ DCOPFDualFeasible net d ∧
      dcopfCost net x - dcopfDualObj net load d ≤ 0) := by rfl

/-- Combined Model primal optimality (Eq. (Combined Model)): `(x, d)` is Combined-Model feasible
and minimizes total carbon emissions `dcopfEmissions net x`. -/
def CombinedOptimal (net : GridNetwork N G L) (load : N → ℝ)
    (x : DCOPFPrimal N G L) (d : DCOPFDual N G L) : Prop :=
  CombinedFeasible net load x d ∧
    ∀ x' d', CombinedFeasible net load x' d' → dcopfEmissions net x ≤ dcopfEmissions net x'

lemma combinedOptimal_def (net : GridNetwork N G L) (load : N → ℝ)
    (x : DCOPFPrimal N G L) (d : DCOPFDual N G L) :
    CombinedOptimal net load x d = (CombinedFeasible net load x d ∧
      ∀ x' d', CombinedFeasible net load x' d' → dcopfEmissions net x ≤ dcopfEmissions net x') :=
  by rfl

@[grind =]
lemma combinedOptimal_iff (net : GridNetwork N G L) (load : N → ℝ)
    (x : DCOPFPrimal N G L) (d : DCOPFDual N G L) :
    CombinedOptimal net load x d ↔ (CombinedFeasible net load x d ∧
      ∀ x' d', CombinedFeasible net load x' d' → dcopfEmissions net x ≤ dcopfEmissions net x') :=
  by rfl

/-- Any Combined-Model feasible pair `(x, d)` attains zero DC-OPF duality gap. -/
theorem CombinedFeasible.dcopfCost_eq_dualObj {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} (h : CombinedFeasible net load x d) :
    dcopfCost net x = dcopfDualObj net load d :=
  le_antisymm (sub_nonpos.mp h.2.2) (dcopf_weak_duality h.1 h.2.1)

/-- The primal dispatch `x` in any Combined-Model feasible pair `(x, d)` is DC-OPF optimal. -/
theorem CombinedFeasible.dcopfOptimal {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} (h : CombinedFeasible net load x d) :
    DCOPFOptimal net load x :=
  dcopfOptimal_of_eq_dualObj h.1 h.2.1 h.dcopfCost_eq_dualObj

/-- The DC-OPF dual `d` in any Combined-Model feasible pair `(x, d)` is DC-OPF dual optimal. -/
theorem CombinedFeasible.dcopfDualOptimal {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} (h : CombinedFeasible net load x d) :
    DCOPFDualOptimal net load d :=
  dcopfDualOptimal_of_eq_cost h.1 h.2.1 h.dcopfCost_eq_dualObj

/-- A dispatch `x` extends to a Combined-Model feasible pair `(x, d)` iff `x` is DC-OPF optimal. -/
theorem exists_combinedFeasible_iff_dcopfOptimal {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} :
    (∃ d, CombinedFeasible net load x d) ↔ DCOPFOptimal net load x := by
  refine ⟨fun ⟨_, h⟩ ↦ h.dcopfOptimal, fun hx ↦ ?_⟩
  obtain ⟨d, hd, heq⟩ := dcopf_strong_duality_of_primalOptimal hx
  rw [dcopfOptimal_iff] at hx
  rw [dcopfDualOptimal_iff] at hd
  exact ⟨d, hx.1, hd.1, sub_nonpos.mpr heq.le⟩

/-- A dispatch `x` extends to a Combined-Model optimal pair `(x, d)` iff `x` is lexicographically
optimal for DC-OPF (`LexDCOPFOptimal`). -/
theorem exists_combinedOptimal_iff_lexDCOPFOptimal {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} :
    (∃ d, CombinedOptimal net load x d) ↔ LexDCOPFOptimal net load x := by
  constructor
  · rintro ⟨d, hf, hmin⟩
    refine ⟨hf.dcopfOptimal, fun x' hx' ↦ ?_⟩
    obtain ⟨d', hd'⟩ := exists_combinedFeasible_iff_dcopfOptimal.mpr hx'
    exact hmin x' d' hd'
  · rintro ⟨hx, hmin⟩
    obtain ⟨d, hd⟩ := exists_combinedFeasible_iff_dcopfOptimal.mpr hx
    exact ⟨d, hd, fun x' d' h' ↦ hmin x' h'.dcopfOptimal⟩

end CombinedPrimal

/-! ### Combined Model Dual (Eqs. (37)–(41)) and Duality Theory -/

/-- Exact Lagrangian dual variables of the Combined Model (Eq. (Combined Model)), pairing
primal-constraint multipliers `(pZ, pPi, pRhoPos, pRhoNeg, pGammaPos, pGammaNeg, pO)` with
dual-stationarity multipliers `(pPG, pF, pTheta)`. -/
@[ext]
structure CombinedDual (N G L : Type*) where
  /-- Multiplier `p_{z,l}` on KVL (Eq. (10)). -/
  pZ : L → ℝ
  /-- Multiplier `p_{π,i}` on nodal flow balance (Eq. (11)). -/
  pPi : N → ℝ
  /-- Multiplier `p^+_{ρ,l} ≤ 0` on upper line flow limit (Eq. (12)). -/
  pRhoPos : L → ℝ
  /-- Multiplier `p^-_{ρ,l} ≥ 0` on lower line flow limit (Eq. (13)). -/
  pRhoNeg : L → ℝ
  /-- Multiplier `p^+_{γ,g} ≤ 0` on generator upper limit. -/
  pGammaPos : G → ℝ
  /-- Multiplier `p^-_{γ,g} ≥ 0` on generator lower limit. -/
  pGammaNeg : G → ℝ
  /-- Multiplier `p_o ≤ 0` on the strong-duality constraint (Eq. (21)). -/
  pO : ℝ
  /-- Multiplier `p_{PG,g}` on DC-OPF dual generator stationarity. -/
  pPG : G → ℝ
  /-- Multiplier `p_{f,l}` on DC-OPF dual line stationarity. -/
  pF : L → ℝ
  /-- Multiplier `p_{θ,i}` on DC-OPF dual voltage-angle stationarity. -/
  pTheta : N → ℝ

section CombinedDualDefs
variable {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]

/-- Exact Lagrangian dual feasibility of the Combined Model (Eqs. (37)–(41) together
with stationarity with respect to the inner DC-OPF dual variables). -/
def CombinedDualFeasible (net : GridNetwork N G L) (load : N → ℝ)
    (p : CombinedDual N G L) : Prop :=
  (∀ g : G, net.sigma g - p.pPi (net.genBus g) - p.pGammaPos g - p.pGammaNeg g -
      p.pO * net.cost g = 0) ∧
    (∀ l : L, p.pPi (net.lineFrom l) - p.pPi (net.lineTo l) - p.pZ l -
      p.pRhoPos l - p.pRhoNeg l = 0) ∧
    (∀ i : N, (∑ l : L with net.lineFrom l = i, net.admittance l * p.pZ l) -
      (∑ l : L with net.lineTo l = i, net.admittance l * p.pZ l) = 0) ∧
    (∀ l : L, net.admittance l * (p.pTheta (net.lineFrom l) - p.pTheta (net.lineTo l)) -
      p.pF l = 0) ∧
    (∀ i : N, (∑ g : G with net.genBus g = i, p.pPG g) -
      (∑ l : L with net.lineFrom l = i, p.pF l) +
      (∑ l : L with net.lineTo l = i, p.pF l) - p.pO * load i = 0) ∧
    (∀ l : L, p.pRhoPos l ≤ 0) ∧ (∀ l : L, 0 ≤ p.pRhoNeg l) ∧
    (∀ g : G, p.pGammaPos g ≤ 0) ∧ (∀ g : G, 0 ≤ p.pGammaNeg g) ∧ (p.pO ≤ 0) ∧
    (∀ g : G, p.pO * net.pMax g ≤ p.pPG g) ∧ (∀ g : G, p.pPG g ≤ p.pO * net.pMin g) ∧
    (∀ l : L, p.pO * net.fMax l ≤ p.pF l) ∧ (∀ l : L, p.pF l ≤ -p.pO * net.fMax l)

lemma combinedDualFeasible_def (net : GridNetwork N G L) (load : N → ℝ) (p : CombinedDual N G L) :
    CombinedDualFeasible net load p =
      ((∀ g : G, net.sigma g - p.pPi (net.genBus g) - p.pGammaPos g - p.pGammaNeg g -
          p.pO * net.cost g = 0) ∧
        (∀ l : L, p.pPi (net.lineFrom l) - p.pPi (net.lineTo l) - p.pZ l -
          p.pRhoPos l - p.pRhoNeg l = 0) ∧
        (∀ i : N, (∑ l : L with net.lineFrom l = i, net.admittance l * p.pZ l) -
          (∑ l : L with net.lineTo l = i, net.admittance l * p.pZ l) = 0) ∧
        (∀ l : L, net.admittance l * (p.pTheta (net.lineFrom l) - p.pTheta (net.lineTo l)) -
          p.pF l = 0) ∧
        (∀ i : N, (∑ g : G with net.genBus g = i, p.pPG g) -
          (∑ l : L with net.lineFrom l = i, p.pF l) +
          (∑ l : L with net.lineTo l = i, p.pF l) - p.pO * load i = 0) ∧
        (∀ l : L, p.pRhoPos l ≤ 0) ∧ (∀ l : L, 0 ≤ p.pRhoNeg l) ∧
        (∀ g : G, p.pGammaPos g ≤ 0) ∧ (∀ g : G, 0 ≤ p.pGammaNeg g) ∧ (p.pO ≤ 0) ∧
        (∀ g : G, p.pO * net.pMax g ≤ p.pPG g) ∧ (∀ g : G, p.pPG g ≤ p.pO * net.pMin g) ∧
        (∀ l : L, p.pO * net.fMax l ≤ p.pF l) ∧ (∀ l : L, p.pF l ≤ -p.pO * net.fMax l)) :=
  by rfl

@[grind =]
lemma combinedDualFeasible_iff (net : GridNetwork N G L) (load : N → ℝ) (p : CombinedDual N G L) :
    CombinedDualFeasible net load p ↔
      ((∀ g : G, net.sigma g - p.pPi (net.genBus g) - p.pGammaPos g - p.pGammaNeg g -
          p.pO * net.cost g = 0) ∧
        (∀ l : L, p.pPi (net.lineFrom l) - p.pPi (net.lineTo l) - p.pZ l -
          p.pRhoPos l - p.pRhoNeg l = 0) ∧
        (∀ i : N, (∑ l : L with net.lineFrom l = i, net.admittance l * p.pZ l) -
          (∑ l : L with net.lineTo l = i, net.admittance l * p.pZ l) = 0) ∧
        (∀ l : L, net.admittance l * (p.pTheta (net.lineFrom l) - p.pTheta (net.lineTo l)) -
          p.pF l = 0) ∧
        (∀ i : N, (∑ g : G with net.genBus g = i, p.pPG g) -
          (∑ l : L with net.lineFrom l = i, p.pF l) +
          (∑ l : L with net.lineTo l = i, p.pF l) - p.pO * load i = 0) ∧
        (∀ l : L, p.pRhoPos l ≤ 0) ∧ (∀ l : L, 0 ≤ p.pRhoNeg l) ∧
        (∀ g : G, p.pGammaPos g ≤ 0) ∧ (∀ g : G, 0 ≤ p.pGammaNeg g) ∧ (p.pO ≤ 0) ∧
        (∀ g : G, p.pO * net.pMax g ≤ p.pPG g) ∧ (∀ g : G, p.pPG g ≤ p.pO * net.pMin g) ∧
        (∀ l : L, p.pO * net.fMax l ≤ p.pF l) ∧ (∀ l : L, p.pF l ≤ -p.pO * net.fMax l)) :=
  by rfl

end CombinedDualDefs

section CombinedDualObj
variable {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]

/-- Objective function of the Combined Model Lagrangian dual. -/
def combinedDualObj (net : GridNetwork N G L) (load : N → ℝ) (p : CombinedDual N G L) : ℝ :=
  (∑ i : N, p.pPi i * load i) + (∑ l : L, (p.pRhoPos l - p.pRhoNeg l) * net.fMax l) +
    (∑ g : G, p.pGammaPos g * net.pMax g) + (∑ g : G, p.pGammaNeg g * net.pMin g) +
    (∑ g : G, p.pPG g * net.cost g)

@[grind =]
lemma combinedDualObj_def (net : GridNetwork N G L) (load : N → ℝ) (p : CombinedDual N G L) :
    combinedDualObj net load p =
      (∑ i : N, p.pPi i * load i) + (∑ l : L, (p.pRhoPos l - p.pRhoNeg l) * net.fMax l) +
        (∑ g : G, p.pGammaPos g * net.pMax g) + (∑ g : G, p.pGammaNeg g * net.pMin g) +
        (∑ g : G, p.pPG g * net.cost g) := by rfl

end CombinedDualObj

section CombinedDualTheory
variable {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]

/-- Combined Model dual optimality: dual feasible and maximizes `combinedDualObj net load p`. -/
def CombinedDualOptimal (net : GridNetwork N G L) (load : N → ℝ) (p : CombinedDual N G L) : Prop :=
  CombinedDualFeasible net load p ∧
    ∀ p' : CombinedDual N G L, CombinedDualFeasible net load p' →
      combinedDualObj net load p' ≤ combinedDualObj net load p

lemma combinedDualOptimal_def (net : GridNetwork N G L) (load : N → ℝ) (p : CombinedDual N G L) :
    CombinedDualOptimal net load p = (CombinedDualFeasible net load p ∧
      ∀ p' : CombinedDual N G L, CombinedDualFeasible net load p' →
        combinedDualObj net load p' ≤ combinedDualObj net load p) := by rfl

@[grind =]
lemma combinedDualOptimal_iff (net : GridNetwork N G L) (load : N → ℝ) (p : CombinedDual N G L) :
    CombinedDualOptimal net load p ↔ (CombinedDualFeasible net load p ∧
      ∀ p' : CombinedDual N G L, CombinedDualFeasible net load p' →
        combinedDualObj net load p' ≤ combinedDualObj net load p) := by rfl

/-- Exact duality-gap identity for the Combined Model: `dcopfEmissions net x - combinedDualObj`
decomposes into the sum of eight nonnegative complementary-slackness pairings. -/
theorem combined_duality_gap_eq {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hxd : CombinedFeasible net load x d) (hp : CombinedDualFeasible net load p) :
    dcopfEmissions net x - combinedDualObj net load p =
      (∑ l : L, (-p.pRhoPos l) * (net.fMax l - x.flow l)) +
        (∑ l : L, p.pRhoNeg l * (x.flow l + net.fMax l)) +
        (∑ g : G, (-p.pGammaPos g) * (net.pMax g - x.gen g)) +
        (∑ g : G, p.pGammaNeg g * (x.gen g - net.pMin g)) +
        (∑ g : G, (-d.gammaPos g) * (p.pPG g - p.pO * net.pMax g)) +
        (∑ g : G, d.gammaNeg g * (p.pO * net.pMin g - p.pPG g)) +
        (∑ l : L, (-d.rhoPos l) * (p.pF l - p.pO * net.fMax l)) +
        (∑ l : L, d.rhoNeg l * (-p.pO * net.fMax l - p.pF l)) := by
  have hcost_eq : dcopfCost net x = dcopfDualObj net load d := hxd.dcopfCost_eq_dualObj
  rcases hxd with ⟨hx, hd, _⟩
  rw [dcopfFeasible_iff] at hx; rw [dcopfDualFeasible_iff] at hd
  rcases hx with ⟨hkvl, hfb, _, _, _, _⟩
  rcases hd with ⟨hdg, hdl, hda, _, _, _, _⟩
  rcases hp with ⟨hpg, hpf, hpv, hpkvl, hpfb, _, _, _, _, _, _, _, _, _⟩
  have hEm : dcopfEmissions net x = (∑ g : G, p.pPi (net.genBus g) * x.gen g) +
      (∑ g : G, p.pGammaPos g * x.gen g) + (∑ g : G, p.pGammaNeg g * x.gen g) +
      p.pO * dcopfCost net x := by
    simp only [dcopfEmissions_def, dcopfCost_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by linear_combination x.gen g * hpg g
  have hpPi_gen : ∑ g : G, p.pPi (net.genBus g) * x.gen g = (∑ i : N, p.pPi i * load i) +
      (∑ l : L, p.pRhoPos l * x.flow l) + ∑ l : L, p.pRhoNeg l * x.flow l := by
    have h1 : ∑ g : G, p.pPi (net.genBus g) * x.gen g = (∑ i : N, p.pPi i * load i) +
        ∑ l : L, (p.pPi (net.lineFrom l) - p.pPi (net.lineTo l)) * x.flow l := by
      rw [← sum_bus_gen_eq net.genBus p.pPi x.gen, ← sum_bus_line_diff, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by linear_combination p.pPi i * hfb i
    have h2 : ∑ l : L, p.pZ l * x.flow l = 0 := by
      have hk : ∑ l : L, p.pZ l * x.flow l =
          ∑ l : L, p.pZ l * (net.admittance l * (x.angle (net.lineFrom l) -
            x.angle (net.lineTo l))) :=
        Finset.sum_congr rfl fun l _ ↦ by rw [sub_eq_zero.mp (hkvl l)]
      rw [hk, sum_bus_line_kvl]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hpv i, mul_zero]
    have h3 : ∑ l : L, (p.pPi (net.lineFrom l) - p.pPi (net.lineTo l)) * x.flow l =
        (∑ l : L, p.pZ l * x.flow l) + (∑ l : L, p.pRhoPos l * x.flow l) +
          ∑ l : L, p.pRhoNeg l * x.flow l := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by linear_combination x.flow l * hpf l
    linarith
  have hpPG_cost : ∑ g : G, p.pPG g * net.cost g = p.pO * (∑ i : N, d.pi i * load i) +
      (∑ l : L, d.rhoPos l * p.pF l) + (∑ l : L, d.rhoNeg l * p.pF l) +
      (∑ g : G, d.gammaPos g * p.pPG g) + ∑ g : G, d.gammaNeg g * p.pPG g := by
    have h1 : ∑ g : G, p.pPG g * net.cost g = (∑ g : G, d.gammaPos g * p.pPG g) +
        (∑ g : G, d.gammaNeg g * p.pPG g) + ∑ g : G, d.pi (net.genBus g) * p.pPG g := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by linear_combination -p.pPG g * hdg g
    have h2 : ∑ g : G, d.pi (net.genBus g) * p.pPG g = p.pO * (∑ i : N, d.pi i * load i) +
        ∑ l : L, (d.pi (net.lineFrom l) - d.pi (net.lineTo l)) * p.pF l := by
      rw [← sum_bus_gen_eq net.genBus d.pi p.pPG, ← sum_bus_line_diff, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by linear_combination d.pi i * hpfb i
    have h3 : ∑ l : L, d.z l * p.pF l = 0 := by
      have hk : ∑ l : L, d.z l * p.pF l =
          ∑ l : L, d.z l * (net.admittance l * (p.pTheta (net.lineFrom l) -
            p.pTheta (net.lineTo l))) :=
        Finset.sum_congr rfl fun l _ ↦ by rw [sub_eq_zero.mp (hpkvl l)]
      rw [hk, sum_bus_line_kvl]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hda i, mul_zero]
    have h4 : ∑ l : L, (d.pi (net.lineFrom l) - d.pi (net.lineTo l)) * p.pF l =
        (∑ l : L, d.rhoPos l * p.pF l) + (∑ l : L, d.rhoNeg l * p.pF l) -
          ∑ l : L, d.z l * p.pF l := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by linear_combination -p.pF l * hdl l
    linarith
  rw [hEm, hpPi_gen, hcost_eq, dcopfDualObj_def, combinedDualObj_def, hpPG_cost]
  simp only [mul_add, mul_sub, sub_mul, neg_mul, mul_neg, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have e1 : ∑ l : L, p.pO * (d.rhoPos l * net.fMax l) = ∑ l : L, d.rhoPos l * (p.pO * net.fMax l) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have e2 : ∑ l : L, p.pO * (d.rhoNeg l * net.fMax l) = ∑ l : L, d.rhoNeg l * (p.pO * net.fMax l) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have e3 : ∑ g : G, p.pO * (d.gammaPos g * net.pMax g) =
      ∑ g : G, d.gammaPos g * (p.pO * net.pMax g) := Finset.sum_congr rfl fun _ _ ↦ by ring
  have e4 : ∑ g : G, p.pO * (d.gammaNeg g * net.pMin g) =
      ∑ g : G, d.gammaNeg g * (p.pO * net.pMin g) := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [e1, e2, e3, e4]; ring

/-- Weak duality for the Combined Model: `combinedDualObj net load p ≤ dcopfEmissions net x`. -/
theorem combined_weak_duality {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hxd : CombinedFeasible net load x d) (hp : CombinedDualFeasible net load p) :
    combinedDualObj net load p ≤ dcopfEmissions net x := by
  have hgap := combined_duality_gap_eq hxd hp
  rcases hxd with ⟨hx, hd, _⟩
  rw [dcopfFeasible_iff] at hx; rw [dcopfDualFeasible_iff] at hd
  have s1 : 0 ≤ ∑ l : L, (-p.pRhoPos l) * (net.fMax l - x.flow l) := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (neg_nonneg.mpr (hp.2.2.2.2.2.1 l)) (sub_nonneg.mpr (hx.2.2.1 l))
  have s2 : 0 ≤ ∑ l : L, p.pRhoNeg l * (x.flow l + net.fMax l) := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (hp.2.2.2.2.2.2.1 l) (by linarith [hx.2.2.2.1 l])
  have s3 : 0 ≤ ∑ g : G, (-p.pGammaPos g) * (net.pMax g - x.gen g) := Finset.sum_nonneg fun g _ ↦
    mul_nonneg (neg_nonneg.mpr (hp.2.2.2.2.2.2.2.1 g)) (sub_nonneg.mpr (hx.2.2.2.2.1 g))
  have s4 : 0 ≤ ∑ g : G, p.pGammaNeg g * (x.gen g - net.pMin g) := Finset.sum_nonneg fun g _ ↦
    mul_nonneg (hp.2.2.2.2.2.2.2.2.1 g) (sub_nonneg.mpr (hx.2.2.2.2.2 g))
  have s5 : 0 ≤ ∑ g : G, (-d.gammaPos g) * (p.pPG g - p.pO * net.pMax g) :=
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (neg_nonneg.mpr (hd.2.2.2.2.2.1 g))
      (sub_nonneg.mpr (hp.2.2.2.2.2.2.2.2.2.2.1 g))
  have s6 : 0 ≤ ∑ g : G, d.gammaNeg g * (p.pO * net.pMin g - p.pPG g) :=
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (hd.2.2.2.2.2.2 g)
      (sub_nonneg.mpr (hp.2.2.2.2.2.2.2.2.2.2.2.1 g))
  have s7 : 0 ≤ ∑ l : L, (-d.rhoPos l) * (p.pF l - p.pO * net.fMax l) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (neg_nonneg.mpr (hd.2.2.2.1 l))
      (sub_nonneg.mpr (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 l))
  have s8 : 0 ≤ ∑ l : L, d.rhoNeg l * (-p.pO * net.fMax l - p.pF l) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hd.2.2.2.2.1 l)
      (sub_nonneg.mpr (hp.2.2.2.2.2.2.2.2.2.2.2.2.2 l))
  linarith

private lemma nonneg_forall_eq_zero_of_sum_le_zero {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i : ι, f i ≤ 0) : ∀ i, f i = 0 := by
  have hs0 : ∑ i : ι, f i = 0 := le_antisymm hsum (Finset.sum_nonneg fun i _ ↦ hf i)
  exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hf j).mp hs0 i (Finset.mem_univ i)

/-- Complementary slackness characterization for Combined Model primal–dual optimality. -/
theorem combined_complementary_slackness_iff {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hxd : CombinedFeasible net load x d) (hp : CombinedDualFeasible net load p) :
    dcopfEmissions net x = combinedDualObj net load p ↔
      (∀ l : L, p.pRhoPos l * (net.fMax l - x.flow l) = 0) ∧
        (∀ l : L, p.pRhoNeg l * (x.flow l + net.fMax l) = 0) ∧
        (∀ g : G, p.pGammaPos g * (net.pMax g - x.gen g) = 0) ∧
        (∀ g : G, p.pGammaNeg g * (x.gen g - net.pMin g) = 0) ∧
        (∀ g : G, d.gammaPos g * (p.pPG g - p.pO * net.pMax g) = 0) ∧
        (∀ g : G, d.gammaNeg g * (p.pO * net.pMin g - p.pPG g) = 0) ∧
        (∀ l : L, d.rhoPos l * (p.pF l - p.pO * net.fMax l) = 0) ∧
        (∀ l : L, d.rhoNeg l * (-p.pO * net.fMax l - p.pF l) = 0) := by
  have hgap := combined_duality_gap_eq hxd hp
  rcases hxd with ⟨hx, hd, _⟩
  rw [dcopfFeasible_iff] at hx; rw [dcopfDualFeasible_iff] at hd
  have h1 : ∀ l : L, 0 ≤ (-p.pRhoPos l) * (net.fMax l - x.flow l) := fun l ↦
    mul_nonneg (neg_nonneg.mpr (hp.2.2.2.2.2.1 l)) (sub_nonneg.mpr (hx.2.2.1 l))
  have h2 : ∀ l : L, 0 ≤ p.pRhoNeg l * (x.flow l + net.fMax l) := fun l ↦
    mul_nonneg (hp.2.2.2.2.2.2.1 l) (by linarith [hx.2.2.2.1 l])
  have h3 : ∀ g : G, 0 ≤ (-p.pGammaPos g) * (net.pMax g - x.gen g) := fun g ↦
    mul_nonneg (neg_nonneg.mpr (hp.2.2.2.2.2.2.2.1 g)) (sub_nonneg.mpr (hx.2.2.2.2.1 g))
  have h4 : ∀ g : G, 0 ≤ p.pGammaNeg g * (x.gen g - net.pMin g) := fun g ↦
    mul_nonneg (hp.2.2.2.2.2.2.2.2.1 g) (sub_nonneg.mpr (hx.2.2.2.2.2 g))
  have h5 : ∀ g : G, 0 ≤ (-d.gammaPos g) * (p.pPG g - p.pO * net.pMax g) := fun g ↦
    mul_nonneg (neg_nonneg.mpr (hd.2.2.2.2.2.1 g)) (sub_nonneg.mpr (hp.2.2.2.2.2.2.2.2.2.2.1 g))
  have h6 : ∀ g : G, 0 ≤ d.gammaNeg g * (p.pO * net.pMin g - p.pPG g) := fun g ↦
    mul_nonneg (hd.2.2.2.2.2.2 g) (sub_nonneg.mpr (hp.2.2.2.2.2.2.2.2.2.2.2.1 g))
  have h7 : ∀ l : L, 0 ≤ (-d.rhoPos l) * (p.pF l - p.pO * net.fMax l) := fun l ↦
    mul_nonneg (neg_nonneg.mpr (hd.2.2.2.1 l)) (sub_nonneg.mpr (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 l))
  have h8 : ∀ l : L, 0 ≤ d.rhoNeg l * (-p.pO * net.fMax l - p.pF l) := fun l ↦
    mul_nonneg (hd.2.2.2.2.1 l) (sub_nonneg.mpr (hp.2.2.2.2.2.2.2.2.2.2.2.2.2 l))
  have s1 := Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ h1 l
  have s2 := Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ h2 l
  have s3 := Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ h3 g
  have s4 := Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ h4 g
  have s5 := Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ h5 g
  have s6 := Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ h6 g
  have s7 := Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ h7 l
  have s8 := Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ h8 l
  constructor
  · intro heq
    refine ⟨fun l ↦ ?_, nonneg_forall_eq_zero_of_sum_le_zero h2 (by linarith),
      fun g ↦ ?_, nonneg_forall_eq_zero_of_sum_le_zero h4 (by linarith),
      fun g ↦ ?_, nonneg_forall_eq_zero_of_sum_le_zero h6 (by linarith),
      fun l ↦ ?_, nonneg_forall_eq_zero_of_sum_le_zero h8 (by linarith)⟩
    · linarith [nonneg_forall_eq_zero_of_sum_le_zero h1 (by linarith) l]
    · linarith [nonneg_forall_eq_zero_of_sum_le_zero h3 (by linarith) g]
    · linarith [nonneg_forall_eq_zero_of_sum_le_zero h5 (by linarith) g]
    · linarith [nonneg_forall_eq_zero_of_sum_le_zero h7 (by linarith) l]
  · rintro ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
    have z1 : ∑ l : L, (-p.pRhoPos l) * (net.fMax l - x.flow l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [neg_mul, c1 l, neg_zero]
    have z2 : ∑ l : L, p.pRhoNeg l * (x.flow l + net.fMax l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ c2 l
    have z3 : ∑ g : G, (-p.pGammaPos g) * (net.pMax g - x.gen g) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by rw [neg_mul, c3 g, neg_zero]
    have z4 : ∑ g : G, p.pGammaNeg g * (x.gen g - net.pMin g) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ c4 g
    have z5 : ∑ g : G, (-d.gammaPos g) * (p.pPG g - p.pO * net.pMax g) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by rw [neg_mul, c5 g, neg_zero]
    have z6 : ∑ g : G, d.gammaNeg g * (p.pO * net.pMin g - p.pPG g) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ c6 g
    have z7 : ∑ l : L, (-d.rhoPos l) * (p.pF l - p.pO * net.fMax l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [neg_mul, c7 l, neg_zero]
    have z8 : ∑ l : L, d.rhoNeg l * (-p.pO * net.fMax l - p.pF l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ c8 l
    linarith

/-- Any Combined-Model feasible primal–dual triple with zero duality gap witnesses primal
optimality of `(x, d)`. -/
lemma combinedOptimal_of_eq_dualObj {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hxd : CombinedFeasible net load x d) (hp : CombinedDualFeasible net load p)
    (heq : dcopfEmissions net x = combinedDualObj net load p) : CombinedOptimal net load x d :=
  ⟨hxd, fun _ _ h' ↦ heq.trans_le (combined_weak_duality h' hp)⟩

/-- Any Combined-Model feasible primal–dual triple with zero duality gap witnesses dual optimality
of `p`. -/
lemma combinedDualOptimal_of_eq_emissions {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hxd : CombinedFeasible net load x d) (hp : CombinedDualFeasible net load p)
    (heq : dcopfEmissions net x = combinedDualObj net load p) : CombinedDualOptimal net load p :=
  ⟨hp, fun _ hp' ↦ (combined_weak_duality hxd hp').trans_eq heq⟩

end CombinedDualTheory

/-! #### Strong Duality via Unrestricted Inequality LP Reduction -/

section CombinedStrongDuality

private inductive CVar (N G L : Type*)
  | gen (g : G) | flow (l : L) | angle (i : N) | z (l : L) | pi (i : N)
  | rhoPos (l : L) | rhoNeg (l : L) | gammaPos (g : G) | gammaNeg (g : G)

private inductive EqRow (N G L : Type*)
  | kvl (l : L) | fb (i : N) | dGen (g : G) | dLine (l : L) | dAng (i : N)

private inductive IneqRow (G L : Type*)
  | fMax (l : L) | fMin (l : L) | pMax (g : G) | pMin (g : G)
  | dRhoPos (l : L) | dRhoNeg (l : L) | dGammaPos (g : G) | dGammaNeg (g : G) | opt

private def cVarEquiv (N G L : Type*) :
    CVar N G L ≃ G ⊕ L ⊕ N ⊕ L ⊕ N ⊕ L ⊕ L ⊕ G ⊕ G where
  toFun
    | .gen g => .inl g | .flow l => .inr (.inl l) | .angle i => .inr (.inr (.inl i))
    | .z l => .inr (.inr (.inr (.inl l))) | .pi i => .inr (.inr (.inr (.inr (.inl i))))
    | .rhoPos l => .inr (.inr (.inr (.inr (.inr (.inl l)))))
    | .rhoNeg l => .inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))
    | .gammaPos g => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))))
    | .gammaNeg g => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr g)))))))
  invFun
    | .inl g => .gen g | .inr (.inl l) => .flow l | .inr (.inr (.inl i)) => .angle i
    | .inr (.inr (.inr (.inl l))) => .z l | .inr (.inr (.inr (.inr (.inl i)))) => .pi i
    | .inr (.inr (.inr (.inr (.inr (.inl l))))) => .rhoPos l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))) => .rhoNeg l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))) => .gammaPos g
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr g))))))) => .gammaNeg g
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private def eqRowEquiv (N G L : Type*) : EqRow N G L ≃ L ⊕ N ⊕ G ⊕ L ⊕ N where
  toFun
    | .kvl l => .inl l | .fb i => .inr (.inl i) | .dGen g => .inr (.inr (.inl g))
    | .dLine l => .inr (.inr (.inr (.inl l))) | .dAng i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl l => .kvl l | .inr (.inl i) => .fb i | .inr (.inr (.inl g)) => .dGen g
    | .inr (.inr (.inr (.inl l))) => .dLine l | .inr (.inr (.inr (.inr i))) => .dAng i
  left_inv r := by cases r <;> rfl
  right_inv r := by rcases r with _ | _ | _ | _ | _ <;> rfl

private def ineqRowEquiv (G L : Type*) :
    IneqRow G L ≃ L ⊕ L ⊕ G ⊕ G ⊕ L ⊕ L ⊕ G ⊕ G ⊕ Unit where
  toFun
    | .fMax l => .inl l | .fMin l => .inr (.inl l) | .pMax g => .inr (.inr (.inl g))
    | .pMin g => .inr (.inr (.inr (.inl g))) | .dRhoPos l => .inr (.inr (.inr (.inr (.inl l))))
    | .dRhoNeg l => .inr (.inr (.inr (.inr (.inr (.inl l)))))
    | .dGammaPos g => .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
    | .dGammaNeg g => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))))
    | .opt => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
  invFun
    | .inl l => .fMax l | .inr (.inl l) => .fMin l | .inr (.inr (.inl g)) => .pMax g
    | .inr (.inr (.inr (.inl g))) => .pMin g | .inr (.inr (.inr (.inr (.inl l)))) => .dRhoPos l
    | .inr (.inr (.inr (.inr (.inr (.inl l))))) => .dRhoNeg l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => .dGammaPos g
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))) => .dGammaNeg g
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) => .opt
  left_inv r := by cases r <;> rfl
  right_inv r := by rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private local instance instFintypeIneqRow {G L : Type*} [Fintype G] [Fintype L] :
    Fintype (IneqRow G L) := Fintype.ofEquiv _ (ineqRowEquiv G L).symm

private lemma sum_ineqRow {G L : Type*} [Fintype G] [Fintype L] (f : IneqRow G L → ℝ) :
    ∑ r : IneqRow G L, f r = (∑ l : L, f (.fMax l)) + (∑ l : L, f (.fMin l)) +
      (∑ g : G, f (.pMax g)) + (∑ g : G, f (.pMin g)) + (∑ l : L, f (.dRhoPos l)) +
      (∑ l : L, f (.dRhoNeg l)) + (∑ g : G, f (.dGammaPos g)) +
      (∑ g : G, f (.dGammaNeg g)) + f .opt := by
  rw [Fintype.sum_equiv (ineqRowEquiv G L) f (f ∘ (ineqRowEquiv G L).symm) (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Function.comp_apply, ineqRowEquiv,
    Equiv.coe_fn_symm_mk]; ring

variable {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]

private local instance instFintypeCVar : Fintype (CVar N G L) :=
  Fintype.ofEquiv _ (cVarEquiv N G L).symm

private local instance instFintypeEqRow : Fintype (EqRow N G L) :=
  Fintype.ofEquiv _ (eqRowEquiv N G L).symm

private lemma sum_cVar (f : CVar N G L → ℝ) :
    ∑ v : CVar N G L, f v = (∑ g : G, f (.gen g)) + (∑ l : L, f (.flow l)) +
      (∑ i : N, f (.angle i)) + (∑ l : L, f (.z l)) + (∑ i : N, f (.pi i)) +
      (∑ l : L, f (.rhoPos l)) + (∑ l : L, f (.rhoNeg l)) + (∑ g : G, f (.gammaPos g)) +
      ∑ g : G, f (.gammaNeg g) := by
  rw [Fintype.sum_equiv (cVarEquiv N G L) f (f ∘ (cVarEquiv N G L).symm) (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Function.comp_apply, cVarEquiv, Equiv.coe_fn_symm_mk]; ring

private lemma sum_eqRow (f : EqRow N G L → ℝ) :
    ∑ r : EqRow N G L, f r = (∑ l : L, f (.kvl l)) + (∑ i : N, f (.fb i)) +
      (∑ g : G, f (.dGen g)) + (∑ l : L, f (.dLine l)) + ∑ i : N, f (.dAng i) := by
  rw [Fintype.sum_equiv (eqRowEquiv N G L) f (f ∘ (eqRowEquiv N G L).symm) (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Function.comp_apply, eqRowEquiv, Equiv.coe_fn_symm_mk]; ring

private lemma sum_ite_neg {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    (∑ a : α, if p a then -f a else 0) = -(∑ a : α, if p a then f a else 0) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private def eqMat [DecidableEq N] [DecidableEq G] [DecidableEq L] (net : GridNetwork N G L) :
    EqRow N G L → CVar N G L → ℝ
  | .kvl l, .flow l' => if l = l' then 1 else 0
  | .kvl l, .angle i => (if net.lineFrom l = i then -net.admittance l else 0) +
      (if net.lineTo l = i then net.admittance l else 0)
  | .fb i, .gen g => if net.genBus g = i then 1 else 0
  | .fb i, .flow l => (if net.lineFrom l = i then -1 else 0) + (if net.lineTo l = i then 1 else 0)
  | .dGen g, .gammaPos g' => if g = g' then 1 else 0
  | .dGen g, .gammaNeg g' => if g = g' then 1 else 0
  | .dGen g, .pi i => if net.genBus g = i then 1 else 0
  | .dLine l, .z l' => if l = l' then -1 else 0
  | .dLine l, .rhoPos l' => if l = l' then 1 else 0
  | .dLine l, .rhoNeg l' => if l = l' then 1 else 0
  | .dLine l, .pi i =>
      (if net.lineFrom l = i then -1 else 0) + (if net.lineTo l = i then 1 else 0)
  | .dAng i, .z l => (if net.lineFrom l = i then net.admittance l else 0) +
      (if net.lineTo l = i then -net.admittance l else 0)
  | _, _ => 0

private def ineqMat [DecidableEq G] [DecidableEq L] (net : GridNetwork N G L) (load : N → ℝ) :
    IneqRow G L → CVar N G L → ℝ
  | .fMax l, .flow l' => if l = l' then -1 else 0
  | .fMin l, .flow l' => if l = l' then 1 else 0
  | .pMax g, .gen g' => if g = g' then -1 else 0
  | .pMin g, .gen g' => if g = g' then 1 else 0
  | .dRhoPos l, .rhoPos l' => if l = l' then -1 else 0
  | .dRhoNeg l, .rhoNeg l' => if l = l' then 1 else 0
  | .dGammaPos g, .gammaPos g' => if g = g' then -1 else 0
  | .dGammaNeg g, .gammaNeg g' => if g = g' then 1 else 0
  | .opt, .gen g => -net.cost g
  | .opt, .pi i => load i
  | .opt, .rhoPos l => net.fMax l
  | .opt, .rhoNeg l => -net.fMax l
  | .opt, .gammaPos g => net.pMax g
  | .opt, .gammaNeg g => net.pMin g
  | _, _ => 0

private def eqRhs (net : GridNetwork N G L) (load : N → ℝ) : EqRow N G L → ℝ
  | .fb i => load i | .dGen g => net.cost g | _ => 0

private def ineqRhs (net : GridNetwork N G L) : IneqRow G L → ℝ
  | .fMax l => -net.fMax l | .fMin l => -net.fMax l
  | .pMax g => -net.pMax g | .pMin g => net.pMin g | _ => 0

private def cMat [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (load : N → ℝ) :
    Matrix ((Bool × EqRow N G L) ⊕ IneqRow G L) (CVar N G L) ℝ :=
  Matrix.of fun r v ↦ match r with
    | .inl (true, e) => eqMat net e v
    | .inl (false, e) => -eqMat net e v
    | .inr q => ineqMat net load q v

private def cRhs (net : GridNetwork N G L) (load : N → ℝ) :
    ((Bool × EqRow N G L) ⊕ IneqRow G L) → ℝ
  | .inl (true, e) => eqRhs net load e
  | .inl (false, e) => -eqRhs net load e
  | .inr q => ineqRhs net q

private def cCost (net : GridNetwork N G L) : CVar N G L → ℝ
  | .gen g => net.sigma g | _ => 0

private def cToVar (x : DCOPFPrimal N G L) (d : DCOPFDual N G L) : CVar N G L → ℝ
  | .gen g => x.gen g | .flow l => x.flow l | .angle i => x.angle i
  | .z l => d.z l | .pi i => d.pi i | .rhoPos l => d.rhoPos l
  | .rhoNeg l => d.rhoNeg l | .gammaPos g => d.gammaPos g | .gammaNeg g => d.gammaNeg g

private def varToPrimal (v : CVar N G L → ℝ) : DCOPFPrimal N G L :=
  ⟨fun g ↦ v (.gen g), fun l ↦ v (.flow l), fun i ↦ v (.angle i)⟩

private def varToDual (v : CVar N G L → ℝ) : DCOPFDual N G L :=
  ⟨fun l ↦ v (.z l), fun i ↦ v (.pi i), fun l ↦ v (.rhoPos l),
    fun l ↦ v (.rhoNeg l), fun g ↦ v (.gammaPos g), fun g ↦ v (.gammaNeg g)⟩

private def mulToCombinedDual (y : ((Bool × EqRow N G L) ⊕ IneqRow G L) → ℝ) :
    CombinedDual N G L where
  pZ l := y (.inl (true, .kvl l)) - y (.inl (false, .kvl l))
  pPi i := y (.inl (true, .fb i)) - y (.inl (false, .fb i))
  pRhoPos l := -y (.inr (.fMax l))
  pRhoNeg l := y (.inr (.fMin l))
  pGammaPos g := -y (.inr (.pMax g))
  pGammaNeg g := y (.inr (.pMin g))
  pO := -y (.inr .opt)
  pPG g := y (.inl (true, .dGen g)) - y (.inl (false, .dGen g))
  pF l := y (.inl (true, .dLine l)) - y (.inl (false, .dLine l))
  pTheta i := y (.inl (true, .dAng i)) - y (.inl (false, .dAng i))

private lemma cMat_primal_iff [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (load : N → ℝ) (v : CVar N G L → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (cMat net load) (cRhs net load) v ↔
      CombinedFeasible net load (varToPrimal v) (varToDual v) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, combinedFeasible_iff,
    dcopfFeasible_iff, dcopfDualFeasible_iff, dcopfCost_def, dcopfDualObj_def]
  have heq : ∀ e, ∑ u : CVar N G L, eqMat net e u * v u =
      match e with
      | .kvl l => v (.flow l) - net.admittance l *
          (v (.angle (net.lineFrom l)) - v (.angle (net.lineTo l)))
      | .fb i => (∑ g : G with net.genBus g = i, v (.gen g)) -
          (∑ l : L with net.lineFrom l = i, v (.flow l)) +
          ∑ l : L with net.lineTo l = i, v (.flow l)
      | .dGen g => v (.gammaPos g) + v (.gammaNeg g) + v (.pi (net.genBus g))
      | .dLine l => -v (.z l) + v (.rhoPos l) + v (.rhoNeg l) -
          v (.pi (net.lineFrom l)) + v (.pi (net.lineTo l))
      | .dAng i => (∑ l : L with net.lineFrom l = i, net.admittance l * v (.z l)) -
          ∑ l : L with net.lineTo l = i, net.admittance l * v (.z l) := fun e ↦ by
    rw [sum_cVar]; cases e <;>
      simp only [eqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add, add_mul,
        Finset.sum_add_distrib, ite_mul, one_mul, neg_mul, Fintype.sum_ite_eq,
        Finset.sum_filter, sum_ite_neg]
    all_goals ring
  have hineq : ∀ q, ∑ u : CVar N G L, ineqMat net load q u * v u =
      match q with
      | .fMax l => -v (.flow l) | .fMin l => v (.flow l)
      | .pMax g => -v (.gen g) | .pMin g => v (.gen g)
      | .dRhoPos l => -v (.rhoPos l) | .dRhoNeg l => v (.rhoNeg l)
      | .dGammaPos g => -v (.gammaPos g) | .dGammaNeg g => v (.gammaNeg g)
      | .opt => (∑ i : N, v (.pi i) * load i) +
          (∑ l : L, (v (.rhoPos l) - v (.rhoNeg l)) * net.fMax l) +
          (∑ g : G, v (.gammaPos g) * net.pMax g) + (∑ g : G, v (.gammaNeg g) * net.pMin g) -
          ∑ g : G, net.cost g * v (.gen g) := fun q ↦ by
    rw [sum_cVar]; cases q with
    | opt =>
      simp only [ineqMat, zero_mul, Finset.sum_const_zero, add_zero, neg_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      simp_rw [mul_comm (load _) _, mul_comm (net.fMax _) _, mul_comm (net.pMax _) _,
        mul_comm (net.pMin _) _]; ring
    | _ =>
      simp only [ineqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul, one_mul,
        neg_one_mul, Fintype.sum_ite_eq]
  have hmul : ∀ r, (cMat net load *ᵥ v) r = match r with
      | .inl (true, e) => ∑ u, eqMat net e u * v u
      | .inl (false, e) => -(∑ u, eqMat net e u * v u)
      | .inr q => ∑ u, ineqMat net load q u * v u := fun r ↦ by
    rcases r with ⟨b, e⟩ | q
    · cases b <;> simp [Matrix.mulVec, dotProduct, cMat, Finset.sum_neg_distrib]
    · rfl
  constructor
  · intro h
    have hE : ∀ e, ∑ u, eqMat net e u * v u = eqRhs net load e := fun e ↦ by
      have h1 := h (.inl (true, e)); have h2 := h (.inl (false, e))
      rw [hmul] at h1 h2; simp only [cRhs] at h1 h2; linarith
    have hI : ∀ q, ineqRhs net q ≤ ∑ u, ineqMat net load q u * v u := fun q ↦ by
      have h1 := h (.inr q); rw [hmul] at h1; simpa only [cRhs] using h1
    refine ⟨⟨fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩,
      ⟨fun g ↦ ?_, fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩, ?_⟩
    · have h1 := hE (.kvl l); rw [heq] at h1; simp only [eqRhs, varToPrimal] at h1 ⊢; linarith
    · have h1 := hE (.fb i); rw [heq] at h1; simp only [eqRhs, varToPrimal] at h1 ⊢; linarith
    · have h1 := hI (.fMax l); rw [hineq] at h1; simp only [ineqRhs, varToPrimal] at h1 ⊢; linarith
    · have h1 := hI (.fMin l); rw [hineq] at h1; simp only [ineqRhs, varToPrimal] at h1 ⊢; linarith
    · have h1 := hI (.pMax g); rw [hineq] at h1; simp only [ineqRhs, varToPrimal] at h1 ⊢; linarith
    · have h1 := hI (.pMin g); rw [hineq] at h1; simp only [ineqRhs, varToPrimal] at h1 ⊢; linarith
    · have h1 := hE (.dGen g); rw [heq] at h1; simp only [eqRhs, varToDual] at h1 ⊢; linarith
    · have h1 := hE (.dLine l); rw [heq] at h1; simp only [eqRhs, varToDual] at h1 ⊢; linarith
    · have h1 := hE (.dAng i); rw [heq] at h1; simp only [eqRhs, varToDual] at h1 ⊢; linarith
    · have h1 := hI (.dRhoPos l); rw [hineq] at h1; simp only [ineqRhs, varToDual] at h1 ⊢; linarith
    · have h1 := hI (.dRhoNeg l); rw [hineq] at h1; simp only [ineqRhs, varToDual] at h1 ⊢; linarith
    · have h1 := hI (.dGammaPos g); rw [hineq] at h1
      simp only [ineqRhs, varToDual] at h1 ⊢; linarith
    · have h1 := hI (.dGammaNeg g); rw [hineq] at h1
      simp only [ineqRhs, varToDual] at h1 ⊢; linarith
    · have h1 := hI .opt; rw [hineq] at h1
      simp only [ineqRhs, varToPrimal, varToDual] at h1 ⊢; linarith
  · rintro ⟨⟨hkvl, hfb, hfmax, hfmin, hpmax, hpmin⟩,
      ⟨hdg, hdl, hda, hdrp, hdrn, hdgp, hdgn⟩, hopt⟩ r
    simp only [varToPrimal] at hkvl hfb hfmax hfmin hpmax hpmin hopt
    simp only [varToDual] at hdg hdl hda hdrp hdrn hdgp hdgn hopt
    rw [hmul]
    rcases r with ⟨b, e⟩ | q
    · have hE : ∑ u, eqMat net e u * v u = eqRhs net load e := by
        rw [heq]; cases e with
        | kvl l => simp only [eqRhs]; linarith [hkvl l]
        | fb i => simp only [eqRhs]; linarith [hfb i]
        | dGen g => simp only [eqRhs]; linarith [hdg g]
        | dLine l => simp only [eqRhs]; linarith [hdl l]
        | dAng i => simp only [eqRhs]; linarith [hda i]
      cases b <;> simp only [cRhs, hE, le_refl]
    · dsimp only; rw [hineq]; cases q with
      | fMax l => simp only [cRhs, ineqRhs]; linarith [hfmax l]
      | fMin l => simp only [cRhs, ineqRhs]; linarith [hfmin l]
      | pMax g => simp only [cRhs, ineqRhs]; linarith [hpmax g]
      | pMin g => simp only [cRhs, ineqRhs]; linarith [hpmin g]
      | dRhoPos l => simp only [cRhs, ineqRhs]; linarith [hdrp l]
      | dRhoNeg l => simp only [cRhs, ineqRhs]; linarith [hdrn l]
      | dGammaPos g => simp only [cRhs, ineqRhs]; linarith [hdgp g]
      | dGammaNeg g => simp only [cRhs, ineqRhs]; linarith [hdgn g]
      | opt => simp only [cRhs, ineqRhs]; linarith

private lemma cMat_dual_of_feasible [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (load : N → ℝ) {y : ((Bool × EqRow N G L) ⊕ IneqRow G L) → ℝ}
    (hy : LinearProgramming.IsUnrestrictedIneqDualFeasible (cMat net load) (cCost net) y) :
    CombinedDualFeasible net load (mulToCombinedDual y) ∧
      combinedDualObj net load (mulToCombinedDual y) = cRhs net load ⬝ᵥ y := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff] at hy
  rcases hy with ⟨hAt, hy0⟩
  let q : EqRow N G L → ℝ := fun e ↦ y (.inl (true, e)) - y (.inl (false, e))
  have hcol : ∀ v, ((cMat net load)ᵀ *ᵥ y) v =
      (∑ e : EqRow N G L, eqMat net e v * q e) +
        ∑ r : IneqRow G L, ineqMat net load r v * y (.inr r) := fun v ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Fintype.sum_bool, Matrix.transpose_apply, cMat, Matrix.of_apply, q]; ring
  have hcol_eval : ∀ v, ((cMat net load)ᵀ *ᵥ y) v =
      match v with
      | .gen g => q (.fb (net.genBus g)) - y (.inr (.pMax g)) + y (.inr (.pMin g)) -
          net.cost g * y (.inr .opt)
      | .flow l => q (.kvl l) - q (.fb (net.lineFrom l)) + q (.fb (net.lineTo l)) -
          y (.inr (.fMax l)) + y (.inr (.fMin l))
      | .angle i => -(∑ l : L with net.lineFrom l = i, net.admittance l * q (.kvl l)) +
          ∑ l : L with net.lineTo l = i, net.admittance l * q (.kvl l)
      | .z l => -q (.dLine l) + net.admittance l * (q (.dAng (net.lineFrom l)) -
          q (.dAng (net.lineTo l)))
      | .pi i => (∑ g : G with net.genBus g = i, q (.dGen g)) -
          (∑ l : L with net.lineFrom l = i, q (.dLine l)) +
          (∑ l : L with net.lineTo l = i, q (.dLine l)) + load i * y (.inr .opt)
      | .rhoPos l => q (.dLine l) - y (.inr (.dRhoPos l)) + net.fMax l * y (.inr .opt)
      | .rhoNeg l => q (.dLine l) + y (.inr (.dRhoNeg l)) - net.fMax l * y (.inr .opt)
      | .gammaPos g => q (.dGen g) - y (.inr (.dGammaPos g)) + net.pMax g * y (.inr .opt)
      | .gammaNeg g => q (.dGen g) + y (.inr (.dGammaNeg g)) + net.pMin g * y (.inr .opt) := by
    intro v
    rw [hcol, sum_eqRow, sum_ineqRow]
    cases v <;>
      simp only [eqMat, ineqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add, add_mul,
        Finset.sum_add_distrib, ite_mul, one_mul, neg_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_filter, sum_ite_neg]
    all_goals ring
  refine ⟨⟨fun g ↦ ?_, fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun i ↦ ?_,
      fun l ↦ neg_nonpos.mpr (hy0 (.inr (.fMax l))), fun l ↦ hy0 (.inr (.fMin l)),
      fun g ↦ neg_nonpos.mpr (hy0 (.inr (.pMax g))), fun g ↦ hy0 (.inr (.pMin g)),
      neg_nonpos.mpr (hy0 (.inr .opt)), fun g ↦ ?_, fun g ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩, ?_⟩
  · have hg := congrFun hAt (.gen g); rw [hcol_eval] at hg
    simp only [mulToCombinedDual, cCost, q] at hg ⊢; linarith
  · have hl := congrFun hAt (.flow l); rw [hcol_eval] at hl
    simp only [mulToCombinedDual, cCost, q] at hl ⊢; linarith
  · have hi := congrFun hAt (.angle i); rw [hcol_eval] at hi
    simp only [mulToCombinedDual, cCost, q] at hi ⊢; linarith
  · have hl := congrFun hAt (.z l); rw [hcol_eval] at hl
    simp only [mulToCombinedDual, cCost, q] at hl ⊢; linarith
  · have hi := congrFun hAt (.pi i); rw [hcol_eval] at hi
    simp only [mulToCombinedDual, cCost, q] at hi ⊢; linarith
  · have hg := congrFun hAt (.gammaPos g); rw [hcol_eval] at hg
    have hnn := hy0 (.inr (.dGammaPos g))
    simp only [mulToCombinedDual, cCost, q] at hg ⊢; linarith
  · have hg := congrFun hAt (.gammaNeg g); rw [hcol_eval] at hg
    have hnn := hy0 (.inr (.dGammaNeg g))
    simp only [mulToCombinedDual, cCost, q] at hg ⊢; linarith
  · have hl := congrFun hAt (.rhoPos l); rw [hcol_eval] at hl
    have hnn := hy0 (.inr (.dRhoPos l))
    simp only [mulToCombinedDual, cCost, q] at hl ⊢; linarith
  · have hl := congrFun hAt (.rhoNeg l); rw [hcol_eval] at hl
    have hnn := hy0 (.inr (.dRhoNeg l))
    simp only [mulToCombinedDual, cCost, q] at hl ⊢; linarith
  · rw [combinedDualObj_def, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
    have hEqSum : ∑ e : EqRow N G L, ∑ b : Bool, cRhs net load (.inl (b, e)) * y (.inl (b, e)) =
        ∑ e : EqRow N G L, eqRhs net load e * q e :=
      Finset.sum_congr rfl fun e _ ↦ by simp only [Fintype.sum_bool, cRhs, q]; ring
    rw [hEqSum, sum_eqRow, sum_ineqRow]
    simp only [mulToCombinedDual, eqRhs, ineqRhs, cRhs, q, zero_mul, Finset.sum_const_zero,
      add_zero, mul_sub, sub_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    simp_rw [mul_comm _ (load _), mul_comm _ (net.fMax _), mul_comm _ (net.pMax _),
      mul_comm _ (net.pMin _), mul_comm _ (net.cost _)]; ring

/-- **Strong duality for the Combined Model**: every optimal Combined-Model primal solution `(x, d)`
admits an optimal Combined-Model dual `p` with zero duality gap
`dcopfEmissions net x = combinedDualObj net load p`. -/
theorem combined_strong_duality_of_primalOptimal [DecidableEq N] {net : GridNetwork N G L}
    {load : N → ℝ} {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hopt : CombinedOptimal net load x d) :
    ∃ p : CombinedDual N G L, CombinedDualOptimal net load p ∧
      dcopfEmissions net x = combinedDualObj net load p := by
  classical
  have hprim : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (cMat net load)
      (cRhs net load) (cCost net) (cToVar x d) := by
    refine ⟨(cMat_primal_iff net load (cToVar x d)).mpr hopt.1, fun v' hv' ↦ ?_⟩
    have hle := hopt.2 (varToPrimal v') (varToDual v') ((cMat_primal_iff net load v').mp hv')
    simpa only [dcopfEmissions_def, cCost, dotProduct, sum_cVar, zero_mul, Finset.sum_const_zero,
      add_zero, cToVar, varToPrimal] using hle
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal hprim
  obtain ⟨hp_feas, hp_obj⟩ := cMat_dual_of_feasible net load hy.isUnrestrictedIneqDualFeasible
  have hem_eq : dcopfEmissions net x = combinedDualObj net load (mulToCombinedDual y) := by
    rw [hp_obj, hEq]
    simp only [dcopfEmissions_def, cCost, dotProduct, sum_cVar, zero_mul, Finset.sum_const_zero,
      add_zero, cToVar]
  exact ⟨mulToCombinedDual y, combinedDualOptimal_of_eq_emissions hopt.1 hp_feas hem_eq, hem_eq⟩

/-- **Zero duality gap for arbitrary Combined Model optima**: any primal optimal pair `(x, d)`
and any dual optimal multiplier tuple `p` achieve equal primal and dual objectives. -/
theorem combined_emissions_eq_dualObj_of_optimal [DecidableEq N] {net : GridNetwork N G L}
    {load : N → ℝ} {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hxd : CombinedOptimal net load x d) (hp : CombinedDualOptimal net load p) :
    dcopfEmissions net x = combinedDualObj net load p := by
  obtain ⟨pStar, hpStar, hEq⟩ := combined_strong_duality_of_primalOptimal hxd
  have hle : combinedDualObj net load p ≤ dcopfEmissions net x := combined_weak_duality hxd.1 hp.1
  have hge : dcopfEmissions net x ≤ combinedDualObj net load p := hEq ▸ hp.2 pStar hpStar.1
  exact le_antisymm hge hle

end CombinedStrongDuality

/-! #### Dual Ray Shift -/

section DualRayShift
variable {N G L : Type*}

/-- Dual ray shift of a Combined-Model dual `p` along a primal–dual DC-OPF pair `(x, d)` by
scalar `lam`: shifts `pO ↦ pO + lam`, `(pPG, pF, pTheta)` by `+lam • (x.gen, x.flow, x.angle)`,
`pZ` by `+lam • d.z`, and `(pPi, pRhoPos, pRhoNeg, pGammaPos, pGammaNeg)` by `-lam • d`. -/
def combinedDualRayShift (x : DCOPFPrimal N G L) (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (lam : ℝ) : CombinedDual N G L where
  pZ l := p.pZ l + lam * d.z l
  pPi i := p.pPi i - lam * d.pi i
  pRhoPos l := p.pRhoPos l - lam * d.rhoPos l
  pRhoNeg l := p.pRhoNeg l - lam * d.rhoNeg l
  pGammaPos g := p.pGammaPos g - lam * d.gammaPos g
  pGammaNeg g := p.pGammaNeg g - lam * d.gammaNeg g
  pO := p.pO + lam
  pPG g := p.pPG g + lam * x.gen g
  pF l := p.pF l + lam * x.flow l
  pTheta i := p.pTheta i + lam * x.angle i

lemma combinedDualRayShift_def (x : DCOPFPrimal N G L) (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (lam : ℝ) :
    combinedDualRayShift x d p lam =
      ⟨fun l ↦ p.pZ l + lam * d.z l, fun i ↦ p.pPi i - lam * d.pi i,
        fun l ↦ p.pRhoPos l - lam * d.rhoPos l, fun l ↦ p.pRhoNeg l - lam * d.rhoNeg l,
        fun g ↦ p.pGammaPos g - lam * d.gammaPos g, fun g ↦ p.pGammaNeg g - lam * d.gammaNeg g,
        p.pO + lam, fun g ↦ p.pPG g + lam * x.gen g, fun l ↦ p.pF l + lam * x.flow l,
        fun i ↦ p.pTheta i + lam * x.angle i⟩ := by rfl

@[simp, grind =] lemma combinedDualRayShift_pZ (x : DCOPFPrimal N G L) (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (lam : ℝ) (l : L) :
    (combinedDualRayShift x d p lam).pZ l = p.pZ l + lam * d.z l := by rfl

@[simp, grind =] lemma combinedDualRayShift_pPi (x : DCOPFPrimal N G L) (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (lam : ℝ) (i : N) :
    (combinedDualRayShift x d p lam).pPi i = p.pPi i - lam * d.pi i := by rfl

@[simp, grind =] lemma combinedDualRayShift_pRhoPos (x : DCOPFPrimal N G L) (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (lam : ℝ) (l : L) :
    (combinedDualRayShift x d p lam).pRhoPos l = p.pRhoPos l - lam * d.rhoPos l := by rfl

@[simp, grind =] lemma combinedDualRayShift_pRhoNeg (x : DCOPFPrimal N G L) (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (lam : ℝ) (l : L) :
    (combinedDualRayShift x d p lam).pRhoNeg l = p.pRhoNeg l - lam * d.rhoNeg l := by rfl

@[simp, grind =] lemma combinedDualRayShift_pGammaPos (x : DCOPFPrimal N G L)
    (d : DCOPFDual N G L) (p : CombinedDual N G L) (lam : ℝ) (g : G) :
    (combinedDualRayShift x d p lam).pGammaPos g = p.pGammaPos g - lam * d.gammaPos g := by rfl

@[simp, grind =] lemma combinedDualRayShift_pGammaNeg (x : DCOPFPrimal N G L)
    (d : DCOPFDual N G L) (p : CombinedDual N G L) (lam : ℝ) (g : G) :
    (combinedDualRayShift x d p lam).pGammaNeg g = p.pGammaNeg g - lam * d.gammaNeg g := by rfl

@[simp, grind =] lemma combinedDualRayShift_pO (x : DCOPFPrimal N G L) (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (lam : ℝ) :
    (combinedDualRayShift x d p lam).pO = p.pO + lam := by rfl

@[simp, grind =] lemma combinedDualRayShift_pPG (x : DCOPFPrimal N G L) (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (lam : ℝ) (g : G) :
    (combinedDualRayShift x d p lam).pPG g = p.pPG g + lam * x.gen g := by rfl

@[simp, grind =] lemma combinedDualRayShift_pF (x : DCOPFPrimal N G L) (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (lam : ℝ) (l : L) :
    (combinedDualRayShift x d p lam).pF l = p.pF l + lam * x.flow l := by rfl

@[simp, grind =] lemma combinedDualRayShift_pTheta (x : DCOPFPrimal N G L) (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (lam : ℝ) (i : N) :
    (combinedDualRayShift x d p lam).pTheta i = p.pTheta i + lam * x.angle i := by rfl

/-- Shifting a Combined-Model dual feasible solution `p` by `lam ≤ 0` along a Combined-Model
feasible pair `(x, d)` preserves dual feasibility. -/
theorem combinedDualFeasible_rayShift [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L} {lam : ℝ}
    (hxd : CombinedFeasible net load x d) (hp : CombinedDualFeasible net load p)
    (hlam : lam ≤ 0) : CombinedDualFeasible net load (combinedDualRayShift x d p lam) := by
  rcases hxd with ⟨hx, hd, _⟩
  rw [dcopfFeasible_iff] at hx; rw [dcopfDualFeasible_iff] at hd
  rcases hx with ⟨hkvl, hfb, hfmax, hfmin, hpmax, hpmin⟩
  rcases hd with ⟨hdg, hdl, hda, hdrp, hdrn, hdgp, hdgn⟩
  rcases hp with ⟨hpg, hpf, hpv, hpkvl, hpfb, hprp, hprn, hpgp, hpgn, hpO,
    hppg1, hppg2, hpf1, hpf2⟩
  refine ⟨fun g ↦ ?_, fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun i ↦ ?_,
    fun l ↦ by simp only [combinedDualRayShift_pRhoPos]; nlinarith [hprp l, hdrp l],
    fun l ↦ by simp only [combinedDualRayShift_pRhoNeg]; nlinarith [hprn l, hdrn l],
    fun g ↦ by simp only [combinedDualRayShift_pGammaPos]; nlinarith [hpgp g, hdgp g],
    fun g ↦ by simp only [combinedDualRayShift_pGammaNeg]; nlinarith [hpgn g, hdgn g],
    by simp only [combinedDualRayShift_pO]; linarith,
    fun g ↦ by
      simp only [combinedDualRayShift_pO, combinedDualRayShift_pPG]; nlinarith [hppg1 g, hpmax g],
    fun g ↦ by
      simp only [combinedDualRayShift_pO, combinedDualRayShift_pPG]; nlinarith [hppg2 g, hpmin g],
    fun l ↦ by
      simp only [combinedDualRayShift_pO, combinedDualRayShift_pF]; nlinarith [hpf1 l, hfmax l],
    fun l ↦ by
      simp only [combinedDualRayShift_pO, combinedDualRayShift_pF]; nlinarith [hpf2 l, hfmin l]⟩
  · simp only [combinedDualRayShift_pPi, combinedDualRayShift_pGammaPos,
      combinedDualRayShift_pGammaNeg, combinedDualRayShift_pO]
    linear_combination hpg g + lam * hdg g
  · simp only [combinedDualRayShift_pPi, combinedDualRayShift_pZ,
      combinedDualRayShift_pRhoPos, combinedDualRayShift_pRhoNeg]
    linear_combination hpf l + lam * hdl l
  · have ha : ∑ l : L with net.lineFrom l = i, net.admittance l * (p.pZ l + lam * d.z l) =
        (∑ l : L with net.lineFrom l = i, net.admittance l * p.pZ l) +
          lam * ∑ l : L with net.lineFrom l = i, net.admittance l * d.z l := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hb : ∑ l : L with net.lineTo l = i, net.admittance l * (p.pZ l + lam * d.z l) =
        (∑ l : L with net.lineTo l = i, net.admittance l * p.pZ l) +
          lam * ∑ l : L with net.lineTo l = i, net.admittance l * d.z l := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [combinedDualRayShift_pZ, ha, hb]; linear_combination hpv i + lam * hda i
  · simp only [combinedDualRayShift_pTheta, combinedDualRayShift_pF]
    linear_combination hpkvl l + lam * hkvl l
  · simp only [combinedDualRayShift_pPG, combinedDualRayShift_pF, combinedDualRayShift_pO,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination hpfb i + lam * hfb i

/-- Shifting a Combined-Model dual `p` along any Combined-Model feasible pair `(x, d)` leaves
`combinedDualObj` invariant. -/
theorem combinedDualObj_rayShift [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load : N → ℝ} {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hxd : CombinedFeasible net load x d) (p : CombinedDual N G L) (lam : ℝ) :
    combinedDualObj net load (combinedDualRayShift x d p lam) = combinedDualObj net load p := by
  have hcost := hxd.dcopfCost_eq_dualObj
  rw [dcopfCost_def, dcopfDualObj_def] at hcost
  simp only [combinedDualObj_def, combinedDualRayShift_pPi, combinedDualRayShift_pRhoPos,
    combinedDualRayShift_pRhoNeg, combinedDualRayShift_pGammaPos, combinedDualRayShift_pGammaNeg,
    combinedDualRayShift_pPG]
  have s1 : ∑ i : N, (p.pPi i - lam * d.pi i) * load i =
      (∑ i : N, p.pPi i * load i) - lam * ∑ i : N, d.pi i * load i := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have s2 : ∑ l : L, (p.pRhoPos l - lam * d.rhoPos l - (p.pRhoNeg l - lam * d.rhoNeg l)) *
      net.fMax l = (∑ l : L, (p.pRhoPos l - p.pRhoNeg l) * net.fMax l) -
        lam * ∑ l : L, (d.rhoPos l - d.rhoNeg l) * net.fMax l := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have s3 : ∑ g : G, (p.pGammaPos g - lam * d.gammaPos g) * net.pMax g =
      (∑ g : G, p.pGammaPos g * net.pMax g) - lam * ∑ g : G, d.gammaPos g * net.pMax g := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have s4 : ∑ g : G, (p.pGammaNeg g - lam * d.gammaNeg g) * net.pMin g =
      (∑ g : G, p.pGammaNeg g * net.pMin g) - lam * ∑ g : G, d.gammaNeg g * net.pMin g := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have s5 : ∑ g : G, (p.pPG g + lam * x.gen g) * net.cost g =
      (∑ g : G, p.pPG g * net.cost g) + lam * ∑ g : G, net.cost g * x.gen g := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [s1, s2, s3, s4, s5]; linear_combination lam * hcost

end DualRayShift

/-! ### Emissions Function, LMEs, SCI, Carbon Accounts, and `Proposition 1` -/

section EmissionsAndLMEs

/-- Extended Locational Marginal Emissions (`Definition 2`): `LME_i = p_{π,i} + p_o * π_i`. -/
def extendedLME {N G L : Type*} (d : DCOPFDual N G L) (p : CombinedDual N G L) : N → ℝ :=
  fun i ↦ p.pPi i + p.pO * d.pi i

lemma extendedLME_def {N G L : Type*} (d : DCOPFDual N G L) (p : CombinedDual N G L) :
    extendedLME d p = fun i ↦ p.pPi i + p.pO * d.pi i := by rfl

@[simp, grind =] lemma extendedLME_apply {N G L : Type*} (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (i : N) : extendedLME d p i = p.pPi i + p.pO * d.pi i := by rfl

/-- Shadow Carbon Intensity on transmission lines:
`SCI_l = p^+_{ρ,l} - p^-_{ρ,l} + p_o * (ρ^+_l - ρ^-_l)`. -/
def shadowCarbonIntensity {N G L : Type*} (d : DCOPFDual N G L) (p : CombinedDual N G L) : L → ℝ :=
  fun l ↦ p.pRhoPos l - p.pRhoNeg l + p.pO * (d.rhoPos l - d.rhoNeg l)

lemma shadowCarbonIntensity_def {N G L : Type*} (d : DCOPFDual N G L) (p : CombinedDual N G L) :
    shadowCarbonIntensity d p =
      fun l ↦ p.pRhoPos l - p.pRhoNeg l + p.pO * (d.rhoPos l - d.rhoNeg l) := by rfl

@[simp, grind =] lemma shadowCarbonIntensity_apply {N G L : Type*} (d : DCOPFDual N G L)
    (p : CombinedDual N G L) (l : L) :
    shadowCarbonIntensity d p l =
      p.pRhoPos l - p.pRhoNeg l + p.pO * (d.rhoPos l - d.rhoNeg l) := by rfl

/-- **Dual ray invariance**: shifting an optimal Combined-Model dual `p` by `lam ≤ 0` along a
Combined-Model feasible pair `(x, d)` preserves dual optimality as well as `extendedLME` and
`shadowCarbonIntensity`. -/
theorem combinedDualOptimal_rayShift {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L} {lam : ℝ}
    (hxd : CombinedFeasible net load x d) (hp : CombinedDualOptimal net load p)
    (hlam : lam ≤ 0) :
    CombinedDualOptimal net load (combinedDualRayShift x d p lam) ∧
      extendedLME d (combinedDualRayShift x d p lam) = extendedLME d p ∧
      shadowCarbonIntensity d (combinedDualRayShift x d p lam) = shadowCarbonIntensity d p := by
  refine ⟨⟨combinedDualFeasible_rayShift hxd hp.1 hlam, fun p' hp' ↦ ?_⟩, ?_, ?_⟩
  · rw [combinedDualObj_rayShift hxd p lam]; exact hp.2 p' hp'
  · funext i; simp only [extendedLME_apply, combinedDualRayShift_pPi, combinedDualRayShift_pO]
    ring
  · funext l
    simp only [shadowCarbonIntensity_apply, combinedDualRayShift_pRhoPos,
      combinedDualRayShift_pRhoNeg, combinedDualRayShift_pO]; ring

/-- Nodal load carbon account `LME_i * P^D_i` (`Eq. (31)`). -/
def loadCarbonAccount {N : Type*} (lme load : N → ℝ) (i : N) : ℝ := lme i * load i

@[grind =] lemma loadCarbonAccount_def {N : Type*} (lme load : N → ℝ) (i : N) :
    loadCarbonAccount lme load i = lme i * load i := by rfl

/-- Generator carbon account `(σ_g - LME_{bus(g)}) * P^G_g` (`Eq. (32)`). -/
def genCarbonAccount {N G L : Type*} (net : GridNetwork N G L) (lme : N → ℝ) (pg : G → ℝ)
    (g : G) : ℝ := (net.sigma g - lme (net.genBus g)) * pg g

@[grind =] lemma genCarbonAccount_def {N G L : Type*} (net : GridNetwork N G L)
    (lme : N → ℝ) (pg : G → ℝ) (g : G) :
    genCarbonAccount net lme pg g = (net.sigma g - lme (net.genBus g)) * pg g := by rfl

/-- Transmission line carbon account `SCI_l * |f_l|` (`Eq. (34)`). -/
def lineCarbonAccount {L : Type*} (sci f : L → ℝ) (l : L) : ℝ := sci l * |f l|

@[grind =] lemma lineCarbonAccount_def {L : Type*} (sci f : L → ℝ) (l : L) :
    lineCarbonAccount sci f l = sci l * |f l| := by rfl

variable {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]

/-- Domain `D` of the system emissions function `E(P^D)`: nodal demand vectors admitting at least
one optimal DC-OPF dispatch. -/
def emissionsDomain (net : GridNetwork N G L) : Set (N → ℝ) :=
  { load | ∃ x, DCOPFOptimal net load x }

lemma emissionsDomain_def (net : GridNetwork N G L) :
    emissionsDomain net = { load | ∃ x, DCOPFOptimal net load x } := by rfl

@[grind =] lemma mem_emissionsDomain_iff (net : GridNetwork N G L) (load : N → ℝ) :
    load ∈ emissionsDomain net ↔ ∃ x, DCOPFOptimal net load x := by rfl

/-- Optimal system carbon emissions `E(P^D)` minimized over all cost-optimal DC-OPF dispatches
(`Eq. (Combined Model)`). -/
noncomputable def emissionsValue (net : GridNetwork N G L) (load : N → ℝ) : ℝ :=
  sInf { y | ∃ x, DCOPFOptimal net load x ∧ dcopfEmissions net x = y }

@[grind =] lemma emissionsValue_def (net : GridNetwork N G L) (load : N → ℝ) :
    emissionsValue net load =
      sInf { y | ∃ x, DCOPFOptimal net load x ∧ dcopfEmissions net x = y } := by rfl

/-- Any lexicographically optimal DC-OPF dispatch attains `emissionsValue net load`. -/
theorem emissionsValue_eq_of_lexOptimal {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} (hx : LexDCOPFOptimal net load x) :
    emissionsValue net load = dcopfEmissions net x :=
  IsLeast.csInf_eq ⟨⟨x, hx.1, rfl⟩, by rintro y ⟨x', hx', rfl⟩; exact hx.2 x' hx'⟩

/-- Any Combined-Model optimal pair `(x, d)` attains `emissionsValue net load`. -/
theorem emissionsValue_eq_of_combinedOptimal [Fintype N] {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} (h : CombinedOptimal net load x d) :
    emissionsValue net load = dcopfEmissions net x :=
  emissionsValue_eq_of_lexOptimal (exists_combinedOptimal_iff_lexDCOPFOptimal.mp ⟨d, h⟩)

/-- Nodal emissions function `f_i(α) = E(P^D + α e_i)` for demand perturbation `α` at node `i`. -/
noncomputable def nodalEmissions (net : GridNetwork N G L) (load : N → ℝ) (i : N) (α : ℝ) : ℝ :=
  emissionsValue net (load + α • Pi.single i 1)

@[grind =] lemma nodalEmissions_def (net : GridNetwork N G L) (load : N → ℝ)
    (i : N) (α : ℝ) :
    nodalEmissions net load i α = emissionsValue net (load + α • Pi.single i 1) := by rfl

/-- Domain `D_i` of the nodal emissions function `f_i`: scalars `α` such that
`load + α • Pi.single i 1 ∈ emissionsDomain net`. -/
def nodalEmissionsDomain (net : GridNetwork N G L) (load : N → ℝ) (i : N) : Set ℝ :=
  { α | load + α • Pi.single i 1 ∈ emissionsDomain net }

lemma nodalEmissionsDomain_def (net : GridNetwork N G L) (load : N → ℝ) (i : N) :
    nodalEmissionsDomain net load i = { α | load + α • Pi.single i 1 ∈ emissionsDomain net } :=
  by rfl

@[simp, grind =] lemma mem_nodalEmissionsDomain_iff (net : GridNetwork N G L) (load : N → ℝ)
    (i : N) (α : ℝ) :
    α ∈ nodalEmissionsDomain net load i ↔ load + α • Pi.single i 1 ∈ emissionsDomain net := by rfl

/-- Classical Locational Marginal Emissions (`Definition 1`): derivative `f_i'(0)` of the nodal
emissions function at zero demand perturbation. -/
noncomputable def classicalLME (net : GridNetwork N G L) (load : N → ℝ) (i : N) : ℝ :=
  deriv (nodalEmissions net load i) 0

@[grind =] lemma classicalLME_def (net : GridNetwork N G L) (load : N → ℝ) (i : N) :
    classicalLME net load i = deriv (nodalEmissions net load i) 0 := by rfl

end EmissionsAndLMEs

section NodalContinuity

private lemma exists_kvl_lin_eqs {N G L : Type*} [Finite L] (net : GridNetwork N G L) :
    ∃ (d : ℕ) (φ : Fin d → (L → ℝ) →ₗ[ℝ] ℝ), ∀ f : L → ℝ, (∀ k : Fin d, φ k f = 0) ↔
      ∃ θ : N → ℝ, ∀ l : L,
        net.admittance l * (θ (net.lineFrom l) - θ (net.lineTo l)) - f l = 0 := by
  have := Fintype.ofFinite L
  let kvlMap : (N → ℝ) →ₗ[ℝ] (L → ℝ) :=
    { toFun := fun θ l ↦ net.admittance l * (θ (net.lineFrom l) - θ (net.lineTo l))
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let W : Submodule ℝ (L → ℝ) := LinearMap.range kvlMap
  let b := Module.finBasis ℝ ((L → ℝ) ⧸ W)
  refine ⟨Module.finrank ℝ ((L → ℝ) ⧸ W), fun k ↦ (b.coord k).comp W.mkQ, fun f ↦ ?_⟩
  have hq0 : (∀ k, ((b.coord k).comp W.mkQ) f = 0) ↔ W.mkQ f = 0 :=
    ⟨fun hk ↦ b.repr.injective (by ext k; simpa using hk k), fun h0 k ↦ by simp [h0]⟩
  rw [hq0, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, fun l ↦ sub_eq_zero.mpr (congrFun hθ l)⟩,
    fun ⟨θ, hθ⟩ ↦ ⟨θ, funext fun l ↦ sub_eq_zero.mp (hθ l)⟩⟩

private lemma isBounded_nodalDCOPF_set {N G L : Type*} [Finite N] [Fintype G] [Fintype L]
    [DecidableEq N] (net : GridNetwork N G L) (load : N → ℝ) (i : N)
    {P : Set (ℝ × ((G ⊕ L) → ℝ))}
    (hP : ∀ α u, (α, u) ∈ P →
      ∃ θ : N → ℝ, DCOPFFeasible net (load + α • Pi.single i 1)
        ⟨fun g ↦ u (.inl g), fun l ↦ u (.inr l), θ⟩) :
    Bornology.IsBounded P := by
  have := Fintype.ofFinite N
  let M : ℝ := (∑ g : G, max |net.pMin g| |net.pMax g|) + ∑ l : L, |net.fMax l|
  let R : ℝ := M + |∑ j : N, load j|
  have hG_nn : 0 ≤ ∑ g : G, max |net.pMin g| |net.pMax g| :=
    Finset.sum_nonneg fun _ _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)
  have hL_nn : 0 ≤ ∑ l : L, |net.fMax l| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hR_nn : 0 ≤ R := add_nonneg (add_nonneg hG_nn hL_nn) (abs_nonneg _)
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ((G ⊕ L) → ℝ))]
  refine ⟨R, fun ⟨α, u⟩ hz ↦ ?_⟩
  obtain ⟨θ, hx⟩ := hP α u hz
  rw [dcopfFeasible_iff] at hx
  rcases hx with ⟨_, hfb, hfmax, hfmin, hpmax, hpmin⟩
  dsimp only at hfb hfmax hfmin hpmax hpmin
  have hpg_abs : ∀ g : G, |u (.inl g)| ≤ max |net.pMin g| |net.pMax g| := fun g ↦ by
    have h1 := neg_abs_le (net.pMin g)
    have h2 := le_abs_self (net.pMax g)
    have h3 : |net.pMin g| ≤ max |net.pMin g| |net.pMax g| := le_max_left _ _
    have h4 : |net.pMax g| ≤ max |net.pMin g| |net.pMax g| := le_max_right _ _
    exact abs_le.mpr ⟨by linarith [hpmin g], by linarith [hpmax g]⟩
  have hf_abs : ∀ l : L, |u (.inr l)| ≤ |net.fMax l| := fun l ↦ by
    have h1 := le_abs_self (net.fMax l)
    exact abs_le.mpr ⟨by linarith [hfmin l], by linarith [hfmax l]⟩
  have hα_eq : α = (∑ g : G, u (.inl g)) - ∑ j : N, load j := by
    have hsum_gen : ∑ j : N, (∑ g : G with net.genBus g = j, u (.inl g)) =
        ∑ g : G, u (.inl g) := by
      simpa only [one_mul] using sum_bus_gen_eq net.genBus (fun _ ↦ (1 : ℝ)) (fun g ↦ u (.inl g))
    have hsum_line : ∑ j : N, ((∑ l : L with net.lineFrom l = j, u (.inr l)) -
        (∑ l : L with net.lineTo l = j, u (.inr l))) = 0 := by
      have h := sum_bus_line_diff net.lineFrom net.lineTo (fun _ ↦ (1 : ℝ)) (fun l ↦ u (.inr l))
      simp only [one_mul, sub_self, zero_mul, Finset.sum_const_zero] at h; exact h
    have hsum_single : ∑ j : N, α * Pi.single (M := fun _ : N ↦ ℝ) i (1 : ℝ) j = α := by
      rw [← Finset.mul_sum]
      simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
    have hsum_fb : ∑ j : N, ((∑ g : G with net.genBus g = j, u (.inl g)) -
        ((∑ l : L with net.lineFrom l = j, u (.inr l)) -
          (∑ l : L with net.lineTo l = j, u (.inr l))) -
        (load j + α * Pi.single (M := fun _ : N ↦ ℝ) i (1 : ℝ) j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj := hfb j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj; linarith
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_gen, hsum_line,
      hsum_single] at hsum_fb
    linarith
  have hα_le : ‖α‖ ≤ R := by
    rw [Real.norm_eq_abs, hα_eq]
    have h1 : |∑ g : G, u (.inl g)| ≤ ∑ g : G, max |net.pMin g| |net.pMax g| :=
      (Finset.abs_sum_le_sum_abs (fun g ↦ u (.inl g)) Finset.univ).trans
        (Finset.sum_le_sum fun g _ ↦ hpg_abs g)
    have h2 := abs_sub (∑ g : G, u (.inl g)) (∑ j : N, load j)
    linarith
  have hu_le : ‖u‖ ≤ R := (pi_norm_le_iff_of_nonneg hR_nn).mpr fun k ↦ by
    rw [Real.norm_eq_abs]; cases k with
    | inl g =>
      have h1 : max |net.pMin g| |net.pMax g| ≤ ∑ g' : G, max |net.pMin g'| |net.pMax g'| :=
        Finset.single_le_sum (f := fun g' ↦ max |net.pMin g'| |net.pMax g'|)
          (fun _ _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)) (Finset.mem_univ g)
      linarith [hpg_abs g, abs_nonneg (∑ j : N, load j)]
    | inr l =>
      have h1 : |net.fMax l| ≤ ∑ l' : L, |net.fMax l'| :=
        Finset.single_le_sum (f := fun l' ↦ |net.fMax l'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ l)
      linarith [hf_abs l, abs_nonneg (∑ j : N, load j)]
  rw [Metric.mem_closedBall, dist_zero_right]
  exact max_le hα_le hu_le

/-- **Proposition 1**: for any grid network `net`, base demand `load`, and node `i`, the nodal
emissions function `nodalEmissions net load i` is piecewise affine (`TauCeti.IsPiecewiseAffineOn`)
and continuous on its domain `nodalEmissionsDomain net load i`. -/
theorem nodalEmissions_piecewiseAffine_and_continuousOn {N G L : Type*}
    [Finite N] [Fintype G] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (load : N → ℝ) (i : N) :
    TauCeti.IsPiecewiseAffineOn (nodalEmissions net load i) (nodalEmissionsDomain net load i) ∧
      ContinuousOn (nodalEmissions net load i) (nodalEmissionsDomain net load i) := by
  classical
  have := Fintype.ofFinite N
  obtain ⟨d, φ, hKVL_iff⟩ := exists_kvl_lin_eqs net
  let flowProj : (ℝ × ((G ⊕ L) → ℝ)) →ₗ[ℝ] (L → ℝ) :=
    { toFun := fun z l ↦ z.2 (.inr l), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let delta : N → ℝ := fun j ↦ if j = i then 1 else 0
  have hdelta : ∀ j : N, Pi.single (M := fun _ : N ↦ ℝ) i (1 : ℝ) j = delta j := fun j ↦ by
    simp only [Pi.single_apply, delta]
  let fbLin : N → (ℝ × ((G ⊕ L) → ℝ)) →ₗ[ℝ] ℝ := fun j ↦
    { toFun := fun z ↦ (∑ g : G with net.genBus g = j, z.2 (.inl g)) -
        (∑ l : L with net.lineFrom l = j, z.2 (.inr l)) +
        (∑ l : L with net.lineTo l = j, z.2 (.inr l)) - z.1 * delta j
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum, RingHom.id_apply]; ring }
  let cF : L → (ℝ × ((G ⊕ L) → ℝ)) →ₗ[ℝ] ℝ := fun l ↦
    { toFun := fun z ↦ z.2 (.inr l), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let cG : G → (ℝ × ((G ⊕ L) → ℝ)) →ₗ[ℝ] ℝ := fun g ↦
    { toFun := fun z ↦ z.2 (.inl g), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let F : (Fin d ⊕ Fin d ⊕ N ⊕ N ⊕ L ⊕ L ⊕ G ⊕ G) → (ℝ × ((G ⊕ L) → ℝ)) →ₗ[ℝ] ℝ
    | .inl k => (φ k).comp flowProj
    | .inr (.inl k) => -((φ k).comp flowProj)
    | .inr (.inr (.inl j)) => fbLin j
    | .inr (.inr (.inr (.inl j))) => -(fbLin j)
    | .inr (.inr (.inr (.inr (.inl l)))) => cF l
    | .inr (.inr (.inr (.inr (.inr (.inl l))))) => -(cF l)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => cG g
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr g)))))) => -(cG g)
  let rhs : (Fin d ⊕ Fin d ⊕ N ⊕ N ⊕ L ⊕ L ⊕ G ⊕ G) → ℝ
    | .inl _ => 0 | .inr (.inl _) => 0
    | .inr (.inr (.inl j)) => load j | .inr (.inr (.inr (.inl j))) => -load j
    | .inr (.inr (.inr (.inr (.inl l)))) => net.fMax l
    | .inr (.inr (.inr (.inr (.inr (.inl l))))) => net.fMax l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => net.pMax g
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr g)))))) => -net.pMin g
  let P : Set (ℝ × ((G ⊕ L) → ℝ)) := { z | ∀ r, F r z ≤ rhs r }
  have hP_iff : ∀ (α : ℝ) (u : (G ⊕ L) → ℝ), (α, u) ∈ P ↔
      ∃ θ : N → ℝ, DCOPFFeasible net (load + α • Pi.single i 1)
        ⟨fun g ↦ u (.inl g), fun l ↦ u (.inr l), θ⟩ := fun α u ↦ by
    constructor
    · intro hz
      have hkvl : ∀ k : Fin d, φ k (fun l ↦ u (.inr l)) = 0 := fun k ↦
        le_antisymm (by simpa [F, rhs, flowProj] using hz (.inl k))
          (by have h := hz (.inr (.inl k)); simp only [F, rhs, LinearMap.neg_apply,
                LinearMap.comp_apply, flowProj, LinearMap.coe_mk, AddHom.coe_mk] at h; linarith)
      obtain ⟨θ, hθ⟩ := (hKVL_iff (fun l ↦ u (.inr l))).mp hkvl
      refine ⟨θ, (dcopfFeasible_iff _ _ _).mpr ⟨hθ, fun j ↦ ?_,
        fun l ↦ by simpa [F, rhs, cF] using hz (.inr (.inr (.inr (.inr (.inl l))))),
        fun l ↦ ?_,
        fun g ↦ by simpa [F, rhs, cG] using hz (.inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))),
        fun g ↦ ?_⟩⟩
      · have h1 := hz (.inr (.inr (.inl j))); have h2 := hz (.inr (.inr (.inr (.inl j))))
        simp only [F, rhs, fbLin, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdelta]; linarith
      · have h := hz (.inr (.inr (.inr (.inr (.inr (.inl l))))))
        simp only [F, rhs, cF, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk] at h; linarith
      · have h := hz (.inr (.inr (.inr (.inr (.inr (.inr (.inr g)))))))
        simp only [F, rhs, cG, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk] at h; linarith
    · rintro ⟨θ, hx⟩ r
      rw [dcopfFeasible_iff] at hx
      rcases hx with ⟨hkvl, hfb, hfmax, hfmin, hpmax, hpmin⟩
      have hφ0 : ∀ k : Fin d, φ k (fun l ↦ u (.inr l)) = 0 :=
        (hKVL_iff (fun l ↦ u (.inr l))).mpr ⟨θ, hkvl⟩
      rcases r with k | k | j | j | l | l | g | g
      · simp only [F, rhs, flowProj, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        exact (hφ0 k).le
      · simp only [F, rhs, flowProj, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.coe_mk,
          AddHom.coe_mk]; linarith [hφ0 k]
      · have hj := hfb j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdelta] at hj
        simp only [F, rhs, fbLin, LinearMap.coe_mk, AddHom.coe_mk]; linarith
      · have hj := hfb j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdelta] at hj
        simp only [F, rhs, fbLin, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]; linarith
      · simpa [F, rhs, cF] using hfmax l
      · simp only [F, rhs, cF, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
        linarith [hfmin l]
      · simpa [F, rhs, cG] using hpmax g
      · simp only [F, rhs, cG, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
        linarith [hpmin g]
  have hbdd : Bornology.IsBounded P :=
    isBounded_nodalDCOPF_set net load i fun α u h ↦ (hP_iff α u).mp h
  let mkObj : (G → ℝ) → ((G ⊕ L) → ℝ) →ₗ[ℝ] ℝ := fun w ↦
    { toFun := fun u ↦ ∑ g : G, w g * u (.inl g)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let obj₁ := mkObj net.cost
  let obj₂ := mkObj net.sigma
  let D_P : Set ℝ := { α | ∃ u, (α, u) ∈ P }
  let v : ℝ → ℝ := fun α ↦ sInf { y | ∃ u, (α, u) ∈ P ∧ obj₁ u = y }
  let E : ℝ → ℝ := fun α ↦ sInf { y | ∃ u, (α, u) ∈ P ∧ obj₁ u = v α ∧ obj₂ u = y }
  have hP_closed : IsClosed P := by
    have hP_eq : P = ⋂ r, { z | F r z ≤ rhs r } := by ext z; simp [P]
    rw [hP_eq]
    exact isClosed_iInter fun r ↦ isClosed_le (F r).continuous_of_finiteDimensional continuous_const
  have hslice_compact : ∀ α : ℝ, IsCompact { u : (G ⊕ L) → ℝ | (α, u) ∈ P } := fun α ↦ by
    obtain ⟨C, hC⟩ := hbdd.exists_norm_le
    refine Metric.isCompact_of_isClosed_isBounded
      (hP_closed.preimage (continuous_const.prodMk continuous_id))
      ((Metric.isBounded_iff_subset_closedBall (0 : (G ⊕ L) → ℝ)).mpr ⟨max C 0, fun u hu ↦ ?_⟩)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_snd_le (α, u)).trans ((hC (α, u) hu).trans (le_max_left _ _))
  have hD_eq : nodalEmissionsDomain net load i = D_P := by
    ext α; rw [mem_nodalEmissionsDomain_iff, mem_emissionsDomain_iff]
    constructor
    · rintro ⟨x, hx⟩; rw [dcopfOptimal_iff] at hx
      exact ⟨Sum.elim x.gen x.flow, (hP_iff α _).mpr ⟨x.angle, by simpa [Sum.elim] using hx.1⟩⟩
    · rintro ⟨u₀, hu₀⟩
      obtain ⟨u, hu_mem, hu_min⟩ := (hslice_compact α).exists_isMinOn ⟨u₀, hu₀⟩
        obj₁.continuous_of_finiteDimensional.continuousOn
      obtain ⟨θ, hx⟩ := (hP_iff α u).mp hu_mem
      refine ⟨⟨fun g ↦ u (.inl g), fun l ↦ u (.inr l), θ⟩, (dcopfOptimal_iff _ _ _).mpr ⟨hx, ?_⟩⟩
      intro x' hx'
      have hu' : Sum.elim x'.gen x'.flow ∈ { u' | (α, u') ∈ P } :=
        (hP_iff α _).mpr ⟨x'.angle, by simpa [Sum.elim] using hx'⟩
      have hle : obj₁ u ≤ obj₁ (Sum.elim x'.gen x'.flow) := hu_min hu'
      simpa only [dcopfCost_def, obj₁, mkObj, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl] using
        hle
  have hE_eq : nodalEmissions net load i = E := funext fun α ↦ by
    rw [nodalEmissions_def, emissionsValue_def]
    refine congrArg sInf (Set.ext fun y ↦ ⟨?_, ?_⟩)
    · rintro ⟨x, hx, rfl⟩; rw [dcopfOptimal_iff] at hx
      let u : (G ⊕ L) → ℝ := Sum.elim x.gen x.flow
      have huP : (α, u) ∈ P := (hP_iff α u).mpr ⟨x.angle, by simpa [u, Sum.elim] using hx.1⟩
      have hleast : IsLeast { y' | ∃ u', (α, u') ∈ P ∧ obj₁ u' = y' } (obj₁ u) := by
        refine ⟨⟨u, huP, rfl⟩, ?_⟩
        rintro y' ⟨u', hu', rfl⟩
        obtain ⟨θ', hx'⟩ := (hP_iff α u').mp hu'
        simpa only [dcopfCost_def, obj₁, mkObj, LinearMap.coe_mk, AddHom.coe_mk, u,
          Sum.elim_inl] using hx.2 _ hx'
      exact ⟨u, huP, hleast.csInf_eq.symm, by simp [dcopfEmissions_def, obj₂, mkObj, u]⟩
    · rintro ⟨u, huP, hv, rfl⟩
      obtain ⟨θ, hx⟩ := (hP_iff α u).mp huP
      obtain ⟨uMin, _, huMin⟩ := (hslice_compact α).exists_isMinOn ⟨u, huP⟩
        obj₁.continuous_of_finiteDimensional.continuousOn
      have hbb : BddBelow { y' | ∃ u', (α, u') ∈ P ∧ obj₁ u' = y' } :=
        ⟨obj₁ uMin, by rintro _ ⟨u', hu', rfl⟩; exact huMin hu'⟩
      refine ⟨⟨fun g ↦ u (.inl g), fun l ↦ u (.inr l), θ⟩, (dcopfOptimal_iff _ _ _).mpr ⟨hx, ?_⟩,
        by simp [dcopfEmissions_def, obj₂, mkObj]⟩
      intro x' hx'
      have hu' : (α, Sum.elim x'.gen x'.flow) ∈ P :=
        (hP_iff α _).mpr ⟨x'.angle, by simpa [Sum.elim] using hx'⟩
      have hle : v α ≤ obj₁ (Sum.elim x'.gen x'.flow) := csInf_le hbb ⟨_, hu', rfl⟩
      rw [← hv] at hle
      simpa only [dcopfCost_def, obj₁, mkObj, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl] using
        hle
  rw [hE_eq, hD_eq]
  exact LinearProgramming.twoLevelPolyhedral_isPiecewiseAffineOn_and_continuousOn F rhs obj₁ obj₂
    hbdd

end NodalContinuity

end

end Papers.arxiv_2603_19530
