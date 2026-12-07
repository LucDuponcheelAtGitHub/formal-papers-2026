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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_19530.DCOPF

/-!
# Multi-Period Storage DC-OPF, Combined Storage Model, and Duality

Formalization of the multi-period DC Optimal Power Flow model with energy storage, the Combined
Storage Model, its exact
Lagrangian dual, weak duality, complementary slackness, and the
storage LME, SCI, and carbon-account definitions from `arXiv:2603.19530v1`
(*On Locational Marginal Emissions in Electricity Markets: A Two-Layered Dispatch Mechanism and
Its Fundamental Theorems*):

1. **Multi-Period Storage Grid & Storage DC-OPF**:
   `StorageGridNetwork`, `StorageDCOPFPrimal`, `StorageDCOPFDual`, `nextAlpha`, `storageCost`,
   `storageEmissions`, `StorageDCOPFFeasible`, `StorageDCOPFOptimal`, `StorageDCOPFDualFeasible`,
   `storageDCOPFDualObj`, and `StorageDCOPFDualOptimal`.
2. **Storage DC-OPF Duality & Abel Summation**:
   `sum_fin_soc_telescoping`, `sum_storage_pi_net_eq`, `storageDCOPF_duality_gap_eq`,
   `storageDCOPF_weak_duality`, `storageDCOPF_complementary_slackness_iff`,
   `storageDCOPFOptimal_of_eq_dualObj`, and `storageDCOPFDualOptimal_of_eq_cost`.
3. **Combined Storage Model & Dual**:
   `StorageCombinedFeasible`, `StorageCombinedOptimal`, `StorageCombinedDual`,
   `StorageCombinedDualFeasible`, `storageCombinedDualObj`, `StorageCombinedDualOptimal`,
   `storageCombined_duality_gap_eq`, `storageCombined_weak_duality`,
   `storageCombined_complementary_slackness_iff`, `storageCombinedOptimal_of_eq_dualObj`, and
   `storageCombinedDualOptimal_of_eq_emissions`.
4. **Storage LME, SCI, and Carbon Accounts**:
   `storageExtendedLME`, `storageSCI`, `storageLoadAccount`, `storageGenAccount`,
   `storageLineAccount`, and `storageUnitAccount`.

## Main declarations

- `Papers.arxiv_2603_19530.StorageGridNetwork`, `Papers.arxiv_2603_19530.StorageDCOPFPrimal`,
  `Papers.arxiv_2603_19530.StorageDCOPFDual`, `Papers.arxiv_2603_19530.nextAlpha`,
  `Papers.arxiv_2603_19530.storageCost`, `Papers.arxiv_2603_19530.storageEmissions`,
  `Papers.arxiv_2603_19530.StorageDCOPFFeasible`, `Papers.arxiv_2603_19530.StorageDCOPFOptimal`,
  `Papers.arxiv_2603_19530.StorageDCOPFDualFeasible`,
  `Papers.arxiv_2603_19530.storageDCOPFDualObj`,
  `Papers.arxiv_2603_19530.StorageDCOPFDualOptimal`.
- `Papers.arxiv_2603_19530.sum_fin_soc_telescoping`,
  `Papers.arxiv_2603_19530.sum_storage_pi_net_eq`,
  `Papers.arxiv_2603_19530.storageDCOPF_duality_gap_eq`,
  `Papers.arxiv_2603_19530.storageDCOPF_weak_duality`,
  `Papers.arxiv_2603_19530.storageDCOPF_complementary_slackness_iff`,
  `Papers.arxiv_2603_19530.storageDCOPFOptimal_of_eq_dualObj`,
  `Papers.arxiv_2603_19530.storageDCOPFDualOptimal_of_eq_cost`.
- `Papers.arxiv_2603_19530.StorageCombinedFeasible`,
  `Papers.arxiv_2603_19530.StorageCombinedOptimal`,
  `Papers.arxiv_2603_19530.StorageCombinedDual`,
  `Papers.arxiv_2603_19530.StorageCombinedDualFeasible`,
  `Papers.arxiv_2603_19530.storageCombinedDualObj`,
  `Papers.arxiv_2603_19530.StorageCombinedDualOptimal`,
  `Papers.arxiv_2603_19530.storageCombined_duality_gap_eq`,
  `Papers.arxiv_2603_19530.storageCombined_weak_duality`,
  `Papers.arxiv_2603_19530.storageCombined_complementary_slackness_iff`,
  `Papers.arxiv_2603_19530.storageCombinedOptimal_of_eq_dualObj`,
  `Papers.arxiv_2603_19530.storageCombinedDualOptimal_of_eq_emissions`.
- `Papers.arxiv_2603_19530.storageExtendedLME`, `Papers.arxiv_2603_19530.storageSCI`,
  `Papers.arxiv_2603_19530.storageLoadAccount`, `Papers.arxiv_2603_19530.storageGenAccount`,
  `Papers.arxiv_2603_19530.storageLineAccount`, `Papers.arxiv_2603_19530.storageUnitAccount`.

## Source correspondence

- `managment_science_paper.tex` (`arXiv:2603.19530v1`):
  Section 4 (Eq. (DCOPF Storage Model), Eqs. (64)–(67)), Appendix B (Eq. (Combined Storage Model),
  Eqs. (81)–(96), Eq. (Combined Storage Dual), Eqs. (110)–(111)).

## Formalization Notes

- In Eq. (Combined Storage Dual) (Appendix B of `arXiv:2603.19530v1`), the strong-duality
  multiplier `p_o` appears with opposite sign in the stationarity equation and dual-side variable
  bounds relative to Eq. (39). Under the unified sign convention `p_o ≤ 0` matching
  Eq. (39), the exact Lagrangian dual of Eq. (Combined Storage Model) satisfies
  `σ_g - p_{π,bus(g),t} - p^+_{γ,g,t} - p^-_{γ,g,t} - p_o c_g = 0`,
  `p_o P^{max}_{g,t} ≤ p_{PG,g,t} ≤ p_o P^{min}_{g,t}`,
  `p_o f^{max}_l ≤ p_{f,l,t} ≤ -p_o f^{max}_l`, `p_o E^{max}_s ≤ p_{E,s,t+1} ≤ 0`, and
  `p^+_{PS,s,t}, p^-_{PS,s,t} ≤ 0`.
- Over a finite horizon `Fin H`, initial state-of-charge `E_{s, 0} = 0` and terminal dual condition
  `α_{s, H} = 0` (encoded via `nextAlpha`) match the telescoping in Appendix B and the horizon
  initialization in Section 5.4.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2603_19530

/-! ### Multi-Period Storage Grid Network and Storage DC-OPF (Eq. (DCOPF Storage Model)) -/

/-- Multi-period power grid network with time-varying generator capacity limits and dispatchable
energy storage units over an `H`-period horizon. -/
@[ext]
structure StorageGridNetwork (N G L S : Type*) (H : ℕ) where
  /-- Bus hosting each generator `g`. -/
  genBus : G → N
  /-- Sending (origin) bus of transmission line `l`. -/
  lineFrom : L → N
  /-- Receiving (destination) bus of transmission line `l`. -/
  lineTo : L → N
  /-- Susceptance `B_l` of transmission line `l`. -/
  admittance : L → ℝ
  /-- Symmetric thermal flow limit `f^{max}_l` of line `l`. -/
  fMax : L → ℝ
  /-- Time-indexed minimum generation output `P^{min}_{g,t}` of generator `g`. -/
  pMin : G → Fin H → ℝ
  /-- Time-indexed maximum generation output `P^{max}_{g,t}` of generator `g`. -/
  pMax : G → Fin H → ℝ
  /-- Unit production cost `c_g` of generator `g`. -/
  cost : G → ℝ
  /-- Unit carbon emission rate `σ_g` of generator `g`. -/
  sigma : G → ℝ
  /-- Bus hosting each storage unit `s`. -/
  storBus : S → N
  /-- Maximum state-of-charge `E^{max}_s` of storage unit `s`. -/
  eMax : S → ℝ
  /-- Charging/discharging efficiency parameter `η`. -/
  eta : ℝ
  /-- Strict positivity `0 < η` of storage efficiency, guarding `η⁻¹` in discharging dynamics. -/
  eta_pos : 0 < eta

/-- Primal decision variables `(P^G, f, θ, P^{S+}, P^{S-}, E)` for the `H`-period storage DC-OPF
problem, with state-of-charge `soc : S → Fin (H + 1) → ℝ` initialized at `t = 0`. -/
@[ext]
structure StorageDCOPFPrimal (N G L S : Type*) (H : ℕ) where
  /-- Generator active power dispatches `P^G_{g,t}`. -/
  gen : G → Fin H → ℝ
  /-- Line active power flows `f_{l,t}`. -/
  flow : L → Fin H → ℝ
  /-- Nodal voltage phase angles `θ_{i,t}`. -/
  angle : N → Fin H → ℝ
  /-- Storage charging rates `P^{S+}_{s,t} ≥ 0`. -/
  charge : S → Fin H → ℝ
  /-- Storage discharging rates `P^{S-}_{s,t} ≥ 0`. -/
  discharge : S → Fin H → ℝ
  /-- Storage state-of-charge trajectory `E_{s,t}` for `t : Fin (H + 1)`. -/
  soc : S → Fin (H + 1) → ℝ

/-- Lagrangian dual variables `(z, π, ρ⁺, ρ⁻, γ⁺, γ⁻, α, β⁺, β⁻, τ⁺, τ⁻)` for the `H`-period
storage DC-OPF problem. -/
@[ext]
structure StorageDCOPFDual (N G L S : Type*) (H : ℕ) where
  /-- KVL constraint multipliers `z_{l,t}`. -/
  z : L → Fin H → ℝ
  /-- Nodal power balance multipliers `π_{i,t}` (LMPs). -/
  pi : N → Fin H → ℝ
  /-- Forward line thermal limit multipliers `ρ^+_{l,t} ≤ 0`. -/
  rhoPos : L → Fin H → ℝ
  /-- Backward line thermal limit multipliers `ρ^-_{l,t} ≥ 0`. -/
  rhoNeg : L → Fin H → ℝ
  /-- Generator upper limit multipliers `γ^+_{g,t} ≤ 0`. -/
  gammaPos : G → Fin H → ℝ
  /-- Generator lower limit multipliers `γ^-_{g,t} ≥ 0`. -/
  gammaNeg : G → Fin H → ℝ
  /-- State-of-charge linking multipliers `α_{s,t}` (with terminal convention `α_{s,H} = 0`). -/
  alpha : S → Fin H → ℝ
  /-- State-of-charge upper limit multipliers `β^+_{s,t} ≤ 0`. -/
  betaPos : S → Fin H → ℝ
  /-- State-of-charge lower limit multipliers `β^-_{s,t} ≥ 0`. -/
  betaNeg : S → Fin H → ℝ
  /-- Charging nonnegativity multipliers `τ^+_{s,t} ≥ 0`. -/
  tauPos : S → Fin H → ℝ
  /-- Discharging nonnegativity multipliers `τ^-_{s,t} ≥ 0`. -/
  tauNeg : S → Fin H → ℝ

/-- Forward-shifted state-of-charge linking multiplier `α_{s, t+1}` with zero terminal boundary
condition `α_{s, H} = 0` at the end of the `H`-period horizon. -/
def nextAlpha {S : Type*} {H : ℕ} (a : S → Fin H → ℝ) (s : S) (t : Fin H) : ℝ :=
  if h : t.val + 1 < H then a s ⟨t.val + 1, h⟩ else 0

@[grind =]
lemma nextAlpha_def {S : Type*} {H : ℕ} (a : S → Fin H → ℝ) (s : S) (t : Fin H) :
    nextAlpha a s t = if h : t.val + 1 < H then a s ⟨t.val + 1, h⟩ else 0 := by rfl

/-- Evaluation of `nextAlpha` at a non-terminal period `k.castSucc : Fin (n + 1)`. -/
lemma nextAlpha_castSucc {S : Type*} {n : ℕ} (a : S → Fin (n + 1) → ℝ) (s : S) (k : Fin n) :
    nextAlpha a s k.castSucc = a s k.succ := by
  rw [nextAlpha_def]
  split_ifs with h
  · rfl
  · exact absurd (Nat.succ_lt_succ k.isLt) h

/-- Evaluation of `nextAlpha` at the final period `Fin.last n : Fin (n + 1)`. -/
lemma nextAlpha_last {S : Type*} {n : ℕ} (a : S → Fin (n + 1) → ℝ) (s : S) :
    nextAlpha a s (Fin.last n) = 0 := by
  simp [nextAlpha_def]

section StorageObjDefs
variable {N G L S : Type*} {H : ℕ}

/-- Total multi-period generation cost `∑ t, ∑ g, c_g * P^G_{g,t}`. -/
def storageCost [Fintype G]
    (net : StorageGridNetwork N G L S H) (x : StorageDCOPFPrimal N G L S H) : ℝ :=
  ∑ t : Fin H, ∑ g : G, net.cost g * x.gen g t

@[grind =]
lemma storageCost_def [Fintype G]
    (net : StorageGridNetwork N G L S H) (x : StorageDCOPFPrimal N G L S H) :
    storageCost net x = ∑ t : Fin H, ∑ g : G, net.cost g * x.gen g t := by rfl

/-- Total multi-period carbon emissions `∑ t, ∑ g, σ_g * P^G_{g,t}`. -/
def storageEmissions [Fintype G]
    (net : StorageGridNetwork N G L S H) (x : StorageDCOPFPrimal N G L S H) : ℝ :=
  ∑ t : Fin H, ∑ g : G, net.sigma g * x.gen g t

@[grind =]
lemma storageEmissions_def [Fintype G]
    (net : StorageGridNetwork N G L S H) (x : StorageDCOPFPrimal N G L S H) :
    storageEmissions net x = ∑ t : Fin H, ∑ g : G, net.sigma g * x.gen g t := by rfl

/-- Multi-period storage DC-OPF primal feasibility (`Eq. (DCOPF Storage Model)`, `Eqs. (64)–(67)`,
`Eq. (89)`) at nodal load profile `load` with initial state-of-charge `E_{s, 0} = 0`. -/
def StorageDCOPFFeasible [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) : Prop :=
  (∀ l t, net.admittance l * (x.angle (net.lineFrom l) t - x.angle (net.lineTo l) t) -
      x.flow l t = 0) ∧
    (∀ i t, (∑ g : G with net.genBus g = i, x.gen g t) -
      (∑ l : L with net.lineFrom l = i, x.flow l t) +
      (∑ l : L with net.lineTo l = i, x.flow l t) -
      (∑ s : S with net.storBus s = i, (x.charge s t - x.discharge s t)) - load i t = 0) ∧
    (∀ l t, x.flow l t ≤ net.fMax l) ∧
    (∀ l t, -net.fMax l ≤ x.flow l t) ∧
    (∀ g t, x.gen g t ≤ net.pMax g t) ∧
    (∀ g t, net.pMin g t ≤ x.gen g t) ∧
    (∀ s, x.soc s 0 = 0) ∧
    (∀ s (t : Fin H), 0 ≤ x.soc s t.succ) ∧
    (∀ s (t : Fin H), x.soc s t.succ ≤ net.eMax s) ∧
    (∀ s (t : Fin H), x.soc s t.castSucc + net.eta * x.charge s t -
      net.eta⁻¹ * x.discharge s t - x.soc s t.succ = 0) ∧
    (∀ s t, 0 ≤ x.charge s t) ∧
    (∀ s t, 0 ≤ x.discharge s t)

@[grind =]
lemma storageDCOPFFeasible_iff [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) :
    StorageDCOPFFeasible net load x ↔
      ((∀ l t, net.admittance l * (x.angle (net.lineFrom l) t - x.angle (net.lineTo l) t) -
          x.flow l t = 0) ∧
        (∀ i t, (∑ g : G with net.genBus g = i, x.gen g t) -
          (∑ l : L with net.lineFrom l = i, x.flow l t) +
          (∑ l : L with net.lineTo l = i, x.flow l t) -
          (∑ s : S with net.storBus s = i, (x.charge s t - x.discharge s t)) - load i t = 0) ∧
        (∀ l t, x.flow l t ≤ net.fMax l) ∧
        (∀ l t, -net.fMax l ≤ x.flow l t) ∧
        (∀ g t, x.gen g t ≤ net.pMax g t) ∧
        (∀ g t, net.pMin g t ≤ x.gen g t) ∧
        (∀ s, x.soc s 0 = 0) ∧
        (∀ s (t : Fin H), 0 ≤ x.soc s t.succ) ∧
        (∀ s (t : Fin H), x.soc s t.succ ≤ net.eMax s) ∧
        (∀ s (t : Fin H), x.soc s t.castSucc + net.eta * x.charge s t -
          net.eta⁻¹ * x.discharge s t - x.soc s t.succ = 0) ∧
        (∀ s t, 0 ≤ x.charge s t) ∧
        (∀ s t, 0 ≤ x.discharge s t)) := by rfl

/-- Multi-period storage DC-OPF primal optimality: feasible and minimizes `storageCost net x`. -/
def StorageDCOPFOptimal [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) : Prop :=
  StorageDCOPFFeasible net load x ∧
    ∀ x' : StorageDCOPFPrimal N G L S H, StorageDCOPFFeasible net load x' →
      storageCost net x ≤ storageCost net x'

@[grind =]
lemma storageDCOPFOptimal_iff [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) :
    StorageDCOPFOptimal net load x ↔
      (StorageDCOPFFeasible net load x ∧
        ∀ x' : StorageDCOPFPrimal N G L S H, StorageDCOPFFeasible net load x' →
          storageCost net x ≤ storageCost net x') := by rfl

/-- Multi-period storage DC-OPF dual feasibility (`Eqs. (91)–(96)`) with sign
convention `ρ⁺, γ⁺, β⁺ ≤ 0` and `ρ⁻, γ⁻, β⁻, τ⁺, τ⁻ ≥ 0`. -/
def StorageDCOPFDualFeasible [Fintype L] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (d : StorageDCOPFDual N G L S H) : Prop :=
  (∀ g t, d.gammaPos g t + d.gammaNeg g t + d.pi (net.genBus g) t = net.cost g) ∧
    (∀ l t, -d.z l t + d.rhoPos l t + d.rhoNeg l t -
      d.pi (net.lineFrom l) t + d.pi (net.lineTo l) t = 0) ∧
    (∀ i t, (∑ l : L with net.lineFrom l = i, net.admittance l * d.z l t) -
      (∑ l : L with net.lineTo l = i, net.admittance l * d.z l t) = 0) ∧
    (∀ s t, -d.pi (net.storBus s) t + net.eta * d.alpha s t + d.tauPos s t = 0) ∧
    (∀ s t, d.pi (net.storBus s) t - net.eta⁻¹ * d.alpha s t + d.tauNeg s t = 0) ∧
    (∀ s t, d.betaPos s t + d.betaNeg s t + nextAlpha d.alpha s t - d.alpha s t = 0) ∧
    (∀ l t, d.rhoPos l t ≤ 0) ∧
    (∀ l t, 0 ≤ d.rhoNeg l t) ∧
    (∀ g t, d.gammaPos g t ≤ 0) ∧
    (∀ g t, 0 ≤ d.gammaNeg g t) ∧
    (∀ s t, d.betaPos s t ≤ 0) ∧
    (∀ s t, 0 ≤ d.betaNeg s t) ∧
    (∀ s t, 0 ≤ d.tauPos s t) ∧
    (∀ s t, 0 ≤ d.tauNeg s t)

@[grind =]
lemma storageDCOPFDualFeasible_iff [Fintype L] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (d : StorageDCOPFDual N G L S H) :
    StorageDCOPFDualFeasible net d ↔
      ((∀ g t, d.gammaPos g t + d.gammaNeg g t + d.pi (net.genBus g) t = net.cost g) ∧
        (∀ l t, -d.z l t + d.rhoPos l t + d.rhoNeg l t -
          d.pi (net.lineFrom l) t + d.pi (net.lineTo l) t = 0) ∧
        (∀ i t, (∑ l : L with net.lineFrom l = i, net.admittance l * d.z l t) -
          (∑ l : L with net.lineTo l = i, net.admittance l * d.z l t) = 0) ∧
        (∀ s t, -d.pi (net.storBus s) t + net.eta * d.alpha s t + d.tauPos s t = 0) ∧
        (∀ s t, d.pi (net.storBus s) t - net.eta⁻¹ * d.alpha s t + d.tauNeg s t = 0) ∧
        (∀ s t, d.betaPos s t + d.betaNeg s t + nextAlpha d.alpha s t - d.alpha s t = 0) ∧
        (∀ l t, d.rhoPos l t ≤ 0) ∧
        (∀ l t, 0 ≤ d.rhoNeg l t) ∧
        (∀ g t, d.gammaPos g t ≤ 0) ∧
        (∀ g t, 0 ≤ d.gammaNeg g t) ∧
        (∀ s t, d.betaPos s t ≤ 0) ∧
        (∀ s t, 0 ≤ d.betaNeg s t) ∧
        (∀ s t, 0 ≤ d.tauPos s t) ∧
        (∀ s t, 0 ≤ d.tauNeg s t)) := by rfl

/-- Multi-period storage DC-OPF dual objective:
`πᵀ P^D + (ρ⁺ - ρ⁻)ᵀ f^{max} + (γ⁺)ᵀ P^{max} + (γ⁻)ᵀ P^{min} + (β⁺)ᵀ E^{max}`. -/
def storageDCOPFDualObj [Fintype N] [Fintype G] [Fintype L] [Fintype S]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (d : StorageDCOPFDual N G L S H) : ℝ :=
  (∑ t : Fin H, ∑ i : N, d.pi i t * load i t) +
    (∑ t : Fin H, ∑ l : L, (d.rhoPos l t - d.rhoNeg l t) * net.fMax l) +
    (∑ t : Fin H, ∑ g : G, d.gammaPos g t * net.pMax g t) +
    (∑ t : Fin H, ∑ g : G, d.gammaNeg g t * net.pMin g t) +
    (∑ t : Fin H, ∑ s : S, d.betaPos s t * net.eMax s)

@[grind =]
lemma storageDCOPFDualObj_def [Fintype N] [Fintype G] [Fintype L] [Fintype S]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (d : StorageDCOPFDual N G L S H) :
    storageDCOPFDualObj net load d =
      (∑ t : Fin H, ∑ i : N, d.pi i t * load i t) +
        (∑ t : Fin H, ∑ l : L, (d.rhoPos l t - d.rhoNeg l t) * net.fMax l) +
        (∑ t : Fin H, ∑ g : G, d.gammaPos g t * net.pMax g t) +
        (∑ t : Fin H, ∑ g : G, d.gammaNeg g t * net.pMin g t) +
        (∑ t : Fin H, ∑ s : S, d.betaPos s t * net.eMax s) := by rfl

/-- Multi-period storage DC-OPF dual optimality: dual-feasible and maximizes
`storageDCOPFDualObj net load d`. -/
def StorageDCOPFDualOptimal [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (d : StorageDCOPFDual N G L S H) : Prop :=
  StorageDCOPFDualFeasible net d ∧
    ∀ d' : StorageDCOPFDual N G L S H, StorageDCOPFDualFeasible net d' →
      storageDCOPFDualObj net load d' ≤ storageDCOPFDualObj net load d

@[grind =]
lemma storageDCOPFDualOptimal_iff [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (d : StorageDCOPFDual N G L S H) :
    StorageDCOPFDualOptimal net load d ↔
      (StorageDCOPFDualFeasible net d ∧
        ∀ d' : StorageDCOPFDual N G L S H, StorageDCOPFDualFeasible net d' →
          storageDCOPFDualObj net load d' ≤ storageDCOPFDualObj net load d) := by rfl

end StorageObjDefs

/-! ### Abel Summation and Storage DC-OPF Duality -/

section StorageDCOPFDuality

/-- Abel summation identity over `Fin H` for state-of-charge trajectories with initial condition
`e 0 = 0` and zero terminal dual multiplier `nextAlpha a s (Fin.last _) = 0`. -/
theorem sum_fin_soc_telescoping {S : Type*} {H : ℕ} (a : S → Fin H → ℝ)
    (e : Fin (H + 1) → ℝ) (s : S) (he0 : e 0 = 0) :
    ∑ t : Fin H, a s t * (e t.succ - e t.castSucc) =
      ∑ t : Fin H, (a s t - nextAlpha a s t) * e t.succ := by
  have hshift : ∑ t : Fin H, a s t * e t.castSucc = ∑ t : Fin H, nextAlpha a s t * e t.succ := by
    cases H with
    | zero => simp
    | succ n =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : a s 0 * e (0 : Fin (n + 1)).castSucc = 0 := by
        change a s 0 * e 0 = 0
        rw [he0, mul_zero]
      rw [h0, zero_add, nextAlpha_last, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [nextAlpha_castSucc]
      congr 1
  calc ∑ t : Fin H, a s t * (e t.succ - e t.castSucc)
      = (∑ t : Fin H, a s t * e t.succ) - ∑ t : Fin H, a s t * e t.castSucc := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = (∑ t : Fin H, a s t * e t.succ) - ∑ t : Fin H, nextAlpha a s t * e t.succ := by
        rw [hshift]
    _ = ∑ t : Fin H, (a s t - nextAlpha a s t) * e t.succ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Single-storage net-injection identity rewriting `∑ t, π_{bus(s), t} * (P^{S+}_t - P^{S-}_t)`
into state-of-charge and charging/discharging multiplier inner products via
`sum_fin_soc_telescoping`. -/
theorem sum_storage_pi_net_eq {N S : Type*} {H : ℕ}
    (storBus : S → N) (eta : ℝ) (pi : N → Fin H → ℝ)
    (alpha betaPos betaNeg tauPos tauNeg : S → Fin H → ℝ)
    (s : S) (charge discharge : Fin H → ℝ) (soc : Fin (H + 1) → ℝ)
    (hsoc0 : soc 0 = 0)
    (hsoclink : ∀ t : Fin H,
      soc t.castSucc + eta * charge t - eta⁻¹ * discharge t - soc t.succ = 0)
    (hchd : ∀ t : Fin H, -pi (storBus s) t + eta * alpha s t + tauPos s t = 0)
    (hdisd : ∀ t : Fin H, pi (storBus s) t - eta⁻¹ * alpha s t + tauNeg s t = 0)
    (hsocd : ∀ t : Fin H, betaPos s t + betaNeg s t + nextAlpha alpha s t - alpha s t = 0) :
    ∑ t : Fin H, pi (storBus s) t * (charge t - discharge t) =
      (∑ t : Fin H, betaPos s t * soc t.succ) +
        (∑ t : Fin H, betaNeg s t * soc t.succ) +
        (∑ t : Fin H, tauPos s t * charge t) +
        (∑ t : Fin H, tauNeg s t * discharge t) := by
  have hstep : ∀ t : Fin H, pi (storBus s) t * (charge t - discharge t) =
      alpha s t * (soc t.succ - soc t.castSucc) +
        tauPos s t * charge t + tauNeg s t * discharge t := fun t ↦ by
    linear_combination -charge t * hchd t - discharge t * hdisd t + alpha s t * hsoclink t
  have htel : ∑ t : Fin H, alpha s t * (soc t.succ - soc t.castSucc) =
      (∑ t : Fin H, betaPos s t * soc t.succ) + ∑ t : Fin H, betaNeg s t * soc t.succ := by
    rw [sum_fin_soc_telescoping alpha soc s hsoc0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    linear_combination -soc t.succ * hsocd t
  simp_rw [hstep, Finset.sum_add_distrib, htel]

private lemma sum_sum_nonneg {α : Type*} {H : ℕ} [Fintype α] {f : Fin H → α → ℝ}
    (hf : ∀ a : α, ∀ t : Fin H, 0 ≤ f t a) : 0 ≤ ∑ t : Fin H, ∑ a : α, f t a :=
  Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun a _ ↦ hf a t

private lemma forall_eq_zero_of_sum_sum_eq_zero {α : Type*} {H : ℕ} [Fintype α]
    {f : Fin H → α → ℝ} (hf : ∀ a : α, ∀ t : Fin H, 0 ≤ f t a)
    (h0 : ∑ t : Fin H, ∑ a : α, f t a = 0) : ∀ a : α, ∀ t : Fin H, f t a = 0 := by
  intro a t
  have ht : ∑ a' : α, f t a' = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦
      Finset.sum_nonneg fun a' _ ↦ hf a' t').mp h0 t (Finset.mem_univ t)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ hf a' t).mp ht a (Finset.mem_univ a)

private lemma sum_sum_mul_const_mid {α : Type*} {H : ℕ} [Fintype α] (c : ℝ)
    (u v : α → Fin H → ℝ) :
    (∑ t : Fin H, ∑ a : α, u a t * (c * v a t)) = c * ∑ t : Fin H, ∑ a : α, u a t * v a t := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma sum_sum_eq_zero_of_forall {α : Type*} {H : ℕ} [Fintype α] {f : Fin H → α → ℝ}
    (hf : ∀ a : α, ∀ t : Fin H, f t a = 0) : ∑ t : Fin H, ∑ a : α, f t a = 0 :=
  Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun a _ ↦ hf a t

private lemma storageDCOPF_gap_terms_nonneg {N G L S : Type*} {H : ℕ}
    [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hx : StorageDCOPFFeasible net load x) (hd : StorageDCOPFDualFeasible net d) :
    (∀ l t, 0 ≤ (-d.rhoPos l t) * (net.fMax l - x.flow l t)) ∧
      (∀ l t, 0 ≤ d.rhoNeg l t * (x.flow l t - (-net.fMax l))) ∧
      (∀ g t, 0 ≤ (-d.gammaPos g t) * (net.pMax g t - x.gen g t)) ∧
      (∀ g t, 0 ≤ d.gammaNeg g t * (x.gen g t - net.pMin g t)) ∧
      (∀ s (t : Fin H), 0 ≤ (-d.betaPos s t) * (net.eMax s - x.soc s t.succ)) ∧
      (∀ s (t : Fin H), 0 ≤ d.betaNeg s t * x.soc s t.succ) ∧
      (∀ s t, 0 ≤ d.tauPos s t * x.charge s t) ∧
      (∀ s t, 0 ≤ d.tauNeg s t * x.discharge s t) := by
  rcases (storageDCOPFFeasible_iff net load x).mp hx with
    ⟨_, _, hfmax, hfmin, hpmax, hpmin, _, hsocmin, hsocmax, _, hch, hdis⟩
  rcases (storageDCOPFDualFeasible_iff net d).mp hd with
    ⟨_, _, _, _, _, _, hrp, hrn, hgp, hgn, hbp, hbn, htp, htn⟩
  exact ⟨fun l t ↦ mul_nonneg (neg_nonneg.mpr (hrp l t)) (sub_nonneg.mpr (hfmax l t)),
    fun l t ↦ mul_nonneg (hrn l t) (sub_nonneg.mpr (hfmin l t)),
    fun g t ↦ mul_nonneg (neg_nonneg.mpr (hgp g t)) (sub_nonneg.mpr (hpmax g t)),
    fun g t ↦ mul_nonneg (hgn g t) (sub_nonneg.mpr (hpmin g t)),
    fun s t ↦ mul_nonneg (neg_nonneg.mpr (hbp s t)) (sub_nonneg.mpr (hsocmax s t)),
    fun s t ↦ mul_nonneg (hbn s t) (hsocmin s t),
    fun s t ↦ mul_nonneg (htp s t) (hch s t),
    fun s t ↦ mul_nonneg (htn s t) (hdis s t)⟩

variable {N G L S : Type*} {H : ℕ}
variable [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]

private lemma storage_primal_dual_inner_eq
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ) (costFn : G → Fin H → ℝ)
    (gen : G → Fin H → ℝ) (flow : L → Fin H → ℝ) (angle : N → Fin H → ℝ)
    (charge discharge : S → Fin H → ℝ) (soc : S → Fin (H + 1) → ℝ)
    (z : L → Fin H → ℝ) (pi : N → Fin H → ℝ) (rhoPos rhoNeg : L → Fin H → ℝ)
    (gammaPos gammaNeg : G → Fin H → ℝ)
    (alpha betaPos betaNeg tauPos tauNeg : S → Fin H → ℝ)
    (hkvl : ∀ l t,
      net.admittance l * (angle (net.lineFrom l) t - angle (net.lineTo l) t) - flow l t = 0)
    (hfb : ∀ i t, (∑ g : G with net.genBus g = i, gen g t) -
      (∑ l : L with net.lineFrom l = i, flow l t) +
      (∑ l : L with net.lineTo l = i, flow l t) -
      (∑ s : S with net.storBus s = i, (charge s t - discharge s t)) - load i t = 0)
    (hsoc0 : ∀ s, soc s 0 = 0)
    (hsoclink : ∀ s (t : Fin H),
      soc s t.castSucc + net.eta * charge s t - net.eta⁻¹ * discharge s t - soc s t.succ = 0)
    (hgd : ∀ g t, gammaPos g t + gammaNeg g t + pi (net.genBus g) t = costFn g t)
    (hld : ∀ l t, -z l t + rhoPos l t + rhoNeg l t -
      pi (net.lineFrom l) t + pi (net.lineTo l) t = 0)
    (htd : ∀ i t, (∑ l : L with net.lineFrom l = i, net.admittance l * z l t) -
      (∑ l : L with net.lineTo l = i, net.admittance l * z l t) = 0)
    (hchd : ∀ s t, -pi (net.storBus s) t + net.eta * alpha s t + tauPos s t = 0)
    (hdisd : ∀ s t, pi (net.storBus s) t - net.eta⁻¹ * alpha s t + tauNeg s t = 0)
    (hsocd : ∀ s t, betaPos s t + betaNeg s t + nextAlpha alpha s t - alpha s t = 0) :
    ∑ t : Fin H, ∑ g : G, costFn g t * gen g t =
      (∑ t : Fin H, ∑ i : N, pi i t * load i t) +
        (∑ t : Fin H, ∑ l : L, rhoPos l t * flow l t) +
        (∑ t : Fin H, ∑ l : L, rhoNeg l t * flow l t) +
        (∑ t : Fin H, ∑ g : G, gammaPos g t * gen g t) +
        (∑ t : Fin H, ∑ g : G, gammaNeg g t * gen g t) +
        (∑ t : Fin H, ∑ s : S, betaPos s t * soc s t.succ) +
        (∑ t : Fin H, ∑ s : S, betaNeg s t * soc s t.succ) +
        (∑ t : Fin H, ∑ s : S, tauPos s t * charge s t) +
        (∑ t : Fin H, ∑ s : S, tauNeg s t * discharge s t) := by
  have hc : ∑ t : Fin H, ∑ g : G, costFn g t * gen g t =
      (∑ t : Fin H, ∑ g : G, gammaPos g t * gen g t) +
        (∑ t : Fin H, ∑ g : G, gammaNeg g t * gen g t) +
        ∑ t : Fin H, ∑ g : G, pi (net.genBus g) t * gen g t := by
    have ht : ∀ t : Fin H, ∑ g : G, costFn g t * gen g t =
        (∑ g : G, gammaPos g t * gen g t) + (∑ g : G, gammaNeg g t * gen g t) +
          ∑ g : G, pi (net.genBus g) t * gen g t := fun t ↦ by
      calc ∑ g : G, costFn g t * gen g t
          = ∑ g : G, (gammaPos g t * gen g t + gammaNeg g t * gen g t +
              pi (net.genBus g) t * gen g t) :=
            Finset.sum_congr rfl fun g _ ↦ by rw [← hgd g t]; ring
        _ = _ := by simp only [Finset.sum_add_distrib]
    simp_rw [ht, Finset.sum_add_distrib]
  have hpi_t : ∀ t : Fin H, ∑ g : G, pi (net.genBus g) t * gen g t =
      (∑ i : N, pi i t * load i t) +
        (∑ l : L, (pi (net.lineFrom l) t - pi (net.lineTo l) t) * flow l t) +
        ∑ s : S, pi (net.storBus s) t * (charge s t - discharge s t) := fun t ↦ by
    have hbus : ∀ i : N, (∑ g : G with net.genBus g = i, gen g t) =
        load i t + ((∑ l : L with net.lineFrom l = i, flow l t) -
          (∑ l : L with net.lineTo l = i, flow l t)) +
        ∑ s : S with net.storBus s = i, (charge s t - discharge s t) := fun i ↦ by
      linarith [hfb i t]
    calc ∑ g : G, pi (net.genBus g) t * gen g t
        = ∑ i : N, pi i t * (∑ g : G with net.genBus g = i, gen g t) :=
          (sum_bus_gen_eq net.genBus (fun i ↦ pi i t) (fun g ↦ gen g t)).symm
      _ = ∑ i : N, (pi i t * load i t +
            pi i t * ((∑ l : L with net.lineFrom l = i, flow l t) -
              (∑ l : L with net.lineTo l = i, flow l t)) +
            pi i t * (∑ s : S with net.storBus s = i, (charge s t - discharge s t))) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hbus i, mul_add, mul_add]
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          rw [sum_bus_line_diff net.lineFrom net.lineTo (fun i ↦ pi i t) (fun l ↦ flow l t),
            sum_bus_gen_eq net.storBus (fun i ↦ pi i t) (fun s ↦ charge s t - discharge s t)]
  have hline_t : ∀ t : Fin H,
      ∑ l : L, (pi (net.lineFrom l) t - pi (net.lineTo l) t) * flow l t =
        (∑ l : L, rhoPos l t * flow l t) + ∑ l : L, rhoNeg l t * flow l t := fun t ↦ by
    have hz : ∑ l : L, z l t * flow l t = 0 := by
      calc ∑ l : L, z l t * flow l t
          = ∑ l : L, z l t * (net.admittance l *
              (angle (net.lineFrom l) t - angle (net.lineTo l) t)) :=
            Finset.sum_congr rfl fun l _ ↦ by rw [sub_eq_zero.mp (hkvl l t)]
        _ = ∑ i : N, angle i t *
              ((∑ l : L with net.lineFrom l = i, net.admittance l * z l t) -
                (∑ l : L with net.lineTo l = i, net.admittance l * z l t)) :=
            sum_bus_line_kvl net.lineFrom net.lineTo net.admittance
              (fun i ↦ angle i t) (fun l ↦ z l t)
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [htd i t, mul_zero]
    have hsplit : ∑ l : L, (pi (net.lineFrom l) t - pi (net.lineTo l) t) * flow l t =
        (∑ l : L, rhoPos l t * flow l t) + (∑ l : L, rhoNeg l t * flow l t) -
          ∑ l : L, z l t * flow l t := by
      have hl : ∀ l : L, (pi (net.lineFrom l) t - pi (net.lineTo l) t) * flow l t =
          rhoPos l t * flow l t + rhoNeg l t * flow l t - z l t * flow l t := fun l ↦ by
        linear_combination -flow l t * hld l t
      simp_rw [hl, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, hz, sub_zero]
  have hstor : ∑ t : Fin H, ∑ s : S, pi (net.storBus s) t * (charge s t - discharge s t) =
      (∑ t : Fin H, ∑ s : S, betaPos s t * soc s t.succ) +
        (∑ t : Fin H, ∑ s : S, betaNeg s t * soc s t.succ) +
        (∑ t : Fin H, ∑ s : S, tauPos s t * charge s t) +
        ∑ t : Fin H, ∑ s : S, tauNeg s t * discharge s t := by
    rw [Finset.sum_comm]
    have hs : ∀ s : S, ∑ t : Fin H, pi (net.storBus s) t * (charge s t - discharge s t) =
        (∑ t : Fin H, betaPos s t * soc s t.succ) +
          (∑ t : Fin H, betaNeg s t * soc s t.succ) +
          (∑ t : Fin H, tauPos s t * charge s t) +
          ∑ t : Fin H, tauNeg s t * discharge s t := fun s ↦
      sum_storage_pi_net_eq net.storBus net.eta pi alpha betaPos betaNeg tauPos tauNeg s
        (charge s) (discharge s) (soc s) (hsoc0 s) (hsoclink s) (hchd s) (hdisd s) (hsocd s)
    simp_rw [hs, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun s t ↦ betaPos s t * soc s t.succ),
      Finset.sum_comm (f := fun s t ↦ betaNeg s t * soc s t.succ),
      Finset.sum_comm (f := fun s t ↦ tauPos s t * charge s t),
      Finset.sum_comm (f := fun s t ↦ tauNeg s t * discharge s t)]
  rw [hc]
  simp_rw [hpi_t, hline_t, Finset.sum_add_distrib]
  rw [hstor]
  ring

/-- Exact duality gap identity for the multi-period storage DC-OPF problem:
`storageCost net x - storageDCOPFDualObj net load d` decomposes into eight sums of complementary
products over line limits, generator bounds, state-of-charge bounds, and charging/discharging
nonnegativity. -/
theorem storageDCOPF_duality_gap_eq
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hkvl : ∀ l t, net.admittance l * (x.angle (net.lineFrom l) t - x.angle (net.lineTo l) t) -
      x.flow l t = 0)
    (hfb : ∀ i t, (∑ g : G with net.genBus g = i, x.gen g t) -
      (∑ l : L with net.lineFrom l = i, x.flow l t) +
      (∑ l : L with net.lineTo l = i, x.flow l t) -
      (∑ s : S with net.storBus s = i, (x.charge s t - x.discharge s t)) - load i t = 0)
    (hsoc0 : ∀ s, x.soc s 0 = 0)
    (hsoclink : ∀ s (t : Fin H), x.soc s t.castSucc + net.eta * x.charge s t -
      net.eta⁻¹ * x.discharge s t - x.soc s t.succ = 0)
    (hd : StorageDCOPFDualFeasible net d) :
    storageCost net x - storageDCOPFDualObj net load d =
      (∑ t : Fin H, ∑ l : L, (-d.rhoPos l t) * (net.fMax l - x.flow l t)) +
        (∑ t : Fin H, ∑ l : L, d.rhoNeg l t * (x.flow l t - (-net.fMax l))) +
        (∑ t : Fin H, ∑ g : G, (-d.gammaPos g t) * (net.pMax g t - x.gen g t)) +
        (∑ t : Fin H, ∑ g : G, d.gammaNeg g t * (x.gen g t - net.pMin g t)) +
        (∑ t : Fin H, ∑ s : S, (-d.betaPos s t) * (net.eMax s - x.soc s t.succ)) +
        (∑ t : Fin H, ∑ s : S, d.betaNeg s t * x.soc s t.succ) +
        (∑ t : Fin H, ∑ s : S, d.tauPos s t * x.charge s t) +
        (∑ t : Fin H, ∑ s : S, d.tauNeg s t * x.discharge s t) := by
  rcases (storageDCOPFDualFeasible_iff net d).mp hd with
    ⟨hgd, hld, htd, hchd, hdisd, hsocd, _, _, _, _, _, _, _, _⟩
  have hinner := storage_primal_dual_inner_eq net load (fun g _ ↦ net.cost g)
    x.gen x.flow x.angle x.charge x.discharge x.soc
    d.z d.pi d.rhoPos d.rhoNeg d.gammaPos d.gammaNeg
    d.alpha d.betaPos d.betaNeg d.tauPos d.tauNeg
    hkvl hfb hsoc0 hsoclink hgd hld htd hchd hdisd hsocd
  rw [storageCost_def, hinner, storageDCOPFDualObj_def]
  simp only [sub_neg_eq_add, mul_add, mul_sub, sub_mul, neg_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- Weak duality for the multi-period storage DC-OPF problem:
`storageDCOPFDualObj net load d ≤ storageCost net x` for all primal-feasible `x` and
dual-feasible `d`. -/
theorem storageDCOPF_weak_duality
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hx : StorageDCOPFFeasible net load x) (hd : StorageDCOPFDualFeasible net d) :
    storageDCOPFDualObj net load d ≤ storageCost net x := by
  rcases (storageDCOPFFeasible_iff net load x).mp hx with
    ⟨hkvl, hfb, _, _, _, _, hsoc0, _, _, hsoclink, _, _⟩
  have hgap := storageDCOPF_duality_gap_eq hkvl hfb hsoc0 hsoclink hd
  rcases storageDCOPF_gap_terms_nonneg hx hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have s1 := sum_sum_nonneg h1; have s2 := sum_sum_nonneg h2
  have s3 := sum_sum_nonneg h3; have s4 := sum_sum_nonneg h4
  have s5 := sum_sum_nonneg h5; have s6 := sum_sum_nonneg h6
  have s7 := sum_sum_nonneg h7; have s8 := sum_sum_nonneg h8
  linarith

/-- Complementary slackness characterization of zero duality gap for the multi-period storage
DC-OPF problem. -/
theorem storageDCOPF_complementary_slackness_iff
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hx : StorageDCOPFFeasible net load x) (hd : StorageDCOPFDualFeasible net d) :
    storageCost net x = storageDCOPFDualObj net load d ↔
      (∀ l t, d.rhoPos l t * (net.fMax l - x.flow l t) = 0) ∧
        (∀ l t, d.rhoNeg l t * (x.flow l t + net.fMax l) = 0) ∧
        (∀ g t, d.gammaPos g t * (net.pMax g t - x.gen g t) = 0) ∧
        (∀ g t, d.gammaNeg g t * (x.gen g t - net.pMin g t) = 0) ∧
        (∀ s (t : Fin H), d.betaPos s t * (net.eMax s - x.soc s t.succ) = 0) ∧
        (∀ s (t : Fin H), d.betaNeg s t * x.soc s t.succ = 0) ∧
        (∀ s t, d.tauPos s t * x.charge s t = 0) ∧
        (∀ s t, d.tauNeg s t * x.discharge s t = 0) := by
  rcases (storageDCOPFFeasible_iff net load x).mp hx with
    ⟨hkvl, hfb, _, _, _, _, hsoc0, _, _, hsoclink, _, _⟩
  have hgap := storageDCOPF_duality_gap_eq hkvl hfb hsoc0 hsoclink hd
  rcases storageDCOPF_gap_terms_nonneg hx hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  constructor
  · intro heq
    have s1 := sum_sum_nonneg h1; have s2 := sum_sum_nonneg h2
    have s3 := sum_sum_nonneg h3; have s4 := sum_sum_nonneg h4
    have s5 := sum_sum_nonneg h5; have s6 := sum_sum_nonneg h6
    have s7 := sum_sum_nonneg h7; have s8 := sum_sum_nonneg h8
    have z1 := forall_eq_zero_of_sum_sum_eq_zero h1 (by linarith)
    have z2 := forall_eq_zero_of_sum_sum_eq_zero h2 (by linarith)
    have z3 := forall_eq_zero_of_sum_sum_eq_zero h3 (by linarith)
    have z4 := forall_eq_zero_of_sum_sum_eq_zero h4 (by linarith)
    have z5 := forall_eq_zero_of_sum_sum_eq_zero h5 (by linarith)
    have z6 := forall_eq_zero_of_sum_sum_eq_zero h6 (by linarith)
    have z7 := forall_eq_zero_of_sum_sum_eq_zero h7 (by linarith)
    have z8 := forall_eq_zero_of_sum_sum_eq_zero h8 (by linarith)
    refine ⟨fun l t ↦ by linarith [z1 l t], fun l t ↦ by linarith [z2 l t],
      fun g t ↦ by linarith [z3 g t], z4, fun s t ↦ by linarith [z5 s t], z6, z7, z8⟩
  · rintro ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
    have z1 : ∑ t : Fin H, ∑ l : L, (-d.rhoPos l t) * (net.fMax l - x.flow l t) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun l _ ↦ by rw [neg_mul, c1 l t, neg_zero]
    have z2 : ∑ t : Fin H, ∑ l : L, d.rhoNeg l t * (x.flow l t - (-net.fMax l)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun l _ ↦ by
        simpa only [sub_neg_eq_add] using c2 l t
    have z3 : ∑ t : Fin H, ∑ g : G, (-d.gammaPos g t) * (net.pMax g t - x.gen g t) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun g _ ↦ by rw [neg_mul, c3 g t, neg_zero]
    have z4 : ∑ t : Fin H, ∑ g : G, d.gammaNeg g t * (x.gen g t - net.pMin g t) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun g _ ↦ c4 g t
    have z5 : ∑ t : Fin H, ∑ s : S, (-d.betaPos s t) * (net.eMax s - x.soc s t.succ) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s _ ↦ by rw [neg_mul, c5 s t, neg_zero]
    have z6 : ∑ t : Fin H, ∑ s : S, d.betaNeg s t * x.soc s t.succ = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s _ ↦ c6 s t
    have z7 : ∑ t : Fin H, ∑ s : S, d.tauPos s t * x.charge s t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s _ ↦ c7 s t
    have z8 : ∑ t : Fin H, ∑ s : S, d.tauNeg s t * x.discharge s t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s _ ↦ c8 s t
    linarith

/-- Any primal-feasible `x` and dual-feasible `d` with equal objectives witness storage DC-OPF
primal optimality of `x`. -/
lemma storageDCOPFOptimal_of_eq_dualObj
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hx : StorageDCOPFFeasible net load x) (hd : StorageDCOPFDualFeasible net d)
    (heq : storageCost net x = storageDCOPFDualObj net load d) :
    StorageDCOPFOptimal net load x :=
  ⟨hx, fun _ hx' ↦ heq.trans_le (storageDCOPF_weak_duality hx' hd)⟩

/-- Any primal-feasible `x` and dual-feasible `d` with equal objectives witness storage DC-OPF
dual optimality of `d`. -/
lemma storageDCOPFDualOptimal_of_eq_cost
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hx : StorageDCOPFFeasible net load x) (hd : StorageDCOPFDualFeasible net d)
    (heq : storageCost net x = storageDCOPFDualObj net load d) :
    StorageDCOPFDualOptimal net load d :=
  ⟨hd, fun _ hd' ↦ (storageDCOPF_weak_duality hx hd').trans_eq heq⟩

end StorageDCOPFDuality

/-! ### Combined Storage Model and Dual
(`Eq. (Combined Storage Model)`, `Eq. (Combined Storage Dual)`) -/

/-- Lagrangian dual variables for the Combined Storage Model (`Eq. (Combined Storage Dual)`),
pairing multipliers on all storage DC-OPF primal constraints, the strong-duality constraint
(`pO ≤ 0`), and all storage DC-OPF dual constraints. -/
@[ext]
structure StorageCombinedDual (N G L S : Type*) (H : ℕ) where
  /-- Multipliers `p_{z,l,t}` on KVL constraints. -/
  pZ : L → Fin H → ℝ
  /-- Multipliers `p_{π,i,t}` on nodal flow balance constraints. -/
  pPi : N → Fin H → ℝ
  /-- Multipliers `p^+_{ρ,l,t} ≤ 0` on forward line limits. -/
  pRhoPos : L → Fin H → ℝ
  /-- Multipliers `p^-_{ρ,l,t} ≥ 0` on backward line limits. -/
  pRhoNeg : L → Fin H → ℝ
  /-- Multipliers `p^+_{γ,g,t} ≤ 0` on generator upper limits. -/
  pGammaPos : G → Fin H → ℝ
  /-- Multipliers `p^-_{γ,g,t} ≥ 0` on generator lower limits. -/
  pGammaNeg : G → Fin H → ℝ
  /-- Multipliers `p_{α,s,t}` on state-of-charge linking constraints. -/
  pAlpha : S → Fin H → ℝ
  /-- Multipliers `p^+_{β,s,t} ≤ 0` on state-of-charge upper limits. -/
  pBetaPos : S → Fin H → ℝ
  /-- Multipliers `p^-_{β,s,t} ≥ 0` on state-of-charge lower limits. -/
  pBetaNeg : S → Fin H → ℝ
  /-- Multipliers `p^+_{τ,s,t} ≥ 0` on charging nonnegativity. -/
  pTauPos : S → Fin H → ℝ
  /-- Multipliers `p^-_{τ,s,t} ≥ 0` on discharging nonnegativity. -/
  pTauNeg : S → Fin H → ℝ
  /-- Multiplier `p_o ≤ 0` on the strong-duality inequality `storageCost - dualObj ≤ 0`. -/
  pO : ℝ
  /-- Multipliers `p_{PG,g,t}` on storage DC-OPF dual generator stationarity. -/
  pPG : G → Fin H → ℝ
  /-- Multipliers `p_{f,l,t}` on storage DC-OPF dual line stationarity. -/
  pF : L → Fin H → ℝ
  /-- Multipliers `p_{θ,i,t}` on storage DC-OPF dual angle stationarity. -/
  pTheta : N → Fin H → ℝ
  /-- Multipliers `p^+_{PS,s,t} ≤ 0` on storage DC-OPF dual charging stationarity. -/
  pCh : S → Fin H → ℝ
  /-- Multipliers `p^-_{PS,s,t} ≤ 0` on storage DC-OPF dual discharging stationarity. -/
  pDis : S → Fin H → ℝ
  /-- Multipliers `p_{E,s,t}` on storage DC-OPF dual SOC stationarity (with `pE s 0 = 0`). -/
  pE : S → Fin (H + 1) → ℝ

section StorageCombinedDefs
variable {N G L S : Type*} {H : ℕ}

/-- Combined Storage Model feasibility (`Eq. (Combined Storage Model)`): primal and dual
feasibility for the storage DC-OPF together with the strong-duality inequality
`storageCost net x - storageDCOPFDualObj net load d ≤ 0`. -/
def StorageCombinedFeasible [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) (d : StorageDCOPFDual N G L S H) : Prop :=
  StorageDCOPFFeasible net load x ∧
    StorageDCOPFDualFeasible net d ∧
    storageCost net x - storageDCOPFDualObj net load d ≤ 0

@[grind =]
lemma storageCombinedFeasible_iff [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) (d : StorageDCOPFDual N G L S H) :
    StorageCombinedFeasible net load x d ↔
      (StorageDCOPFFeasible net load x ∧
        StorageDCOPFDualFeasible net d ∧
        storageCost net x - storageDCOPFDualObj net load d ≤ 0) := by rfl

/-- Every feasible pair `(x, d)` of the Combined Storage Model achieves zero storage DC-OPF
duality gap. -/
lemma StorageCombinedFeasible.storageCost_eq_dualObj
    [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (h : StorageCombinedFeasible net load x d) :
    storageCost net x = storageDCOPFDualObj net load d := by
  rcases (storageCombinedFeasible_iff net load x d).mp h with ⟨hx, hd, hle⟩
  linarith [storageDCOPF_weak_duality hx hd]

/-- The primal component `x` of any Combined Storage Model feasible pair `(x, d)` is optimal for
the multi-period storage DC-OPF. -/
lemma StorageCombinedFeasible.storageDCOPFOptimal
    [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (h : StorageCombinedFeasible net load x d) :
    StorageDCOPFOptimal net load x :=
  storageDCOPFOptimal_of_eq_dualObj h.1 h.2.1 h.storageCost_eq_dualObj

/-- The dual component `d` of any Combined Storage Model feasible pair `(x, d)` is dual-optimal for
the multi-period storage DC-OPF. -/
lemma StorageCombinedFeasible.storageDCOPFDualOptimal
    [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (h : StorageCombinedFeasible net load x d) :
    StorageDCOPFDualOptimal net load d :=
  storageDCOPFDualOptimal_of_eq_cost h.1 h.2.1 h.storageCost_eq_dualObj

/-- Combined Storage Model optimality (`Eq. (Combined Storage Model)`): feasible and minimizes
multi-period carbon emissions `storageEmissions net x`. -/
def StorageCombinedOptimal [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) (d : StorageDCOPFDual N G L S H) : Prop :=
  StorageCombinedFeasible net load x d ∧
    ∀ x' : StorageDCOPFPrimal N G L S H, ∀ d' : StorageDCOPFDual N G L S H,
      StorageCombinedFeasible net load x' d' →
        storageEmissions net x ≤ storageEmissions net x'

@[grind =]
lemma storageCombinedOptimal_iff [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) (d : StorageDCOPFDual N G L S H) :
    StorageCombinedOptimal net load x d ↔
      (StorageCombinedFeasible net load x d ∧
        ∀ x' : StorageDCOPFPrimal N G L S H, ∀ d' : StorageDCOPFDual N G L S H,
          StorageCombinedFeasible net load x' d' →
            storageEmissions net x ≤ storageEmissions net x') := by rfl

/-- Exact Lagrangian dual feasibility for the Combined Storage Model
(`Eq. (Combined Storage Dual)`) under the unified sign convention `p.pO ≤ 0`. -/
def StorageCombinedDualFeasible [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (p : StorageCombinedDual N G L S H) : Prop :=
  (∀ g t, net.sigma g - p.pPi (net.genBus g) t - p.pGammaPos g t - p.pGammaNeg g t -
      p.pO * net.cost g = 0) ∧
    (∀ l t, p.pPi (net.lineFrom l) t - p.pPi (net.lineTo l) t - p.pZ l t -
      p.pRhoPos l t - p.pRhoNeg l t = 0) ∧
    (∀ i t, (∑ l : L with net.lineFrom l = i, net.admittance l * p.pZ l t) -
      (∑ l : L with net.lineTo l = i, net.admittance l * p.pZ l t) = 0) ∧
    (∀ s t, -p.pPi (net.storBus s) t + net.eta * p.pAlpha s t + p.pTauPos s t = 0) ∧
    (∀ s t, p.pPi (net.storBus s) t - net.eta⁻¹ * p.pAlpha s t + p.pTauNeg s t = 0) ∧
    (∀ s t, p.pBetaPos s t + p.pBetaNeg s t + nextAlpha p.pAlpha s t - p.pAlpha s t = 0) ∧
    (∀ l t, net.admittance l * (p.pTheta (net.lineFrom l) t - p.pTheta (net.lineTo l) t) -
      p.pF l t = 0) ∧
    (∀ i t, (∑ g : G with net.genBus g = i, p.pPG g t) -
      (∑ l : L with net.lineFrom l = i, p.pF l t) +
      (∑ l : L with net.lineTo l = i, p.pF l t) -
      (∑ s : S with net.storBus s = i, (p.pCh s t - p.pDis s t)) - p.pO * load i t = 0) ∧
    (∀ s, p.pE s 0 = 0) ∧
    (∀ s (t : Fin H), p.pE s t.castSucc + net.eta * p.pCh s t -
      net.eta⁻¹ * p.pDis s t - p.pE s t.succ = 0) ∧
    (∀ l t, p.pRhoPos l t ≤ 0) ∧
    (∀ l t, 0 ≤ p.pRhoNeg l t) ∧
    (∀ g t, p.pGammaPos g t ≤ 0) ∧
    (∀ g t, 0 ≤ p.pGammaNeg g t) ∧
    (∀ s t, p.pBetaPos s t ≤ 0) ∧
    (∀ s t, 0 ≤ p.pBetaNeg s t) ∧
    (∀ s t, 0 ≤ p.pTauPos s t) ∧
    (∀ s t, 0 ≤ p.pTauNeg s t) ∧
    p.pO ≤ 0 ∧
    (∀ g t, p.pO * net.pMax g t ≤ p.pPG g t) ∧
    (∀ g t, p.pPG g t ≤ p.pO * net.pMin g t) ∧
    (∀ l t, p.pO * net.fMax l ≤ p.pF l t) ∧
    (∀ l t, p.pF l t ≤ -p.pO * net.fMax l) ∧
    (∀ s (t : Fin H), p.pO * net.eMax s ≤ p.pE s t.succ) ∧
    (∀ s (t : Fin H), p.pE s t.succ ≤ 0) ∧
    (∀ s t, p.pCh s t ≤ 0) ∧
    (∀ s t, p.pDis s t ≤ 0)

@[grind =]
lemma storageCombinedDualFeasible_iff [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (p : StorageCombinedDual N G L S H) :
    StorageCombinedDualFeasible net load p ↔
      ((∀ g t, net.sigma g - p.pPi (net.genBus g) t - p.pGammaPos g t - p.pGammaNeg g t -
          p.pO * net.cost g = 0) ∧
        (∀ l t, p.pPi (net.lineFrom l) t - p.pPi (net.lineTo l) t - p.pZ l t -
          p.pRhoPos l t - p.pRhoNeg l t = 0) ∧
        (∀ i t, (∑ l : L with net.lineFrom l = i, net.admittance l * p.pZ l t) -
          (∑ l : L with net.lineTo l = i, net.admittance l * p.pZ l t) = 0) ∧
        (∀ s t, -p.pPi (net.storBus s) t + net.eta * p.pAlpha s t + p.pTauPos s t = 0) ∧
        (∀ s t, p.pPi (net.storBus s) t - net.eta⁻¹ * p.pAlpha s t + p.pTauNeg s t = 0) ∧
        (∀ s t, p.pBetaPos s t + p.pBetaNeg s t + nextAlpha p.pAlpha s t - p.pAlpha s t = 0) ∧
        (∀ l t, net.admittance l * (p.pTheta (net.lineFrom l) t - p.pTheta (net.lineTo l) t) -
          p.pF l t = 0) ∧
        (∀ i t, (∑ g : G with net.genBus g = i, p.pPG g t) -
          (∑ l : L with net.lineFrom l = i, p.pF l t) +
          (∑ l : L with net.lineTo l = i, p.pF l t) -
          (∑ s : S with net.storBus s = i, (p.pCh s t - p.pDis s t)) - p.pO * load i t = 0) ∧
        (∀ s, p.pE s 0 = 0) ∧
        (∀ s (t : Fin H), p.pE s t.castSucc + net.eta * p.pCh s t -
          net.eta⁻¹ * p.pDis s t - p.pE s t.succ = 0) ∧
        (∀ l t, p.pRhoPos l t ≤ 0) ∧
        (∀ l t, 0 ≤ p.pRhoNeg l t) ∧
        (∀ g t, p.pGammaPos g t ≤ 0) ∧
        (∀ g t, 0 ≤ p.pGammaNeg g t) ∧
        (∀ s t, p.pBetaPos s t ≤ 0) ∧
        (∀ s t, 0 ≤ p.pBetaNeg s t) ∧
        (∀ s t, 0 ≤ p.pTauPos s t) ∧
        (∀ s t, 0 ≤ p.pTauNeg s t) ∧
        p.pO ≤ 0 ∧
        (∀ g t, p.pO * net.pMax g t ≤ p.pPG g t) ∧
        (∀ g t, p.pPG g t ≤ p.pO * net.pMin g t) ∧
        (∀ l t, p.pO * net.fMax l ≤ p.pF l t) ∧
        (∀ l t, p.pF l t ≤ -p.pO * net.fMax l) ∧
        (∀ s (t : Fin H), p.pO * net.eMax s ≤ p.pE s t.succ) ∧
        (∀ s (t : Fin H), p.pE s t.succ ≤ 0) ∧
        (∀ s t, p.pCh s t ≤ 0) ∧
        (∀ s t, p.pDis s t ≤ 0)) := by rfl

/-- Combined Storage Model dual objective (`Eq. (Combined Storage Dual)`). -/
def storageCombinedDualObj [Fintype N] [Fintype G] [Fintype L] [Fintype S]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (p : StorageCombinedDual N G L S H) : ℝ :=
  (∑ t : Fin H, ∑ i : N, p.pPi i t * load i t) +
    (∑ t : Fin H, ∑ l : L, (p.pRhoPos l t - p.pRhoNeg l t) * net.fMax l) +
    (∑ t : Fin H, ∑ g : G, p.pGammaPos g t * net.pMax g t) +
    (∑ t : Fin H, ∑ g : G, p.pGammaNeg g t * net.pMin g t) +
    (∑ t : Fin H, ∑ s : S, p.pBetaPos s t * net.eMax s) +
    (∑ t : Fin H, ∑ g : G, p.pPG g t * net.cost g)

@[grind =]
lemma storageCombinedDualObj_def [Fintype N] [Fintype G] [Fintype L] [Fintype S]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (p : StorageCombinedDual N G L S H) :
    storageCombinedDualObj net load p =
      (∑ t : Fin H, ∑ i : N, p.pPi i t * load i t) +
        (∑ t : Fin H, ∑ l : L, (p.pRhoPos l t - p.pRhoNeg l t) * net.fMax l) +
        (∑ t : Fin H, ∑ g : G, p.pGammaPos g t * net.pMax g t) +
        (∑ t : Fin H, ∑ g : G, p.pGammaNeg g t * net.pMin g t) +
        (∑ t : Fin H, ∑ s : S, p.pBetaPos s t * net.eMax s) +
        (∑ t : Fin H, ∑ g : G, p.pPG g t * net.cost g) := by rfl

/-- Combined Storage Model dual optimality: dual-feasible and maximizes
`storageCombinedDualObj net load p`. -/
def StorageCombinedDualOptimal [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (p : StorageCombinedDual N G L S H) : Prop :=
  StorageCombinedDualFeasible net load p ∧
    ∀ p' : StorageCombinedDual N G L S H, StorageCombinedDualFeasible net load p' →
      storageCombinedDualObj net load p' ≤ storageCombinedDualObj net load p

@[grind =]
lemma storageCombinedDualOptimal_iff
    [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (p : StorageCombinedDual N G L S H) :
    StorageCombinedDualOptimal net load p ↔
      (StorageCombinedDualFeasible net load p ∧
        ∀ p' : StorageCombinedDual N G L S H, StorageCombinedDualFeasible net load p' →
          storageCombinedDualObj net load p' ≤ storageCombinedDualObj net load p) := by rfl

end StorageCombinedDefs

section StorageCombinedDuality
variable {N G L S : Type*} {H : ℕ}
variable [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]

/-- Exact duality gap identity for the Combined Storage Model: for any Combined-feasible pair
`(x, d)` and Combined-dual-feasible `p`, the gap
`storageEmissions net x - storageCombinedDualObj net load p` decomposes into sixteen sums of
nonnegative complementary products. -/
theorem storageCombined_duality_gap_eq
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hfeas : StorageCombinedFeasible net load x d)
    (hp : StorageCombinedDualFeasible net load p) :
    storageEmissions net x - storageCombinedDualObj net load p =
      (∑ t : Fin H, ∑ l : L, (-p.pRhoPos l t) * (net.fMax l - x.flow l t)) +
        (∑ t : Fin H, ∑ l : L, p.pRhoNeg l t * (x.flow l t - (-net.fMax l))) +
        (∑ t : Fin H, ∑ g : G, (-p.pGammaPos g t) * (net.pMax g t - x.gen g t)) +
        (∑ t : Fin H, ∑ g : G, p.pGammaNeg g t * (x.gen g t - net.pMin g t)) +
        (∑ t : Fin H, ∑ s : S, (-p.pBetaPos s t) * (net.eMax s - x.soc s t.succ)) +
        (∑ t : Fin H, ∑ s : S, p.pBetaNeg s t * x.soc s t.succ) +
        (∑ t : Fin H, ∑ s : S, p.pTauPos s t * x.charge s t) +
        (∑ t : Fin H, ∑ s : S, p.pTauNeg s t * x.discharge s t) +
        (∑ t : Fin H, ∑ l : L, (-d.rhoPos l t) * (p.pF l t - p.pO * net.fMax l)) +
        (∑ t : Fin H, ∑ l : L, d.rhoNeg l t * (-p.pO * net.fMax l - p.pF l t)) +
        (∑ t : Fin H, ∑ g : G, (-d.gammaPos g t) * (p.pPG g t - p.pO * net.pMax g t)) +
        (∑ t : Fin H, ∑ g : G, d.gammaNeg g t * (p.pO * net.pMin g t - p.pPG g t)) +
        (∑ t : Fin H, ∑ s : S, (-d.betaPos s t) * (p.pE s t.succ - p.pO * net.eMax s)) +
        (∑ t : Fin H, ∑ s : S, d.betaNeg s t * (-p.pE s t.succ)) +
        (∑ t : Fin H, ∑ s : S, d.tauPos s t * (-p.pCh s t)) +
        (∑ t : Fin H, ∑ s : S, d.tauNeg s t * (-p.pDis s t)) := by
  have hsd := hfeas.storageCost_eq_dualObj
  rcases (storageCombinedFeasible_iff net load x d).mp hfeas with ⟨hx, hd, _⟩
  rcases (storageDCOPFFeasible_iff net load x).mp hx with
    ⟨hkvl, hfb, _, _, _, _, hsoc0, _, _, hsoclink, _, _⟩
  rcases (storageDCOPFDualFeasible_iff net d).mp hd with
    ⟨hgd, hld, htd, hchd, hdisd, hsocd, _, _, _, _, _, _, _, _⟩
  rcases (storageCombinedDualFeasible_iff net load p).mp hp with
    ⟨hpgd, hpld, hptd, hpchd, hpdisd, hpsocd, hpkvl, hpfb, hpsoc0, hpsoclink,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hprim := storage_primal_dual_inner_eq net load (fun g _ ↦ net.sigma g - p.pO * net.cost g)
    x.gen x.flow x.angle x.charge x.discharge x.soc
    (fun l t ↦ -p.pZ l t) p.pPi p.pRhoPos p.pRhoNeg p.pGammaPos p.pGammaNeg
    p.pAlpha p.pBetaPos p.pBetaNeg p.pTauPos p.pTauNeg
    hkvl hfb hsoc0 hsoclink (fun g t ↦ by linarith [hpgd g t]) (fun l t ↦ by linarith [hpld l t])
    (fun i t ↦ by
      have h := hptd i t
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith)
    hpchd hpdisd hpsocd
  have hdual := storage_primal_dual_inner_eq net (fun i t ↦ p.pO * load i t) (fun g _ ↦ net.cost g)
    p.pPG p.pF p.pTheta p.pCh p.pDis p.pE
    d.z d.pi d.rhoPos d.rhoNeg d.gammaPos d.gammaNeg
    d.alpha d.betaPos d.betaNeg d.tauPos d.tauNeg
    hpkvl hpfb hpsoc0 hpsoclink hgd hld htd hchd hdisd hsocd
  have hprim_lhs : (∑ t : Fin H, ∑ g : G, (net.sigma g - p.pO * net.cost g) * x.gen g t) =
      storageEmissions net x - p.pO * storageCost net x := by
    rw [storageEmissions_def, storageCost_def, Finset.mul_sum]
    simp_rw [Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]
  have hdual_lhs : (∑ t : Fin H, ∑ g : G, net.cost g * p.pPG g t) =
      ∑ t : Fin H, ∑ g : G, p.pPG g t * net.cost g :=
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun g _ ↦ mul_comm _ _
  have hpo_sd : p.pO * storageCost net x = p.pO * storageDCOPFDualObj net load d := by rw [hsd]
  rw [storageDCOPFDualObj_def] at hpo_sd
  rw [hprim_lhs] at hprim
  rw [hdual_lhs, sum_sum_mul_const_mid p.pO d.pi load] at hdual
  rw [storageCombinedDualObj_def]
  simp only [sub_neg_eq_add, mul_add, mul_sub, sub_mul, neg_mul, mul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hpo_sd ⊢
  have hf1 := sum_sum_mul_const_mid p.pO d.rhoPos (fun l _ ↦ net.fMax l)
  have hf2 := sum_sum_mul_const_mid p.pO d.rhoNeg (fun l _ ↦ net.fMax l)
  have hg1 := sum_sum_mul_const_mid p.pO d.gammaPos net.pMax
  have hg2 := sum_sum_mul_const_mid p.pO d.gammaNeg net.pMin
  have hs1 := sum_sum_mul_const_mid p.pO d.betaPos (fun s _ ↦ net.eMax s)
  linarith

private lemma storageCombined_gap_terms_nonneg
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hfeas : StorageCombinedFeasible net load x d)
    (hp : StorageCombinedDualFeasible net load p) :
    (∀ l t, 0 ≤ (-p.pRhoPos l t) * (net.fMax l - x.flow l t)) ∧
      (∀ l t, 0 ≤ p.pRhoNeg l t * (x.flow l t - (-net.fMax l))) ∧
      (∀ g t, 0 ≤ (-p.pGammaPos g t) * (net.pMax g t - x.gen g t)) ∧
      (∀ g t, 0 ≤ p.pGammaNeg g t * (x.gen g t - net.pMin g t)) ∧
      (∀ s (t : Fin H), 0 ≤ (-p.pBetaPos s t) * (net.eMax s - x.soc s t.succ)) ∧
      (∀ s (t : Fin H), 0 ≤ p.pBetaNeg s t * x.soc s t.succ) ∧
      (∀ s t, 0 ≤ p.pTauPos s t * x.charge s t) ∧
      (∀ s t, 0 ≤ p.pTauNeg s t * x.discharge s t) ∧
      (∀ l t, 0 ≤ (-d.rhoPos l t) * (p.pF l t - p.pO * net.fMax l)) ∧
      (∀ l t, 0 ≤ d.rhoNeg l t * (-p.pO * net.fMax l - p.pF l t)) ∧
      (∀ g t, 0 ≤ (-d.gammaPos g t) * (p.pPG g t - p.pO * net.pMax g t)) ∧
      (∀ g t, 0 ≤ d.gammaNeg g t * (p.pO * net.pMin g t - p.pPG g t)) ∧
      (∀ s (t : Fin H), 0 ≤ (-d.betaPos s t) * (p.pE s t.succ - p.pO * net.eMax s)) ∧
      (∀ s (t : Fin H), 0 ≤ d.betaNeg s t * (-p.pE s t.succ)) ∧
      (∀ s t, 0 ≤ d.tauPos s t * (-p.pCh s t)) ∧
      (∀ s t, 0 ≤ d.tauNeg s t * (-p.pDis s t)) := by
  rcases (storageCombinedFeasible_iff net load x d).mp hfeas with ⟨hx, hd, _⟩
  rcases (storageDCOPFFeasible_iff net load x).mp hx with
    ⟨_, _, hfmax, hfmin, hpmax, hpmin, _, hsocmin, hsocmax, _, hch, hdis⟩
  rcases (storageDCOPFDualFeasible_iff net d).mp hd with
    ⟨_, _, _, _, _, _, hrp, hrn, hgp, hgn, hbp, hbn, htp, htn⟩
  rcases (storageCombinedDualFeasible_iff net load p).mp hp with
    ⟨_, _, _, _, _, _, _, _, _, _, hprp, hprn, hpgp, hpgn, hpbp, hpbn, hptp, hptn, _,
      hpPGmin, hpPGmax, hpFmin, hpFmax, hpEmin, hpEmax, hpCh, hpDis⟩
  exact ⟨fun l t ↦ mul_nonneg (neg_nonneg.mpr (hprp l t)) (sub_nonneg.mpr (hfmax l t)),
    fun l t ↦ mul_nonneg (hprn l t) (sub_nonneg.mpr (hfmin l t)),
    fun g t ↦ mul_nonneg (neg_nonneg.mpr (hpgp g t)) (sub_nonneg.mpr (hpmax g t)),
    fun g t ↦ mul_nonneg (hpgn g t) (sub_nonneg.mpr (hpmin g t)),
    fun s t ↦ mul_nonneg (neg_nonneg.mpr (hpbp s t)) (sub_nonneg.mpr (hsocmax s t)),
    fun s t ↦ mul_nonneg (hpbn s t) (hsocmin s t),
    fun s t ↦ mul_nonneg (hptp s t) (hch s t),
    fun s t ↦ mul_nonneg (hptn s t) (hdis s t),
    fun l t ↦ mul_nonneg (neg_nonneg.mpr (hrp l t)) (sub_nonneg.mpr (hpFmin l t)),
    fun l t ↦ mul_nonneg (hrn l t) (sub_nonneg.mpr (hpFmax l t)),
    fun g t ↦ mul_nonneg (neg_nonneg.mpr (hgp g t)) (sub_nonneg.mpr (hpPGmin g t)),
    fun g t ↦ mul_nonneg (hgn g t) (sub_nonneg.mpr (hpPGmax g t)),
    fun s t ↦ mul_nonneg (neg_nonneg.mpr (hbp s t)) (sub_nonneg.mpr (hpEmin s t)),
    fun s t ↦ mul_nonneg (hbn s t) (neg_nonneg.mpr (hpEmax s t)),
    fun s t ↦ mul_nonneg (htp s t) (neg_nonneg.mpr (hpCh s t)),
    fun s t ↦ mul_nonneg (htn s t) (neg_nonneg.mpr (hpDis s t))⟩

/-- Weak duality for the Combined Storage Model:
`storageCombinedDualObj net load p ≤ storageEmissions net x` for every Combined-feasible pair
`(x, d)` and Combined-dual-feasible `p`. -/
theorem storageCombined_weak_duality
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hfeas : StorageCombinedFeasible net load x d)
    (hp : StorageCombinedDualFeasible net load p) :
    storageCombinedDualObj net load p ≤ storageEmissions net x := by
  have hgap := storageCombined_duality_gap_eq hfeas hp
  rcases storageCombined_gap_terms_nonneg hfeas hp with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  have s1 := sum_sum_nonneg h1; have s2 := sum_sum_nonneg h2
  have s3 := sum_sum_nonneg h3; have s4 := sum_sum_nonneg h4
  have s5 := sum_sum_nonneg h5; have s6 := sum_sum_nonneg h6
  have s7 := sum_sum_nonneg h7; have s8 := sum_sum_nonneg h8
  have s9 := sum_sum_nonneg h9; have s10 := sum_sum_nonneg h10
  have s11 := sum_sum_nonneg h11; have s12 := sum_sum_nonneg h12
  have s13 := sum_sum_nonneg h13; have s14 := sum_sum_nonneg h14
  have s15 := sum_sum_nonneg h15; have s16 := sum_sum_nonneg h16
  linarith

/-- Complementary slackness characterization of zero duality gap for the Combined Storage Model. -/
theorem storageCombined_complementary_slackness_iff
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hfeas : StorageCombinedFeasible net load x d)
    (hp : StorageCombinedDualFeasible net load p) :
    storageEmissions net x = storageCombinedDualObj net load p ↔
      (∀ l t, p.pRhoPos l t * (net.fMax l - x.flow l t) = 0) ∧
        (∀ l t, p.pRhoNeg l t * (x.flow l t + net.fMax l) = 0) ∧
        (∀ g t, p.pGammaPos g t * (net.pMax g t - x.gen g t) = 0) ∧
        (∀ g t, p.pGammaNeg g t * (x.gen g t - net.pMin g t) = 0) ∧
        (∀ s (t : Fin H), p.pBetaPos s t * (net.eMax s - x.soc s t.succ) = 0) ∧
        (∀ s (t : Fin H), p.pBetaNeg s t * x.soc s t.succ = 0) ∧
        (∀ s t, p.pTauPos s t * x.charge s t = 0) ∧
        (∀ s t, p.pTauNeg s t * x.discharge s t = 0) ∧
        (∀ l t, d.rhoPos l t * (p.pF l t - p.pO * net.fMax l) = 0) ∧
        (∀ l t, d.rhoNeg l t * (-p.pO * net.fMax l - p.pF l t) = 0) ∧
        (∀ g t, d.gammaPos g t * (p.pPG g t - p.pO * net.pMax g t) = 0) ∧
        (∀ g t, d.gammaNeg g t * (p.pO * net.pMin g t - p.pPG g t) = 0) ∧
        (∀ s (t : Fin H), d.betaPos s t * (p.pE s t.succ - p.pO * net.eMax s) = 0) ∧
        (∀ s (t : Fin H), d.betaNeg s t * p.pE s t.succ = 0) ∧
        (∀ s t, d.tauPos s t * p.pCh s t = 0) ∧
        (∀ s t, d.tauNeg s t * p.pDis s t = 0) := by
  have hgap := storageCombined_duality_gap_eq hfeas hp
  rcases storageCombined_gap_terms_nonneg hfeas hp with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  constructor
  · intro heq
    have s1 := sum_sum_nonneg h1; have s2 := sum_sum_nonneg h2
    have s3 := sum_sum_nonneg h3; have s4 := sum_sum_nonneg h4
    have s5 := sum_sum_nonneg h5; have s6 := sum_sum_nonneg h6
    have s7 := sum_sum_nonneg h7; have s8 := sum_sum_nonneg h8
    have s9 := sum_sum_nonneg h9; have s10 := sum_sum_nonneg h10
    have s11 := sum_sum_nonneg h11; have s12 := sum_sum_nonneg h12
    have s13 := sum_sum_nonneg h13; have s14 := sum_sum_nonneg h14
    have s15 := sum_sum_nonneg h15; have s16 := sum_sum_nonneg h16
    have z1 := forall_eq_zero_of_sum_sum_eq_zero h1 (by linarith)
    have z2 := forall_eq_zero_of_sum_sum_eq_zero h2 (by linarith)
    have z3 := forall_eq_zero_of_sum_sum_eq_zero h3 (by linarith)
    have z4 := forall_eq_zero_of_sum_sum_eq_zero h4 (by linarith)
    have z5 := forall_eq_zero_of_sum_sum_eq_zero h5 (by linarith)
    have z6 := forall_eq_zero_of_sum_sum_eq_zero h6 (by linarith)
    have z7 := forall_eq_zero_of_sum_sum_eq_zero h7 (by linarith)
    have z8 := forall_eq_zero_of_sum_sum_eq_zero h8 (by linarith)
    have z9 := forall_eq_zero_of_sum_sum_eq_zero h9 (by linarith)
    have z10 := forall_eq_zero_of_sum_sum_eq_zero h10 (by linarith)
    have z11 := forall_eq_zero_of_sum_sum_eq_zero h11 (by linarith)
    have z12 := forall_eq_zero_of_sum_sum_eq_zero h12 (by linarith)
    have z13 := forall_eq_zero_of_sum_sum_eq_zero h13 (by linarith)
    have z14 := forall_eq_zero_of_sum_sum_eq_zero h14 (by linarith)
    have z15 := forall_eq_zero_of_sum_sum_eq_zero h15 (by linarith)
    have z16 := forall_eq_zero_of_sum_sum_eq_zero h16 (by linarith)
    refine ⟨fun l t ↦ by linarith [z1 l t], fun l t ↦ by linarith [z2 l t],
      fun g t ↦ by linarith [z3 g t], z4, fun s t ↦ by linarith [z5 s t], z6, z7, z8,
      fun l t ↦ by linarith [z9 l t], z10, fun g t ↦ by linarith [z11 g t], z12,
      fun s t ↦ by linarith [z13 s t], fun s t ↦ by linarith [z14 s t],
      fun s t ↦ by linarith [z15 s t], fun s t ↦ by linarith [z16 s t]⟩
  · rintro ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩
    have z1 := sum_sum_eq_zero_of_forall
      (f := fun t l ↦ (-p.pRhoPos l t) * (net.fMax l - x.flow l t))
      fun l t ↦ by rw [neg_mul, c1 l t, neg_zero]
    have z2 := sum_sum_eq_zero_of_forall
      (f := fun t l ↦ p.pRhoNeg l t * (x.flow l t - (-net.fMax l)))
      fun l t ↦ by simpa only [sub_neg_eq_add] using c2 l t
    have z3 := sum_sum_eq_zero_of_forall
      (f := fun t g ↦ (-p.pGammaPos g t) * (net.pMax g t - x.gen g t))
      fun g t ↦ by rw [neg_mul, c3 g t, neg_zero]
    have z4 := sum_sum_eq_zero_of_forall
      (f := fun t g ↦ p.pGammaNeg g t * (x.gen g t - net.pMin g t)) c4
    have z5 := sum_sum_eq_zero_of_forall
      (f := fun t s ↦ (-p.pBetaPos s t) * (net.eMax s - x.soc s t.succ))
      fun s t ↦ by rw [neg_mul, c5 s t, neg_zero]
    have z6 := sum_sum_eq_zero_of_forall (f := fun t s ↦ p.pBetaNeg s t * x.soc s t.succ) c6
    have z7 := sum_sum_eq_zero_of_forall (f := fun t s ↦ p.pTauPos s t * x.charge s t) c7
    have z8 := sum_sum_eq_zero_of_forall (f := fun t s ↦ p.pTauNeg s t * x.discharge s t) c8
    have z9 := sum_sum_eq_zero_of_forall
      (f := fun t l ↦ (-d.rhoPos l t) * (p.pF l t - p.pO * net.fMax l))
      fun l t ↦ by rw [neg_mul, c9 l t, neg_zero]
    have z10 := sum_sum_eq_zero_of_forall
      (f := fun t l ↦ d.rhoNeg l t * (-p.pO * net.fMax l - p.pF l t)) c10
    have z11 := sum_sum_eq_zero_of_forall
      (f := fun t g ↦ (-d.gammaPos g t) * (p.pPG g t - p.pO * net.pMax g t))
      fun g t ↦ by rw [neg_mul, c11 g t, neg_zero]
    have z12 := sum_sum_eq_zero_of_forall
      (f := fun t g ↦ d.gammaNeg g t * (p.pO * net.pMin g t - p.pPG g t)) c12
    have z13 := sum_sum_eq_zero_of_forall
      (f := fun t s ↦ (-d.betaPos s t) * (p.pE s t.succ - p.pO * net.eMax s))
      fun s t ↦ by rw [neg_mul, c13 s t, neg_zero]
    have z14 := sum_sum_eq_zero_of_forall (f := fun t s ↦ d.betaNeg s t * (-p.pE s t.succ))
      fun s t ↦ by rw [mul_neg, c14 s t, neg_zero]
    have z15 := sum_sum_eq_zero_of_forall (f := fun t s ↦ d.tauPos s t * (-p.pCh s t))
      fun s t ↦ by rw [mul_neg, c15 s t, neg_zero]
    have z16 := sum_sum_eq_zero_of_forall (f := fun t s ↦ d.tauNeg s t * (-p.pDis s t))
      fun s t ↦ by rw [mul_neg, c16 s t, neg_zero]
    linarith

/-- Any Combined-feasible pair `(x, d)` and Combined-dual-feasible `p` with equal objectives
witness Combined Storage Model primal optimality of `(x, d)`. -/
lemma storageCombinedOptimal_of_eq_dualObj
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hfeas : StorageCombinedFeasible net load x d)
    (hp : StorageCombinedDualFeasible net load p)
    (heq : storageEmissions net x = storageCombinedDualObj net load p) :
    StorageCombinedOptimal net load x d :=
  ⟨hfeas, fun _ _ hfeas' ↦ heq.trans_le (storageCombined_weak_duality hfeas' hp)⟩

/-- Any Combined-feasible pair `(x, d)` and Combined-dual-feasible `p` with equal objectives
witness Combined Storage Model dual optimality of `p`. -/
lemma storageCombinedDualOptimal_of_eq_emissions
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hfeas : StorageCombinedFeasible net load x d)
    (hp : StorageCombinedDualFeasible net load p)
    (heq : storageEmissions net x = storageCombinedDualObj net load p) :
    StorageCombinedDualOptimal net load p :=
  ⟨hp, fun _ hp' ↦ (storageCombined_weak_duality hfeas hp').trans_eq heq⟩

end StorageCombinedDuality

/-! ### Storage LME, Shadow Carbon Intensity, and Carbon Accounts (`Eq. (74)`) -/

section StorageAccounts
variable {N G L S : Type*} {H : ℕ}

/-- Extended Locational Marginal Emission (`Eq. (74)`) for bus `i` at period `t`:
`LME_{i,t} = p_{π,i,t} + p_o * π_{i,t}`. -/
def storageExtendedLME (d : StorageDCOPFDual N G L S H) (p : StorageCombinedDual N G L S H)
    (i : N) (t : Fin H) : ℝ :=
  p.pPi i t + p.pO * d.pi i t

@[grind =]
lemma storageExtendedLME_def (d : StorageDCOPFDual N G L S H) (p : StorageCombinedDual N G L S H)
    (i : N) (t : Fin H) :
    storageExtendedLME d p i t = p.pPi i t + p.pO * d.pi i t := by rfl

/-- Shadow Carbon Intensity for transmission line `l` at period `t`:
`SCI_{l,t} = (p^+_{ρ,l,t} - p^-_{ρ,l,t}) + p_o * (ρ^+_{l,t} - ρ^-_{l,t})`. -/
def storageSCI (d : StorageDCOPFDual N G L S H) (p : StorageCombinedDual N G L S H)
    (l : L) (t : Fin H) : ℝ :=
  p.pRhoPos l t - p.pRhoNeg l t + p.pO * (d.rhoPos l t - d.rhoNeg l t)

@[grind =]
lemma storageSCI_def (d : StorageDCOPFDual N G L S H) (p : StorageCombinedDual N G L S H)
    (l : L) (t : Fin H) :
    storageSCI d p l t =
      p.pRhoPos l t - p.pRhoNeg l t + p.pO * (d.rhoPos l t - d.rhoNeg l t) := by rfl

/-- Load carbon account `LME_{i,t} * P^D_{i,t}` at bus `i` and period `t`. -/
def storageLoadAccount (lme load : N → Fin H → ℝ) (i : N) (t : Fin H) : ℝ :=
  lme i t * load i t

@[grind =]
lemma storageLoadAccount_def (lme load : N → Fin H → ℝ) (i : N) (t : Fin H) :
    storageLoadAccount lme load i t = lme i t * load i t := by rfl

/-- Generator carbon account `(σ_g - LME_{bus(g),t}) * P^G_{g,t}` for generator `g` at
period `t`. -/
def storageGenAccount (net : StorageGridNetwork N G L S H) (lme : N → Fin H → ℝ)
    (pg : G → Fin H → ℝ) (g : G) (t : Fin H) : ℝ :=
  (net.sigma g - lme (net.genBus g) t) * pg g t

@[grind =]
lemma storageGenAccount_def (net : StorageGridNetwork N G L S H) (lme : N → Fin H → ℝ)
    (pg : G → Fin H → ℝ) (g : G) (t : Fin H) :
    storageGenAccount net lme pg g t = (net.sigma g - lme (net.genBus g) t) * pg g t := by rfl

/-- Transmission line carbon account `SCI_{l,t} * |f_{l,t}|` for line `l` at period `t`. -/
def storageLineAccount (sci flow : L → Fin H → ℝ) (l : L) (t : Fin H) : ℝ :=
  sci l t * |flow l t|

@[grind =]
lemma storageLineAccount_def (sci flow : L → Fin H → ℝ) (l : L) (t : Fin H) :
    storageLineAccount sci flow l t = sci l t * |flow l t| := by rfl

/-- Storage unit carbon account `LME_{bus(s),t} * (P^{S+}_{s,t} - P^{S-}_{s,t})` for storage unit
`s` at period `t`. -/
def storageUnitAccount (net : StorageGridNetwork N G L S H) (lme : N → Fin H → ℝ)
    (ch dis : S → Fin H → ℝ) (s : S) (t : Fin H) : ℝ :=
  lme (net.storBus s) t * (ch s t - dis s t)

@[grind =]
lemma storageUnitAccount_def (net : StorageGridNetwork N G L S H) (lme : N → Fin H → ℝ)
    (ch dis : S → Fin H → ℝ) (s : S) (t : Fin H) :
    storageUnitAccount net lme ch dis s t =
      lme (net.storBus s) t * (ch s t - dis s t) := by rfl

end StorageAccounts

end Papers.arxiv_2603_19530
