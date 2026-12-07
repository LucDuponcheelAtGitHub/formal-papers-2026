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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Grid Network, DC-OPF Duality, and LMP Welfare Theorems

Formalization of the DC Optimal Power Flow model, its linear programming
duality, and the LMP Fundamental Theorems of Welfare Economics from
`arXiv:2603.19530v1` (*On Locational Marginal Emissions in Electricity Markets: A Two-Layered
Dispatch Mechanism and Its Fundamental Theorems*):

1. **Grid Network & DC-OPF**:
   - `GridNetwork N G L` carrying bus assignment `genBus : G → N`, oriented transmission lines
     `lineFrom lineTo : L → N`, susceptances `admittance : L → ℝ`, line thermal limits
     `fMax : L → ℝ`, generator bounds `pMin pMax : G → ℝ`, generation costs `cost : G → ℝ`, and
     emissions intensities `sigma : G → ℝ`.
   - `DCOPFPrimal`, `DCOPFDual`, `dcopfCost`, `dcopfEmissions`, `DCOPFFeasible`, `DCOPFOptimal`,
     `DCOPFDualFeasible`, `dcopfDualObj`, and `DCOPFDualOptimal`.
2. **Duality & Complementary Slackness**:
   - Bus–line incidence identities (`sum_bus_gen_eq`, `sum_bus_line_diff`, `sum_bus_line_kvl`),
     exact duality-gap identity (`dcopf_duality_gap_eq`), weak duality (`dcopf_weak_duality`),
     complementary slackness (`dcopf_complementary_slackness_iff`), strong duality via
     unrestricted inequality LP (`dcopf_strong_duality_of_primalOptimal`), and zero duality gap
     for any primal–dual optimal pair (`dcopf_cost_eq_dualObj_of_optimal`).
3. **LMP Welfare Theorems**:
   - Decentralized generator profit maximization (`GenLMPBestResp`),
     the Second Fundamental Theorem (`lmp_second_fundamental_theorem`), and
     the First Fundamental Theorem (`lmp_first_fundamental_theorem`).

## Main declarations

- `Papers.arxiv_2603_19530.GridNetwork`, `Papers.arxiv_2603_19530.DCOPFPrimal`,
  `Papers.arxiv_2603_19530.DCOPFDual`, `Papers.arxiv_2603_19530.dcopfCost`,
  `Papers.arxiv_2603_19530.dcopfEmissions`, `Papers.arxiv_2603_19530.DCOPFFeasible`,
  `Papers.arxiv_2603_19530.DCOPFOptimal`, `Papers.arxiv_2603_19530.DCOPFDualFeasible`,
  `Papers.arxiv_2603_19530.dcopfDualObj`, `Papers.arxiv_2603_19530.DCOPFDualOptimal`.
- `Papers.arxiv_2603_19530.sum_bus_gen_eq`, `Papers.arxiv_2603_19530.sum_bus_line_diff`,
  `Papers.arxiv_2603_19530.sum_bus_line_kvl`.
- `Papers.arxiv_2603_19530.dcopf_duality_gap_eq`, `Papers.arxiv_2603_19530.dcopf_weak_duality`,
  `Papers.arxiv_2603_19530.dcopf_complementary_slackness_iff`,
  `Papers.arxiv_2603_19530.dcopf_strong_duality_of_primalOptimal`,
  `Papers.arxiv_2603_19530.dcopf_cost_eq_dualObj_of_optimal`.
- `Papers.arxiv_2603_19530.GenLMPBestResp`,
  `Papers.arxiv_2603_19530.lmp_second_fundamental_theorem`,
  `Papers.arxiv_2603_19530.lmp_first_fundamental_theorem`.

## Source correspondence

- `managment_science_paper.tex` (`arXiv:2603.19530v1`):
  Section 1.2 (Theorem 1), Section 2.1 (Eq. (DCOPF Model), Eqs. (1)–(6)), and Section 3.1
  (Eq. (35)).

## Formalization Notes

- Theorem 1 (sufficiency item): pure generator LMP-profit maximization together with primal
  feasibility does not prevent suboptimal congestion rents when multiple feasible line-flow
  patterns share the same LMPs; `lmp_first_fundamental_theorem` therefore includes
  line-congestion complementary slackness with respect to a supporting optimal dual
  `(dHat.rhoPos, dHat.rhoNeg)`.
- Dual feasibility (`DCOPFDualFeasible`) matches the dual sign convention `\rho^+, \gamma^+ \le 0`,
  `\rho^-, \gamma^- \ge 0` used in the Combined Model constraints.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2603_19530

/-! ### Grid Network and DC-OPF Formulation (Eq. (DCOPF Model)) -/

/-- Power grid network topology, physical line parameters, and generator cost/emission data. -/
@[ext]
structure GridNetwork (N G L : Type*) where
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
  /-- Minimum generation output `P^{min}_g` of generator `g`. -/
  pMin : G → ℝ
  /-- Maximum generation output `P^{max}_g` of generator `g`. -/
  pMax : G → ℝ
  /-- Unit production cost `c_g` of generator `g`. -/
  cost : G → ℝ
  /-- Unit carbon emission rate `σ_g` of generator `g`. -/
  sigma : G → ℝ

/-- Primal decision variables `(P^G, f, θ)` for the single-period DC-OPF problem. -/
@[ext]
structure DCOPFPrimal (N G L : Type*) where
  /-- Generator active power dispatches `P^G_g`. -/
  gen : G → ℝ
  /-- Line active power flows `f_l`. -/
  flow : L → ℝ
  /-- Nodal voltage phase angles `θ_i`. -/
  angle : N → ℝ

/-- Lagrangian dual variables `(z, π, ρ⁺, ρ⁻, γ⁺, γ⁻)` for `DCOPF(P^D)` matching `[z_l]`,
`[π_i]`, `[ρ^+_l]`, `[ρ^-_l]`, `[γ^+_g]`, `[γ^-_g]`. -/
@[ext]
structure DCOPFDual (N G L : Type*) where
  /-- KVL constraint multipliers `z_l`. -/
  z : L → ℝ
  /-- Nodal power balance multipliers `π_i` (LMPs). -/
  pi : N → ℝ
  /-- Forward line limit multipliers `ρ^+_l ≤ 0`. -/
  rhoPos : L → ℝ
  /-- Backward line limit multipliers `ρ^-_l ≥ 0`. -/
  rhoNeg : L → ℝ
  /-- Generator upper limit multipliers `γ^+_g ≤ 0`. -/
  gammaPos : G → ℝ
  /-- Generator lower limit multipliers `γ^-_g ≥ 0`. -/
  gammaNeg : G → ℝ

section DCOPFTheory

/-- Total generation cost `∑ g, c_g * P^G_g`. -/
@[expose]
def dcopfCost {N G L : Type*} [Fintype G] (net : GridNetwork N G L) (x : DCOPFPrimal N G L) : ℝ :=
  ∑ g : G, net.cost g * x.gen g

@[grind =]
lemma dcopfCost_def {N G L : Type*} [Fintype G] (net : GridNetwork N G L)
    (x : DCOPFPrimal N G L) :
    dcopfCost net x = ∑ g : G, net.cost g * x.gen g := by rfl

/-- Total carbon emissions `∑ g, σ_g * P^G_g`. -/
@[expose]
def dcopfEmissions {N G L : Type*} [Fintype G] (net : GridNetwork N G L)
    (x : DCOPFPrimal N G L) : ℝ :=
  ∑ g : G, net.sigma g * x.gen g

@[grind =]
lemma dcopfEmissions_def {N G L : Type*} [Fintype G] (net : GridNetwork N G L)
    (x : DCOPFPrimal N G L) :
    dcopfEmissions net x = ∑ g : G, net.sigma g * x.gen g := by rfl

/-- DC power flow primal feasibility (Eqs. (1)–(6)) at nodal demand `load`. -/
@[expose]
def DCOPFFeasible {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (load : N → ℝ) (x : DCOPFPrimal N G L) : Prop :=
  (∀ l : L, net.admittance l * (x.angle (net.lineFrom l) - x.angle (net.lineTo l)) -
      x.flow l = 0) ∧
    (∀ i : N, (∑ g : G with net.genBus g = i, x.gen g) -
      (∑ l : L with net.lineFrom l = i, x.flow l) +
      (∑ l : L with net.lineTo l = i, x.flow l) - load i = 0) ∧
    (∀ l : L, x.flow l ≤ net.fMax l) ∧
    (∀ l : L, -net.fMax l ≤ x.flow l) ∧
    (∀ g : G, x.gen g ≤ net.pMax g) ∧
    (∀ g : G, net.pMin g ≤ x.gen g)

lemma dcopfFeasible_def {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (load : N → ℝ) (x : DCOPFPrimal N G L) :
    DCOPFFeasible net load x =
      ((∀ l : L, net.admittance l * (x.angle (net.lineFrom l) - x.angle (net.lineTo l)) -
          x.flow l = 0) ∧
        (∀ i : N, (∑ g : G with net.genBus g = i, x.gen g) -
          (∑ l : L with net.lineFrom l = i, x.flow l) +
          (∑ l : L with net.lineTo l = i, x.flow l) - load i = 0) ∧
        (∀ l : L, x.flow l ≤ net.fMax l) ∧
        (∀ l : L, -net.fMax l ≤ x.flow l) ∧
        (∀ g : G, x.gen g ≤ net.pMax g) ∧
        (∀ g : G, net.pMin g ≤ x.gen g)) := by rfl

@[grind =]
lemma dcopfFeasible_iff {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (load : N → ℝ) (x : DCOPFPrimal N G L) :
    DCOPFFeasible net load x ↔
      ((∀ l : L, net.admittance l * (x.angle (net.lineFrom l) - x.angle (net.lineTo l)) -
          x.flow l = 0) ∧
        (∀ i : N, (∑ g : G with net.genBus g = i, x.gen g) -
          (∑ l : L with net.lineFrom l = i, x.flow l) +
          (∑ l : L with net.lineTo l = i, x.flow l) - load i = 0) ∧
        (∀ l : L, x.flow l ≤ net.fMax l) ∧
        (∀ l : L, -net.fMax l ≤ x.flow l) ∧
        (∀ g : G, x.gen g ≤ net.pMax g) ∧
        (∀ g : G, net.pMin g ≤ x.gen g)) := by rfl

/-- Any feasible DC-OPF dispatch witnesses nonnegativity of thermal line limits `f^{max}_l`. -/
lemma DCOPFFeasible.fMax_nonneg {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load : N → ℝ} {x : DCOPFPrimal N G L}
    (hx : DCOPFFeasible net load x) : ∀ l : L, 0 ≤ net.fMax l :=
  fun l ↦ by linarith [hx.2.2.1 l, hx.2.2.2.1 l]

/-- Any feasible DC-OPF dispatch witnesses `P^{min}_g ≤ P^{max}_g` for every generator. -/
lemma DCOPFFeasible.pMin_le_pMax {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load : N → ℝ} {x : DCOPFPrimal N G L}
    (hx : DCOPFFeasible net load x) : ∀ g : G, net.pMin g ≤ net.pMax g :=
  fun g ↦ (hx.2.2.2.2.2 g).trans (hx.2.2.2.2.1 g)

/-- DC-OPF primal optimality: feasible and minimizes generation cost `dcopfCost net x`. -/
@[expose]
def DCOPFOptimal {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (load : N → ℝ) (x : DCOPFPrimal N G L) : Prop :=
  DCOPFFeasible net load x ∧
    ∀ x' : DCOPFPrimal N G L, DCOPFFeasible net load x' → dcopfCost net x ≤ dcopfCost net x'

lemma dcopfOptimal_def {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (load : N → ℝ) (x : DCOPFPrimal N G L) :
    DCOPFOptimal net load x =
      (DCOPFFeasible net load x ∧
        ∀ x' : DCOPFPrimal N G L, DCOPFFeasible net load x' →
          dcopfCost net x ≤ dcopfCost net x') := by rfl

@[grind =]
lemma dcopfOptimal_iff {N G L : Type*} [Fintype G] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (load : N → ℝ) (x : DCOPFPrimal N G L) :
    DCOPFOptimal net load x ↔
      (DCOPFFeasible net load x ∧
        ∀ x' : DCOPFPrimal N G L, DCOPFFeasible net load x' →
          dcopfCost net x ≤ dcopfCost net x') := by rfl

/-- DC-OPF dual feasibility matching the dual sign convention:
`γ^+_g + γ^-_g + π_{bus(g)} = c_g`,
`-z_l + ρ^+_l + ρ^-_l - π_{from(l)} + π_{to(l)} = 0`,
`∑_{from=i} B_l z_l - ∑_{to=i} B_l z_l = 0`,
`ρ^+, γ^+ ≤ 0`, `ρ^-, γ^- ≥ 0`. -/
@[expose]
def DCOPFDualFeasible {N G L : Type*} [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (d : DCOPFDual N G L) : Prop :=
  (∀ g : G, d.gammaPos g + d.gammaNeg g + d.pi (net.genBus g) = net.cost g) ∧
    (∀ l : L, -d.z l + d.rhoPos l + d.rhoNeg l -
        d.pi (net.lineFrom l) + d.pi (net.lineTo l) = 0) ∧
    (∀ i : N, (∑ l : L with net.lineFrom l = i, net.admittance l * d.z l) -
        (∑ l : L with net.lineTo l = i, net.admittance l * d.z l) = 0) ∧
    (∀ l : L, d.rhoPos l ≤ 0) ∧
    (∀ l : L, 0 ≤ d.rhoNeg l) ∧
    (∀ g : G, d.gammaPos g ≤ 0) ∧
    (∀ g : G, 0 ≤ d.gammaNeg g)

lemma dcopfDualFeasible_def {N G L : Type*} [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (d : DCOPFDual N G L) :
    DCOPFDualFeasible net d =
      ((∀ g : G, d.gammaPos g + d.gammaNeg g + d.pi (net.genBus g) = net.cost g) ∧
        (∀ l : L, -d.z l + d.rhoPos l + d.rhoNeg l -
            d.pi (net.lineFrom l) + d.pi (net.lineTo l) = 0) ∧
        (∀ i : N, (∑ l : L with net.lineFrom l = i, net.admittance l * d.z l) -
            (∑ l : L with net.lineTo l = i, net.admittance l * d.z l) = 0) ∧
        (∀ l : L, d.rhoPos l ≤ 0) ∧
        (∀ l : L, 0 ≤ d.rhoNeg l) ∧
        (∀ g : G, d.gammaPos g ≤ 0) ∧
        (∀ g : G, 0 ≤ d.gammaNeg g)) := by rfl

@[grind =]
lemma dcopfDualFeasible_iff {N G L : Type*} [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (d : DCOPFDual N G L) :
    DCOPFDualFeasible net d ↔
      ((∀ g : G, d.gammaPos g + d.gammaNeg g + d.pi (net.genBus g) = net.cost g) ∧
        (∀ l : L, -d.z l + d.rhoPos l + d.rhoNeg l -
            d.pi (net.lineFrom l) + d.pi (net.lineTo l) = 0) ∧
        (∀ i : N, (∑ l : L with net.lineFrom l = i, net.admittance l * d.z l) -
            (∑ l : L with net.lineTo l = i, net.admittance l * d.z l) = 0) ∧
        (∀ l : L, d.rhoPos l ≤ 0) ∧
        (∀ l : L, 0 ≤ d.rhoNeg l) ∧
        (∀ g : G, d.gammaPos g ≤ 0) ∧
        (∀ g : G, 0 ≤ d.gammaNeg g)) := by rfl

/-- DC-OPF dual objective:
`πᵀ P^D + (ρ⁺ - ρ⁻)ᵀ f^{max} + (γ⁺)ᵀ P^{max} + (γ⁻)ᵀ P^{min}`. -/
@[expose]
def dcopfDualObj {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    (net : GridNetwork N G L) (load : N → ℝ) (d : DCOPFDual N G L) : ℝ :=
  (∑ i : N, d.pi i * load i) +
    (∑ l : L, (d.rhoPos l - d.rhoNeg l) * net.fMax l) +
    (∑ g : G, d.gammaPos g * net.pMax g) +
    (∑ g : G, d.gammaNeg g * net.pMin g)

@[grind =]
lemma dcopfDualObj_def {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    (net : GridNetwork N G L) (load : N → ℝ) (d : DCOPFDual N G L) :
    dcopfDualObj net load d =
      (∑ i : N, d.pi i * load i) +
        (∑ l : L, (d.rhoPos l - d.rhoNeg l) * net.fMax l) +
        (∑ g : G, d.gammaPos g * net.pMax g) +
        (∑ g : G, d.gammaNeg g * net.pMin g) := by rfl

/-- DC-OPF dual optimality: feasible and maximizes `dcopfDualObj net load d`. -/
@[expose]
def DCOPFDualOptimal {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (load : N → ℝ) (d : DCOPFDual N G L) : Prop :=
  DCOPFDualFeasible net d ∧
    ∀ d' : DCOPFDual N G L, DCOPFDualFeasible net d' →
      dcopfDualObj net load d' ≤ dcopfDualObj net load d

lemma dcopfDualOptimal_def {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (load : N → ℝ) (d : DCOPFDual N G L) :
    DCOPFDualOptimal net load d =
      (DCOPFDualFeasible net d ∧
        ∀ d' : DCOPFDual N G L, DCOPFDualFeasible net d' →
          dcopfDualObj net load d' ≤ dcopfDualObj net load d) := by rfl

@[grind =]
lemma dcopfDualOptimal_iff {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    (net : GridNetwork N G L) (load : N → ℝ) (d : DCOPFDual N G L) :
    DCOPFDualOptimal net load d ↔
      (DCOPFDualFeasible net d ∧
        ∀ d' : DCOPFDual N G L, DCOPFDualFeasible net d' →
          dcopfDualObj net load d' ≤ dcopfDualObj net load d) := by rfl

/-- Reindex a nodal sum weighted over generators at each bus into a sum over generators. -/
theorem sum_bus_gen_eq {N G : Type*} [Fintype N] [Fintype G] [DecidableEq N]
    (bus : G → N) (w : N → ℝ) (f : G → ℝ) :
    ∑ i : N, w i * (∑ g : G with bus g = i, f g) = ∑ g : G, w (bus g) * f g := by
  have h1 : ∀ i : N, w i * (∑ g : G with bus g = i, f g) =
      ∑ g : G, if bus g = i then w i * f g else 0 := fun i ↦ by
    rw [Finset.mul_sum, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ by
    have hsingle : (∑ i : N, if bus g = i then w i * f g else 0) = w (bus g) * f g := by
      simp [eq_comm]
    exact hsingle

/-- Dual incidence identity converting nodal net outflow weights to oriented line weight
differences. -/
theorem sum_bus_line_diff {N L : Type*} [Fintype N] [Fintype L] [DecidableEq N]
    (fromN toN : L → N) (w : N → ℝ) (f : L → ℝ) :
    ∑ i : N, w i * ((∑ l : L with fromN l = i, f l) - (∑ l : L with toN l = i, f l)) =
      ∑ l : L, (w (fromN l) - w (toN l)) * f l := by
  have h1 := sum_bus_gen_eq fromN w f
  have h2 := sum_bus_gen_eq toN w f
  calc ∑ i : N, w i * ((∑ l : L with fromN l = i, f l) - (∑ l : L with toN l = i, f l))
      = ∑ i : N, (w i * (∑ l : L with fromN l = i, f l) -
          w i * (∑ l : L with toN l = i, f l)) :=
        Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
    _ = (∑ i : N, w i * (∑ l : L with fromN l = i, f l)) -
          (∑ i : N, w i * (∑ l : L with toN l = i, f l)) := by rw [Finset.sum_sub_distrib]
    _ = (∑ l : L, w (fromN l) * f l) - (∑ l : L, w (toN l) * f l) := by rw [h1, h2]
    _ = ∑ l : L, (w (fromN l) - w (toN l)) * f l := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Adjoint identity equating KVL angle-difference inner products with nodal susceptance-weighted
dual flow balances. -/
theorem sum_bus_line_kvl {N L : Type*} [Fintype N] [Fintype L] [DecidableEq N]
    (fromN toN : L → N) (adm : L → ℝ) (θ : N → ℝ) (z : L → ℝ) :
    ∑ l : L, z l * (adm l * (θ (fromN l) - θ (toN l))) =
      ∑ i : N, θ i * ((∑ l : L with fromN l = i, adm l * z l) -
        (∑ l : L with toN l = i, adm l * z l)) := by
  rw [sum_bus_line_diff]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Exact DC-OPF duality gap identity:
`cᵀ P^G - dcopfDualObj = ∑ l, (-ρ⁺_l)(f^{max}_l - f_l) + ∑ l, ρ⁻_l(f_l + f^{max}_l)`
`+ ∑ g, (-γ⁺_g)(P^{max}_g - P^G_g) + ∑ g, γ⁻_g(P^G_g - P^{min}_g)`. -/
theorem dcopf_duality_gap_eq {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hkvl : ∀ l : L, net.admittance l * (x.angle (net.lineFrom l) - x.angle (net.lineTo l)) -
      x.flow l = 0)
    (hfb : ∀ i : N, (∑ g : G with net.genBus g = i, x.gen g) -
      (∑ l : L with net.lineFrom l = i, x.flow l) +
      (∑ l : L with net.lineTo l = i, x.flow l) - load i = 0)
    (hd : DCOPFDualFeasible net d) :
    dcopfCost net x - dcopfDualObj net load d =
      (∑ l : L, (-d.rhoPos l) * (net.fMax l - x.flow l)) +
        (∑ l : L, d.rhoNeg l * (x.flow l - (-net.fMax l))) +
        (∑ g : G, (-d.gammaPos g) * (net.pMax g - x.gen g)) +
        (∑ g : G, d.gammaNeg g * (x.gen g - net.pMin g)) := by
  rcases hd with ⟨hgd, hld, htd, _, _, _, _⟩
  have hc : dcopfCost net x =
      (∑ g : G, d.gammaPos g * x.gen g) + (∑ g : G, d.gammaNeg g * x.gen g) +
        (∑ g : G, d.pi (net.genBus g) * x.gen g) := by
    simp only [dcopfCost_def]
    calc ∑ g : G, net.cost g * x.gen g
        = ∑ g : G, (d.gammaPos g + d.gammaNeg g + d.pi (net.genBus g)) * x.gen g :=
          Finset.sum_congr rfl fun g _ ↦ by rw [hgd g]
      _ = ∑ g : G, (d.gammaPos g * x.gen g + d.gammaNeg g * x.gen g +
            d.pi (net.genBus g) * x.gen g) :=
          Finset.sum_congr rfl fun g _ ↦ by ring
      _ = (∑ g : G, d.gammaPos g * x.gen g) + (∑ g : G, d.gammaNeg g * x.gen g) +
            (∑ g : G, d.pi (net.genBus g) * x.gen g) := by
          simp [Finset.sum_add_distrib]
  have hpi_gen : ∑ g : G, d.pi (net.genBus g) * x.gen g =
      (∑ i : N, d.pi i * load i) +
        ∑ l : L, (d.pi (net.lineFrom l) - d.pi (net.lineTo l)) * x.flow l := by
    have hbus : ∀ i : N, (∑ g : G with net.genBus g = i, x.gen g) =
        load i + ((∑ l : L with net.lineFrom l = i, x.flow l) -
          (∑ l : L with net.lineTo l = i, x.flow l)) := fun i ↦ by
      linarith [hfb i]
    calc ∑ g : G, d.pi (net.genBus g) * x.gen g
        = ∑ i : N, d.pi i * (∑ g : G with net.genBus g = i, x.gen g) :=
          (sum_bus_gen_eq net.genBus d.pi x.gen).symm
      _ = ∑ i : N, (d.pi i * load i + d.pi i *
            ((∑ l : L with net.lineFrom l = i, x.flow l) -
              (∑ l : L with net.lineTo l = i, x.flow l))) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hbus i, mul_add]
      _ = (∑ i : N, d.pi i * load i) +
            ∑ l : L, (d.pi (net.lineFrom l) - d.pi (net.lineTo l)) * x.flow l := by
          rw [Finset.sum_add_distrib, sum_bus_line_diff]
  have hpi_line : ∑ l : L, (d.pi (net.lineFrom l) - d.pi (net.lineTo l)) * x.flow l =
      (∑ l : L, d.rhoPos l * x.flow l) + (∑ l : L, d.rhoNeg l * x.flow l) -
        ∑ l : L, d.z l * x.flow l := by
    have hl : ∀ l : L, (d.pi (net.lineFrom l) - d.pi (net.lineTo l)) * x.flow l =
        d.rhoPos l * x.flow l + d.rhoNeg l * x.flow l - d.z l * x.flow l := fun l ↦ by
      have h' : d.pi (net.lineFrom l) - d.pi (net.lineTo l) =
          d.rhoPos l + d.rhoNeg l - d.z l := by linarith [hld l]
      rw [h']; ring
    simp_rw [hl, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hzx : ∑ l : L, d.z l * x.flow l = 0 := by
    calc ∑ l : L, d.z l * x.flow l
        = ∑ l : L, d.z l * (net.admittance l * (x.angle (net.lineFrom l) -
            x.angle (net.lineTo l))) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [sub_eq_zero.mp (hkvl l)]
      _ = ∑ i : N, x.angle i * ((∑ l : L with net.lineFrom l = i, net.admittance l * d.z l) -
            (∑ l : L with net.lineTo l = i, net.admittance l * d.z l)) :=
          sum_bus_line_kvl net.lineFrom net.lineTo net.admittance x.angle d.z
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [htd i, mul_zero]
  rw [hc, hpi_gen, hpi_line, hzx, sub_zero, dcopfDualObj_def]
  simp only [sub_neg_eq_add, mul_add, mul_sub, sub_mul, neg_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- Weak duality for DC-OPF: `dcopfDualObj net load d ≤ dcopfCost net x` for all feasible
primal `x` and dual `d`. -/
theorem dcopf_weak_duality {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hx : DCOPFFeasible net load x) (hd : DCOPFDualFeasible net d) :
    dcopfDualObj net load d ≤ dcopfCost net x := by
  have hgap := dcopf_duality_gap_eq hx.1 hx.2.1 hd
  have h1 : 0 ≤ ∑ l : L, (-d.rhoPos l) * (net.fMax l - x.flow l) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (neg_nonneg.mpr (hd.2.2.2.1 l))
      (sub_nonneg.mpr (hx.2.2.1 l))
  have h2 : 0 ≤ ∑ l : L, d.rhoNeg l * (x.flow l - (-net.fMax l)) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hd.2.2.2.2.1 l) (sub_nonneg.mpr (hx.2.2.2.1 l))
  have h3 : 0 ≤ ∑ g : G, (-d.gammaPos g) * (net.pMax g - x.gen g) :=
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (neg_nonneg.mpr (hd.2.2.2.2.2.1 g))
      (sub_nonneg.mpr (hx.2.2.2.2.1 g))
  have h4 : 0 ≤ ∑ g : G, d.gammaNeg g * (x.gen g - net.pMin g) :=
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (hd.2.2.2.2.2.2 g) (sub_nonneg.mpr (hx.2.2.2.2.2 g))
  linarith

/-- Complementary slackness characterization for DC-OPF primal–dual optimality. -/
theorem dcopf_complementary_slackness_iff {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hx : DCOPFFeasible net load x) (hd : DCOPFDualFeasible net d) :
    dcopfCost net x = dcopfDualObj net load d ↔
      (∀ l : L, d.rhoPos l * (net.fMax l - x.flow l) = 0) ∧
        (∀ l : L, d.rhoNeg l * (x.flow l + net.fMax l) = 0) ∧
        (∀ g : G, d.gammaPos g * (net.pMax g - x.gen g) = 0) ∧
        (∀ g : G, d.gammaNeg g * (x.gen g - net.pMin g) = 0) := by
  have hgap := dcopf_duality_gap_eq hx.1 hx.2.1 hd
  have h1 : ∀ l : L, 0 ≤ (-d.rhoPos l) * (net.fMax l - x.flow l) := fun l ↦
    mul_nonneg (neg_nonneg.mpr (hd.2.2.2.1 l)) (sub_nonneg.mpr (hx.2.2.1 l))
  have h2 : ∀ l : L, 0 ≤ d.rhoNeg l * (x.flow l - (-net.fMax l)) := fun l ↦
    mul_nonneg (hd.2.2.2.2.1 l) (sub_nonneg.mpr (hx.2.2.2.1 l))
  have h3 : ∀ g : G, 0 ≤ (-d.gammaPos g) * (net.pMax g - x.gen g) := fun g ↦
    mul_nonneg (neg_nonneg.mpr (hd.2.2.2.2.2.1 g)) (sub_nonneg.mpr (hx.2.2.2.2.1 g))
  have h4 : ∀ g : G, 0 ≤ d.gammaNeg g * (x.gen g - net.pMin g) := fun g ↦
    mul_nonneg (hd.2.2.2.2.2.2 g) (sub_nonneg.mpr (hx.2.2.2.2.2 g))
  constructor
  · intro heq
    have hzero : (∑ l : L, (-d.rhoPos l) * (net.fMax l - x.flow l)) +
        (∑ l : L, d.rhoNeg l * (x.flow l - (-net.fMax l))) +
        (∑ g : G, (-d.gammaPos g) * (net.pMax g - x.gen g)) +
        (∑ g : G, d.gammaNeg g * (x.gen g - net.pMin g)) = 0 := by linarith
    have hs1 : ∑ l : L, (-d.rhoPos l) * (net.fMax l - x.flow l) = 0 :=
      le_antisymm (by linarith [Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ h2 l,
        Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ h3 g,
        Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ h4 g])
        (Finset.sum_nonneg fun l _ ↦ h1 l)
    have hs2 : ∑ l : L, d.rhoNeg l * (x.flow l - (-net.fMax l)) = 0 :=
      le_antisymm (by linarith [Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ h1 l,
        Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ h3 g,
        Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ h4 g])
        (Finset.sum_nonneg fun l _ ↦ h2 l)
    have hs3 : ∑ g : G, (-d.gammaPos g) * (net.pMax g - x.gen g) = 0 :=
      le_antisymm (by linarith [Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ h1 l,
        Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ h2 l,
        Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ h4 g])
        (Finset.sum_nonneg fun g _ ↦ h3 g)
    have hs4 : ∑ g : G, d.gammaNeg g * (x.gen g - net.pMin g) = 0 :=
      le_antisymm (by linarith [Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ h1 l,
        Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ h2 l,
        Finset.sum_nonneg (s := Finset.univ) fun g _ ↦ h3 g])
        (Finset.sum_nonneg fun g _ ↦ h4 g)
    refine ⟨fun l ↦ ?_, fun l ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
    · have hl := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ h1 l').mp hs1 l (Finset.mem_univ l)
      linarith
    · have hl := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ h2 l').mp hs2 l (Finset.mem_univ l)
      linarith
    · have hg := (Finset.sum_eq_zero_iff_of_nonneg fun g' _ ↦ h3 g').mp hs3 g (Finset.mem_univ g)
      linarith
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun g' _ ↦ h4 g').mp hs4 g (Finset.mem_univ g)
  · rintro ⟨c1, c2, c3, c4⟩
    have hs1 : ∑ l : L, (-d.rhoPos l) * (net.fMax l - x.flow l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [neg_mul, c1 l, neg_zero]
    have hs2 : ∑ l : L, d.rhoNeg l * (x.flow l - (-net.fMax l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simpa [sub_neg_eq_add] using c2 l
    have hs3 : ∑ g : G, (-d.gammaPos g) * (net.pMax g - x.gen g) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by rw [neg_mul, c3 g, neg_zero]
    have hs4 : ∑ g : G, d.gammaNeg g * (x.gen g - net.pMin g) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ c4 g
    linarith

/-- Any primal-feasible `x` and dual-feasible `d` with equal objectives witness DC-OPF primal
optimality of `x`. -/
lemma dcopfOptimal_of_eq_dualObj {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hx : DCOPFFeasible net load x) (hd : DCOPFDualFeasible net d)
    (heq : dcopfCost net x = dcopfDualObj net load d) : DCOPFOptimal net load x :=
  ⟨hx, fun _ hx' ↦ heq.trans_le (dcopf_weak_duality hx' hd)⟩

/-- Any primal-feasible `x` and dual-feasible `d` with equal objectives witness DC-OPF dual
optimality of `d`. -/
lemma dcopfDualOptimal_of_eq_cost {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hx : DCOPFFeasible net load x) (hd : DCOPFDualFeasible net d)
    (heq : dcopfCost net x = dcopfDualObj net load d) : DCOPFDualOptimal net load d :=
  ⟨hd, fun _ hd' ↦ (dcopf_weak_duality hx hd').trans_eq heq⟩

/-! ### Reduction of `DCOPF` to Unrestricted Inequality LP and Strong Duality -/

/-- Row index type for rewriting `DCOPF(P^D)` in `Ax ≥ b` inequality form. -/
abbrev DCOPFRow (N G L : Type*) := L ⊕ L ⊕ N ⊕ N ⊕ L ⊕ L ⊕ G ⊕ G

/-- Variable index type `(P^G, f, θ)` for `DCOPF(P^D)`. -/
abbrev DCOPFVar (N G L : Type*) := G ⊕ L ⊕ N

private def dcopfToVar {N G L : Type*} (x : DCOPFPrimal N G L) : DCOPFVar N G L → ℝ
  | .inl g => x.gen g
  | .inr (.inl l) => x.flow l
  | .inr (.inr i) => x.angle i

private def varToDCOPF {N G L : Type*} (v : DCOPFVar N G L → ℝ) : DCOPFPrimal N G L where
  gen g := v (.inl g)
  flow l := v (.inr (.inl l))
  angle i := v (.inr (.inr i))

private def ineqMulToDCOPFDual {N G L : Type*} (y : DCOPFRow N G L → ℝ) : DCOPFDual N G L where
  z l := y (.inr (.inl l)) - y (.inl l)
  pi i := y (.inr (.inr (.inl i))) - y (.inr (.inr (.inr (.inl i))))
  rhoPos l := -y (.inr (.inr (.inr (.inr (.inl l)))))
  rhoNeg l := y (.inr (.inr (.inr (.inr (.inr (.inl l))))))
  gammaPos g := -y (.inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))))
  gammaNeg g := y (.inr (.inr (.inr (.inr (.inr (.inr (.inr g)))))))

private def dcopfIneqMat {N G L : Type*} [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) : Matrix (DCOPFRow N G L) (DCOPFVar N G L) ℝ :=
  Matrix.of fun r v ↦
    match r, v with
    | .inl l, .inr (.inl l') => if l = l' then 1 else 0
    | .inl l, .inr (.inr i) =>
      (if net.lineFrom l = i then -net.admittance l else 0) +
        (if net.lineTo l = i then net.admittance l else 0)
    | .inr (.inl l), .inr (.inl l') => if l = l' then -1 else 0
    | .inr (.inl l), .inr (.inr i) =>
      (if net.lineFrom l = i then net.admittance l else 0) +
        (if net.lineTo l = i then -net.admittance l else 0)
    | .inr (.inr (.inl i)), .inl g => if net.genBus g = i then 1 else 0
    | .inr (.inr (.inl i)), .inr (.inl l) =>
      (if net.lineFrom l = i then -1 else 0) + (if net.lineTo l = i then 1 else 0)
    | .inr (.inr (.inr (.inl i))), .inl g => if net.genBus g = i then -1 else 0
    | .inr (.inr (.inr (.inl i))), .inr (.inl l) =>
      (if net.lineFrom l = i then 1 else 0) + (if net.lineTo l = i then -1 else 0)
    | .inr (.inr (.inr (.inr (.inl l)))), .inr (.inl l') => if l = l' then -1 else 0
    | .inr (.inr (.inr (.inr (.inr (.inl l))))), .inr (.inl l') => if l = l' then 1 else 0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))), .inl g' => if g = g' then -1 else 0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr g)))))), .inl g' => if g = g' then 1 else 0
    | _, _ => 0

private def dcopfIneqRhs {N G L : Type*} (net : GridNetwork N G L) (load : N → ℝ) :
    DCOPFRow N G L → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl i)) => load i
  | .inr (.inr (.inr (.inl i))) => -load i
  | .inr (.inr (.inr (.inr (.inl l)))) => -net.fMax l
  | .inr (.inr (.inr (.inr (.inr (.inl l))))) => -net.fMax l
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => -net.pMax g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr g)))))) => net.pMin g

private def dcopfIneqCost {N G L : Type*} (net : GridNetwork N G L) : DCOPFVar N G L → ℝ
  | .inl g => net.cost g
  | .inr _ => 0

private lemma sum_ite_eq_mul {α β : Type*} [Fintype α] [DecidableEq β]
    (p : α → β) (b : β) (c : α → ℝ) (f : α → ℝ) :
    ∑ a : α, (if p a = b then c a else 0) * f a = ∑ a : α with p a = b, c a * f a := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp

private lemma sum_ite_one_mul {α β : Type*} [Fintype α] [DecidableEq β]
    (p : α → β) (b : β) (f : α → ℝ) :
    ∑ a : α, (if p a = b then (1 : ℝ) else 0) * f a = ∑ a : α with p a = b, f a := by
  simpa using sum_ite_eq_mul p b (fun _ ↦ 1) f

private lemma sum_ite_neg_one_mul {α β : Type*} [Fintype α] [DecidableEq β]
    (p : α → β) (b : β) (f : α → ℝ) :
    ∑ a : α, (if p a = b then (-1 : ℝ) else 0) * f a = -(∑ a : α with p a = b, f a) := by
  rw [sum_ite_eq_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma dcopfIneqMat_mulVec_kvlPos {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (v : DCOPFVar N G L → ℝ) (l : L) :
    (dcopfIneqMat net *ᵥ v) (.inl l) =
      v (.inr (.inl l)) - net.admittance l *
        (v (.inr (.inr (net.lineFrom l))) - v (.inr (.inr (net.lineTo l)))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [dcopfIneqMat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_mul,
    one_mul, Fintype.sum_ite_eq]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq]
  ring

private lemma dcopfIneqMat_mulVec_kvlNeg {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (v : DCOPFVar N G L → ℝ) (l : L) :
    (dcopfIneqMat net *ᵥ v) (.inr (.inl l)) =
      net.admittance l *
        (v (.inr (.inr (net.lineFrom l))) - v (.inr (.inr (net.lineTo l)))) -
        v (.inr (.inl l)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [dcopfIneqMat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_mul,
    neg_one_mul, Fintype.sum_ite_eq]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq]
  ring

private lemma dcopfIneqMat_mulVec_fbPos {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (v : DCOPFVar N G L → ℝ) (i : N) :
    (dcopfIneqMat net *ᵥ v) (.inr (.inr (.inl i))) =
      (∑ g : G with net.genBus g = i, v (.inl g)) -
        (∑ l : L with net.lineFrom l = i, v (.inr (.inl l))) +
        ∑ l : L with net.lineTo l = i, v (.inr (.inl l)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [dcopfIneqMat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_one_mul, sum_ite_neg_one_mul]
  ring

private lemma dcopfIneqMat_mulVec_fbNeg {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (v : DCOPFVar N G L → ℝ) (i : N) :
    (dcopfIneqMat net *ᵥ v) (.inr (.inr (.inr (.inl i)))) =
      -(∑ g : G with net.genBus g = i, v (.inl g)) +
        (∑ l : L with net.lineFrom l = i, v (.inr (.inl l))) -
        ∑ l : L with net.lineTo l = i, v (.inr (.inl l)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [dcopfIneqMat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_one_mul, sum_ite_neg_one_mul]
  ring

private lemma dcopfIneqMat_mulVec_fMax {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (v : DCOPFVar N G L → ℝ) (l : L) :
    (dcopfIneqMat net *ᵥ v) (.inr (.inr (.inr (.inr (.inl l))))) = -v (.inr (.inl l)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [dcopfIneqMat]

private lemma dcopfIneqMat_mulVec_fMin {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (v : DCOPFVar N G L → ℝ) (l : L) :
    (dcopfIneqMat net *ᵥ v) (.inr (.inr (.inr (.inr (.inr (.inl l)))))) = v (.inr (.inl l)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [dcopfIneqMat]

private lemma dcopfIneqMat_mulVec_pMax {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (v : DCOPFVar N G L → ℝ) (g : G) :
    (dcopfIneqMat net *ᵥ v) (.inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))) = -v (.inl g) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [dcopfIneqMat]

private lemma dcopfIneqMat_mulVec_pMin {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (v : DCOPFVar N G L → ℝ) (g : G) :
    (dcopfIneqMat net *ᵥ v) (.inr (.inr (.inr (.inr (.inr (.inr (.inr g))))))) = v (.inl g) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [dcopfIneqMat]

private lemma dcopfIneqMat_transpose_mulVec_gen {N G L : Type*} [Fintype N] [Fintype G]
    [Fintype L] [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (y : DCOPFRow N G L → ℝ) (g : G) :
    ((dcopfIneqMat net)ᵀ *ᵥ y) (.inl g) =
      (y (.inr (.inr (.inl (net.genBus g)))) - y (.inr (.inr (.inr (.inl (net.genBus g)))))) -
        y (.inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))) +
        y (.inr (.inr (.inr (.inr (.inr (.inr (.inr g))))))) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_sum_type, Matrix.transpose_apply, dcopfIneqMat, Matrix.of_apply,
    zero_mul, Finset.sum_const_zero, zero_add]
  simp only [ite_mul, one_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_ite_eq']
  ring

private lemma dcopfIneqMat_transpose_mulVec_flow {N G L : Type*} [Fintype N] [Fintype G]
    [Fintype L] [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (y : DCOPFRow N G L → ℝ) (l : L) :
    ((dcopfIneqMat net)ᵀ *ᵥ y) (.inr (.inl l)) =
      (y (.inl l) - y (.inr (.inl l))) -
        (y (.inr (.inr (.inl (net.lineFrom l)))) -
          y (.inr (.inr (.inr (.inl (net.lineFrom l)))))) +
        (y (.inr (.inr (.inl (net.lineTo l)))) -
          y (.inr (.inr (.inr (.inl (net.lineTo l)))))) -
        y (.inr (.inr (.inr (.inr (.inl l))))) +
        y (.inr (.inr (.inr (.inr (.inr (.inl l)))))) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_sum_type, Matrix.transpose_apply, dcopfIneqMat, Matrix.of_apply,
    zero_mul, Finset.sum_const_zero, add_zero]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, neg_one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma dcopfIneqMat_transpose_mulVec_angle {N G L : Type*} [Fintype N] [Fintype G]
    [Fintype L] [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (y : DCOPFRow N G L → ℝ) (i : N) :
    ((dcopfIneqMat net)ᵀ *ᵥ y) (.inr (.inr i)) =
      (∑ l : L with net.lineFrom l = i, net.admittance l * (y (.inr (.inl l)) - y (.inl l))) -
        ∑ l : L with net.lineTo l = i, net.admittance l * (y (.inr (.inl l)) - y (.inl l)) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_sum_type, Matrix.transpose_apply, dcopfIneqMat, Matrix.of_apply,
    zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_eq_mul, mul_sub, Finset.sum_sub_distrib,
    neg_mul, Finset.sum_neg_distrib]
  ring

private lemma dcopfIneq_primal_iff {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (load : N → ℝ) (v : DCOPFVar N G L → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (dcopfIneqMat net)
        (dcopfIneqRhs net load) v ↔
      DCOPFFeasible net load (varToDCOPF v) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  constructor
  · intro h
    refine ⟨fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
    · have h1 := h (.inl l)
      have h2 := h (.inr (.inl l))
      rw [dcopfIneqMat_mulVec_kvlPos] at h1
      rw [dcopfIneqMat_mulVec_kvlNeg] at h2
      simp only [dcopfIneqRhs, varToDCOPF] at h1 h2 ⊢
      linarith
    · have h1 := h (.inr (.inr (.inl i)))
      have h2 := h (.inr (.inr (.inr (.inl i))))
      rw [dcopfIneqMat_mulVec_fbPos] at h1
      rw [dcopfIneqMat_mulVec_fbNeg] at h2
      simp only [dcopfIneqRhs, varToDCOPF] at h1 h2 ⊢
      linarith
    · have h1 := h (.inr (.inr (.inr (.inr (.inl l)))))
      rw [dcopfIneqMat_mulVec_fMax] at h1
      simp only [dcopfIneqRhs, varToDCOPF] at h1 ⊢
      linarith
    · have h1 := h (.inr (.inr (.inr (.inr (.inr (.inl l))))))
      rw [dcopfIneqMat_mulVec_fMin] at h1
      simp only [dcopfIneqRhs, varToDCOPF] at h1 ⊢
      linarith
    · have h1 := h (.inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))))
      rw [dcopfIneqMat_mulVec_pMax] at h1
      simp only [dcopfIneqRhs, varToDCOPF] at h1 ⊢
      linarith
    · have h1 := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr g)))))))
      rw [dcopfIneqMat_mulVec_pMin] at h1
      simp only [dcopfIneqRhs, varToDCOPF] at h1 ⊢
      linarith
  · rintro ⟨hkvl, hfb, hfmax, hfmin, hpmax, hpmin⟩ r
    simp only [varToDCOPF] at hkvl hfb hfmax hfmin hpmax hpmin
    rcases r with l | l | i | i | l | l | g | g
    · rw [dcopfIneqMat_mulVec_kvlPos]; simp only [dcopfIneqRhs]; linarith [hkvl l]
    · rw [dcopfIneqMat_mulVec_kvlNeg]; simp only [dcopfIneqRhs]; linarith [hkvl l]
    · rw [dcopfIneqMat_mulVec_fbPos]; simp only [dcopfIneqRhs]; linarith [hfb i]
    · rw [dcopfIneqMat_mulVec_fbNeg]; simp only [dcopfIneqRhs]; linarith [hfb i]
    · rw [dcopfIneqMat_mulVec_fMax]; simp only [dcopfIneqRhs]; linarith [hfmax l]
    · rw [dcopfIneqMat_mulVec_fMin]; simp only [dcopfIneqRhs]; linarith [hfmin l]
    · rw [dcopfIneqMat_mulVec_pMax]; simp only [dcopfIneqRhs]; linarith [hpmax g]
    · rw [dcopfIneqMat_mulVec_pMin]; simp only [dcopfIneqRhs]; linarith [hpmin g]

private lemma dcopfIneq_dual_of_feasible {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] [DecidableEq G] [DecidableEq L]
    (net : GridNetwork N G L) (load : N → ℝ) {y : DCOPFRow N G L → ℝ}
    (hy : LinearProgramming.IsUnrestrictedIneqDualFeasible (dcopfIneqMat net)
      (dcopfIneqCost net) y) :
    DCOPFDualFeasible net (ineqMulToDCOPFDual y) ∧
      dcopfDualObj net load (ineqMulToDCOPFDual y) = dcopfIneqRhs net load ⬝ᵥ y := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff] at hy
  rcases hy with ⟨hAt, hy0⟩
  refine ⟨⟨fun g ↦ ?_, fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun g ↦ ?_,
      fun g ↦ ?_⟩, ?_⟩
  · have hg := congrFun hAt (.inl g)
    rw [dcopfIneqMat_transpose_mulVec_gen] at hg
    simp only [ineqMulToDCOPFDual, dcopfIneqCost] at hg ⊢
    linarith
  · have hl := congrFun hAt (.inr (.inl l))
    rw [dcopfIneqMat_transpose_mulVec_flow] at hl
    simp only [ineqMulToDCOPFDual, dcopfIneqCost] at hl ⊢
    linarith
  · have hi := congrFun hAt (.inr (.inr i))
    rw [dcopfIneqMat_transpose_mulVec_angle] at hi
    simp only [ineqMulToDCOPFDual, dcopfIneqCost] at hi ⊢
    exact hi
  · exact neg_nonpos.mpr (hy0 (.inr (.inr (.inr (.inr (.inl l))))))
  · exact hy0 (.inr (.inr (.inr (.inr (.inr (.inl l))))))
  · exact neg_nonpos.mpr (hy0 (.inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))))
  · exact hy0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr g)))))))
  · simp only [dcopfDualObj_def, ineqMulToDCOPFDual, dcopfIneqRhs, dotProduct,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add]
    simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp_rw [mul_comm _ (load _), mul_comm _ (net.fMax _), mul_comm _ (net.pMax _),
      mul_comm _ (net.pMin _)]
    ring

/-- **Strong duality for DC-OPF**: every primal optimal solution `x` admits an optimal dual solution
`d` satisfying `dcopfCost net x = dcopfDualObj net load d`. -/
theorem dcopf_strong_duality_of_primalOptimal {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} (hx : DCOPFOptimal net load x) :
    ∃ d : DCOPFDual N G L, DCOPFDualOptimal net load d ∧
      dcopfCost net x = dcopfDualObj net load d := by
  classical
  have hvar : varToDCOPF (dcopfToVar x) = x := rfl
  have hprim : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (dcopfIneqMat net)
      (dcopfIneqRhs net load) (dcopfIneqCost net) (dcopfToVar x) := by
    refine ⟨(dcopfIneq_primal_iff net load (dcopfToVar x)).mpr (hvar ▸ hx.1), fun v' hv' ↦ ?_⟩
    · have hopt := hx.2 (varToDCOPF v') ((dcopfIneq_primal_iff net load v').mp hv')
      simpa only [dcopfCost_def, dcopfIneqCost, dotProduct, Fintype.sum_sum_type, zero_mul,
        Finset.sum_const_zero, add_zero, dcopfToVar, varToDCOPF] using hopt
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal hprim
  obtain ⟨hd_feas, hd_obj⟩ := dcopfIneq_dual_of_feasible net load hy.isUnrestrictedIneqDualFeasible
  have hcost_eq : dcopfCost net x = dcopfDualObj net load (ineqMulToDCOPFDual y) := by
    rw [hd_obj, hEq]
    simp only [dcopfCost_def, dcopfIneqCost, dotProduct, Fintype.sum_sum_type, zero_mul,
      Finset.sum_const_zero, add_zero, dcopfToVar]
  exact ⟨ineqMulToDCOPFDual y, dcopfDualOptimal_of_eq_cost hx.1 hd_feas hcost_eq, hcost_eq⟩

/-- **Zero duality gap for arbitrary DC-OPF optima**: any primal optimal dispatch `x` and any
dual optimal multiplier tuple `d` achieve equal primal and dual objectives. -/
theorem dcopf_cost_eq_dualObj_of_optimal {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hx : DCOPFOptimal net load x) (hd : DCOPFDualOptimal net load d) :
    dcopfCost net x = dcopfDualObj net load d := by
  obtain ⟨dStar, hdStar, hEq⟩ := dcopf_strong_duality_of_primalOptimal hx
  have hle : dcopfDualObj net load d ≤ dcopfCost net x := dcopf_weak_duality hx.1 hd.1
  have hge : dcopfCost net x ≤ dcopfDualObj net load d := hEq ▸ hd.2 dStar hdStar.1
  exact le_antisymm hge hle

/-! ### LMP Welfare Theorems (`Theorem 1`, `Eq. (35)`) -/

/-- Decentralized profit-maximizing / cost-minimizing generator set `P^{G*}_g(LMP)`
(`Eq. (35)`): `P^G_g ∈ [P^{min}_g, P^{max}_g]` minimizes `(c_g - LMP_{bus(g)}) * P^G_g`. -/
@[expose]
def GenLMPBestResp {N G L : Type*} (net : GridNetwork N G L) (lmp : N → ℝ) (g : G)
    (pg : ℝ) : Prop :=
  net.pMin g ≤ pg ∧ pg ≤ net.pMax g ∧
    ∀ pg', net.pMin g ≤ pg' → pg' ≤ net.pMax g →
      (net.cost g - lmp (net.genBus g)) * pg ≤ (net.cost g - lmp (net.genBus g)) * pg'

lemma genLMPBestResp_def {N G L : Type*} (net : GridNetwork N G L) (lmp : N → ℝ) (g : G)
    (pg : ℝ) :
    GenLMPBestResp net lmp g pg =
      (net.pMin g ≤ pg ∧ pg ≤ net.pMax g ∧
        ∀ pg', net.pMin g ≤ pg' → pg' ≤ net.pMax g →
          (net.cost g - lmp (net.genBus g)) * pg ≤ (net.cost g - lmp (net.genBus g)) * pg') :=
  by rfl

@[grind =]
lemma genLMPBestResp_iff {N G L : Type*} (net : GridNetwork N G L) (lmp : N → ℝ) (g : G)
    (pg : ℝ) :
    GenLMPBestResp net lmp g pg ↔
      (net.pMin g ≤ pg ∧ pg ≤ net.pMax g ∧
        ∀ pg', net.pMin g ≤ pg' → pg' ≤ net.pMax g →
          (net.cost g - lmp (net.genBus g)) * pg ≤
            (net.cost g - lmp (net.genBus g)) * pg') := by rfl

/-- Complementary slackness at any optimal DC-OPF primal–dual pair yields generator LMP best
response `GenLMPBestResp net d.pi g (x.gen g)` for every generator `g`. -/
lemma lmp_compSlack_of_dcopfOptimal {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hx : DCOPFOptimal net load x) (hd : DCOPFDualOptimal net load d) :
    ∀ g : G, GenLMPBestResp net d.pi g (x.gen g) := by
  have heq : dcopfCost net x = dcopfDualObj net load d := dcopf_cost_eq_dualObj_of_optimal hx hd
  have hcs := (dcopf_complementary_slackness_iff hx.1 hd.1).mp heq
  intro g
  refine ⟨hx.1.2.2.2.2.2 g, hx.1.2.2.2.2.1 g, fun pg' hpmin hpmax ↦ ?_⟩
  have hc := hd.1.1 g
  have hdiff : net.cost g - d.pi (net.genBus g) = d.gammaPos g + d.gammaNeg g := by linarith
  rw [hdiff]
  have hp1 : d.gammaPos g * (pg' - x.gen g) ≥ d.gammaPos g * (net.pMax g - x.gen g) :=
    mul_le_mul_of_nonpos_left (by linarith) (hd.1.2.2.2.2.2.1 g)
  have hp2 : d.gammaNeg g * (pg' - x.gen g) ≥ d.gammaNeg g * (net.pMin g - x.gen g) :=
    mul_le_mul_of_nonneg_left (by linarith) (hd.1.2.2.2.2.2.2 g)
  have h3 : d.gammaPos g * (net.pMax g - x.gen g) = 0 := hcs.2.2.1 g
  have h4 : d.gammaNeg g * (x.gen g - net.pMin g) = 0 := hcs.2.2.2 g
  nlinarith

/-- **Second Fundamental Theorem of LMP Welfare (`Theorem 1`, necessity item)**: for any optimal
DC-OPF dispatch `x`, there exists an LMP vector `π` (from an optimal DC-OPF dual) such that every
generator's dispatch `x.gen g` solves its decentralized profit maximization problem
`GenLMPBestResp net π g`. -/
theorem lmp_second_fundamental_theorem {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} (hx : DCOPFOptimal net load x) :
    ∃ π : N → ℝ, (∃ d : DCOPFDual N G L, DCOPFDualOptimal net load d ∧ d.pi = π) ∧
      ∀ g : G, GenLMPBestResp net π g (x.gen g) := by
  obtain ⟨d, hd, _⟩ := dcopf_strong_duality_of_primalOptimal hx
  exact ⟨d.pi, ⟨d, hd, rfl⟩, lmp_compSlack_of_dcopfOptimal hx hd⟩

/-- **First Fundamental Theorem of LMP Welfare (`Theorem 1`, sufficiency item)** (repaired statement
including congestion-rent / market-clearing complementarity on lines): given any optimal DC-OPF
primal–dual pair `(x̂, d̂)` with `LMP = d̂.pi`, any feasible dispatch `x` where every generator
maximizes LMP profit (`GenLMPBestResp net d̂.pi g (x.gen g)`) and line flows satisfy complementary
slackness with `(d̂.rhoPos, d̂.rhoNeg)` is globally optimal for `DCOPF(P^D)`.
(Without line-flow complementarity or global optimality, pure generator LMP-profit maximization
plus feasibility does not prevent suboptimal congestion rents.) -/
theorem lmp_first_fundamental_theorem {N G L : Type*} [Fintype N] [Fintype G] [Fintype L]
    [DecidableEq N] {net : GridNetwork N G L} {load : N → ℝ}
    {xHat x : DCOPFPrimal N G L} {dHat : DCOPFDual N G L}
    (hxHat : DCOPFOptimal net load xHat) (hdHat : DCOPFDualOptimal net load dHat)
    (hx : DCOPFFeasible net load x)
    (hgen : ∀ g : G, GenLMPBestResp net dHat.pi g (x.gen g))
    (hrhoPos : ∀ l : L, dHat.rhoPos l * (net.fMax l - x.flow l) = 0)
    (hrhoNeg : ∀ l : L, dHat.rhoNeg l * (x.flow l + net.fMax l) = 0) :
    DCOPFOptimal net load x := by
  have heq : dcopfCost net xHat = dcopfDualObj net load dHat :=
    dcopf_cost_eq_dualObj_of_optimal hxHat hdHat
  have hHat_gen := lmp_compSlack_of_dcopfOptimal hxHat hdHat
  have hgen_diff : ∑ g : G, (net.cost g - dHat.pi (net.genBus g)) * (x.gen g - xHat.gen g) =
      0 := by
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have h1 := (hgen g).2.2 (xHat.gen g) (hxHat.1.2.2.2.2.2 g) (hxHat.1.2.2.2.2.1 g)
    have h2 := (hHat_gen g).2.2 (x.gen g) (hx.2.2.2.2.2 g) (hx.2.2.2.2.1 g)
    linarith
  have hcsHat := (dcopf_complementary_slackness_iff hxHat.1 hdHat.1).mp heq
  have hpi_diff : ∑ g : G, dHat.pi (net.genBus g) * (x.gen g - xHat.gen g) = 0 := by
    have hbus : ∀ i : N, (∑ g : G with net.genBus g = i, (x.gen g - xHat.gen g)) =
        (∑ l : L with net.lineFrom l = i, (x.flow l - xHat.flow l)) -
          (∑ l : L with net.lineTo l = i, (x.flow l - xHat.flow l)) := fun i ↦ by
      have hfb := hx.2.1 i
      have hfbH := hxHat.1.2.1 i
      simp only [Finset.sum_sub_distrib] at hfb hfbH ⊢
      linarith
    have hsum1 : ∑ g : G, dHat.pi (net.genBus g) * (x.gen g - xHat.gen g) =
        ∑ l : L, (dHat.pi (net.lineFrom l) - dHat.pi (net.lineTo l)) *
          (x.flow l - xHat.flow l) := by
      calc ∑ g : G, dHat.pi (net.genBus g) * (x.gen g - xHat.gen g)
          = ∑ i : N, dHat.pi i * (∑ g : G with net.genBus g = i, (x.gen g - xHat.gen g)) :=
            (sum_bus_gen_eq net.genBus dHat.pi (fun g ↦ x.gen g - xHat.gen g)).symm
        _ = ∑ i : N, dHat.pi i *
              ((∑ l : L with net.lineFrom l = i, (x.flow l - xHat.flow l)) -
                (∑ l : L with net.lineTo l = i, (x.flow l - xHat.flow l))) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hbus i]
        _ = ∑ l : L, (dHat.pi (net.lineFrom l) - dHat.pi (net.lineTo l)) *
              (x.flow l - xHat.flow l) :=
            sum_bus_line_diff net.lineFrom net.lineTo dHat.pi (fun l ↦ x.flow l - xHat.flow l)
    have hline : ∑ l : L, (dHat.pi (net.lineFrom l) - dHat.pi (net.lineTo l)) *
        (x.flow l - xHat.flow l) =
        -(∑ l : L, dHat.z l * (x.flow l - xHat.flow l)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hld := hdHat.1.2.1 l
      have hp : dHat.rhoPos l * (x.flow l - xHat.flow l) = 0 := by
        have a1 := hrhoPos l
        have a2 := hcsHat.1 l
        linarith
      have hn : dHat.rhoNeg l * (x.flow l - xHat.flow l) = 0 := by
        have a1 := hrhoNeg l
        have a2 := hcsHat.2.1 l
        linarith
      calc (dHat.pi (net.lineFrom l) - dHat.pi (net.lineTo l)) * (x.flow l - xHat.flow l)
          = (dHat.rhoPos l + dHat.rhoNeg l - dHat.z l) * (x.flow l - xHat.flow l) := by
            congr 1; linarith
        _ = dHat.rhoPos l * (x.flow l - xHat.flow l) +
              dHat.rhoNeg l * (x.flow l - xHat.flow l) - dHat.z l * (x.flow l - xHat.flow l) := by
            ring
        _ = -(dHat.z l * (x.flow l - xHat.flow l)) := by rw [hp, hn]; ring
    have hz : ∑ l : L, dHat.z l * (x.flow l - xHat.flow l) = 0 := by
      have hfl : ∀ l : L, x.flow l - xHat.flow l =
          net.admittance l * ((x.angle (net.lineFrom l) - xHat.angle (net.lineFrom l)) -
            (x.angle (net.lineTo l) - xHat.angle (net.lineTo l))) := fun l ↦ by
        have k1 := hx.1 l
        have k2 := hxHat.1.1 l
        linarith
      calc ∑ l : L, dHat.z l * (x.flow l - xHat.flow l)
          = ∑ l : L, dHat.z l * (net.admittance l *
              ((x.angle (net.lineFrom l) - xHat.angle (net.lineFrom l)) -
                (x.angle (net.lineTo l) - xHat.angle (net.lineTo l)))) :=
            Finset.sum_congr rfl fun l _ ↦ by rw [hfl l]
        _ = ∑ i : N, (x.angle i - xHat.angle i) *
              ((∑ l : L with net.lineFrom l = i, net.admittance l * dHat.z l) -
                (∑ l : L with net.lineTo l = i, net.admittance l * dHat.z l)) :=
            sum_bus_line_kvl net.lineFrom net.lineTo net.admittance
              (fun i ↦ x.angle i - xHat.angle i) dHat.z
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hdHat.1.2.2.1 i, mul_zero]
    rw [hsum1, hline, hz, neg_zero]
  have hcost : dcopfCost net x = dcopfCost net xHat := by
    have hdiff : dcopfCost net x - dcopfCost net xHat = 0 := by
      calc dcopfCost net x - dcopfCost net xHat
          = ∑ g : G, net.cost g * (x.gen g - xHat.gen g) := by
            simp only [dcopfCost_def, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun g _ ↦ by ring
        _ = (∑ g : G, (net.cost g - dHat.pi (net.genBus g)) * (x.gen g - xHat.gen g)) +
              (∑ g : G, dHat.pi (net.genBus g) * (x.gen g - xHat.gen g)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g _ ↦ by ring
        _ = 0 := by rw [hgen_diff, hpi_diff, add_zero]
    linarith
  exact ⟨hx, fun x' hx' ↦ hcost.le.trans (hxHat.2 x' hx')⟩

end DCOPFTheory

end Papers.arxiv_2603_19530

