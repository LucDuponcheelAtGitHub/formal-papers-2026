module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, Christine Solnon, "KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle
   Routing Problem with Time Windows - Extended Version", arXiv:2609.29597,
   https://arxiv.org/abs/2609.29597. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2609_29597.CompositionClosure
public import Papers.arxiv_2609_29597.DurationMin
public import Papers.arxiv_2609_29597.RoutingDefs

/-!
# Set-Partitioning Master LP, Pricing Duality, and Dabia2013 Outer Approximation

Formalization under standard Lean axioms of the route-based set-partitioning master formulation,
its standard-form linear-programming relaxation and column-generation pricing optimality
characterization, and the Dabia2013 canonical floor-truncation preprocessing, stepwise speed-profile
travel-time integration, outer-approximation transfer theorem, and strict deadline-riding
infeasibility flip witness for Florian Rascoussier, Romain Billot, Lina Fahed, and Christine
Solnon, *KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle Routing Problem with
Time Windows - Extended Version* (`arXiv:2609.29597v3`).

## Main declarations

- **Set-partitioning master problem and `{0, 1}` route-selection bijection**:
  `routeServes`, `RoutingInstance.routeMasterCost`, `RoutingInstance.reducedCost`,
  `RoutingInstance.IsBinaryMasterFeasible`, `selectedRoutesOfBinary`, `binaryOfSelectedRoutes`,
  `selectedRoutesOfBinary_binaryOfSelectedRoutes`, `binaryOfSelectedRoutes_selectedRoutesOfBinary`,
  `RoutingInstance.isFeasibleSolution_selectedRoutesOfBinary`,
  `RoutingInstance.isBinaryMasterFeasible_binaryOfSelectedRoutes`,
  `RoutingInstance.binaryMaster_bijection`.
- **Standard-form LP relaxation and column-generation pricing duality**:
  `masterMatrix`, `RoutingInstance.masterRHS`, `RoutingInstance.masterCost`, `extendPoolSol`,
  `RoutingInstance.isPrimalFeasible_master_iff`, `RoutingInstance.isDualFeasible_master_iff`,
  `RoutingInstance.masterRHS_dotProduct_dual`, `RoutingInstance.master_weak_duality`,
  `RoutingInstance.isPrimalOptimal_extendPoolSol_iff_pricing`.
- **Dabia2013 floor-truncation preprocessing and outer approximation**:
  `fullScaledDist`, `dabiaTruncDist`, `dabiaTruncDist_bounds`, `SpeedCategory`, `igpZoneNodes`,
  `isStrictIntervalSubdivision_igpZoneNodes`, `igpZoneSpeed`, `igpZoneSpeed_pos`, `igpZoneStep`,
  `igpArrival`, `igpTravelTime`, `dabiaZones`, `dabiaTravelTime`, `igpTravelTime_nonneg`,
  `igpTravelTime_mono_dist`, `igpTravelTime_fifo`, `dabiaTravelTime_nonneg`,
  `dabiaTravelTime_mono_dist`, `dabiaTravelTime_fifo`, `dabiaTravelTime_eq_dist_on_first_zone`,
  `RoutingInstance.IsTravelTimeLowerBound`, `RoutingInstance.dom_subset_and_evalTotal_pathRTF_le`,
  `RoutingInstance.isFeasibleRoute_and_routeMinDuration_le`,
  `RoutingInstance.isFeasibleSolution_and_objectives_le`,
  `exists_dabia_floor_truncation_infeasibility_flip`.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `subsec:spf` (`eq:sp-obj`–`eq:sp-integrality`): Section 1 declarations above.
  - `app:protocol-dabia`, `app:taxonomy-exactness`: Section 2 declarations above.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Matrix

namespace Papers.arxiv_2609_29597

private lemma dom_res_eq_set (f : ℝ → ℝ) (S : Set ℝ) : (PFun.res f S).Dom = S :=
  PFun.dom_restrict S.subset_univ

/-! ### 1. Set-Partitioning Master Problem and Column-Generation Pricing Duality -/

/-- Binary route-customer incidence indicator $x_v^{\mathbf{r}} \in \{0, 1\}$ equal to `1` when
customer `v` occurs in `rC` and `0` otherwise. -/
def routeServes {C : Type*} [DecidableEq C] (rC : List C) (v : C) : ℝ := if v ∈ rC then 1 else 0

theorem routeServes_def {C : Type*} [DecidableEq C] (rC : List C) (v : C) :
    routeServes rC v = if v ∈ rC then 1 else 0 := by rfl

@[simp, grind =]
theorem routeServes_of_mem {C : Type*} [DecidableEq C] {rC : List C} {v : C} (hv : v ∈ rC) :
    routeServes rC v = 1 := by rw [routeServes_def]; simp [hv]

@[simp, grind =]
theorem routeServes_of_notMem {C : Type*} [DecidableEq C] {rC : List C} {v : C} (hv : v ∉ rC) :
    routeServes rC v = 0 := by rw [routeServes_def]; simp [hv]

theorem routeServes_nonneg {C : Type*} [DecidableEq C] (rC : List C) (v : C) :
    0 ≤ routeServes rC v := by rw [routeServes_def]; split_ifs <;> norm_num

/-- Subset of routes in `pool` selected with binary weight `1` by `lam : pool → ℝ`. -/
noncomputable def selectedRoutesOfBinary {C : Type*} (pool : Finset (List C))
    (lam : pool → ℝ) : Finset (List C) := by
  classical
  exact (Finset.univ.filter fun r : pool ↦ lam r = 1).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp, grind =]
theorem mem_selectedRoutesOfBinary_iff {C : Type*} {pool : Finset (List C)} {lam : pool → ℝ}
    {rC : List C} :
    rC ∈ selectedRoutesOfBinary pool lam ↔ ∃ hr : rC ∈ pool, lam ⟨rC, hr⟩ = 1 := by
  classical
  simp only [selectedRoutesOfBinary, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨r, hr⟩, h1, heq⟩ ↦ heq ▸ ⟨hr, h1⟩, fun ⟨hr, h1⟩ ↦ ⟨⟨rC, hr⟩, h1, rfl⟩⟩

theorem selectedRoutesOfBinary_subset {C : Type*} (pool : Finset (List C)) (lam : pool → ℝ) :
    selectedRoutesOfBinary pool lam ⊆ pool := fun _ h ↦ (mem_selectedRoutesOfBinary_iff.1 h).1

/-- Binary `{0, 1}` selection vector on `pool` induced by a subset of routes `S`. -/
noncomputable def binaryOfSelectedRoutes {C : Type*} (pool S : Finset (List C)) : pool → ℝ := by
  classical exact fun r ↦ if r.1 ∈ S then 1 else 0

theorem binaryOfSelectedRoutes_of_mem {C : Type*} {pool S : Finset (List C)} {r : pool}
    (hr : r.1 ∈ S) : binaryOfSelectedRoutes pool S r = 1 := by
  classical simp [binaryOfSelectedRoutes, hr]

theorem binaryOfSelectedRoutes_of_notMem {C : Type*} {pool S : Finset (List C)} {r : pool}
    (hr : r.1 ∉ S) : binaryOfSelectedRoutes pool S r = 0 := by
  classical simp [binaryOfSelectedRoutes, hr]

theorem binaryOfSelectedRoutes_eq_zero_or_one {C : Type*} (pool S : Finset (List C)) (r : pool) :
    binaryOfSelectedRoutes pool S r = 0 ∨ binaryOfSelectedRoutes pool S r = 1 := by
  classical
  exact if hr : r.1 ∈ S then Or.inr (binaryOfSelectedRoutes_of_mem hr)
    else Or.inl (binaryOfSelectedRoutes_of_notMem hr)

/-- Left inverse of the binary route-selection correspondence on subsets `S ⊆ pool`. -/
@[simp, grind =]
theorem selectedRoutesOfBinary_binaryOfSelectedRoutes {C : Type*} {pool S : Finset (List C)}
    (hsub : S ⊆ pool) :
    selectedRoutesOfBinary pool (binaryOfSelectedRoutes pool S) = S := by
  ext rC; rw [mem_selectedRoutesOfBinary_iff]
  refine ⟨fun ⟨hr, h1⟩ ↦ ?_, fun hrS ↦ ⟨hsub hrS, binaryOfSelectedRoutes_of_mem hrS⟩⟩
  by_contra hnot
  linarith [binaryOfSelectedRoutes_of_notMem (pool := pool) (r := ⟨rC, hr⟩) hnot]

/-- Right inverse of the binary route-selection correspondence on `{0, 1}`-valued vectors `lam`. -/
theorem binaryOfSelectedRoutes_selectedRoutesOfBinary {C : Type*} {pool : Finset (List C)}
    {lam : pool → ℝ} (hbin : ∀ r : pool, lam r = 0 ∨ lam r = 1) :
    binaryOfSelectedRoutes pool (selectedRoutesOfBinary pool lam) = lam := by
  ext r; rcases hbin r with h0 | h1
  · rw [binaryOfSelectedRoutes_of_notMem, h0]; rw [mem_selectedRoutesOfBinary_iff]
    rintro ⟨_, h1'⟩; linarith
  · rw [binaryOfSelectedRoutes_of_mem, h1]; exact mem_selectedRoutesOfBinary_iff.2 ⟨r.2, h1⟩

private lemma sum_mul_binary_eq_sum_selectedRoutes {C : Type*} {pool : Finset (List C)}
    {lam : pool → ℝ} (hbin : ∀ r : pool, lam r = 0 ∨ lam r = 1) (g : List C → ℝ) :
    ∑ r : pool, g r.1 * lam r = ∑ rC ∈ selectedRoutesOfBinary pool lam, g rC := by
  classical
  change ∑ r ∈ (Finset.univ : Finset pool), g r.1 * lam r =
    ∑ rC ∈ (Finset.univ.filter fun r : pool ↦ lam r = 1).map ⟨Subtype.val, Subtype.val_injective⟩,
      g rC
  rw [Finset.sum_map, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : pool ↦ lam r = 1)]
  have h1 : ∑ r ∈ Finset.univ.filter (fun r : pool ↦ lam r = 1), g r.1 * lam r =
      ∑ r ∈ Finset.univ.filter (fun r : pool ↦ lam r = 1), g r.1 :=
    Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2, mul_one]
  have h0 : ∑ r ∈ Finset.univ.filter (fun r : pool ↦ ¬ lam r = 1), g r.1 * lam r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rcases hbin r with hz | ho
      · rw [hz, mul_zero]
      · exact False.elim ((Finset.mem_filter.1 hr).2 ho)
  rw [h1, h0, add_zero]; rfl

/-- Constraint matrix of the standard-form set-partitioning master LP over route pool `pool`, with
customer-partition rows `.inl v` (`v : C`), a fleet-cap row `.inr ()`, route columns `.inl r`
(`r : pool`), and a non-negative fleet-slack column `.inr ()`. -/
def masterMatrix {C : Type*} [DecidableEq C] (pool : Finset (List C)) :
    Matrix (C ⊕ Unit) (pool ⊕ Unit) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl v, .inl r => routeServes r.1 v | .inl _, .inr () => 0
    | .inr (), .inl _ => 1 | .inr (), .inr () => 1

theorem masterMatrix_def {C : Type*} [DecidableEq C] (pool : Finset (List C)) :
    masterMatrix pool = Matrix.of fun row col ↦ match row, col with
      | .inl v, .inl r => routeServes r.1 v | .inl _, .inr () => 0
      | .inr (), .inl _ => 1 | .inr (), .inr () => 1 := by rfl

@[simp, grind =]
theorem masterMatrix_inl_inl {C : Type*} [DecidableEq C] (pool : Finset (List C)) (v : C)
    (r : pool) : masterMatrix pool (.inl v) (.inl r) = routeServes r.1 v := by rfl

@[simp, grind =]
theorem masterMatrix_inl_inr {C : Type*} [DecidableEq C] (pool : Finset (List C)) (v : C)
    (u : Unit) : masterMatrix pool (.inl v) (.inr u) = 0 := by cases u; rfl

@[simp, grind =]
theorem masterMatrix_inr_inl {C : Type*} [DecidableEq C] (pool : Finset (List C)) (u : Unit)
    (r : pool) : masterMatrix pool (.inr u) (.inl r) = 1 := by cases u; rfl

@[simp, grind =]
theorem masterMatrix_inr_inr {C : Type*} [DecidableEq C] (pool : Finset (List C))
    (u₁ u₂ : Unit) : masterMatrix pool (.inr u₁) (.inr u₂) = 1 := by cases u₁; cases u₂; rfl

/-- Zero-extension of a restricted-master primal vector `x₁ : pool₁ ⊕ Unit → ℝ` (`pool₁ ⊆ pool`)
to `pool ⊕ Unit → ℝ`, preserving the fleet-slack variable `.inr ()`. -/
noncomputable def extendPoolSol {C : Type*} {pool₁ pool : Finset (List C)} (_hsub : pool₁ ⊆ pool)
    (x₁ : pool₁ ⊕ Unit → ℝ) : pool ⊕ Unit → ℝ
  | .inl r => by classical exact if hr : r.1 ∈ pool₁ then x₁ (.inl ⟨r.1, hr⟩) else 0
  | .inr () => x₁ (.inr ())

theorem extendPoolSol_inl_of_mem {C : Type*} {pool₁ pool : Finset (List C)} (hsub : pool₁ ⊆ pool)
    (x₁ : pool₁ ⊕ Unit → ℝ) {r : pool} (hr : r.1 ∈ pool₁) :
    extendPoolSol hsub x₁ (.inl r) = x₁ (.inl ⟨r.1, hr⟩) := by classical simp [extendPoolSol, hr]

theorem extendPoolSol_inl_of_notMem {C : Type*} {pool₁ pool : Finset (List C)}
    (hsub : pool₁ ⊆ pool) (x₁ : pool₁ ⊕ Unit → ℝ) {r : pool} (hr : r.1 ∉ pool₁) :
    extendPoolSol hsub x₁ (.inl r) = 0 := by classical simp [extendPoolSol, hr]

@[simp, grind =]
theorem extendPoolSol_inr {C : Type*} {pool₁ pool : Finset (List C)} (hsub : pool₁ ⊆ pool)
    (x₁ : pool₁ ⊕ Unit → ℝ) (u : Unit) : extendPoolSol hsub x₁ (.inr u) = x₁ (.inr u) := by
  cases u; rfl

private lemma sum_pool_extendPoolSol {C : Type*} {pool₁ pool : Finset (List C)}
    (hsub : pool₁ ⊆ pool) (x₁ : pool₁ ⊕ Unit → ℝ) (g : List C → ℝ) :
    ∑ r : pool, g r.1 * extendPoolSol hsub x₁ (.inl r) =
      ∑ r₁ : pool₁, g r₁.1 * x₁ (.inl r₁) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : pool ↦ r.1 ∈ pool₁)]
  have h0 : ∑ r ∈ Finset.univ.filter (fun r : pool ↦ ¬ r.1 ∈ pool₁),
      g r.1 * extendPoolSol hsub x₁ (.inl r) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [extendPoolSol_inl_of_notMem hsub x₁ (Finset.mem_filter.1 hr).2, mul_zero]
  rw [h0, add_zero]
  refine (Finset.sum_bij (fun (r₁ : pool₁) _ ↦ (⟨r₁.1, hsub r₁.2⟩ : pool))
    (fun r₁ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, r₁.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.1 hr).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun r₁ _ ↦ by rw [extendPoolSol_inl_of_mem hsub x₁ r₁.2])).symm

namespace RoutingInstance

variable {C : Type*}

/-- Route cost $c_{\mathbf{r}} = c_{\mathrm{fleet}} + \Delta_{\mathbf{r}}^{*}$ in the
set-partitioning master problem (`cFleet = 0` recovers the pure `Duration` objective). -/
noncomputable def routeMasterCost (I : RoutingInstance C) (cFleet : ℝ) (rC : List C) : ℝ :=
  cFleet + I.routeMinDuration rC

theorem routeMasterCost_def (I : RoutingInstance C) (cFleet : ℝ) (rC : List C) :
    I.routeMasterCost cFleet rC = cFleet + I.routeMinDuration rC := by rfl

@[simp, grind =]
theorem routeMasterCost_zero (I : RoutingInstance C) (rC : List C) :
    I.routeMasterCost 0 rC = I.routeMinDuration rC := zero_add _

/-- Column-generation reduced cost
$\bar{c}_{\mathbf{r}} = c_{\mathbf{r}} - \sum_{v \in \mathcal{C}} x_v^{\mathbf{r}} \pi_v - \mu$
with respect to customer partition duals `π : C → ℝ` and fleet-cap dual `μ : ℝ`. -/
noncomputable def reducedCost [Fintype C] [DecidableEq C] (I : RoutingInstance C) (cFleet : ℝ)
    (π : C → ℝ) (μ : ℝ) (rC : List C) : ℝ :=
  I.routeMasterCost cFleet rC - (∑ v : C, routeServes rC v * π v) - μ

theorem reducedCost_def [Fintype C] [DecidableEq C] (I : RoutingInstance C) (cFleet : ℝ)
    (π : C → ℝ) (μ : ℝ) (rC : List C) :
    I.reducedCost cFleet π μ rC =
      I.routeMasterCost cFleet rC - (∑ v : C, routeServes rC v * π v) - μ := by rfl

/-- Feasibility of a `{0, 1}` selection `lam : pool → ℝ` in the integer set-partitioning master
problem over `pool`: integrality `lam r ∈ {0, 1}`, exact customer partitioning
`∑ r, x_v^r * lam r = 1` for every `v : C`, and fleet cap `∑ r, lam r ≤ I.fleetBound`. -/
def IsBinaryMasterFeasible [DecidableEq C] (I : RoutingInstance C) (pool : Finset (List C))
    (lam : pool → ℝ) : Prop :=
  (∀ r : pool, lam r = 0 ∨ lam r = 1) ∧ (∀ v : C, ∑ r : pool, routeServes r.1 v * lam r = 1) ∧
    ∑ r : pool, lam r ≤ (I.fleetBound : ℝ)

theorem isBinaryMasterFeasible_def [DecidableEq C] (I : RoutingInstance C) (pool : Finset (List C))
    (lam : pool → ℝ) :
    I.IsBinaryMasterFeasible pool lam =
      ((∀ r : pool, lam r = 0 ∨ lam r = 1) ∧ (∀ v : C, ∑ r : pool, routeServes r.1 v * lam r = 1) ∧
        ∑ r : pool, lam r ≤ (I.fleetBound : ℝ)) := by rfl

@[simp, grind =]
theorem isBinaryMasterFeasible_iff [DecidableEq C] {I : RoutingInstance C} {pool : Finset (List C)}
    {lam : pool → ℝ} :
    I.IsBinaryMasterFeasible pool lam ↔
      (∀ r : pool, lam r = 0 ∨ lam r = 1) ∧ (∀ v : C, ∑ r : pool, routeServes r.1 v * lam r = 1) ∧
        ∑ r : pool, lam r ≤ (I.fleetBound : ℝ) := by rfl

/-- Objective identity between a `{0, 1}` route-selection vector `lam` and its selected route set
`selectedRoutesOfBinary pool lam`, specializing to `I.fleetCostDurationObjective` at `I.fleetCost`
and `I.durationObjective` at `0`. -/
theorem sum_routeMasterCost_mul_eq_objective {I : RoutingInstance C} {pool : Finset (List C)}
    {lam : pool → ℝ} (hbin : ∀ r : pool, lam r = 0 ∨ lam r = 1) (cFleet : ℝ) :
    let S := selectedRoutesOfBinary pool lam
    ∑ r : pool, I.routeMasterCost cFleet r.1 * lam r =
        cFleet * (S.card : ℝ) + I.durationObjective S ∧
      ∑ r : pool, I.routeMasterCost I.fleetCost r.1 * lam r = I.fleetCostDurationObjective S ∧
      ∑ r : pool, I.routeMasterCost 0 r.1 * lam r = I.durationObjective S := by
  dsimp only; set S := selectedRoutesOfBinary pool lam
  have hgen : ∀ c : ℝ, ∑ r : pool, I.routeMasterCost c r.1 * lam r =
      c * (S.card : ℝ) + I.durationObjective S := fun c ↦ by
    rw [sum_mul_binary_eq_sum_selectedRoutes hbin]
    simp only [I.routeMasterCost_def, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      I.durationObjective_def]
    change (S.card : ℝ) * c + ∑ x ∈ S, I.routeMinDuration x = _; ring
  exact ⟨hgen cFleet, (hgen I.fleetCost).trans (I.fleetCostDurationObjective_def S).symm,
    (hgen 0).trans (by ring)⟩

/-- Every `{0, 1}` master-feasible selection `lam` over a pool of feasible routes `pool` maps via
`selectedRoutesOfBinary pool lam` to a feasible DM-TDVRPTW solution `S ⊆ pool` with matching
`FleetCostDuration` and `Duration` objectives. -/
theorem isFeasibleSolution_selectedRoutesOfBinary [DecidableEq C] (I : RoutingInstance C)
    {pool : Finset (List C)} (hpool : ∀ r ∈ pool, I.IsFeasibleRoute r) {lam : pool → ℝ}
    (hlam : I.IsBinaryMasterFeasible pool lam) :
    let S := selectedRoutesOfBinary pool lam
    S ⊆ pool ∧ I.IsFeasibleSolution S ∧
      ∑ r : pool, I.routeMasterCost I.fleetCost r.1 * lam r = I.fleetCostDurationObjective S ∧
      ∑ r : pool, I.routeMasterCost 0 r.1 * lam r = I.durationObjective S := by
  obtain ⟨hbin, hpart, hfleet⟩ := I.isBinaryMasterFeasible_iff.1 hlam
  dsimp only; set S := selectedRoutesOfBinary pool lam
  have hsub : S ⊆ pool := selectedRoutesOfBinary_subset pool lam
  have hcard : (S.card : ℝ) = ∑ r : pool, lam r := by
    simpa only [one_mul, Finset.sum_const, nsmul_one] using
      (sum_mul_binary_eq_sum_selectedRoutes hbin (fun _ ↦ (1 : ℝ))).symm
  have hfleet_nat : S.card ≤ I.fleetBound := Nat.cast_le.1 (hcard ▸ hfleet)
  have huniq : ∀ v : C, ∃! rC ∈ S, v ∈ rC := fun v ↦ by
    have hv := hpart v
    rw [sum_mul_binary_eq_sum_selectedRoutes hbin (fun rC ↦ routeServes rC v)] at hv
    have hfilt : ∑ rC ∈ S, routeServes rC v = ((S.filter fun rC ↦ v ∈ rC).card : ℝ) := by
      simp only [routeServes_def, Finset.sum_boole]
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.1
      (by exact_mod_cast hfilt.symm.trans hv : (S.filter fun rC ↦ v ∈ rC).card = 1)
    have hr₀_mem : r₀ ∈ S.filter (fun rC ↦ v ∈ rC) := by
      rw [hr₀]; exact Finset.mem_singleton_self r₀
    refine ⟨r₀, by simpa only [Finset.mem_filter] using hr₀_mem, fun r₁ hr₁ ↦ ?_⟩
    have hr₁_mem : r₁ ∈ S.filter (fun rC ↦ v ∈ rC) := by simpa only [Finset.mem_filter] using hr₁
    rw [hr₀] at hr₁_mem; exact Finset.mem_singleton.1 hr₁_mem
  have hobj := I.sum_routeMasterCost_mul_eq_objective hbin I.fleetCost
  exact ⟨hsub, I.isFeasibleSolution_iff.2 ⟨hfleet_nat, fun r hr ↦ hpool r (hsub hr), huniq⟩,
    hobj.2.1, hobj.2.2⟩

/-- Every feasible DM-TDVRPTW solution `S ⊆ pool` maps via `binaryOfSelectedRoutes pool S` to a
`{0, 1}` master-feasible vector on `pool` with matching `FleetCostDuration` and `Duration`
objectives. -/
theorem isBinaryMasterFeasible_binaryOfSelectedRoutes [DecidableEq C] (I : RoutingInstance C)
    {pool S : Finset (List C)} (hsub : S ⊆ pool) (hsol : I.IsFeasibleSolution S) :
    let lam := binaryOfSelectedRoutes pool S
    I.IsBinaryMasterFeasible pool lam ∧
      ∑ r : pool, I.routeMasterCost I.fleetCost r.1 * lam r = I.fleetCostDurationObjective S ∧
      ∑ r : pool, I.routeMasterCost 0 r.1 * lam r = I.durationObjective S := by
  obtain ⟨hfleet, _, huniq⟩ := I.isFeasibleSolution_iff.1 hsol
  dsimp only; set lam := binaryOfSelectedRoutes pool S
  have hbin : ∀ r : pool, lam r = 0 ∨ lam r = 1 := binaryOfSelectedRoutes_eq_zero_or_one pool S
  have hsel : selectedRoutesOfBinary pool lam = S :=
    selectedRoutesOfBinary_binaryOfSelectedRoutes hsub
  have hpart : ∀ v : C, ∑ r : pool, routeServes r.1 v * lam r = 1 := fun v ↦ by
    rw [sum_mul_binary_eq_sum_selectedRoutes hbin (fun rC ↦ routeServes rC v), hsel]
    simp only [routeServes_def, Finset.sum_boole]
    obtain ⟨r₀, ⟨hr₀S, hvr₀⟩, huniq_r₀⟩ := huniq v
    have hfilt : S.filter (fun rC ↦ v ∈ rC) = {r₀} := by
      ext r₁; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ huniq_r₀ r₁ h, fun h ↦ h ▸ ⟨hr₀S, hvr₀⟩⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  have hsum_lam : ∑ r : pool, lam r ≤ (I.fleetBound : ℝ) := by
    have h := sum_mul_binary_eq_sum_selectedRoutes hbin (fun _ ↦ (1 : ℝ))
    simp only [one_mul, hsel, Finset.sum_const, nsmul_one] at h
    exact h.trans_le (Nat.cast_le.2 hfleet)
  have hobj := I.sum_routeMasterCost_mul_eq_objective hbin I.fleetCost; rw [hsel] at hobj
  exact ⟨I.isBinaryMasterFeasible_iff.2 ⟨hbin, hpart, hsum_lam⟩, hobj.2.1, hobj.2.2⟩

/-- Explicit equivalence between `{0, 1}` master-feasible vectors on a feasible route pool `pool`
and feasible DM-TDVRPTW solutions `S ⊆ pool`. -/
noncomputable def binaryMaster_bijection [DecidableEq C] (I : RoutingInstance C)
    (pool : Finset (List C)) (hpool : ∀ r ∈ pool, I.IsFeasibleRoute r) :
    {lam : pool → ℝ // I.IsBinaryMasterFeasible pool lam} ≃
      {S : Finset (List C) // S ⊆ pool ∧ I.IsFeasibleSolution S} where
  toFun x := ⟨selectedRoutesOfBinary pool x.1,
    (I.isFeasibleSolution_selectedRoutesOfBinary hpool x.2).1,
    (I.isFeasibleSolution_selectedRoutesOfBinary hpool x.2).2.1⟩
  invFun y := ⟨binaryOfSelectedRoutes pool y.1,
    (I.isBinaryMasterFeasible_binaryOfSelectedRoutes y.2.1 y.2.2).1⟩
  left_inv x := Subtype.ext (binaryOfSelectedRoutes_selectedRoutesOfBinary
    (I.isBinaryMasterFeasible_iff.1 x.2).1)
  right_inv y := Subtype.ext (selectedRoutesOfBinary_binaryOfSelectedRoutes y.2.1)

/-- Right-hand side vector `(1, ..., 1; K)` of the standard-form set-partitioning master LP. -/
def masterRHS (I : RoutingInstance C) : C ⊕ Unit → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ (I.fleetBound : ℝ))

theorem masterRHS_def (I : RoutingInstance C) :
    I.masterRHS = Sum.elim (fun _ ↦ 1) (fun _ ↦ (I.fleetBound : ℝ)) := by rfl

@[simp, grind =]
theorem masterRHS_inl (I : RoutingInstance C) (v : C) : I.masterRHS (.inl v) = 1 := by rfl

@[simp, grind =]
theorem masterRHS_inr (I : RoutingInstance C) (u : Unit) :
    I.masterRHS (.inr u) = (I.fleetBound : ℝ) := by cases u; rfl

/-- Primal objective cost vector `(c_r; 0)` of the standard-form set-partitioning master LP. -/
noncomputable def masterCost (I : RoutingInstance C) (cFleet : ℝ) (pool : Finset (List C)) :
    pool ⊕ Unit → ℝ := Sum.elim (fun r ↦ I.routeMasterCost cFleet r.1) (fun _ ↦ 0)

theorem masterCost_def (I : RoutingInstance C) (cFleet : ℝ) (pool : Finset (List C)) :
    I.masterCost cFleet pool = Sum.elim (fun r ↦ I.routeMasterCost cFleet r.1) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem masterCost_inl (I : RoutingInstance C) (cFleet : ℝ) (pool : Finset (List C)) (r : pool) :
    I.masterCost cFleet pool (.inl r) = I.routeMasterCost cFleet r.1 := by rfl

@[simp, grind =]
theorem masterCost_inr (I : RoutingInstance C) (cFleet : ℝ) (pool : Finset (List C)) (u : Unit) :
    I.masterCost cFleet pool (.inr u) = 0 := by cases u; rfl

/-- Primal objective value of `(lam, s)` in the standard-form master LP. -/
theorem masterCost_dotProduct_primal (I : RoutingInstance C) (cFleet : ℝ)
    (pool : Finset (List C)) (lam : pool → ℝ) (s : ℝ) :
    I.masterCost cFleet pool ⬝ᵥ Sum.elim lam (fun _ ↦ s) =
      ∑ r : pool, I.routeMasterCost cFleet r.1 * lam r := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Exact characterization of primal feasibility in the standard-form master LP relaxation. -/
theorem isPrimalFeasible_master_iff [DecidableEq C] (I : RoutingInstance C)
    (pool : Finset (List C)) (lam : pool → ℝ) (s : ℝ) :
    LinearProgramming.IsPrimalFeasible (masterMatrix pool) I.masterRHS
        (Sum.elim lam (fun _ ↦ s)) ↔
      (∀ v : C, ∑ r : pool, routeServes r.1 v * lam r = 1) ∧
        (∑ r : pool, lam r) + s = (I.fleetBound : ℝ) ∧
        (∀ r : pool, 0 ≤ lam r) ∧ 0 ≤ s := by
  rw [LinearProgramming.isPrimalFeasible_iff]; constructor
  · rintro ⟨hAx, hnn⟩
    refine ⟨fun v ↦ ?_, ?_, fun r ↦ hnn (.inl r), hnn (.inr ())⟩
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hAx (.inl v)
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hAx (.inr ())
  · rintro ⟨hpart, hfleet, hlam_nn, hs_nn⟩
    refine ⟨funext fun row ↦ ?_, fun | .inl r => hlam_nn r | .inr () => hs_nn⟩
    cases row with
    | inl v => simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hpart v
    | inr u => cases u; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hfleet

/-- Every `{0, 1}` master-feasible selection `lam` embeds into the LP relaxation with slack
`s = I.fleetBound - ∑ r, lam r` and identical objective value. -/
theorem isPrimalFeasible_of_isBinaryMasterFeasible [DecidableEq C]
    (I : RoutingInstance C) {pool : Finset (List C)} {lam : pool → ℝ}
    (hlam : I.IsBinaryMasterFeasible pool lam) :
    let s := (I.fleetBound : ℝ) - ∑ r : pool, lam r
    LinearProgramming.IsPrimalFeasible (masterMatrix pool) I.masterRHS
      (Sum.elim lam (fun _ ↦ s)) := by
  obtain ⟨hbin, hpart, hfleet⟩ := I.isBinaryMasterFeasible_iff.1 hlam
  dsimp only; rw [I.isPrimalFeasible_master_iff]
  refine ⟨hpart, by ring, fun r ↦ ?_, sub_nonneg.2 hfleet⟩
  rcases hbin r with h0 | h1 <;> linarith

/-- Exact dual-feasibility bridge between `LinearProgramming.IsDualFeasible` on the standard-form
master LP and non-negativity of all column-generation reduced costs with `μ ≤ 0`. -/
theorem isDualFeasible_master_iff [Fintype C] [DecidableEq C] (I : RoutingInstance C)
    (cFleet : ℝ) (pool : Finset (List C)) (π : C → ℝ) (μ : ℝ) :
    LinearProgramming.IsDualFeasible (masterMatrix pool) (I.masterCost cFleet pool)
        (Sum.elim π (fun _ ↦ μ)) ↔
      μ ≤ 0 ∧ ∀ r ∈ pool, 0 ≤ I.reducedCost cFleet π μ r := by
  rw [LinearProgramming.isDualFeasible_iff]
  constructor
  · intro hy
    refine ⟨by simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hy (.inr ()),
      fun rC hrC ↦ ?_⟩
    have hr := hy (.inl ⟨rC, hrC⟩)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, masterMatrix_inl_inl, Sum.elim_inl, masterMatrix_inr_inl, one_mul,
      Sum.elim_inr, masterCost_inl] at hr
    rw [I.reducedCost_def]; linarith
  · rintro ⟨hμ, hrc⟩ col
    cases col with
    | inl r =>
      have hr := hrc r.1 r.2; rw [I.reducedCost_def] at hr
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, masterMatrix_inl_inl, Sum.elim_inl, masterMatrix_inr_inl, one_mul,
        Sum.elim_inr, masterCost_inl]
      linarith
    | inr u => cases u; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hμ

/-- Dual objective value `(∑ v, π v) + K * μ` of the set-partitioning master LP. -/
theorem masterRHS_dotProduct_dual [Fintype C] (I : RoutingInstance C) (π : C → ℝ) (μ : ℝ) :
    I.masterRHS ⬝ᵥ Sum.elim π (fun _ ↦ μ) = (∑ v : C, π v) + (I.fleetBound : ℝ) * μ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Weak LP duality for the set-partitioning master problem: any dual multipliers `(π, μ)` with
`μ ≤ 0` and non-negative reduced costs across `pool` bound every primal-feasible relaxation solution
from below. -/
theorem master_weak_duality [Fintype C] [DecidableEq C] (I : RoutingInstance C) (cFleet : ℝ)
    {pool : Finset (List C)} {lam : pool → ℝ} {s : ℝ}
    (hP : LinearProgramming.IsPrimalFeasible (masterMatrix pool) I.masterRHS
      (Sum.elim lam (fun _ ↦ s)))
    {π : C → ℝ} {μ : ℝ} (hμ : μ ≤ 0) (hrc : ∀ r ∈ pool, 0 ≤ I.reducedCost cFleet π μ r) :
    (∑ v : C, π v) + (I.fleetBound : ℝ) * μ ≤
      ∑ r : pool, I.routeMasterCost cFleet r.1 * lam r := by
  have hw := LinearProgramming.weak_duality hP
    ((I.isDualFeasible_master_iff cFleet pool π μ).2 ⟨hμ, hrc⟩)
  rwa [I.masterRHS_dotProduct_dual, I.masterCost_dotProduct_primal] at hw

/-- Zero-extending a restricted-master primal solution `x₁` from `pool₁ ⊆ pool` preserves both
primal feasibility and primal objective cost. -/
theorem isPrimalFeasible_and_cost_extendPoolSol [DecidableEq C] (I : RoutingInstance C)
    (cFleet : ℝ) {pool₁ pool : Finset (List C)} (hsub : pool₁ ⊆ pool) {x₁ : pool₁ ⊕ Unit → ℝ}
    (hx₁ : LinearProgramming.IsPrimalFeasible (masterMatrix pool₁) I.masterRHS x₁) :
    LinearProgramming.IsPrimalFeasible (masterMatrix pool) I.masterRHS (extendPoolSol hsub x₁) ∧
      I.masterCost cFleet pool ⬝ᵥ extendPoolSol hsub x₁ = I.masterCost cFleet pool₁ ⬝ᵥ x₁ := by
  have hx₁_eta : x₁ = Sum.elim (fun r ↦ x₁ (.inl r)) (fun _ ↦ x₁ (.inr ())) := by
    ext col; cases col with | inl _ => rfl | inr u => cases u; rfl
  have hext_eta : extendPoolSol hsub x₁ =
      Sum.elim (fun r ↦ extendPoolSol hsub x₁ (.inl r)) (fun _ ↦ x₁ (.inr ())) := by
    ext col; cases col with | inl _ => rfl | inr u => cases u; rfl
  obtain ⟨hpart₁, hfleet₁, hnn₁, hs_nn⟩ :=
    (I.isPrimalFeasible_master_iff pool₁ _ _).1 (hx₁_eta ▸ hx₁)
  refine ⟨?_, ?_⟩
  · rw [hext_eta, I.isPrimalFeasible_master_iff]
    refine ⟨fun v ↦ ?_, ?_, fun r ↦ ?_, hs_nn⟩
    · rw [sum_pool_extendPoolSol hsub x₁ (fun rC ↦ routeServes rC v)]; exact hpart₁ v
    · have h1 := sum_pool_extendPoolSol hsub x₁ (fun _ ↦ (1 : ℝ))
      simp only [one_mul] at h1; rw [h1]; exact hfleet₁
    · classical
      by_cases hr : r.1 ∈ pool₁
      · rw [extendPoolSol_inl_of_mem hsub x₁ hr]; exact hnn₁ ⟨r.1, hr⟩
      · rw [extendPoolSol_inl_of_notMem hsub x₁ hr]
  · simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, masterCost_inl,
      masterCost_inr, extendPoolSol_inr, zero_mul, add_zero]
    exact sum_pool_extendPoolSol hsub x₁ (I.routeMasterCost cFleet)

/-- Column-generation termination and pricing optimality criterion: for any restricted route pool
`pool₁ ⊆ pool` and restricted primal-feasible solution `x₁`, its zero-extension `extendPoolSol` is
globally primal-optimal on `pool` if and only if there exist duals `π : C → ℝ` and `μ ≤ 0` that are
dual-feasible with zero duality gap on `pool₁` and admit no route in `pool` of strictly negative
reduced cost. -/
theorem isPrimalOptimal_extendPoolSol_iff_pricing [Fintype C] [DecidableEq C]
    (I : RoutingInstance C) (cFleet : ℝ) {pool₁ pool : Finset (List C)} (hsub : pool₁ ⊆ pool)
    {x₁ : pool₁ ⊕ Unit → ℝ}
    (hx₁ : LinearProgramming.IsPrimalFeasible (masterMatrix pool₁) I.masterRHS x₁) :
    LinearProgramming.IsPrimalOptimal (masterMatrix pool) I.masterRHS
        (I.masterCost cFleet pool) (extendPoolSol hsub x₁) ↔
      ∃ (π : C → ℝ) (μ : ℝ), μ ≤ 0 ∧
        LinearProgramming.IsDualFeasible (masterMatrix pool₁) (I.masterCost cFleet pool₁)
          (Sum.elim π (fun _ ↦ μ)) ∧
        (∑ v : C, π v) + (I.fleetBound : ℝ) * μ = I.masterCost cFleet pool₁ ⬝ᵥ x₁ ∧
        ¬ ∃ r ∈ pool, I.reducedCost cFleet π μ r < 0 := by
  obtain ⟨hP_ext, hcost_ext⟩ := I.isPrimalFeasible_and_cost_extendPoolSol cFleet hsub hx₁
  rw [LinearProgramming.isPrimalOptimal_iff_exists_isDualFeasible_eq]; constructor
  · rintro ⟨_, y, hy, heq⟩
    let π : C → ℝ := fun v ↦ y (.inl v); let μ : ℝ := y (.inr ())
    have hy_eta : y = Sum.elim π (fun _ ↦ μ) := by
      ext row; cases row with | inl _ => rfl | inr u => cases u; rfl
    rw [hy_eta] at hy heq
    obtain ⟨hμ, hrc⟩ := (I.isDualFeasible_master_iff cFleet pool π μ).1 hy
    have hD₁ := (I.isDualFeasible_master_iff cFleet pool₁ π μ).2 ⟨hμ, fun r hr ↦ hrc r (hsub hr)⟩
    rw [I.masterRHS_dotProduct_dual, hcost_ext] at heq
    exact ⟨π, μ, hμ, hD₁, heq.symm, fun ⟨r, hr, hlt⟩ ↦ by linarith [hrc r hr]⟩
  · rintro ⟨π, μ, hμ, _, hgap, hno_neg⟩
    have hrc : ∀ r ∈ pool, 0 ≤ I.reducedCost cFleet π μ r :=
      fun r hr ↦ not_lt.1 fun hlt ↦ hno_neg ⟨r, hr, hlt⟩
    refine ⟨hP_ext, Sum.elim π (fun _ ↦ μ),
      (I.isDualFeasible_master_iff cFleet pool π μ).2 ⟨hμ, hrc⟩, ?_⟩
    rw [hcost_ext, I.masterRHS_dotProduct_dual, hgap]

end RoutingInstance

/-! ### 2. Dabia2013 Canonical Preprocessing and Outer Approximation -/

/-- Full-precision 10-scaled Euclidean Solomon distance
$10 \sqrt{(x_i - x_j)^2 + (y_i - y_j)^2}$ on integer coordinates `ℤ × ℤ`. -/
noncomputable def fullScaledDist (p q : ℤ × ℤ) : ℝ :=
  10 * Real.sqrt (((p.1 - q.1 : ℤ) : ℝ) ^ 2 + ((p.2 - q.2 : ℤ) : ℝ) ^ 2)

theorem fullScaledDist_def (p q : ℤ × ℤ) :
    fullScaledDist p q =
      10 * Real.sqrt (((p.1 - q.1 : ℤ) : ℝ) ^ 2 + ((p.2 - q.2 : ℤ) : ℝ) ^ 2) := by rfl

/-- Canonical Dabia2013 floor-truncated distance
$d_{ij} = \lfloor 10 \sqrt{(x_i - x_j)^2 + (y_i - y_j)^2} \rfloor$. -/
noncomputable def dabiaTruncDist (p q : ℤ × ℤ) : ℝ := (⌊fullScaledDist p q⌋ : ℝ)

theorem dabiaTruncDist_def (p q : ℤ × ℤ) :
    dabiaTruncDist p q = (⌊fullScaledDist p q⌋ : ℝ) := by rfl

@[simp, grind =]
theorem fullScaledDist_self (p : ℤ × ℤ) : fullScaledDist p p = 0 := by rw [fullScaledDist_def]; simp

@[simp, grind =]
theorem dabiaTruncDist_self (p : ℤ × ℤ) : dabiaTruncDist p p = 0 := by
  rw [dabiaTruncDist_def, fullScaledDist_self]; simp

/-- Non-negativity and tight `[0, 1)` truncation deficit bounds for `dabiaTruncDist` relative to
`fullScaledDist`. -/
theorem dabiaTruncDist_bounds (p q : ℤ × ℤ) :
    0 ≤ fullScaledDist p q ∧ 0 ≤ dabiaTruncDist p q ∧
      dabiaTruncDist p q ≤ fullScaledDist p q ∧
      fullScaledDist p q - dabiaTruncDist p q < 1 := by
  have hfull : 0 ≤ fullScaledDist p q := by
    rw [fullScaledDist_def]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  rw [dabiaTruncDist_def]
  exact ⟨hfull, by exact_mod_cast Int.floor_nonneg.2 hfull, Int.floor_le _,
    sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one _)⟩

/-- Three Ichoua–Gendreau–Potvin (IGP) arc speed categories shared across Dabia2013 instances. -/
inductive SpeedCategory where
  /-- Slow congested arc category with speeds `(60, 20, 40, 30, 50) / 60`. -/
  | slow
  /-- Normal arc category with speeds `(70, 40, 80, 50, 60) / 60`. -/
  | normal
  /-- Fast highway arc category with speeds `(90, 60, 100, 70, 80) / 60`. -/
  | fast
  deriving DecidableEq, Repr

/-- Six horizon subdivision nodes `{0, 0.2 T, 0.3 T, 0.7 T, 0.8 T, T}` of the 5-zone IGP profile. -/
noncomputable def igpZoneNodes (T : ℝ) : Fin 6 → ℝ
  | 0 => 0 | 1 => (2 / 10) * T | 2 => (3 / 10) * T
  | 3 => (7 / 10) * T | 4 => (8 / 10) * T | 5 => T

/-- For every positive horizon `T > 0`, `igpZoneNodes T` forms a strict interval subdivision of
`[0, T]`. -/
theorem isStrictIntervalSubdivision_igpZoneNodes {T : ℝ} (hT : 0 < T) :
    Order.IsStrictIntervalSubdivision (igpZoneNodes T) 0 T := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun i j hij ↦ ?_, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> simp_all [igpZoneNodes] <;> linarith

/-- Zone speeds of the three 5-zone IGP profiles over `{0, 0.2 T, 0.3 T, 0.7 T, 0.8 T, T}`. -/
noncomputable def igpZoneSpeed : SpeedCategory → Fin 5 → ℝ
  | .slow, 0 => 60 / 60 | .slow, 1 => 20 / 60 | .slow, 2 => 40 / 60
  | .slow, 3 => 30 / 60 | .slow, 4 => 50 / 60
  | .normal, 0 => 70 / 60 | .normal, 1 => 40 / 60 | .normal, 2 => 80 / 60
  | .normal, 3 => 50 / 60 | .normal, 4 => 60 / 60
  | .fast, 0 => 90 / 60 | .fast, 1 => 60 / 60 | .fast, 2 => 100 / 60
  | .fast, 3 => 70 / 60 | .fast, 4 => 80 / 60

/-- Every zone speed in all three IGP categories is strictly positive. -/
theorem igpZoneSpeed_pos (cat : SpeedCategory) (k : Fin 5) : 0 < igpZoneSpeed cat k := by
  cases cat <;> fin_cases k <;> norm_num [igpZoneSpeed]

/-- Single-zone IGP integration step across zone upper boundary `z` at speed `v > 0` from state
`st = (t, r)` (current clock time `t` and remaining distance `r ≥ 0`): advances `t` to
`min (t + r / v) (max t z)` and updates remaining distance to `max 0 (r - v * max 0 (z - t))`. -/
noncomputable def igpZoneStep (z v : ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  (min (st.1 + st.2 / v) (max st.1 z), max 0 (st.2 - v * max 0 (z - st.1)))

theorem igpZoneStep_def (z v : ℝ) (st : ℝ × ℝ) :
    igpZoneStep z v st =
      (min (st.1 + st.2 / v) (max st.1 z), max 0 (st.2 - v * max 0 (z - st.1))) := by rfl

private lemma igpZoneStep_mono {z v : ℝ} (hv : 0 < v) {s₁ s₂ : ℝ × ℝ}
    (ht : s₁.1 ≤ s₂.1) (hr : s₁.2 ≤ s₂.2) :
    (igpZoneStep z v s₁).1 ≤ (igpZoneStep z v s₂).1 ∧
      (igpZoneStep z v s₁).2 ≤ (igpZoneStep z v s₂).2 := by
  rw [igpZoneStep_def, igpZoneStep_def]
  refine ⟨min_le_min (add_le_add ht (div_le_div_of_nonneg_right hr hv.le)) (max_le_max_right z ht),
    max_le_max_left 0 (sub_le_sub hr (mul_le_mul_of_nonneg_left
      (max_le_max_left 0 (sub_le_sub_left ht z)) hv.le))⟩

private lemma igpZoneStep_progress {z v : ℝ} (hv : 0 < v) (st : ℝ × ℝ) (hr : 0 ≤ st.2) :
    st.1 ≤ (igpZoneStep z v st).1 ∧ 0 ≤ (igpZoneStep z v st).2 := by
  rw [igpZoneStep_def]
  exact ⟨le_min (le_add_of_nonneg_right (div_nonneg hr hv.le)) (le_max_left _ _), le_max_left _ _⟩

private lemma igpZoneStep_zero_rem {z v : ℝ} (hv : 0 < v) (t : ℝ) :
    igpZoneStep z v (t, 0) = (t, 0) := by
  rw [igpZoneStep_def]
  exact Prod.ext (by simp)
    (max_eq_left (by linarith [mul_nonneg hv.le (le_max_left 0 (z - t))]))

/-- Arrival time produced by integrating a list of positive-speed zones `zones` (pairs `(z_k, v_k)`)
followed by terminal speed `vFinal > 0` over distance `d` from departure time `t`. -/
noncomputable def igpArrival (zones : List (ℝ × ℝ)) (vFinal d t : ℝ) : ℝ :=
  let st := zones.foldl (fun acc zv ↦ igpZoneStep zv.1 zv.2 acc) (t, max 0 d)
  st.1 + st.2 / vFinal

theorem igpArrival_def (zones : List (ℝ × ℝ)) (vFinal d t : ℝ) :
    igpArrival zones vFinal d t =
      let st := zones.foldl (fun acc zv ↦ igpZoneStep zv.1 zv.2 acc) (t, max 0 d)
      st.1 + st.2 / vFinal := by rfl

/-- Piecewise-linear travel time `igpArrival zones vFinal d t - t` integrated across `zones`. -/
noncomputable def igpTravelTime (zones : List (ℝ × ℝ)) (vFinal d t : ℝ) : ℝ :=
  igpArrival zones vFinal d t - t

theorem igpTravelTime_def (zones : List (ℝ × ℝ)) (vFinal d t : ℝ) :
    igpTravelTime zones vFinal d t = igpArrival zones vFinal d t - t := by rfl

private lemma foldl_igpZoneStep_mono {zones : List (ℝ × ℝ)} (hz : ∀ zv ∈ zones, 0 < zv.2)
    {s₁ s₂ : ℝ × ℝ} (ht : s₁.1 ≤ s₂.1) (hr : s₁.2 ≤ s₂.2) :
    (zones.foldl (fun acc zv ↦ igpZoneStep zv.1 zv.2 acc) s₁).1 ≤
      (zones.foldl (fun acc zv ↦ igpZoneStep zv.1 zv.2 acc) s₂).1 ∧
    (zones.foldl (fun acc zv ↦ igpZoneStep zv.1 zv.2 acc) s₁).2 ≤
      (zones.foldl (fun acc zv ↦ igpZoneStep zv.1 zv.2 acc) s₂).2 := by
  induction zones generalizing s₁ s₂ with
  | nil => exact ⟨ht, hr⟩
  | cons zv rest ih =>
    obtain ⟨ht', hr'⟩ := igpZoneStep_mono (hz zv List.mem_cons_self) ht hr
    exact ih (fun x hx ↦ hz x (List.mem_cons_of_mem _ hx)) ht' hr'

private lemma foldl_igpZoneStep_progress {zones : List (ℝ × ℝ)} (hz : ∀ zv ∈ zones, 0 < zv.2)
    (st : ℝ × ℝ) (hr : 0 ≤ st.2) :
    st.1 ≤ (zones.foldl (fun acc zv ↦ igpZoneStep zv.1 zv.2 acc) st).1 ∧
      0 ≤ (zones.foldl (fun acc zv ↦ igpZoneStep zv.1 zv.2 acc) st).2 := by
  induction zones generalizing st with
  | nil => exact ⟨le_rfl, hr⟩
  | cons zv rest ih =>
    obtain ⟨ht1, hr1⟩ := igpZoneStep_progress (hz zv List.mem_cons_self) st hr
    obtain ⟨ht2, hr2⟩ := ih (fun x hx ↦ hz x (List.mem_cons_of_mem _ hx)) _ hr1
    exact ⟨ht1.trans ht2, hr2⟩

/-- Non-negativity of `igpTravelTime` for any positive-speed zone profile. -/
theorem igpTravelTime_nonneg {zones : List (ℝ × ℝ)} (hz : ∀ zv ∈ zones, 0 < zv.2)
    {vFinal : ℝ} (hv : 0 < vFinal) (d t : ℝ) :
    0 ≤ igpTravelTime zones vFinal d t := by
  rw [igpTravelTime_def, igpArrival_def]; dsimp only
  obtain ⟨ht_le, hr_nn⟩ := foldl_igpZoneStep_progress hz (t, max 0 d) (le_max_left 0 d)
  linarith [div_nonneg hr_nn hv.le]

/-- Distance monotonicity of `igpTravelTime`: shorter distances never yield larger travel times at
any departure time `t`. -/
theorem igpTravelTime_mono_dist {zones : List (ℝ × ℝ)} (hz : ∀ zv ∈ zones, 0 < zv.2)
    {vFinal : ℝ} (hv : 0 < vFinal) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) (t : ℝ) :
    igpTravelTime zones vFinal d₁ t ≤ igpTravelTime zones vFinal d₂ t := by
  rw [igpTravelTime_def, igpTravelTime_def, igpArrival_def, igpArrival_def]; dsimp only
  obtain ⟨ht_le, hr_le⟩ := foldl_igpZoneStep_mono hz (s₁ := (t, max 0 d₁)) (s₂ := (t, max 0 d₂))
    le_rfl (max_le_max_left 0 hd)
  linarith [div_le_div_of_nonneg_right hr_le hv.le]

/-- FIFO property of `igpTravelTime`: departing later never produces an earlier arrival time. -/
theorem igpTravelTime_fifo {zones : List (ℝ × ℝ)} (hz : ∀ zv ∈ zones, 0 < zv.2)
    {vFinal : ℝ} (hv : 0 < vFinal) (d : ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    t₁ + igpTravelTime zones vFinal d t₁ ≤ t₂ + igpTravelTime zones vFinal d t₂ := by
  rw [igpTravelTime_def, igpTravelTime_def, add_sub_cancel, add_sub_cancel, igpArrival_def,
    igpArrival_def]; dsimp only
  obtain ⟨ht_le, hr_le⟩ := foldl_igpZoneStep_mono hz (s₁ := (t₁, max 0 d)) (s₂ := (t₂, max 0 d))
    ht le_rfl
  exact add_le_add ht_le (div_le_div_of_nonneg_right hr_le hv.le)

/-- Five-zone Dabia2013 speed-profile list `[(z_1, v_0), ..., (z_5, v_4)]` over `[0, T]`. -/
noncomputable def dabiaZones (T : ℝ) (cat : SpeedCategory) : List (ℝ × ℝ) :=
  (List.finRange 5).map fun k ↦ (igpZoneNodes T k.succ, igpZoneSpeed cat k)

/-- Dabia2013 IGP travel-time function integrating `dabiaZones T cat` over distance `d` from
departure time `t` (continuing at the final zone speed `igpZoneSpeed cat 4` past `T`). -/
noncomputable def dabiaTravelTime (T : ℝ) (cat : SpeedCategory) (d t : ℝ) : ℝ :=
  igpTravelTime (dabiaZones T cat) (igpZoneSpeed cat 4) d t

theorem dabiaTravelTime_def (T : ℝ) (cat : SpeedCategory) (d t : ℝ) :
    dabiaTravelTime T cat d t = igpTravelTime (dabiaZones T cat) (igpZoneSpeed cat 4) d t := by rfl

private lemma dabiaZones_pos (T : ℝ) (cat : SpeedCategory) :
    ∀ zv ∈ dabiaZones T cat, 0 < zv.2 := by
  intro zv hzv; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hzv; exact igpZoneSpeed_pos cat k

/-- Non-negativity of `dabiaTravelTime`. -/
theorem dabiaTravelTime_nonneg (T : ℝ) (cat : SpeedCategory) (d t : ℝ) :
    0 ≤ dabiaTravelTime T cat d t :=
  igpTravelTime_nonneg (dabiaZones_pos T cat) (igpZoneSpeed_pos cat 4) d t

/-- Distance monotonicity of `dabiaTravelTime`; in particular, floor-truncated distances always
under-approximate full-precision travel times (`dabiaTravelTime ... (dabiaTruncDist p q) t ≤
dabiaTravelTime ... (fullScaledDist p q) t`). -/
theorem dabiaTravelTime_mono_dist (T : ℝ) (cat : SpeedCategory) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂)
    (t : ℝ) : dabiaTravelTime T cat d₁ t ≤ dabiaTravelTime T cat d₂ t :=
  igpTravelTime_mono_dist (dabiaZones_pos T cat) (igpZoneSpeed_pos cat 4) hd t

/-- FIFO property of `dabiaTravelTime`. -/
theorem dabiaTravelTime_fifo (T : ℝ) (cat : SpeedCategory) (d : ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    t₁ + dabiaTravelTime T cat d t₁ ≤ t₂ + dabiaTravelTime T cat d t₂ :=
  igpTravelTime_fifo (dabiaZones_pos T cat) (igpZoneSpeed_pos cat 4) d ht

/-- When departure `t` and distance `d ≥ 0` finish inside the first IGP zone `[0, 0.2 T]` under
`SpeedCategory.slow` (`v₀ = 60 / 60 = 1`), `dabiaTravelTime T .slow d t = d`. -/
theorem dabiaTravelTime_eq_dist_on_first_zone {T d t : ℝ} (hd : 0 ≤ d)
    (hfin : t + d ≤ (2 / 10) * T) :
    dabiaTravelTime T .slow d t = d := by
  have hz0 : dabiaZones T .slow =
      ((2 / 10) * T, 60 / 60) :: [((3 / 10) * T, 20 / 60), ((7 / 10) * T, 40 / 60),
        ((8 / 10) * T, 30 / 60), (T, 50 / 60)] := by rfl
  rw [dabiaTravelTime_def, igpTravelTime_def, igpArrival_def, hz0, max_eq_right hd]
  simp only [List.foldl_cons, List.foldl_nil]
  have hstep0 : igpZoneStep ((2 / 10) * T) (60 / 60) (t, d) = (t + d, 0) := by
    rw [igpZoneStep_def]
    have hdiv : d / (60 / 60 : ℝ) = d := by ring
    have h1 : min (t + d / (60 / 60)) (max t ((2 / 10) * T)) = t + d := by
      rw [hdiv]; exact min_eq_left (hfin.trans (le_max_right _ _))
    have hm : d ≤ max 0 ((2 / 10) * T - t) :=
      (by linarith : d ≤ (2 / 10) * T - t).trans (le_max_right _ _)
    exact Prod.ext h1 (max_eq_left (by linarith))
  rw [hstep0, igpZoneStep_zero_rem (by norm_num), igpZoneStep_zero_rem (by norm_num),
    igpZoneStep_zero_rem (by norm_num), igpZoneStep_zero_rem (by norm_num)]; ring

namespace RoutingInstance

variable {C : Type*}

/-- Pointwise travel-time lower-bound relation between two DM-TDVRPTW instances `I₁` and `I₂`
sharing identical horizon, arc-departure interval, fleet/capacity bounds, customer demands, service
durations, time windows, and directed arc set, with `I₁.ttf ≤ I₂.ttf` on every valid arc across
`I₁.arcDomain`. -/
def IsTravelTimeLowerBound (I₁ I₂ : RoutingInstance C) : Prop :=
  I₁.horizon = I₂.horizon ∧ I₁.arcLower = I₂.arcLower ∧ I₁.arcUpper = I₂.arcUpper ∧
    I₁.fleetBound = I₂.fleetBound ∧ I₁.capacity = I₂.capacity ∧ I₁.fleetCost = I₂.fleetCost ∧
    I₁.demand = I₂.demand ∧ I₁.service = I₂.service ∧
    I₁.earliest = I₂.earliest ∧ I₁.latest = I₂.latest ∧ I₁.arcs = I₂.arcs ∧
    ∀ e ∈ I₁.arcs, ∀ t ∈ I₁.arcDomain, evalTotal (I₁.ttf e.1 e.2) t ≤ evalTotal (I₂.ttf e.1 e.2) t

theorem isTravelTimeLowerBound_def (I₁ I₂ : RoutingInstance C) :
    I₁.IsTravelTimeLowerBound I₂ =
      (I₁.horizon = I₂.horizon ∧ I₁.arcLower = I₂.arcLower ∧ I₁.arcUpper = I₂.arcUpper ∧
        I₁.fleetBound = I₂.fleetBound ∧ I₁.capacity = I₂.capacity ∧ I₁.fleetCost = I₂.fleetCost ∧
        I₁.demand = I₂.demand ∧ I₁.service = I₂.service ∧
        I₁.earliest = I₂.earliest ∧ I₁.latest = I₂.latest ∧ I₁.arcs = I₂.arcs ∧
        ∀ e ∈ I₁.arcs, ∀ t ∈ I₁.arcDomain,
          evalTotal (I₁.ttf e.1 e.2) t ≤ evalTotal (I₂.ttf e.1 e.2) t) := by rfl

@[simp, grind =]
theorem isTravelTimeLowerBound_iff {I₁ I₂ : RoutingInstance C} :
    I₁.IsTravelTimeLowerBound I₂ ↔
      I₁.horizon = I₂.horizon ∧ I₁.arcLower = I₂.arcLower ∧ I₁.arcUpper = I₂.arcUpper ∧
        I₁.fleetBound = I₂.fleetBound ∧ I₁.capacity = I₂.capacity ∧ I₁.fleetCost = I₂.fleetCost ∧
        I₁.demand = I₂.demand ∧ I₁.service = I₂.service ∧
        I₁.earliest = I₂.earliest ∧ I₁.latest = I₂.latest ∧ I₁.arcs = I₂.arcs ∧
        ∀ e ∈ I₁.arcs, ∀ t ∈ I₁.arcDomain,
          evalTotal (I₁.ttf e.1 e.2) t ≤ evalTotal (I₂.ttf e.1 e.2) t := by rfl

private lemma vertexRTF_eq_of_lowerBound {I₁ I₂ : RoutingInstance C}
    (hle : I₁.IsTravelTimeLowerBound I₂) (v : Vertex C) :
    I₁.vertexRTF v = I₂.vertexRTF v := by
  obtain ⟨_, hal, hau, _, _, _, _, hserv, hear, hlat, _, _⟩ := I₁.isTravelTimeLowerBound_iff.1 hle
  cases v with
  | orig => rw [vertexRTF_orig, vertexRTF_orig, arcDomain_def, arcDomain_def, hal, hau, hear, hlat]
  | dest => rw [vertexRTF_dest, vertexRTF_dest, hlat]
  | cust c => rw [vertexRTF_cust, vertexRTF_cust, hear, hlat, hserv]

private lemma pathBaseDom_eq_of_lowerBound {I₁ I₂ : RoutingInstance C}
    (hle : I₁.IsTravelTimeLowerBound I₂) (v : Vertex C) :
    I₁.pathBaseDom v = I₂.pathBaseDom v := by
  obtain ⟨_, hal, hau, _, _, _, _, _, hear, hlat, _, _⟩ := I₁.isTravelTimeLowerBound_iff.1 hle
  cases v <;> simp [arcDomain_def, hal, hau, hear, hlat]

/-- Outer-approximation path transfer: if `I₁.IsTravelTimeLowerBound I₂` between well-posed
instances `I₁` and `I₂`, then along every valid arc chain `p`, `(I₂.pathRTF p).Dom` is contained in
`(I₁.pathRTF p).Dom` and `evalTotal (I₁.pathRTF p) t ≤ evalTotal (I₂.pathRTF p) t` pointwise. -/
theorem dom_subset_and_evalTotal_pathRTF_le {I₁ I₂ : RoutingInstance C}
    (hI₁ : I₁.IsWellPosed) (hI₂ : I₂.IsWellPosed) (hle : I₁.IsTravelTimeLowerBound I₂)
    {p : List (Vertex C)} (hp : p.IsChain (fun u v ↦ (u, v) ∈ I₁.arcs)) :
    (I₂.pathRTF p).Dom ⊆ (I₁.pathRTF p).Dom ∧
      ∀ t ∈ (I₂.pathRTF p).Dom, evalTotal (I₁.pathRTF p) t ≤ evalTotal (I₂.pathRTF p) t := by
  obtain ⟨_, hal, hau, _, _, _, _, _, _, hlat, harcs, httf_le⟩ :=
    I₁.isTravelTimeLowerBound_iff.1 hle
  have harcDom_eq : I₁.arcDomain = I₂.arcDomain := by rw [arcDomain_def, arcDomain_def, hal, hau]
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p' w ih =>
    cases p' with
    | nil =>
      simp only [List.nil_append, pathRTF_singleton, pathBaseDom_eq_of_lowerBound hle w]
      exact ⟨Set.Subset.rfl, fun _ _ ↦ le_rfl⟩
    | cons v₀ vs =>
      have hp'_ne : v₀ :: vs ≠ [] := List.cons_ne_nil _ _
      have hp'_chain : (v₀ :: vs).IsChain (fun u v ↦ (u, v) ∈ I₁.arcs) :=
        (List.isChain_append.1 hp).1
      set u := (v₀ :: vs).getLast hp'_ne
      have huw₁ : (u, w) ∈ I₁.arcs :=
        (List.isChain_append.1 hp).2.2 _ (List.getLast?_eq_some_getLast hp'_ne) _ rfl
      have huw₂ : (u, w) ∈ I₂.arcs := harcs ▸ huw₁
      obtain ⟨hsub_p', heval_p'⟩ := ih hp'_chain
      have hw_ne_orig : w ≠ .orig := ((I₁.isWellPosed_iff.1 hI₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
        huw₁).2.2
      have hdom_w : (I₁.vertexRTF w).Dom = Set.Icc 0 (I₁.latest w) := by
        cases w with
        | orig => exact False.elim (hw_ne_orig rfl)
        | dest => rw [vertexRTF_dest, dom_idOn]
        | cust c => exact I₁.dom_vertexRTF_cust c
      have hw_mono : MonotoneOn (evalTotal (I₁.vertexRTF w)) (I₁.vertexRTF w).Dom := by
        cases w with
        | orig => exact False.elim (hw_ne_orig rfl)
        | dest => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_dest I₁ hI₁).1.isNDLCF.monotoneOn
        | cust c =>
          exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_cust I₁ hI₁ c).1.isNDLCF.monotoneOn
      have hw_eq : I₁.vertexRTF w = I₂.vertexRTF w := vertexRTF_eq_of_lowerBound hle w
      have harc₁ := (I₁.isWellPosed_iff.1 hI₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ huw₁
      have harc₂ := (I₂.isWellPosed_iff.1 hI₂).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ huw₂
      have hdom_atf₁ : (I₁.arcATF u w).Dom = I₁.arcDomain := (I₁.dom_arcATF u w).trans harc₁.1
      have hdom_atf₂ : (I₂.arcATF u w).Dom = I₁.arcDomain :=
        (I₂.dom_arcATF u w).trans (harc₂.1.trans harcDom_eq.symm)
      have hinner₁ : IsInnerTemporal I₁.arcLower (I₁.pathRTF (v₀ :: vs)) :=
        isInnerTemporal_pathRTF I₁ hI₁ hp'_chain
      have hstep : ∀ t ∈ (I₂.pathRTF ((v₀ :: vs) ++ [w])).Dom,
          t ∈ (I₁.pathRTF ((v₀ :: vs) ++ [w])).Dom ∧
          evalTotal (I₁.pathRTF ((v₀ :: vs) ++ [w])) t ≤
            evalTotal (I₂.pathRTF ((v₀ :: vs) ++ [w])) t := by
        intro t ht₂
        rw [I₂.pathRTF_append_singleton hp'_ne w] at ht₂
        have ht₂_inner := (dom_comp_eq _ _ ▸ ht₂).1
        have ht₂_p' : t ∈ (I₂.pathRTF (v₀ :: vs)).Dom := (dom_comp_eq _ _ ▸ ht₂_inner).1
        have ht₁_p' : t ∈ (I₁.pathRTF (v₀ :: vs)).Dom := hsub_p' ht₂_p'
        set y₁ := evalTotal (I₁.pathRTF (v₀ :: vs)) t
        set y₂ := evalTotal (I₂.pathRTF (v₀ :: vs)) t
        have hy₁₂ : y₁ ≤ y₂ := heval_p' t ht₂_p'
        have hy₂_dom : y₂ ∈ I₁.arcDomain := hdom_atf₂ ▸ (dom_comp_eq _ _ ▸ ht₂_inner).2
        have hy₁_low : I₁.arcLower ≤ y₁ := by
          obtain ⟨hdom_p'₁, _⟩ := hinner₁.1.isLCPWL.dom_eq_Icc_of_nonempty ⟨t, ht₁_p'⟩
          have ht_ge : domLower (I₁.pathRTF (v₀ :: vs)) ≤ t := (hdom_p'₁ ▸ ht₁_p').1
          exact (hinner₁.2.1 ⟨t, ht₁_p'⟩).trans (ht_ge.trans (hinner₁.2.2 t ht₁_p'))
        have hy₁_dom : y₁ ∈ I₁.arcDomain := by
          rw [arcDomain_def] at hy₂_dom ⊢; exact ⟨hy₁_low, hy₁₂.trans hy₂_dom.2⟩
        have hatf_le : evalTotal (I₁.arcATF u w) y₁ ≤ evalTotal (I₂.arcATF u w) y₂ := by
          have hm : evalTotal (I₁.arcATF u w) y₁ ≤ evalTotal (I₁.arcATF u w) y₂ :=
            harc₁.2.2.2.1 hy₁_dom hy₂_dom hy₁₂
          have hpt : evalTotal (I₁.arcATF u w) y₂ ≤ evalTotal (I₂.arcATF u w) y₂ := by
            rw [I₁.evalTotal_arcATF u w (harc₁.1.symm ▸ hy₂_dom),
              I₂.evalTotal_arcATF u w (harc₂.1.symm ▸ (harcDom_eq ▸ hy₂_dom))]
            exact add_le_add_right (httf_le (u, w) huw₁ y₂ hy₂_dom) y₂
          exact hm.trans hpt
        have ht₁_inner : t ∈ ((I₁.arcATF u w).comp (I₁.pathRTF (v₀ :: vs))).Dom := by
          rw [dom_comp_eq]; exact ⟨ht₁_p', hdom_atf₁.symm ▸ hy₁_dom⟩
        have ha₂_w : evalTotal (I₂.arcATF u w) y₂ ∈ (I₁.vertexRTF w).Dom := by
          have h := (dom_comp_eq _ _ ▸ ht₂).2
          rwa [← hw_eq, evalTotal_comp ht₂_inner] at h
        have ha₁_nn : 0 ≤ evalTotal (I₁.arcATF u w) y₁ := by
          rw [I₁.evalTotal_arcATF u w (harc₁.1.symm ▸ hy₁_dom)]
          exact add_nonneg ((I₁.isWellPosed_iff.1 hI₁).2.1.trans hy₁_low) (harc₁.2.2.1 y₁ hy₁_dom)
        have ha₁_w : evalTotal (I₁.arcATF u w) y₁ ∈ (I₁.vertexRTF w).Dom := by
          rw [hdom_w] at ha₂_w ⊢; exact ⟨ha₁_nn, hatf_le.trans ha₂_w.2⟩
        have ht₁ : t ∈ (I₁.pathRTF ((v₀ :: vs) ++ [w])).Dom := by
          rw [I₁.pathRTF_append_singleton hp'_ne w, dom_comp_eq]
          exact ⟨ht₁_inner, by rwa [evalTotal_comp ht₁_inner]⟩
        refine ⟨ht₁, ?_⟩
        have ht₁' : t ∈
            ((I₁.vertexRTF w).comp ((I₁.arcATF u w).comp (I₁.pathRTF (v₀ :: vs)))).Dom :=
          I₁.pathRTF_append_singleton hp'_ne w ▸ ht₁
        rw [I₁.pathRTF_append_singleton hp'_ne w, I₂.pathRTF_append_singleton hp'_ne w,
          evalTotal_comp ht₁', evalTotal_comp ht₁_inner, evalTotal_comp ht₂,
          evalTotal_comp ht₂_inner, ← hw_eq]
        exact hw_mono ha₁_w ha₂_w hatf_le
      exact ⟨fun t ht ↦ (hstep t ht).1, fun t ht ↦ (hstep t ht).2⟩

/-- Outer-approximation route transfer: every route `rC` feasible on `I₂` remains feasible on `I₁`
with minimum duration `I₁.routeMinDuration rC ≤ I₂.routeMinDuration rC`. -/
theorem isFeasibleRoute_and_routeMinDuration_le {I₁ I₂ : RoutingInstance C}
    (hI₁ : I₁.IsWellPosed) (hI₂ : I₂.IsWellPosed) (hle : I₁.IsTravelTimeLowerBound I₂)
    {rC : List C} (hfeas₂ : I₂.IsFeasibleRoute rC) :
    I₁.IsFeasibleRoute rC ∧ I₁.routeMinDuration rC ≤ I₂.routeMinDuration rC := by
  obtain ⟨_, _, _, _, hcap, _, hdem, _, _, _, harcs, _⟩ := I₁.isTravelTimeLowerBound_iff.1 hle
  obtain ⟨hrC_ne, hp_ne, hchain₂, hnodup, hload₂, hne₂⟩ :=
    I₂.isFeasibleRoute_iff.1 hfeas₂ |>.imp_right I₂.isFeasiblePath_iff.1
  have hchain₁ : (RouteVertices rC).IsChain (fun u v ↦ (u, v) ∈ I₁.arcs) := harcs.symm ▸ hchain₂
  obtain ⟨hsub_dom, heval_le⟩ := dom_subset_and_evalTotal_pathRTF_le hI₁ hI₂ hle hchain₁
  have hfeas₁ : I₁.IsFeasibleRoute rC := by
    rw [I₁.isFeasibleRoute_iff, I₁.isFeasiblePath_iff]
    exact ⟨hrC_ne, hp_ne, hchain₁, hnodup, hdem ▸ hcap ▸ hload₂, hne₂.mono hsub_dom⟩
  refine ⟨hfeas₁, ?_⟩
  rw [I₁.routeMinDuration_def, I₂.routeMinDuration_def]
  have hne_rt₂ : (I₂.routeRTF rC).Dom.Nonempty := by rwa [I₂.routeRTF_def]
  have hrt₁ := (isInnerTemporal_routeRTF_and_routeLeaves I₁ hI₁ hchain₁).1
  have hbdd₁ : BddBelow (evalTotal (I₁.routeRDF rC) '' (I₁.routeRTF rC).Dom) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; rw [I₁.routeRDF_def, evalTotal_durationFun hs]
           exact sub_nonneg.2 (hrt₁.2.2 s hs)⟩
  refine le_csInf (hne_rt₂.image _) ?_
  rintro _ ⟨t, ht₂, rfl⟩
  have ht₁ : t ∈ (I₁.routeRTF rC).Dom := by
    rw [I₁.routeRTF_def] at *; rw [I₂.routeRTF_def] at ht₂; exact hsub_dom ht₂
  refine (csInf_le hbdd₁ (Set.mem_image_of_mem _ ht₁)).trans ?_
  rw [I₁.routeRDF_def, I₂.routeRDF_def, evalTotal_durationFun ht₁, evalTotal_durationFun ht₂,
    I₁.routeRTF_def, I₂.routeRTF_def]
  exact sub_le_sub_right (heval_le t (by rwa [← I₂.routeRTF_def])) t

/-- Solution-level outer-approximation transfer: every solution `S` feasible on the full-precision
instance `I₂` remains feasible on the floor-truncated instance `I₁`, with
`I₁.durationObjective S ≤ I₂.durationObjective S` and
`I₁.fleetCostDurationObjective S ≤ I₂.fleetCostDurationObjective S`. -/
theorem isFeasibleSolution_and_objectives_le {I₁ I₂ : RoutingInstance C}
    (hI₁ : I₁.IsWellPosed) (hI₂ : I₂.IsWellPosed) (hle : I₁.IsTravelTimeLowerBound I₂)
    {S : Finset (List C)} (hsol₂ : I₂.IsFeasibleSolution S) :
    I₁.IsFeasibleSolution S ∧
      I₁.durationObjective S ≤ I₂.durationObjective S ∧
      I₁.fleetCostDurationObjective S ≤ I₂.fleetCostDurationObjective S := by
  obtain ⟨_, _, _, hfleet, _, hfcost, _, _, _, _, _, _⟩ := I₁.isTravelTimeLowerBound_iff.1 hle
  obtain ⟨hcard, hroutes₂, hpart⟩ := I₂.isFeasibleSolution_iff.1 hsol₂
  have hroutes := fun rC hrC ↦ isFeasibleRoute_and_routeMinDuration_le hI₁ hI₂ hle (hroutes₂ rC hrC)
  have hdur : I₁.durationObjective S ≤ I₂.durationObjective S := by
    rw [I₁.durationObjective_def, I₂.durationObjective_def]
    exact Finset.sum_le_sum fun rC hrC ↦ (hroutes rC hrC).2
  refine ⟨I₁.isFeasibleSolution_iff.2 ⟨hfleet ▸ hcard, fun rC hrC ↦ (hroutes rC hrC).1, hpart⟩,
    hdur, ?_⟩
  rw [I₁.fleetCostDurationObjective_def, I₂.fleetCostDurationObjective_def, hfcost]
  exact add_le_add_right hdur _

end RoutingInstance

/-- Strict infeasibility flip witness between canonical floor-truncated Dabia2013 preprocessing and
full-precision Solomon Euclidean distances: on integer coordinates `(0, 0)` (depots) and `(1, 1)`
(customer `()`) under `dabiaTravelTime 200 .slow`, both `I_trunc` and `I_full` are well-posed,
`I_trunc.IsTravelTimeLowerBound I_full` holds, and the deadline-riding route `[()]` (tying customer
deadline `14 = dabiaTruncDist (0, 0) (1, 1)`) is feasible on `I_trunc` (`I_trunc.IsFeasibleSolution
{[()]}`) yet strictly infeasible on `I_full` (`¬ I_full.IsFeasibleRoute [()]`, since
`14 < 10 * √2 = fullScaledDist (0, 0) (1, 1)`). -/
theorem exists_dabia_floor_truncation_infeasibility_flip :
    ∃ (coord : Vertex Unit → ℤ × ℤ) (I_trunc I_full : RoutingInstance Unit),
      (∀ u v, (u, v) ∈ I_trunc.arcs →
        (∀ t ∈ I_trunc.arcDomain,
          evalTotal (I_trunc.ttf u v) t =
            dabiaTravelTime I_trunc.horizon .slow (dabiaTruncDist (coord u) (coord v)) t) ∧
        ∀ t ∈ I_full.arcDomain,
          evalTotal (I_full.ttf u v) t =
            dabiaTravelTime I_full.horizon .slow (fullScaledDist (coord u) (coord v)) t) ∧
      I_trunc.IsWellPosed ∧ I_full.IsWellPosed ∧
      I_trunc.IsTravelTimeLowerBound I_full ∧
      I_trunc.IsFeasibleRoute [()] ∧ I_trunc.IsFeasibleSolution {[()]} ∧
      ¬ I_full.IsFeasibleRoute [()] := by
  let coord : Vertex Unit → ℤ × ℤ := fun | .cust () => (1, 1) | _ => (0, 0)
  let d_full : ℝ := fullScaledDist (0, 0) (1, 1); let d_trunc : ℝ := dabiaTruncDist (0, 0) (1, 1)
  have hd_full_eq : d_full = 10 * Real.sqrt 2 := by
    change fullScaledDist (0, 0) (1, 1) = _; rw [fullScaledDist_def]; norm_num
  have hsqrt_bounds : 14 < d_full ∧ d_full < 15 := by
    rw [hd_full_eq]
    have h14 : (14 / 10 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h15 : Real.sqrt 2 < (15 / 10 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hd_trunc_eq : d_trunc = 14 := by
    change (⌊d_full⌋ : ℝ) = 14
    have hfl : ⌊d_full⌋ = 14 := Int.floor_eq_iff.2
      ⟨by norm_num [hsqrt_bounds.1.le], by norm_num; exact hsqrt_bounds.2⟩
    rw [hfl]; norm_num
  let mkInst (d : ℝ) : RoutingInstance Unit := {
    horizon := 200, arcLower := 0, arcUpper := 20, fleetBound := 1, capacity := 1, bpBound := 2,
    fleetCost := 0, demand := fun | .cust () => 1 | _ => 0, service := fun _ ↦ 0,
    earliest := fun _ ↦ 0, latest := fun | .orig => 0 | .cust () => 14 | .dest => 200,
    arcs := {(.orig, .cust ()), (.cust (), .dest)},
    ttf := fun _ _ ↦ PFun.res (fun t ↦ dabiaTravelTime 200 .slow d t) (Set.Icc 0 20) }
  let I_trunc := mkInst d_trunc; let I_full := mkInst d_full
  have hconst_ttf : ∀ {d : ℝ}, 0 ≤ d → d ≤ 15 →
      PFun.res (fun t ↦ dabiaTravelTime 200 .slow d t) (Set.Icc 0 20) =
        PFun.res (fun _ ↦ d) (Set.Icc 0 20) := fun {d} hd0 hd15 ↦ by
    refine ext_dom_evalTotal.2 ⟨by rw [dom_res_eq_set, dom_res_eq_set], fun t ht ↦ ?_⟩
    have ht' : t ∈ Set.Icc (0 : ℝ) 20 := by rwa [dom_res_eq_set] at ht
    rw [evalTotal_res ht', evalTotal_res ht',
      dabiaTravelTime_eq_dist_on_first_zone hd0 (by linarith [ht'.2])]
  have hwp_mk : ∀ {d : ℝ}, 0 ≤ d → d ≤ 15 → (mkInst d).IsWellPosed := fun {d} hd0 hd15 ↦ by
    let β : List (ℝ × ℝ) := [(0, d), (20, 20 + d)]
    have hβ : IsBreakpointChain β :=
      isBreakpointChain_iff.2 (List.isChain_pair.2 ⟨by norm_num, by linarith, by norm_num⟩)
    have hsel : selectedFun β = PFun.res (fun t ↦ t + d) (Set.Icc 0 20) := by
      refine ext_dom_evalTotal.2
        ⟨by rw [dom_selectedFun_of_ne_nil (by simp [β]), dom_res_eq_set]; rfl, fun t ht ↦ ?_⟩
      have ht' : t ∈ Set.Icc (0 : ℝ) 20 := by
        rwa [dom_selectedFun_of_ne_nil (by simp [β])] at ht
      rw [evalTotal_res ht']
      rcases eq_or_lt_of_le ht'.1 with rfl | ht0
      · simpa [β] using evalTotal_selectedFun_head hβ (by simp [β])
      · rcases eq_or_lt_of_le ht'.2 with rfl | ht20
        · rw [evalTotal_selectedFun_at_first hβ (β₁ := [(0, d)]) (β₂ := []) rfl (by norm_num)]
        · rw [evalTotal_selectedFun_between hβ (β₁ := []) (β₂ := []) rfl ⟨ht0, ht20⟩,
            linearInterp_def]; dsimp only [β]; ring
    have hatf : ∀ i j, (mkInst d).arcATF i j = selectedFun β := fun i j ↦ by
      rw [RoutingInstance.arcATF_def, hsel]; dsimp only [mkInst]; rw [hconst_ttf hd0 hd15]
      refine ext_dom_evalTotal.2
        ⟨by rw [dom_res_eq_set, dom_res_eq_set, dom_res_eq_set], fun t ht ↦ ?_⟩
      have ht' : t ∈ Set.Icc (0 : ℝ) 20 := by rwa [dom_res_eq_set, dom_res_eq_set] at ht
      have ht_res : t ∈ (PFun.res (fun _ : ℝ ↦ d) (Set.Icc 0 20)).Dom :=
        (dom_res_eq_set _ _).symm ▸ ht'
      rw [evalTotal_res ht_res, evalTotal_res ht', evalTotal_res ht']
    have hlcpwl : IsLCPWL (PFun.res (fun _ : ℝ ↦ d) (Set.Icc 0 20)) := by
      have hdur : durationFun (selectedFun β) = PFun.res (fun _ ↦ d) (Set.Icc 0 20) := by
        rw [hsel]
        refine ext_dom_evalTotal.2
          ⟨by rw [dom_durationFun, dom_res_eq_set, dom_res_eq_set], fun t ht ↦ ?_⟩
        have ht' : t ∈ Set.Icc (0 : ℝ) 20 := by rwa [dom_durationFun, dom_res_eq_set] at ht
        have ht_res : t ∈ (PFun.res (fun s ↦ s + d) (Set.Icc 0 20)).Dom :=
          (dom_res_eq_set _ _).symm ▸ ht'
        rw [evalTotal_durationFun ht_res, evalTotal_res ht', evalTotal_res ht', add_sub_cancel_left]
      exact hdur ▸ isLCPWL_durationFun (isNDLCF_selectedFun hβ).isLCPWL
    rw [RoutingInstance.isWellPosed_iff]
    refine ⟨⟨()⟩, by norm_num [mkInst], by norm_num [mkInst], by norm_num [mkInst],
      by simp [mkInst], by norm_num [mkInst], by simp [mkInst], by norm_num [mkInst],
      fun v ↦ ⟨by cases v <;> norm_num [mkInst], le_rfl⟩, rfl, rfl, rfl, rfl,
      fun v ↦ by cases v <;> norm_num [mkInst], ?_, ?_⟩
    · intro e he; simp only [mkInst, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    · intro e _
      have hdom : (mkInst d).arcDomain = Set.Icc 0 20 := rfl
      have httf : (mkInst d).ttf e.1 e.2 = PFun.res (fun _ ↦ d) (Set.Icc 0 20) :=
        hconst_ttf hd0 hd15
      rw [httf, hatf e.1 e.2, hdom]
      refine ⟨dom_res_eq_set _ _, hlcpwl, fun t ht ↦ by rw [evalTotal_res ht]; exact hd0, ?_,
        β, ⟨hβ, rfl⟩, by simp [mkInst, β]⟩
      have hdom_β : (selectedFun β).Dom = Set.Icc 0 20 := by rw [hsel, dom_res_eq_set]
      exact hdom_β ▸ (isNDLCF_selectedFun hβ).monotoneOn
  have hwp_trunc : I_trunc.IsWellPosed := hwp_mk (by linarith) (by linarith)
  have hwp_full : I_full.IsWellPosed := hwp_mk (by linarith [hsqrt_bounds.1]) hsqrt_bounds.2.le
  have hdist_arc : ∀ u v, (u, v) ∈ I_trunc.arcs →
      dabiaTruncDist (coord u) (coord v) = d_trunc ∧
        fullScaledDist (coord u) (coord v) = d_full := by
    intro u v huv
    simp only [I_trunc, mkInst, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · have hsym : fullScaledDist (1, 1) (0, 0) = d_full := by
        change fullScaledDist (1, 1) (0, 0) = fullScaledDist (0, 0) (1, 1)
        rw [fullScaledDist_def, fullScaledDist_def]; norm_num
      exact ⟨by change dabiaTruncDist (1, 1) (0, 0) = _; rw [dabiaTruncDist_def, hsym]; rfl, hsym⟩
  have hfeas_t : I_trunc.IsFeasibleRoute [()] := by
    rw [RoutingInstance.isFeasibleRoute_iff, RoutingInstance.isFeasiblePath_iff]
    refine ⟨by simp, by simp, by rw [routeVertices_def]; simp [I_trunc, mkInst], by decide,
      by rw [routeVertices_def]; norm_num [I_trunc, mkInst], ⟨0, ?_⟩⟩
    rw [I_trunc.mem_dom_pathRTF_iff hwp_trunc (by simp)
      (by rw [routeVertices_def]; simp [I_trunc, mkInst])]
    have hrv : RouteVertices [()] = [.orig, .cust (), .dest] := rfl
    simp only [hrv, List.head_cons, RoutingInstance.pathBaseDom_orig, RoutingInstance.arcDomain_def]
    refine ⟨⟨by norm_num [I_trunc, mkInst], by norm_num [I_trunc, mkInst]⟩, fun k hk ↦ ?_⟩
    have hk_lt : k < 2 := by simp at hk; omega
    have hp0 : evalTotal (I_trunc.pathRTF [.orig]) 0 = 0 := by
      rw [RoutingInstance.pathRTF_singleton]
      exact evalTotal_idOn ⟨by norm_num [I_trunc, mkInst],
        by norm_num [I_trunc, mkInst, RoutingInstance.arcDomain_def]⟩
    have hatf0 : evalTotal (I_trunc.arcATF .orig (.cust ())) 0 = 14 := by
      have h0_dom : (0 : ℝ) ∈ (I_trunc.ttf .orig (.cust ())).Dom :=
        (dom_res_eq_set _ _).symm ▸ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 20)
      rw [I_trunc.evalTotal_arcATF _ _ h0_dom, zero_add]
      change evalTotal (PFun.res _ (Set.Icc 0 20)) 0 = 14
      rw [evalTotal_res (by norm_num : (0 : ℝ) ∈ Set.Icc 0 20),
        dabiaTravelTime_eq_dist_on_first_zone (by linarith) (by linarith), hd_trunc_eq]
    interval_cases k
    · simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_zero,
        List.getElem_cons_succ, hp0, hatf0]
      exact ⟨by norm_num [I_trunc, mkInst], by norm_num [I_trunc, mkInst]⟩
    · simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
        List.getElem_cons_zero]
      have hp1 : evalTotal (I_trunc.pathRTF [.orig, .cust ()]) 0 = 14 := by
        have happ : ([.orig, .cust ()] : List (Vertex Unit)) = [.orig] ++ [.cust ()] := rfl
        have hmem_in : (0 : ℝ) ∈ ((I_trunc.arcATF .orig (.cust ())).comp
            (I_trunc.pathRTF [.orig])).Dom := by
          rw [dom_comp_eq, I_trunc.dom_arcATF]
          refine ⟨?_, ?_⟩
          · rw [RoutingInstance.pathRTF_singleton, dom_idOn]
            exact ⟨by norm_num [I_trunc, mkInst],
              by norm_num [I_trunc, mkInst, RoutingInstance.arcDomain_def]⟩
          · rw [hp0]; exact (dom_res_eq_set _ _).symm ▸ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 20)
        have hmem_comp : (0 : ℝ) ∈
            ((I_trunc.vertexRTF (.cust ())).comp
              ((I_trunc.arcATF .orig (.cust ())).comp (I_trunc.pathRTF [.orig]))).Dom := by
          rw [dom_comp_eq]; refine ⟨hmem_in, ?_⟩
          rw [evalTotal_comp hmem_in, hp0, hatf0, I_trunc.dom_vertexRTF_cust]
          norm_num [I_trunc, mkInst]
        rw [happ, I_trunc.pathRTF_append_singleton (p := [.orig]) (by simp) (.cust ()),
          List.getLast_singleton, evalTotal_comp hmem_comp, evalTotal_comp hmem_in, hp0, hatf0,
          I_trunc.evalTotal_vertexRTF_cust () (by norm_num [I_trunc, mkInst])]
        norm_num [I_trunc, mkInst]
      rw [hp1]
      have h14_dom : (14 : ℝ) ∈ (I_trunc.ttf (.cust ()) .dest).Dom :=
        (dom_res_eq_set _ _).symm ▸ (by norm_num : (14 : ℝ) ∈ Set.Icc 0 20)
      rw [I_trunc.evalTotal_arcATF _ _ h14_dom]
      change 14 ∈ Set.Icc (0 : ℝ) 20 ∧ 14 + evalTotal (PFun.res _ (Set.Icc 0 20)) 14 ≤ 200
      rw [evalTotal_res (by norm_num : (14 : ℝ) ∈ Set.Icc 0 20),
        dabiaTravelTime_eq_dist_on_first_zone (by linarith) (by linarith), hd_trunc_eq]
      norm_num
  refine ⟨coord, I_trunc, I_full, ?_, hwp_trunc, hwp_full, ?_, hfeas_t, ?_, ?_⟩
  · intro u v huv; obtain ⟨hdt, hdf⟩ := hdist_arc u v huv
    exact ⟨fun t ht ↦ hdt ▸ evalTotal_res (ht : t ∈ Set.Icc (0 : ℝ) 20),
      fun t ht ↦ hdf ▸ evalTotal_res (ht : t ∈ Set.Icc (0 : ℝ) 20)⟩
  · rw [RoutingInstance.isTravelTimeLowerBound_iff]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun e _ t ht ↦ ?_⟩
    have ht' : t ∈ Set.Icc (0 : ℝ) 20 := ht
    change evalTotal (PFun.res _ (Set.Icc 0 20)) t ≤ evalTotal (PFun.res _ (Set.Icc 0 20)) t
    rw [evalTotal_res ht', evalTotal_res ht']
    exact dabiaTravelTime_mono_dist 200 .slow (dabiaTruncDist_bounds (0, 0) (1, 1)).2.2.1 t
  · rw [RoutingInstance.isFeasibleSolution_iff]
    exact ⟨by simp [I_trunc, mkInst], fun rC hrC ↦ Finset.mem_singleton.1 hrC ▸ hfeas_t,
      fun () ↦ ⟨[()], by simp, fun _ h ↦ Finset.mem_singleton.1 h.1⟩⟩
  · intro hfeas_f
    obtain ⟨_, _, _, _, _, t, ht⟩ :=
      I_full.isFeasibleRoute_iff.1 hfeas_f |>.imp_right I_full.isFeasiblePath_iff.1
    rw [I_full.mem_dom_pathRTF_iff hwp_full (by simp)
      (by rw [routeVertices_def]; simp [I_full, mkInst])] at ht
    have hrv : RouteVertices [()] = [.orig, .cust (), .dest] := rfl
    obtain ⟨hbase, hall⟩ := ht
    have ht0 : t = 0 := by
      simp only [hrv, List.head_cons, RoutingInstance.pathBaseDom_orig] at hbase
      exact le_antisymm hbase.1.2 hbase.1.1
    subst ht0
    have hk0 := (hall 0 (by simp [hrv])).2
    simp only [hrv, List.take_succ_cons, List.take_zero, List.getElem_cons_zero,
      List.getElem_cons_succ, RoutingInstance.pathRTF_singleton] at hk0
    have hp0 : evalTotal (idOn (I_full.pathBaseDom .orig)) 0 = 0 :=
      evalTotal_idOn ⟨⟨le_rfl, le_rfl⟩, by norm_num [I_full, mkInst, RoutingInstance.arcDomain_def]⟩
    have h0_dom : (0 : ℝ) ∈ (I_full.ttf .orig (.cust ())).Dom :=
      (dom_res_eq_set _ _).symm ▸ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 20)
    rw [hp0, I_full.evalTotal_arcATF _ _ h0_dom, zero_add] at hk0
    have hev : evalTotal (I_full.ttf .orig (.cust ())) 0 = d_full := by
      change evalTotal (PFun.res _ (Set.Icc 0 20)) 0 = d_full
      rw [evalTotal_res (by norm_num : (0 : ℝ) ∈ Set.Icc 0 20),
        dabiaTravelTime_eq_dist_on_first_zone (by linarith [hsqrt_bounds.1])
          (by linarith [hsqrt_bounds.2])]
    have hlat : I_full.latest (.cust ()) = 14 := rfl
    linarith [hsqrt_bounds.1, hev, hlat, hk0]

end Papers.arxiv_2609_29597
