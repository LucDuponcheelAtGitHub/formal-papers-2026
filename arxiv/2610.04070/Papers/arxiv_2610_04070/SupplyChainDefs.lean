module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duleabom An, Chungmok Lee, Sophie N.
   Parragh, "Accelerated Benders decomposition for bi-objective mixed integer programming",
   arXiv:2610.04070, https://arxiv.org/abs/2610.04070. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Sustainable Supply Chain Network Design Formulation

Formalizes the bi-objective mixed integer sustainable supply chain network design (SCND) model
and its Benders second-stage dual subproblem from Duleabom An, Chungmok Lee, and Sophie N. Parragh,
"Accelerated Benders decomposition for bi-objective mixed integer programming" (`arXiv:2610.04070`).

## Main declarations

- `SupplyChainVertex`, `SupplyChainArc`, `SupplyChainArc.src`, `SupplyChainArc.dst`:
  four-layer directed supply chain graph $G = (V, A)$ across suppliers `I`, candidate plants `J`,
  candidate distribution centres `K`, and customers `L`.
- `boolInd`: real-valued $\{0, 1\}$-indicator of a Boolean decision variable.
- `SupplyChainInstance`, `SupplyChainInstance.IsNonneg`: cost, capacity, volume, emission, demand,
  and facility-count parameters of an SCND instance together with parameter nonnegativity.
- `SupplyChainSchedule`: first-stage binary facility/mode choices and second-stage continuous flows
  and processing quantities.
- `scndFirstStageCost`, `scndSecondStageCost`, `scndCostObj`, `scndEmissionObj`, `scndWeightedObj`:
  economic cost, $\mathrm{CO}_2$ emission, and weighted-sum objectives.
- `IsScndFirstStageFeasible`, `IsScndSecondStageFeasible`, `IsScndFeasible`:
  first-stage, second-stage, and combined primal feasibility predicates.
- `ScndDualVar`, `scndDualObj`, `IsScndDualFeasible`, `scndDualObj_le_weighted_secondStageCost`:
  exact Lagrangian dual of the weighted second-stage linear program and weak duality.
- `LiteralScndDualVar`, `literalScndDualObj`, `IsLiteralScndDualFeasible`:
  literal printed Appendix A dual formulation for comparison and erratum analysis.

## Source correspondence

- Four-layer network, parameters, decision variables, primal objectives, and constraints:
  `arXiv:2610.04070`, Section 3.1 and Appendix A (Bi-objective SCND Model).
- Dual subproblem of the bi-objective SCND model:
  `arXiv:2610.04070`, Appendix A (Dual Subproblem of the Bi-objective SCND Model).

## Formalization Notes

In Appendix A of `arXiv:2610.04070`, the printed dual subproblem omits the scalarisation weight
from the variable transportation cost term in the third dual constraint, assigns the same dual
symbol to both arc-capacity bounds in the objective and distribution-centre capacity bounds in the
constraints without linking them, omits the upper-capacity dual multipliers from the flow
constraints, and reverses the sign on the lower-threshold dual multiplier in the third constraint.
Both the exact LP dual (`ScndDualVar`, `IsScndDualFeasible`, `scndDualObj`) and the literal
printed Appendix A equations (`LiteralScndDualVar`, `IsLiteralScndDualFeasible`,
`literalScndDualObj`) are formalized here.
-/

public section

namespace Papers.arxiv_2610_04070

/-! ### Four-layer directed supply chain network -/

/-- Vertices $V = I \cup J \cup K \cup L$ of the four-layer supply chain network across
suppliers `I`, candidate plants `J`, candidate distribution centres `K`, and customers `L`. -/
abbrev SupplyChainVertex (I J K L : Type*) := (I ⊕ J) ⊕ (K ⊕ L)

/-- Directed inter-layer arcs $A = (I \times J) \cup (J \times K) \cup (K \times L)$ connecting
successive layers of the supply chain network. -/
abbrev SupplyChainArc (I J K L : Type*) := (I × J) ⊕ (J × K) ⊕ (K × L)

/-- Source vertex of a directed supply chain arc. -/
def SupplyChainArc.src {I J K L : Type*} (a : SupplyChainArc I J K L) :
    SupplyChainVertex I J K L :=
  Sum.elim (fun p ↦ Sum.inl (Sum.inl p.1))
    (Sum.elim (fun p ↦ Sum.inl (Sum.inr p.1)) (fun p ↦ Sum.inr (Sum.inl p.1))) a

/-- Destination vertex of a directed supply chain arc. -/
def SupplyChainArc.dst {I J K L : Type*} (a : SupplyChainArc I J K L) :
    SupplyChainVertex I J K L :=
  Sum.elim (fun p ↦ Sum.inl (Sum.inr p.2))
    (Sum.elim (fun p ↦ Sum.inr (Sum.inl p.2)) (fun p ↦ Sum.inr (Sum.inr p.2))) a

/-- Evaluates `SupplyChainArc.src` on a supplier-to-plant arc. -/
@[simp, grind =]
theorem SupplyChainArc.src_inl {I J K L : Type*} (i : I) (j : J) :
    SupplyChainArc.src (Sum.inl (i, j) : SupplyChainArc I J K L) = Sum.inl (Sum.inl i) := by rfl

/-- Evaluates `SupplyChainArc.src` on a plant-to-DC arc. -/
@[simp, grind =]
theorem SupplyChainArc.src_inr_inl {I J K L : Type*} (j : J) (k : K) :
    SupplyChainArc.src (Sum.inr (Sum.inl (j, k)) : SupplyChainArc I J K L) =
      Sum.inl (Sum.inr j) := by rfl

/-- Evaluates `SupplyChainArc.src` on a DC-to-customer arc. -/
@[simp, grind =]
theorem SupplyChainArc.src_inr_inr {I J K L : Type*} (k : K) (l : L) :
    SupplyChainArc.src (Sum.inr (Sum.inr (k, l)) : SupplyChainArc I J K L) =
      Sum.inr (Sum.inl k) := by rfl

/-- Evaluates `SupplyChainArc.dst` on a supplier-to-plant arc. -/
@[simp, grind =]
theorem SupplyChainArc.dst_inl {I J K L : Type*} (i : I) (j : J) :
    SupplyChainArc.dst (Sum.inl (i, j) : SupplyChainArc I J K L) = Sum.inl (Sum.inr j) := by rfl

/-- Evaluates `SupplyChainArc.dst` on a plant-to-DC arc. -/
@[simp, grind =]
theorem SupplyChainArc.dst_inr_inl {I J K L : Type*} (j : J) (k : K) :
    SupplyChainArc.dst (Sum.inr (Sum.inl (j, k)) : SupplyChainArc I J K L) =
      Sum.inr (Sum.inl k) := by rfl

/-- Evaluates `SupplyChainArc.dst` on a DC-to-customer arc. -/
@[simp, grind =]
theorem SupplyChainArc.dst_inr_inr {I J K L : Type*} (k : K) (l : L) :
    SupplyChainArc.dst (Sum.inr (Sum.inr (k, l)) : SupplyChainArc I J K L) =
      Sum.inr (Sum.inr l) := by rfl

/-- Every directed inter-layer arc connects vertices in distinct layers, so `a.src ≠ a.dst`. -/
theorem SupplyChainArc.src_ne_dst {I J K L : Type*} (a : SupplyChainArc I J K L) :
    a.src ≠ a.dst := by
  rcases a with ⟨i, j⟩ | ⟨j, k⟩ | ⟨k, l⟩ <;> simp

/-- Real-valued $\{0, 1\}$-indicator of a Boolean decision variable. -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional unfolding of `boolInd`. -/
theorem boolInd_def (b : Bool) : boolInd b = if b then 1 else 0 := by rfl

/-- Indicator value on `true`. -/
@[simp, grind =]
theorem boolInd_true : boolInd true = 1 := by rfl

/-- Indicator value on `false`. -/
@[simp, grind =]
theorem boolInd_false : boolInd false = 0 := by rfl

/-- Nonnegativity of `boolInd`. -/
@[simp, grind .]
theorem boolInd_nonneg (b : Bool) : 0 ≤ boolInd b := by
  cases b <;> simp

/-- Upper bound `boolInd b ≤ 1`. -/
@[simp, grind .]
theorem boolInd_le_one (b : Bool) : boolInd b ≤ 1 := by
  cases b <;> simp

/-! ### SCND instance parameters -/

/-- Parameter specification of a bi-objective sustainable supply chain network design instance
over suppliers `I`, candidate plants `J`, candidate DCs `K`, customers `L`, transport modes `M`,
and technology levels `T`. -/
@[ext]
structure SupplyChainInstance (I J K L M T : Type*) where
  /-- Fixed cost $c_j^t$ of opening facility $j \in J \cup K$ with technology $t \in T$. -/
  fixedOpenCost : J ⊕ K → T → ℝ
  /-- Unit processing cost $a_i$ at supplier $i \in I$. -/
  supplierProcCost : I → ℝ
  /-- Unit processing cost $e_j^t$ at facility $j \in J \cup K$ with technology $t \in T$. -/
  facilityProcCost : J ⊕ K → T → ℝ
  /-- Capacity $\mathrm{cap}_i$ of supplier $i \in I$. -/
  supplierCap : I → ℝ
  /-- Capacity $\mathrm{cap}_j$ of facility $j \in J \cup K$. -/
  facilityCap : J ⊕ K → ℝ
  /-- Fixed cost $g_{ij}^m$ of using transport mode $m \in M$ along arc $(i, j) \in A$. -/
  fixedTransportCost : SupplyChainArc I J K L → M → ℝ
  /-- Variable transport cost $v_{ij}^m$ per unit on arc $(i, j) \in A$ using mode $m \in M$. -/
  varTransportCost : SupplyChainArc I J K L → M → ℝ
  /-- Minimum threshold volume $\underline{V}_{ij}^m$ for mode $m \in M$ on arc $(i, j) \in A$. -/
  minVolume : SupplyChainArc I J K L → M → ℝ
  /-- Capacity $\bar{V}_{ij}^m$ of transport mode $m \in M$ along arc $(i, j) \in A$. -/
  maxCapacity : SupplyChainArc I J K L → M → ℝ
  /-- Unitary $\mathrm{CO}_2$ emissions $b_i$ at supplier $i \in I$. -/
  supplierEmission : I → ℝ
  /-- $\mathrm{CO}_2$ emissions $q_j^t$ per unit processed at $j \in J \cup K$ with $t \in T$. -/
  facilityEmission : J ⊕ K → T → ℝ
  /-- $\mathrm{CO}_2$ emissions $r_{ij}^m$ per unit transported along $(i, j) \in A$ via $m$. -/
  transportEmission : SupplyChainArc I J K L → M → ℝ
  /-- Demand $d_l$ of customer $l \in L$. -/
  demand : L → ℝ
  /-- Maximum number $J_{\max}$ of plants that may be established. -/
  maxPlants : ℕ
  /-- Maximum number $K_{\max}$ of distribution centres that may be established. -/
  maxDCs : ℕ

/-- Nonnegativity of all real-valued cost, capacity, volume, emission, and demand parameters of an
SCND instance. -/
def SupplyChainInstance.IsNonneg {I J K L M T : Type*}
    (S : SupplyChainInstance I J K L M T) : Prop :=
  (∀ j t, 0 ≤ S.fixedOpenCost j t) ∧ (∀ i, 0 ≤ S.supplierProcCost i) ∧
  (∀ j t, 0 ≤ S.facilityProcCost j t) ∧ (∀ i, 0 ≤ S.supplierCap i) ∧
  (∀ j, 0 ≤ S.facilityCap j) ∧ (∀ a m, 0 ≤ S.fixedTransportCost a m) ∧
  (∀ a m, 0 ≤ S.varTransportCost a m) ∧ (∀ a m, 0 ≤ S.minVolume a m) ∧
  (∀ a m, 0 ≤ S.maxCapacity a m) ∧ (∀ i, 0 ≤ S.supplierEmission i) ∧
  (∀ j t, 0 ≤ S.facilityEmission j t) ∧ (∀ a m, 0 ≤ S.transportEmission a m) ∧
  (∀ l, 0 ≤ S.demand l)

/-- Definitional unfolding of `SupplyChainInstance.IsNonneg`. -/
theorem SupplyChainInstance.isNonneg_def {I J K L M T : Type*}
    (S : SupplyChainInstance I J K L M T) :
    S.IsNonneg ↔
      (∀ j t, 0 ≤ S.fixedOpenCost j t) ∧ (∀ i, 0 ≤ S.supplierProcCost i) ∧
      (∀ j t, 0 ≤ S.facilityProcCost j t) ∧ (∀ i, 0 ≤ S.supplierCap i) ∧
      (∀ j, 0 ≤ S.facilityCap j) ∧ (∀ a m, 0 ≤ S.fixedTransportCost a m) ∧
      (∀ a m, 0 ≤ S.varTransportCost a m) ∧ (∀ a m, 0 ≤ S.minVolume a m) ∧
      (∀ a m, 0 ≤ S.maxCapacity a m) ∧ (∀ i, 0 ≤ S.supplierEmission i) ∧
      (∀ j t, 0 ≤ S.facilityEmission j t) ∧ (∀ a m, 0 ≤ S.transportEmission a m) ∧
      (∀ l, 0 ≤ S.demand l) := (Iff.rfl : S.IsNonneg ↔ _)

/-- Simplification characterization of `SupplyChainInstance.IsNonneg`. -/
@[simp, grind =]
theorem SupplyChainInstance.isNonneg_iff {I J K L M T : Type*}
    (S : SupplyChainInstance I J K L M T) :
    S.IsNonneg ↔
      (∀ j t, 0 ≤ S.fixedOpenCost j t) ∧ (∀ i, 0 ≤ S.supplierProcCost i) ∧
      (∀ j t, 0 ≤ S.facilityProcCost j t) ∧ (∀ i, 0 ≤ S.supplierCap i) ∧
      (∀ j, 0 ≤ S.facilityCap j) ∧ (∀ a m, 0 ≤ S.fixedTransportCost a m) ∧
      (∀ a m, 0 ≤ S.varTransportCost a m) ∧ (∀ a m, 0 ≤ S.minVolume a m) ∧
      (∀ a m, 0 ≤ S.maxCapacity a m) ∧ (∀ i, 0 ≤ S.supplierEmission i) ∧
      (∀ j t, 0 ≤ S.facilityEmission j t) ∧ (∀ a m, 0 ≤ S.transportEmission a m) ∧
      (∀ l, 0 ≤ S.demand l) := (Iff.rfl : S.IsNonneg ↔ _)

section NonnegProjections

variable {I J K L M T : Type*} {S : SupplyChainInstance I J K L M T}

/-- Nonnegativity of fixed facility opening costs from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.fixedOpenCost_nonneg (h : S.IsNonneg) (j : J ⊕ K) (t : T) :
    0 ≤ S.fixedOpenCost j t := h.1 j t

/-- Nonnegativity of unit supplier processing costs from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.supplierProcCost_nonneg (h : S.IsNonneg) (i : I) :
    0 ≤ S.supplierProcCost i := h.2.1 i

/-- Nonnegativity of unit facility processing costs from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.facilityProcCost_nonneg (h : S.IsNonneg) (j : J ⊕ K) (t : T) :
    0 ≤ S.facilityProcCost j t := h.2.2.1 j t

/-- Nonnegativity of supplier capacities from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.supplierCap_nonneg (h : S.IsNonneg) (i : I) :
    0 ≤ S.supplierCap i := h.2.2.2.1 i

/-- Nonnegativity of facility capacities from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.facilityCap_nonneg (h : S.IsNonneg) (j : J ⊕ K) :
    0 ≤ S.facilityCap j := h.2.2.2.2.1 j

/-- Nonnegativity of fixed transport mode costs from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.fixedTransportCost_nonneg (h : S.IsNonneg)
    (a : SupplyChainArc I J K L) (m : M) :
    0 ≤ S.fixedTransportCost a m := h.2.2.2.2.2.1 a m

/-- Nonnegativity of variable transport costs from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.varTransportCost_nonneg (h : S.IsNonneg)
    (a : SupplyChainArc I J K L) (m : M) :
    0 ≤ S.varTransportCost a m := h.2.2.2.2.2.2.1 a m

/-- Nonnegativity of minimum arc flow thresholds from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.minVolume_nonneg (h : S.IsNonneg)
    (a : SupplyChainArc I J K L) (m : M) :
    0 ≤ S.minVolume a m := h.2.2.2.2.2.2.2.1 a m

/-- Nonnegativity of maximum arc transport capacities from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.maxCapacity_nonneg (h : S.IsNonneg)
    (a : SupplyChainArc I J K L) (m : M) :
    0 ≤ S.maxCapacity a m := h.2.2.2.2.2.2.2.2.1 a m

/-- Nonnegativity of unitary supplier emissions from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.supplierEmission_nonneg (h : S.IsNonneg) (i : I) :
    0 ≤ S.supplierEmission i := h.2.2.2.2.2.2.2.2.2.1 i

/-- Nonnegativity of unit facility emissions from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.facilityEmission_nonneg (h : S.IsNonneg) (j : J ⊕ K) (t : T) :
    0 ≤ S.facilityEmission j t := h.2.2.2.2.2.2.2.2.2.2.1 j t

/-- Nonnegativity of unit transport emissions from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.transportEmission_nonneg (h : S.IsNonneg)
    (a : SupplyChainArc I J K L) (m : M) :
    0 ≤ S.transportEmission a m := h.2.2.2.2.2.2.2.2.2.2.2.1 a m

/-- Nonnegativity of customer demands from `S.IsNonneg`. -/
theorem SupplyChainInstance.IsNonneg.demand_nonneg (h : S.IsNonneg) (l : L) :
    0 ≤ S.demand l := h.2.2.2.2.2.2.2.2.2.2.2.2 l

end NonnegProjections

/-! ### SCND decision variables -/

/-- First- and second-stage decision variables of the bi-objective SCND problem. -/
@[ext]
structure SupplyChainSchedule (I J K L M T : Type*) where
  /-- Binary indicator $y_j^t \in \{0, 1\}$ equal to `true` iff facility $j$ opens with $t$. -/
  openFacility : J ⊕ K → T → Bool
  /-- Binary indicator $u_{ij}^m \in \{0, 1\}$ equal to `true` iff mode $m$ is used on $a$. -/
  selectMode : SupplyChainArc I J K L → M → Bool
  /-- Continuous flow $x_{ij}^m \ge 0$ on arc $a$ using transport mode $m$. -/
  flow : SupplyChainArc I J K L → M → ℝ
  /-- Continuous processed quantity $h_j^t \ge 0$ at facility $j$ with technology $t$. -/
  processed : J ⊕ K → T → ℝ

/-- Trivial all-closed, zero-flow schedule. -/
def SupplyChainSchedule.zero (I J K L M T : Type*) : SupplyChainSchedule I J K L M T where
  openFacility := fun _ _ ↦ false
  selectMode := fun _ _ ↦ false
  flow := fun _ _ ↦ 0
  processed := fun _ _ ↦ 0

/-- Facility opening indicator of `SupplyChainSchedule.zero`. -/
@[simp, grind =]
theorem SupplyChainSchedule.zero_openFacility {I J K L M T : Type*} (j : J ⊕ K) (t : T) :
    (SupplyChainSchedule.zero I J K L M T).openFacility j t = false := by rfl

/-- Mode selection indicator of `SupplyChainSchedule.zero`. -/
@[simp, grind =]
theorem SupplyChainSchedule.zero_selectMode {I J K L M T : Type*}
    (a : SupplyChainArc I J K L) (m : M) :
    (SupplyChainSchedule.zero I J K L M T).selectMode a m = false := by rfl

/-- Arc flow of `SupplyChainSchedule.zero`. -/
@[simp, grind =]
theorem SupplyChainSchedule.zero_flow {I J K L M T : Type*}
    (a : SupplyChainArc I J K L) (m : M) :
    (SupplyChainSchedule.zero I J K L M T).flow a m = 0 := by rfl

/-- Processed facility quantity of `SupplyChainSchedule.zero`. -/
@[simp, grind =]
theorem SupplyChainSchedule.zero_processed {I J K L M T : Type*} (j : J ⊕ K) (t : T) :
    (SupplyChainSchedule.zero I J K L M T).processed j t = 0 := by rfl

/-! ### SCND objectives and primal feasibility -/

section ObjectivesAndConstraints

variable {I J K L M T : Type*}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype T]

/-- First-stage fixed facility opening and transport mode selection cost. -/
def scndFirstStageCost (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) : ℝ :=
  ∑ j : J ⊕ K, ∑ t : T, S.fixedOpenCost j t * boolInd (sol.openFacility j t) +
    ∑ a : SupplyChainArc I J K L, ∑ m : M,
      S.fixedTransportCost a m * boolInd (sol.selectMode a m)

/-- Definitional unfolding of `scndFirstStageCost`. -/
theorem scndFirstStageCost_def (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    scndFirstStageCost S sol =
      ∑ j : J ⊕ K, ∑ t : T, S.fixedOpenCost j t * boolInd (sol.openFacility j t) +
        ∑ a : SupplyChainArc I J K L, ∑ m : M,
          S.fixedTransportCost a m * boolInd (sol.selectMode a m) := by rfl

/-- Second-stage variable supplier processing, facility processing, and transportation cost. -/
def scndSecondStageCost (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) : ℝ :=
  ∑ i : I, ∑ j : J, ∑ m : M, S.supplierProcCost i * sol.flow (Sum.inl (i, j)) m +
    ∑ j : J ⊕ K, ∑ t : T, S.facilityProcCost j t * sol.processed j t +
    ∑ a : SupplyChainArc I J K L, ∑ m : M, S.varTransportCost a m * sol.flow a m

/-- Definitional unfolding of `scndSecondStageCost`. -/
theorem scndSecondStageCost_def (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    scndSecondStageCost S sol =
      ∑ i : I, ∑ j : J, ∑ m : M, S.supplierProcCost i * sol.flow (Sum.inl (i, j)) m +
        ∑ j : J ⊕ K, ∑ t : T, S.facilityProcCost j t * sol.processed j t +
        ∑ a : SupplyChainArc I J K L, ∑ m : M, S.varTransportCost a m * sol.flow a m := by rfl

/-- Total economic cost objective of the bi-objective SCND problem. -/
def scndCostObj (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) : ℝ :=
  scndFirstStageCost S sol + scndSecondStageCost S sol

/-- Definitional unfolding of `scndCostObj`. -/
theorem scndCostObj_def (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    scndCostObj S sol = scndFirstStageCost S sol + scndSecondStageCost S sol := by rfl

/-- Total $\mathrm{CO}_2$ emissions objective of the bi-objective SCND problem. -/
def scndEmissionObj (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) : ℝ :=
  ∑ i : I, ∑ j : J, ∑ m : M, S.supplierEmission i * sol.flow (Sum.inl (i, j)) m +
    ∑ j : J ⊕ K, ∑ t : T, S.facilityEmission j t * sol.processed j t +
    ∑ a : SupplyChainArc I J K L, ∑ m : M, S.transportEmission a m * sol.flow a m

/-- Definitional unfolding of `scndEmissionObj`. -/
theorem scndEmissionObj_def (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    scndEmissionObj S sol =
      ∑ i : I, ∑ j : J, ∑ m : M, S.supplierEmission i * sol.flow (Sum.inl (i, j)) m +
        ∑ j : J ⊕ K, ∑ t : T, S.facilityEmission j t * sol.processed j t +
        ∑ a : SupplyChainArc I J K L, ∑ m : M,
          S.transportEmission a m * sol.flow a m := by rfl

/-- Weighted-sum scalarised objective $w \cdot z_1 + (1 - w) \cdot z_2$ for weight
$w \in \mathbb{R}$. -/
def scndWeightedObj (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (sol : SupplyChainSchedule I J K L M T) : ℝ :=
  w * scndCostObj S sol + (1 - w) * scndEmissionObj S sol

/-- Definitional unfolding of `scndWeightedObj`. -/
theorem scndWeightedObj_def (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (sol : SupplyChainSchedule I J K L M T) :
    scndWeightedObj S w sol = w * scndCostObj S sol + (1 - w) * scndEmissionObj S sol := by rfl

/-- Decomposes `scndWeightedObj` into first-stage weighted cost plus second-stage weighted cost. -/
theorem scndWeightedObj_eq_add (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (sol : SupplyChainSchedule I J K L M T) :
    scndWeightedObj S w sol =
      w * scndFirstStageCost S sol +
        (w * scndSecondStageCost S sol + (1 - w) * scndEmissionObj S sol) := by
  rw [scndWeightedObj_def S w sol, scndCostObj_def S sol]
  ring

/-- Weighted-sum objective at weight `0` equals the $\mathrm{CO}_2$ emissions objective. -/
@[simp]
theorem scndWeightedObj_zero (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    scndWeightedObj S 0 sol = scndEmissionObj S sol := by
  rw [scndWeightedObj_def S 0 sol]
  ring

/-- Weighted-sum objective at weight `1` equals the economic cost objective. -/
@[simp]
theorem scndWeightedObj_one (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    scndWeightedObj S 1 sol = scndCostObj S sol := by
  rw [scndWeightedObj_def S 1 sol]
  ring

/-- Nonnegativity of `scndFirstStageCost` when all instance parameters are nonnegative. -/
theorem scndFirstStageCost_nonneg {S : SupplyChainInstance I J K L M T} (hS : S.IsNonneg)
    (sol : SupplyChainSchedule I J K L M T) :
    0 ≤ scndFirstStageCost S sol := by
  rw [scndFirstStageCost_def S sol]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun t _ ↦ ?_)
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun m _ ↦ ?_)
  · exact mul_nonneg (hS.fixedOpenCost_nonneg j t) (boolInd_nonneg _)
  · exact mul_nonneg (hS.fixedTransportCost_nonneg a m) (boolInd_nonneg _)

/-- Nonnegativity of `scndSecondStageCost` for nonnegative parameters and nonnegative variables. -/
theorem scndSecondStageCost_nonneg {S : SupplyChainInstance I J K L M T} (hS : S.IsNonneg)
    {sol : SupplyChainSchedule I J K L M T}
    (hFlow : ∀ a m, 0 ≤ sol.flow a m) (hProc : ∀ j t, 0 ≤ sol.processed j t) :
    0 ≤ scndSecondStageCost S sol := by
  rw [scndSecondStageCost_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hS.supplierProcCost_nonneg i) (hFlow _ m)
  · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (hS.facilityProcCost_nonneg j t) (hProc j t)
  · exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hS.varTransportCost_nonneg a m) (hFlow a m)

/-- Nonnegativity of `scndEmissionObj` for nonnegative parameters and nonnegative variables. -/
theorem scndEmissionObj_nonneg {S : SupplyChainInstance I J K L M T} (hS : S.IsNonneg)
    {sol : SupplyChainSchedule I J K L M T}
    (hFlow : ∀ a m, 0 ≤ sol.flow a m) (hProc : ∀ j t, 0 ≤ sol.processed j t) :
    0 ≤ scndEmissionObj S sol := by
  rw [scndEmissionObj_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hS.supplierEmission_nonneg i) (hFlow _ m)
  · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (hS.facilityEmission_nonneg j t) (hProc j t)
  · exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hS.transportEmission_nonneg a m) (hFlow a m)

end ObjectivesAndConstraints

section FirstStageFeasibility

variable {I J K L M T : Type*} [Fintype J] [Fintype K] [Fintype M] [Fintype T]

/-- First-stage binary feasibility: at most one technology per facility, at most one transport mode
per arc, and cardinality bounds on open plants and DCs. -/
def IsScndFirstStageFeasible (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) : Prop :=
  (∀ j : J ⊕ K, ∑ t : T, boolInd (sol.openFacility j t) ≤ 1) ∧
  (∀ a : SupplyChainArc I J K L, ∑ m : M, boolInd (sol.selectMode a m) ≤ 1) ∧
  (∑ j : J, ∑ t : T, boolInd (sol.openFacility (Sum.inl j) t) ≤ (S.maxPlants : ℝ)) ∧
  (∑ k : K, ∑ t : T, boolInd (sol.openFacility (Sum.inr k) t) ≤ (S.maxDCs : ℝ))

/-- Definitional unfolding of `IsScndFirstStageFeasible`. -/
theorem isScndFirstStageFeasible_def (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    IsScndFirstStageFeasible S sol ↔
      (∀ j : J ⊕ K, ∑ t : T, boolInd (sol.openFacility j t) ≤ 1) ∧
      (∀ a : SupplyChainArc I J K L, ∑ m : M, boolInd (sol.selectMode a m) ≤ 1) ∧
      (∑ j : J, ∑ t : T, boolInd (sol.openFacility (Sum.inl j) t) ≤ (S.maxPlants : ℝ)) ∧
      (∑ k : K, ∑ t : T, boolInd (sol.openFacility (Sum.inr k) t) ≤ (S.maxDCs : ℝ)) :=
  (Iff.rfl : IsScndFirstStageFeasible S sol ↔ _)

/-- Simplification characterization of `IsScndFirstStageFeasible`. -/
@[simp, grind =]
theorem isScndFirstStageFeasible_iff (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    IsScndFirstStageFeasible S sol ↔
      (∀ j : J ⊕ K, ∑ t : T, boolInd (sol.openFacility j t) ≤ 1) ∧
      (∀ a : SupplyChainArc I J K L, ∑ m : M, boolInd (sol.selectMode a m) ≤ 1) ∧
      (∑ j : J, ∑ t : T, boolInd (sol.openFacility (Sum.inl j) t) ≤ (S.maxPlants : ℝ)) ∧
      (∑ k : K, ∑ t : T, boolInd (sol.openFacility (Sum.inr k) t) ≤ (S.maxDCs : ℝ)) :=
  (Iff.rfl : IsScndFirstStageFeasible S sol ↔ _)

/-- At most one technology is selected per facility in a first-stage feasible schedule. -/
theorem IsScndFirstStageFeasible.openFacility_sum_le_one
    {S : SupplyChainInstance I J K L M T} {sol : SupplyChainSchedule I J K L M T}
    (h : IsScndFirstStageFeasible S sol) (j : J ⊕ K) :
    ∑ t : T, boolInd (sol.openFacility j t) ≤ 1 := h.1 j

/-- At most one transport mode is selected per arc in a first-stage feasible schedule. -/
theorem IsScndFirstStageFeasible.selectMode_sum_le_one
    {S : SupplyChainInstance I J K L M T} {sol : SupplyChainSchedule I J K L M T}
    (h : IsScndFirstStageFeasible S sol) (a : SupplyChainArc I J K L) :
    ∑ m : M, boolInd (sol.selectMode a m) ≤ 1 := h.2.1 a

/-- Number of open plants does not exceed `S.maxPlants`. -/
theorem IsScndFirstStageFeasible.plantCount_le
    {S : SupplyChainInstance I J K L M T} {sol : SupplyChainSchedule I J K L M T}
    (h : IsScndFirstStageFeasible S sol) :
    ∑ j : J, ∑ t : T, boolInd (sol.openFacility (Sum.inl j) t) ≤ (S.maxPlants : ℝ) := h.2.2.1

/-- Number of open DCs does not exceed `S.maxDCs`. -/
theorem IsScndFirstStageFeasible.dcCount_le
    {S : SupplyChainInstance I J K L M T} {sol : SupplyChainSchedule I J K L M T}
    (h : IsScndFirstStageFeasible S sol) :
    ∑ k : K, ∑ t : T, boolInd (sol.openFacility (Sum.inr k) t) ≤ (S.maxDCs : ℝ) := h.2.2.2

/-- The trivial schedule `SupplyChainSchedule.zero` is always first-stage feasible. -/
theorem isScndFirstStageFeasible_zero (S : SupplyChainInstance I J K L M T) :
    IsScndFirstStageFeasible S (SupplyChainSchedule.zero I J K L M T) := by
  rw [isScndFirstStageFeasible_iff S]
  simp [Nat.cast_nonneg]

end FirstStageFeasibility

section SecondStageFeasibility

variable {I J K L M T : Type*}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype T]

/-- Second-stage continuous feasibility: flow conservation, processing balance, customer demand
satisfaction, supplier/facility/arc capacities, minimum flow thresholds, and nonnegativity. -/
def IsScndSecondStageFeasible (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) : Prop :=
  (∀ j : J, ∑ i : I, ∑ m : M, sol.flow (Sum.inl (i, j)) m -
    ∑ k : K, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m = 0) ∧
  (∀ k : K, ∑ j : J, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m -
    ∑ l : L, ∑ m : M, sol.flow (Sum.inr (Sum.inr (k, l))) m = 0) ∧
  (∀ j : J, -(∑ i : I, ∑ m : M, sol.flow (Sum.inl (i, j)) m) +
    ∑ t : T, sol.processed (Sum.inl j) t = 0) ∧
  (∀ k : K, -(∑ j : J, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m) +
    ∑ t : T, sol.processed (Sum.inr k) t = 0) ∧
  (∀ l : L, S.demand l ≤ ∑ k : K, ∑ m : M, sol.flow (Sum.inr (Sum.inr (k, l))) m) ∧
  (∀ i : I, ∑ j : J, ∑ m : M, sol.flow (Sum.inl (i, j)) m ≤ S.supplierCap i) ∧
  (∀ j : J ⊕ K, ∀ t : T,
    sol.processed j t ≤ S.facilityCap j * boolInd (sol.openFacility j t)) ∧
  (∀ a : SupplyChainArc I J K L, ∀ m : M,
    sol.flow a m ≤ S.maxCapacity a m * boolInd (sol.selectMode a m)) ∧
  (∀ a : SupplyChainArc I J K L, ∀ m : M,
    S.minVolume a m * boolInd (sol.selectMode a m) ≤ sol.flow a m) ∧
  (∀ a : SupplyChainArc I J K L, ∀ m : M, 0 ≤ sol.flow a m) ∧
  (∀ j : J ⊕ K, ∀ t : T, 0 ≤ sol.processed j t)

/-- Definitional unfolding of `IsScndSecondStageFeasible`. -/
theorem isScndSecondStageFeasible_def (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    IsScndSecondStageFeasible S sol ↔
      (∀ j : J, ∑ i : I, ∑ m : M, sol.flow (Sum.inl (i, j)) m -
        ∑ k : K, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m = 0) ∧
      (∀ k : K, ∑ j : J, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m -
        ∑ l : L, ∑ m : M, sol.flow (Sum.inr (Sum.inr (k, l))) m = 0) ∧
      (∀ j : J, -(∑ i : I, ∑ m : M, sol.flow (Sum.inl (i, j)) m) +
        ∑ t : T, sol.processed (Sum.inl j) t = 0) ∧
      (∀ k : K, -(∑ j : J, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m) +
        ∑ t : T, sol.processed (Sum.inr k) t = 0) ∧
      (∀ l : L, S.demand l ≤ ∑ k : K, ∑ m : M, sol.flow (Sum.inr (Sum.inr (k, l))) m) ∧
      (∀ i : I, ∑ j : J, ∑ m : M, sol.flow (Sum.inl (i, j)) m ≤ S.supplierCap i) ∧
      (∀ j : J ⊕ K, ∀ t : T,
        sol.processed j t ≤ S.facilityCap j * boolInd (sol.openFacility j t)) ∧
      (∀ a : SupplyChainArc I J K L, ∀ m : M,
        sol.flow a m ≤ S.maxCapacity a m * boolInd (sol.selectMode a m)) ∧
      (∀ a : SupplyChainArc I J K L, ∀ m : M,
        S.minVolume a m * boolInd (sol.selectMode a m) ≤ sol.flow a m) ∧
      (∀ a : SupplyChainArc I J K L, ∀ m : M, 0 ≤ sol.flow a m) ∧
      (∀ j : J ⊕ K, ∀ t : T, 0 ≤ sol.processed j t) :=
  (Iff.rfl : IsScndSecondStageFeasible S sol ↔ _)

/-- Simplification characterization of `IsScndSecondStageFeasible`. -/
@[simp, grind =]
theorem isScndSecondStageFeasible_iff (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    IsScndSecondStageFeasible S sol ↔
      (∀ j : J, ∑ i : I, ∑ m : M, sol.flow (Sum.inl (i, j)) m -
        ∑ k : K, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m = 0) ∧
      (∀ k : K, ∑ j : J, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m -
        ∑ l : L, ∑ m : M, sol.flow (Sum.inr (Sum.inr (k, l))) m = 0) ∧
      (∀ j : J, -(∑ i : I, ∑ m : M, sol.flow (Sum.inl (i, j)) m) +
        ∑ t : T, sol.processed (Sum.inl j) t = 0) ∧
      (∀ k : K, -(∑ j : J, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m) +
        ∑ t : T, sol.processed (Sum.inr k) t = 0) ∧
      (∀ l : L, S.demand l ≤ ∑ k : K, ∑ m : M, sol.flow (Sum.inr (Sum.inr (k, l))) m) ∧
      (∀ i : I, ∑ j : J, ∑ m : M, sol.flow (Sum.inl (i, j)) m ≤ S.supplierCap i) ∧
      (∀ j : J ⊕ K, ∀ t : T,
        sol.processed j t ≤ S.facilityCap j * boolInd (sol.openFacility j t)) ∧
      (∀ a : SupplyChainArc I J K L, ∀ m : M,
        sol.flow a m ≤ S.maxCapacity a m * boolInd (sol.selectMode a m)) ∧
      (∀ a : SupplyChainArc I J K L, ∀ m : M,
        S.minVolume a m * boolInd (sol.selectMode a m) ≤ sol.flow a m) ∧
      (∀ a : SupplyChainArc I J K L, ∀ m : M, 0 ≤ sol.flow a m) ∧
      (∀ j : J ⊕ K, ∀ t : T, 0 ≤ sol.processed j t) :=
  (Iff.rfl : IsScndSecondStageFeasible S sol ↔ _)

section SecondStageProjections

variable {S : SupplyChainInstance I J K L M T} {sol : SupplyChainSchedule I J K L M T}

/-- Plant flow conservation from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.plantFlowBalance
    (h : IsScndSecondStageFeasible S sol) (j : J) :
    ∑ i : I, ∑ m : M, sol.flow (Sum.inl (i, j)) m -
      ∑ k : K, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m = 0 := h.1 j

/-- DC flow conservation from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.dcFlowBalance
    (h : IsScndSecondStageFeasible S sol) (k : K) :
    ∑ j : J, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m -
      ∑ l : L, ∑ m : M, sol.flow (Sum.inr (Sum.inr (k, l))) m = 0 := h.2.1 k

/-- Plant processing balance from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.plantProcBalance
    (h : IsScndSecondStageFeasible S sol) (j : J) :
    -(∑ i : I, ∑ m : M, sol.flow (Sum.inl (i, j)) m) +
      ∑ t : T, sol.processed (Sum.inl j) t = 0 := h.2.2.1 j

/-- DC processing balance from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.dcProcBalance
    (h : IsScndSecondStageFeasible S sol) (k : K) :
    -(∑ j : J, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m) +
      ∑ t : T, sol.processed (Sum.inr k) t = 0 := h.2.2.2.1 k

/-- Customer demand satisfaction from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.demand_le
    (h : IsScndSecondStageFeasible S sol) (l : L) :
    S.demand l ≤ ∑ k : K, ∑ m : M, sol.flow (Sum.inr (Sum.inr (k, l))) m := h.2.2.2.2.1 l

/-- Supplier capacity bound from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.supplierCap_le
    (h : IsScndSecondStageFeasible S sol) (i : I) :
    ∑ j : J, ∑ m : M, sol.flow (Sum.inl (i, j)) m ≤ S.supplierCap i := h.2.2.2.2.2.1 i

/-- Facility processing capacity bound from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.facilityCap_le
    (h : IsScndSecondStageFeasible S sol) (j : J ⊕ K) (t : T) :
    sol.processed j t ≤ S.facilityCap j * boolInd (sol.openFacility j t) := h.2.2.2.2.2.2.1 j t

/-- Arc transport upper capacity bound from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.arcUpperCap_le
    (h : IsScndSecondStageFeasible S sol) (a : SupplyChainArc I J K L) (m : M) :
    sol.flow a m ≤ S.maxCapacity a m * boolInd (sol.selectMode a m) := h.2.2.2.2.2.2.2.1 a m

/-- Arc transport minimum volume threshold from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.arcLowerThreshold_le
    (h : IsScndSecondStageFeasible S sol) (a : SupplyChainArc I J K L) (m : M) :
    S.minVolume a m * boolInd (sol.selectMode a m) ≤ sol.flow a m := h.2.2.2.2.2.2.2.2.1 a m

/-- Arc flow nonnegativity from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.flow_nonneg
    (h : IsScndSecondStageFeasible S sol) (a : SupplyChainArc I J K L) (m : M) :
    0 ≤ sol.flow a m := h.2.2.2.2.2.2.2.2.2.1 a m

/-- Facility processed quantity nonnegativity from second-stage feasibility. -/
theorem IsScndSecondStageFeasible.processed_nonneg
    (h : IsScndSecondStageFeasible S sol) (j : J ⊕ K) (t : T) :
    0 ≤ sol.processed j t := h.2.2.2.2.2.2.2.2.2.2 j t

end SecondStageProjections

/-- Combined first- and second-stage feasibility of an SCND schedule. -/
def IsScndFeasible (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) : Prop :=
  IsScndFirstStageFeasible S sol ∧ IsScndSecondStageFeasible S sol

/-- Definitional unfolding of `IsScndFeasible`. -/
theorem isScndFeasible_def (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    IsScndFeasible S sol ↔
      IsScndFirstStageFeasible S sol ∧ IsScndSecondStageFeasible S sol :=
  (Iff.rfl : IsScndFeasible S sol ↔ _)

/-- Simplification characterization of `IsScndFeasible`. -/
@[simp, grind =]
theorem isScndFeasible_iff (S : SupplyChainInstance I J K L M T)
    (sol : SupplyChainSchedule I J K L M T) :
    IsScndFeasible S sol ↔
      IsScndFirstStageFeasible S sol ∧ IsScndSecondStageFeasible S sol :=
  (Iff.rfl : IsScndFeasible S sol ↔ _)

/-- Extracts first-stage feasibility from `IsScndFeasible`. -/
theorem IsScndFeasible.firstStage {S : SupplyChainInstance I J K L M T}
    {sol : SupplyChainSchedule I J K L M T} (h : IsScndFeasible S sol) :
    IsScndFirstStageFeasible S sol := h.1

/-- Extracts second-stage feasibility from `IsScndFeasible`. -/
theorem IsScndFeasible.secondStage {S : SupplyChainInstance I J K L M T}
    {sol : SupplyChainSchedule I J K L M T} (h : IsScndFeasible S sol) :
    IsScndSecondStageFeasible S sol := h.2

end SecondStageFeasibility

/-! ### Exact and literal SCND dual subproblem formulations -/

/-- Exact LP dual variables for the weighted second-stage SCND linear program. -/
@[ext]
structure ScndDualVar (I J K L M T : Type*) where
  /-- Free dual variable $\alpha_{1j}$ for plant flow conservation at $j \in J$. -/
  plantFlowDual : J → ℝ
  /-- Free dual variable $\alpha_{2k}$ for DC flow conservation at $k \in K$. -/
  dcFlowDual : K → ℝ
  /-- Free dual variable $\alpha_{3j}$ for plant processing balance at $j \in J$. -/
  plantProcDual : J → ℝ
  /-- Free dual variable $\alpha_{4k}$ for DC processing balance at $k \in K$. -/
  dcProcDual : K → ℝ
  /-- Nonnegative dual variable $\alpha_{5l} \ge 0$ for customer demand at $l \in L$. -/
  demandDual : L → ℝ
  /-- Nonnegative dual variable $\alpha_{6i} \ge 0$ for supplier capacity at $i \in I$. -/
  supplierCapDual : I → ℝ
  /-- Nonnegative dual variable $\alpha_{7j}^t \ge 0$ for facility capacity at $j \in J \cup K$. -/
  facilityCapDual : J ⊕ K → T → ℝ
  /-- Nonnegative dual variable $\beta_a^m \ge 0$ for arc upper capacity on $a \in A, m \in M$. -/
  arcUpperDual : SupplyChainArc I J K L → M → ℝ
  /-- Nonnegative dual variable $\gamma_a^m \ge 0$ for arc lower threshold on $a \in A, m \in M$. -/
  arcLowerDual : SupplyChainArc I J K L → M → ℝ

/-- Zero dual variable assignment. -/
def ScndDualVar.zero (I J K L M T : Type*) : ScndDualVar I J K L M T where
  plantFlowDual := fun _ ↦ 0
  dcFlowDual := fun _ ↦ 0
  plantProcDual := fun _ ↦ 0
  dcProcDual := fun _ ↦ 0
  demandDual := fun _ ↦ 0
  supplierCapDual := fun _ ↦ 0
  facilityCapDual := fun _ _ ↦ 0
  arcUpperDual := fun _ _ ↦ 0
  arcLowerDual := fun _ _ ↦ 0

/-- Plant flow dual variable of `ScndDualVar.zero`. -/
@[simp, grind =]
theorem ScndDualVar.zero_plantFlowDual {I J K L M T : Type*} (j : J) :
    (ScndDualVar.zero I J K L M T).plantFlowDual j = 0 := by rfl

/-- DC flow dual variable of `ScndDualVar.zero`. -/
@[simp, grind =]
theorem ScndDualVar.zero_dcFlowDual {I J K L M T : Type*} (k : K) :
    (ScndDualVar.zero I J K L M T).dcFlowDual k = 0 := by rfl

/-- Plant processing dual variable of `ScndDualVar.zero`. -/
@[simp, grind =]
theorem ScndDualVar.zero_plantProcDual {I J K L M T : Type*} (j : J) :
    (ScndDualVar.zero I J K L M T).plantProcDual j = 0 := by rfl

/-- DC processing dual variable of `ScndDualVar.zero`. -/
@[simp, grind =]
theorem ScndDualVar.zero_dcProcDual {I J K L M T : Type*} (k : K) :
    (ScndDualVar.zero I J K L M T).dcProcDual k = 0 := by rfl

/-- Customer demand dual variable of `ScndDualVar.zero`. -/
@[simp, grind =]
theorem ScndDualVar.zero_demandDual {I J K L M T : Type*} (l : L) :
    (ScndDualVar.zero I J K L M T).demandDual l = 0 := by rfl

/-- Supplier capacity dual variable of `ScndDualVar.zero`. -/
@[simp, grind =]
theorem ScndDualVar.zero_supplierCapDual {I J K L M T : Type*} (i : I) :
    (ScndDualVar.zero I J K L M T).supplierCapDual i = 0 := by rfl

/-- Facility capacity dual variable of `ScndDualVar.zero`. -/
@[simp, grind =]
theorem ScndDualVar.zero_facilityCapDual {I J K L M T : Type*} (j : J ⊕ K) (t : T) :
    (ScndDualVar.zero I J K L M T).facilityCapDual j t = 0 := by rfl

/-- Arc upper capacity dual variable of `ScndDualVar.zero`. -/
@[simp, grind =]
theorem ScndDualVar.zero_arcUpperDual {I J K L M T : Type*}
    (a : SupplyChainArc I J K L) (m : M) :
    (ScndDualVar.zero I J K L M T).arcUpperDual a m = 0 := by rfl

/-- Arc lower threshold dual variable of `ScndDualVar.zero`. -/
@[simp, grind =]
theorem ScndDualVar.zero_arcLowerDual {I J K L M T : Type*}
    (a : SupplyChainArc I J K L) (m : M) :
    (ScndDualVar.zero I J K L M T).arcLowerDual a m = 0 := by rfl

/-- Literal dual variables as printed in Appendix A of `arXiv:2610.04070`, preserving the
printed symbol indexing ($\alpha_1, \dots, \alpha_{11}$, including the separate arc and DC
appearances of $\alpha_8$). -/
@[ext]
structure LiteralScndDualVar (I J K L M T : Type*) where
  /-- Free dual variable $\alpha_{1j}$ ($j \in J$). -/
  alpha1 : J → ℝ
  /-- Free dual variable $\alpha_{2k}$ ($k \in K$). -/
  alpha2 : K → ℝ
  /-- Free dual variable $\alpha_{3j}$ ($j \in J$). -/
  alpha3 : J → ℝ
  /-- Free dual variable $\alpha_{4k}$ ($k \in K$). -/
  alpha4 : K → ℝ
  /-- Nonnegative dual variable $\alpha_{5l}$ ($l \in L$). -/
  alpha5 : L → ℝ
  /-- Nonnegative dual variable $\alpha_{6i}$ ($i \in I$). -/
  alpha6 : I → ℝ
  /-- Facility capacity dual variable $\alpha_{7j}^t$ ($j \in J \cup K, t \in T$). -/
  alpha7 : J ⊕ K → T → ℝ
  /-- Arc-bound dual variable $\alpha_{8ij}^m$ ($a \in A, m \in M$) appearing in the printed
  objective function. -/
  alpha8Arc : SupplyChainArc I J K L → M → ℝ
  /-- Nonnegative DC capacity dual variable $\alpha_{8k}^t$ ($k \in K, t \in T$) appearing in the
  printed DC processing constraint. -/
  alpha8DC : K → T → ℝ
  /-- Nonnegative dual variable $\alpha_{9ij}^m$ ($i \in I, j \in J, m \in M$). -/
  alpha9 : I → J → M → ℝ
  /-- Nonnegative dual variable $\alpha_{10jk}^m$ ($j \in J, k \in K, m \in M$). -/
  alpha10 : J → K → M → ℝ
  /-- Nonnegative dual variable $\alpha_{11kl}^m$ ($k \in K, l \in L, m \in M$). -/
  alpha11 : K → L → M → ℝ

section DualFeasibility

variable {I J K L M T : Type*}

/-- Exact LP dual feasibility for the weighted second-stage SCND subproblem at weight `w`. -/
def IsScndDualFeasible (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (dual : ScndDualVar I J K L M T) : Prop :=
  (∀ i : I, ∀ j : J, ∀ m : M,
    dual.plantFlowDual j - dual.plantProcDual j - dual.supplierCapDual i -
      dual.arcUpperDual (Sum.inl (i, j)) m + dual.arcLowerDual (Sum.inl (i, j)) m ≤
      w * (S.supplierProcCost i + S.varTransportCost (Sum.inl (i, j)) m) +
        (1 - w) * (S.supplierEmission i + S.transportEmission (Sum.inl (i, j)) m)) ∧
  (∀ j : J, ∀ k : K, ∀ m : M,
    -dual.plantFlowDual j + dual.dcFlowDual k - dual.dcProcDual k -
      dual.arcUpperDual (Sum.inr (Sum.inl (j, k))) m +
      dual.arcLowerDual (Sum.inr (Sum.inl (j, k))) m ≤
      w * S.varTransportCost (Sum.inr (Sum.inl (j, k))) m +
        (1 - w) * S.transportEmission (Sum.inr (Sum.inl (j, k))) m) ∧
  (∀ k : K, ∀ l : L, ∀ m : M,
    -dual.dcFlowDual k + dual.demandDual l -
      dual.arcUpperDual (Sum.inr (Sum.inr (k, l))) m +
      dual.arcLowerDual (Sum.inr (Sum.inr (k, l))) m ≤
      w * S.varTransportCost (Sum.inr (Sum.inr (k, l))) m +
        (1 - w) * S.transportEmission (Sum.inr (Sum.inr (k, l))) m) ∧
  (∀ j : J, ∀ t : T, dual.plantProcDual j - dual.facilityCapDual (Sum.inl j) t ≤
    w * S.facilityProcCost (Sum.inl j) t + (1 - w) * S.facilityEmission (Sum.inl j) t) ∧
  (∀ k : K, ∀ t : T, dual.dcProcDual k - dual.facilityCapDual (Sum.inr k) t ≤
    w * S.facilityProcCost (Sum.inr k) t + (1 - w) * S.facilityEmission (Sum.inr k) t) ∧
  (∀ l : L, 0 ≤ dual.demandDual l) ∧ (∀ i : I, 0 ≤ dual.supplierCapDual i) ∧
  (∀ j : J ⊕ K, ∀ t : T, 0 ≤ dual.facilityCapDual j t) ∧
  (∀ a : SupplyChainArc I J K L, ∀ m : M, 0 ≤ dual.arcUpperDual a m) ∧
  (∀ a : SupplyChainArc I J K L, ∀ m : M, 0 ≤ dual.arcLowerDual a m)

/-- Definitional unfolding of `IsScndDualFeasible`. -/
theorem isScndDualFeasible_def (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (dual : ScndDualVar I J K L M T) :
    IsScndDualFeasible S w dual ↔
      (∀ i : I, ∀ j : J, ∀ m : M,
        dual.plantFlowDual j - dual.plantProcDual j - dual.supplierCapDual i -
          dual.arcUpperDual (Sum.inl (i, j)) m + dual.arcLowerDual (Sum.inl (i, j)) m ≤
          w * (S.supplierProcCost i + S.varTransportCost (Sum.inl (i, j)) m) +
            (1 - w) * (S.supplierEmission i + S.transportEmission (Sum.inl (i, j)) m)) ∧
      (∀ j : J, ∀ k : K, ∀ m : M,
        -dual.plantFlowDual j + dual.dcFlowDual k - dual.dcProcDual k -
          dual.arcUpperDual (Sum.inr (Sum.inl (j, k))) m +
          dual.arcLowerDual (Sum.inr (Sum.inl (j, k))) m ≤
          w * S.varTransportCost (Sum.inr (Sum.inl (j, k))) m +
            (1 - w) * S.transportEmission (Sum.inr (Sum.inl (j, k))) m) ∧
      (∀ k : K, ∀ l : L, ∀ m : M,
        -dual.dcFlowDual k + dual.demandDual l -
          dual.arcUpperDual (Sum.inr (Sum.inr (k, l))) m +
          dual.arcLowerDual (Sum.inr (Sum.inr (k, l))) m ≤
          w * S.varTransportCost (Sum.inr (Sum.inr (k, l))) m +
            (1 - w) * S.transportEmission (Sum.inr (Sum.inr (k, l))) m) ∧
      (∀ j : J, ∀ t : T, dual.plantProcDual j - dual.facilityCapDual (Sum.inl j) t ≤
        w * S.facilityProcCost (Sum.inl j) t + (1 - w) * S.facilityEmission (Sum.inl j) t) ∧
      (∀ k : K, ∀ t : T, dual.dcProcDual k - dual.facilityCapDual (Sum.inr k) t ≤
        w * S.facilityProcCost (Sum.inr k) t + (1 - w) * S.facilityEmission (Sum.inr k) t) ∧
      (∀ l : L, 0 ≤ dual.demandDual l) ∧ (∀ i : I, 0 ≤ dual.supplierCapDual i) ∧
      (∀ j : J ⊕ K, ∀ t : T, 0 ≤ dual.facilityCapDual j t) ∧
      (∀ a : SupplyChainArc I J K L, ∀ m : M, 0 ≤ dual.arcUpperDual a m) ∧
      (∀ a : SupplyChainArc I J K L, ∀ m : M, 0 ≤ dual.arcLowerDual a m) :=
  (Iff.rfl : IsScndDualFeasible S w dual ↔ _)

/-- Simplification characterization of `IsScndDualFeasible`. -/
@[simp, grind =]
theorem isScndDualFeasible_iff (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (dual : ScndDualVar I J K L M T) :
    IsScndDualFeasible S w dual ↔
      (∀ i : I, ∀ j : J, ∀ m : M,
        dual.plantFlowDual j - dual.plantProcDual j - dual.supplierCapDual i -
          dual.arcUpperDual (Sum.inl (i, j)) m + dual.arcLowerDual (Sum.inl (i, j)) m ≤
          w * (S.supplierProcCost i + S.varTransportCost (Sum.inl (i, j)) m) +
            (1 - w) * (S.supplierEmission i + S.transportEmission (Sum.inl (i, j)) m)) ∧
      (∀ j : J, ∀ k : K, ∀ m : M,
        -dual.plantFlowDual j + dual.dcFlowDual k - dual.dcProcDual k -
          dual.arcUpperDual (Sum.inr (Sum.inl (j, k))) m +
          dual.arcLowerDual (Sum.inr (Sum.inl (j, k))) m ≤
          w * S.varTransportCost (Sum.inr (Sum.inl (j, k))) m +
            (1 - w) * S.transportEmission (Sum.inr (Sum.inl (j, k))) m) ∧
      (∀ k : K, ∀ l : L, ∀ m : M,
        -dual.dcFlowDual k + dual.demandDual l -
          dual.arcUpperDual (Sum.inr (Sum.inr (k, l))) m +
          dual.arcLowerDual (Sum.inr (Sum.inr (k, l))) m ≤
          w * S.varTransportCost (Sum.inr (Sum.inr (k, l))) m +
            (1 - w) * S.transportEmission (Sum.inr (Sum.inr (k, l))) m) ∧
      (∀ j : J, ∀ t : T, dual.plantProcDual j - dual.facilityCapDual (Sum.inl j) t ≤
        w * S.facilityProcCost (Sum.inl j) t + (1 - w) * S.facilityEmission (Sum.inl j) t) ∧
      (∀ k : K, ∀ t : T, dual.dcProcDual k - dual.facilityCapDual (Sum.inr k) t ≤
        w * S.facilityProcCost (Sum.inr k) t + (1 - w) * S.facilityEmission (Sum.inr k) t) ∧
      (∀ l : L, 0 ≤ dual.demandDual l) ∧ (∀ i : I, 0 ≤ dual.supplierCapDual i) ∧
      (∀ j : J ⊕ K, ∀ t : T, 0 ≤ dual.facilityCapDual j t) ∧
      (∀ a : SupplyChainArc I J K L, ∀ m : M, 0 ≤ dual.arcUpperDual a m) ∧
      (∀ a : SupplyChainArc I J K L, ∀ m : M, 0 ≤ dual.arcLowerDual a m) :=
  (Iff.rfl : IsScndDualFeasible S w dual ↔ _)

section ExactDualProjections

variable {S : SupplyChainInstance I J K L M T} {w : ℝ} {dual : ScndDualVar I J K L M T}

/-- Supplier-to-plant arc dual constraint from `IsScndDualFeasible`. -/
theorem IsScndDualFeasible.arcIJ_le (h : IsScndDualFeasible S w dual) (i : I) (j : J) (m : M) :
    dual.plantFlowDual j - dual.plantProcDual j - dual.supplierCapDual i -
      dual.arcUpperDual (Sum.inl (i, j)) m + dual.arcLowerDual (Sum.inl (i, j)) m ≤
      w * (S.supplierProcCost i + S.varTransportCost (Sum.inl (i, j)) m) +
        (1 - w) * (S.supplierEmission i + S.transportEmission (Sum.inl (i, j)) m) := h.1 i j m

/-- Plant-to-DC arc dual constraint from `IsScndDualFeasible`. -/
theorem IsScndDualFeasible.arcJK_le (h : IsScndDualFeasible S w dual) (j : J) (k : K) (m : M) :
    -dual.plantFlowDual j + dual.dcFlowDual k - dual.dcProcDual k -
      dual.arcUpperDual (Sum.inr (Sum.inl (j, k))) m +
      dual.arcLowerDual (Sum.inr (Sum.inl (j, k))) m ≤
      w * S.varTransportCost (Sum.inr (Sum.inl (j, k))) m +
        (1 - w) * S.transportEmission (Sum.inr (Sum.inl (j, k))) m := h.2.1 j k m

/-- DC-to-customer arc dual constraint from `IsScndDualFeasible`. -/
theorem IsScndDualFeasible.arcKL_le (h : IsScndDualFeasible S w dual) (k : K) (l : L) (m : M) :
    -dual.dcFlowDual k + dual.demandDual l -
      dual.arcUpperDual (Sum.inr (Sum.inr (k, l))) m +
      dual.arcLowerDual (Sum.inr (Sum.inr (k, l))) m ≤
      w * S.varTransportCost (Sum.inr (Sum.inr (k, l))) m +
        (1 - w) * S.transportEmission (Sum.inr (Sum.inr (k, l))) m := h.2.2.1 k l m

/-- Plant processing dual constraint from `IsScndDualFeasible`. -/
theorem IsScndDualFeasible.plantProc_le (h : IsScndDualFeasible S w dual) (j : J) (t : T) :
    dual.plantProcDual j - dual.facilityCapDual (Sum.inl j) t ≤
      w * S.facilityProcCost (Sum.inl j) t +
        (1 - w) * S.facilityEmission (Sum.inl j) t := h.2.2.2.1 j t

/-- DC processing dual constraint from `IsScndDualFeasible`. -/
theorem IsScndDualFeasible.dcProc_le (h : IsScndDualFeasible S w dual) (k : K) (t : T) :
    dual.dcProcDual k - dual.facilityCapDual (Sum.inr k) t ≤
      w * S.facilityProcCost (Sum.inr k) t +
        (1 - w) * S.facilityEmission (Sum.inr k) t := h.2.2.2.2.1 k t

/-- Nonnegativity of customer demand dual variables from `IsScndDualFeasible`. -/
theorem IsScndDualFeasible.demandDual_nonneg (h : IsScndDualFeasible S w dual) (l : L) :
    0 ≤ dual.demandDual l := h.2.2.2.2.2.1 l

/-- Nonnegativity of supplier capacity dual variables from `IsScndDualFeasible`. -/
theorem IsScndDualFeasible.supplierCapDual_nonneg (h : IsScndDualFeasible S w dual) (i : I) :
    0 ≤ dual.supplierCapDual i := h.2.2.2.2.2.2.1 i

/-- Nonnegativity of facility capacity dual variables from `IsScndDualFeasible`. -/
theorem IsScndDualFeasible.facilityCapDual_nonneg (h : IsScndDualFeasible S w dual)
    (j : J ⊕ K) (t : T) :
    0 ≤ dual.facilityCapDual j t := h.2.2.2.2.2.2.2.1 j t

/-- Nonnegativity of arc upper capacity dual variables from `IsScndDualFeasible`. -/
theorem IsScndDualFeasible.arcUpperDual_nonneg (h : IsScndDualFeasible S w dual)
    (a : SupplyChainArc I J K L) (m : M) :
    0 ≤ dual.arcUpperDual a m := h.2.2.2.2.2.2.2.2.1 a m

/-- Nonnegativity of arc lower threshold dual variables from `IsScndDualFeasible`. -/
theorem IsScndDualFeasible.arcLowerDual_nonneg (h : IsScndDualFeasible S w dual)
    (a : SupplyChainArc I J K L) (m : M) :
    0 ≤ dual.arcLowerDual a m := h.2.2.2.2.2.2.2.2.2 a m

end ExactDualProjections

/-- `ScndDualVar.zero` is dual feasible whenever instance parameters are nonnegative and
`0 ≤ w ≤ 1`. -/
theorem isScndDualFeasible_zero {S : SupplyChainInstance I J K L M T} (hS : S.IsNonneg)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    IsScndDualFeasible S w (ScndDualVar.zero I J K L M T) := by
  have hw' : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  refine ⟨fun i j m ↦ ?_, fun j k m ↦ ?_, fun k l m ↦ ?_, fun j t ↦ ?_, fun k t ↦ ?_,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  · simpa using add_nonneg
      (mul_nonneg hw0 (add_nonneg (hS.supplierProcCost_nonneg i) (hS.varTransportCost_nonneg _ m)))
      (mul_nonneg hw' (add_nonneg (hS.supplierEmission_nonneg i) (hS.transportEmission_nonneg _ m)))
  · simpa using add_nonneg
      (mul_nonneg hw0 (hS.varTransportCost_nonneg _ m))
      (mul_nonneg hw' (hS.transportEmission_nonneg _ m))
  · simpa using add_nonneg
      (mul_nonneg hw0 (hS.varTransportCost_nonneg _ m))
      (mul_nonneg hw' (hS.transportEmission_nonneg _ m))
  · simpa using add_nonneg
      (mul_nonneg hw0 (hS.facilityProcCost_nonneg (Sum.inl j) t))
      (mul_nonneg hw' (hS.facilityEmission_nonneg (Sum.inl j) t))
  · simpa using add_nonneg
      (mul_nonneg hw0 (hS.facilityProcCost_nonneg (Sum.inr k) t))
      (mul_nonneg hw' (hS.facilityEmission_nonneg (Sum.inr k) t))

/-- Literal dual constraints as printed in Appendix A of `arXiv:2610.04070` at weight `w`. -/
def IsLiteralScndDualFeasible (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (dual : LiteralScndDualVar I J K L M T) : Prop :=
  (∀ i : I, ∀ j : J, ∀ m : M,
    dual.alpha1 j - dual.alpha3 j - dual.alpha6 i + dual.alpha9 i j m ≤
      w * (S.supplierProcCost i + S.varTransportCost (Sum.inl (i, j)) m) +
        (1 - w) * (S.supplierEmission i + S.transportEmission (Sum.inl (i, j)) m)) ∧
  (∀ j : J, ∀ k : K, ∀ m : M,
    -dual.alpha1 j + dual.alpha2 k - dual.alpha4 k + dual.alpha10 j k m ≤
      w * S.varTransportCost (Sum.inr (Sum.inl (j, k))) m +
        (1 - w) * S.transportEmission (Sum.inr (Sum.inl (j, k))) m) ∧
  (∀ k : K, ∀ l : L, ∀ m : M,
    -dual.alpha2 k + dual.alpha5 l - dual.alpha11 k l m ≤
      S.varTransportCost (Sum.inr (Sum.inr (k, l))) m +
        w * S.transportEmission (Sum.inr (Sum.inr (k, l))) m) ∧
  (∀ j : J, ∀ t : T, dual.alpha3 j - dual.alpha7 (Sum.inl j) t ≤
    w * S.facilityProcCost (Sum.inl j) t + (1 - w) * S.facilityEmission (Sum.inl j) t) ∧
  (∀ k : K, ∀ t : T, dual.alpha4 k - dual.alpha8DC k t ≤
    w * S.facilityProcCost (Sum.inr k) t + (1 - w) * S.facilityEmission (Sum.inr k) t) ∧
  (∀ l : L, 0 ≤ dual.alpha5 l) ∧ (∀ i : I, 0 ≤ dual.alpha6 i) ∧
  (∀ j : J, ∀ t : T, 0 ≤ dual.alpha7 (Sum.inl j) t) ∧
  (∀ k : K, ∀ t : T, 0 ≤ dual.alpha8DC k t) ∧
  (∀ i : I, ∀ j : J, ∀ m : M, 0 ≤ dual.alpha9 i j m) ∧
  (∀ j : J, ∀ k : K, ∀ m : M, 0 ≤ dual.alpha10 j k m) ∧
  (∀ k : K, ∀ l : L, ∀ m : M, 0 ≤ dual.alpha11 k l m)

/-- Definitional unfolding of `IsLiteralScndDualFeasible`. -/
theorem isLiteralScndDualFeasible_def (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (dual : LiteralScndDualVar I J K L M T) :
    IsLiteralScndDualFeasible S w dual ↔
      (∀ i : I, ∀ j : J, ∀ m : M,
        dual.alpha1 j - dual.alpha3 j - dual.alpha6 i + dual.alpha9 i j m ≤
          w * (S.supplierProcCost i + S.varTransportCost (Sum.inl (i, j)) m) +
            (1 - w) * (S.supplierEmission i + S.transportEmission (Sum.inl (i, j)) m)) ∧
      (∀ j : J, ∀ k : K, ∀ m : M,
        -dual.alpha1 j + dual.alpha2 k - dual.alpha4 k + dual.alpha10 j k m ≤
          w * S.varTransportCost (Sum.inr (Sum.inl (j, k))) m +
            (1 - w) * S.transportEmission (Sum.inr (Sum.inl (j, k))) m) ∧
      (∀ k : K, ∀ l : L, ∀ m : M,
        -dual.alpha2 k + dual.alpha5 l - dual.alpha11 k l m ≤
          S.varTransportCost (Sum.inr (Sum.inr (k, l))) m +
            w * S.transportEmission (Sum.inr (Sum.inr (k, l))) m) ∧
      (∀ j : J, ∀ t : T, dual.alpha3 j - dual.alpha7 (Sum.inl j) t ≤
        w * S.facilityProcCost (Sum.inl j) t + (1 - w) * S.facilityEmission (Sum.inl j) t) ∧
      (∀ k : K, ∀ t : T, dual.alpha4 k - dual.alpha8DC k t ≤
        w * S.facilityProcCost (Sum.inr k) t + (1 - w) * S.facilityEmission (Sum.inr k) t) ∧
      (∀ l : L, 0 ≤ dual.alpha5 l) ∧ (∀ i : I, 0 ≤ dual.alpha6 i) ∧
      (∀ j : J, ∀ t : T, 0 ≤ dual.alpha7 (Sum.inl j) t) ∧
      (∀ k : K, ∀ t : T, 0 ≤ dual.alpha8DC k t) ∧
      (∀ i : I, ∀ j : J, ∀ m : M, 0 ≤ dual.alpha9 i j m) ∧
      (∀ j : J, ∀ k : K, ∀ m : M, 0 ≤ dual.alpha10 j k m) ∧
      (∀ k : K, ∀ l : L, ∀ m : M, 0 ≤ dual.alpha11 k l m) :=
  (Iff.rfl : IsLiteralScndDualFeasible S w dual ↔ _)

/-- Simplification characterization of `IsLiteralScndDualFeasible`. -/
@[simp, grind =]
theorem isLiteralScndDualFeasible_iff (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (dual : LiteralScndDualVar I J K L M T) :
    IsLiteralScndDualFeasible S w dual ↔
      (∀ i : I, ∀ j : J, ∀ m : M,
        dual.alpha1 j - dual.alpha3 j - dual.alpha6 i + dual.alpha9 i j m ≤
          w * (S.supplierProcCost i + S.varTransportCost (Sum.inl (i, j)) m) +
            (1 - w) * (S.supplierEmission i + S.transportEmission (Sum.inl (i, j)) m)) ∧
      (∀ j : J, ∀ k : K, ∀ m : M,
        -dual.alpha1 j + dual.alpha2 k - dual.alpha4 k + dual.alpha10 j k m ≤
          w * S.varTransportCost (Sum.inr (Sum.inl (j, k))) m +
            (1 - w) * S.transportEmission (Sum.inr (Sum.inl (j, k))) m) ∧
      (∀ k : K, ∀ l : L, ∀ m : M,
        -dual.alpha2 k + dual.alpha5 l - dual.alpha11 k l m ≤
          S.varTransportCost (Sum.inr (Sum.inr (k, l))) m +
            w * S.transportEmission (Sum.inr (Sum.inr (k, l))) m) ∧
      (∀ j : J, ∀ t : T, dual.alpha3 j - dual.alpha7 (Sum.inl j) t ≤
        w * S.facilityProcCost (Sum.inl j) t + (1 - w) * S.facilityEmission (Sum.inl j) t) ∧
      (∀ k : K, ∀ t : T, dual.alpha4 k - dual.alpha8DC k t ≤
        w * S.facilityProcCost (Sum.inr k) t + (1 - w) * S.facilityEmission (Sum.inr k) t) ∧
      (∀ l : L, 0 ≤ dual.alpha5 l) ∧ (∀ i : I, 0 ≤ dual.alpha6 i) ∧
      (∀ j : J, ∀ t : T, 0 ≤ dual.alpha7 (Sum.inl j) t) ∧
      (∀ k : K, ∀ t : T, 0 ≤ dual.alpha8DC k t) ∧
      (∀ i : I, ∀ j : J, ∀ m : M, 0 ≤ dual.alpha9 i j m) ∧
      (∀ j : J, ∀ k : K, ∀ m : M, 0 ≤ dual.alpha10 j k m) ∧
      (∀ k : K, ∀ l : L, ∀ m : M, 0 ≤ dual.alpha11 k l m) :=
  (Iff.rfl : IsLiteralScndDualFeasible S w dual ↔ _)

end DualFeasibility

section DualObjectives

variable {I J K L M T : Type*}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype T]

/-- Exact LP dual objective of the weighted second-stage SCND subproblem for fixed first-stage
binary decisions `openFacility` and `selectMode`. -/
def scndDualObj (S : SupplyChainInstance I J K L M T)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool)
    (dual : ScndDualVar I J K L M T) : ℝ :=
  ∑ l : L, S.demand l * dual.demandDual l -
    ∑ i : I, S.supplierCap i * dual.supplierCapDual i -
    ∑ j : J ⊕ K, ∑ t : T,
      S.facilityCap j * boolInd (openFacility j t) * dual.facilityCapDual j t +
    ∑ a : SupplyChainArc I J K L, ∑ m : M,
      boolInd (selectMode a m) *
        (S.minVolume a m * dual.arcLowerDual a m - S.maxCapacity a m * dual.arcUpperDual a m)

/-- Definitional unfolding of `scndDualObj`. -/
theorem scndDualObj_def (S : SupplyChainInstance I J K L M T)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool)
    (dual : ScndDualVar I J K L M T) :
    scndDualObj S openFacility selectMode dual =
      ∑ l : L, S.demand l * dual.demandDual l -
        ∑ i : I, S.supplierCap i * dual.supplierCapDual i -
        ∑ j : J ⊕ K, ∑ t : T,
          S.facilityCap j * boolInd (openFacility j t) * dual.facilityCapDual j t +
        ∑ a : SupplyChainArc I J K L, ∑ m : M,
          boolInd (selectMode a m) *
            (S.minVolume a m * dual.arcLowerDual a m -
              S.maxCapacity a m * dual.arcUpperDual a m) := by rfl

/-- Exact LP dual objective at `ScndDualVar.zero` is zero. -/
@[simp]
theorem scndDualObj_zero (S : SupplyChainInstance I J K L M T)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool) :
    scndDualObj S openFacility selectMode (ScndDualVar.zero I J K L M T) = 0 := by
  simp [scndDualObj_def S openFacility selectMode]

/-- Literal dual objective function as printed in Appendix A of `arXiv:2610.04070`. -/
def literalScndDualObj (S : SupplyChainInstance I J K L M T)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool)
    (dual : LiteralScndDualVar I J K L M T) : ℝ :=
  ∑ l : L, S.demand l * dual.alpha5 l -
    ∑ i : I, S.supplierCap i * dual.alpha6 i -
    ∑ j : J ⊕ K, ∑ t : T, S.facilityCap j * boolInd (openFacility j t) * dual.alpha7 j t +
    ∑ a : SupplyChainArc I J K L, ∑ m : M,
      (S.minVolume a m - S.maxCapacity a m) * boolInd (selectMode a m) * dual.alpha8Arc a m

/-- Definitional unfolding of `literalScndDualObj`. -/
theorem literalScndDualObj_def (S : SupplyChainInstance I J K L M T)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool)
    (dual : LiteralScndDualVar I J K L M T) :
    literalScndDualObj S openFacility selectMode dual =
      ∑ l : L, S.demand l * dual.alpha5 l -
        ∑ i : I, S.supplierCap i * dual.alpha6 i -
        ∑ j : J ⊕ K, ∑ t : T, S.facilityCap j * boolInd (openFacility j t) * dual.alpha7 j t +
        ∑ a : SupplyChainArc I J K L, ∑ m : M,
          (S.minVolume a m - S.maxCapacity a m) * boolInd (selectMode a m) *
            dual.alpha8Arc a m := by rfl

private lemma sum_le_of_le {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    ∑ x, f x ≤ ∑ x, g x :=
  Finset.sum_le_sum fun x _ ↦ h x

private lemma sum_sumType {α β : Type*} [Fintype α] [Fintype β] (f : α ⊕ β → ℝ) :
    (∑ x, f x) = (∑ a, f (Sum.inl a)) + ∑ b, f (Sum.inr b) := by
  rw [← Finset.univ_disjSum_univ, ← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion,
    Finset.sum_map, Finset.sum_map]
  rfl

private lemma sum_prodType {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (∑ p, f p) = ∑ a, ∑ b, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.sum_product]

private lemma mul_sum_univ {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    c * ∑ x, f x = ∑ x, c * f x := by
  induction (Finset.univ : Finset α) using Finset.cons_induction <;> simp [mul_add, *]

/-- Weak LP duality for the weighted second-stage SCND problem: for any second-stage feasible
schedule `sol` and exact dual feasible assignment `dual`, the exact dual objective is bounded
above by the weighted second-stage cost. -/
theorem scndDualObj_le_weighted_secondStageCost
    {S : SupplyChainInstance I J K L M T} {w : ℝ}
    {sol : SupplyChainSchedule I J K L M T} {dual : ScndDualVar I J K L M T}
    (hPrimal : IsScndSecondStageFeasible S sol)
    (hDual : IsScndDualFeasible S w dual) :
    scndDualObj S sol.openFacility sol.selectMode dual ≤
      w * scndSecondStageCost S sol + (1 - w) * scndEmissionObj S sol := by
  have h1 := sum_le_of_le fun i : I ↦ sum_le_of_le fun j : J ↦ sum_le_of_le fun m : M ↦
    mul_le_mul_of_nonneg_right (hDual.arcIJ_le i j m) (hPrimal.flow_nonneg (Sum.inl (i, j)) m)
  have h2 := sum_le_of_le fun j : J ↦ sum_le_of_le fun k : K ↦ sum_le_of_le fun m : M ↦
    mul_le_mul_of_nonneg_right (hDual.arcJK_le j k m)
      (hPrimal.flow_nonneg (Sum.inr (Sum.inl (j, k))) m)
  have h3 := sum_le_of_le fun k : K ↦ sum_le_of_le fun l : L ↦ sum_le_of_le fun m : M ↦
    mul_le_mul_of_nonneg_right (hDual.arcKL_le k l m)
      (hPrimal.flow_nonneg (Sum.inr (Sum.inr (k, l))) m)
  have h4 := sum_le_of_le fun j : J ↦ sum_le_of_le fun t : T ↦
    mul_le_mul_of_nonneg_right (hDual.plantProc_le j t) (hPrimal.processed_nonneg (Sum.inl j) t)
  have h5 := sum_le_of_le fun k : K ↦ sum_le_of_le fun t : T ↦
    mul_le_mul_of_nonneg_right (hDual.dcProc_le k t) (hPrimal.processed_nonneg (Sum.inr k) t)
  have hDemand := sum_le_of_le fun l : L ↦
    (mul_le_mul_of_nonneg_right (hPrimal.demand_le l)
      (hDual.demandDual_nonneg l)).trans_eq (mul_comm _ _)
  have hSup := sum_le_of_le fun i : I ↦
    (mul_le_mul_of_nonneg_left (hPrimal.supplierCap_le i)
      (hDual.supplierCapDual_nonneg i)).trans_eq (mul_comm _ _)
  have hFac := sum_le_of_le fun j : J ⊕ K ↦ sum_le_of_le fun t : T ↦
    (mul_le_mul_of_nonneg_left (hPrimal.facilityCap_le j t)
      (hDual.facilityCapDual_nonneg j t)).trans_eq (mul_comm _ _)
  have hArc := sum_le_of_le fun a : SupplyChainArc I J K L ↦ sum_le_of_le fun m : M ↦ by
    have hLo := mul_le_mul_of_nonneg_left (hPrimal.arcLowerThreshold_le a m)
      (hDual.arcLowerDual_nonneg a m)
    have hHi := mul_le_mul_of_nonneg_left (hPrimal.arcUpperCap_le a m)
      (hDual.arcUpperDual_nonneg a m)
    calc
      boolInd (sol.selectMode a m) *
          (S.minVolume a m * dual.arcLowerDual a m -
            S.maxCapacity a m * dual.arcUpperDual a m)
        = dual.arcLowerDual a m * (S.minVolume a m * boolInd (sol.selectMode a m)) -
            dual.arcUpperDual a m * (S.maxCapacity a m * boolInd (sol.selectMode a m)) := by ring
      _ ≤ dual.arcLowerDual a m * sol.flow a m - dual.arcUpperDual a m * sol.flow a m :=
          sub_le_sub hLo hHi
  have hBal1 : (∑ j : J, dual.plantFlowDual j *
      (∑ i : I, ∑ m : M, sol.flow (Sum.inl (i, j)) m -
        ∑ k : K, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hPrimal.plantFlowBalance j, mul_zero]
  have hBal2 : (∑ k : K, dual.dcFlowDual k *
      (∑ j : J, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m -
        ∑ l : L, ∑ m : M, sol.flow (Sum.inr (Sum.inr (k, l))) m)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hPrimal.dcFlowBalance k, mul_zero]
  have hBal3 : (∑ j : J, dual.plantProcDual j *
      (-(∑ i : I, ∑ m : M, sol.flow (Sum.inl (i, j)) m) +
        ∑ t : T, sol.processed (Sum.inl j) t)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hPrimal.plantProcBalance j, mul_zero]
  have hBal4 : (∑ k : K, dual.dcProcDual k *
      (-(∑ j : J, ∑ m : M, sol.flow (Sum.inr (Sum.inl (j, k))) m) +
        ∑ t : T, sol.processed (Sum.inr k) t)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hPrimal.dcProcBalance k, mul_zero]
  have hDualBound := add_le_add (sub_le_sub (sub_le_sub hDemand hSup) hFac) hArc
  have hPrimalBound := add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
  rw [scndDualObj_def, scndSecondStageCost_def, scndEmissionObj_def]
  refine hDualBound.trans ?_
  rw [← add_zero (_ - _ - _ + _), ← hBal1, ← add_zero (_ + _), ← hBal2,
    ← add_zero (_ + _), ← hBal3, ← add_zero (_ + _), ← hBal4]
  refine le_trans (le_of_eq ?_) (hPrimalBound.trans (le_of_eq ?_))
  · simp only [sum_sumType, sum_prodType, mul_sub, mul_add, mul_neg, mul_sum_univ,
      sub_mul, add_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    have sIJ1 : (∑ j : J, ∑ i : I, ∑ m : M, dual.plantFlowDual j * sol.flow (Sum.inl (i, j)) m) =
        ∑ i : I, ∑ j : J, ∑ m : M, dual.plantFlowDual j * sol.flow (Sum.inl (i, j)) m :=
      Finset.sum_comm
    have sIJ2 : (∑ j : J, ∑ i : I, ∑ m : M, dual.plantProcDual j * sol.flow (Sum.inl (i, j)) m) =
        ∑ i : I, ∑ j : J, ∑ m : M, dual.plantProcDual j * sol.flow (Sum.inl (i, j)) m :=
      Finset.sum_comm
    have sJK1 : (∑ k : K, ∑ j : J, ∑ m : M,
          dual.dcFlowDual k * sol.flow (Sum.inr (Sum.inl (j, k))) m) =
        ∑ j : J, ∑ k : K, ∑ m : M, dual.dcFlowDual k * sol.flow (Sum.inr (Sum.inl (j, k))) m :=
      Finset.sum_comm
    have sJK2 : (∑ k : K, ∑ j : J, ∑ m : M,
          dual.dcProcDual k * sol.flow (Sum.inr (Sum.inl (j, k))) m) =
        ∑ j : J, ∑ k : K, ∑ m : M, dual.dcProcDual k * sol.flow (Sum.inr (Sum.inl (j, k))) m :=
      Finset.sum_comm
    have sKL : (∑ l : L, ∑ k : K, ∑ m : M,
          dual.demandDual l * sol.flow (Sum.inr (Sum.inr (k, l))) m) =
        ∑ k : K, ∑ l : L, ∑ m : M,
          dual.demandDual l * sol.flow (Sum.inr (Sum.inr (k, l))) m :=
      Finset.sum_comm
    rw [sIJ1, sIJ2, sJK1, sJK2, sKL]
    ring
  · simp only [sum_sumType, sum_prodType, mul_sum_univ, add_mul, mul_add, mul_assoc,
      Finset.sum_add_distrib]
    ring

end DualObjectives

end Papers.arxiv_2610_04070
