module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debojjal Bagchi, Stephen D. Boyles,
   "Spectral analysis of the logit mapping and implications for stochastic user equilibrium
   algorithms", arXiv:2605.21843 (v2), https://arxiv.org/abs/2605.21843v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Network Formulation and Variational Foundations for Logit Stochastic User Equilibrium

Formalizes the static path-based logit stochastic user equilibrium (`SUE`) network model,
operators, feasibility geometry, Method of Successive Averages (`MSA`) iteration, Fisk's convex
objective, reverse Kullback–Leibler (`KL`) drift, and existence and uniqueness of logit SUE in
standard Lean axioms.

## Main declarations

- **Network**: `Papers.arxiv_2605_21843.LogitNetwork`, `maxDemand`, `demand_le_maxDemand`,
  `maxDemand_nonneg` (in `Papers.arxiv_2605_21843.LogitNetwork`).
- **Operators**: `incidenceMatrix`, `linkFlow`, `pathCost`, `odExpSum`, `logitProb`,
  `odPathFlowSum`, `targetFlow`, `logitMap`, `residualMap` (in
  `Papers.arxiv_2605_21843.LogitNetwork`).
- **Feasibility & MSA**: `IsFeasible`, `feasibleSet`, `demandZeroSubspace`,
  `sub_mem_demandZeroSubspace`, `isFeasible_logitMap`, `residualMap_mem_demandZeroSubspace`,
  `linkFlow_nonneg_of_isFeasible`, `convex_feasibleSet`, `isCompact_feasibleSet`,
  `nonempty_feasibleSet`, `continuousOn_pathCost`, `continuous_logitProb`,
  `continuousOn_logitMap`, `continuousOn_residualMap`, `msaStep`, `msaIter`,
  `isFeasible_msaStep`, `isFeasible_msaIter`.
- **Logit SUE & variational theorems**: `IsLogitSUE`, `isLogitSUE_iff_residualMap_eq_zero`,
  `isLogitSUE_pos`, `fiskObjective`, `klDrift`, `continuousOn_fiskObjective`, `klDrift_nonneg`,
  `norm_sq_residualMap_le_klDrift`, `fiskObjective_convex_combination_sub_le`,
  `exists_isLogitSUE`, `eq_of_isLogitSUE`.

## Source correspondence

- `assignment_paper.tex` (`arXiv:2605.21843v2`):
  - `\label{sec:background}`: `LogitNetwork`, `incidenceMatrix`, `linkFlow`, `pathCost`,
    `odExpSum`, `logitProb`, `odPathFlowSum`, `targetFlow`, `logitMap`, `residualMap`,
    `IsFeasible`, `feasibleSet`, `demandZeroSubspace`, `IsLogitSUE`, `fiskObjective`, `klDrift`,
    `exists_isLogitSUE`, `eq_of_isLogitSUE`.
  - `\label{alg:2_msa}`: `msaStep`, `msaIter`, `isFeasible_msaStep`, `isFeasible_msaIter`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_21843

open Filter Set
open scoped Matrix Topology

/-! ### Network structure and OD demand bounds -/

/-- Static traffic assignment network with finite link, origin-destination (`OD`), and path sets,
positive logit dispersion parameter `theta`, and separable link cost functions. -/
@[ext]
structure LogitNetwork (L OD P : Type*) [Fintype L] [DecidableEq L] [Fintype OD] [DecidableEq OD]
    [Fintype P] [DecidableEq P] where
  /-- Origin-destination pair to which each path belongs. -/
  odOfPath : P → OD
  /-- Every origin-destination pair admits at least one path. -/
  odNonempty : ∀ r : OD, ∃ i : P, odOfPath i = r
  /-- Link-path incidence indicator (`true` when path traverses link). -/
  usesLink : L → P → Bool
  /-- Travel demand for each origin-destination pair. -/
  demand : OD → ℝ
  /-- Nonnegativity of origin-destination demands. -/
  demand_nonneg : ∀ r : OD, 0 ≤ demand r
  /-- Logit dispersion parameter. -/
  theta : ℝ
  /-- Positivity of the logit dispersion parameter. -/
  theta_pos : 0 < theta
  /-- Separable link performance (cost) function for each link. -/
  linkCost : L → ℝ → ℝ
  /-- Second-order continuous differentiability of link costs on `[0, ∞)`. -/
  contDiffOn_linkCost : ∀ l : L, ContDiffOn ℝ 2 (linkCost l) (Set.Ici 0)
  /-- Monotone non-decreasing property of link costs on `[0, ∞)`. -/
  monotoneOn_linkCost : ∀ l : L, MonotoneOn (linkCost l) (Set.Ici 0)

namespace LogitNetwork

variable {L OD P : Type*} [Fintype L] [DecidableEq L] [Fintype OD] [DecidableEq OD]
  [Fintype P] [DecidableEq P]

/-- Maximum OD demand across all origin-destination pairs. -/
noncomputable def maxDemand (N : LogitNetwork L OD P) [Nonempty OD] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty N.demand
lemma maxDemand_def (N : LogitNetwork L OD P) [Nonempty OD] :
    N.maxDemand = Finset.univ.sup' Finset.univ_nonempty N.demand := rfl

/-- Every OD demand is bounded above by `N.maxDemand`. -/
lemma demand_le_maxDemand (N : LogitNetwork L OD P) [Nonempty OD] (r : OD) :
    N.demand r ≤ N.maxDemand := Finset.le_sup' N.demand (Finset.mem_univ r)

/-- Maximum OD demand is nonnegative. -/
lemma maxDemand_nonneg (N : LogitNetwork L OD P) [Nonempty OD] : 0 ≤ N.maxDemand := by
  obtain ⟨r⟩ := ‹Nonempty OD›; exact (N.demand_nonneg r).trans (N.demand_le_maxDemand r)

/-! ### Network loading, logit choice, and fixed-point / residual operators -/

/-- Binary link-path incidence matrix `D` with `D l i = 1` when path `i` uses link `l`. -/
def incidenceMatrix (N : LogitNetwork L OD P) : Matrix L P ℝ :=
  Matrix.of fun l i ↦ if N.usesLink l i then 1 else 0
lemma incidenceMatrix_def (N : LogitNetwork L OD P) :
    N.incidenceMatrix = Matrix.of (fun l i ↦ if N.usesLink l i then 1 else 0) := rfl
@[simp, grind =] lemma incidenceMatrix_apply (N : LogitNetwork L OD P) (l : L) (i : P) :
    N.incidenceMatrix l i = if N.usesLink l i then 1 else 0 := rfl

/-- Link flow vector `a = D h` aggregated from path flows `h`. -/
noncomputable def linkFlow (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ L := WithLp.toLp 2 (N.incidenceMatrix *ᵥ h)
lemma linkFlow_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.linkFlow h = WithLp.toLp 2 (N.incidenceMatrix *ᵥ h) := rfl
@[simp, grind =] lemma linkFlow_apply (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (l : L) :
    N.linkFlow h l = ∑ i : P, (if N.usesLink l i then (1 : ℝ) else 0) * h i := rfl

/-- Path cost vector `C(h) = Dᵀ τ(D h)` obtained by summing link costs along each path. -/
noncomputable def pathCost (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ P :=
  WithLp.toLp 2 (N.incidenceMatrixᵀ *ᵥ (fun l : L ↦ N.linkCost l (N.linkFlow h l)))
lemma pathCost_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.pathCost h =
      WithLp.toLp 2 (N.incidenceMatrixᵀ *ᵥ (fun l : L ↦ N.linkCost l (N.linkFlow h l))) := rfl
@[simp, grind =] lemma pathCost_apply (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (i : P) :
    N.pathCost h i =
      ∑ l : L, (if N.usesLink l i then (1 : ℝ) else 0) * N.linkCost l (N.linkFlow h l) := rfl

/-- Logit denominator `∑_{i : od(i) = r} exp(-θ c_i)` for origin-destination pair `r`. -/
noncomputable def odExpSum (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) (r : OD) : ℝ :=
  ∑ i : P with N.odOfPath i = r, Real.exp (-N.theta * c i)
lemma odExpSum_def (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) (r : OD) :
    N.odExpSum c r = ∑ i : P with N.odOfPath i = r, Real.exp (-N.theta * c i) := rfl

/-- The logit denominator `N.odExpSum c r` is strictly positive for every OD pair `r`. -/
lemma odExpSum_pos (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) (r : OD) :
    0 < N.odExpSum c r := by
  obtain ⟨i₀, hi₀⟩ := N.odNonempty r
  exact Finset.sum_pos' (fun i _ ↦ (Real.exp_pos _).le)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩, Real.exp_pos _⟩

/-- Logit path choice probability vector `P(c)` given path cost vector `c`. -/
noncomputable def logitProb (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ P :=
  WithLp.toLp 2 fun i : P ↦ Real.exp (-N.theta * c i) / N.odExpSum c (N.odOfPath i)
lemma logitProb_def (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) :
    N.logitProb c =
      WithLp.toLp 2 fun i : P ↦ Real.exp (-N.theta * c i) / N.odExpSum c (N.odOfPath i) := rfl
@[simp, grind =] lemma logitProb_apply (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) (i : P) :
    N.logitProb c i = Real.exp (-N.theta * c i) / N.odExpSum c (N.odOfPath i) := rfl

/-- Every logit choice probability is strictly positive. -/
lemma logitProb_pos (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) (i : P) :
    0 < N.logitProb c i := div_pos (Real.exp_pos _) (N.odExpSum_pos c (N.odOfPath i))

/-- Every logit choice probability is nonnegative. -/
lemma logitProb_nonneg (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) (i : P) :
    0 ≤ N.logitProb c i := (N.logitProb_pos c i).le

/-- Every logit choice probability is at most `1`. -/
lemma logitProb_le_one (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) (i : P) :
    N.logitProb c i ≤ 1 := by
  rw [logitProb_apply, odExpSum_def]
  exact div_le_one_of_le₀ (Finset.single_le_sum (f := fun j : P ↦ Real.exp (-N.theta * c j))
    (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))
    (N.odExpSum_pos c (N.odOfPath i)).le

/-- Within each OD pair `r`, logit choice probabilities sum to `1`. -/
lemma sum_logitProb_eq_one (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) (r : OD) :
    ∑ i : P with N.odOfPath i = r, N.logitProb c i = 1 := by
  have hcongr : ∑ i : P with N.odOfPath i = r, N.logitProb c i =
      ∑ i : P with N.odOfPath i = r, Real.exp (-N.theta * c i) / N.odExpSum c r :=
    Finset.sum_congr rfl fun i hi ↦ by rw [logitProb_apply, (Finset.mem_filter.mp hi).2]
  rw [hcongr, ← Finset.sum_div, ← odExpSum_def, div_self (N.odExpSum_pos c r).ne']

/-- Total path flow assigned to origin-destination pair `r`. -/
noncomputable def odPathFlowSum (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (r : OD) :
    ℝ := ∑ i : P with N.odOfPath i = r, h i
lemma odPathFlowSum_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (r : OD) :
    N.odPathFlowSum h r = ∑ i : P with N.odOfPath i = r, h i := rfl

/-- Target path flow operator `H(h, p)` distributing OD flow sums according to probabilities `p`. -/
noncomputable def targetFlow (N : LogitNetwork L OD P) (h p : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ P :=
  WithLp.toLp 2 fun i : P ↦ N.odPathFlowSum h (N.odOfPath i) * p i
lemma targetFlow_def (N : LogitNetwork L OD P) (h p : EuclideanSpace ℝ P) :
    N.targetFlow h p = WithLp.toLp 2 fun i : P ↦ N.odPathFlowSum h (N.odOfPath i) * p i := rfl
@[simp, grind =]
lemma targetFlow_apply (N : LogitNetwork L OD P) (h p : EuclideanSpace ℝ P) (i : P) :
    N.targetFlow h p i = N.odPathFlowSum h (N.odOfPath i) * p i := rfl

/-- Target flow preserves OD flow sums whenever path probabilities sum to `1` on OD pair `r`. -/
lemma odPathFlowSum_targetFlow (N : LogitNetwork L OD P) (h p : EuclideanSpace ℝ P) (r : OD)
    (hp : ∑ i : P with N.odOfPath i = r, p i = 1) :
    N.odPathFlowSum (N.targetFlow h p) r = N.odPathFlowSum h r := by
  have hcongr : ∑ i : P with N.odOfPath i = r, N.targetFlow h p i =
      ∑ i : P with N.odOfPath i = r, N.odPathFlowSum h r * p i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [targetFlow_apply, (Finset.mem_filter.mp hi).2]
  rw [odPathFlowSum_def, hcongr, ← Finset.mul_sum, hp, mul_one]

/-- Logit mapping `L(h) = H(h, P(C(h)))` sending current path flows to target path flows. -/
noncomputable def logitMap (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ P := N.targetFlow h (N.logitProb (N.pathCost h))
lemma logitMap_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.logitMap h = N.targetFlow h (N.logitProb (N.pathCost h)) := rfl
@[simp, grind =]
lemma logitMap_apply (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (i : P) :
    N.logitMap h i = N.odPathFlowSum h (N.odOfPath i) * N.logitProb (N.pathCost h) i := rfl

/-- Fixed-point residual operator `F(h) = L(h) - h`. -/
noncomputable def residualMap (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ P := N.logitMap h - h
lemma residualMap_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.residualMap h = N.logitMap h - h := rfl
@[simp, grind =]
lemma residualMap_apply (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (i : P) :
    N.residualMap h i = N.logitMap h i - h i := rfl

/-! ### Private linearity and adjoint helpers -/

private lemma odPathFlowSum_add (N : LogitNetwork L OD P) (u v : EuclideanSpace ℝ P) (r : OD) :
    N.odPathFlowSum (u + v) r = N.odPathFlowSum u r + N.odPathFlowSum v r := by
  simp [odPathFlowSum_def, Finset.sum_add_distrib]
private lemma odPathFlowSum_sub (N : LogitNetwork L OD P) (u v : EuclideanSpace ℝ P) (r : OD) :
    N.odPathFlowSum (u - v) r = N.odPathFlowSum u r - N.odPathFlowSum v r := by
  simp [odPathFlowSum_def, Finset.sum_sub_distrib]
private lemma odPathFlowSum_smul (N : LogitNetwork L OD P) (a : ℝ) (u : EuclideanSpace ℝ P)
    (r : OD) : N.odPathFlowSum (a • u) r = a * N.odPathFlowSum u r := by
  simp [odPathFlowSum_def, Finset.mul_sum]
private lemma sum_odPathFlowSum (N : LogitNetwork L OD P) (f : P → ℝ) :
    ∑ r : OD, ∑ i : P with N.odOfPath i = r, f i = ∑ i : P, f i :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f
private lemma linkFlow_sub (N : LogitNetwork L OD P) (u v : EuclideanSpace ℝ P) (l : L) :
    N.linkFlow (u - v) l = N.linkFlow u l - N.linkFlow v l := by
  simp only [linkFlow_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
private lemma linkFlow_smul (N : LogitNetwork L OD P) (a : ℝ) (u : EuclideanSpace ℝ P) (l : L) :
    N.linkFlow (a • u) l = a * N.linkFlow u l := by
  simp only [linkFlow_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma linkFlow_add (N : LogitNetwork L OD P) (u v : EuclideanSpace ℝ P) (l : L) :
    N.linkFlow (u + v) l = N.linkFlow u l + N.linkFlow v l := by
  simp only [linkFlow_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
private lemma sum_pathCost_mul_eq (N : LogitNetwork L OD P) (h v : EuclideanSpace ℝ P) :
    ∑ i : P, N.pathCost h i * v i = ∑ l : L, N.linkCost l (N.linkFlow h l) * N.linkFlow v l := by
  simp only [pathCost_apply, linkFlow_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
private lemma continuous_linkFlow_coord (N : LogitNetwork L OD P) (l : L) :
    Continuous fun h : EuclideanSpace ℝ P ↦ N.linkFlow h l := by
  simp only [linkFlow_apply]; fun_prop
private lemma continuous_odPathFlowSum (N : LogitNetwork L OD P) (r : OD) :
    Continuous fun h : EuclideanSpace ℝ P ↦ N.odPathFlowSum h r := by
  simp only [odPathFlowSum_def]; fun_prop
private lemma continuous_odExpSum (N : LogitNetwork L OD P) (r : OD) :
    Continuous fun c : EuclideanSpace ℝ P ↦ N.odExpSum c r := by
  simp only [odExpSum_def]; fun_prop

/-! ### Feasibility, demand-zero subspace, compactness, continuity, and MSA iteration -/

/-- A path flow vector `h` is feasible if every path flow is nonnegative and path flows within
each OD pair sum to the OD demand. -/
def IsFeasible (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) : Prop :=
  (∀ i : P, 0 ≤ h i) ∧ (∀ r : OD, N.odPathFlowSum h r = N.demand r)

lemma isFeasible_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.IsFeasible h = ((∀ i : P, 0 ≤ h i) ∧ (∀ r : OD, N.odPathFlowSum h r = N.demand r)) := rfl

@[simp, grind =]
lemma isFeasible_iff (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.IsFeasible h ↔ (∀ i : P, 0 ≤ h i) ∧ (∀ r : OD, N.odPathFlowSum h r = N.demand r) :=
  Iff.rfl

/-- Set of feasible path flow vectors for network `N`. -/
def feasibleSet (N : LogitNetwork L OD P) : Set (EuclideanSpace ℝ P) := {h | N.IsFeasible h}

lemma feasibleSet_def (N : LogitNetwork L OD P) : N.feasibleSet = {h | N.IsFeasible h} := rfl

@[simp, grind =]
lemma mem_feasibleSet_iff (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    h ∈ N.feasibleSet ↔ N.IsFeasible h := Iff.rfl

private lemma le_demand_of_mem_feasibleSet (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) (i : P) : h i ≤ N.demand (N.odOfPath i) := by
  rw [← hh.2 (N.odOfPath i), odPathFlowSum_def]
  exact Finset.single_le_sum (fun j _ ↦ hh.1 j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

private lemma eq_zero_of_demand_eq_zero (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) {i : P} (hd : N.demand (N.odOfPath i) = 0) : h i = 0 := by
  have hle := N.le_demand_of_mem_feasibleSet hh i; linarith [hh.1 i]

/-- Subspace of path flow perturbations whose sum within every OD pair is zero. -/
noncomputable def demandZeroSubspace (N : LogitNetwork L OD P) :
    Submodule ℝ (EuclideanSpace ℝ P) where
  carrier := {v | ∀ r : OD, N.odPathFlowSum v r = 0}
  zero_mem' r := by simp [odPathFlowSum_def]
  add_mem' {a b} ha hb r := by
    simp only [Set.mem_ofPred_eq, odPathFlowSum_def] at ha hb
    change N.odPathFlowSum (a + b) r = 0
    simp only [odPathFlowSum_def, PiLp.add_apply, Finset.sum_add_distrib, ha r, hb r, add_zero]
  smul_mem' c {a} ha r := by
    simp only [Set.mem_ofPred_eq, odPathFlowSum_def] at ha
    change N.odPathFlowSum (c • a) r = 0
    simp only [odPathFlowSum_def, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha r, mul_zero]

lemma demandZeroSubspace_def (N : LogitNetwork L OD P) :
    (N.demandZeroSubspace : Set (EuclideanSpace ℝ P)) = {v | ∀ r : OD, N.odPathFlowSum v r = 0} :=
  rfl

@[simp, grind =]
lemma mem_demandZeroSubspace_iff (N : LogitNetwork L OD P) (v : EuclideanSpace ℝ P) :
    v ∈ N.demandZeroSubspace ↔ ∀ r : OD, N.odPathFlowSum v r = 0 := Iff.rfl

/-- The difference of any two feasible path flow vectors lies in `N.demandZeroSubspace`. -/
theorem sub_mem_demandZeroSubspace (N : LogitNetwork L OD P) {h₁ h₂ : EuclideanSpace ℝ P}
    (hh₁ : h₁ ∈ N.feasibleSet) (hh₂ : h₂ ∈ N.feasibleSet) :
    h₁ - h₂ ∈ N.demandZeroSubspace := by
  intro r; rw [N.odPathFlowSum_sub, hh₁.2 r, hh₂.2 r, sub_self]

/-- The logit mapping preserves feasibility. -/
theorem isFeasible_logitMap (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) : N.logitMap h ∈ N.feasibleSet := by
  refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
  · rw [logitMap_apply, hh.2 (N.odOfPath i)]
    exact mul_nonneg (N.demand_nonneg _) (N.logitProb_nonneg _ _)
  · rw [logitMap, N.odPathFlowSum_targetFlow h _ r (N.sum_logitProb_eq_one _ r), hh.2 r]

/-- For any feasible path flow `h`, the fixed-point residual `N.residualMap h` lies in
`N.demandZeroSubspace`. -/
theorem residualMap_mem_demandZeroSubspace (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) : N.residualMap h ∈ N.demandZeroSubspace :=
  N.sub_mem_demandZeroSubspace (N.isFeasible_logitMap hh) hh

/-- Link flows induced by a feasible path flow vector are nonnegative on every link. -/
theorem linkFlow_nonneg_of_isFeasible (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) (l : L) : 0 ≤ N.linkFlow h l := by
  rw [linkFlow_apply]; refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hh.1 i)
  split_ifs <;> norm_num

/-- The feasible path flow set `N.feasibleSet` is convex. -/
theorem convex_feasibleSet (N : LogitNetwork L OD P) : Convex ℝ N.feasibleSet := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hh₁.1 i)) (mul_nonneg hb (hh₂.1 i))
  · rw [N.odPathFlowSum_add, N.odPathFlowSum_smul, N.odPathFlowSum_smul, hh₁.2 r, hh₂.2 r,
      ← add_mul, hab, one_mul]

/-- The feasible path flow set `N.feasibleSet` is compact in `EuclideanSpace ℝ P`. -/
theorem isCompact_feasibleSet (N : LogitNetwork L OD P) : IsCompact N.feasibleSet := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, isBounded_iff_forall_norm_le.mpr
    ⟨∑ i : P, N.demand (N.odOfPath i), fun h hh ↦ ?_⟩⟩
  · have h1 : IsClosed {h : EuclideanSpace ℝ P | ∀ i : P, 0 ≤ h i} := by
      rw [show {h : EuclideanSpace ℝ P | ∀ i : P, 0 ≤ h i} =
          ⋂ i : P, {h : EuclideanSpace ℝ P | h i ∈ Set.Ici 0} by ext h; simp]
      exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)
    have h2 : IsClosed {h : EuclideanSpace ℝ P | ∀ r : OD, N.odPathFlowSum h r = N.demand r} := by
      rw [show {h : EuclideanSpace ℝ P | ∀ r : OD, N.odPathFlowSum h r = N.demand r} =
          ⋂ r : OD, {h : EuclideanSpace ℝ P | N.odPathFlowSum h r ∈ ({N.demand r} : Set ℝ)} by
        ext h; simp]
      exact isClosed_iInter fun r ↦ isClosed_singleton.preimage (N.continuous_odPathFlowSum r)
    exact h1.inter h2
  · have hsq : ‖h‖ ^ 2 ≤ (∑ i : P, N.demand (N.odOfPath i)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : P, ‖h i‖ ^ 2 = ∑ i : P, (h i) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_of_nonneg (hh.1 i)]
        _ ≤ ∑ i : P, (N.demand (N.odOfPath i)) ^ 2 := Finset.sum_le_sum fun i _ ↦
            sq_le_sq' (by linarith [hh.1 i, N.demand_nonneg (N.odOfPath i)])
              (N.le_demand_of_mem_feasibleSet hh i)
        _ ≤ (∑ i : P, N.demand (N.odOfPath i)) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ N.demand_nonneg (N.odOfPath i)
    calc ‖h‖ = √(‖h‖ ^ 2) := (Real.sqrt_sq (norm_nonneg h)).symm
      _ ≤ √((∑ i : P, N.demand (N.odOfPath i)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ∑ i : P, N.demand (N.odOfPath i) :=
          Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ N.demand_nonneg (N.odOfPath i))

/-- The feasible path flow set `N.feasibleSet` is nonempty. -/
theorem nonempty_feasibleSet (N : LogitNetwork L OD P) : N.feasibleSet.Nonempty := by
  classical
  let rep : OD → P := fun r ↦ Classical.choose (N.odNonempty r)
  have hrep : ∀ r : OD, N.odOfPath (rep r) = r := fun r ↦ Classical.choose_spec (N.odNonempty r)
  refine ⟨WithLp.toLp 2 fun i : P ↦ if i = rep (N.odOfPath i) then N.demand (N.odOfPath i) else 0,
    fun i ↦ ?_, fun r ↦ ?_⟩
  · dsimp only; split_ifs; exacts [N.demand_nonneg _, le_rfl]
  · rw [odPathFlowSum_def]
    have hcongr : ∑ i : P with N.odOfPath i = r,
        (WithLp.toLp 2 fun j : P ↦
          if j = rep (N.odOfPath j) then N.demand (N.odOfPath j) else 0) i =
        ∑ i : P with N.odOfPath i = r, if i = rep r then N.demand r else 0 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_ite_eq']; simp [hrep r]

/-- The path cost operator `N.pathCost` is continuous on `N.feasibleSet`. -/
theorem continuousOn_pathCost (N : LogitNetwork L OD P) :
    ContinuousOn N.pathCost N.feasibleSet := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : P ↦ ℝ)).symm.continuous.continuousOn.comp
    (continuousOn_pi.mpr fun i ↦ ?_) (Set.mapsTo_univ _ _)
  exact continuousOn_finsetSum _ fun l _ ↦ ContinuousOn.mul continuousOn_const
    ((N.contDiffOn_linkCost l).continuousOn.comp (N.continuous_linkFlow_coord l).continuousOn
      fun h hh ↦ N.linkFlow_nonneg_of_isFeasible hh l)

/-- The logit choice probability operator `N.logitProb` is continuous everywhere. -/
theorem continuous_logitProb (N : LogitNetwork L OD P) : Continuous N.logitProb := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : P ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  exact Continuous.div (Real.continuous_exp.comp (continuous_const.mul
    (PiLp.continuous_apply 2 _ i))) (N.continuous_odExpSum _)
    fun c ↦ (N.odExpSum_pos c (N.odOfPath i)).ne'

/-- The logit mapping `N.logitMap` is continuous on `N.feasibleSet`. -/
theorem continuousOn_logitMap (N : LogitNetwork L OD P) :
    ContinuousOn N.logitMap N.feasibleSet := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : P ↦ ℝ)).symm.continuous.continuousOn.comp
    (continuousOn_pi.mpr fun i ↦ ?_) (Set.mapsTo_univ _ _)
  exact ContinuousOn.mul (N.continuous_odPathFlowSum _).continuousOn
    ((PiLp.continuous_apply 2 _ i).continuousOn.comp
      (N.continuous_logitProb.continuousOn.comp N.continuousOn_pathCost (Set.mapsTo_univ _ _))
      (Set.mapsTo_univ _ _))

/-- The fixed-point residual operator `N.residualMap` is continuous on `N.feasibleSet`. -/
theorem continuousOn_residualMap (N : LogitNetwork L OD P) :
    ContinuousOn N.residualMap N.feasibleSet := N.continuousOn_logitMap.sub continuousOn_id

/-- Single Method of Successive Averages (`MSA`) convex-combination update with step size `s`. -/
noncomputable def msaStep (N : LogitNetwork L OD P) (s : ℝ) (h : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ P := (1 - s) • h + s • N.logitMap h

lemma msaStep_def (N : LogitNetwork L OD P) (s : ℝ) (h : EuclideanSpace ℝ P) :
    N.msaStep s h = (1 - s) • h + s • N.logitMap h := rfl

@[simp, grind =]
lemma msaStep_apply (N : LogitNetwork L OD P) (s : ℝ) (h : EuclideanSpace ℝ P) (i : P) :
    N.msaStep s h i = (1 - s) * h i + s * N.logitMap h i := rfl

/-- MSA iterate sequence starting at `h₀` under step-size sequence `s : ℕ → ℝ`. -/
noncomputable def msaIter (N : LogitNetwork L OD P) (s : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) :
    ℕ → EuclideanSpace ℝ P
  | 0 => h₀
  | k + 1 => N.msaStep (s k) (N.msaIter s h₀ k)

@[simp, grind =]
lemma msaIter_zero (N : LogitNetwork L OD P) (s : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) :
    N.msaIter s h₀ 0 = h₀ := rfl

@[simp, grind =]
lemma msaIter_succ (N : LogitNetwork L OD P) (s : ℕ → ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    N.msaIter s h₀ (k + 1) = N.msaStep (s k) (N.msaIter s h₀ k) := rfl

/-- An MSA step with `s ∈ [0, 1]` preserves feasibility. -/
theorem isFeasible_msaStep (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P} {s : ℝ}
    (hh : h ∈ N.feasibleSet) (hs : s ∈ Set.Icc (0 : ℝ) 1) : N.msaStep s h ∈ N.feasibleSet :=
  N.convex_feasibleSet hh (N.isFeasible_logitMap hh) (sub_nonneg.mpr hs.2) hs.1
    (sub_add_cancel 1 s)

/-- All MSA iterates remain feasible when initialized at a feasible flow with step sizes in
`[0, 1]`. -/
theorem isFeasible_msaIter (N : LogitNetwork L OD P) {s : ℕ → ℝ} {h₀ : EuclideanSpace ℝ P}
    (hh₀ : h₀ ∈ N.feasibleSet) (hs : ∀ k, s k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    N.msaIter s h₀ k ∈ N.feasibleSet := by
  induction k with
  | zero => exact hh₀
  | succ k ih => exact N.isFeasible_msaStep ih (hs k)

/-! ### Logit SUE predicate, Fisk objective, descent inequality, existence, and uniqueness -/

/-- A path flow vector `h` is a logit stochastic user equilibrium (`SUE`) if it is feasible and a
fixed point of the logit mapping `N.logitMap`. -/
def IsLogitSUE (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) : Prop :=
  N.IsFeasible h ∧ N.logitMap h = h

lemma isLogitSUE_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.IsLogitSUE h = (N.IsFeasible h ∧ N.logitMap h = h) := rfl

@[simp, grind =]
lemma isLogitSUE_iff (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.IsLogitSUE h ↔ N.IsFeasible h ∧ N.logitMap h = h := Iff.rfl

/-- On `N.feasibleSet`, logit SUE is equivalent to vanishing of the fixed-point residual. -/
theorem isLogitSUE_iff_residualMap_eq_zero (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) : N.IsLogitSUE h ↔ N.residualMap h = 0 := by
  rw [isLogitSUE_iff, residualMap_def, sub_eq_zero]; exact and_iff_right hh

/-- Every path belonging to an OD pair with strictly positive demand carries strictly positive flow
at a logit SUE. -/
theorem isLogitSUE_pos (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : N.IsLogitSUE h) (i : P) (hd : 0 < N.demand (N.odOfPath i)) : 0 < h i := by
  have hi : h i = N.demand (N.odOfPath i) * N.logitProb (N.pathCost h) i := by
    calc h i = N.logitMap h i := by rw [hh.2]
      _ = N.odPathFlowSum h (N.odOfPath i) * N.logitProb (N.pathCost h) i := rfl
      _ = N.demand (N.odOfPath i) * N.logitProb (N.pathCost h) i := by rw [hh.1.2]
  rw [hi]; exact mul_pos hd (N.logitProb_pos _ i)

/-- Fisk's strictly convex objective function for logit stochastic user equilibrium. -/
noncomputable def fiskObjective (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) : ℝ :=
  (∑ l : L, ∫ u in (0 : ℝ)..(N.linkFlow h l), N.linkCost l u) +
    (1 / N.theta) * ∑ i : P, h i * Real.log (h i)

lemma fiskObjective_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.fiskObjective h =
      (∑ l : L, ∫ u in (0 : ℝ)..(N.linkFlow h l), N.linkCost l u) +
        (1 / N.theta) * ∑ i : P, h i * Real.log (h i) := rfl

/-- Scaled reverse Kullback–Leibler drift `(1 / θ) ∑_i (h_i log(h_i / L(h)_i) + L(h)_i - h_i)`. -/
noncomputable def klDrift (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) : ℝ :=
  (1 / N.theta) * ∑ i : P, (h i * Real.log (h i / N.logitMap h i) + N.logitMap h i - h i)

lemma klDrift_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.klDrift h =
      (1 / N.theta) * ∑ i : P, (h i * Real.log (h i / N.logitMap h i) + N.logitMap h i - h i) :=
  rfl

/-- Fisk's objective `N.fiskObjective` is continuous on `N.feasibleSet`. -/
theorem continuousOn_fiskObjective (N : LogitNetwork L OD P) :
    ContinuousOn N.fiskObjective N.feasibleSet := by
  refine ContinuousOn.add (continuousOn_finsetSum _ fun l _ ↦ ?_)
    (ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun i _ ↦
      (Real.continuous_mul_log.comp (PiLp.continuous_apply 2 _ i)).continuousOn))
  have hG : ContinuousOn (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, N.linkCost l u) (Set.Ici (0 : ℝ)) := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := Set.mem_Ici.mp hx
    have hcont := (N.contDiffOn_linkCost l).continuousOn
    have hu_int : MeasureTheory.IntegrableOn (N.linkCost l) (Set.uIcc 0 (x + 1))
        MeasureTheory.volume :=
      (hcont.mono fun u hu ↦
        (Set.uIcc_subset_Icc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hu).1).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hu_int x
      (Set.mem_uIcc.mpr (Or.inl ⟨hx0, by linarith⟩))
    refine hprim.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio (x + 1), isOpen_Iio.mem_nhds (lt_add_one x), fun y hy ↦ ?_⟩
    exact Set.mem_uIcc.mpr (Or.inl ⟨hy.2, hy.1.le⟩)
  exact hG.comp (N.continuous_linkFlow_coord l).continuousOn fun h hh ↦
    N.linkFlow_nonneg_of_isFeasible hh l

private lemma logitMap_eq_zero_imp (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) {i : P} (hzi : N.logitMap h i = 0) : h i = 0 := by
  rw [logitMap_apply, hh.2 (N.odOfPath i)] at hzi
  rcases mul_eq_zero.mp hzi with hd | hp
  · exact N.eq_zero_of_demand_eq_zero hh hd
  · exact absurd hp (N.logitProb_pos _ i).ne'

private lemma term_klDrift_eq_mul_klFun (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) (i : P) :
    h i * Real.log (h i / N.logitMap h i) + N.logitMap h i - h i =
      N.logitMap h i * InformationTheory.klFun (h i / N.logitMap h i) := by
  rcases eq_or_lt_of_le ((N.isFeasible_logitMap hh).1 i) with hb0 | hbpos
  · rw [← hb0, N.logitMap_eq_zero_imp hh hb0.symm]; simp
  · rw [InformationTheory.klFun_apply]; field_simp [hbpos.ne']

/-- The KL drift `N.klDrift h` is nonnegative for every feasible path flow `h`. -/
theorem klDrift_nonneg (N : LogitNetwork L OD P) :
    ∀ h ∈ N.feasibleSet, 0 ≤ N.klDrift h := by
  intro h hh; rw [klDrift_def]
  refine mul_nonneg (div_nonneg zero_le_one N.theta_pos.le) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [N.term_klDrift_eq_mul_klFun hh i]
  exact mul_nonneg ((N.isFeasible_logitMap hh).1 i)
    (InformationTheory.klFun_nonneg (div_nonneg (hh.1 i) ((N.isFeasible_logitMap hh).1 i)))

private lemma two_point_kl_ineq {u v : ℝ} (hv0 : 0 < v) (hvu : v ≤ u) (hu1 : u ≤ 1)
    (hv1 : v < 1) :
    2 * (u - v) ^ 2 ≤
      v * InformationTheory.klFun (u / v) +
        (1 - v) * InformationTheory.klFun ((1 - u) / (1 - v)) := by
  let ψ : ℝ → ℝ := fun t ↦ v * InformationTheory.klFun (t / v) +
    (1 - v) * InformationTheory.klFun ((1 - t) / (1 - v)) - 2 * (t - v) ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ Real.log (t / v) - Real.log ((1 - t) / (1 - v)) - 4 * (t - v)
  have hd_ψ : ∀ t ∈ Set.Ioo v 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have h1 : HasDerivAt (fun x : ℝ ↦ v * InformationTheory.klFun (x / v))
        (Real.log (t / v)) t := by
      have hkl : HasDerivAt (fun x : ℝ ↦ v * InformationTheory.klFun (x / v))
          (v * (Real.log (t / v) * (1 / v))) t :=
        ((HasDerivAt.comp (h₂ := InformationTheory.klFun) t
          (InformationTheory.hasDerivAt_klFun (div_pos (hv0.trans ht.1) hv0).ne')
          (hid.div_const v)).const_mul v)
      convert hkl using 1; field_simp [hv0.ne']
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - v) * InformationTheory.klFun ((1 - x) / (1 - v)))
        (-Real.log ((1 - t) / (1 - v))) t := by
      have hkl : HasDerivAt (fun x : ℝ ↦ (1 - v) * InformationTheory.klFun ((1 - x) / (1 - v)))
          ((1 - v) * (Real.log ((1 - t) / (1 - v)) * (-1 / (1 - v)))) t :=
        ((HasDerivAt.comp (h₂ := InformationTheory.klFun) t
          (InformationTheory.hasDerivAt_klFun (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hv1)).ne')
          ((hid.const_sub 1).div_const (1 - v))).const_mul (1 - v))
      convert hkl using 1; field_simp [(sub_pos.mpr hv1).ne']
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * (x - v) ^ 2) (4 * (t - v)) t :=
      (((hid.sub_const v).pow 2).const_mul 2).congr_deriv (by push_cast; ring)
    exact (h1.fun_add h2).fun_sub h3
  have hd_ψ' : ∀ t ∈ Set.Ioo v 1,
      HasDerivAt ψ' (1 / t - -1 / (1 - t) - 4) t ∧ 0 ≤ 1 / t - -1 / (1 - t) - 4 := by
    intro t ht
    have ht0 := hv0.trans ht.1; have h1t := sub_pos.mpr ht.2; have h1v := sub_pos.mpr hv1
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have h1 := ((hid.div_const v).log (div_pos ht0 hv0).ne').congr_deriv
      (by field_simp [ht0.ne', hv0.ne'] : (1 / v) / (t / v) = 1 / t)
    have h2 := (((hid.const_sub 1).div_const (1 - v)).log (div_pos h1t h1v).ne').congr_deriv
      (by field_simp [h1t.ne', h1v.ne'] : (-1 / (1 - v)) / ((1 - t) / (1 - v)) = -1 / (1 - t))
    have h3 := ((hid.sub_const v).const_mul 4).congr_deriv (by ring : 4 * (1 : ℝ) = 4)
    refine ⟨(h1.fun_sub h2).fun_sub h3, ?_⟩
    rw [show 1 / t - -1 / (1 - t) - 4 = (1 - 2 * t) ^ 2 / (t * (1 - t)) by
      field_simp [ht0.ne', h1t.ne']; ring]
    exact div_nonneg (sq_nonneg _) (mul_pos ht0 h1t).le
  have hcont_ψ' : ContinuousOn ψ' (Set.Ico v 1) := fun t ht ↦
    (((ContinuousAt.comp (f := fun x : ℝ ↦ x / v)
      (Real.continuousAt_log (div_pos (hv0.trans_le ht.1) hv0).ne')
      (continuousAt_id.div_const v)).fun_sub
      (ContinuousAt.comp (f := fun x : ℝ ↦ (1 - x) / (1 - v))
        (Real.continuousAt_log (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hv1)).ne')
        ((continuousAt_const.fun_sub continuousAt_id).div_const (1 - v)))).fun_sub
      (by fun_prop)).continuousWithinAt
  have hmono_ψ' : MonotoneOn ψ' (Set.Ico v 1) := monotoneOn_of_deriv_nonneg (convex_Ico v 1)
    hcont_ψ' (by rw [interior_Ico]; exact fun t ht ↦
      (hd_ψ' t ht).1.differentiableAt.differentiableWithinAt)
    (by rw [interior_Ico]; exact fun t ht ↦ by rw [(hd_ψ' t ht).1.deriv]; exact (hd_ψ' t ht).2)
  have hmono_ψ : MonotoneOn ψ (Set.Icc v 1) := monotoneOn_of_deriv_nonneg (convex_Icc v 1)
    (by simp only [ψ]; fun_prop : Continuous ψ).continuousOn
    (by rw [interior_Icc]; exact fun t ht ↦ (hd_ψ t ht).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro t ht
        rw [(hd_ψ t ht).deriv, ← show ψ' v = 0 by simp [ψ', hv0.ne', (sub_pos.mpr hv1).ne']]
        exact hmono_ψ' ⟨le_rfl, hv1⟩ ⟨ht.1.le, ht.2⟩ ht.1.le)
  have hψv : ψ v = 0 := by simp [ψ, hv0.ne', (sub_pos.mpr hv1).ne', InformationTheory.klFun_one]
  linarith [hmono_ψ ⟨le_rfl, hv1.le⟩ ⟨hvu, hu1⟩ hvu]

private lemma jensen_klFun_subset {ι : Type*} (T : Finset ι) (q p : ι → ℝ)
    (hq0 : ∀ i ∈ T, 0 ≤ q i) (hp0 : ∀ i ∈ T, 0 < p i)
    (u v : ℝ) (hv_pos : 0 < v) (hu_eq : ∑ i ∈ T, q i = u) (hv_eq : ∑ i ∈ T, p i = v) :
    v * InformationTheory.klFun (u / v) ≤
      ∑ i ∈ T, p i * InformationTheory.klFun (q i / p i) := by
  have hj := InformationTheory.convexOn_klFun.map_sum_le (t := T)
    (w := fun i ↦ p i / v) (p := fun i ↦ q i / p i)
    (fun i hi ↦ div_nonneg (hp0 i hi).le hv_pos.le)
    (by rw [← Finset.sum_div, hv_eq, div_self hv_pos.ne'])
    (fun i hi ↦ div_nonneg (hq0 i hi) (hp0 i hi).le)
  have harg : ∑ i ∈ T, (p i / v) • (q i / p i) = u / v := by
    calc ∑ i ∈ T, (p i / v) • (q i / p i) = ∑ i ∈ T, q i / v := Finset.sum_congr rfl fun i hi ↦ by
          simp only [smul_eq_mul]; field_simp [(hp0 i hi).ne', hv_pos.ne']
      _ = u / v := by rw [← Finset.sum_div, hu_eq]
  rw [harg] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hv_pos.le
  rw [Finset.mul_sum] at hmul
  exact hmul.trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by simp only [smul_eq_mul]; field_simp [hv_pos.ne'])

private lemma pinsker_finset {ι : Type*} (s : Finset ι) (q p : ι → ℝ)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hp0 : ∀ i ∈ s, 0 < p i)
    (hq1 : ∑ i ∈ s, q i = 1) (hp1 : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, (q i - p i) ^ 2 ≤ 2 * ∑ i ∈ s, p i * InformationTheory.klFun (q i / p i) := by
  classical
  let A := s.filter fun i ↦ p i ≤ q i; let B := s.filter fun i ↦ ¬(p i ≤ q i)
  let u := ∑ i ∈ A, q i; let v := ∑ i ∈ A, p i
  have hsplit_q : u + ∑ i ∈ B, q i = 1 :=
    hq1 ▸ Finset.sum_filter_add_sum_filter_not s (fun i ↦ p i ≤ q i) q
  have hsplit_p : v + ∑ i ∈ B, p i = 1 :=
    hp1 ▸ Finset.sum_filter_add_sum_filter_not s (fun i ↦ p i ≤ q i) p
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i hi ↦ (hp0 i (Finset.mem_filter.mp hi).1).le
  have hvu : v ≤ u := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hu1 : u ≤ 1 := by
    have hB0 : 0 ≤ ∑ i ∈ B, q i := Finset.sum_nonneg fun i hi ↦ hq0 i (Finset.mem_filter.mp hi).1
    linarith
  have hv1 : v ≤ 1 := hvu.trans hu1
  have hsum_sq_le : ∑ i ∈ s, (q i - p i) ^ 2 ≤ (2 * (u - v)) ^ 2 := by
    have habs_sum : ∑ i ∈ s, |q i - p i| = 2 * (u - v) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ p i ≤ q i) (fun i ↦ |q i - p i|),
        show ∑ i ∈ A, |q i - p i| = u - v from by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i hi ↦
            abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2),
        show ∑ i ∈ B, |q i - p i| = (1 - v) - (1 - u) from by
          rw [Finset.sum_congr rfl (fun i hi ↦
            (abs_of_neg (sub_neg.mpr (lt_of_not_ge (Finset.mem_filter.mp hi).2))).trans
              (neg_sub _ _)), Finset.sum_sub_distrib]
          linarith]
      linarith
    rw [← habs_sum]
    calc ∑ i ∈ s, (q i - p i) ^ 2 = ∑ i ∈ s, |q i - p i| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
      _ ≤ (∑ i ∈ s, |q i - p i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
  have hkl0 : 0 ≤ ∑ i ∈ s, p i * InformationTheory.klFun (q i / p i) :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp0 i hi).le
      (InformationTheory.klFun_nonneg (div_nonneg (hq0 i hi) (hp0 i hi).le))
  rcases eq_or_lt_of_le hv0 with hv_eq0 | hv_pos
  · have hA_empty : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      linarith [Finset.single_le_sum (fun j hj ↦ (hp0 j (Finset.mem_filter.mp hj).1).le) hi,
        hp0 i (Finset.mem_filter.mp hi).1]
    have hsq0 : ∑ i ∈ s, (q i - p i) ^ 2 ≤ 0 := by
      simpa [← hv_eq0, show u = 0 by simp [u, hA_empty]] using hsum_sq_le
    linarith
  · rcases eq_or_lt_of_le hv1 with hv_eq1 | hv_lt1
    · have hsq0 : ∑ i ∈ s, (q i - p i) ^ 2 ≤ 0 := by
        simpa [hv_eq1, show u = 1 by linarith] using hsum_sq_le
      linarith
    · have hjA := jensen_klFun_subset A q p (fun i hi ↦ hq0 i (Finset.mem_filter.mp hi).1)
        (fun i hi ↦ hp0 i (Finset.mem_filter.mp hi).1) u v hv_pos rfl rfl
      have hjB := jensen_klFun_subset B q p (fun i hi ↦ hq0 i (Finset.mem_filter.mp hi).1)
        (fun i hi ↦ hp0 i (Finset.mem_filter.mp hi).1) (1 - u) (1 - v) (sub_pos.mpr hv_lt1)
        (by linarith) (by linarith)
      have htwo := two_point_kl_ineq hv_pos hvu hu1 hv_lt1
      have hkl_split := Finset.sum_filter_add_sum_filter_not s (fun i ↦ p i ≤ q i)
        (fun i ↦ p i * InformationTheory.klFun (q i / p i))
      linarith

private lemma sum_filter_eq_zero_of_demand_zero (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) {r : OD} (hdr : N.demand r = 0) (f : P → ℝ → ℝ → ℝ)
    (hf0 : ∀ i, f i 0 0 = 0) :
    ∑ i : P with N.odOfPath i = r, f i (h i) (N.logitMap h i) = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hir : N.odOfPath i = r := (Finset.mem_filter.mp hi).2
  rw [N.eq_zero_of_demand_eq_zero hh (hir ▸ hdr),
    show N.logitMap h i = 0 by rw [logitMap_apply, hh.2 (N.odOfPath i), hir, hdr, zero_mul], hf0 i]

/-- Quadratic residual bound in terms of the reverse KL drift on `N.feasibleSet`. -/
theorem norm_sq_residualMap_le_klDrift (N : LogitNetwork L OD P) [Nonempty OD]
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    ‖N.residualMap h‖ ^ 2 ≤ 2 * N.theta * max 1 N.maxDemand * N.klDrift h := by
  have hnorm_sq : ‖N.residualMap h‖ ^ 2 =
      ∑ r : OD, ∑ i : P with N.odOfPath i = r, (N.logitMap h i - h i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [residualMap_apply, Real.norm_eq_abs, sq_abs]).trans (N.sum_odPathFlowSum _).symm
  have hod_le : ∀ r : OD, ∑ i : P with N.odOfPath i = r, (N.logitMap h i - h i) ^ 2 ≤
      2 * N.demand r * ∑ i : P with N.odOfPath i = r,
        (h i * Real.log (h i / N.logitMap h i) + N.logitMap h i - h i) := by
    intro r
    rcases eq_or_lt_of_le (N.demand_nonneg r) with hdr0 | hdr_pos
    · rw [N.sum_filter_eq_zero_of_demand_zero hh hdr0.symm (fun _ a b ↦ (b - a) ^ 2)
        (fun _ ↦ by simp), N.sum_filter_eq_zero_of_demand_zero hh hdr0.symm
        (fun _ a b ↦ a * Real.log (a / b) + b - a) (fun _ ↦ by simp), mul_zero]
    · let d := N.demand r; let q : P → ℝ := fun i ↦ h i / d
      let p : P → ℝ := fun i ↦ N.logitMap h i / d
      have hp_pos : ∀ i ∈ Finset.univ.filter (fun i ↦ N.odOfPath i = r), 0 < p i := by
        intro i hi
        have hLi : N.logitMap h i = d * N.logitProb (N.pathCost h) i := by
          rw [logitMap_apply, hh.2 (N.odOfPath i), (Finset.mem_filter.mp hi).2]
        rw [show p i = N.logitProb (N.pathCost h) i by
          dsimp only [p]; rw [hLi, mul_div_cancel_left₀ _ hdr_pos.ne']]
        exact N.logitProb_pos _ i
      have hpinsk := pinsker_finset (Finset.univ.filter (fun i ↦ N.odOfPath i = r)) q p
        (fun i _ ↦ div_nonneg (hh.1 i) hdr_pos.le) hp_pos
        (by rw [← Finset.sum_div, ← odPathFlowSum_def, hh.2 r, div_self hdr_pos.ne'])
        (by rw [← Finset.sum_div, ← odPathFlowSum_def, (N.isFeasible_logitMap hh).2 r,
          div_self hdr_pos.ne'])
      rw [show ∑ i : P with N.odOfPath i = r, (N.logitMap h i - h i) ^ 2 =
          d ^ 2 * ∑ i : P with N.odOfPath i = r, (q i - p i) ^ 2 from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [q, p]
        rw [sub_sq_comm (h i / d), ← sub_div, div_pow,
          mul_div_cancel₀ _ (pow_ne_zero 2 hdr_pos.ne')],
        show ∑ i : P with N.odOfPath i = r,
            (h i * Real.log (h i / N.logitMap h i) + N.logitMap h i - h i) =
          d * ∑ i : P with N.odOfPath i = r, p i * InformationTheory.klFun (q i / p i) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [N.term_klDrift_eq_mul_klFun hh i,
          div_div_div_cancel_right₀ hdr_pos.ne' (h i) (N.logitMap h i)]
        simp only [p]; rw [← mul_assoc, mul_div_cancel₀ _ hdr_pos.ne']]
      calc d ^ 2 * ∑ i : P with N.odOfPath i = r, (q i - p i) ^ 2
          ≤ d ^ 2 * (2 * ∑ i : P with N.odOfPath i = r,
              p i * InformationTheory.klFun (q i / p i)) :=
            mul_le_mul_of_nonneg_left hpinsk (sq_nonneg d)
        _ = 2 * d * (d * ∑ i : P with N.odOfPath i = r,
              p i * InformationTheory.klFun (q i / p i)) := by ring
  calc ‖N.residualMap h‖ ^ 2
      = ∑ r : OD, ∑ i : P with N.odOfPath i = r, (N.logitMap h i - h i) ^ 2 := hnorm_sq
    _ ≤ ∑ r : OD, 2 * N.demand r * ∑ i : P with N.odOfPath i = r,
          (h i * Real.log (h i / N.logitMap h i) + N.logitMap h i - h i) :=
        Finset.sum_le_sum fun r _ ↦ hod_le r
    _ ≤ ∑ r : OD, 2 * max 1 N.maxDemand * ∑ i : P with N.odOfPath i = r,
          (h i * Real.log (h i / N.logitMap h i) + N.logitMap h i - h i) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            ((N.demand_le_maxDemand r).trans (le_max_right 1 N.maxDemand)) (by norm_num))
          (Finset.sum_nonneg fun i _ ↦ by
            rw [N.term_klDrift_eq_mul_klFun hh i]
            exact mul_nonneg ((N.isFeasible_logitMap hh).1 i)
              (InformationTheory.klFun_nonneg
                (div_nonneg (hh.1 i) ((N.isFeasible_logitMap hh).1 i))))
    _ = 2 * N.theta * max 1 N.maxDemand * N.klDrift h := by
        rw [← Finset.mul_sum, N.sum_odPathFlowSum, klDrift_def]; field_simp [N.theta_pos.ne']

private lemma log_logitMap_eq_of_pos (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) {r : OD} (hdr : 0 < N.demand r) {i : P} (hir : N.odOfPath i = r) :
    Real.log (N.logitMap h i) = -N.theta * N.pathCost h i +
      (Real.log (N.demand r) - Real.log (N.odExpSum (N.pathCost h) r)) := by
  rw [logitMap_apply, hh.2 (N.odOfPath i), logitProb_apply, hir]
  have hexp := Real.exp_pos (-N.theta * N.pathCost h i)
  have hsum := N.odExpSum_pos (N.pathCost h) r
  rw [Real.log_mul hdr.ne' (div_pos hexp hsum).ne', Real.log_div hexp.ne' hsum.ne', Real.log_exp]
  ring

private lemma sum_pathCost_mul_residual_eq (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) :
    ∑ i : P, N.pathCost h i * (N.logitMap h i - h i) =
      -(1 / N.theta) * ∑ i : P, (N.logitMap h i - h i) * Real.log (N.logitMap h i) := by
  rw [← N.sum_odPathFlowSum, ← N.sum_odPathFlowSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases eq_or_lt_of_le (N.demand_nonneg r) with hdr0 | hdr_pos
  · rw [N.sum_filter_eq_zero_of_demand_zero hh hdr0.symm
      (fun i a b ↦ N.pathCost h i * (b - a)) (fun _ ↦ by simp),
      N.sum_filter_eq_zero_of_demand_zero hh hdr0.symm
      (fun _ a b ↦ (b - a) * Real.log b) (fun _ ↦ by simp), mul_zero]
  · let c0 := Real.log (N.demand r) - Real.log (N.odExpSum (N.pathCost h) r)
    have hsum_diff : ∑ i : P with N.odOfPath i = r, (N.logitMap h i - h i) = 0 := by
      rw [Finset.sum_sub_distrib, ← odPathFlowSum_def, ← odPathFlowSum_def,
        (N.isFeasible_logitMap hh).2 r, hh.2 r, sub_self]
    have hcongr : ∑ i : P with N.odOfPath i = r,
        (N.logitMap h i - h i) * Real.log (N.logitMap h i) =
        ∑ i : P with N.odOfPath i = r,
          (-N.theta * (N.pathCost h i * (N.logitMap h i - h i)) + c0 * (N.logitMap h i - h i)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [N.log_logitMap_eq_of_pos hh hdr_pos (Finset.mem_filter.mp hi).2]; simp only [c0]; ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_diff, mul_zero,
      add_zero]
    field_simp [N.theta_pos.ne']

private lemma scalar_mul_log_convex_ineq {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b = 0 → a = 0) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - s) * a + s * b) * Real.log ((1 - s) * a + s * b) - a * Real.log a -
      s * (b - a) * Real.log b ≤ -(s * (a * Real.log (a / b))) := by
  have hconv := Real.convexOn_mul_log.2 ha hb (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul] at hconv
  have hlog_div : a * Real.log a - a * Real.log b = a * Real.log (a / b) := by
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · rw [hba hb0.symm, ← hb0]; simp
    · rcases eq_or_lt_of_le ha with ha0 | hapos
      · rw [← ha0]; simp
      · rw [Real.log_div hapos.ne' hbpos.ne']; ring
  calc ((1 - s) * a + s * b) * Real.log ((1 - s) * a + s * b) - a * Real.log a -
        s * (b - a) * Real.log b
      ≤ ((1 - s) * (a * Real.log a) + s * (b * Real.log b)) - a * Real.log a -
          s * (b - a) * Real.log b := by gcongr
    _ = -(s * (a * Real.log a - a * Real.log b)) := by ring
    _ = -(s * (a * Real.log (a / b))) := by rw [hlog_div]

private lemma linkIntegral_sub_le (N : LogitNetwork L OD P) {D M s : ℝ}
    (hD : 0 ≤ D) (hM_nonneg : 0 ≤ M) (hs : s ∈ Set.Icc (0 : ℝ) 1) (l : L)
    (hM_bound : ∀ u ∈ Set.Icc 0 D, ‖derivWithin (N.linkCost l) (Set.Ici 0) u‖ ≤ M)
    {a b ay : ℝ} (ha : a ∈ Set.Icc 0 D) (hb : b ∈ Set.Icc 0 D) (hay : ay ∈ Set.Icc 0 D)
    (hba : b - a = s * (ay - a)) :
    (∫ u in (0 : ℝ)..b, N.linkCost l u) - (∫ u in (0 : ℝ)..a, N.linkCost l u) ≤
      s * (ay - a) * N.linkCost l a + (M * D ^ 2) * s ^ 2 := by
  have hcont := (N.contDiffOn_linkCost l).continuousOn
  have hiab : IntervalIntegrable (N.linkCost l) MeasureTheory.volume a b :=
    (hcont.mono fun u hu ↦ (Set.uIcc_subset_Icc ha hb hu).1).intervalIntegrable
  have hi0a : IntervalIntegrable (N.linkCost l) MeasureTheory.volume 0 a :=
    (hcont.mono fun u hu ↦ (Set.uIcc_subset_Icc ⟨le_rfl, hD⟩ ha hu).1).intervalIntegrable
  have hnorm_le : ‖∫ u in a..b, (N.linkCost l u - N.linkCost l a)‖ ≤ M * |b - a| ^ 2 := by
    have hpt : ∀ u ∈ Set.uIoc a b, ‖N.linkCost l u - N.linkCost l a‖ ≤ M * |b - a| := by
      intro u hu; have hu_uIcc := Set.uIoc_subset_uIcc hu
      have hmvt : ‖N.linkCost l u - N.linkCost l a‖ ≤ M * ‖u - a‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f' := derivWithin (N.linkCost l) (Set.Ici 0)) (fun z hz ↦ ?_) hM_bound
          (convex_Icc 0 D) ha (Set.uIcc_subset_Icc ha hb hu_uIcc)
        exact (((N.contDiffOn_linkCost l).differentiableOn (by norm_num) z
          (Set.Icc_subset_Ici_self hz)).hasDerivWithinAt).mono Set.Icc_subset_Ici_self
      have hua_le : ‖u - a‖ ≤ |b - a| := by
        rw [Real.norm_eq_abs]
        rcases le_total a b with hab | hba'
        · rw [Set.uIcc_of_le hab] at hu_uIcc
          rw [abs_of_nonneg (sub_nonneg.mpr hu_uIcc.1), abs_of_nonneg (sub_nonneg.mpr hab)]
          exact sub_le_sub_right hu_uIcc.2 a
        · rw [Set.uIcc_of_ge hba'] at hu_uIcc
          rw [abs_of_nonpos (sub_nonpos.mpr hu_uIcc.2), abs_of_nonpos (sub_nonpos.mpr hba')]
          exact neg_le_neg (sub_le_sub_right hu_uIcc.1 a)
      exact hmvt.trans (mul_le_mul_of_nonneg_left hua_le hM_nonneg)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by ring)
  have hba_sq : |b - a| ^ 2 ≤ D ^ 2 * s ^ 2 := by
    rw [hba, abs_mul, abs_of_nonneg hs.1, mul_pow, mul_comm (s ^ 2)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_nonneg (ay - a), hD])
      (abs_sub_le_iff.mpr ⟨by linarith [hay.2, ha.1], by linarith [ha.2, hay.1]⟩)) (sq_nonneg s)
  have hstep : (∫ u in (0 : ℝ)..b, N.linkCost l u) - (∫ u in (0 : ℝ)..a, N.linkCost l u) =
      (∫ u in a..b, (N.linkCost l u - N.linkCost l a)) + s * (ay - a) * N.linkCost l a := by
    rw [show (∫ u in (0 : ℝ)..b, N.linkCost l u) - (∫ u in (0 : ℝ)..a, N.linkCost l u) =
        ∫ u in a..b, N.linkCost l u from by
      rw [sub_eq_iff_eq_add, add_comm]
      exact (intervalIntegral.integral_add_adjacent_intervals hi0a hiab).symm,
      intervalIntegral.integral_sub hiab intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hba]; ring
  have hle_norm := Real.le_norm_self (∫ u in a..b, (N.linkCost l u - N.linkCost l a))
  have hmul_sq : M * |b - a| ^ 2 ≤ (M * D ^ 2) * s ^ 2 :=
    (mul_le_mul_of_nonneg_left hba_sq hM_nonneg).trans_eq (by ring)
  linarith

/-- Quadratic-error descent inequality for Fisk's objective along convex combinations toward
`N.logitMap h`. -/
theorem fiskObjective_convex_combination_sub_le (N : LogitNetwork L OD P) :
    ∃ C ≥ 0, ∀ h ∈ N.feasibleSet, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      N.fiskObjective ((1 - s) • h + s • N.logitMap h) - N.fiskObjective h ≤
        -s * N.klDrift h + C * s ^ 2 := by
  classical
  let D : ℝ := ∑ r : OD, N.demand r
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun r _ ↦ N.demand_nonneg r
  have hlink_bound : ∀ h ∈ N.feasibleSet, ∀ l : L, N.linkFlow h l ∈ Set.Icc 0 D := fun h hh l ↦
    ⟨N.linkFlow_nonneg_of_isFeasible hh l, by
      rw [linkFlow_apply]
      calc ∑ i : P, (if N.usesLink l i then (1 : ℝ) else 0) * h i ≤ ∑ i : P, h i :=
            Finset.sum_le_sum fun i _ ↦ by
              split_ifs; exacts [(one_mul _).le, by rw [zero_mul]; exact hh.1 i]
        _ = ∑ r : OD, ∑ i : P with N.odOfPath i = r, h i := (N.sum_odPathFlowSum h).symm
        _ = D := Finset.sum_congr rfl fun r _ ↦ hh.2 r⟩
  have hex_bound :
      ∀ l : L, ∃ M ≥ 0, ∀ u ∈ Set.Icc 0 D, ‖derivWithin (N.linkCost l) (Set.Ici 0) u‖ ≤ M := by
    intro l
    have hc1 : ContDiffOn ℝ 1 (derivWithin (N.linkCost l) (Set.Ici 0)) (Set.Ici 0) :=
      (N.contDiffOn_linkCost l).derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := D)).exists_bound_of_continuousOn
      (hc1.continuousOn.mono Set.Icc_subset_Ici_self)
    exact ⟨max M 0, le_max_right M 0, fun u hu ↦ (hM u hu).trans (le_max_left M 0)⟩
  choose M hM_nonneg hM_bound using hex_bound
  refine ⟨∑ l : L, M l * D ^ 2,
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hM_nonneg l) (sq_nonneg D), fun h hh s hs ↦ ?_⟩
  let y := N.logitMap h; have hy : y ∈ N.feasibleSet := N.isFeasible_logitMap hh
  let hs_vec := (1 - s) • h + s • y; have hhs : hs_vec ∈ N.feasibleSet := N.isFeasible_msaStep hh hs
  have hsum_int :
      (∑ l : L, ∫ u in (0 : ℝ)..(N.linkFlow hs_vec l), N.linkCost l u) -
        (∑ l : L, ∫ u in (0 : ℝ)..(N.linkFlow h l), N.linkCost l u) ≤
        s * ∑ i : P, N.pathCost h i * (y i - h i) + (∑ l : L, M l * D ^ 2) * s ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ l : L, ((∫ u in (0 : ℝ)..(N.linkFlow hs_vec l), N.linkCost l u) -
            (∫ u in (0 : ℝ)..(N.linkFlow h l), N.linkCost l u))
        ≤ ∑ l : L, (s * (N.linkFlow y l - N.linkFlow h l) * N.linkCost l (N.linkFlow h l) +
            (M l * D ^ 2) * s ^ 2) := Finset.sum_le_sum fun l _ ↦
          N.linkIntegral_sub_le hD_nonneg (hM_nonneg l) hs l (hM_bound l)
            (hlink_bound h hh l) (hlink_bound hs_vec hhs l) (hlink_bound y hy l)
            (by simp only [hs_vec, N.linkFlow_add, N.linkFlow_smul]; ring)
      _ = s * ∑ i : P, N.pathCost h i * (y i - h i) + (∑ l : L, M l * D ^ 2) * s ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
          calc ∑ l : L, s * (N.linkFlow y l - N.linkFlow h l) * N.linkCost l (N.linkFlow h l)
              = s * ∑ l : L, N.linkCost l (N.linkFlow h l) * N.linkFlow (y - h) l := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
                    rw [N.linkFlow_sub]; ring
            _ = s * ∑ i : P, N.pathCost h i * (y i - h i) := by
                  rw [← N.sum_pathCost_mul_eq h (y - h)]; simp only [PiLp.sub_apply]
  have hent_le :
      (1 / N.theta) * ∑ i : P, hs_vec i * Real.log (hs_vec i) -
        (1 / N.theta) * ∑ i : P, h i * Real.log (h i) +
        s * ∑ i : P, N.pathCost h i * (y i - h i) ≤ -s * N.klDrift h := by
    rw [N.sum_pathCost_mul_residual_eq hh]
    have hsum_diff : ∑ i : P, (y i - h i) = 0 := by
      rw [Finset.sum_sub_distrib, ← N.sum_odPathFlowSum, ← N.sum_odPathFlowSum]
      simp [← odPathFlowSum_def, hy.2, hh.2]
    have hcoord : ∑ i : P, (hs_vec i * Real.log (hs_vec i) - h i * Real.log (h i) -
        s * (y i - h i) * Real.log (y i)) ≤
        -s * ∑ i : P, (h i * Real.log (h i / y i) + y i - h i) := by
      have hpt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        scalar_mul_log_convex_ineq (hh.1 i) (hy.1 i) (N.logitMap_eq_zero_imp hh) hs
      rw [show ∑ i : P, (h i * Real.log (h i / y i) + y i - h i) =
          ∑ i : P, h i * Real.log (h i / y i) from by
        rw [show ∑ i : P, (h i * Real.log (h i / y i) + y i - h i) =
            ∑ i : P, h i * Real.log (h i / y i) + ∑ i : P, (y i - h i) from by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
          hsum_diff, add_zero]]
      exact hpt.trans_eq (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)
    have hmul := mul_le_mul_of_nonneg_left hcoord (div_nonneg zero_le_one N.theta_pos.le)
    rw [show (1 / N.theta) * ∑ i : P, (hs_vec i * Real.log (hs_vec i) - h i * Real.log (h i) -
        s * (y i - h i) * Real.log (y i)) =
        (1 / N.theta) * ∑ i : P, hs_vec i * Real.log (hs_vec i) -
          (1 / N.theta) * ∑ i : P, h i * Real.log (h i) +
          s * (-(1 / N.theta) * ∑ i : P, (y i - h i) * Real.log (y i)) from by
        simp only [Finset.sum_sub_distrib,
          show ∑ i : P, s * (y i - h i) * Real.log (y i) =
            s * ∑ i : P, (y i - h i) * Real.log (y i) from by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]; ring,
      show (1 / N.theta) * (-s * ∑ i : P, (h i * Real.log (h i / y i) + y i - h i)) =
        -s * N.klDrift h from by rw [klDrift_def]; ring] at hmul
    exact hmul
  rw [fiskObjective_def, fiskObjective_def]; linarith

/-- Existence of a logit stochastic user equilibrium (`SUE`) path flow via compact minimization
of Fisk's objective on `N.feasibleSet`. -/
theorem exists_isLogitSUE (N : LogitNetwork L OD P) [Nonempty OD] :
    ∃ hHat, N.IsLogitSUE hHat := by
  obtain ⟨hHat, hhHat, hmin⟩ := N.isCompact_feasibleSet.exists_isMinOn
    N.nonempty_feasibleSet N.continuousOn_fiskObjective
  obtain ⟨C, hC_nonneg, hdesc⟩ := N.fiskObjective_convex_combination_sub_le
  have hdrift0 : N.klDrift hHat = 0 := by
    have hnonneg := N.klDrift_nonneg hHat hhHat; by_contra hne
    have hpos : 0 < N.klDrift hHat := lt_of_le_of_ne hnonneg (Ne.symm hne)
    let s : ℝ := min 1 (N.klDrift hHat / (2 * (C + 1)))
    have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hpos (by linarith))
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_pos.le, min_le_left _ _⟩
    have hle1 : 0 ≤ N.fiskObjective ((1 - s) • hHat + s • N.logitMap hHat) -
        N.fiskObjective hHat := sub_nonneg.mpr (hmin (N.isFeasible_msaStep hhHat hs_mem))
    have hle2 := hdesc hHat hhHat s hs_mem
    have hCs : C * s < N.klDrift hHat := by
      calc C * s ≤ C * (N.klDrift hHat / (2 * (C + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hC_nonneg
        _ = (C / (2 * (C + 1))) * N.klDrift hHat := by ring
        _ < 1 * N.klDrift hHat := mul_lt_mul_of_pos_right
            (by rw [div_lt_one (by linarith)]; linarith) hpos
        _ = N.klDrift hHat := one_mul _
    linarith [mul_lt_mul_of_pos_left hCs hs_pos]
  have hnorm_sq : ‖N.residualMap hHat‖ ^ 2 ≤ 0 := by
    simpa [hdrift0] using N.norm_sq_residualMap_le_klDrift hhHat
  exact ⟨hHat, (N.isLogitSUE_iff_residualMap_eq_zero hhHat).mpr
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))))⟩

private lemma log_eq_of_isLogitSUE (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : N.IsLogitSUE h) {r : OD} (hdr : 0 < N.demand r) {i : P} (hir : N.odOfPath i = r) :
    Real.log (h i) = -N.theta * N.pathCost h i +
      (Real.log (N.demand r) - Real.log (N.odExpSum (N.pathCost h) r)) := by
  nth_rw 1 [← hh.2]; exact N.log_logitMap_eq_of_pos hh.1 hdr hir

/-- Uniqueness of the logit stochastic user equilibrium (`SUE`) path flow. -/
theorem eq_of_isLogitSUE (N : LogitNetwork L OD P) {h₁ h₂ : EuclideanSpace ℝ P}
    (hh₁ : N.IsLogitSUE h₁) (hh₂ : N.IsLogitSUE h₂) : h₁ = h₂ := by
  have hcost_mono : 0 ≤ ∑ i : P, (N.pathCost h₁ i - N.pathCost h₂ i) * (h₁ i - h₂ i) := by
    rw [show ∑ i : P, (N.pathCost h₁ i - N.pathCost h₂ i) * (h₁ i - h₂ i) =
        ∑ l : L, (N.linkCost l (N.linkFlow h₁ l) - N.linkCost l (N.linkFlow h₂ l)) *
          (N.linkFlow h₁ l - N.linkFlow h₂ l) from by
      have h1 := N.sum_pathCost_mul_eq h₁ (h₁ - h₂); have h2 := N.sum_pathCost_mul_eq h₂ (h₁ - h₂)
      rw [show ∑ i : P, (N.pathCost h₁ i - N.pathCost h₂ i) * (h₁ i - h₂ i) =
          ∑ i : P, N.pathCost h₁ i * (h₁ - h₂) i - ∑ i : P, N.pathCost h₂ i * (h₁ - h₂) i from by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [PiLp.sub_apply]; ring,
        show ∑ l : L, (N.linkCost l (N.linkFlow h₁ l) - N.linkCost l (N.linkFlow h₂ l)) *
          (N.linkFlow h₁ l - N.linkFlow h₂ l) =
          ∑ l : L, N.linkCost l (N.linkFlow h₁ l) * N.linkFlow (h₁ - h₂) l -
            ∑ l : L, N.linkCost l (N.linkFlow h₂ l) * N.linkFlow (h₁ - h₂) l from by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
          rw [N.linkFlow_sub]; ring]
      linarith]
    refine Finset.sum_nonneg fun l _ ↦ ?_
    have ha1 := N.linkFlow_nonneg_of_isFeasible hh₁.1 l
    have ha2 := N.linkFlow_nonneg_of_isFeasible hh₂.1 l
    rcases le_total (N.linkFlow h₁ l) (N.linkFlow h₂ l) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (N.monotoneOn_linkCost l ha1 ha2 hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg (sub_nonneg.mpr (N.monotoneOn_linkCost l ha2 ha1 hle)) (sub_nonneg.mpr hle)
  have hlog_eq : ∑ i : P, (Real.log (h₁ i) - Real.log (h₂ i)) * (h₁ i - h₂ i) =
      -N.theta * ∑ i : P, (N.pathCost h₁ i - N.pathCost h₂ i) * (h₁ i - h₂ i) := by
    rw [← N.sum_odPathFlowSum, ← N.sum_odPathFlowSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases eq_or_lt_of_le (N.demand_nonneg r) with hdr0 | hdr_pos
    · rw [Finset.sum_eq_zero (fun i hi ↦ by
          have hir := (Finset.mem_filter.mp hi).2
          rw [N.eq_zero_of_demand_eq_zero hh₁.1 (hir ▸ hdr0.symm),
            N.eq_zero_of_demand_eq_zero hh₂.1 (hir ▸ hdr0.symm)]; simp),
        Finset.sum_eq_zero (fun i hi ↦ by
          have hir := (Finset.mem_filter.mp hi).2
          rw [N.eq_zero_of_demand_eq_zero hh₁.1 (hir ▸ hdr0.symm),
            N.eq_zero_of_demand_eq_zero hh₂.1 (hir ▸ hdr0.symm)]; simp), mul_zero]
    · let c1 := Real.log (N.demand r) - Real.log (N.odExpSum (N.pathCost h₁) r)
      let c2 := Real.log (N.demand r) - Real.log (N.odExpSum (N.pathCost h₂) r)
      have hsum_diff : ∑ i : P with N.odOfPath i = r, (h₁ i - h₂ i) = 0 := by
        rw [Finset.sum_sub_distrib, ← odPathFlowSum_def, ← odPathFlowSum_def,
          hh₁.1.2 r, hh₂.1.2 r, sub_self]
      rw [Finset.sum_congr rfl (fun i hi ↦ show
          (Real.log (h₁ i) - Real.log (h₂ i)) * (h₁ i - h₂ i) =
            -N.theta * ((N.pathCost h₁ i - N.pathCost h₂ i) * (h₁ i - h₂ i)) +
              (c1 - c2) * (h₁ i - h₂ i) from by
          have hir := (Finset.mem_filter.mp hi).2
          rw [N.log_eq_of_isLogitSUE hh₁ hdr_pos hir, N.log_eq_of_isLogitSUE hh₂ hdr_pos hir]
          simp only [c1, c2]; ring),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_diff, mul_zero, add_zero]
  have hlog_nonneg : ∀ i : P, 0 ≤ (Real.log (h₁ i) - Real.log (h₂ i)) * (h₁ i - h₂ i) := by
    intro i
    rcases eq_or_lt_of_le (N.demand_nonneg (N.odOfPath i)) with hdr0 | hdr_pos
    · rw [N.eq_zero_of_demand_eq_zero hh₁.1 hdr0.symm,
        N.eq_zero_of_demand_eq_zero hh₂.1 hdr0.symm]; simp
    · have hp1 := N.isLogitSUE_pos hh₁ i hdr_pos; have hp2 := N.isLogitSUE_pos hh₂ i hdr_pos
      rcases le_total (h₁ i) (h₂ i) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.log_le_log hp1 hle)) (sub_nonpos.mpr hle)
      · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log hp2 hle)) (sub_nonneg.mpr hle)
  have hlog_nonpos : ∑ i : P, (Real.log (h₁ i) - Real.log (h₂ i)) * (h₁ i - h₂ i) ≤ 0 := by
    rw [hlog_eq]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr N.theta_pos.le) hcost_mono
  have hterm_zero : ∀ i : P, (Real.log (h₁ i) - Real.log (h₂ i)) * (h₁ i - h₂ i) = 0 := fun i ↦
    le_antisymm ((Finset.single_le_sum (fun j _ ↦ hlog_nonneg j) (Finset.mem_univ i)).trans
      hlog_nonpos) (hlog_nonneg i)
  ext i
  rcases eq_or_lt_of_le (N.demand_nonneg (N.odOfPath i)) with hdr0 | hdr_pos
  · exact (N.eq_zero_of_demand_eq_zero hh₁.1 hdr0.symm).trans
      (N.eq_zero_of_demand_eq_zero hh₂.1 hdr0.symm).symm
  · rcases mul_eq_zero.mp (hterm_zero i) with hlog0 | hsub0
    · exact Real.log_injOn_pos (N.isLogitSUE_pos hh₁ i hdr_pos)
        (N.isLogitSUE_pos hh₂ i hdr_pos) (sub_eq_zero.mp hlog0)
    · exact sub_eq_zero.mp hsub0

end LogitNetwork

end Papers.arxiv_2605_21843
