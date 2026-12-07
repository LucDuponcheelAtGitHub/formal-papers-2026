module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17713.Defs
public import Papers.arxiv_2609_17713.Structure
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Time $1/3$-Approximation via LP Rounding

This module formalizes the LP relaxation $\mathrm{LP_{Col}}$ and basic feasible solution
properties from Section 3 of Ciccarelli and Furini (`arXiv:2609.17713v1`), proving that every
basic feasible solution has at most two fractional variables and that an optimal basic feasible
solution exists.

## Main declarations

- `ColoredKnapsack.IsLPFeasible`, `ColoredKnapsack.lpObj`, `ColoredKnapsack.lpRelaxationOpt`,
  `ColoredKnapsack.opt_le_lpRelaxationOpt`.
- `ColoredKnapsack.IsBasicLPFeasible`, `ColoredKnapsack.exists_optimal_basic_lp`,
  `ColoredKnapsack.IsBasicLPFeasible.fractional_card_le_two`.

## Source correspondence

- Eq. (3.1) (`manuscript.tex`, lines 421–426): `ColoredKnapsack.IsLPFeasible`,
  `ColoredKnapsack.lpObj`, `ColoredKnapsack.lpRelaxationOpt`,
  `ColoredKnapsack.opt_le_lpRelaxationOpt`.
- Basic feasible solution fractionality bound and existence (`manuscript.tex`, lines 427–428):
  `ColoredKnapsack.IsBasicLPFeasible`,
  `ColoredKnapsack.IsBasicLPFeasible.fractional_card_le_two`,
  `ColoredKnapsack.exists_optimal_basic_lp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### LP Relaxation $\mathrm{LP_{Col}}$ -/

/-- Fractional weight $\sum_{i \in \mathcal{I}} w_i x_i$ of a vector $x \in \mathbb{R}^n$. -/
@[expose] def lpWeight (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (I.weight i : ℝ) * x i

theorem lpWeight_def (x : Fin n → ℝ) :
    I.lpWeight x = ∑ i : Fin n, (I.weight i : ℝ) * x i := by
  unfold lpWeight; rfl

/-- Left-hand side $\sum_{i \in \mathcal{I}_c} x_i -
\sum_{i \in \mathcal{I} \setminus \mathcal{I}_c} x_i$ of the color constraint for color
$c \in \mathcal{C}$. -/
@[expose] def lpColorSlack (x : Fin n → ℝ) (c : Fin m) : ℝ :=
  (∑ i ∈ I.colorClass c, x i) - (∑ i ∈ Finset.univ \ I.colorClass c, x i)

theorem lpColorSlack_def (x : Fin n → ℝ) (c : Fin m) :
    I.lpColorSlack x c =
      (∑ i ∈ I.colorClass c, x i) - (∑ i ∈ Finset.univ \ I.colorClass c, x i) := by
  unfold lpColorSlack; rfl

theorem lpColorSlack_eq_sum_ite (x : Fin n → ℝ) (c : Fin m) :
    I.lpColorSlack x c = ∑ i : Fin n, (if I.color i = c then (1 : ℝ) else -1) * x i := by
  rw [lpColorSlack_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ I.color i = c)
    (fun i : Fin n ↦ (if I.color i = c then (1 : ℝ) else -1) * x i)
  have h1 : Finset.univ.filter (fun i : Fin n ↦ I.color i = c) = I.colorClass c := by
    ext i
    simp [mem_colorClass_iff]
  have h2 : Finset.univ.filter (fun i : Fin n ↦ ¬ I.color i = c) =
      Finset.univ \ I.colorClass c := by
    ext i
    simp [mem_colorClass_iff]
  rw [h1, h2] at hsplit
  have hs1 : ∑ i ∈ I.colorClass c, (if I.color i = c then (1 : ℝ) else -1) * x i =
      ∑ i ∈ I.colorClass c, x i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hc : I.color i = c := I.mem_colorClass_iff.mp hi
    simp [hc]
  have hs2 : ∑ i ∈ Finset.univ \ I.colorClass c,
      (if I.color i = c then (1 : ℝ) else -1) * x i =
      -(∑ i ∈ Finset.univ \ I.colorClass c, x i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hc : I.color i ≠ c := fun h ↦ (Finset.mem_sdiff.mp hi).2 (I.mem_colorClass_iff.mpr h)
    simp [hc]
  linarith

/-- Linear programming objective $\sum_{i \in \mathcal{I}} p_i x_i$. -/
@[expose] def lpObj (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (I.profit i : ℝ) * x i

theorem lpObj_def (x : Fin n → ℝ) :
    I.lpObj x = ∑ i : Fin n, (I.profit i : ℝ) * x i := by
  unfold lpObj; rfl

/-- Feasibility of $x \in \mathbb{R}^n$ for the LP relaxation $\mathrm{LP_{Col}}$:
$x_i \in [0, 1]$ for all $i$, $\sum_{i \in \mathcal{I}} w_i x_i \le b$, and
$\sum_{i \in \mathcal{I}_c} x_i - \sum_{i \in \mathcal{I} \setminus \mathcal{I}_c} x_i \le 1$
for all $c \in \mathcal{C}$. -/
@[expose] def IsLPFeasible (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
    I.lpWeight x ≤ (I.capacity : ℝ) ∧
    ∀ c : Fin m, I.lpColorSlack x c ≤ 1

theorem isLPFeasible_iff {x : Fin n → ℝ} :
    I.IsLPFeasible x ↔
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
      I.lpWeight x ≤ (I.capacity : ℝ) ∧
      ∀ c : Fin m, I.lpColorSlack x c ≤ 1 := Iff.rfl

/-- The polytope of feasible solutions to $\mathrm{LP_{Col}}$. -/
@[expose] def lpFeasibleSet : Set (Fin n → ℝ) :=
  {x | I.IsLPFeasible x}

theorem lpFeasibleSet_def : I.lpFeasibleSet = {x | I.IsLPFeasible x} := rfl

theorem zero_isLPFeasible : I.IsLPFeasible 0 := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · simp [lpWeight, le_of_lt (Int.cast_pos.mpr I.capacity_pos)]
  · intro c
    simp [lpColorSlack]

theorem lpFeasibleSet_nonempty : I.lpFeasibleSet.Nonempty :=
  ⟨0, I.zero_isLPFeasible⟩

/-- Characteristic vector $\mathbf{1}_S \in \{0, 1\}^n$ of a subset $S \subseteq \mathcal{I}$. -/
@[expose] def indicatorVec (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

theorem indicatorVec_def (S : Finset (Fin n)) :
    indicatorVec S = fun i ↦ if i ∈ S then 1 else 0 := rfl

theorem indicatorVec_apply (S : Finset (Fin n)) (i : Fin n) :
    indicatorVec S i = if i ∈ S then 1 else 0 := by
  unfold indicatorVec; rfl

theorem lpWeight_indicatorVec (S : Finset (Fin n)) :
    I.lpWeight (indicatorVec S) = (I.totalWeight S : ℝ) := by
  rw [lpWeight_def, totalWeight_def, Int.cast_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [indicatorVec_apply, hi]
  · intro i _ hi
    simp [indicatorVec_apply, hi]

theorem lpObj_indicatorVec (S : Finset (Fin n)) :
    I.lpObj (indicatorVec S) = (I.totalProfit S : ℝ) := by
  rw [lpObj_def, totalProfit_def, Int.cast_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [indicatorVec_apply, hi]
  · intro i _ hi
    simp [indicatorVec_apply, hi]

theorem lpColorSlack_indicatorVec (S : Finset (Fin n)) (c : Fin m) :
    I.lpColorSlack (indicatorVec S) c =
      (I.colorCount S c : ℝ) - ((S \ I.colorClass c).card : ℝ) := by
  rw [lpColorSlack_def]
  have h1 : ∑ i ∈ I.colorClass c, indicatorVec S i = (I.colorCount S c : ℝ) := by
    simp only [indicatorVec_apply, Finset.sum_boole, colorCount_def]
    congr 2
    ext i
    simp [and_comm]
  have h2 : ∑ i ∈ Finset.univ \ I.colorClass c, indicatorVec S i =
      ((S \ I.colorClass c).card : ℝ) := by
    simp only [indicatorVec_apply, Finset.sum_boole]
    congr 2
    ext i
    simp [and_comm]
  rw [h1, h2]

theorem indicatorVec_isLPFeasible {S : Finset (Fin n)} (hS : I.IsFeasible S) :
    I.IsLPFeasible (indicatorVec S) := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · simp only [indicatorVec_apply]
    split_ifs <;> norm_num
  · rw [I.lpWeight_indicatorVec]
    exact Int.cast_le.mpr hS.1
  · intro c
    rw [I.lpColorSlack_indicatorVec]
    have hc : I.colorCount S c ≤ (S \ I.colorClass c).card + 1 :=
      (I.isColorFeasible_iff_forall_colorCount S).mp hS.2 c
    have hc_real : (I.colorCount S c : ℝ) ≤ ((S \ I.colorClass c).card : ℝ) + 1 := by
      exact_mod_cast hc
    linarith

theorem continuous_lpWeight : Continuous I.lpWeight := by
  unfold lpWeight
  fun_prop

theorem continuous_lpColorSlack (c : Fin m) : Continuous fun x ↦ I.lpColorSlack x c := by
  simp_rw [I.lpColorSlack_eq_sum_ite]
  fun_prop

theorem continuous_lpObj : Continuous I.lpObj := by
  unfold lpObj
  fun_prop

theorem isCompact_lpFeasibleSet : IsCompact I.lpFeasibleSet := by
  have heq : I.lpFeasibleSet =
      ((Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) ∩
        {x : Fin n → ℝ | I.lpWeight x ≤ (I.capacity : ℝ)}) ∩
        ⋂ c : Fin m, {x : Fin n → ℝ | I.lpColorSlack x c ≤ 1} := by
    ext x
    simp [lpFeasibleSet, isLPFeasible_iff, Pi.le_def, forall_and, and_assoc]
  rw [heq]
  have hbox : IsCompact (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcap : IsClosed {x : Fin n → ℝ | I.lpWeight x ≤ (I.capacity : ℝ)} :=
    isClosed_le I.continuous_lpWeight continuous_const
  have hcol : IsClosed (⋂ c : Fin m, {x : Fin n → ℝ | I.lpColorSlack x c ≤ 1}) :=
    isClosed_iInter fun c ↦ isClosed_le (I.continuous_lpColorSlack c) continuous_const
  exact (hbox.inter_right hcap).inter_right hcol

/-- A vector $x^\ast \in \mathbb{R}^n$ is an optimal solution to $\mathrm{LP_{Col}}$ if it is
LP-feasible and maximizes $\sum_{i \in \mathcal{I}} p_i x_i$ over all LP-feasible vectors. -/
@[expose] def IsOptimalLPSolution (x : Fin n → ℝ) : Prop :=
  I.IsLPFeasible x ∧ ∀ y : Fin n → ℝ, I.IsLPFeasible y → I.lpObj y ≤ I.lpObj x

theorem isOptimalLPSolution_iff {x : Fin n → ℝ} :
    I.IsOptimalLPSolution x ↔
      I.IsLPFeasible x ∧ ∀ y : Fin n → ℝ, I.IsLPFeasible y → I.lpObj y ≤ I.lpObj x := Iff.rfl

theorem exists_isOptimalLPSolution : ∃ x : Fin n → ℝ, I.IsOptimalLPSolution x := by
  obtain ⟨x, hx_mem, hx_max⟩ :=
    I.isCompact_lpFeasibleSet.exists_isMaxOn I.lpFeasibleSet_nonempty
      I.continuous_lpObj.continuousOn
  exact ⟨x, hx_mem, fun y hy ↦ hx_max hy⟩

/-- Optimal value $z_{\mathrm{LP}} = \max \{ \sum_{i \in \mathcal{I}} p_i x_i : x \text{ feasible
for } \mathrm{LP_{Col}} \}$ of the linear programming relaxation. -/
@[expose] noncomputable def lpRelaxationOpt : ℝ :=
  sSup (I.lpObj '' I.lpFeasibleSet)

theorem lpRelaxationOpt_def :
    I.lpRelaxationOpt = sSup (I.lpObj '' I.lpFeasibleSet) := rfl

theorem IsOptimalLPSolution.lpObj_eq_lpRelaxationOpt {x : Fin n → ℝ}
    (hx : I.IsOptimalLPSolution x) : I.lpObj x = I.lpRelaxationOpt := by
  apply le_antisymm
  · apply le_csSup
    · refine ⟨I.lpObj x, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hx.2 y hy
    · exact ⟨x, hx.1, rfl⟩
  · apply csSup_le (I.lpFeasibleSet_nonempty.image _)
    rintro _ ⟨y, hy, rfl⟩
    exact hx.2 y hy

theorem lpObj_le_lpRelaxationOpt {x : Fin n → ℝ} (hx : I.IsLPFeasible x) :
    I.lpObj x ≤ I.lpRelaxationOpt := by
  obtain ⟨x', hx'⟩ := I.exists_isOptimalLPSolution
  rw [← hx'.lpObj_eq_lpRelaxationOpt]
  exact hx'.2 x hx

/-- Since $\mathrm{LP_{Col}}$ relaxes $\mathrm{ColKP}$, we have
$\mathrm{OPT} \le z_{\mathrm{LP}}$. -/
theorem opt_le_lpRelaxationOpt : (I.opt : ℝ) ≤ I.lpRelaxationOpt := by
  obtain ⟨S, hS_feas, hS_opt⟩ := I.exists_isOptimal
  rw [← hS_opt, ← I.lpObj_indicatorVec S]
  exact I.lpObj_le_lpRelaxationOpt (I.indicatorVec_isLPFeasible hS_feas)

/-! ### Basic Feasible Solutions and Fractionality Bound (`\le 2` fractional variables) -/

/-- Set of active constraint normal vectors at $x \in \mathbb{R}^n$ in $\mathrm{LP_{Col}}$:
coordinate unit vectors $e_i$ for tight bounds $x_i \in \{0, 1\}$, the weight vector $w$ when
$\sum_i w_i x_i = b$, and color incidence vectors $\mathbf{1}_{\mathcal{I}_c} -
\mathbf{1}_{\mathcal{I} \setminus \mathcal{I}_c}$ for tight color constraints. -/
@[expose] def activeNormalSet (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {v | (∃ i : Fin n, (x i = 0 ∨ x i = 1) ∧ v = Pi.single i 1) ∨
       (I.lpWeight x = (I.capacity : ℝ) ∧ v = fun i ↦ (I.weight i : ℝ)) ∨
       (∃ c : Fin m, I.lpColorSlack x c = 1 ∧
         v = fun i ↦ if I.color i = c then (1 : ℝ) else -1)}

/-- A point $x \in \mathbb{R}^n$ is a *basic feasible solution* (extreme point) of
$\mathrm{LP_{Col}}$ if it is LP-feasible and its active constraint normal vectors span
$\mathbb{R}^n$ (equivalently, contain $n$ linearly independent active constraints). -/
@[expose] def IsBasicLPFeasible (x : Fin n → ℝ) : Prop :=
  I.IsLPFeasible x ∧ Submodule.span ℝ (I.activeNormalSet x) = ⊤

theorem isBasicLPFeasible_iff {x : Fin n → ℝ} :
    I.IsBasicLPFeasible x ↔
      I.IsLPFeasible x ∧ Submodule.span ℝ (I.activeNormalSet x) = ⊤ := Iff.rfl

/-- At most one color constraint can be active (equal to $1$) at any LP-feasible point $x$. -/
theorem lpColorSlack_eq_one_unique {x : Fin n → ℝ} (hx : I.IsLPFeasible x)
    {c₁ c₂ : Fin m} (h₁ : I.lpColorSlack x c₁ = 1) (h₂ : I.lpColorSlack x c₂ = 1) :
    c₁ = c₂ := by
  by_contra hne
  have hsum : I.lpColorSlack x c₁ + I.lpColorSlack x c₂ ≤ 0 := by
    rw [I.lpColorSlack_eq_sum_ite, I.lpColorSlack_eq_sum_ite, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hxi : 0 ≤ x i := (hx.1 i).1
    by_cases hc1 : I.color i = c₁
    · simp [hc1, hne]
    · by_cases hc2 : I.color i = c₂
      · simp [hc2, Ne.symm hne]
      · simp [hc1, hc2]
        linarith
  linarith

/-- Every basic feasible solution $x$ to $\mathrm{LP_{Col}}$ has at most two fractional variables
$i \in \mathcal{I}$ with $0 < x_i < 1$. -/
theorem IsBasicLPFeasible.fractional_card_le_two {x : Fin n → ℝ}
    (hx : I.IsBasicLPFeasible x) :
    (Finset.univ.filter fun i : Fin n ↦ 0 < x i ∧ x i < 1).card ≤ 2 := by
  classical
  let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < x i ∧ x i < 1
  let S_bound : Finset (Fin n → ℝ) := (Finset.univ \ F).image fun i : Fin n ↦ Pi.single i (1 : ℝ)
  let S_cap : Finset (Fin n → ℝ) :=
    if I.lpWeight x = (I.capacity : ℝ) then {fun i : Fin n ↦ (I.weight i : ℝ)} else ∅
  let S_col : Finset (Fin n → ℝ) :=
    if h : ∃ c : Fin m, I.lpColorSlack x c = 1 then
      {fun i : Fin n ↦ if I.color i = Classical.choose h then (1 : ℝ) else -1}
    else ∅
  let G : Finset (Fin n → ℝ) := S_bound ∪ S_cap ∪ S_col
  have hsub : I.activeNormalSet x ⊆ (G : Set (Fin n → ℝ)) := by
    intro v hv
    simp only [Finset.mem_coe, G, S_bound, S_cap, S_col, Finset.mem_union]
    rcases hv with ⟨i, hi_eq, rfl⟩ | ⟨hcap, rfl⟩ | ⟨c, hcol, rfl⟩
    · left; left
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, F, Finset.mem_filter]
      rcases hi_eq with h0 | h1 <;> intro h <;> linarith
    · left; right
      simp [hcap]
    · right
      have hex : ∃ c' : Fin m, I.lpColorSlack x c' = 1 := ⟨c, hcol⟩
      have hceq : c = Classical.choose hex :=
        I.lpColorSlack_eq_one_unique hx.1 hcol (Classical.choose_spec hex)
      simp [hex, hceq]
  have hspan : Submodule.span ℝ (G : Set (Fin n → ℝ)) = ⊤ :=
    top_unique (hx.2 ▸ Submodule.span_mono hsub)
  have hfin : Module.finrank ℝ (Fin n → ℝ) ≤ G.card := by
    have h1 := finrank_span_le_card (R := ℝ) (G : Set (Fin n → ℝ))
    rw [hspan, finrank_top] at h1
    simpa using h1
  have hfin_eq : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hG_card : G.card ≤ S_bound.card + S_cap.card + S_col.card := by
    calc G.card ≤ (S_bound ∪ S_cap).card + S_col.card := Finset.card_union_le _ _
      _ ≤ S_bound.card + S_cap.card + S_col.card := by
          gcongr
          exact Finset.card_union_le _ _
  have hbound_card : S_bound.card ≤ (Finset.univ \ F).card := Finset.card_image_le
  have hsdiff : (Finset.univ \ F).card + F.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)
    simpa using h
  have hcap_card : S_cap.card ≤ 1 := by
    dsimp [S_cap]
    split_ifs <;> simp
  have hcol_card : S_col.card ≤ 1 := by
    dsimp [S_col]
    split_ifs <;> simp
  change F.card ≤ 2
  omega

private def lexOptimalSet (I : ColoredKnapsack n m) : ℕ → Set (Fin n → ℝ)
  | 0 => {x ∈ I.lpFeasibleSet | ∀ y ∈ I.lpFeasibleSet, I.lpObj y ≤ I.lpObj x}
  | k + 1 =>
    if hk : k < n then
      {x ∈ I.lexOptimalSet k | ∀ y ∈ I.lexOptimalSet k, y ⟨k, hk⟩ ≤ x ⟨k, hk⟩}
    else I.lexOptimalSet k

/-- Existence of an optimal basic feasible solution to $\mathrm{LP_{Col}}$, proved from compactness
of the feasible polytope and lexicographic coordinate maximization. -/
theorem exists_optimal_basic_lp :
    ∃ x : Fin n → ℝ, I.IsOptimalLPSolution x ∧ I.IsBasicLPFeasible x := by
  have hlex_props : ∀ k : ℕ, IsCompact (I.lexOptimalSet k) ∧ (I.lexOptimalSet k).Nonempty := by
    intro k
    induction k with
    | zero =>
      have hclosed : IsClosed (I.lexOptimalSet 0) := by
        have heq : I.lexOptimalSet 0 =
            I.lpFeasibleSet ∩ ⋂ y ∈ I.lpFeasibleSet, {x : Fin n → ℝ | I.lpObj y ≤ I.lpObj x} := by
          ext x
          simp [lexOptimalSet]
        rw [heq]
        refine I.isCompact_lpFeasibleSet.isClosed.inter ?_
        refine isClosed_biInter fun y _ ↦ ?_
        exact isClosed_le continuous_const I.continuous_lpObj
      have hne : (I.lexOptimalSet 0).Nonempty := by
        obtain ⟨x, hx_opt⟩ := I.exists_isOptimalLPSolution
        exact ⟨x, hx_opt.1, fun y hy ↦ hx_opt.2 y hy⟩
      refine ⟨I.isCompact_lpFeasibleSet.of_isClosed_subset hclosed (fun x hx ↦ hx.1), hne⟩
    | succ k ih =>
      simp only [lexOptimalSet]
      split_ifs with hk
      · obtain ⟨x, hx_mem, hx_max⟩ :=
          ih.1.exists_isMaxOn ih.2 (continuous_apply ⟨k, hk⟩).continuousOn
        have hclosed : IsClosed {x ∈ I.lexOptimalSet k |
            ∀ y ∈ I.lexOptimalSet k, y ⟨k, hk⟩ ≤ x ⟨k, hk⟩} := by
          have heq : {x ∈ I.lexOptimalSet k |
              ∀ y ∈ I.lexOptimalSet k, y ⟨k, hk⟩ ≤ x ⟨k, hk⟩} =
              I.lexOptimalSet k ∩
                ⋂ y ∈ I.lexOptimalSet k, {x : Fin n → ℝ | y ⟨k, hk⟩ ≤ x ⟨k, hk⟩} := by
            ext x
            simp
          rw [heq]
          refine ih.1.isClosed.inter ?_
          refine isClosed_biInter fun y _ ↦ ?_
          exact isClosed_le (f := fun _ : Fin n → ℝ ↦ y ⟨k, hk⟩) continuous_const
            (continuous_apply (⟨k, hk⟩ : Fin n))
        refine ⟨ih.1.of_isClosed_subset hclosed (fun x hx ↦ hx.1), ?_⟩
        exact ⟨x, hx_mem, fun y hy ↦ hx_max hy⟩
      · exact ih
  have hlex_mono : ∀ k : ℕ, I.lexOptimalSet (k + 1) ⊆ I.lexOptimalSet k := by
    intro k x hx
    simp only [lexOptimalSet] at hx
    split_ifs at hx with hk
    · exact hx.1
    · exact hx
  have hlex_sub_zero : ∀ k : ℕ, I.lexOptimalSet k ⊆ I.lexOptimalSet 0 := by
    intro k
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih => exact Set.Subset.trans (hlex_mono k) ih
  obtain ⟨x, hx_n⟩ := (hlex_props n).2
  have hx_0 : x ∈ I.lexOptimalSet 0 := hlex_sub_zero n hx_n
  simp only [lexOptimalSet, Set.mem_ofPred_eq] at hx_0
  refine ⟨x, ⟨hx_0.1, fun y hy ↦ hx_0.2 y hy⟩, hx_0.1, ?_⟩
  by_contra hnot_top
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (I.activeNormalSet x)
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  have hW'_ne_bot : W' ≠ ⊥ := by
    intro hbot
    apply hnot_top
    have htop := hcompl.sup_eq_top
    rw [hbot, sup_bot_eq] at htop
    exact htop
  obtain ⟨w0, hw0_mem, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne_bot
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, w0 i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw0_ne (funext hall)
  let projW' : (Fin n → ℝ) →ₗ[ℝ] W' := Submodule.projectionOnto W' W hcompl.symm
  let coord : W' →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ u.1 i0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := coord.comp projW'
  have hf_zero : ∀ v ∈ I.activeNormalSet x, f v = 0 := by
    intro v hv
    have hvW : v ∈ W := Submodule.subset_span hv
    have hp : projW' v = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨v, hvW⟩
    simp [f, hp]
  have hfw0 : f w0 ≠ 0 := by
    have hp : projW' w0 = ⟨w0, hw0_mem⟩ :=
      Submodule.projectionOnto_apply_left hcompl.symm ⟨w0, hw0_mem⟩
    simp [f, coord, hp, hi0]
  let d0 : Fin n → ℝ := fun i ↦ f (Pi.single i 1)
  have hf_dot : ∀ v : Fin n → ℝ, f v = ∑ i : Fin n, v i * d0 i := by
    intro v
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hd0_ne : d0 ≠ 0 := by
    intro h0
    apply hfw0
    rw [hf_dot]
    simp [h0]
  have hex_pos : ∃ k : ℕ, ∃ hk : k < n, d0 ⟨k, hk⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hd0_ne
    ext i
    exact hall i.val i.isLt
  classical
  let k0 : ℕ := Nat.find hex_pos
  have hk0_spec : ∃ hk : k0 < n, d0 ⟨k0, hk⟩ ≠ 0 := Nat.find_spec hex_pos
  obtain ⟨hk0, hd0_k0⟩ := hk0_spec
  have hk0_min : ∀ k : ℕ, k < k0 → ∀ hk : k < n, d0 ⟨k, hk⟩ = 0 := by
    intro k hlt hk
    by_contra hne
    exact Nat.find_min hex_pos hlt ⟨hk, hne⟩
  let sgn : ℝ := if 0 < d0 ⟨k0, hk0⟩ then 1 else -1
  let d : Fin n → ℝ := sgn • d0
  have hd_dot : ∀ v ∈ I.activeNormalSet x, ∑ i : Fin n, v i * d i = 0 := by
    intro v hv
    have h1 : ∑ i : Fin n, v i * d i = sgn * ∑ i : Fin n, v i * d0 i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [d, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, ← hf_dot v, hf_zero v hv, mul_zero]
  have hd_k0_pos : 0 < d ⟨k0, hk0⟩ := by
    dsimp [d, sgn, Pi.smul_apply, smul_eq_mul]
    split_ifs with hpos
    · linarith
    · have hneg : d0 ⟨k0, hk0⟩ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hd0_k0
      linarith
  have hd_lt_k0 : ∀ k : ℕ, k < k0 → ∀ hk : k < n, d ⟨k, hk⟩ = 0 := by
    intro k hlt hk
    simp [d, Pi.smul_apply, smul_eq_mul, hk0_min k hlt hk]
  -- Choose a positive step `t > 0` keeping `x + t • d` and `x - t • d` LP-feasible.
  let boundCand : Fin n → ℝ := fun i ↦
    if x i = 0 ∨ x i = 1 then 1 else min (x i / (|d i| + 1)) ((1 - x i) / (|d i| + 1))
  let capCand : ℝ :=
    if I.lpWeight x = (I.capacity : ℝ) then 1
    else ((I.capacity : ℝ) - I.lpWeight x) / (|I.lpWeight d| + 1)
  let colCand : Fin m → ℝ := fun c ↦
    if I.lpColorSlack x c = 1 then 1
    else (1 - I.lpColorSlack x c) / (|I.lpColorSlack d c| + 1)
  let allCands : Finset ℝ :=
    {1} ∪ (Finset.univ.image boundCand) ∪ {capCand} ∪ (Finset.univ.image colCand)
  have hallCands_ne : allCands.Nonempty := ⟨1, by simp [allCands]⟩
  let t : ℝ := allCands.min' hallCands_ne
  have ht_pos : 0 < t := by
    rw [Finset.lt_min'_iff]
    intro r hr
    simp only [allCands, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hr
    rcases hr with ((rfl | ⟨i, rfl⟩) | rfl) | ⟨c, rfl⟩
    · exact zero_lt_one
    · dsimp [boundCand]
      split_ifs with h01
      · exact zero_lt_one
      · push Not at h01
        have hx0 : 0 < x i := lt_of_le_of_ne (hx_0.1.1 i).1 (Ne.symm h01.1)
        have hx1 : x i < 1 := lt_of_le_of_ne (hx_0.1.1 i).2 h01.2
        have hden : 0 < |d i| + 1 := by positivity
        exact lt_min (div_pos hx0 hden) (div_pos (sub_pos.mpr hx1) hden)
    · dsimp [capCand]
      split_ifs with hcap
      · exact zero_lt_one
      · have hlt : I.lpWeight x < (I.capacity : ℝ) := lt_of_le_of_ne hx_0.1.2.1 hcap
        have hden : 0 < |I.lpWeight d| + 1 := by positivity
        exact div_pos (sub_pos.mpr hlt) hden
    · dsimp [colCand]
      split_ifs with hcol
      · exact zero_lt_one
      · have hlt : I.lpColorSlack x c < 1 := lt_of_le_of_ne (hx_0.1.2.2 c) hcol
        have hden : 0 < |I.lpColorSlack d c| + 1 := by positivity
        exact div_pos (sub_pos.mpr hlt) hden
  have hstep_feas : ∀ s : ℝ, |s| ≤ t → I.IsLPFeasible (x + s • d) := by
    intro s hs_abs
    have hs_nonneg : 0 ≤ |s| := abs_nonneg s
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · by_cases h01 : x i = 0 ∨ x i = 1
      · have hv_mem : Pi.single i (1 : ℝ) ∈ I.activeNormalSet x := Or.inl ⟨i, h01, rfl⟩
        have hdi : d i = 0 := by
          have h := hd_dot _ hv_mem
          simpa [Pi.single_apply] using h
        rcases h01 with h0 | h1
        · simp [h0, hdi]
        · simp [h1, hdi]
      · have ht_le : t ≤ boundCand i :=
          Finset.min'_le _ _ (by simp [allCands])
        have hbc : boundCand i = min (x i / (|d i| + 1)) ((1 - x i) / (|d i| + 1)) := by
          simp [boundCand, h01]
        rw [hbc] at ht_le
        have hden : 0 < |d i| + 1 := by positivity
        have hs1 : |s| * (|d i| + 1) ≤ x i :=
          (le_div_iff₀ hden).mp (le_trans hs_abs (le_trans ht_le (min_le_left _ _)))
        have hs2 : |s| * (|d i| + 1) ≤ 1 - x i :=
          (le_div_iff₀ hden).mp (le_trans hs_abs (le_trans ht_le (min_le_right _ _)))
        have hprod : |s * d i| ≤ |s| * (|d i| + 1) := by
          rw [abs_mul]
          nlinarith [abs_nonneg (d i)]
        have hbounds := abs_le.mp (le_trans hprod hs1)
        have hbounds2 := abs_le.mp (le_trans hprod hs2)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨by linarith, by linarith⟩
    · have hlin : I.lpWeight (x + s • d) = I.lpWeight x + s * I.lpWeight d := by
        simp only [lpWeight_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlin]
      by_cases hcap : I.lpWeight x = (I.capacity : ℝ)
      · have hv_mem : (fun i : Fin n ↦ (I.weight i : ℝ)) ∈ I.activeNormalSet x :=
          Or.inr (Or.inl ⟨hcap, rfl⟩)
        have hwd : I.lpWeight d = 0 := hd_dot _ hv_mem
        rw [hcap, hwd, mul_zero, add_zero]
      · have ht_le : t ≤ capCand :=
          Finset.min'_le _ _ (by simp [allCands])
        have hcc : capCand = ((I.capacity : ℝ) - I.lpWeight x) / (|I.lpWeight d| + 1) := by
          simp [capCand, hcap]
        rw [hcc] at ht_le
        have hden : 0 < |I.lpWeight d| + 1 := by positivity
        have hs1 : |s| * (|I.lpWeight d| + 1) ≤ (I.capacity : ℝ) - I.lpWeight x :=
          (le_div_iff₀ hden).mp (le_trans hs_abs ht_le)
        have hprod : s * I.lpWeight d ≤ |s| * (|I.lpWeight d| + 1) := by
          have h1 : s * I.lpWeight d ≤ |s * I.lpWeight d| := le_abs_self _
          rw [abs_mul] at h1
          nlinarith [abs_nonneg (I.lpWeight d)]
        linarith
    · intro c
      have hlin : I.lpColorSlack (x + s • d) c = I.lpColorSlack x c + s * I.lpColorSlack d c := by
        simp only [I.lpColorSlack_eq_sum_ite, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlin]
      by_cases hcol : I.lpColorSlack x c = 1
      · have hv_mem : (fun i : Fin n ↦ if I.color i = c then (1 : ℝ) else -1) ∈
            I.activeNormalSet x := Or.inr (Or.inr ⟨c, hcol, rfl⟩)
        have hcd : I.lpColorSlack d c = 0 := by
          rw [I.lpColorSlack_eq_sum_ite]
          exact hd_dot _ hv_mem
        rw [hcol, hcd, mul_zero, add_zero]
      · have ht_le : t ≤ colCand c :=
          Finset.min'_le _ _ (by simp [allCands])
        have hcc : colCand c = (1 - I.lpColorSlack x c) / (|I.lpColorSlack d c| + 1) := by
          simp [colCand, hcol]
        rw [hcc] at ht_le
        have hden : 0 < |I.lpColorSlack d c| + 1 := by positivity
        have hs1 : |s| * (|I.lpColorSlack d c| + 1) ≤ 1 - I.lpColorSlack x c :=
          (le_div_iff₀ hden).mp (le_trans hs_abs ht_le)
        have hprod : s * I.lpColorSlack d c ≤ |s| * (|I.lpColorSlack d c| + 1) := by
          have h1 : s * I.lpColorSlack d c ≤ |s * I.lpColorSlack d c| := le_abs_self _
          rw [abs_mul] at h1
          nlinarith [abs_nonneg (I.lpColorSlack d c)]
        linarith
  have hplus_feas : I.IsLPFeasible (x + t • d) := hstep_feas t (by rw [abs_of_pos ht_pos])
  have hminus_feas : I.IsLPFeasible (x + (-t) • d) :=
    hstep_feas (-t) (by rw [abs_neg, abs_of_pos ht_pos])
  have hobj_lin : ∀ s : ℝ, I.lpObj (x + s • d) = I.lpObj x + s * I.lpObj d := by
    intro s
    simp only [lpObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hobj_plus : I.lpObj (x + t • d) ≤ I.lpObj x := hx_0.2 _ hplus_feas
  have hobj_minus : I.lpObj (x + (-t) • d) ≤ I.lpObj x := hx_0.2 _ hminus_feas
  rw [hobj_lin t] at hobj_plus
  rw [hobj_lin (-t)] at hobj_minus
  have hobj_d : I.lpObj d = 0 := by nlinarith
  have hplus_lex0 : x + t • d ∈ I.lexOptimalSet 0 := by
    refine ⟨hplus_feas, fun y hy ↦ ?_⟩
    rw [hobj_lin t, hobj_d, mul_zero, add_zero]
    exact hx_0.2 y hy
  have hlex_antitone : ∀ a b : ℕ, a ≤ b → I.lexOptimalSet b ⊆ I.lexOptimalSet a := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha
      exact Set.Subset.rfl
    | succ b ih =>
      rcases Nat.of_le_succ hab with hle | rfl
      · exact Set.Subset.trans (hlex_mono b) (ih hle)
      · exact Set.Subset.rfl
  have hplus_lex : ∀ k : ℕ, k ≤ k0 → x + t • d ∈ I.lexOptimalSet k := by
    intro k
    induction k with
    | zero => intro _; exact hplus_lex0
    | succ k ih =>
      intro hle
      have hk_lt_k0 : k < k0 := Nat.lt_of_succ_le hle
      have hk_lt_n : k < n := lt_trans hk_lt_k0 hk0
      simp only [lexOptimalSet, hk_lt_n, ↓reduceDIte]
      refine ⟨ih (le_of_lt hk_lt_k0), fun y hy ↦ ?_⟩
      have hx_succ : x ∈ I.lexOptimalSet (k + 1) :=
        hlex_antitone (k + 1) n (Nat.succ_le_of_lt hk_lt_n) hx_n
      simp only [lexOptimalSet, hk_lt_n, ↓reduceDIte] at hx_succ
      have hcoord_eq : (x + t • d) ⟨k, hk_lt_n⟩ = x ⟨k, hk_lt_n⟩ := by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd_lt_k0 k hk_lt_k0 hk_lt_n]
      rw [hcoord_eq]
      exact hx_succ.2 y hy
  have hx_k0_succ : x ∈ I.lexOptimalSet (k0 + 1) :=
    hlex_antitone (k0 + 1) n (Nat.succ_le_of_lt hk0) hx_n
  simp only [lexOptimalSet, hk0, ↓reduceDIte] at hx_k0_succ
  have hcontra := hx_k0_succ.2 (x + t • d) (hplus_lex k0 le_rfl)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcontra
  nlinarith

end ColoredKnapsack

end Papers.arxiv_2609_17713
