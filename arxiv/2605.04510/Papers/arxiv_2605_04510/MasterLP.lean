module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonard Boussioux, Alexandre Jacquillat,
   Ryne Reger, Jacob Wachspress, "Predictive and Prescriptive AI toward Optimizing Wildfire
   Suppression", arXiv:2605.04510 (v2), https://arxiv.org/abs/2605.04510v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2605_04510.Branching
public import Papers.arxiv_2605_04510.ColumnGeneration
public import Papers.arxiv_2605_04510.CuttingPlanes

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compact Primal Extraction, Fourier-Motzkin Duality, and Exact RMP LP/IP Solvers

Formalizes compact primal extraction (`argminPrimal`, `pickBetterPrimal`), self-contained
Fourier-Motzkin feasibility and linear programming strong duality over `ℝ`, weak duality and
Farkas dual-ray certificates for the robust-cut-augmented restricted master problem, and exact
restricted-master cut LP and IP solvers (`solveRmpCutLP`, `solveRmpIP`) for
`arXiv:2605.04510v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04510.continuous_finset_sum`,
  `Papers.arxiv_2605_04510.isClosed_forall`,
  `Papers.arxiv_2605_04510.continuous_primalZ`,
  `Papers.arxiv_2605_04510.continuous_primalY`,
  `Papers.arxiv_2605_04510.continuous_setPartitionObj`,
  `Papers.arxiv_2605_04510.isCompact_setPartitionLP_inter`,
  `Papers.arxiv_2605_04510.argminPrimal`,
  `Papers.arxiv_2605_04510.argminPrimal_spec`,
  `Papers.arxiv_2605_04510.pickBetterPrimal`,
  `Papers.arxiv_2605_04510.pickBetterPrimal_spec`
- `Papers.arxiv_2605_04510.fourier_motzkin_farkas`,
  `Papers.arxiv_2605_04510.mixed_lp_farkas`,
  `Papers.arxiv_2605_04510.mixed_lp_strong_duality_of_bddBelow`
- `Papers.arxiv_2605_04510.IsRmpCutLPFeasible`,
  `Papers.arxiv_2605_04510.IsRmpIPFeasible`,
  `Papers.arxiv_2605_04510.cutCrewReducedCost`,
  `Papers.arxiv_2605_04510.cutFireReducedCost`,
  `Papers.arxiv_2605_04510.IsRmpCutDualFeasible`,
  `Papers.arxiv_2605_04510.IsRmpCutDualRay`,
  `Papers.arxiv_2605_04510.cutReducedCost_lagrangian_identity`,
  `Papers.arxiv_2605_04510.rmpCut_weak_duality`,
  `Papers.arxiv_2605_04510.rmpCut_infeasible_of_dual_ray`,
  `Papers.arxiv_2605_04510.RmpCutOptSol`,
  `Papers.arxiv_2605_04510.RmpCutDualRayWitness`,
  `Papers.arxiv_2605_04510.solveRmpCutLP`,
  `Papers.arxiv_2605_04510.solveRmpIP`,
  `Papers.arxiv_2605_04510.solveRmpIP_spec`

## Source correspondence

Corresponds to the restricted master LP/IP subproblem solves and dual-variable / Farkas ray
extraction used across Sections 5.1–5.5 and Algorithms 1–2 and 7 of
`main.tex` (`arXiv:2605.04510v2`).

## Formalization notes

All LP feasibility, Farkas dual-ray certificates, and strong duality theorems are proved
directly over `ℝ` via Fourier-Motzkin elimination and Tychonoff compactness under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), without external LP solver axioms.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. Compactness of Constrained LP Polytopes and Exact Primal Extraction -/

section CompactPrimal
variable {X ι : Type*} [TopologicalSpace X]

/-- Finite sums of continuous real-valued functions on a topological space are continuous. -/
theorem continuous_finset_sum (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- An arbitrary intersection of closed predicates is closed. -/
theorem isClosed_forall {ι' : Sort*} {P : ι' → X → Prop} (h : ∀ i, IsClosed {x | P i x}) :
    IsClosed {x | ∀ i, P i x} :=
  (show {x | ∀ i, P i x} = ⋂ i, {x | P i x} from by ext; simp) ▸ isClosed_iInter h
end CompactPrimal

section PrimalMinimizer
variable {T J : ℕ} {G : Type*} (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)

/-- Continuity of the crew route weight coordinate `x.1 j p` on `PrimalSolution`. -/
theorem continuous_primalZ (j : Fin J) (p : CrewRoute (crews j)) :
    Continuous (fun x : PrimalSolution crews fires ↦ x.1 j p) :=
  (continuous_apply p).comp ((continuous_apply j).comp continuous_fst)

/-- Continuity of the fire suppression plan weight coordinate `x.2 g q` on `PrimalSolution`. -/
theorem continuous_primalY (g : G) (q : FirePlan (fires g)) :
    Continuous (fun x : PrimalSolution crews fires ↦ x.2 g q) :=
  (continuous_apply q).comp ((continuous_apply g).comp continuous_snd)

/-- Continuity of the set-partitioning linear objective on `PrimalSolution`. -/
theorem continuous_setPartitionObj [Fintype G] :
    Continuous (fun x : PrimalSolution crews fires ↦ setPartitionObj crews fires x.1 x.2) := by
  simp only [setPartitionObj_def]
  exact (continuous_finset_sum _ fun j _ ↦ continuous_finset_sum _ fun p _ ↦
    continuous_const.mul (continuous_primalZ crews fires j p)).add
    (continuous_finset_sum _ fun g _ ↦ continuous_finset_sum _ fun q _ ↦
      continuous_const.mul (continuous_primalY crews fires g q))

/-- Compactness of any closed subset of the LP-feasible set-partitioning polytope. -/
theorem isCompact_setPartitionLP_inter {P : PrimalSolution crews fires → Prop}
    (hClosed : IsClosed {x | P x}) : IsCompact
      {x : PrimalSolution crews fires | IsSetPartitionLPFeasible crews fires x.1 x.2 ∧ P x} := by
  have hCube : IsCompact
      ((Set.pi (Set.univ : Set (Fin J)) fun j ↦
          Set.pi (Set.univ : Set (CrewRoute (crews j))) fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
       (Set.pi (Set.univ : Set G) fun g ↦
          Set.pi (Set.univ : Set (FirePlan (fires g))) fun _ ↦ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hLPC : IsClosed {x : PrimalSolution crews fires |
      IsSetPartitionLPFeasible crews fires x.1 x.2} := by
    simp only [isSetPartitionLPFeasible_def]
    exact (isClosed_forall fun g ↦
      isClosed_eq (continuous_finset_sum _ fun q _ ↦ continuous_primalY crews fires g q)
      continuous_const).inter ((isClosed_forall fun j ↦ isClosed_eq (continuous_finset_sum _
      fun p _ ↦ continuous_primalZ crews fires j p) continuous_const).inter ((isClosed_forall
      fun g ↦ isClosed_forall fun _ ↦ isClosed_forall fun _ ↦ isClosed_forall fun _ ↦
      isClosed_le (continuous_finset_sum _ fun q _ ↦ continuous_const.mul
        (continuous_primalY crews fires g q)) (continuous_finset_sum _ fun j _ ↦
        continuous_finset_sum _ fun p _ ↦ continuous_const.mul
          (continuous_primalZ crews fires j p))).inter ((isClosed_forall fun j ↦ isClosed_forall
      fun p ↦ isClosed_le continuous_const (continuous_primalZ crews fires j p)).inter
      (isClosed_forall fun g ↦ isClosed_forall fun q ↦
      isClosed_le continuous_const (continuous_primalY crews fires g q)))))
  refine hCube.of_isClosed_subset (hLPC.inter hClosed) fun x ⟨hLP, _⟩ ↦ ?_
  rw [isSetPartitionLPFeasible_def] at hLP; rcases hLP with ⟨hy1, hz1, _, hz0, hy0⟩
  exact ⟨fun j _ p _ ↦ ⟨hz0 j p, (single_le_sum (fun p' _ ↦ hz0 j p') (mem_univ p)).trans_eq
    (hz1 j)⟩, fun g _ q _ ↦ ⟨hy0 g q, (single_le_sum (fun q' _ ↦ hy0 g q')
    (mem_univ q)).trans_eq (hy1 g)⟩⟩

/-- Exact LP minimizer over the intersection of the LP feasible set with any closed set `P`,
returning `none` when infeasible. -/
noncomputable def argminPrimal [Fintype G] (P : PrimalSolution crews fires → Prop)
    (hClosed : IsClosed {x | P x}) : Option (PrimalSolution crews fires) := by
  classical
  exact if hne : {x : PrimalSolution crews fires |
      IsSetPartitionLPFeasible crews fires x.1 x.2 ∧ P x}.Nonempty then
    some (Classical.choose ((isCompact_setPartitionLP_inter crews fires hClosed).exists_isMinOn hne
      (continuous_setPartitionObj crews fires).continuousOn)) else none

/-- Optimality and infeasibility specification of `argminPrimal`. -/
theorem argminPrimal_spec [Fintype G] (P : PrimalSolution crews fires → Prop)
    (hClosed : IsClosed {x | P x}) :
    (∀ xy, argminPrimal crews fires P hClosed = some xy →
      (IsSetPartitionLPFeasible crews fires xy.1 xy.2 ∧ P xy) ∧
      ∀ z' y', IsSetPartitionLPFeasible crews fires z' y' → P (z', y') →
        setPartitionObj crews fires xy.1 xy.2 ≤ setPartitionObj crews fires z' y') ∧
    (argminPrimal crews fires P hClosed = none ↔
      ¬∃ z y, IsSetPartitionLPFeasible crews fires z y ∧ P (z, y)) := by
  classical
  dsimp [argminPrimal]; split_ifs with hne
  · obtain ⟨hm, hmin⟩ := Classical.choose_spec
      ((isCompact_setPartitionLP_inter crews fires hClosed).exists_isMinOn hne
        (continuous_setPartitionObj crews fires).continuousOn)
    refine ⟨fun xy hxy ↦ ?_, ⟨(fun h ↦ by cases h), fun hno ↦ ?_⟩⟩
    · injection hxy with h'; subst h'; exact ⟨hm, fun z' y' h1 h2 ↦ hmin ⟨h1, h2⟩⟩
    · obtain ⟨⟨z, y⟩, h⟩ := hne; exact absurd ⟨z, y, h⟩ hno
  · exact ⟨(fun _ h ↦ by cases h), ⟨fun _ ⟨z, y, h⟩ ↦ hne ⟨(z, y), h⟩, fun _ ↦ rfl⟩⟩

/-- Retain the incumbent or candidate primal solution of smaller set-partitioning objective. -/
noncomputable def pickBetterPrimal [Fintype G] : Option (PrimalSolution crews fires) →
    Option (PrimalSolution crews fires) → Option (PrimalSolution crews fires)
  | none, c => c | c, none => c
  | some a, some b =>
    if setPartitionObj crews fires b.1 b.2 < setPartitionObj crews fires a.1 a.2
    then some b else some a

/-- IP-feasibility preservation and objective monotonicity of `pickBetterPrimal`. -/
theorem pickBetterPrimal_spec [Fintype G] (inc cand : Option (PrimalSolution crews fires))
    (hi : ∀ a, inc = some a → IsSetPartitionIPFeasible crews fires a.1 a.2)
    (hc : ∀ b, cand = some b → IsSetPartitionIPFeasible crews fires b.1 b.2) :
    (∀ u, pickBetterPrimal crews fires inc cand = some u →
      IsSetPartitionIPFeasible crews fires u.1 u.2) ∧
    (∀ a, inc = some a → ∃ u, pickBetterPrimal crews fires inc cand = some u ∧
      setPartitionObj crews fires u.1 u.2 ≤ setPartitionObj crews fires a.1 a.2) ∧
    (∀ b, cand = some b → ∃ u, pickBetterPrimal crews fires inc cand = some u ∧
      setPartitionObj crews fires u.1 u.2 ≤ setPartitionObj crews fires b.1 b.2) := by
  rcases inc with _ | a <;> rcases cand with _ | b <;> dsimp [pickBetterPrimal]
  · exact ⟨by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ ⟨⟩⟩
  · exact ⟨fun _ h ↦ by cases h; exact hc b rfl, by rintro _ ⟨⟩,
      fun _ h ↦ by cases h; exact ⟨b, rfl, le_rfl⟩⟩
  · exact ⟨fun _ h ↦ by cases h; exact hi a rfl,
      fun _ h ↦ by cases h; exact ⟨a, rfl, le_rfl⟩, by rintro _ ⟨⟩⟩
  · split_ifs with hlt
    · exact ⟨fun _ h ↦ by cases h; exact hc b rfl, fun _ h ↦ by cases h; exact ⟨b, rfl, hlt.le⟩,
        fun _ h ↦ by cases h; exact ⟨b, rfl, le_rfl⟩⟩
    · exact ⟨fun _ h ↦ by cases h; exact hi a rfl, fun _ h ↦ by cases h; exact ⟨a, rfl, le_rfl⟩,
        fun _ h ↦ by cases h; exact ⟨a, rfl, not_lt.mp hlt⟩⟩
end PrimalMinimizer

/-! ### 2. Fourier-Motzkin Feasibility, Mixed LP Farkas Alternative, and Strong Duality -/

section FourierMotzkin

private theorem sum_dite_subtype {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (g : {a : α // P a} → ℝ) :
    (∑ a : α, if h : P a then g ⟨a, h⟩ else 0) = ∑ x : {a : α // P a}, g x := by
  have hsub : (∑ a : α, if h : P a then g ⟨a, h⟩ else 0) =
      ∑ a ∈ univ.filter P, if h : P a then g ⟨a, h⟩ else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not univ P]
    rw [Finset.sum_eq_zero fun a ha ↦ dite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.mem_filter.mp ha).2, add_zero]
  rw [hsub]
  exact Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x _ ↦ ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩, rfl⟩)
    (fun _ ha ↦ by split_ifs with h <;> [rfl; exact absurd (Finset.mem_filter.mp ha).2 h])

private theorem sum_dite_finset {α : Type*} [Fintype α] (s : Finset α)
    [DecidablePred (· ∈ s)] (g : ↥s → ℝ) :
    (∑ a : α, if h : a ∈ s then g ⟨a, h⟩ else 0) = ∑ x : ↥s, g x := by
  rw [(Finset.sum_subset (Finset.subset_univ s) fun _ _ ha ↦
    dite_eq_right_iff.mpr fun h ↦ absurd h ha).symm]
  exact Finset.sum_bij (fun a ha ↦ ⟨a, ha⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x _ ↦ ⟨x.1, x.2, rfl⟩)
    (fun _ ha ↦ by split_ifs; rfl)

private theorem fourier_motzkin_farkas_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] (A : ι → Fin n → ℝ) (b : ι → ℝ),
      (∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ j, ∑ i, y i * A i j = 0) → 0 ≤ ∑ i, y i * b i) →
      ∃ x : Fin n → ℝ, ∀ i, (∑ j, A i j * x j) ≤ b i
  | 0, _, _, _, b, hy => by
    classical
    refine ⟨Fin.elim0, fun i₀ ↦ ?_⟩
    simpa using hy (fun i ↦ if i = i₀ then 1 else 0) (fun i ↦ by split_ifs <;> norm_num)
      (fun j ↦ j.elim0)
  | n + 1, ι, _, A, b, hy => by
    classical
    let a0 : ι → ℝ := fun i ↦ A i 0
    let I0 := {i : ι // a0 i = 0}; let Ip := {i : ι // 0 < a0 i}; let In := {i : ι // a0 i < 0}
    let ι' := I0 ⊕ (Ip × In)
    let B : ι' → Fin n → ℝ
      | .inl i0 => fun j ↦ A i0.1 j.succ
      | .inr (p, q) => fun j ↦ (-a0 q.1) * A p.1 j.succ + a0 p.1 * A q.1 j.succ
    let c : ι' → ℝ
      | .inl i0 => b i0.1
      | .inr (p, q) => (-a0 q.1) * b p.1 + a0 p.1 * b q.1
    have hy' : ∀ y' : ι' → ℝ, (∀ r, 0 ≤ y' r) →
        (∀ j, ∑ r, y' r * B r j = 0) → 0 ≤ ∑ r, y' r * c r := fun y' hy'0 hy'eq ↦ by
      let y : ι → ℝ := fun i ↦
        (if h0 : a0 i = 0 then y' (.inl ⟨i, h0⟩) else 0) +
        (if hp : 0 < a0 i then ∑ q : In, (-a0 q.1) * y' (.inr (⟨i, hp⟩, q)) else 0) +
        (if hn : a0 i < 0 then ∑ p : Ip, a0 p.1 * y' (.inr (p, ⟨i, hn⟩)) else 0)
      have hsum (f : ι → ℝ) : (∑ i : ι, y i * f i) = (∑ i0 : I0, y' (.inl i0) * f i0.1) +
          ∑ p : Ip, ∑ q : In, y' (.inr (p, q)) * ((-a0 q.1) * f p.1 + a0 p.1 * f q.1) := by
        have hyf (i : ι) : y i * f i = (if h0 : a0 i = 0 then y' (.inl ⟨i, h0⟩) * f i else 0) +
            ((if hp : 0 < a0 i then ∑ q : In, (-a0 q.1) * y' (.inr (⟨i, hp⟩, q)) * f i else 0) +
             (if hn : a0 i < 0 then ∑ p : Ip, a0 p.1 * y' (.inr (p, ⟨i, hn⟩)) * f i else 0)) := by
          simp only [y, add_mul, add_assoc]; congr 1
          · by_cases h0 : a0 i = 0 <;> simp only [h0, ↓reduceDIte, zero_mul]
          · congr 1
            · by_cases hp : 0 < a0 i
              · simp only [hp, ↓reduceDIte, Finset.sum_mul]
              · simp only [hp, ↓reduceDIte, zero_mul]
            · by_cases hn : a0 i < 0
              · simp only [hn, ↓reduceDIte, Finset.sum_mul]
              · simp only [hn, ↓reduceDIte, zero_mul]
        simp_rw [hyf, Finset.sum_add_distrib]; congr 1
        · exact sum_dite_subtype (fun i ↦ a0 i = 0) (fun i0 ↦ y' (.inl i0) * f i0.1)
        · rw [sum_dite_subtype (fun i ↦ 0 < a0 i)
              (fun p ↦ ∑ q : In, (-a0 q.1) * y' (.inr (p, q)) * f p.1),
            sum_dite_subtype (fun i ↦ a0 i < 0)
              (fun q ↦ ∑ p : Ip, a0 p.1 * y' (.inr (p, q)) * f q.1)]
          rw [Finset.sum_comm (s := univ) (t := univ)
            (f := fun q p ↦ a0 p.1 * y' (.inr (p, q)) * f q.1), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
      have hnonneg : ∀ i, 0 ≤ y i := fun i ↦ add_nonneg (add_nonneg
        (by split_ifs with h0 <;> [exact hy'0 (.inl ⟨i, h0⟩); exact le_rfl])
        (by split_ifs with hp
            · exact Finset.sum_nonneg fun q _ ↦
                mul_nonneg (by linarith [q.2]) (hy'0 (.inr (⟨i, hp⟩, q)))
            · exact le_rfl))
        (by split_ifs with hn
            · exact Finset.sum_nonneg fun p _ ↦ mul_nonneg p.2.le (hy'0 (.inr (p, ⟨i, hn⟩)))
            · exact le_rfl)
      have hcol0 : ∑ i, y i * A i 0 = 0 := by
        change ∑ i, y i * a0 i = 0
        rw [hsum a0, Finset.sum_eq_zero (fun i0 _ ↦ by rw [i0.2, mul_zero]), zero_add]
        exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by ring
      have hcols : ∀ j : Fin n, ∑ i, y i * A i j.succ = 0 := fun j ↦ by
        rw [hsum (fun i ↦ A i j.succ)]
        have hEq := hy'eq j; rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hEq; exact hEq
      have hres := hy y hnonneg (Fin.cases hcol0 hcols)
      have hc_sum : (∑ r : ι', y' r * c r) = (∑ i0 : I0, y' (.inl i0) * b i0.1) +
          ∑ p : Ip, ∑ q : In, y' (.inr (p, q)) * ((-a0 q.1) * b p.1 + a0 p.1 * b q.1) := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      rw [hsum b] at hres; linarith
    obtain ⟨x', hx'⟩ := fourier_motzkin_farkas_aux n B c hy'
    let bound : ι → ℝ := fun i ↦ (b i - ∑ j : Fin n, A i j.succ * x' j) / a0 i
    have hLU (q : In) (p : Ip) : bound q.1 ≤ bound p.1 := by
      have hpq := hx' (.inr (p, q))
      have hB : (∑ j : Fin n, B (.inr (p, q)) j * x' j) =
          (-a0 q.1) * (∑ j : Fin n, A p.1 j.succ * x' j) +
            a0 p.1 * (∑ j : Fin n, A q.1 j.succ * x' j) := by
        dsimp [B]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hB] at hpq
      change (-a0 q.1) * _ + a0 p.1 * _ ≤ (-a0 q.1) * b p.1 + a0 p.1 * b q.1 at hpq
      have hp0 : 0 < a0 p.1 := p.2; have hq0 : 0 < -a0 q.1 := by linarith [q.2]
      have hdiff : 0 ≤ (-a0 q.1) * (b p.1 - ∑ j, A p.1 j.succ * x' j) +
          a0 p.1 * (b q.1 - ∑ j, A q.1 j.succ * x' j) := by linarith
      have hEq : bound p.1 - bound q.1 =
          ((-a0 q.1) * (b p.1 - ∑ j, A p.1 j.succ * x' j) +
            a0 p.1 * (b q.1 - ∑ j, A q.1 j.succ * x' j)) / (a0 p.1 * (-a0 q.1)) := by
        have hpne : a0 p.1 ≠ 0 := hp0.ne'; have hqne : a0 q.1 ≠ 0 := q.2.ne
        dsimp [bound]; field_simp; ring
      linarith [hEq ▸ div_nonneg hdiff (mul_pos hp0 hq0).le]
    let x0 : ℝ :=
      if hIp : Nonempty Ip then Finset.univ.inf' Finset.univ_nonempty (fun p : Ip ↦ bound p.1)
      else if hIn : Nonempty In then Finset.univ.sup' Finset.univ_nonempty (fun q : In ↦ bound q.1)
      else 0
    refine ⟨Fin.cons x0 x', fun i ↦ ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]
    change a0 i * x0 + ∑ j : Fin n, A i j.succ * x' j ≤ b i
    rcases lt_trichotomy (a0 i) 0 with hlt | heq | hgt
    · have hq : bound i ≤ x0 := by
        by_cases hIp : Nonempty Ip
        · simp only [x0, hIp, ↓reduceDIte]
          exact Finset.le_inf' Finset.univ_nonempty _ fun p _ ↦ hLU ⟨i, hlt⟩ p
        · have hIn : Nonempty In := ⟨⟨i, hlt⟩⟩
          simp only [x0, hIp, hIn, ↓reduceDIte]
          exact Finset.le_sup' (fun q : In ↦ bound q.1) (mem_univ ⟨i, hlt⟩)
      have hmul := mul_le_mul_of_nonpos_left hq hlt.le
      rw [show a0 i * bound i = b i - ∑ j : Fin n, A i j.succ * x' j from
        mul_div_cancel₀ _ hlt.ne] at hmul; linarith
    · have h0 := hx' (.inl ⟨i, heq⟩); dsimp [B, c] at h0; rw [heq, zero_mul, zero_add]; exact h0
    · have hp : x0 ≤ bound i := by
        have hIp : Nonempty Ip := ⟨⟨i, hgt⟩⟩
        simp only [x0, hIp, ↓reduceDIte]
        exact Finset.inf'_le (fun p : Ip ↦ bound p.1) (mem_univ ⟨i, hgt⟩)
      have hmul := mul_le_mul_of_nonneg_left hp hgt.le
      rw [show a0 i * bound i = b i - ∑ j : Fin n, A i j.succ * x' j from
        mul_div_cancel₀ _ hgt.ne'] at hmul; linarith

/-- Self-contained Fourier-Motzkin / Farkas feasibility theorem over `ℝ`. -/
theorem fourier_motzkin_farkas {ι : Type*} [Fintype ι] {n : ℕ}
    (A : ι → Fin n → ℝ) (b : ι → ℝ) :
    (∃ x : Fin n → ℝ, ∀ i, (∑ j, A i j * x j) ≤ b i) ↔
      (∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ j, ∑ i, y i * A i j = 0) → 0 ≤ ∑ i, y i * b i) := by
  refine ⟨fun ⟨x, hx⟩ y hy0 hycol ↦ ?_, fourier_motzkin_farkas_aux n A b⟩
  have h1 : (∑ i, y i * ∑ j, A i j * x j) = 0 := by
    calc (∑ i, y i * ∑ j, A i j * x j)
        = ∑ i, ∑ j, (y i * A i j) * x j :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]; simp_rw [mul_assoc]
      _ = ∑ j, (∑ i, y i * A i j) * x j := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hycol j, zero_mul]
  linarith [Finset.sum_le_sum (s := univ) fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hy0 i)]

/-- Mixed-constraint Farkas alternative for primal linear programs (`x ≥ 0`, `E x = d`, `A x ≤ b`).
-/
theorem mixed_lp_farkas {m k : Type*} [Fintype m] [Fintype k] {n : ℕ}
    (E : m → Fin n → ℝ) (d : m → ℝ) (A : k → Fin n → ℝ) (b : k → ℝ) :
    (∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ i, ∑ j, E i j * x j = d i) ∧
      (∀ r, ∑ j, A r j * x j ≤ b r)) ↔
    (∀ (v : m → ℝ) (α : k → ℝ), (∀ r, 0 ≤ α r) →
      (∀ j, 0 ≤ ∑ i, v i * E i j + ∑ r, α r * A r j) →
      0 ≤ ∑ i, v i * d i + ∑ r, α r * b r) := by
  classical
  let ι := (m ⊕ m) ⊕ (k ⊕ Fin n)
  let M : ι → Fin n → ℝ
    | .inl (.inl i) => E i | .inl (.inr i) => fun j ↦ -E i j
    | .inr (.inl r) => A r | .inr (.inr j0) => fun j ↦ if j = j0 then -1 else 0
  let rhs : ι → ℝ
    | .inl (.inl i) => d i | .inl (.inr i) => -d i | .inr (.inl r) => b r | .inr (.inr _) => 0
  have hprim : (∃ x : Fin n → ℝ, ∀ u, ∑ j, M u j * x j ≤ rhs u) ↔
      (∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ i, ∑ j, E i j * x j = d i) ∧
        (∀ r, ∑ j, A r j * x j ≤ b r)) := by
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun j₀ ↦ by simpa [M, rhs] using hx (.inr (.inr j₀)),
        fun i ↦ le_antisymm (by simpa [M, rhs] using hx (.inl (.inl i))) (by
          have h := hx (.inl (.inr i)); simp only [M, rhs, neg_mul, sum_neg_distrib] at h
          linarith),
        fun r ↦ by simpa [M, rhs] using hx (.inr (.inl r))⟩, fun ⟨x, hx0, hxE, hxA⟩ ↦ ⟨x,
          fun u ↦ ?_⟩⟩
    rcases u with (i | i) | (r | j₀)
    · exact (hxE i).le
    · simp only [M, rhs, neg_mul, sum_neg_distrib]; linarith [hxE i]
    · exact hxA r
    · simp only [M, rhs, ite_mul, neg_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      linarith [hx0 j₀]
  rw [← hprim, fourier_motzkin_farkas M rhs]
  have hcol (y : ι → ℝ) (j : Fin n) : (∑ u, y u * M u j) =
      (∑ i, (y (.inl (.inl i)) - y (.inl (.inr i))) * E i j) +
        (∑ r, y (.inr (.inl r)) * A r j) - y (.inr (.inr j)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [M, mul_ite, mul_neg, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte,
      sub_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  have hrhs (y : ι → ℝ) : (∑ u, y u * rhs u) =
      (∑ i, (y (.inl (.inl i)) - y (.inl (.inr i))) * d i) + (∑ r, y (.inr (.inl r)) * b r) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [rhs, mul_neg, mul_zero, sum_const_zero, add_zero, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]; ring
  refine ⟨fun h v α hα hvα ↦ ?_, fun h y hy0 hycol ↦ ?_⟩
  · let y : ι → ℝ
      | .inl (.inl i) => max (v i) 0 | .inl (.inr i) => max (-v i) 0
      | .inr (.inl r) => α r | .inr (.inr j) => ∑ i, v i * E i j + ∑ r, α r * A r j
    have hdiff (i : m) : y (.inl (.inl i)) - y (.inl (.inr i)) = v i := by
      dsimp [y]; rcases le_total 0 (v i) with hvi | hvi
      · rw [max_eq_left hvi, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hvi, max_eq_left (by linarith), zero_sub, neg_neg]
    have hy0 : ∀ u, 0 ≤ y u := fun u ↦ by
      rcases u with (i | i) | (r | j) <;>
        first | exact le_max_right _ _ | exact hα r | exact hvα j
    have hres := h y hy0 fun j ↦ by rw [hcol]; simp_rw [hdiff]; dsimp [y]; ring
    rw [hrhs] at hres; simpa only [hdiff] using hres
  · rw [hrhs]; exact h (fun i ↦ y (.inl (.inl i)) - y (.inl (.inr i))) (fun r ↦ y (.inr (.inl r)))
      (fun r ↦ hy0 (.inr (.inl r))) fun j ↦ by
        have := hycol j; rw [hcol] at this; linarith [hy0 (.inr (.inr j))]

/-- Strong duality for bounded-below feasible mixed linear programs over `ℝ`. -/
theorem mixed_lp_strong_duality_of_bddBelow {m k : Type*} [Fintype m] [Fintype k] {n : ℕ}
    (E : m → Fin n → ℝ) (d : m → ℝ) (A : k → Fin n → ℝ) (b : k → ℝ) (c : Fin n → ℝ) (L : ℝ)
    (hfeas : ∃ x₀ : Fin n → ℝ, (∀ j, 0 ≤ x₀ j) ∧ (∀ i, ∑ j, E i j * x₀ j = d i) ∧
      (∀ r, ∑ j, A r j * x₀ j ≤ b r))
    (hbdd : ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → (∀ i, ∑ j, E i j * x j = d i) →
      (∀ r, ∑ j, A r j * x j ≤ b r) → L ≤ ∑ j, c j * x j) :
    ∃ (v : m → ℝ) (α : k → ℝ), (∀ r, 0 ≤ α r) ∧
      (∀ j, ∑ i, v i * E i j - ∑ r, α r * A r j ≤ c j) ∧
      L ≤ ∑ i, v i * d i - ∑ r, α r * b r := by
  classical
  let e := Fintype.equivFin (m ⊕ k); let N := Fintype.card (m ⊕ k)
  let ι := k ⊕ Fin n ⊕ Unit
  let D : ι → Fin N → ℝ
    | .inl r, p => if p = e (.inr r) then -1 else 0
    | .inr (.inl j), p => match e.symm p with | .inl i => E i j | .inr r => -A r j
    | .inr (.inr ()), p => match e.symm p with | .inl i => -d i | .inr r => b r
  let rhs : ι → ℝ | .inl _ => 0 | .inr (.inl j) => c j | .inr (.inr ()) => -L
  have hsumD (y : ι → ℝ) (p : Fin N) : (∑ u, y u * D u p) =
      (match e.symm p with
        | .inl i => (∑ j, y (.inr (.inl j)) * E i j) - y (.inr (.inr ())) * d i
        | .inr r => -y (.inl r) - (∑ j, y (.inr (.inl j)) * A r j) + y (.inr (.inr ())) * b r) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    rcases hp : e.symm p with i | r
    · have hne : ∀ r' : k, p ≠ e (.inr r') := fun r' h ↦ by
        have := congrArg e.symm h; rw [hp, Equiv.symm_apply_apply] at this; cases this
      simp [D, hp, hne]; ring
    · have heq : p = e (.inr r) := by rw [← hp, Equiv.apply_symm_apply]
      have h1 : (∑ r' : k, y (.inl r') * (if p = e (.inr r') then (-1 : ℝ) else 0)) =
        -y (.inl r) := by
        rw [Finset.sum_eq_single r (fun r' _ hne ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (e.injective (heq.symm.trans h) |> Sum.inr.inj)
            hne.symm), mul_zero]) (fun h ↦ absurd (mem_univ r) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd heq h), mul_neg, mul_one]
      dsimp [D]; rw [h1, hp]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
  have hdual : ∃ z : Fin N → ℝ, ∀ u, ∑ p, D u p * z p ≤ rhs u := by
    rw [fourier_motzkin_farkas D rhs]; intro y hy0 hycol
    let x : Fin n → ℝ := fun j ↦ y (.inr (.inl j))
    let s : k → ℝ := fun r ↦ y (.inl r); let lam : ℝ := y (.inr (.inr ()))
    have hx0 : ∀ j, 0 ≤ x j := fun j ↦ hy0 (.inr (.inl j))
    have hs0 : ∀ r, 0 ≤ s r := fun r ↦ hy0 (.inl r); have hlam0 : 0 ≤ lam := hy0 (.inr (.inr ()))
    have hEx (i : m) : ∑ j, E i j * x j = lam * d i := by
      have h := hycol (e (.inl i)); rw [hsumD, Equiv.symm_apply_apply] at h
      have hcomm : (∑ j, x j * E i j) = ∑ j, E i j * x j :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      change (∑ j, x j * E i j) - lam * d i = 0 at h; linarith
    have hAx (r : k) : ∑ j, A r j * x j ≤ lam * b r := by
      have h := hycol (e (.inr r)); rw [hsumD, Equiv.symm_apply_apply] at h
      have hcomm : (∑ j, x j * A r j) = ∑ j, A r j * x j :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      change -s r - (∑ j, x j * A r j) + lam * b r = 0 at h; linarith [hs0 r]
    have hobj : lam * L ≤ ∑ j, c j * x j := by
      rcases lt_or_eq_of_le hlam0 with hpos | hzero
      · let x' : Fin n → ℝ := fun j ↦ x j / lam
        have hbd := hbdd x' (fun j ↦ div_nonneg (hx0 j) hlam0)
          (fun i ↦ by simp only [x', mul_div_assoc', ← Finset.sum_div, hEx i, mul_div_cancel_left₀ _
            hpos.ne'])
          (fun r ↦ by simp only [x', mul_div_assoc', ← Finset.sum_div]
                      exact (div_le_iff₀ hpos).mpr (by linarith [hAx r]))
        have hcx : (∑ j, c j * x' j) = (∑ j, c j * x j) / lam := by
          simp only [x', mul_div_assoc', ← Finset.sum_div]
        rw [hcx, le_div_iff₀ hpos] at hbd; linarith
      · have hlam0' : lam = 0 := hzero.symm
        simp only [hlam0', zero_mul] at hEx hAx ⊢; by_contra hneg; push Not at hneg
        obtain ⟨x₀, hx₀0, hx₀E, hx₀A⟩ := hfeas
        let K : ℝ := (∑ j, c j * x₀ j - L + 1) / (-(∑ j, c j * x j))
        have hden : 0 < -(∑ j, c j * x j) := by linarith
        have hK0 : 0 ≤ K := div_nonneg (by linarith [hbdd x₀ hx₀0 hx₀E hx₀A]) hden.le
        let x' : Fin n → ℝ := fun j ↦ x₀ j + K * x j
        have hlin (f : Fin n → ℝ) : (∑ j, f j * x' j) = (∑ j, f j * x₀ j) + K * ∑ j, f j * x j := by
          simp only [x', mul_add, Finset.sum_add_distrib]
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hbd := hbdd x' (fun j ↦ add_nonneg (hx₀0 j) (mul_nonneg hK0 (hx0 j)))
          (fun i ↦ by rw [hlin (E i), hx₀E i, hEx i, mul_zero, add_zero])
          (fun r ↦ by rw [hlin (A r)]; linarith [hx₀A r,
            mul_nonpos_of_nonneg_of_nonpos hK0 (hAx r)])
        rw [hlin c] at hbd
        have hKmul : K * (-(∑ j, c j * x j)) = ∑ j, c j * x₀ j - L + 1 := div_mul_cancel₀ _ hden.ne'
        linarith
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    have h0s : ∑ r : k, y (.inl r) * rhs (.inl r) = 0 := Finset.sum_eq_zero fun r _ ↦ by simp [rhs]
    rw [h0s, zero_add]; change (∑ j, x j * c j) + lam * (-L) ≥ 0
    have hcomm : (∑ j, x j * c j) = ∑ j, c j * x j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  obtain ⟨z, hz⟩ := hdual; let v : m → ℝ := fun i ↦ z (e (.inl i))
  let α : k → ℝ := fun r ↦ z (e (.inr r)); refine ⟨v, α, fun r ↦ ?_, fun j ↦ ?_, ?_⟩
  · have h := hz (.inl r)
    rw [Finset.sum_eq_single (e (.inr r)) (fun p _ hp ↦ by simp [D, hp])
      (fun h' ↦ absurd (mem_univ _) h')] at h; simpa [D, rhs, α] using h
  · have h := hz (.inr (.inl j))
    have hsum_j : (∑ p, D (.inr (.inl j)) p * z p) = ∑ i, v i * E i j - ∑ r, α r * A r j := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; simp [D, v, α, sub_eq_add_neg, mul_comm]
    rw [hsum_j] at h; exact h
  · have h := hz (.inr (.inr ()))
    have hsum_u : (∑ p, D (.inr (.inr ())) p * z p) = -(∑ i, v i * d i - ∑ r, α r * b r) := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; simp [D, v, α, Finset.sum_neg_distrib,
        mul_comm]
      ring
    rw [hsum_u] at h; exact neg_le_neg_iff.mp h

end FourierMotzkin

/-! ### 3. Cut-Augmented RMP Predicates, Dual Certificates, and Exact LP/IP Solvers -/

section MasterCutLP

/-- Feasibility of the robust-cut-augmented restricted master LP `RMP(P', Q', U)`. -/
def IsRmpCutLPFeasible {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) : Prop :=
  IsRmpFeasible crews fires P' Q' z y ∧ ∀ u ∈ U, u.eval crews fires z y ≤ u.rhs

/-- Definitional characterization of `IsRmpCutLPFeasible`. -/
theorem isRmpCutLPFeasible_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    IsRmpCutLPFeasible crews fires P' Q' U z y ↔
      IsRmpFeasible crews fires P' Q' z y ∧ ∀ u ∈ U, u.eval crews fires z y ≤ u.rhs := by
  exact Iff.rfl

/-- Integer feasibility of the restricted master IP `RMP_IP(P', Q')`. -/
def IsRmpIPFeasible {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) : Prop :=
  IsRmpFeasible crews fires P' Q' z y ∧
    (∀ j : Fin J, ∀ p : CrewRoute (crews j), z j p = 0 ∨ z j p = 1) ∧
    (∀ g : G, ∀ q : FirePlan (fires g), y g q = 0 ∨ y g q = 1)

/-- Definitional characterization of `IsRmpIPFeasible`. -/
theorem isRmpIPFeasible_def {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    IsRmpIPFeasible crews fires P' Q' z y ↔
      IsRmpFeasible crews fires P' Q' z y ∧
      (∀ j : Fin J, ∀ p : CrewRoute (crews j), z j p = 0 ∨ z j p = 1) ∧
      (∀ g : G, ∀ q : FirePlan (fires g), y g q = 0 ∨ y g q = 1) := by exact Iff.rfl

/-- Cut-augmented crew route reduced cost under dual multipliers `(ρ, π, α)`. -/
noncomputable def cutCrewReducedCost {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ)
    (j : Fin J) (p : CrewRoute (crews j)) : ℝ :=
  crewReducedCost crews ρ π j p + ∑ u ∈ U, α u * u.crewTerm j p

/-- Definitional formula for `cutCrewReducedCost`. -/
theorem cutCrewReducedCost_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ)
    (j : Fin J) (p : CrewRoute (crews j)) :
    cutCrewReducedCost crews U ρ π α j p =
      crewReducedCost crews ρ π j p + ∑ u ∈ U, α u * u.crewTerm j p := by rfl

/-- Cut-augmented fire plan reduced cost under dual multipliers `(ρ, σ, α)`. -/
noncomputable def cutFireReducedCost {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (α : RobustCut G J → ℝ)
    (g : G) (q : FirePlan (fires g)) : ℝ :=
  fireReducedCost fires ρ σ g q + ∑ u ∈ U, α u * u.fireTerm g q

/-- Definitional formula for `cutFireReducedCost`. -/
theorem cutFireReducedCost_def {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (α : RobustCut G J → ℝ)
    (g : G) (q : FirePlan (fires g)) :
    cutFireReducedCost fires U ρ σ α g q =
      fireReducedCost fires ρ σ g q + ∑ u ∈ U, α u * u.fireTerm g q := by rfl

/-- Dual feasibility for the cut-augmented restricted master problem `RMP(P', Q', U)`. -/
def IsRmpCutDualFeasible {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ) : Prop :=
  (∀ g : G, ∀ t ∈ Icc 1 T, 0 ≤ ρ g t) ∧ (∀ u ∈ U, 0 ≤ α u) ∧
  (∀ j : Fin J, ∀ p ∈ P' j, 0 ≤ cutCrewReducedCost crews U ρ π α j p) ∧
  (∀ g : G, ∀ q ∈ Q' g, 0 ≤ cutFireReducedCost fires U ρ σ α g q)

/-- Definitional characterization of `IsRmpCutDualFeasible`. -/
theorem isRmpCutDualFeasible_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ) :
    IsRmpCutDualFeasible crews fires P' Q' U ρ σ π α ↔
      (∀ g : G, ∀ t ∈ Icc 1 T, 0 ≤ ρ g t) ∧ (∀ u ∈ U, 0 ≤ α u) ∧
      (∀ j : Fin J, ∀ p ∈ P' j, 0 ≤ cutCrewReducedCost crews U ρ π α j p) ∧
      (∀ g : G, ∀ q ∈ Q' g, 0 ≤ cutFireReducedCost fires U ρ σ α g q) := by exact Iff.rfl

/-- Homogeneous dual recession-ray feasibility for `RMP(P', Q', U)`. -/
def IsRmpCutDualRay {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ) : Prop :=
  (∀ g : G, ∀ t ∈ Icc 1 T, 0 ≤ ρ g t) ∧ (∀ u ∈ U, 0 ≤ α u) ∧
  (∀ j : Fin J, ∀ p ∈ P' j,
    ∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t -
      ∑ u ∈ U, α u * u.crewTerm j p + π j ≤ 0) ∧
  (∀ g : G, ∀ q ∈ Q' g,
    -∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t -
      ∑ u ∈ U, α u * u.fireTerm g q + σ g ≤ 0)

/-- Definitional characterization of `IsRmpCutDualRay`. -/
theorem isRmpCutDualRay_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ) :
    IsRmpCutDualRay crews fires P' Q' U ρ σ π α ↔
      (∀ g : G, ∀ t ∈ Icc 1 T, 0 ≤ ρ g t) ∧ (∀ u ∈ U, 0 ≤ α u) ∧
      (∀ j : Fin J, ∀ p ∈ P' j,
        ∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t -
          ∑ u ∈ U, α u * u.crewTerm j p + π j ≤ 0) ∧
      (∀ g : G, ∀ q ∈ Q' g,
        -∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t -
          ∑ u ∈ U, α u * u.fireTerm g q + σ g ≤ 0) := by exact Iff.rfl

private theorem sum_nested_cut {A U : Type*} {P : A → Type*} [Fintype A] [∀ a, Fintype (P a)]
    (sU : Finset U) (α : U → ℝ) (t : ∀ a, U → P a → ℝ) (w : ∀ a, P a → ℝ) :
    (∑ a : A, ∑ p : P a, (∑ u ∈ sU, α u * t a u p) * w a p) =
      ∑ u ∈ sU, α u * ∑ a : A, ∑ p : P a, t a u p * w a p := by
  have h1 : ∀ a : A, (∑ p : P a, (∑ u ∈ sU, α u * t a u p) * w a p) =
      ∑ u ∈ sU, α u * ∑ p : P a, t a u p * w a p := fun a ↦ by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm

/-- Exact Lagrangian identity for the robust-cut-augmented restricted master problem. -/
theorem cutReducedCost_lagrangian_identity {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) (U : Finset (RobustCut G J))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ) :
    (∑ j : Fin J, ∑ p : CrewRoute (crews j), cutCrewReducedCost crews U ρ π α j p * z j p +
      ∑ g : G, ∑ q : FirePlan (fires g), cutFireReducedCost fires U ρ σ α g q * y g q) =
      setPartitionObj crews fires z y -
        ∑ g : G, σ g * (∑ q : FirePlan (fires g), y g q) -
        ∑ j : Fin J, π j * (∑ p : CrewRoute (crews j), z j p) -
        ∑ g : G, ∑ t ∈ Icc 1 T, ρ g t *
          (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
           ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) +
        ∑ u ∈ U, α u * u.eval crews fires z y := by
  simp only [cutCrewReducedCost_def, cutFireReducedCost_def, add_mul, Finset.sum_add_distrib]
  have hid := reducedCost_lagrangian_identity crews fires z y ρ σ π
  have hcut : (∑ j : Fin J, ∑ p : CrewRoute (crews j), (∑ u ∈ U, α u * u.crewTerm j p) * z j p) +
      (∑ g : G, ∑ q : FirePlan (fires g), (∑ u ∈ U, α u * u.fireTerm g q) * y g q) =
      ∑ u ∈ U, α u * u.eval crews fires z y := by
    rw [sum_nested_cut U α (fun j u p ↦ u.crewTerm j p) z,
      sum_nested_cut U α (fun g u q ↦ u.fireTerm g q) y, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [RobustCut.eval_def]; ring
  linarith

/-- Weak duality for the cut-augmented restricted master problem `RMP(P', Q', U)`. -/
theorem rmpCut_weak_duality {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ)
    (hPrimal : IsRmpCutLPFeasible crews fires P' Q' U z y)
    (hDual : IsRmpCutDualFeasible crews fires P' Q' U ρ σ π α) :
    ∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, α u * u.rhs ≤ setPartitionObj crews fires z y := by
  rcases hPrimal with ⟨hRmp, hCuts⟩; rw [isRmpFeasible_def] at hRmp
  rcases hRmp with ⟨hLp, hzout, hyout⟩; have hlink := hLp.linking_sub_nonneg
  rw [isSetPartitionLPFeasible_def] at hLp; rcases hLp with ⟨hy1, hz1, _, hz0, hy0⟩
  rcases hDual with ⟨hρ, hα, hCrew, hFire⟩
  have hid := cutReducedCost_lagrangian_identity crews fires U z y ρ σ π α
  have hσ : (∑ g : G, σ g * ∑ q, y g q) = ∑ g : G, σ g :=
    Finset.sum_congr rfl fun g _ ↦ by rw [hy1 g, mul_one]
  have hπ : (∑ j : Fin J, π j * ∑ p, z j p) = ∑ j : Fin J, π j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hz1 j, mul_one]
  have hsl : 0 ≤ ∑ g : G, ∑ t ∈ Icc 1 T, ρ g t *
      (∑ j : Fin J, ∑ p, (crewAssign p g t : ℝ) * z j p - ∑ q, (fireDemand q t : ℝ) * y g q) :=
    Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun t ht ↦ mul_nonneg (hρ g t ht) (hlink g ht)
  have hcut : ∑ u ∈ U, α u * u.eval crews fires z y ≤ ∑ u ∈ U, α u * u.rhs :=
    Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hCuts u hu) (hα u hu)
  have hrc : 0 ≤ ∑ j : Fin J, ∑ p, cutCrewReducedCost crews U ρ π α j p * z j p +
      ∑ g : G, ∑ q, cutFireReducedCost fires U ρ σ α g q * y g q :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦ by
      by_cases hp : p ∈ P' j <;> [exact mul_nonneg (hCrew j p hp) (hz0 j p);
        rw [hzout j p hp, mul_zero]])
      (Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun q _ ↦ by
        by_cases hq : q ∈ Q' g <;> [exact mul_nonneg (hFire g q hq) (hy0 g q);
          rw [hyout g q hq, mul_zero]])
  rw [hσ, hπ] at hid; linarith

/-- Farkas dual-ray infeasibility certificate for the cut-augmented restricted master LP. -/
theorem rmpCut_infeasible_of_dual_ray {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ)
    (hRay : IsRmpCutDualRay crews fires P' Q' U ρ σ π α)
    (hPos : 0 < ∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, α u * u.rhs) :
    ¬∃ z y, IsRmpCutLPFeasible crews fires P' Q' U z y := by
  rintro ⟨z, y, hRmp, hCuts⟩; rw [isRmpFeasible_def] at hRmp
  rcases hRmp with ⟨hLp, hzout, hyout⟩; have hlink := hLp.linking_sub_nonneg
  rw [isSetPartitionLPFeasible_def] at hLp; rcases hLp with ⟨hy1, hz1, _, hz0, hy0⟩
  rcases hRay with ⟨hρ, hα, hCrew, hFire⟩
  have hid := cutReducedCost_lagrangian_identity crews fires U z y ρ σ π α
  have hc : (∑ j : Fin J, ∑ p, cutCrewReducedCost crews U ρ π α j p * z j p) =
      (∑ j : Fin J, ∑ p, crewRouteCost p * z j p) -
      ∑ j : Fin J, ∑ p, (∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.crewTerm j p + π j) * z j p := by
    simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun p _ ↦ by rw [cutCrewReducedCost_def, crewReducedCost_def]; ring
  have hf : (∑ g : G, ∑ q, cutFireReducedCost fires U ρ σ α g q * y g q) =
      (∑ g : G, ∑ q, firePlanCost q * y g q) -
      ∑ g : G, ∑ q, (-∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.fireTerm g q + σ g) * y g q := by
    simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun g _ ↦
      Finset.sum_congr rfl fun q _ ↦ by rw [cutFireReducedCost_def, fireReducedCost_def]; ring
  have hσ : (∑ g : G, σ g * ∑ q, y g q) = ∑ g : G, σ g :=
    Finset.sum_congr rfl fun g _ ↦ by rw [hy1 g, mul_one]
  have hπ : (∑ j : Fin J, π j * ∑ p, z j p) = ∑ j : Fin J, π j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hz1 j, mul_one]
  have hsl : 0 ≤ ∑ g : G, ∑ t ∈ Icc 1 T, ρ g t *
      (∑ j : Fin J, ∑ p, (crewAssign p g t : ℝ) * z j p - ∑ q, (fireDemand q t : ℝ) * y g q) :=
    Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun t ht ↦ mul_nonneg (hρ g t ht) (hlink g ht)
  have hcut : ∑ u ∈ U, α u * u.eval crews fires z y ≤ ∑ u ∈ U, α u * u.rhs :=
    Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hCuts u hu) (hα u hu)
  have hrhs : ∑ j : Fin J, ∑ p, (∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.crewTerm j p + π j) * z j p +
      ∑ g : G, ∑ q, (-∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.fireTerm g q + σ g) * y g q ≤ 0 :=
    add_nonpos (Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun p _ ↦ by
      by_cases hp : p ∈ P' j <;> [exact mul_nonpos_of_nonpos_of_nonneg (hCrew j p hp) (hz0 j p);
        rw [hzout j p hp, mul_zero]])
      (Finset.sum_nonpos fun g _ ↦ Finset.sum_nonpos fun q _ ↦ by
        by_cases hq : q ∈ Q' g <;> [exact mul_nonpos_of_nonpos_of_nonneg (hFire g q hq) (hy0 g q);
          rw [hyout g q hq, mul_zero]])
  rw [hc, hf, hσ, hπ, setPartitionObj_def] at hid; linarith

/-- Optimal primal-dual solution witness for `RMP(P', Q', U)`. -/
structure RmpCutOptSol {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J)) where
  /-- Optimal crew route weights `z*`. -/
  z : ∀ j : Fin J, CrewRoute (crews j) → ℝ
  /-- Optimal fire suppression plan weights `y*`. -/
  y : ∀ g : G, FirePlan (fires g) → ℝ
  /-- Linking dual multipliers `ρ* ≥ 0`. -/
  ρ : G → ℕ → ℝ
  /-- Fire convexity dual multipliers `σ*`. -/
  σ : G → ℝ
  /-- Crew convexity dual multipliers `π*`. -/
  π : Fin J → ℝ
  /-- Robust cut dual multipliers `α* ≥ 0`. -/
  α : RobustCut G J → ℝ
  /-- Primal feasibility of `(z*, y*)` for `RMP(P', Q', U)`. -/
  primal_feas : IsRmpCutLPFeasible crews fires P' Q' U z y
  /-- Dual feasibility of `(ρ*, σ*, π*, α*)` for `RMP(P', Q', U)`. -/
  dual_feas : IsRmpCutDualFeasible crews fires P' Q' U ρ σ π α
  /-- Zero duality gap `obj(z*, y*) = ∑ σ + ∑ π - ∑ α_u R_u`. -/
  gap_eq : setPartitionObj crews fires z y = ∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, α u * u.rhs
  /-- Global primal optimality over `RMP(P', Q', U)`. -/
  optimal : ∀ z' y', IsRmpCutLPFeasible crews fires P' Q' U z' y' →
    setPartitionObj crews fires z y ≤ setPartitionObj crews fires z' y'

/-- Farkas dual-ray infeasibility witness for `RMP(P', Q', U)`. -/
structure RmpCutDualRayWitness {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J)) where
  /-- Dual ray linking weights `ρ ≥ 0`. -/
  ρ : G → ℕ → ℝ
  /-- Dual ray fire convexity weights `σ`. -/
  σ : G → ℝ
  /-- Dual ray crew convexity weights `π`. -/
  π : Fin J → ℝ
  /-- Dual ray cut weights `α ≥ 0`. -/
  α : RobustCut G J → ℝ
  /-- Homogeneous dual ray inequalities on `(P', Q', U)`. -/
  ray_feas : IsRmpCutDualRay crews fires P' Q' U ρ σ π α
  /-- Strictly positive dual ray objective `0 < ∑ σ + ∑ π - ∑ α_u R_u`. -/
  ray_pos : 0 < ∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, α u * u.rhs

private abbrev RmpXIdx {T J : ℕ} {G : Type*} (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) : Type _ :=
  (Σ j : Fin J, ↥(P' j)) ⊕ (Σ g : G, ↥(Q' g))

private noncomputable def rmpEquiv {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) :
    RmpXIdx crews fires P' Q' ≃ Fin (Fintype.card (RmpXIdx crews fires P' Q')) :=
  Fintype.equivFin _

private noncomputable def rmpToZ {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) [∀ j, DecidablePred (· ∈ P' j)]
    (x : Fin (Fintype.card (RmpXIdx crews fires P' Q')) → ℝ)
    (j : Fin J) (p : CrewRoute (crews j)) : ℝ :=
  if hp : p ∈ P' j then x (rmpEquiv P' Q' (.inl ⟨j, ⟨p, hp⟩⟩)) else 0

private noncomputable def rmpToY {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) [∀ g, DecidablePred (· ∈ Q' g)]
    (x : Fin (Fintype.card (RmpXIdx crews fires P' Q')) → ℝ)
    (g : G) (q : FirePlan (fires g)) : ℝ :=
  if hq : q ∈ Q' g then x (rmpEquiv P' Q' (.inr ⟨g, ⟨q, hq⟩⟩)) else 0

private noncomputable def rmpToX {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (col : Fin (Fintype.card (RmpXIdx crews fires P' Q'))) : ℝ :=
  match (rmpEquiv P' Q').symm col with
  | .inl ⟨j, p⟩ => z j p.1
  | .inr ⟨g, q⟩ => y g q.1

private noncomputable def rmpVec {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (fC : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (fF : ∀ g : G, FirePlan (fires g) → ℝ)
    (col : Fin (Fintype.card (RmpXIdx crews fires P' Q'))) : ℝ :=
  match (rmpEquiv P' Q').symm col with
  | .inl ⟨j, p⟩ => fC j p.1
  | .inr ⟨g, q⟩ => fF g q.1

private noncomputable def rmpE {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) :
    G ⊕ Fin J → Fin (Fintype.card (RmpXIdx crews fires P' Q')) → ℝ
  | .inl g => rmpVec P' Q' (fun _ _ ↦ 0) (fun g' _ ↦ if g' = g then 1 else 0)
  | .inr j => rmpVec P' Q' (fun j' _ ↦ if j' = j then 1 else 0) (fun _ _ ↦ 0)

private noncomputable def rmpA {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) (U : Finset (RobustCut G J)) :
    (G × Fin T) ⊕ ↥U → Fin (Fintype.card (RmpXIdx crews fires P' Q')) → ℝ
  | .inl (g, t₀) => rmpVec P' Q' (fun _ p ↦ -(crewAssign p g (t₀.val + 1) : ℝ))
      (fun g' q ↦ if g' = g then (fireDemand q (t₀.val + 1) : ℝ) else 0)
  | .inr u => rmpVec P' Q' (fun j p ↦ u.1.crewTerm j p) (fun g q ↦ u.1.fireTerm g q)

private noncomputable def rmpC {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) :
    Fin (Fintype.card (RmpXIdx crews fires P' Q')) → ℝ :=
  rmpVec P' Q' (fun _ p ↦ crewRouteCost p) (fun _ q ↦ firePlanCost q)

private theorem sum_rmpVec_mul {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    [∀ j, DecidablePred (· ∈ P' j)] [∀ g, DecidablePred (· ∈ Q' g)]
    (fC : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (fF : ∀ g : G, FirePlan (fires g) → ℝ)
    (x : Fin (Fintype.card (RmpXIdx crews fires P' Q')) → ℝ) :
    (∑ col, rmpVec P' Q' fC fF col * x col) =
      (∑ j : Fin J, ∑ p : CrewRoute (crews j), fC j p * rmpToZ P' Q' x j p) +
        (∑ g : G, ∑ q : FirePlan (fires g), fF g q * rmpToY P' Q' x g q) := by
  rw [← Equiv.sum_comp (rmpEquiv P' Q'), Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (∑ p : CrewRoute (crews j), fC j p * rmpToZ P' Q' x j p) =
        ∑ p : CrewRoute (crews j),
          if hp : p ∈ P' j then fC j p * x (rmpEquiv P' Q' (.inl ⟨j, ⟨p, hp⟩⟩)) else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by dsimp [rmpToZ]; split_ifs <;> simp
    rw [hc, sum_dite_finset (P' j) (g := fun p ↦ fC j p.1 * x (rmpEquiv P' Q' (.inl ⟨j, p⟩)))]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [rmpVec]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hc : (∑ q : FirePlan (fires g), fF g q * rmpToY P' Q' x g q) =
        ∑ q : FirePlan (fires g),
          if hq : q ∈ Q' g then fF g q * x (rmpEquiv P' Q' (.inr ⟨g, ⟨q, hq⟩⟩)) else 0 :=
      Finset.sum_congr rfl fun q _ ↦ by dsimp [rmpToY]; split_ifs <;> simp
    rw [hc, sum_dite_finset (Q' g) (g := fun q ↦ fF g q.1 * x (rmpEquiv P' Q' (.inr ⟨g, q⟩)))]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [rmpVec]

private theorem rmp_toPrimal {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) (U : Finset (RobustCut G J))
    [∀ j, DecidablePred (· ∈ P' j)] [∀ g, DecidablePred (· ∈ Q' g)]
    (x : Fin (Fintype.card (RmpXIdx crews fires P' Q')) → ℝ) (hx0 : ∀ col, 0 ≤ x col)
    (hxE : ∀ i, ∑ col, rmpE P' Q' i col * x col = 1)
    (hxA : ∀ r, ∑ col, rmpA P' Q' U r col * x col ≤ Sum.elim (fun _ ↦ 0) (fun u ↦ u.1.rhs) r) :
    IsRmpCutLPFeasible crews fires P' Q' U (rmpToZ P' Q' x) (rmpToY P' Q' x) := by
  rw [isRmpCutLPFeasible_def, isRmpFeasible_def, isSetPartitionLPFeasible_def]
  refine ⟨⟨⟨fun g ↦ ?_, fun j ↦ ?_, fun g t ht1 htT ↦ ?_,
    fun j p ↦ by dsimp [rmpToZ]; split_ifs <;> [exact hx0 _; exact le_rfl],
    fun g q ↦ by dsimp [rmpToY]; split_ifs <;> [exact hx0 _; exact le_rfl]⟩,
    fun j p hp ↦ by simp [rmpToZ, hp], fun g q hq ↦ by simp [rmpToY, hq]⟩, fun u hu ↦ ?_⟩
  · have h := hxE (.inl g); simp only [rmpE, sum_rmpVec_mul, zero_mul, sum_const_zero, zero_add,
      ite_mul, one_mul] at h
    simpa using h
  · have h := hxE (.inr j); simp only [rmpE, sum_rmpVec_mul, zero_mul, sum_const_zero, add_zero,
      ite_mul, one_mul] at h
    simpa using h
  · have h := hxA (.inl (g, ⟨t - 1, by omega⟩))
    simp only [rmpA, sum_rmpVec_mul, Sum.elim_inl, neg_mul, sum_neg_distrib, ite_mul,
      zero_mul] at h
    have ht' : (⟨t - 1, by omega⟩ : Fin T).val + 1 = t := by dsimp; omega
    simp only [ht'] at h
    have hg : (∑ g' : G, ∑ q, (if g' = g then (fireDemand q t : ℝ) * rmpToY P' Q' x g' q else 0)) =
        ∑ q, (fireDemand q t : ℝ) * rmpToY P' Q' x g q := by
      simp [Finset.sum_ite_eq']
    linarith
  · have h := hxA (.inr ⟨u, hu⟩); simp only [rmpA, sum_rmpVec_mul, Sum.elim_inr] at h
    rwa [RobustCut.eval_def, add_comm]

private theorem rmp_fromPrimal {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) (U : Finset (RobustCut G J))
    [∀ j, DecidablePred (· ∈ P' j)] [∀ g, DecidablePred (· ∈ Q' g)]
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (h : IsRmpCutLPFeasible crews fires P' Q' U z y) :
    (∀ col, 0 ≤ rmpToX P' Q' z y col) ∧
    (∀ i, ∑ col, rmpE P' Q' i col * rmpToX P' Q' z y col = 1) ∧
    (∀ r, ∑ col, rmpA P' Q' U r col * rmpToX P' Q' z y col ≤
      Sum.elim (fun _ ↦ 0) (fun u ↦ u.1.rhs) r) ∧
    rmpToZ P' Q' (rmpToX P' Q' z y) = z ∧ rmpToY P' Q' (rmpToX P' Q' z y) = y := by
  rcases h with ⟨hRmp, hCuts⟩; rw [isRmpFeasible_def] at hRmp
  rcases hRmp with ⟨hLp, hzout, hyout⟩; rw [isSetPartitionLPFeasible_def] at hLp
  rcases hLp with ⟨hy1, hz1, hlink, hz0, hy0⟩
  have hze : rmpToZ P' Q' (rmpToX P' Q' z y) = z := by
    ext j p; dsimp [rmpToZ, rmpToX]; split_ifs with hp
    · rw [Equiv.symm_apply_apply]
    · exact (hzout j p hp).symm
  have hye : rmpToY P' Q' (rmpToX P' Q' z y) = y := by
    ext g q; dsimp [rmpToY, rmpToX]; split_ifs with hq
    · rw [Equiv.symm_apply_apply]
    · exact (hyout g q hq).symm
  refine ⟨fun col ↦ by
      dsimp [rmpToX]; rcases (rmpEquiv P' Q').symm col with ⟨j, p⟩ | ⟨g, q⟩ <;>
        [exact hz0 j p.1; exact hy0 g q.1],
      fun i ↦ ?_, fun r ↦ ?_, hze, hye⟩
  · rcases i with g | j
    · simp only [rmpE, sum_rmpVec_mul, hye, zero_mul, sum_const_zero, zero_add, ite_mul, one_mul]
      simpa using hy1 g
    · simp only [rmpE, sum_rmpVec_mul, hze, zero_mul, sum_const_zero, add_zero, ite_mul, one_mul]
      simpa using hz1 j
  · rcases r with ⟨g, t₀⟩ | u
    · simp only [rmpA, sum_rmpVec_mul, hze, hye, Sum.elim_inl, neg_mul, sum_neg_distrib,
        ite_mul, zero_mul]
      have hg : (∑ g' : G, ∑ q, (if g' = g then (fireDemand q (t₀.val + 1) : ℝ) * y g' q else 0)) =
          ∑ q, (fireDemand q (t₀.val + 1) : ℝ) * y g q := by simp [Finset.sum_ite_eq']
      linarith [hlink g (t₀.val + 1) (by omega) (by omega)]
    · simp only [rmpA, sum_rmpVec_mul, hze, hye, Sum.elim_inr]
      rw [add_comm, ← RobustCut.eval_def]; exact hCuts u.1 u.2

private theorem sum_fin_eq_sum_Icc (T : ℕ) (f : ℕ → ℝ) :
    (∑ t₀ : Fin T, f (t₀.val + 1)) = ∑ t ∈ Icc 1 T, f t :=
  Finset.sum_bij (fun t₀ _ ↦ t₀.val + 1) (fun t₀ _ ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun t ht ↦ ⟨⟨t - 1, by rw [mem_Icc] at ht; omega⟩, mem_univ _, by
      rw [mem_Icc] at ht; dsimp; omega⟩) (fun _ _ ↦ rfl)

private theorem rmp_dual_crew {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) (U : Finset (RobustCut G J))
    [DecidablePred (· ∈ U)]
    (v : G ⊕ Fin J → ℝ) (α : (G × Fin T) ⊕ ↥U → ℝ) (j : Fin J) (p : ↥(P' j)) :
    (∑ i, v i * rmpE P' Q' i (rmpEquiv P' Q' (.inl ⟨j, p⟩))) = v (.inr j) ∧
    (∑ r, α r * rmpA P' Q' U r (rmpEquiv P' Q' (.inl ⟨j, p⟩))) =
      -(∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p.1 g t : ℝ) *
          (if ht : 1 ≤ t ∧ t ≤ T then α (.inl (g, ⟨t - 1, by omega⟩)) else 0)) +
        ∑ u ∈ U, (if hu : u ∈ U then α (.inr ⟨u, hu⟩) else 0) * u.crewTerm j p.1 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    have h0 : ∑ g : G, v (.inl g) * rmpE P' Q' (.inl g) (rmpEquiv P' Q' (.inl ⟨j, p⟩)) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by simp [rmpE, rmpVec]
    rw [h0, zero_add, Finset.sum_eq_single j (fun j' _ hne ↦ by simp [rmpE, rmpVec, hne.symm])
      (fun h ↦ absurd (mem_univ _) h)]
    simp [rmpE, rmpVec]
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]; congr 1
    · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← sum_fin_eq_sum_Icc T, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t₀ _ ↦ ?_; have hlt := t₀.isLt
      simp only [rmpA, rmpVec, Equiv.symm_apply_apply]
      split_ifs with ht
      · have hteq : (⟨t₀.val + 1 - 1, by omega⟩ : Fin T) = t₀ :=
        Fin.ext (Nat.add_sub_cancel t₀.val 1)
        rw [hteq]; ring
      · omega
    · rw [← Finset.sum_coe_sort U]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [rmpA, rmpVec, u.2]

private theorem rmp_dual_fire {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) (U : Finset (RobustCut G J))
    [DecidablePred (· ∈ U)]
    (v : G ⊕ Fin J → ℝ) (α : (G × Fin T) ⊕ ↥U → ℝ) (g : G) (q : ↥(Q' g)) :
    (∑ i, v i * rmpE P' Q' i (rmpEquiv P' Q' (.inr ⟨g, q⟩))) = v (.inl g) ∧
    (∑ r, α r * rmpA P' Q' U r (rmpEquiv P' Q' (.inr ⟨g, q⟩))) =
      (∑ t ∈ Icc 1 T, (fireDemand q.1 t : ℝ) *
          (if ht : 1 ≤ t ∧ t ≤ T then α (.inl (g, ⟨t - 1, by omega⟩)) else 0)) +
        ∑ u ∈ U, (if hu : u ∈ U then α (.inr ⟨u, hu⟩) else 0) * u.fireTerm g q.1 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    have h0 : ∑ j : Fin J, v (.inr j) * rmpE P' Q' (.inr j) (rmpEquiv P' Q' (.inr ⟨g, q⟩)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [rmpE, rmpVec]
    rw [h0, add_zero, Finset.sum_eq_single g (fun g' _ hne ↦ by simp [rmpE, rmpVec, hne.symm])
      (fun h ↦ absurd (mem_univ _) h)]
    simp [rmpE, rmpVec]
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]; congr 1
    · rw [Finset.sum_eq_single g (fun g' _ hne ↦ Finset.sum_eq_zero fun t₀ _ ↦ by
        simp [rmpA, rmpVec, hne.symm]) (fun h ↦ absurd (mem_univ _) h), ← sum_fin_eq_sum_Icc T]
      refine Finset.sum_congr rfl fun t₀ _ ↦ ?_; have hlt := t₀.isLt
      simp only [rmpA, rmpVec, Equiv.symm_apply_apply, ↓reduceIte]
      split_ifs with ht
      · have hteq : (⟨t₀.val + 1 - 1, by omega⟩ : Fin T) = t₀ :=
        Fin.ext (Nat.add_sub_cancel t₀.val 1)
        rw [hteq]; ring
      · omega
    · rw [← Finset.sum_coe_sort U]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [rmpA, rmpVec, u.2]

private theorem isClosed_rmpCutPred {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) (U : Finset (RobustCut G J)) :
    IsClosed {x : PrimalSolution crews fires |
      ((∀ j p, p ∉ P' j → x.1 j p = 0) ∧ (∀ g q, q ∉ Q' g → x.2 g q = 0)) ∧
      ∀ u ∈ U, u.eval crews fires x.1 x.2 ≤ u.rhs} := by
  refine ((isClosed_forall fun j ↦ isClosed_forall fun p ↦ isClosed_forall fun _ ↦
    isClosed_eq (continuous_primalZ crews fires j p) continuous_const).inter
    (isClosed_forall fun g ↦ isClosed_forall fun q ↦ isClosed_forall fun _ ↦
    isClosed_eq (continuous_primalY crews fires g q) continuous_const)).inter
    (isClosed_forall fun u ↦ isClosed_forall fun _ ↦ isClosed_le ?_ continuous_const)
  simp_rw [RobustCut.eval_def]
  exact (continuous_finset_sum _ fun g _ ↦ continuous_finset_sum _ fun q _ ↦
    continuous_const.mul (continuous_primalY crews fires g q)).add
    (continuous_finset_sum _ fun j _ ↦ continuous_finset_sum _ fun p _ ↦
      continuous_const.mul (continuous_primalZ crews fires j p))

/-- Exact solver for the cut-augmented restricted master LP `RMP(P', Q', U)` returning either
an optimal primal-dual pair or a Farkas dual-ray infeasibility certificate. -/
noncomputable def solveRmpCutLP {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset (RobustCut G J)) :
    RmpCutOptSol crews fires P' Q' U ⊕ RmpCutDualRayWitness crews fires P' Q' U := by
  classical
  let E := rmpE P' Q'; let d : G ⊕ Fin J → ℝ := fun _ ↦ 1
  let A := rmpA P' Q' U; let b : (G × Fin T) ⊕ ↥U → ℝ := Sum.elim (fun _ ↦ 0) (fun u ↦ u.1.rhs)
  let c := rmpC P' Q'
  let hClosed := isClosed_rmpCutPred crews fires P' Q' U
  let opt := argminPrimal crews fires _ hClosed; have hspec :=
    argminPrimal_spec crews fires _ hClosed
  cases hopt : opt with
  | some xy =>
    obtain ⟨⟨hLP, hPred⟩, hmin⟩ := hspec.1 xy hopt
    have hPfeas : IsRmpCutLPFeasible crews fires P' Q' U xy.1 xy.2 :=
      ⟨(isRmpFeasible_def crews fires P' Q' xy.1 xy.2).mpr ⟨hLP, hPred.1.1, hPred.1.2⟩, hPred.2⟩
    have hx₀ := rmp_fromPrimal P' Q' U xy.1 xy.2 hPfeas
    have hbdd : ∀ x : Fin (Fintype.card (RmpXIdx crews fires P' Q')) → ℝ,
        (∀ col, 0 ≤ x col) → (∀ i, ∑ col, E i col * x col = d i) →
        (∀ r, ∑ col, A r col * x col ≤ b r) →
        setPartitionObj crews fires xy.1 xy.2 ≤ ∑ col, c col * x col := by
      intro x hx0 hxE hxA
      have hcx : (∑ col, c col * x col) = setPartitionObj crews fires (rmpToZ P' Q' x)
          (rmpToY P' Q' x) := by simp [c, rmpC, sum_rmpVec_mul, setPartitionObj_def]
      rw [hcx]
      have hf := rmp_toPrimal P' Q' U x hx0 hxE hxA
      have hrmp := (isRmpFeasible_def crews fires P' Q' _ _).mp hf.1
      exact hmin _ _ hrmp.1 ⟨⟨hrmp.2.1, hrmp.2.2⟩, hf.2⟩
    have hSD := mixed_lp_strong_duality_of_bddBelow E d A b c
      (setPartitionObj crews fires xy.1 xy.2) ⟨rmpToX P' Q' xy.1 xy.2, hx₀.1, hx₀.2.1, hx₀.2.2.1⟩
      hbdd
    let v := Classical.choose hSD; let α := Classical.choose (Classical.choose_spec hSD)
    obtain ⟨hα0, hDualCol, hDualObj⟩ := Classical.choose_spec (Classical.choose_spec hSD)
    let ρ : G → ℕ → ℝ := fun g t ↦
      if ht : 1 ≤ t ∧ t ≤ T then α (.inl (g, ⟨t - 1, by omega⟩)) else 0
    let σ : G → ℝ := fun g ↦ v (.inl g); let π : Fin J → ℝ := fun j ↦ v (.inr j)
    let αc : RobustCut G J → ℝ := fun u ↦ if hu : u ∈ U then α (.inr ⟨u, hu⟩) else 0
    have hDualFeas : IsRmpCutDualFeasible crews fires P' Q' U ρ σ π αc := by
      refine ⟨fun g t ht ↦ ?_, fun u hu ↦ by simp only [αc, hu, ↓reduceDIte]; exact hα0 _,
        fun j p hp ↦ ?_, fun g q hq ↦ ?_⟩
      · rw [mem_Icc] at ht; simp only [ρ, ht, and_self, ↓reduceDIte]; exact hα0 _
      · have hcol := hDualCol (rmpEquiv P' Q' (.inl ⟨j, ⟨p, hp⟩⟩))
        obtain ⟨hEv, hAv⟩ := rmp_dual_crew P' Q' U v α j ⟨p, hp⟩; rw [hEv, hAv] at hcol
        have hc0 : c (rmpEquiv P' Q' (.inl ⟨j, ⟨p, hp⟩⟩)) = crewRouteCost p := by
          simp [c, rmpC, rmpVec]
        rw [hc0] at hcol; rw [cutCrewReducedCost_def, crewReducedCost_def]
        change 0 ≤ crewRouteCost p - _ - π j + ∑ u ∈ U, αc u * u.crewTerm j p; linarith
      · have hcol := hDualCol (rmpEquiv P' Q' (.inr ⟨g, ⟨q, hq⟩⟩))
        obtain ⟨hEv, hAv⟩ := rmp_dual_fire P' Q' U v α g ⟨q, hq⟩; rw [hEv, hAv] at hcol
        have hc0 : c (rmpEquiv P' Q' (.inr ⟨g, ⟨q, hq⟩⟩)) = firePlanCost q := by
          simp [c, rmpC, rmpVec]
        rw [hc0] at hcol; rw [cutFireReducedCost_def, fireReducedCost_def]
        change 0 ≤ firePlanCost q + _ - σ g + ∑ u ∈ U, αc u * u.fireTerm g q; linarith
    have hObjEq : ∑ i, v i * d i - ∑ r, α r * b r =
        ∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, αc u * u.rhs := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hb0 : ∑ p : G × Fin T, α (.inl p) * b (.inl p) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [b]
      have hα_eq : (∑ u : ↥U, α (.inr u) * b (.inr u)) = ∑ u ∈ U, αc u * u.rhs := by
        rw [← Finset.sum_coe_sort U]; exact Finset.sum_congr rfl fun u _ ↦ by simp [αc, b, u.2]
      rw [hb0, zero_add, hα_eq]; simp [d, σ, π]
    rw [hObjEq] at hDualObj
    have hGap := le_antisymm hDualObj (rmpCut_weak_duality crews fires P' Q' U xy.1 xy.2 ρ σ π αc
      hPfeas hDualFeas)
    refine Sum.inl ⟨xy.1, xy.2, ρ, σ, π, αc, hPfeas, hDualFeas, hGap, fun z' y' hz' ↦ ?_⟩
    have hrmp' := (isRmpFeasible_def crews fires P' Q' z' y').mp hz'.1
    exact hmin z' y' hrmp'.1 ⟨⟨hrmp'.2.1, hrmp'.2.2⟩, hz'.2⟩
  | none =>
    have hno : ¬∃ x : Fin (Fintype.card (RmpXIdx crews fires P' Q')) → ℝ,
        (∀ col, 0 ≤ x col) ∧ (∀ i, ∑ col, E i col * x col = d i) ∧
        (∀ r, ∑ col, A r col * x col ≤ b r) := by
      rintro ⟨x, hx0, hxE, hxA⟩
      have hf := rmp_toPrimal P' Q' U x hx0 hxE hxA
      have hrmp := (isRmpFeasible_def crews fires P' Q' _ _).mp hf.1
      exact absurd ⟨rmpToZ P' Q' x, rmpToY P' Q' x, hrmp.1, ⟨hrmp.2.1, hrmp.2.2⟩, hf.2⟩
        (hspec.2.mp hopt)
    have hFarkas := (mixed_lp_farkas E d A b).not.mp hno; push Not at hFarkas
    let v := Classical.choose hFarkas; let α := Classical.choose (Classical.choose_spec hFarkas)
    obtain ⟨hα0, hCol, hNeg⟩ := Classical.choose_spec (Classical.choose_spec hFarkas)
    let ρ : G → ℕ → ℝ := fun g t ↦
      if ht : 1 ≤ t ∧ t ≤ T then α (.inl (g, ⟨t - 1, by omega⟩)) else 0
    let σ : G → ℝ := fun g ↦ -v (.inl g); let π : Fin J → ℝ := fun j ↦ -v (.inr j)
    let αc : RobustCut G J → ℝ := fun u ↦ if hu : u ∈ U then α (.inr ⟨u, hu⟩) else 0
    have hRay : IsRmpCutDualRay crews fires P' Q' U ρ σ π αc := by
      refine ⟨fun g t ht ↦ ?_, fun u hu ↦ by simp only [αc, hu, ↓reduceDIte]; exact hα0 _,
        fun j p hp ↦ ?_, fun g q hq ↦ ?_⟩
      · rw [mem_Icc] at ht; simp only [ρ, ht, and_self, ↓reduceDIte]; exact hα0 _
      · have hcol := hCol (rmpEquiv P' Q' (.inl ⟨j, ⟨p, hp⟩⟩))
        obtain ⟨hEv, hAv⟩ := rmp_dual_crew P' Q' U v α j ⟨p, hp⟩; rw [hEv, hAv] at hcol
        change ∑ g, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t -
          ∑ u ∈ U, αc u * u.crewTerm j p + π j ≤ 0; dsimp [π]; linarith
      · have hcol := hCol (rmpEquiv P' Q' (.inr ⟨g, ⟨q, hq⟩⟩))
        obtain ⟨hEv, hAv⟩ := rmp_dual_fire P' Q' U v α g ⟨q, hq⟩; rw [hEv, hAv] at hcol
        change -∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t -
          ∑ u ∈ U, αc u * u.fireTerm g q + σ g ≤ 0; dsimp [σ]; linarith
    have hPos : 0 < ∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, αc u * u.rhs := by
      have hNeg' : ∑ i, v i * d i + ∑ r, α r * b r < 0 := hNeg
      have hb0 : ∑ p : G × Fin T, α (.inl p) * b (.inl p) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [b]
      have hα_eq : (∑ u : ↥U, α (.inr u) * b (.inr u)) = ∑ u ∈ U, αc u * u.rhs := by
        rw [← Finset.sum_coe_sort U]; exact Finset.sum_congr rfl fun u _ ↦ by simp [αc, b, u.2]
      have hObj : (∑ i, v i * d i + ∑ r, α r * b r) =
          -(∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, αc u * u.rhs) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hb0, zero_add, hα_eq]
        simp only [σ, π, d, mul_one, Finset.sum_neg_distrib]; ring
      linarith
    exact Sum.inr ⟨ρ, σ, π, αc, hRay, hPos⟩

private theorem isClosed_rmpIPPred {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) :
    IsClosed {x : PrimalSolution crews fires |
      ((∀ j p, p ∉ P' j → x.1 j p = 0) ∧ (∀ g q, q ∉ Q' g → x.2 g q = 0)) ∧
      (∀ j p, x.1 j p = 0 ∨ x.1 j p = 1) ∧ (∀ g q, x.2 g q = 0 ∨ x.2 g q = 1)} :=
  ((isClosed_forall fun j ↦ isClosed_forall fun p ↦ isClosed_forall fun _ ↦
    isClosed_eq (continuous_primalZ crews fires j p) continuous_const).inter
    (isClosed_forall fun g ↦ isClosed_forall fun q ↦ isClosed_forall fun _ ↦
    isClosed_eq (continuous_primalY crews fires g q) continuous_const)).inter
    ((isClosed_forall fun j ↦ isClosed_forall fun p ↦
      (isClosed_eq (continuous_primalZ crews fires j p) continuous_const).union
      (isClosed_eq (continuous_primalZ crews fires j p) continuous_const)).inter
      (isClosed_forall fun g ↦ isClosed_forall fun q ↦
      (isClosed_eq (continuous_primalY crews fires g q) continuous_const).union
      (isClosed_eq (continuous_primalY crews fires g q) continuous_const)))

/-- Exact solver for the restricted master integer program `RMP_IP(P', Q')`. -/
noncomputable def solveRmpIP {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) : Option (PrimalSolution crews fires) :=
  argminPrimal crews fires _ (isClosed_rmpIPPred crews fires P' Q')

/-- Exact optimality and infeasibility specification of `solveRmpIP`. -/
theorem solveRmpIP_spec {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) :
    (∀ xy, solveRmpIP crews fires P' Q' = some xy →
      IsRmpIPFeasible crews fires P' Q' xy.1 xy.2 ∧
      ∀ z' y', IsRmpIPFeasible crews fires P' Q' z' y' →
        setPartitionObj crews fires xy.1 xy.2 ≤ setPartitionObj crews fires z' y') ∧
    (solveRmpIP crews fires P' Q' = none ↔
      ¬∃ z y, IsRmpIPFeasible crews fires P' Q' z y) := by
  have hiff : ∀ z y, (IsSetPartitionLPFeasible crews fires z y ∧
      (((∀ j p, p ∉ P' j → z j p = 0) ∧ (∀ g q, q ∉ Q' g → y g q = 0)) ∧
      (∀ j p, z j p = 0 ∨ z j p = 1) ∧ (∀ g q, y g q = 0 ∨ y g q = 1))) ↔
      IsRmpIPFeasible crews fires P' Q' z y := fun _ _ ↦ by
    simp [isRmpIPFeasible_def, isRmpFeasible_def, and_assoc]
  have hsp := argminPrimal_spec crews fires _ (isClosed_rmpIPPred crews fires P' Q')
  refine ⟨fun xy hxy ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hsp.1 xy hxy
    exact ⟨(hiff xy.1 xy.2).mp h1, fun z' y' hz' ↦
      have hc := (hiff z' y').mpr hz'; h2 z' y' hc.1 hc.2⟩
  · constructor
    · intro hnone ⟨z, y, hIP⟩; exact hsp.2.mp hnone ⟨z, y, (hiff z y).mpr hIP⟩
    · intro hno; apply hsp.2.mpr; rintro ⟨z, y, h⟩; exact hno ⟨z, y, (hiff z y).mp h⟩

end MasterCutLP

end Papers.arxiv_2605_04510
