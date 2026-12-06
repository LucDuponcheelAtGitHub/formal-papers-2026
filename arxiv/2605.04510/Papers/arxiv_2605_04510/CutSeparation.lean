module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonard Boussioux, Alexandre Jacquillat,
   Ryne Reger, Jacob Wachspress, "Predictive and Prescriptive AI toward Optimizing Wildfire
   Suppression", arXiv:2605.04510 (v1), https://arxiv.org/abs/2605.04510v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2605_04510.CuttingPlanes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A-GUB Dominance, CGLP Separation, Enumeration, and Matroid Cut Strengthening

This module formalizes the polyhedral dominance and strict tightness of augmented GUB (A-GUB) cuts
over GUB cover cuts, cut-generating linear program (CGLP) separation, minimal GUB cover
enumeration, and uniform-matroid greedy cut strengthening for the two-sided set-partitioning
wildfire suppression formulation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04510.gubRelaxationSet`, `Papers.arxiv_2605_04510.agubRelaxationSet`,
  `Papers.arxiv_2605_04510.agubCuts_dominate_gubCuts`,
  `Papers.arxiv_2605_04510.exists_gubFeasible_not_agubFeasible`,
  `Papers.arxiv_2605_04510.agubRelaxationSet_ssubset_gubRelaxationSet_exists`
- `Papers.arxiv_2605_04510.unusedCrews`, `Papers.arxiv_2605_04510.cglpObj`,
  `Papers.arxiv_2605_04510.IsCglpFeasible`,
  `Papers.arxiv_2605_04510.exists_violated_agubCut_iff_cglp_pos`
- `Papers.arxiv_2605_04510.enumerateMinimalGubCuts`,
  `Papers.arxiv_2605_04510.mem_enumerateMinimalGubCuts_spec`
- `Papers.arxiv_2605_04510.strengthenGround`, `Papers.arxiv_2605_04510.strengthenRank`,
  `Papers.arxiv_2605_04510.strengthenMatroid`,
  `Papers.arxiv_2605_04510.strengthenMatroid_indep_iff`,
  `Papers.arxiv_2605_04510.strengthenTargets`,
  `Papers.arxiv_2605_04510.strengthenTargets_feasible_of_indep`,
  `Papers.arxiv_2605_04510.strengthenTargets_surjective`,
  `Papers.arxiv_2605_04510.strengthenGreedy_optimal_indep`,
  `Papers.arxiv_2605_04510.strengthenGreedy_solves_minimax`,
  `Papers.arxiv_2605_04510.gubExample_strengthenGreedy_targets`

## Source correspondence

Corresponds to Section 5.2 (Proposition 3, the `10`-crew `3`-fire strict tightness example, and
CGLP `Problem (10)`) and Electronic Companion Appendices B.5–B.7 (EC.2.5–EC.2.7: Details on
GUB cuts and strengthening procedure, Algorithm 6, Problem `(EC.2)`, the strengthened
`10`-crew `2`-fire cut check, Proposition EC.2, and Proof of Proposition 3) of `main.tex`
(`arXiv:2605.04510v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. A-GUB Polyhedral Dominance and Strict Tightness -/

section DominanceAndTightness

variable {T J : ℕ} {G : Type*}

/-- LP relaxation augmented with all GUB cover inequalities (`ℱ₁`). -/
def gubRelaxationSet (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    Set ((∀ j : Fin J, CrewRoute (crews j) → ℝ) × (∀ g : G, FirePlan (fires g) → ℝ)) :=
  {x | IsSetPartitionLPFeasible crews fires x.1 x.2 ∧
    ∀ (t : ℕ), 1 ≤ t → t ≤ T → ∀ (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ),
      J < (∑ g ∈ G_u, D g) + J_u.card →
      (∑ g ∈ G_u, ∑ q : FirePlan (fires g),
        (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * x.2 g q) +
      (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
        (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * x.1 j p) ≤
        (G_u.card : ℝ) + (J_u.card : ℝ) - 1}

/-- Definitional formula for `gubRelaxationSet`. -/
theorem gubRelaxationSet_def (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    gubRelaxationSet crews fires =
      {x | IsSetPartitionLPFeasible crews fires x.1 x.2 ∧
        ∀ (t : ℕ), 1 ≤ t → t ≤ T → ∀ (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ),
          J < (∑ g ∈ G_u, D g) + J_u.card →
          (∑ g ∈ G_u, ∑ q : FirePlan (fires g),
            (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * x.2 g q) +
          (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
            (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * x.1 j p) ≤
            (G_u.card : ℝ) + (J_u.card : ℝ) - 1} := by rfl

/-- Membership characterization for `gubRelaxationSet`. -/
theorem mem_gubRelaxationSet {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {x : (∀ j : Fin J, CrewRoute (crews j) → ℝ) × (∀ g : G, FirePlan (fires g) → ℝ)} :
    x ∈ gubRelaxationSet crews fires ↔
      IsSetPartitionLPFeasible crews fires x.1 x.2 ∧
      ∀ (t : ℕ), 1 ≤ t → t ≤ T → ∀ (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ),
        J < (∑ g ∈ G_u, D g) + J_u.card →
        (∑ g ∈ G_u, ∑ q : FirePlan (fires g),
          (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * x.2 g q) +
        (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
          (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * x.1 j p) ≤
          (G_u.card : ℝ) + (J_u.card : ℝ) - 1 := by exact Iff.rfl

/-- LP relaxation augmented with all augmented GUB (A-GUB) inequalities (`ℱ₂`). -/
def agubRelaxationSet [DecidableEq G] (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    Set ((∀ j : Fin J, CrewRoute (crews j) → ℝ) × (∀ g : G, FirePlan (fires g) → ℝ)) :=
  {x | IsSetPartitionLPFeasible crews fires x.1 x.2 ∧
    ∀ (t : ℕ), 1 ≤ t → t ≤ T →
      ∀ (G_u : Finset G) (J_u : Finset (Fin J)) (δ : G → ℕ → ℝ) (K_u : ℝ),
        (∀ g ∈ G_u, ∀ d ≤ J, 0 ≤ δ g d ∧ δ g d ≤ 1) →
        (∀ S ∈ agubBudgetSet J G_u J_u, ∑ p ∈ S, δ p.1 p.2 ≤ K_u) →
        (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
          (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * x.2 g q) +
        (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
          (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * x.1 j p) ≤
          (J_u.card : ℝ) + K_u}

/-- Definitional formula for `agubRelaxationSet`. -/
theorem agubRelaxationSet_def [DecidableEq G] (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) :
    agubRelaxationSet crews fires =
      {x | IsSetPartitionLPFeasible crews fires x.1 x.2 ∧
        ∀ (t : ℕ), 1 ≤ t → t ≤ T →
          ∀ (G_u : Finset G) (J_u : Finset (Fin J)) (δ : G → ℕ → ℝ) (K_u : ℝ),
            (∀ g ∈ G_u, ∀ d ≤ J, 0 ≤ δ g d ∧ δ g d ≤ 1) →
            (∀ S ∈ agubBudgetSet J G_u J_u, ∑ p ∈ S, δ p.1 p.2 ≤ K_u) →
            (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
              (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * x.2 g q) +
            (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
              (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * x.1 j p) ≤
              (J_u.card : ℝ) + K_u} := by rfl

/-- Membership characterization for `agubRelaxationSet`. -/
theorem mem_agubRelaxationSet [DecidableEq G] {crews : Fin J → CrewSpec T G}
    {fires : G → FireSpec T J}
    {x : (∀ j : Fin J, CrewRoute (crews j) → ℝ) × (∀ g : G, FirePlan (fires g) → ℝ)} :
    x ∈ agubRelaxationSet crews fires ↔
      IsSetPartitionLPFeasible crews fires x.1 x.2 ∧
      ∀ (t : ℕ), 1 ≤ t → t ≤ T →
        ∀ (G_u : Finset G) (J_u : Finset (Fin J)) (δ : G → ℕ → ℝ) (K_u : ℝ),
          (∀ g ∈ G_u, ∀ d ≤ J, 0 ≤ δ g d ∧ δ g d ≤ 1) →
          (∀ S ∈ agubBudgetSet J G_u J_u, ∑ p ∈ S, δ p.1 p.2 ≤ K_u) →
          (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
            (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * x.2 g q) +
          (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
            (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * x.1 j p) ≤
            (J_u.card : ℝ) + K_u := by exact Iff.rfl

/-- Polyhedral dominance of augmented GUB cuts over GUB cover cuts: every LP solution satisfying
all A-GUB inequalities also satisfies all GUB cover inequalities (`ℱ₂ ⊆ ℱ₁`). -/
theorem agubCuts_dominate_gubCuts [DecidableEq G] (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) : agubRelaxationSet crews fires ⊆ gubRelaxationSet crews fires := by
  rintro ⟨z, y⟩ hx; rcases mem_agubRelaxationSet.mp hx with ⟨hLP, hagub⟩
  refine mem_gubRelaxationSet.mpr ⟨hLP, fun t ht1 ht2 G_u J_u D hcover ↦ ?_⟩
  obtain ⟨_, hδ, hK⟩ := gubCover_as_agubCover J G_u J_u D hcover
  have hcut := hagub t ht1 ht2 G_u J_u (fun g d ↦ if D g ≤ d then (1 : ℝ) else 0)
    ((G_u.card : ℝ) - 1) (fun g hg d hd ↦ ⟨by split_ifs <;> norm_num, hδ g hg d hd⟩) hK
  rw [gubCover_fire_lhs] at hcut; linarith

private def witnessF0Nat (d : ℕ) : ℕ := if d = 0 then 0 else if d ≤ 2 then 1 else 10

private def witnessF2Nat (d : ℕ) : ℕ :=
  if d ≤ 6 then 0 else if d = 7 then 8 else if d ≤ 9 then 9 else 10

private def witnessFDefNat (D : Fin 3 → ℕ) (g : Fin 3) : ℕ :=
  if g = 0 then witnessF0Nat (D 0) else if g = 1 then witnessF0Nat (D 1) else witnessF2Nat (D 2)

private def witnessCDefNat (G_u : Finset (Fin 3)) (j : Fin 10) : ℕ :=
  (if j.val < 2 ∧ (0 : Fin 3) ∈ G_u then 9 else 0) +
  (if 2 ≤ j.val ∧ j.val < 4 ∧ (1 : Fin 3) ∈ G_u then 9 else 0) +
  (if (2 : Fin 3) ∈ G_u then if j.val < 4 then 1 else 10 else 0)

private theorem witness_crew_eval_eq (G_u : Finset (Fin 3)) (j : Fin 10) :
    (if j.val < 2 then
        (9 / 10 : ℝ) * (if (if (0 : Fin 3) ∈ G_u then 1 else 0) = 0 then 1 else 0) +
        (1 / 10) * (if (if (2 : Fin 3) ∈ G_u then 1 else 0) = 0 then 1 else 0)
      else if j.val < 4 then
        (9 / 10) * (if (if (1 : Fin 3) ∈ G_u then 1 else 0) = 0 then 1 else 0) +
        (1 / 10) * (if (if (2 : Fin 3) ∈ G_u then 1 else 0) = 0 then 1 else 0)
      else if (if (2 : Fin 3) ∈ G_u then 1 else 0) = 0 then 1 else 0) =
      1 - (witnessCDefNat G_u j : ℝ) / 10 := by
  fin_cases j <;> by_cases h0 : (0 : Fin 3) ∈ G_u <;> by_cases h1 : (1 : Fin 3) ∈ G_u <;>
    by_cases h2 : (2 : Fin 3) ∈ G_u <;> simp [witnessCDefNat, h0, h1, h2] <;> norm_num

private theorem witness_gub_t2_nat (b₀ b₁ b₂ : Bool) (D₀ D₁ D₂ n₀ n₁ n₂ : ℕ)
    (hn₀ : n₀ ≤ 2) (hn₁ : n₁ ≤ 2) (hn₂ : n₂ ≤ 6)
    (hcov : 11 ≤ (if b₀ then D₀ else 0) + (if b₁ then D₁ else 0) + (if b₂ then D₂ else 0) +
      n₀ + n₁ + n₂) :
    10 ≤ (if b₀ then witnessF0Nat D₀ + 9 * n₀ else 0) +
      (if b₁ then witnessF0Nat D₁ + 9 * n₁ else 0) +
      (if b₂ then witnessF2Nat D₂ + n₀ + n₁ + 10 * n₂ else 0) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> dsimp only [witnessF0Nat, witnessF2Nat] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcov ⊢ <;> (try split_ifs) <;> omega

private theorem witness_gub_t2_finset_nat (G_u : Finset (Fin 3)) (J_u : Finset (Fin 10))
    (D : Fin 3 → ℕ) (hcover : 10 < (∑ g ∈ G_u, D g) + J_u.card) :
    10 ≤ (∑ g ∈ G_u, witnessFDefNat D g) + (∑ j ∈ J_u, witnessCDefNat G_u j) := by
  classical
  let J₀ := J_u.filter (fun j : Fin 10 ↦ j.val < 2)
  let J₁ := J_u.filter (fun j : Fin 10 ↦ 2 ≤ j.val ∧ j.val < 4)
  let J₂ := J_u.filter (fun j : Fin 10 ↦ 4 ≤ j.val)
  have hJ_card : J_u.card = J₀.card + J₁.card + J₂.card := by
    have hsum := Finset.sum_congr rfl (fun j (_ : j ∈ J_u) ↦
      (by split_ifs <;> omega : (if j.val < 2 then 1 else 0) +
        (if 2 ≤ j.val ∧ j.val < 4 then 1 else 0) + (if 4 ≤ j.val then 1 else 0) = 1))
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      smul_eq_mul, mul_one] at hsum
    exact hsum.symm
  have hJ₀_le : J₀.card ≤ 2 := (Finset.card_le_card (t := {(0 : Fin 10), 1}) (fun j hj ↦ by
    have := (Finset.mem_filter.mp hj).2; fin_cases j <;> simp_all)).trans_eq (by decide)
  have hJ₁_le : J₁.card ≤ 2 := (Finset.card_le_card (t := {(2 : Fin 10), 3}) (fun j hj ↦ by
    have := (Finset.mem_filter.mp hj).2; fin_cases j <;> simp_all)).trans_eq (by decide)
  have hJ₂_le : J₂.card ≤ 6 :=
    (Finset.card_le_card (t := {(4 : Fin 10), 5, 6, 7, 8, 9}) (fun j hj ↦ by
      have := (Finset.mem_filter.mp hj).2; fin_cases j <;> simp_all)).trans_eq (by decide)
  have hsum_Gu : ∀ (h : Fin 3 → ℕ), (∑ g ∈ G_u, h g) =
      (if decide ((0 : Fin 3) ∈ G_u) then h 0 else 0) +
      (if decide ((1 : Fin 3) ∈ G_u) then h 1 else 0) +
      (if decide ((2 : Fin 3) ∈ G_u) then h 2 else 0) := fun h ↦ by
    have h1 : (∑ g ∈ G_u, h g) = ∑ g : Fin 3, if g ∈ G_u then h g else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext g; simp
    rw [h1, Fin.sum_univ_three]; simp
  have hsum_ite : ∀ (c : ℕ) (P : Fin 10 → Prop) [DecidablePred P],
      (∑ j ∈ J_u, c * (if P j then 1 else 0)) = c * (J_u.filter P).card := fun c P _ ↦ by
    rw [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
  have hc_sum : (∑ j ∈ J_u, witnessCDefNat G_u j) =
      (if decide ((0 : Fin 3) ∈ G_u) then 9 * J₀.card else 0) +
      (if decide ((1 : Fin 3) ∈ G_u) then 9 * J₁.card else 0) +
      (if decide ((2 : Fin 3) ∈ G_u) then J₀.card + J₁.card + 10 * J₂.card else 0) := by
    have hpt : ∀ j : Fin 10, witnessCDefNat G_u j =
        (if decide ((0 : Fin 3) ∈ G_u) then 9 * (if j.val < 2 then 1 else 0) else 0) +
        (if decide ((1 : Fin 3) ∈ G_u) then
          9 * (if 2 ≤ j.val ∧ j.val < 4 then 1 else 0) else 0) +
        (if decide ((2 : Fin 3) ∈ G_u) then
          (if j.val < 2 then 1 else 0) + (if 2 ≤ j.val ∧ j.val < 4 then 1 else 0) +
          10 * (if 4 ≤ j.val then 1 else 0) else 0) := fun j ↦ by
      dsimp only [witnessCDefNat]
      by_cases h0 : (0 : Fin 3) ∈ G_u <;> by_cases h1 : (1 : Fin 3) ∈ G_u <;>
        by_cases h2 : (2 : Fin 3) ∈ G_u <;> simp [h0, h1, h2] <;> split_ifs <;> omega
    rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_add_distrib, Finset.sum_add_distrib]
    by_cases h0 : (0 : Fin 3) ∈ G_u <;> by_cases h1 : (1 : Fin 3) ∈ G_u <;>
      by_cases h2 : (2 : Fin 3) ∈ G_u <;>
      simp only [h0, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_add_distrib, Finset.sum_const_zero, hsum_ite, Finset.sum_boole, Nat.cast_id,
        J₀, J₁, J₂]
  have hD_eq := hsum_Gu D; have hf_eq := hsum_Gu (witnessFDefNat D)
  have hnat := witness_gub_t2_nat
    (decide ((0 : Fin 3) ∈ G_u)) (decide ((1 : Fin 3) ∈ G_u)) (decide ((2 : Fin 3) ∈ G_u))
    (D 0) (D 1) (D 2) J₀.card J₁.card J₂.card hJ₀_le hJ₁_le hJ₂_le
    (by rw [hD_eq, hJ_card] at hcover; revert hcover; split_ifs <;> omega)
  have hf0 : witnessFDefNat D 0 = witnessF0Nat (D 0) := rfl
  have hf1 : witnessFDefNat D 1 = witnessF0Nat (D 1) := rfl
  have hf2 : witnessFDefNat D 2 = witnessF2Nat (D 2) := rfl
  rw [hf_eq, hc_sum, hf0, hf1, hf2]; revert hnat; split_ifs <;> omega

private theorem witness_agub_budget (S : Finset (Fin 3 × ℕ))
    (hS : S ∈ agubBudgetSet 10 (Finset.univ : Finset (Fin 3)) ∅) :
    ∑ p ∈ S, (if p.1 = 2 then (if 9 ≤ p.2 then (1 : ℝ) else if 7 ≤ p.2 then 1 / 2 else 0)
      else (if 2 ≤ p.2 then 1 / 2 else 0)) ≤ 1 := by
  classical
  let δ : Fin 3 → ℕ → ℝ := fun g d ↦
    if g = 2 then (if 9 ≤ d then 1 else if 7 ≤ d then 1 / 2 else 0)
    else (if 2 ≤ d then 1 / 2 else 0)
  rcases mem_agubBudgetSet.mp hS with ⟨_, hS_budget, hS_uniq⟩
  have hS_part : S = (Finset.univ : Finset (Fin 3)).biUnion
      (fun g ↦ S.filter (fun x ↦ x.1 = g)) := by ext x; simp
  let d_val : Fin 3 → ℕ := fun g ↦ ∑ x ∈ S.filter (fun x ↦ x.1 = g), x.2
  have hd_sum : d_val 0 + d_val 1 + d_val 2 ≤ 10 := by
    have hsplit : (∑ x ∈ S, x.2) = d_val 0 + d_val 1 + d_val 2 := by
      conv_lhs => rw [hS_part]
      rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)), Fin.sum_univ_three]
    omega
  have hδ_g :
      ∀ g : Fin 3, (∑ x ∈ S.filter (fun x ↦ x.1 = g), δ x.1 x.2) = δ g (d_val g) := fun g ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hS_uniq g (Finset.mem_univ g)) with h0 | h1
    · rw [Finset.card_eq_zero] at h0; simp [d_val, h0, δ]
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hxf := Finset.mem_filter.mp (hx ▸ Finset.mem_singleton_self x)
      dsimp only [d_val]; rw [hx, Finset.sum_singleton, Finset.sum_singleton, hxf.2]
  have hsplit_r : (∑ p ∈ S, δ p.1 p.2) = δ 0 (d_val 0) + δ 1 (d_val 1) + δ 2 (d_val 2) := by
    conv_lhs => rw [hS_part]
    rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)), Fin.sum_univ_three,
      hδ_g 0, hδ_g 1, hδ_g 2]
  change ∑ p ∈ S, δ p.1 p.2 ≤ 1
  rw [hsplit_r]; dsimp only [δ]; split_ifs <;> first | omega | norm_num

private abbrev witnessCrews : Fin 10 → CrewSpec 2 (Fin 3) := fun _ ↦ twoPeriodCrewSpec (Fin 3)

private noncomputable abbrev witnessFires : Fin 3 → FireSpec 2 10 := fun _ ↦ twoPeriodFireSpec

/-- Strict tightness of augmented GUB cuts over GUB cover cuts: on a `3`-fire, `10`-crew,
`2`-period instance, there exists a fractional point `(z*, y*)` satisfying all LP constraints and
all GUB cover cuts (`∈ ℱ₁`) that strictly violates an A-GUB cut (`∉ ℱ₂`). -/
theorem exists_gubFeasible_not_agubFeasible :
    ∃ (crews : Fin 10 → CrewSpec 2 (Fin 3)) (fires : Fin 3 → FireSpec 2 10)
      (z : ∀ j : Fin 10, CrewRoute (crews j) → ℝ) (y : ∀ g : Fin 3, FirePlan (fires g) → ℝ),
      (z, y) ∈ gubRelaxationSet crews fires ∧ (z, y) ∉ agubRelaxationSet crews fires := by
  classical
  let crews := witnessCrews; let fires := witnessFires
  let z : ∀ j : Fin 10, CrewRoute (crews j) → ℝ := fun j p ↦
    if j.val < 2 then
      if p = twoPeriodWorkRoute 0 then 9 / 10 else if p = twoPeriodWorkRoute 2 then 1 / 10 else 0
    else if j.val < 4 then
      if p = twoPeriodWorkRoute 1 then 9 / 10 else if p = twoPeriodWorkRoute 2 then 1 / 10 else 0
    else if p = twoPeriodWorkRoute 2 then 1 else 0
  let y : ∀ g : Fin 3, FirePlan (fires g) → ℝ := fun g q ↦
    if g = 0 then
      if q = twoPeriodPlan 0 (by omega) then 1 / 10
      else if q = twoPeriodPlan 2 (by omega) then 9 / 10 else 0
    else if g = 1 then
      if q = twoPeriodPlan 0 (by omega) then 1 / 10
      else if q = twoPeriodPlan 2 (by omega) then 9 / 10 else 0
    else if q = twoPeriodPlan 6 (by omega) then 8 / 10
      else if q = twoPeriodPlan 7 (by omega) then 1 / 10
      else if q = twoPeriodPlan 9 (by omega) then 1 / 10 else 0
  have h02r : twoPeriodWorkRoute (0 : Fin 3) ≠ twoPeriodWorkRoute 2 :=
    fun h ↦ absurd (twoPeriodWorkRoute_inj h) (by decide)
  have h12r : twoPeriodWorkRoute (1 : Fin 3) ≠ twoPeriodWorkRoute 2 :=
    fun h ↦ absurd (twoPeriodWorkRoute_inj h) (by decide)
  have h02p : twoPeriodPlan 0 (by omega) ≠ twoPeriodPlan 2 (by omega) :=
    fun h ↦ absurd (twoPeriodPlan_inj _ _ h) (by omega)
  have h67p : twoPeriodPlan 6 (by omega) ≠ twoPeriodPlan 7 (by omega) :=
    fun h ↦ absurd (twoPeriodPlan_inj _ _ h) (by omega)
  have h69p : twoPeriodPlan 6 (by omega) ≠ twoPeriodPlan 9 (by omega) :=
    fun h ↦ absurd (twoPeriodPlan_inj _ _ h) (by omega)
  have h79p : twoPeriodPlan 7 (by omega) ≠ twoPeriodPlan 9 (by omega) :=
    fun h ↦ absurd (twoPeriodPlan_inj _ _ h) (by decide)
  have hy_eval : ∀ (g : Fin 3) (f : FirePlan (fires g) → ℝ),
      (∑ q : FirePlan (fires g), f q * y g q) =
        if g = 0 then
          (1 / 10) * f (twoPeriodPlan 0 (by omega)) + (9 / 10) * f (twoPeriodPlan 2 (by omega))
        else if g = 1 then
          (1 / 10) * f (twoPeriodPlan 0 (by omega)) + (9 / 10) * f (twoPeriodPlan 2 (by omega))
        else (8 / 10) * f (twoPeriodPlan 6 (by omega)) +
          (1 / 10) * f (twoPeriodPlan 7 (by omega)) +
          (1 / 10) * f (twoPeriodPlan 9 (by omega)) := fun g f ↦ by
    by_cases hg0 : g = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg0 h)]
      have hcongr : (∑ q : FirePlan (fires g), f q * y g q) = ∑ q : FirePlan (fires g),
          f q * (if q = twoPeriodPlan 0 (by omega) then 1 / 10
            else if q = twoPeriodPlan 2 (by omega) then 9 / 10 else 0) :=
        Finset.sum_congr rfl fun q _ ↦ by
          dsimp only [y]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg0 h)]
      rw [hcongr, sum_mul_ite_two h02p (1 / 10) (9 / 10) f]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg0)]; by_cases hg1 : g = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg1 h)]
        have hcongr : (∑ q : FirePlan (fires g), f q * y g q) = ∑ q : FirePlan (fires g),
            f q * (if q = twoPeriodPlan 0 (by omega) then 1 / 10
              else if q = twoPeriodPlan 2 (by omega) then 9 / 10 else 0) :=
          Finset.sum_congr rfl fun q _ ↦ by
            dsimp only [y]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg0),
              ite_eq_left_iff.mpr (fun h ↦ absurd hg1 h)]
        rw [hcongr, sum_mul_ite_two h02p (1 / 10) (9 / 10) f]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg1)]
        have hcongr : (∑ q : FirePlan (fires g), f q * y g q) = ∑ q : FirePlan (fires g),
            f q * (if q = twoPeriodPlan 6 (by omega) then 8 / 10
              else if q = twoPeriodPlan 7 (by omega) then 1 / 10
              else if q = twoPeriodPlan 9 (by omega) then 1 / 10 else 0) :=
          Finset.sum_congr rfl fun q _ ↦ by
            dsimp only [y]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hg1)]
        rw [hcongr, sum_mul_ite_three h67p h69p h79p (8 / 10) (1 / 10) (1 / 10) f]
  have hz_eval : ∀ (j : Fin 10) (f : CrewRoute (crews j) → ℝ),
      (∑ p : CrewRoute (crews j), f p * z j p) =
        if j.val < 2 then (9 / 10) * f (twoPeriodWorkRoute 0) + (1 / 10) * f (twoPeriodWorkRoute 2)
        else if j.val < 4 then
          (9 / 10) * f (twoPeriodWorkRoute 1) + (1 / 10) * f (twoPeriodWorkRoute 2)
        else f (twoPeriodWorkRoute 2) := fun j f ↦ by
    by_cases h2 : j.val < 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      have hcongr : (∑ p : CrewRoute (crews j), f p * z j p) = ∑ p : CrewRoute (crews j),
          f p * (if p = twoPeriodWorkRoute 0 then 9 / 10
            else if p = twoPeriodWorkRoute 2 then 1 / 10 else 0) :=
        Finset.sum_congr rfl fun p _ ↦ by
          dsimp only [z]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      rw [hcongr, sum_mul_ite_two h02r (9 / 10) (1 / 10) f]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; by_cases h4 : j.val < 4
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h4 h)]
        have hcongr : (∑ p : CrewRoute (crews j), f p * z j p) = ∑ p : CrewRoute (crews j),
            f p * (if p = twoPeriodWorkRoute 1 then 9 / 10
              else if p = twoPeriodWorkRoute 2 then 1 / 10 else 0) :=
          Finset.sum_congr rfl fun p _ ↦ by
            dsimp only [z]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_left_iff.mpr (fun h ↦ absurd h4 h)]
        rw [hcongr, sum_mul_ite_two h12r (9 / 10) (1 / 10) f]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h4)]
        have hcongr : (∑ p : CrewRoute (crews j), f p * z j p) = ∑ p : CrewRoute (crews j),
            f p * (if p = twoPeriodWorkRoute 2 then 1 else 0) :=
          Finset.sum_congr rfl fun p _ ↦ by
            dsimp only [z]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h4)]
        rw [hcongr, sum_mul_ite_one (twoPeriodWorkRoute 2) 1 f, one_mul]
  refine ⟨crews, fires, z, y, ?_, ?_⟩
  · rw [mem_gubRelaxationSet, isSetPartitionLPFeasible_def]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro g; have := hy_eval g (fun _ ↦ 1); simp only [one_mul] at this
      rw [this]; split_ifs <;> norm_num
    · intro j; have := hz_eval j (fun _ ↦ 1); simp only [one_mul] at this
      rw [this]; split_ifs <;> norm_num
    · intro g t ht1 ht2; rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
      · have hlhs : (∑ q : FirePlan (fires g), (fireDemand q 1 : ℝ) * y g q) = 0 := by
          rw [hy_eval g (fun q ↦ (fireDemand q 1 : ℝ))]
          simp [twoPeriodPlan_demand (Or.inl rfl)]
        have hrhs : (∑ j : Fin 10, ∑ p : CrewRoute (crews j),
            (crewAssign p g 1 : ℝ) * z j p) = 0 := Finset.sum_eq_zero fun j _ ↦ by
          rw [hz_eval j (fun p ↦ (crewAssign p g 1 : ℝ))]
          simp [twoPeriodWorkRoute_assign _ _ (Or.inl rfl)]
        linarith
      · have hlhs : (∑ q : FirePlan (fires g), (fireDemand q 2 : ℝ) * y g q) =
            if g = 0 then 18 / 10 else if g = 1 then 18 / 10 else 64 / 10 := by
          rw [hy_eval g (fun q ↦ (fireDemand q 2 : ℝ))]
          simp [twoPeriodPlan_demand (Or.inr rfl)]; split_ifs <;> norm_num
        have hrhs : (∑ j : Fin 10, ∑ p : CrewRoute (crews j),
            (crewAssign p g 2 : ℝ) * z j p) =
            if g = 0 then 18 / 10 else if g = 1 then 18 / 10 else 64 / 10 := by
          simp_rw [hz_eval _ (fun p ↦ (crewAssign p g 2 : ℝ)),
            twoPeriodWorkRoute_assign _ _ (Or.inr rfl)]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
          fin_cases g <;> simp <;> norm_num
        linarith
    · intro j p; dsimp only [z]; split_ifs <;> norm_num
    · intro g q; dsimp only [y]; split_ifs <;> norm_num
    · intro t ht1 ht2 G_u J_u D hcover
      rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
      · obtain ⟨g₀, hg₀mem, hg₀pos⟩ : ∃ g₀ ∈ G_u, 1 ≤ D g₀ := by
          by_contra hnone; push Not at hnone
          have : ∑ g ∈ G_u, D g = 0 := Finset.sum_eq_zero fun g hg ↦ by have := hnone g hg; omega
          have : J_u.card ≤ 10 := by simpa using J_u.card_le_univ
          omega
        have hg₀_zero : (∑ q : FirePlan (fires g₀),
            (if D g₀ ≤ fireDemand q 1 then (1 : ℝ) else 0) * y g₀ q) = 0 := by
          rw [hy_eval g₀ (fun q ↦ if D g₀ ≤ fireDemand q 1 then (1 : ℝ) else 0)]
          have hnot : ¬(D g₀ ≤ 0) := by omega
          simp [twoPeriodPlan_demand (Or.inl rfl), hnot]
        have hfire_le : (∑ g ∈ G_u, ∑ q : FirePlan (fires g),
            (if D g ≤ fireDemand q 1 then (1 : ℝ) else 0) * y g q) ≤ (G_u.card : ℝ) - 1 := by
          rw [← Finset.add_sum_erase G_u _ hg₀mem, hg₀_zero, zero_add]
          calc ∑ g ∈ G_u.erase g₀, ∑ q : FirePlan (fires g),
                (if D g ≤ fireDemand q 1 then (1 : ℝ) else 0) * y g q
              ≤ ∑ _g ∈ G_u.erase g₀, (1 : ℝ) := Finset.sum_le_sum fun g _ ↦ by
                rw [hy_eval g (fun q ↦ if D g ≤ fireDemand q 1 then (1 : ℝ) else 0)]
                split_ifs <;> norm_num
            _ = (G_u.card : ℝ) - 1 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hg₀mem, nsmul_eq_mul, mul_one,
                  Nat.cast_sub (Finset.card_pos.mpr ⟨g₀, hg₀mem⟩), Nat.cast_one]
        have hcrew_le : (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
            (if ∑ g ∈ G_u, crewAssign p g 1 = 0 then (1 : ℝ) else 0) * z j p) ≤
            (J_u.card : ℝ) := by
          calc _ ≤ ∑ _j ∈ J_u, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                rw [hz_eval j (fun p ↦ if ∑ g ∈ G_u, crewAssign p g 1 = 0 then (1 : ℝ) else 0)]
                split_ifs <;> norm_num
            _ = (J_u.card : ℝ) := by simp
        linarith
      · have hf_eq : ∀ g : Fin 3, (∑ q : FirePlan (fires g),
            (if D g ≤ fireDemand q 2 then (1 : ℝ) else 0) * y g q) =
              1 - (witnessFDefNat D g : ℝ) / 10 := fun g ↦ by
          rw [hy_eval g (fun q ↦ if D g ≤ fireDemand q 2 then (1 : ℝ) else 0)]
          simp only [twoPeriodPlan_demand (Or.inr rfl), OfNat.ofNat_ne_one, ↓reduceIte]
          fin_cases g
          · simp only [witnessFDefNat, witnessF0Nat, Fin.zero_eta, Fin.isValue, ↓reduceIte]
            split_ifs <;> first | omega | norm_num
          · simp only [witnessFDefNat, witnessF0Nat, Fin.mk_one, Fin.isValue, one_ne_zero,
              ↓reduceIte]
            split_ifs <;> first | omega | norm_num
          · simp only [witnessFDefNat, witnessF2Nat, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
              ↓reduceIte]
            split_ifs <;> first | omega | norm_num
        have hc_eq : ∀ j : Fin 10, (∑ p : CrewRoute (crews j),
            (if ∑ g ∈ G_u, crewAssign p g 2 = 0 then (1 : ℝ) else 0) * z j p) =
              1 - (witnessCDefNat G_u j : ℝ) / 10 := fun j ↦ by
          rw [hz_eval j (fun p ↦ if ∑ g ∈ G_u, crewAssign p g 2 = 0 then (1 : ℝ) else 0)]
          have hsum_route : ∀ r : Fin 3,
              (∑ g ∈ G_u, crewAssign (twoPeriodWorkRoute r) g 2) = if r ∈ G_u then 1 else 0 :=
            fun r ↦ by
              have hcongr : (∑ g ∈ G_u, crewAssign (twoPeriodWorkRoute r) g 2) =
                  ∑ g ∈ G_u, if g = r then 1 else 0 :=
                Finset.sum_congr rfl fun g _ ↦ by
                  rw [twoPeriodWorkRoute_assign r g (Or.inr rfl)]; simp
              rw [hcongr]; by_cases hr : r ∈ G_u <;> simp [hr]
          simp only [hsum_route]; exact witness_crew_eval_eq G_u j
        have hnat_r : (10 : ℝ) ≤
            ((∑ g ∈ G_u, witnessFDefNat D g + ∑ j ∈ J_u, witnessCDefNat G_u j : ℕ) : ℝ) := by
          exact_mod_cast witness_gub_t2_finset_nat G_u J_u D hcover
        push_cast at hnat_r
        have hfire_eq : (∑ g ∈ G_u, ∑ q : FirePlan (fires g),
            (if D g ≤ fireDemand q 2 then (1 : ℝ) else 0) * y g q) =
            (G_u.card : ℝ) - (∑ g ∈ G_u, (witnessFDefNat D g : ℝ)) / 10 := by
          simp_rw [hf_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            div_eq_mul_inv, ← Finset.sum_mul]
        have hcrew_eq : (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
            (if ∑ g ∈ G_u, crewAssign p g 2 = 0 then (1 : ℝ) else 0) * z j p) =
            (J_u.card : ℝ) - (∑ j ∈ J_u, (witnessCDefNat G_u j : ℝ)) / 10 := by
          simp_rw [hc_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            div_eq_mul_inv, ← Finset.sum_mul]
        linarith
  · intro hx; rcases mem_agubRelaxationSet.mp hx with ⟨_, hagub⟩
    let δ : Fin 3 → ℕ → ℝ := fun g d ↦
      if g = 2 then (if 9 ≤ d then 1 else if 7 ≤ d then 1 / 2 else 0)
      else (if 2 ≤ d then 1 / 2 else 0)
    have hδ01 : ∀ g ∈ (Finset.univ : Finset (Fin 3)), ∀ d ≤ 10, 0 ≤ δ g d ∧ δ g d ≤ 1 := by
      intro g _ d _; dsimp only [δ]; split_ifs <;> norm_num
    have hviol := hagub 2 (by omega) (by omega) Finset.univ ∅ δ 1 hδ01 witness_agub_budget
    have hlhs : (∑ g : Fin 3, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range 11,
        (if fireDemand q 2 = d then (1 : ℝ) else 0) * δ g d * y g q) +
        (∑ j ∈ (∅ : Finset (Fin 10)), ∑ p : CrewRoute (crews j),
          (if ∑ g : Fin 3, crewAssign p g 2 = 0 then (1 : ℝ) else 0) * z j p) = 21 / 20 := by
      simp only [Finset.sum_empty, add_zero]
      have hinner : ∀ (g : Fin 3) (q : FirePlan (fires g)),
          (∑ d ∈ Finset.range 11, (if fireDemand q 2 = d then (1 : ℝ) else 0) * δ g d * y g q) =
            δ g (fireDemand q 2) * y g q := fun g q ↦ by
        rw [← Finset.sum_mul, sum_range_ite_eq (fireDemand_le q 2) (δ g)]
      simp_rw [hinner, hy_eval _ (fun q ↦ δ _ (fireDemand q 2)),
        twoPeriodPlan_demand (Or.inr rfl)]
      rw [Fin.sum_univ_three]; dsimp only [δ]; norm_num
    simp only [Finset.card_empty, CharP.cast_eq_zero, zero_add] at hviol; linarith

/-- Strict inclusion `agubRelaxationSet crews fires ⊂ gubRelaxationSet crews fires` holds on the
`3`-fire, `10`-crew, `2`-period witness. -/
theorem agubRelaxationSet_ssubset_gubRelaxationSet_exists :
    ∃ (crews : Fin 10 → CrewSpec 2 (Fin 3)) (fires : Fin 3 → FireSpec 2 10),
      agubRelaxationSet crews fires ⊂ gubRelaxationSet crews fires := by
  obtain ⟨crews, fires, z, y, hgub, hnot⟩ := exists_gubFeasible_not_agubFeasible
  exact ⟨crews, fires, (agubCuts_dominate_gubCuts crews fires).ssubset_of_ne
    (fun heq ↦ hnot (heq ▸ hgub))⟩

end DominanceAndTightness

/-! ### 2. CGLP Separation and Minimal GUB Cover Enumeration -/

section SeparationAndEnumeration

variable {T J : ℕ} {G : Type*}

/-- Unused crews `J_u(z*, G_u, t)` for CGLP separation. -/
noncomputable def unusedCrews (crews : Fin J → CrewSpec T G) (t : ℕ) (G_u : Finset G)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) : Finset (Fin J) :=
  Finset.univ.filter fun j ↦
    ∑ p : CrewRoute (crews j), ∑ g ∈ G_u, (crewAssign p g t : ℝ) * z j p = 0

/-- Definitional formula for `unusedCrews`. -/
theorem unusedCrews_def (crews : Fin J → CrewSpec T G) (t : ℕ) (G_u : Finset G)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) :
    unusedCrews crews t G_u z = Finset.univ.filter fun j ↦
      ∑ p : CrewRoute (crews j), ∑ g ∈ G_u, (crewAssign p g t : ℝ) * z j p = 0 := by rfl

/-- Membership characterization for `unusedCrews`. -/
@[simp, grind =]
theorem mem_unusedCrews {crews : Fin J → CrewSpec T G} {t : ℕ} {G_u : Finset G}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {j : Fin J} :
    j ∈ unusedCrews crews t G_u z ↔
      ∑ p : CrewRoute (crews j), ∑ g ∈ G_u, (crewAssign p g t : ℝ) * z j p = 0 := by
  rw [unusedCrews_def, Finset.mem_filter]; simp

/-- Cut-generating linear program (CGLP) separation objective. -/
noncomputable def cglpObj (fires : G → FireSpec T J) (t : ℕ) (G_u : Finset G)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (δ : G → ℕ → ℝ) (K : ℝ) : ℝ :=
  (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
    (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * y g q) - K

/-- Definitional formula for `cglpObj`. -/
theorem cglpObj_def (fires : G → FireSpec T J) (t : ℕ) (G_u : Finset G)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (δ : G → ℕ → ℝ) (K : ℝ) :
    cglpObj fires t G_u y δ K =
      (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
        (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * y g q) - K := by rfl

/-- CGLP feasibility predicate on `G_u × {0, ..., J}` and `agubBudgetSet J G_u J_u`. -/
def IsCglpFeasible [DecidableEq G] (J : ℕ) (G_u : Finset G) (J_u : Finset (Fin J))
    (δ : G → ℕ → ℝ) (K : ℝ) : Prop :=
  (∀ S ∈ agubBudgetSet J G_u J_u, ∑ x ∈ S, δ x.1 x.2 ≤ K) ∧
  (∀ g ∈ G_u, ∀ d ≤ J, 0 ≤ δ g d ∧ δ g d ≤ 1)

/-- Definitional characterization of `IsCglpFeasible`. -/
theorem isCglpFeasible_def [DecidableEq G] (J : ℕ) (G_u : Finset G) (J_u : Finset (Fin J))
    (δ : G → ℕ → ℝ) (K : ℝ) :
    IsCglpFeasible J G_u J_u δ K ↔
      (∀ S ∈ agubBudgetSet J G_u J_u, ∑ x ∈ S, δ x.1 x.2 ≤ K) ∧
      (∀ g ∈ G_u, ∀ d ≤ J, 0 ≤ δ g d ∧ δ g d ≤ 1) := by exact Iff.rfl

private theorem unusedCrews_term_eq (crews : Fin J → CrewSpec T G) (t : ℕ) (G_u : Finset G)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (hz_sum : ∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1)
    (hz_nonneg : ∀ (j : Fin J) (p : CrewRoute (crews j)), 0 ≤ z j p) :
    (∑ j ∈ unusedCrews crews t G_u z, ∑ p : CrewRoute (crews j),
      (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) =
      ((unusedCrews crews t G_u z).card : ℝ) := by
  classical
  calc (∑ j ∈ unusedCrews crews t G_u z, ∑ p : CrewRoute (crews j),
        (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p)
      = ∑ j ∈ unusedCrews crews t G_u z, ∑ p : CrewRoute (crews j), z j p := by
        refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mem_unusedCrews] at hj
        rcases sum_crewAssign_sub_mem_zero_one G_u p t with h0 | h1
        · simp [h0]
        · have hle := Finset.single_le_sum
            (f := fun p' : CrewRoute (crews j) ↦ ∑ g ∈ G_u, (crewAssign p' g t : ℝ) * z j p')
            (fun p' _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (Nat.cast_nonneg _) (hz_nonneg j p')) (Finset.mem_univ p)
          have hterm_le : (∑ g ∈ G_u, (crewAssign p g t : ℝ)) * z j p ≤ 0 := by
            rw [Finset.sum_mul]; exact hle.trans_eq hj
          have h1r : (∑ g ∈ G_u, (crewAssign p g t : ℝ)) = 1 := by exact_mod_cast h1
          rw [h1r, one_mul] at hterm_le; simp [le_antisymm hterm_le (hz_nonneg j p)]
    _ = ((unusedCrews crews t G_u z).card : ℝ) := by simp [hz_sum]

/-- CGLP separation equivalence: for `J_u = unusedCrews crews t G_u z`, there exists an A-GUB cut
`(G_u, J_u, δ, K)` strictly violated by `(z, y)` if and only if the CGLP problem has a feasible
pair `(δ, K)` with `0 < cglpObj fires t G_u y δ K`. -/
theorem exists_violated_agubCut_iff_cglp_pos [DecidableEq G] (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) (t : ℕ) (G_u : Finset G)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (hz_sum : ∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1)
    (hz_nonneg : ∀ (j : Fin J) (p : CrewRoute (crews j)), 0 ≤ z j p) :
    (∃ (δ : G → ℕ → ℝ) (K : ℝ),
      (∀ g ∈ G_u, ∀ d ≤ J, 0 ≤ δ g d ∧ δ g d ≤ 1) ∧
      (∀ S ∈ agubBudgetSet J G_u (unusedCrews crews t G_u z), ∑ x ∈ S, δ x.1 x.2 ≤ K) ∧
      ((unusedCrews crews t G_u z).card : ℝ) + K <
        (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
          (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * y g q) +
        (∑ j ∈ unusedCrews crews t G_u z, ∑ p : CrewRoute (crews j),
          (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p)) ↔
    (∃ (δ : G → ℕ → ℝ) (K : ℝ),
      IsCglpFeasible J G_u (unusedCrews crews t G_u z) δ K ∧ 0 < cglpObj fires t G_u y δ K) := by
  have hcrew := unusedCrews_term_eq crews t G_u z hz_sum hz_nonneg
  constructor
  · rintro ⟨δ, K, hδ, hK, hviol⟩
    exact ⟨δ, K, (isCglpFeasible_def _ _ _ _ _).mpr ⟨hK, hδ⟩, by rw [cglpObj_def]; linarith⟩
  · rintro ⟨δ, K, hfeas, hpos⟩
    rcases (isCglpFeasible_def _ _ _ _ _).mp hfeas with ⟨hK, hδ⟩
    exact ⟨δ, K, hδ, hK, by rw [cglpObj_def] at hpos; linarith⟩

/-- Active demand levels `{d ∈ {0, ..., J} | ∑_{q : B_{qt} = d} y_g(q) > 0}` at period `t`. -/
noncomputable def activeFireDemands (J t : ℕ) {spec : FireSpec T J}
    (y_g : FirePlan spec → ℝ) : Finset ℕ :=
  (Finset.range (J + 1)).filter fun d ↦
    0 < ∑ q : FirePlan spec, (if fireDemand q t = d then (1 : ℝ) else 0) * y_g q

/-- Definitional formula for `activeFireDemands`. -/
theorem activeFireDemands_def (J t : ℕ) {spec : FireSpec T J} (y_g : FirePlan spec → ℝ) :
    activeFireDemands J t y_g = (Finset.range (J + 1)).filter fun d ↦
      0 < ∑ q : FirePlan spec, (if fireDemand q t = d then (1 : ℝ) else 0) * y_g q := by rfl

/-- Membership characterization for `activeFireDemands`. -/
@[grind =]
theorem mem_activeFireDemands {J t d : ℕ} {spec : FireSpec T J} {y_g : FirePlan spec → ℝ} :
    d ∈ activeFireDemands J t y_g ↔ d < J + 1 ∧
      0 < ∑ q : FirePlan spec, (if fireDemand q t = d then (1 : ℝ) else 0) * y_g q := by
  rw [activeFireDemands_def, Finset.mem_filter, Finset.mem_range]

/-- Finite enumeration of violated minimal GUB cover cuts `(t, G_u, J_u, D)` from `(z, y)`. -/
noncomputable def enumerateMinimalGubCuts [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    Finset (ℕ × Finset G × Finset (Fin J) × (G → ℕ)) :=
  (Finset.Icc 1 T).biUnion fun t ↦
    let J_u := unusedCrews crews t Finset.univ z
    (Finset.univ : Finset G).powerset.biUnion fun G_u ↦
      (Fintype.piFinset fun g : G ↦
          if g ∈ G_u then activeFireDemands J t (y g) else {0}).filter
        (fun D ↦ J < (∑ g ∈ G_u, D g) + J_u.card ∧
          (∀ g₀ ∈ G_u, (∑ g ∈ G_u.erase g₀, D g) + J_u.card ≤ J) ∧
          (G_u.card : ℝ) - 1 < ∑ g ∈ G_u, ∑ q : FirePlan (fires g),
            (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * y g q)
        |>.image (fun D ↦ (t, G_u, J_u, D))

/-- Definitional formula for `enumerateMinimalGubCuts`. -/
theorem enumerateMinimalGubCuts_def [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    enumerateMinimalGubCuts crews fires z y =
      (Finset.Icc 1 T).biUnion fun t ↦
        let J_u := unusedCrews crews t Finset.univ z
        (Finset.univ : Finset G).powerset.biUnion fun G_u ↦
          (Fintype.piFinset fun g : G ↦
              if g ∈ G_u then activeFireDemands J t (y g) else {0}).filter
            (fun D ↦ J < (∑ g ∈ G_u, D g) + J_u.card ∧
              (∀ g₀ ∈ G_u, (∑ g ∈ G_u.erase g₀, D g) + J_u.card ≤ J) ∧
              (G_u.card : ℝ) - 1 < ∑ g ∈ G_u, ∑ q : FirePlan (fires g),
                (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * y g q)
            |>.image (fun D ↦ (t, G_u, J_u, D)) := by rfl

/-- Soundness of `enumerateMinimalGubCuts`: every enumerated tuple defines a minimal GUB cover
strictly violated by `(z, y)`. -/
theorem mem_enumerateMinimalGubCuts_spec [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (hz_sum : ∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1)
    (hz_nonneg : ∀ (j : Fin J) (p : CrewRoute (crews j)), 0 ≤ z j p)
    {t : ℕ} {G_u : Finset G} {J_u : Finset (Fin J)} {D : G → ℕ}
    (hmem : (t, G_u, J_u, D) ∈ enumerateMinimalGubCuts crews fires z y) :
    (1 ≤ t ∧ t ≤ T) ∧ G_u.Nonempty ∧ J_u = unusedCrews crews t Finset.univ z ∧
    J < (∑ g ∈ G_u, D g) + J_u.card ∧
    (∀ g₀ ∈ G_u, (∑ g ∈ G_u.erase g₀, D g) + J_u.card ≤ J) ∧
    (G_u.card : ℝ) + (J_u.card : ℝ) - 1 <
      (∑ g ∈ G_u, ∑ q : FirePlan (fires g),
        (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * y g q) +
      (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
        (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) := by
  classical
  rw [enumerateMinimalGubCuts_def] at hmem
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powerset,
    Finset.subset_univ, true_and, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hmem
  rcases hmem with ⟨t', ⟨ht1, ht2⟩, G_u', ⟨D', ⟨_, hcov, hmin, hfire⟩, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨hGu_ne, _, _⟩ := gubCover_as_agubCover J G_u' _ D' hcov
  refine ⟨⟨ht1, ht2⟩, hGu_ne, rfl, hcov, hmin, ?_⟩
  have hcrew_ge : ((unusedCrews crews t' Finset.univ z).card : ℝ) ≤
      ∑ j ∈ unusedCrews crews t' Finset.univ z, ∑ p : CrewRoute (crews j),
        (if ∑ g ∈ G_u', crewAssign p g t' = 0 then (1 : ℝ) else 0) * z j p := by
    rw [← unusedCrews_term_eq crews t' Finset.univ z hz_sum hz_nonneg]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_right ?_ (hz_nonneg j p)
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (Nat.eq_zero_of_le_zero
        (h1 ▸ Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _))))
    · norm_num
    · exact le_rfl
  linarith

end SeparationAndEnumeration

/-! ### 3. Uniform-Matroid Structure and Greedy Cut Strengthening -/

section MatroidStrengthening

variable {T J : ℕ} {G : Type*}

/-- Ground set `S_u = {(g, z) ∈ G_u × {1, ..., J} | z ≤ D_{u, g}}` of the strengthening matroid. -/
def strengthenGround (G_u : Finset G) (D : G → ℕ) (J : ℕ) : Finset (G × ℕ) :=
  (G_u ×ˢ Finset.Icc 1 J).filter fun x ↦ x.2 ≤ D x.1

/-- Definitional formula for `strengthenGround`. -/
theorem strengthenGround_def (G_u : Finset G) (D : G → ℕ) (J : ℕ) :
    strengthenGround G_u D J = (G_u ×ˢ Finset.Icc 1 J).filter fun x ↦ x.2 ≤ D x.1 := by rfl

/-- Membership characterization for `strengthenGround`. -/
@[grind =]
theorem mem_strengthenGround {G_u : Finset G} {D : G → ℕ} {J : ℕ} {x : G × ℕ} :
    x ∈ strengthenGround G_u D J ↔ (x.1 ∈ G_u ∧ 1 ≤ x.2 ∧ x.2 ≤ J) ∧ x.2 ≤ D x.1 := by
  rw [strengthenGround_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

/-- Rank bound `r_u = ∑_{g ∈ G_u} D_{u, g} + |J_u| - J - 1` of the cut-strengthening matroid. -/
def strengthenRank (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ) (J : ℕ) : ℕ :=
  (∑ g ∈ G_u, D g) + J_u.card - J - 1

/-- Definitional formula for `strengthenRank`. -/
theorem strengthenRank_def (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ) (J : ℕ) :
    strengthenRank G_u J_u D J = (∑ g ∈ G_u, D g) + J_u.card - J - 1 := by rfl

/-- Uniform matroid `M_u = U_{r_u, S_u}` governing GUB cover cut strengthening. -/
noncomputable def strengthenMatroid (G_u : Finset G) (J_u : Finset (Fin J))
    (D : G → ℕ) (J : ℕ) : Matroid (G × ℕ) :=
  Matroid.unifOn (strengthenGround G_u D J : Set (G × ℕ)) (strengthenRank G_u J_u D J)

/-- Definitional formula for `strengthenMatroid`. -/
theorem strengthenMatroid_def (G_u : Finset G) (J_u : Finset (Fin J))
    (D : G → ℕ) (J : ℕ) : strengthenMatroid G_u J_u D J =
      Matroid.unifOn (strengthenGround G_u D J : Set (G × ℕ)) (strengthenRank G_u J_u D J) := by
  rfl

/-- Independence characterization for finite subsets in `strengthenMatroid`. -/
theorem strengthenMatroid_indep_iff (G_u : Finset G) (J_u : Finset (Fin J))
    (D : G → ℕ) (J : ℕ) (T_set : Finset (G × ℕ)) :
    (strengthenMatroid G_u J_u D J).Indep (T_set : Set (G × ℕ)) ↔
      T_set ⊆ strengthenGround G_u D J ∧ T_set.card ≤ strengthenRank G_u J_u D J := by
  rw [strengthenMatroid_def, Matroid.unifOn_indep_iff, Finset.coe_subset,
    Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- Strengthened target demand vector `[f(T)]_{u, g} = D_{u, g} - |{(g', z) ∈ T | g' = g}|`. -/
def strengthenTargets [DecidableEq G] (G_u : Finset G) (D : G → ℕ) (T_set : Finset (G × ℕ))
    (g : G) : ℕ := if g ∈ G_u then D g - (T_set.filter fun x ↦ x.1 = g).card else 0

/-- Definitional formula for `strengthenTargets`. -/
theorem strengthenTargets_def [DecidableEq G] (G_u : Finset G) (D : G → ℕ)
    (T_set : Finset (G × ℕ)) : strengthenTargets G_u D T_set =
      fun g ↦ if g ∈ G_u then D g - (T_set.filter fun x ↦ x.1 = g).card else 0 := by rfl

/-- Pointwise evaluation formula for `strengthenTargets`. -/
theorem strengthenTargets_apply [DecidableEq G] (G_u : Finset G) (D : G → ℕ)
    (T_set : Finset (G × ℕ)) (g : G) : strengthenTargets G_u D T_set g =
      if g ∈ G_u then D g - (T_set.filter fun x ↦ x.1 = g).card else 0 := by rfl

/-- Feasibility predicate for the cut-strengthening minimax problem. -/
def IsStrengthenTargetFeasible (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ) (J : ℕ)
    (D' : G → ℕ) : Prop := (∀ g ∈ G_u, D' g ≤ D g) ∧ J + 1 ≤ (∑ g ∈ G_u, D' g) + J_u.card

/-- Definitional characterization of `IsStrengthenTargetFeasible`. -/
theorem isStrengthenTargetFeasible_def (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ)
    (J : ℕ) (D' : G → ℕ) : IsStrengthenTargetFeasible G_u J_u D J D' ↔
      (∀ g ∈ G_u, D' g ≤ D g) ∧ J + 1 ≤ (∑ g ∈ G_u, D' g) + J_u.card := by exact Iff.rfl

private def fiberPairEmbed (g : G) : ℕ ↪ G × ℕ :=
  ⟨fun z ↦ (g, z), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

@[simp]
private theorem fiberPairEmbed_apply (g : G) (z : ℕ) : fiberPairEmbed g z = (g, z) := rfl

private theorem strengthenTargets_fiber_card [DecidableEq G] {G_u : Finset G} {D : G → ℕ}
    {J : ℕ} {T_set : Finset (G × ℕ)} (hsub : T_set ⊆ strengthenGround G_u D J) {g : G} :
    (T_set.filter fun x ↦ x.1 = g).card ≤ D g := by
  have hsub_fib : T_set.filter (fun x ↦ x.1 = g) ⊆
      (Finset.Icc 1 (D g)).map (fiberPairEmbed g) := fun x hx ↦ by
    rw [Finset.mem_filter] at hx; have hxg := mem_strengthenGround.mp (hsub hx.1)
    exact Finset.mem_map.mpr ⟨x.2, Finset.mem_Icc.mpr ⟨hxg.1.2.1, hx.2 ▸ hxg.2⟩,
      by ext <;> simp [hx.2]⟩
  exact (Finset.card_le_card hsub_fib).trans_eq (by simp)

private theorem strengthenTargets_card_le_sum {G_u : Finset G} {D : G → ℕ}
    {J : ℕ} {T_set : Finset (G × ℕ)} (hsub : T_set ⊆ strengthenGround G_u D J) :
    T_set.card ≤ ∑ g ∈ G_u, D g := by
  classical
  have hpart : T_set = G_u.biUnion (fun g ↦ T_set.filter fun x ↦ x.1 = g) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨x.1, (mem_strengthenGround.mp (hsub hx)).1.1, hx, rfl⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  conv_lhs => rw [hpart]
  rw [Finset.card_biUnion (fun _ _ _ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂))]
  exact Finset.sum_le_sum fun _ _ ↦ strengthenTargets_fiber_card hsub

private theorem strengthenTargets_sum [DecidableEq G] {G_u : Finset G} {D : G → ℕ} {J : ℕ}
    {T_set : Finset (G × ℕ)} (hsub : T_set ⊆ strengthenGround G_u D J) :
    (∑ g ∈ G_u, strengthenTargets G_u D T_set g) = (∑ g ∈ G_u, D g) - T_set.card := by
  have hpart : T_set = G_u.biUnion (fun g ↦ T_set.filter fun x ↦ x.1 = g) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨x.1, (mem_strengthenGround.mp (hsub hx)).1.1, hx, rfl⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hcard : T_set.card = ∑ g ∈ G_u, (T_set.filter fun x ↦ x.1 = g).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_biUnion fun _ _ _ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hadd : (∑ g ∈ G_u, strengthenTargets G_u D T_set g) + T_set.card = ∑ g ∈ G_u, D g := by
    rw [hcard, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hle := strengthenTargets_fiber_card hsub (g := g)
    simp only [strengthenTargets_apply, hg, ↓reduceIte]; omega
  omega

/-- Every independent set `T_set` of `strengthenMatroid G_u J_u D J` maps via `strengthenTargets`
to a feasible strengthened target demand vector. -/
theorem strengthenTargets_feasible_of_indep [DecidableEq G] (G_u : Finset G)
    (J_u : Finset (Fin J)) (D : G → ℕ) (hcover : J < (∑ g ∈ G_u, D g) + J_u.card)
    {T_set : Finset (G × ℕ)} (hT : (strengthenMatroid G_u J_u D J).Indep (T_set : Set (G × ℕ))) :
    IsStrengthenTargetFeasible G_u J_u D J (strengthenTargets G_u D T_set) := by
  rcases (strengthenMatroid_indep_iff G_u J_u D J T_set).mp hT with ⟨hsub, hcard⟩
  rw [isStrengthenTargetFeasible_def]
  refine ⟨fun g hg ↦ ?_, ?_⟩
  · simp only [strengthenTargets_apply, hg, ↓reduceIte]; exact Nat.sub_le _ _
  rw [strengthenTargets_sum hsub]; rw [strengthenRank_def] at hcard
  have hle := strengthenTargets_card_le_sum hsub; omega

/-- Surjectivity of `strengthenTargets`: every feasible strengthened target vector `D'` arises as
`strengthenTargets G_u D T_set` on `G_u` for an independent set `T_set` of
`strengthenMatroid G_u J_u D J`. -/
theorem strengthenTargets_surjective [DecidableEq G] (G_u : Finset G) (J_u : Finset (Fin J))
    (D : G → ℕ) (hD : ∀ g ∈ G_u, D g ≤ J) {D' : G → ℕ}
    (hD' : IsStrengthenTargetFeasible G_u J_u D J D') :
    ∃ T_set : Finset (G × ℕ),
      (strengthenMatroid G_u J_u D J).Indep (T_set : Set (G × ℕ)) ∧
      ∀ g ∈ G_u, strengthenTargets G_u D T_set g = D' g := by
  rcases (isStrengthenTargetFeasible_def G_u J_u D J D').mp hD' with ⟨hD'_le, hD'_sum⟩
  let T_set : Finset (G × ℕ) :=
    G_u.biUnion fun g ↦ (Finset.Icc (D' g + 1) (D g)).map (fiberPairEmbed g)
  have hfib : ∀ g ∈ G_u,
      T_set.filter (fun x ↦ x.1 = g) = (Finset.Icc (D' g + 1) (D g)).map (fiberPairEmbed g) := by
    intro g hg; ext ⟨g', z⟩
    simp only [T_set, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map, Finset.mem_Icc,
      fiberPairEmbed_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, z₁, hz₁, rfl, rfl⟩, rfl⟩; exact ⟨z₁, hz₁, rfl, rfl⟩
    · rintro ⟨z₁, hz₁, rfl, rfl⟩; exact ⟨⟨g, hg, z₁, hz₁, rfl, rfl⟩, rfl⟩
  have hsub : T_set ⊆ strengthenGround G_u D J := by
    intro ⟨g, z⟩ hx
    simp only [T_set, Finset.mem_biUnion, Finset.mem_map, Finset.mem_Icc,
      fiberPairEmbed_apply, Prod.mk.injEq] at hx
    rcases hx with ⟨g₁, hg₁, z₁, ⟨hz₁1, hz₁2⟩, rfl, rfl⟩
    exact mem_strengthenGround.mpr ⟨⟨hg₁, by omega, hz₁2.trans (hD g₁ hg₁)⟩, hz₁2⟩
  have htarget : ∀ g ∈ G_u, strengthenTargets G_u D T_set g = D' g := fun g hg ↦ by
    simp only [strengthenTargets_apply, hg, ↓reduceIte, hfib g hg, Finset.card_map, Nat.card_Icc]
    have hle := hD'_le g hg; omega
  refine ⟨T_set, (strengthenMatroid_indep_iff G_u J_u D J T_set).mpr ⟨hsub, ?_⟩, htarget⟩
  have hsum_eq : (∑ g ∈ G_u, strengthenTargets G_u D T_set g) = ∑ g ∈ G_u, D' g :=
    Finset.sum_congr rfl htarget
  rw [strengthenTargets_sum hsub] at hsum_eq
  have hcard_le := strengthenTargets_card_le_sum hsub; rw [strengthenRank_def]; omega

/-- Every finite set admits a nonincreasing enumeration for any real weight function. -/
theorem exists_antitone_enum {α : Type*} (U : Finset α) (w : α → ℝ) :
    ∃ σ : Fin U.card ≃ ↥U, Antitone (fun i ↦ w (σ i)) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := exists_equiv_antitone (fun x : ↥U ↦ w x.1)
  let e : Fin U.card ≃ Fin (Fintype.card ↥U) := finCongr (Fintype.card_coe U).symm
  exact ⟨e.trans σ₀, fun _ _ hij ↦ hσ₀ (by simpa [e] using hij)⟩

/-- Matroid greedy cut strengthening (weighted optimality): for any nonnegative weight `w` and
nonincreasing enumeration `σ` of `strengthenGround G_u D J`, `greedyFinsetOn` produces an
independent set `T_greedy` yielding feasible strengthened targets and maximizing `∑ e ∈ T, w e`
over all independent sets of `strengthenMatroid G_u J_u D J`. -/
theorem strengthenGreedy_optimal_indep [DecidableEq G] (G_u : Finset G) (J_u : Finset (Fin J))
    (D : G → ℕ) (hcover : J < (∑ g ∈ G_u, D g) + J_u.card) (w : G × ℕ → ℝ)
    (hw : ∀ e ∈ strengthenGround G_u D J, 0 ≤ w e)
    (σ : Fin (strengthenGround G_u D J).card ≃ ↥(strengthenGround G_u D J))
    (hσ : Antitone (fun i ↦ w (σ i))) :
    let T_greedy := (strengthenMatroid G_u J_u D J).greedyFinsetOn (strengthenGround G_u D J) σ
    (strengthenMatroid G_u J_u D J).Indep (T_greedy : Set (G × ℕ)) ∧
    IsStrengthenTargetFeasible G_u J_u D J (strengthenTargets G_u D T_greedy) ∧
    ∀ T_set : Finset (G × ℕ), (strengthenMatroid G_u J_u D J).Indep (T_set : Set (G × ℕ)) →
      ∑ e ∈ T_set, w e ≤ ∑ e ∈ T_greedy, w e := by
  intro T_greedy
  have hindep :=
    (strengthenMatroid G_u J_u D J).indep_greedyFinsetOn (strengthenGround G_u D J) σ
  refine ⟨hindep, strengthenTargets_feasible_of_indep G_u J_u D hcover hindep, fun T_set hT ↦ ?_⟩
  exact (strengthenMatroid G_u J_u D J).sum_le_sum_greedyFinsetOn_of_indep hw hσ hT
    ((strengthenMatroid_indep_iff G_u J_u D J T_set).mp hT).1

private theorem strengthenGround_card (G_u : Finset G) (D : G → ℕ) (J : ℕ)
    (hD : ∀ g ∈ G_u, D g ≤ J) : (strengthenGround G_u D J).card = ∑ g ∈ G_u, D g := by
  classical
  have hpart : strengthenGround G_u D J =
      G_u.biUnion fun g ↦ (Finset.Icc 1 (D g)).map (fiberPairEmbed g) := by
    ext ⟨g, z⟩
    simp only [mem_strengthenGround, Finset.mem_biUnion, Finset.mem_map, Finset.mem_Icc,
      fiberPairEmbed_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hg, hz1, _⟩, hzD⟩; exact ⟨g, hg, z, ⟨hz1, hzD⟩, rfl, rfl⟩
    · rintro ⟨g₁, hg₁, z₁, ⟨hz1, hzD⟩, rfl, rfl⟩
      exact ⟨⟨hg₁, hz1, hzD.trans (hD g₁ hg₁)⟩, hzD⟩
  rw [hpart, Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨_, _, heq⟩
    simp only [fiberPairEmbed_apply, Prod.mk.injEq] at heq; exact hne heq.1.symm)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Greedy cut strengthening solves the minimax target-slack problem: ordering
`strengthenGround G_u D J` nonincreasingly by `w(g, z) = z - ∑_q B_{qt} y_{g, q}` and taking the
uniform-matroid greedy base `B_greedy` produces strengthened target demands
`D_star = strengthenTargets G_u D B_greedy` that are feasible and achieve the minimax gap
`max_{g ∈ G_u} (D_star g - ∑_q B_{qt} y_{g, q}) ≤ max_{g ∈ G_u} (D' g - ∑_q B_{qt} y_{g, q})`
over all feasible strengthened target vectors `D'`. -/
theorem strengthenGreedy_solves_minimax [DecidableEq G] (fires : G → FireSpec T J) (t : ℕ)
    (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ) (hD : ∀ g ∈ G_u, D g ≤ J)
    (hcover : J < (∑ g ∈ G_u, D g) + J_u.card) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (σ : Fin (strengthenGround G_u D J).card ≃ ↥(strengthenGround G_u D J))
    (hσ : Antitone (fun i ↦ ((σ i).1.2 : ℝ) -
      ∑ q : FirePlan (fires (σ i).1.1), (fireDemand q t : ℝ) * y (σ i).1.1 q)) :
    let U := strengthenGround G_u D J
    let B_greedy := (strengthenMatroid G_u J_u D J).greedyFinsetOn U σ
    let D_star := strengthenTargets G_u D B_greedy
    let ybar : G → ℝ := fun g ↦ ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q
    IsStrengthenTargetFeasible G_u J_u D J D_star ∧
    ∀ (hGu : G_u.Nonempty) (D' : G → ℕ), IsStrengthenTargetFeasible G_u J_u D J D' →
      ∀ g ∈ G_u, (D_star g : ℝ) - ybar g ≤ G_u.sup' hGu fun g' ↦ (D' g' : ℝ) - ybar g' := by
  classical
  intro U B_greedy D_star ybar
  let w : G × ℕ → ℝ := fun x ↦ (x.2 : ℝ) - ybar x.1
  have hJu_le : J_u.card ≤ J := by simpa using J_u.card_le_univ
  have hrk_le : strengthenRank G_u J_u D J ≤ U.card := by
    rw [strengthenGround_card G_u D J hD, strengthenRank_def]; omega
  have hrk_encard : (strengthenRank G_u J_u D J : ℕ∞) ≤ (U : Set (G × ℕ)).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]; exact hrk_le
  have hE : (strengthenMatroid G_u J_u D J).E = (U : Set (G × ℕ)) := by
    rw [strengthenMatroid_def, Matroid.unifOn_ground]
  have hB_base : (strengthenMatroid G_u J_u D J).IsBase (B_greedy : Set (G × ℕ)) :=
    Matroid.isBase_greedyFinsetOn hE.subset σ
  have hB_spec : B_greedy ⊆ U ∧ B_greedy.card = strengthenRank G_u J_u D J := by
    rw [strengthenMatroid_def] at hB_base
    have hb := (Matroid.unifOn_isBase_iff_of_le hrk_encard).mp hB_base
    rwa [Finset.coe_subset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at hb
  have hswap_le : ∀ {a b : G × ℕ}, a ∈ U \ B_greedy → b ∈ B_greedy → w a ≤ w b := by
    intro a b ha hb; rw [Finset.mem_sdiff] at ha
    let B' := insert a (B_greedy.erase b)
    have hB'U : B' ⊆ U :=
      Finset.insert_subset ha.1 ((Finset.erase_subset b B_greedy).trans hB_spec.1)
    have ha_not : a ∉ B_greedy.erase b := fun h ↦ ha.2 (Finset.mem_of_mem_erase h)
    have hB'card : B'.card = strengthenRank G_u J_u D J := by
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_erase_of_mem hb, hB_spec.2]
      have hpos : 0 < strengthenRank G_u J_u D J := hB_spec.2 ▸ Finset.card_pos.mpr ⟨b, hb⟩; omega
    have hb' : (strengthenMatroid G_u J_u D J).IsBase (B' : Set (G × ℕ)) := by
      rw [strengthenMatroid_def]; exact (Matroid.unifOn_isBase_iff_of_le hrk_encard).mpr
        ⟨Finset.coe_subset.mpr hB'U, by rw [Set.encard_coe_eq_coe_finsetCard, hB'card]⟩
    have hle := Matroid.sum_le_sum_greedyFinsetOn_of_isBase (w := w) hE.subset hσ hb'
    have hsum1 : ∑ e ∈ B', w e = w a + ∑ e ∈ B_greedy.erase b, w e := Finset.sum_insert ha_not
    have hsum2 : ∑ e ∈ B_greedy, w e = w b + ∑ e ∈ B_greedy.erase b, w e :=
      (Finset.add_sum_erase B_greedy w hb).symm
    linarith
  refine ⟨strengthenTargets_feasible_of_indep G_u J_u D hcover hB_base.indep,
    fun hGu D' hD' g hg ↦ ?_⟩
  by_cases hg0 : D_star g = 0
  · exact (sub_le_sub_right (by simp [hg0]) (ybar g)).trans
      (Finset.le_sup' (fun g' ↦ (D' g' : ℝ) - ybar g') hg)
  · have hg_pos : 1 ≤ D_star g := Nat.pos_of_ne_zero hg0
    have hleD : D_star g ≤ D g := by
      simp only [D_star, strengthenTargets_apply, hg, ↓reduceIte]; exact Nat.sub_le _ _
    have he_U : (g, D_star g) ∈ U :=
      mem_strengthenGround.mpr ⟨⟨hg, hg_pos, hleD.trans (hD g hg)⟩, hleD⟩
    have he_notB : (g, D_star g) ∉ B_greedy := by
      intro heB
      have hex_above : ∃ z₀ ∈ Finset.Icc (D_star g + 1) (D g), (g, z₀) ∉ B_greedy := by
        by_contra hnone; push Not at hnone
        have hsub_fib : (Finset.Icc (D_star g + 1) (D g)).map (fiberPairEmbed g) ⊆
            B_greedy.filter (fun x ↦ x.1 = g) := fun x hx ↦ by
          rcases Finset.mem_map.mp hx with ⟨z₀, hz₀, rfl⟩
          exact Finset.mem_filter.mpr ⟨hnone z₀ hz₀, rfl⟩
        have hcard_eq : ((Finset.Icc (D_star g + 1) (D g)).map (fiberPairEmbed g)).card =
            (B_greedy.filter (fun x ↦ x.1 = g)).card := by
          rw [Finset.card_map, Nat.card_Icc]
          simp only [D_star, strengthenTargets_apply, hg, ↓reduceIte]
          have hfc := strengthenTargets_fiber_card hB_spec.1 (g := g); omega
        have heq_fib := Finset.eq_of_subset_of_card_le hsub_fib (by omega)
        have hmem_map :
            (g, D_star g) ∈ (Finset.Icc (D_star g + 1) (D g)).map (fiberPairEmbed g) :=
          heq_fib ▸ Finset.mem_filter.mpr ⟨heB, rfl⟩
        rcases Finset.mem_map.mp hmem_map with ⟨z₀, hz₀, hpair⟩
        rw [Finset.mem_Icc] at hz₀
        have hz₀_eq : z₀ = D_star g := (Prod.ext_iff.mp hpair).2; omega
      obtain ⟨z₀, hz₀, hz₀_notB⟩ := hex_above; rw [Finset.mem_Icc] at hz₀
      have hz₀_U : (g, z₀) ∈ U :=
        mem_strengthenGround.mpr ⟨⟨hg, by omega, hz₀.2.trans (hD g hg)⟩, hz₀.2⟩
      have hle_w := hswap_le (Finset.mem_sdiff.mpr ⟨hz₀_U, hz₀_notB⟩) heB
      have hz₀_le : (z₀ : ℝ) ≤ (D_star g : ℝ) := by dsimp only [w] at hle_w; linarith
      have : z₀ ≤ D_star g := by exact_mod_cast hz₀_le
      omega
    by_cases hleD' : D_star g ≤ D' g
    · exact (sub_le_sub_right (by exact_mod_cast hleD') (ybar g)).trans
        (Finset.le_sup' (fun g' ↦ (D' g' : ℝ) - ybar g') hg)
    · rcases (isStrengthenTargetFeasible_def G_u J_u D J D').mp hD' with ⟨hD'_le, hD'_sum⟩
      let T' : Finset (G × ℕ) :=
        G_u.biUnion fun g' ↦ (Finset.Icc (D' g' + 1) (D g')).map (fiberPairEmbed g')
      have hT'_card : T'.card ≤ B_greedy.card := by
        rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, heq⟩
          simp only [fiberPairEmbed_apply, Prod.mk.injEq] at heq; exact hne heq.1.symm)]
        have hsum_card : (∑ g' ∈ G_u, ((Finset.Icc (D' g' + 1) (D g')).map
            (fiberPairEmbed g')).card) = (∑ g' ∈ G_u, D g') - ∑ g' ∈ G_u, D' g' := by
          have hadd : (∑ g' ∈ G_u, ((Finset.Icc (D' g' + 1) (D g')).map
              (fiberPairEmbed g')).card) + ∑ g' ∈ G_u, D' g' = ∑ g' ∈ G_u, D g' := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun g' hg' ↦ ?_
            rw [Finset.card_map, Nat.card_Icc]; have := hD'_le g' hg'; omega
          have hle_sum : ∑ g' ∈ G_u, D' g' ≤ ∑ g' ∈ G_u, D g' := Finset.sum_le_sum hD'_le; omega
        rw [hsum_card, hB_spec.2, strengthenRank_def]; omega
      have he_T' : (g, D_star g) ∈ T' := by
        simp only [T', Finset.mem_biUnion, Finset.mem_map, Finset.mem_Icc, fiberPairEmbed_apply,
          Prod.mk.injEq]
        exact ⟨g, hg, D_star g, ⟨by omega, hleD⟩, rfl, rfl⟩
      have hdiff_ne : (B_greedy \ T').Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hempty, fun heq ↦ he_notB (heq ▸ he_T')⟩)
        omega
      obtain ⟨e', he'⟩ := hdiff_ne; rw [Finset.mem_sdiff] at he'
      have he'U := mem_strengthenGround.mp (hB_spec.1 he'.1)
      have he'_le_D' : e'.2 ≤ D' e'.1 := by
        by_contra hgt; apply he'.2
        simp only [T', Finset.mem_biUnion, Finset.mem_map, Finset.mem_Icc, fiberPairEmbed_apply]
        exact ⟨e'.1, he'U.1.1, e'.2, ⟨by omega, he'U.2⟩, Prod.mk.eta⟩
      have hw_le := hswap_le (Finset.mem_sdiff.mpr ⟨he_U, he_notB⟩) he'.1
      have he'_r : (e'.2 : ℝ) ≤ (D' e'.1 : ℝ) := by exact_mod_cast he'_le_D'
      have hgap : (D_star g : ℝ) - ybar g ≤ (D' e'.1 : ℝ) - ybar e'.1 := by
        dsimp only [w] at hw_le; linarith
      exact hgap.trans (Finset.le_sup' (fun g' ↦ (D' g' : ℝ) - ybar g') he'U.1.1)

/-- Strengthened `10`-crew, `2`-fire GUB cut check: on the `10`-crew `2`-fire separation instance
`(gubExampleCrews, gubExampleFires, gubExampleZ, gubExampleY)` with `G_u = {0, 1}`, `J_u = ∅`, and
initial target vector `gubExampleTargets = ![2, 10]`, the unused-crew set is empty and every
antitone enumeration `σ` of `strengthenGround Finset.univ gubExampleTargets 10` yields the unique
greedy singleton `{(1, 10)}` and strengthened targets `D' = ![2, 9]` (tightening `D_{u, 2}` from
`10` to `9` while preserving validity and strict violation `6 / 5 > 1`). -/
theorem gubExample_strengthenGreedy_targets
    (σ : Fin (strengthenGround (Finset.univ : Finset (Fin 2)) gubExampleTargets 10).card ≃
      ↥(strengthenGround (Finset.univ : Finset (Fin 2)) gubExampleTargets 10))
    (hσ : Antitone (fun i ↦ ((σ i).1.2 : ℝ) -
      ∑ q : FirePlan (gubExampleFires (σ i).1.1),
        (fireDemand q 2 : ℝ) * gubExampleY (σ i).1.1 q)) :
    let U := strengthenGround (Finset.univ : Finset (Fin 2)) gubExampleTargets 10
    let M := strengthenMatroid (Finset.univ : Finset (Fin 2)) (∅ : Finset (Fin 10))
      gubExampleTargets 10
    let B_greedy := M.greedyFinsetOn U σ
    let D' := strengthenTargets (Finset.univ : Finset (Fin 2)) gubExampleTargets B_greedy
    unusedCrews gubExampleCrews 2 Finset.univ gubExampleZ = ∅ ∧
    B_greedy = {((1 : Fin 2), 10)} ∧ D' = ![2, 9] ∧
    IsStrengthenTargetFeasible (Finset.univ : Finset (Fin 2)) (∅ : Finset (Fin 10))
      gubExampleTargets 10 D' ∧
    (∑ g ∈ (Finset.univ : Finset (Fin 2)), ∑ q : FirePlan (gubExampleFires g),
      (if D' g ≤ fireDemand q 2 then (1 : ℝ) else 0) * gubExampleY g q) +
    (∑ j ∈ (∅ : Finset (Fin 10)), ∑ p : CrewRoute (gubExampleCrews j),
      (if ∑ g ∈ (Finset.univ : Finset (Fin 2)), crewAssign p g 2 = 0 then (1 : ℝ) else 0) *
        gubExampleZ j p) = 6 / 5 := by
  intro U M B_greedy D'
  have hunused : unusedCrews gubExampleCrews 2 Finset.univ gubExampleZ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    exact fun j hj ↦ (gubExample_crewActive_pos j).ne' (mem_unusedCrews.mp hj)
  have hD_le : ∀ g ∈ (Finset.univ : Finset (Fin 2)), gubExampleTargets g ≤ 10 := by
    intro g _; fin_cases g <;> simp
  have hcov : 10 < (∑ g ∈ (Finset.univ : Finset (Fin 2)), gubExampleTargets g) +
      (∅ : Finset (Fin 10)).card := by rw [Fin.sum_univ_two]; simp
  have hrk : strengthenRank (Finset.univ : Finset (Fin 2)) (∅ : Finset (Fin 10))
      gubExampleTargets 10 = 1 := by rw [strengthenRank_def, Fin.sum_univ_two]; simp
  have hrk_encard :
      (strengthenRank (Finset.univ : Finset (Fin 2)) (∅ : Finset (Fin 10))
        gubExampleTargets 10 : ℕ∞) ≤ (U : Set (Fin 2 × ℕ)).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le, hrk,
      strengthenGround_card _ _ _ hD_le, Fin.sum_univ_two]
    simp
  have hE : M.E = (U : Set (Fin 2 × ℕ)) := by
    dsimp only [M]; rw [strengthenMatroid_def, Matroid.unifOn_ground]
  have hB_base : M.IsBase (B_greedy : Set (Fin 2 × ℕ)) :=
    Matroid.isBase_greedyFinsetOn hE.subset σ
  have hB_spec : B_greedy ⊆ U ∧ B_greedy.card = 1 := by
    have hb : M.IsBase (B_greedy : Set (Fin 2 × ℕ)) := hB_base
    dsimp only [M] at hb; rw [strengthenMatroid_def] at hb
    have hb' := (Matroid.unifOn_isBase_iff_of_le hrk_encard).mp hb
    rwa [Finset.coe_subset, Set.encard_coe_eq_coe_finsetCard, hrk, Nat.cast_one,
      Nat.cast_eq_one] at hb'
  have hB1_base : M.IsBase (({((1 : Fin 2), 10)} : Finset (Fin 2 × ℕ)) : Set (Fin 2 × ℕ)) := by
    dsimp only [M]; rw [strengthenMatroid_def]
    refine (Matroid.unifOn_isBase_iff_of_le hrk_encard).mpr ⟨?_, ?_⟩
    · rw [Finset.coe_subset, Finset.singleton_subset_iff]; dsimp only [U]
      exact mem_strengthenGround.mpr
        ⟨⟨Finset.mem_univ _, Nat.succ_le_succ (Nat.zero_le 9), le_rfl⟩,
          Nat.le_of_eq gubExampleTargets_one.symm⟩
    · rw [Set.encard_coe_eq_coe_finsetCard, hrk]; simp
  let w : Fin 2 × ℕ → ℝ := fun x ↦
    (x.2 : ℝ) - ∑ q : FirePlan (gubExampleFires x.1), (fireDemand q 2 : ℝ) * gubExampleY x.1 q
  have hle_sum :
      ∑ e ∈ ({((1 : Fin 2), 10)} : Finset (Fin 2 × ℕ)), w e ≤ ∑ e ∈ B_greedy, w e :=
    Matroid.sum_le_sum_greedyFinsetOn_of_isBase (w := w) hE.subset hσ hB1_base
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hB_spec.2
  have he₀_U : e₀ ∈ U := hB_spec.1 (he₀ ▸ Finset.mem_singleton_self e₀)
  rw [he₀, Finset.sum_singleton, Finset.sum_singleton] at hle_sum
  have he₀_eq : e₀ = ((1 : Fin 2), 10) := by
    rcases e₀ with ⟨g, z⟩; have hmem := mem_strengthenGround.mp he₀_U
    dsimp only [w] at hle_sum
    rw [gubExample_expectedDemand 1, gubExample_expectedDemand g] at hle_sum
    fin_cases g
    · have hz : z ≤ 2 := by simpa using hmem.2
      have hzr : (z : ℝ) ≤ 2 := by exact_mod_cast hz
      simp at hle_sum; linarith
    · have hz : z ≤ 10 := by simpa using hmem.2
      simp at hle_sum; have hz10 : z = 10 := by omega
      subst hz10; rfl
  have hB_eq : B_greedy = {((1 : Fin 2), 10)} := he₀.trans (by rw [he₀_eq])
  have hD'_eq : D' = ![2, 9] := by
    funext g
    change strengthenTargets Finset.univ gubExampleTargets B_greedy g = (![2, 9] : Fin 2 → ℕ) g
    rw [hB_eq, gubExampleTargets_def]; fin_cases g <;> decide
  have hlhs :
      (∑ g ∈ (Finset.univ : Finset (Fin 2)), ∑ q : FirePlan (gubExampleFires g),
        (if D' g ≤ fireDemand q 2 then (1 : ℝ) else 0) * gubExampleY g q) +
      (∑ j ∈ (∅ : Finset (Fin 10)), ∑ p : CrewRoute (gubExampleCrews j),
        (if ∑ g ∈ (Finset.univ : Finset (Fin 2)), crewAssign p g 2 = 0 then (1 : ℝ) else 0) *
          gubExampleZ j p) = 6 / 5 := by
    rw [hD'_eq, Finset.sum_empty, add_zero, Fin.sum_univ_two,
      gubExample_fireIndicator_sum ![2, 9] 0, gubExample_fireIndicator_sum ![2, 9] 1]
    simp; norm_num
  exact ⟨hunused, hB_eq, hD'_eq, strengthenTargets_feasible_of_indep _ _ _ hcov hB_base.indep,
    hlhs⟩

end MatroidStrengthening

end Papers.arxiv_2605_04510
