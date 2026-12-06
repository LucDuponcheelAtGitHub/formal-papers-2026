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

public import Papers.arxiv_2605_04510.CuttingPlanes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Robust GUB Cover Cut Pool

This module constructs the explicit finite pool `gubCutPool` of robust generalized-upper-bound
(GUB) cover cuts (`gubCoverRobustCut`) across all horizon periods `t ∈ {1, ..., T}`, fire subsets
`G_u ⊆ G`, crew subsets `J_u ⊆ Fin J`, and cover demand profiles `D : G → ℕ` supported on `G_u`,
and proves period-support and integer-feasibility validity for every cut in the pool.

## Main declarations

- `Papers.arxiv_2605_04510.gubCoverRobustCut`
- `Papers.arxiv_2605_04510.gubCoverRobustCut_time`
- `Papers.arxiv_2605_04510.gubCoverRobustCut_rhs`
- `Papers.arxiv_2605_04510.gubCoverRobustCut_eval`
- `Papers.arxiv_2605_04510.gubCoverRobustCut_valid_of_ipFeasible`
- `Papers.arxiv_2605_04510.gubCutPool`
- `Papers.arxiv_2605_04510.mem_gubCutPool`
- `Papers.arxiv_2605_04510.gubCoverRobustCut_mem_gubCutPool`
- `Papers.arxiv_2605_04510.gubCutPool_time_and_valid`

## Source correspondence

Corresponds to Section 5.2 (Proposition 2, Theorem 1, Equation `(8)`) and Electronic Companion
Section B.5 (Algorithm 6) of `main.tex` (`arXiv:2605.04510v1`).

## Formalization notes

In the proof of Theorem 1 (`main.tex:1461`), defining `γ_{ugjd} = 1` for `g ∈ G_u, d = 0` would sum
to `|G_u|` rather than `1` when crew `j` is idle across `G_u` (and `|G_u| - 1` rather than `0` when
working on a fire in `G_u`). `gubCoverRobustCut` normalizes these coefficients via
`1 / |G_u|` for `d = 0` and `1 / |G_u| - 1` for `d = 1` when `G_u.Nonempty`, matching
`CuttingPlanes.lean`.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-- Explicit `RobustCut` representation of a GUB cover cut `(t, G_u, J_u, D)`. -/
noncomputable def gubCoverRobustCut {G : Type*} [DecidableEq G] (_T J : ℕ) (t : ℕ)
    (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ) : RobustCut G J where
  time := t
  fireCoeff g d := if g ∈ G_u ∧ D g ≤ d then 1 else 0
  crewCoeff g j d :=
    if G_u.Nonempty then
      if g ∈ G_u ∧ j ∈ J_u then
        if d = 0 then 1 / (G_u.card : ℝ) else 1 / (G_u.card : ℝ) - 1
      else 0
    else 0
  rhs := (G_u.card : ℝ) + (J_u.card : ℝ) - 1

/-- Period index of `gubCoverRobustCut`. -/
@[simp]
theorem gubCoverRobustCut_time {G : Type*} [DecidableEq G] (T J t : ℕ)
    (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ) :
    (gubCoverRobustCut T J t G_u J_u D).time = t := by rfl

/-- Right-hand side of `gubCoverRobustCut`. -/
@[simp]
theorem gubCoverRobustCut_rhs {G : Type*} [DecidableEq G] (T J t : ℕ)
    (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ) :
    (gubCoverRobustCut T J t G_u J_u D).rhs = (G_u.card : ℝ) + (J_u.card : ℝ) - 1 := by rfl

/-- Exact evaluation formula for `gubCoverRobustCut` when `G_u.Nonempty`. -/
theorem gubCoverRobustCut_eval {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) (t : ℕ) (G_u : Finset G)
    (J_u : Finset (Fin J)) (D : G → ℕ) (hGu : G_u.Nonempty)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    (gubCoverRobustCut T J t G_u J_u D).eval crews fires z y =
      (∑ g ∈ G_u, ∑ q : FirePlan (fires g),
        (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * y g q) +
      (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
        (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) := by
  classical
  rw [RobustCut.eval_def]
  congr 1
  · have hfire : ∀ g : G,
        (∑ q : FirePlan (fires g),
          (gubCoverRobustCut T J t G_u J_u D).fireTerm g q * y g q) =
        if g ∈ G_u then ∑ q : FirePlan (fires g),
          (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * y g q else 0 := fun g ↦ by
      by_cases hg : g ∈ G_u
      · simp only [hg, ↓reduceIte]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [robustCut_fireTerm_eq]
        simp [gubCoverRobustCut, hg]
      · simp only [hg, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [robustCut_fireTerm_eq]
        simp [gubCoverRobustCut, hg]
    simp_rw [hfire, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · have hGu_ne : (G_u.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hGu.card_pos).ne'
    have hcrew_term : ∀ (j : Fin J) (p : CrewRoute (crews j)),
        (gubCoverRobustCut T J t G_u J_u D).crewTerm j p =
          if j ∈ J_u then (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) else 0 :=
      fun j p ↦ by
        rw [robustCut_crewTerm_eq]
        have h0 (g : G) : (gubCoverRobustCut T J t G_u J_u D).crewCoeff g j 0 =
            if g ∈ G_u ∧ j ∈ J_u then 1 / (G_u.card : ℝ) else 0 := by
          simp [gubCoverRobustCut, hGu]
        have h1 (g : G) : (gubCoverRobustCut T J t G_u J_u D).crewCoeff g j 1 =
            if g ∈ G_u ∧ j ∈ J_u then 1 / (G_u.card : ℝ) - 1 else 0 := by
          simp [gubCoverRobustCut, hGu]
        simp_rw [h0, h1, gubCoverRobustCut_time]
        by_cases hj : j ∈ J_u
        · simp only [hj, and_true, ↓reduceIte]
          have h0_sum : (∑ g : G, if g ∈ G_u then 1 / (G_u.card : ℝ) else 0) = 1 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hGu_ne]
          have h1_sum : (∑ g : G,
              ((if g ∈ G_u then 1 / (G_u.card : ℝ) - 1 else 0) -
                (if g ∈ G_u then 1 / (G_u.card : ℝ) else 0)) * (crewAssign p g t : ℝ)) =
              -∑ g ∈ G_u, (crewAssign p g t : ℝ) := by
            rw [(Finset.sum_congr rfl fun g _ ↦ by
                  by_cases hg : g ∈ G_u
                  · simp only [hg, ↓reduceIte]; ring
                  · simp [hg] :
                _ = ∑ g : G, if g ∈ G_u then -(crewAssign p g t : ℝ) else 0),
              ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_neg_distrib]
          rw [h0_sum, h1_sum]
          rcases sum_crewAssign_sub_mem_zero_one G_u p t with hz | ho
          · simp [hz, (by exact_mod_cast hz : (∑ g ∈ G_u, (crewAssign p g t : ℝ)) = 0)]
          · simp [ho, (by exact_mod_cast ho : (∑ g ∈ G_u, (crewAssign p g t : ℝ)) = 1)]
        · simp [hj]
    have hcrew_sum : ∀ j : Fin J,
        (∑ p : CrewRoute (crews j),
          (gubCoverRobustCut T J t G_u J_u D).crewTerm j p * z j p) =
        if j ∈ J_u then ∑ p : CrewRoute (crews j),
          (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p else 0 :=
      fun j ↦ by by_cases hj : j ∈ J_u <;> simp [hcrew_term, hj]
    simp_rw [hcrew_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Integer-feasibility validity of `gubCoverRobustCut` under the GUB cover condition. -/
theorem gubCoverRobustCut_valid_of_ipFeasible {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ T) (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ)
    (hcover : J < (∑ g ∈ G_u, D g) + J_u.card)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hIP : IsSetPartitionIPFeasible crews fires z y) :
    (gubCoverRobustCut T J t G_u J_u D).eval crews fires z y ≤
      (gubCoverRobustCut T J t G_u J_u D).rhs := by
  obtain ⟨hGu, -, -⟩ := gubCover_as_agubCover J G_u J_u D hcover
  rw [gubCoverRobustCut_eval crews fires t G_u J_u D hGu z y, gubCoverRobustCut_rhs]
  exact gubCover_valid_of_ipFeasible crews fires ht1 ht2 G_u J_u D hcover hIP

/-- Explicit finite pool of all GUB cover cuts represented as `RobustCut G J`. -/
noncomputable def gubCutPool {G : Type*} [Fintype G] [DecidableEq G] (T J : ℕ) :
    Finset (RobustCut G J) := by
  classical
  exact (Icc 1 T).biUnion fun t ↦
    (univ : Finset G).powerset.biUnion fun G_u ↦
      (univ : Finset (Fin J)).powerset.biUnion fun J_u ↦
        ((Fintype.piFinset fun g : G ↦ if g ∈ G_u then range (J + 1) else {0}).filter
            (fun D ↦ J < (∑ g ∈ G_u, D g) + J_u.card)).image
          (gubCoverRobustCut T J t G_u J_u)

/-- Membership characterization for `gubCutPool`. -/
theorem mem_gubCutPool {G : Type*} [Fintype G] [DecidableEq G] {T J : ℕ} {u : RobustCut G J} :
    u ∈ gubCutPool T J ↔
      ∃ t ∈ Icc 1 T, ∃ G_u : Finset G, ∃ J_u : Finset (Fin J), ∃ D : G → ℕ,
        (∀ g ∈ G_u, D g ≤ J) ∧ (∀ g ∉ G_u, D g = 0) ∧
          J < (∑ g ∈ G_u, D g) + J_u.card ∧ gubCoverRobustCut T J t G_u J_u D = u := by
  classical
  rw [gubCutPool]
  simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.subset_univ, true_and,
    Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨t, ht, G_u, J_u, D, ⟨hD, hcover⟩, rfl⟩
    refine ⟨t, ht, G_u, J_u, D, fun g hg ↦ ?_, fun g hg ↦ ?_, hcover, rfl⟩
    · have := hD g; simp only [hg, ↓reduceIte, Finset.mem_range] at this; omega
    · have := hD g; simp only [hg, ↓reduceIte, Finset.mem_singleton] at this; exact this
  · rintro ⟨t, ht, G_u, J_u, D, hDin, hDout, hcover, rfl⟩
    refine ⟨t, ht, G_u, J_u, D, ⟨fun g ↦ ?_, hcover⟩, rfl⟩
    by_cases hg : g ∈ G_u
    · simp only [hg, ↓reduceIte, Finset.mem_range]; exact Nat.lt_succ_of_le (hDin g hg)
    · simp only [hg, ↓reduceIte, Finset.mem_singleton]; exact hDout g hg

/-- Every valid `(t, G_u, J_u, D)` GUB cover cut with `D` supported on `G_u` belongs to
`gubCutPool`. -/
theorem gubCoverRobustCut_mem_gubCutPool {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ T) (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ)
    (hD_in : ∀ g ∈ G_u, D g ≤ J) (hD_out : ∀ g ∉ G_u, D g = 0)
    (hcover : J < (∑ g ∈ G_u, D g) + J_u.card) :
    gubCoverRobustCut T J t G_u J_u D ∈ gubCutPool T J :=
  mem_gubCutPool.mpr ⟨t, mem_Icc.mpr ⟨ht1, ht2⟩, G_u, J_u, D, hD_in, hD_out, hcover, rfl⟩

/-- Period bounds and IP validity for every cut in `gubCutPool`. -/
theorem gubCutPool_time_and_valid {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    ∀ u ∈ (gubCutPool T J : Finset (RobustCut G J)),
      (1 ≤ u.time ∧ u.time ≤ T) ∧
        ∀ (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
          (y : ∀ g : G, FirePlan (fires g) → ℝ),
          IsSetPartitionIPFeasible crews fires z y → u.eval crews fires z y ≤ u.rhs := by
  intro u hu
  rcases mem_gubCutPool.mp hu with ⟨t, ht, G_u, J_u, D, -, -, hcover, rfl⟩
  rw [Finset.mem_Icc] at ht
  exact ⟨⟨gubCoverRobustCut_time T J t G_u J_u D ▸ ht.1,
      gubCoverRobustCut_time T J t G_u J_u D ▸ ht.2⟩,
    fun _ _ hIP ↦ gubCoverRobustCut_valid_of_ipFeasible crews fires ht.1 ht.2 G_u J_u D hcover hIP⟩

end Papers.arxiv_2605_04510
