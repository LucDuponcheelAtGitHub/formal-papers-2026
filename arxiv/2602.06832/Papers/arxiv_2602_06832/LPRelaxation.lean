module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06832.AlgorithmsRelaxed
public import Papers.arxiv_2602_06832.Model

import Papers.arxiv_2602_06832.DegreeConcentration
import Papers.arxiv_2602_06832.ScoreConcentration

/-!
# Bistochastic LP Relaxation and Exact Recovery Above the Threshold

Formalization of the bistochastic `ℓ₁` LP relaxation and Hungarian projection analysis from
Nicolas Fraiman and Michael Nisenzon, *Exact recovery for seeded graph matching*
(`arXiv:2602.06832v2`), proved under standard Lean axioms.

## Main declarations & source correspondence (`graph_matching.tex`, Section 4.2)

- `lem:lp_assignment_equivalence`: `lpUnrevealedBlockObj`,
  `lpUnrevealedBlockObj_eq_of_stabilizesSeeds`, `injOn_of_isSeedFixedDoublyStochastic`, `lpConst`,
  `lpConst_nonneg`, `lpMatchingObj_eq_decomp`.
- `lem:unrevealed_concentration`: `unrevealedDeg`, `lpRowReplace`,
  `lpUnrevealedBlockObj_rowReplace_le`, `unrevealed_concentration`.
- `th:lp_SBM`: `lpUnrevealedBlockObj_sub_le`, `lpUnrevealedBlockObj_sub_permMatrix_le`,
  `isLPMatchingOutput_exactRecovery`, `lpMatching_exactRecovery`.

## Formalization Notes

Both `(U × π_R(R))` and `(R × (V \ π_R(R)))` cross-blocks contribute `-2 ∑ D_{u v} S(u, v)`
(giving coefficient `4` rather than `2` in `lem:lp_assignment_equivalence`), and row replacement
`D^x` need not preserve column-stochasticity, so `th:lp_SBM` compares feasible `D` directly
against the feasible permutation matrix `D*` (`Papers/arxiv_2602_06832/ErrataLPRelaxation.lean`).
-/

public section

namespace Papers.arxiv_2602_06832

open MeasureTheory ProbabilityTheory unitInterval Filter

/-! ### 1. Seed-target congruence helpers and LP objective block decomposition -/

section CongruenceHelpers

variable {V : Type*}

private lemma revealedTarget_congr [DecidableEq V] {R : Finset V} {πR₁ πR₂ : V → V}
    (h : ∀ r ∈ R, πR₁ r = πR₂ r) : revealedTarget R πR₁ = revealedTarget R πR₂ := by
  rw [revealedTarget_def, revealedTarget_def]; exact Finset.image_congr h

private lemma unrevealedTarget_congr [Fintype V] [DecidableEq V] {R : Finset V}
    {πR₁ πR₂ : V → V} (h : ∀ r ∈ R, πR₁ r = πR₂ r) :
    unrevealedTarget R πR₁ = unrevealedTarget R πR₂ := by
  rw [unrevealedTarget_def, unrevealedTarget_def, revealedTarget_congr h]

private lemma overlapScore_congr (A B : SimpleGraph V) {R : Finset V}
    {πR₁ πR₂ : V → V} (h : ∀ r ∈ R, πR₁ r = πR₂ r) (u v : V) :
    overlapScore A B R πR₁ u v = overlapScore A B R πR₂ u v := by
  classical
  rw [overlapScore_eq_card_filter, overlapScore_eq_card_filter]; congr 1; ext r
  simp only [Finset.mem_filter]
  exact and_congr_right fun hr ↦ and_congr_right fun _ ↦ by rw [h r hr]

private lemma permMatrix_apply [DecidableEq V] (π : Equiv.Perm V) (u v : V) :
    Equiv.Perm.permMatrix ℝ π u v = if v = π u then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]; simp [eq_comm]

private lemma abs_indicator_sub_eq {P : Prop} [Decidable P] {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(if P then (1 : ℝ) else 0) - x| = (if P then 1 else 0) + x - 2 * (if P then x else 0) := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hx1)]; ring
  · simp only [hP, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hx0]; ring

private lemma card_seedNeighborsA_eq_sum (A : SimpleGraph V) [DecidableRel A.Adj]
    (R : Finset V) (u : V) :
    ((seedNeighborsA A R u).card : ℝ) = ∑ r ∈ R, if A.Adj u r then (1 : ℝ) else 0 := by
  rw [show seedNeighborsA A R u = R.filter (fun r ↦ A.Adj u r) by ext; simp [mem_seedNeighborsA],
    Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma card_seedNeighborsB_eq_sum (B : SimpleGraph V) [DecidableRel B.Adj]
    (R : Finset V) (πR : V → V) (v : V) :
    ((seedNeighborsB B R πR v).card : ℝ) = ∑ r ∈ R, if B.Adj v (πR r) then (1 : ℝ) else 0 := by
  rw [show seedNeighborsB B R πR v = R.filter (fun r ↦ B.Adj v (πR r)) by
      ext; simp [mem_seedNeighborsB], Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma bistochastic_indicator_cross_sum (U T R : Finset V)
    (P Q : V → V → Prop) [DecidableRel P] [DecidableRel Q] (W : V → V → ℝ)
    (hnn : ∀ u ∈ U, ∀ v ∈ T, 0 ≤ W u v)
    (hrow : ∀ u ∈ U, ∑ v ∈ T, W u v = 1) (hcol : ∀ v ∈ T, ∑ u ∈ U, W u v = 1) :
    (∑ u ∈ U, ∑ r ∈ R,
        |(if P u r then (1 : ℝ) else 0) - ∑ v ∈ T, W u v * (if Q v r then (1 : ℝ) else 0)|) =
      (∑ u ∈ U, ∑ r ∈ R, if P u r then (1 : ℝ) else 0) +
        (∑ v ∈ T, ∑ r ∈ R, if Q v r then (1 : ℝ) else 0) -
        2 * ∑ u ∈ U, ∑ v ∈ T, W u v * (∑ r ∈ R, if P u r ∧ Q v r then (1 : ℝ) else 0) := by
  have hterm (u) (hu : u ∈ U) (r) (_ : r ∈ R) :
      |(if P u r then (1 : ℝ) else 0) - ∑ v ∈ T, W u v * (if Q v r then (1 : ℝ) else 0)| =
        (if P u r then (1 : ℝ) else 0) + (∑ v ∈ T, W u v * (if Q v r then (1 : ℝ) else 0)) -
          2 * ∑ v ∈ T, W u v * (if P u r ∧ Q v r then (1 : ℝ) else 0) := by
    set X : ℝ := ∑ v ∈ T, W u v * (if Q v r then (1 : ℝ) else 0)
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun v hv ↦
      mul_nonneg (hnn u hu v hv) (by split_ifs <;> norm_num)
    have hX1 : X ≤ 1 := (Finset.sum_le_sum fun v hv ↦ by
      by_cases hQ : Q v r <;> simp [hQ, hnn u hu v hv]).trans_eq (hrow u hu)
    rw [abs_indicator_sub_eq hX0 hX1]; congr 2; by_cases hP : P u r <;> simp [X, hP]
  have hswap (F : V → V → V → ℝ) :
      (∑ u ∈ U, ∑ r ∈ R, ∑ v ∈ T, W u v * F u v r) =
        ∑ u ∈ U, ∑ v ∈ T, W u v * ∑ r ∈ R, F u v r :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)
  rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun r hr ↦ hterm u hu r hr]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap (fun _ v r ↦ if Q v r then 1 else 0),
    hswap (fun u v r ↦ if P u r ∧ Q v r then 1 else 0)]
  congr 2; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [← Finset.sum_mul, hcol v hv, one_mul]

end CongruenceHelpers

section LPAssignmentEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unrevealed-block alignment objective
`Φ(D) = ∑_{u ∈ U} ∑_{v ∈ V \ π_R(R)} |(A D - D B)_{u v}|`. -/
noncomputable def lpUnrevealedBlockObj (A B : SimpleGraph V) (R : Finset V) (πR : V → V)
    (D : Matrix V V ℝ) : ℝ := by
  classical
  exact ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedTarget R πR,
    |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u v)|

lemma lpUnrevealedBlockObj_def (A B : SimpleGraph V) (R : Finset V) (πR : V → V)
    (D : Matrix V V ℝ) :
    lpUnrevealedBlockObj A B R πR D = by
      classical exact ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedTarget R πR,
        |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u v)| := by rfl

lemma lpUnrevealedBlockObj_eq_sum (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    (R : Finset V) (πR : V → V) (D : Matrix V V ℝ) :
    lpUnrevealedBlockObj A B R πR D = ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedTarget R πR,
      |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u v)| := by
  rw [lpUnrevealedBlockObj_def]; convert rfl

lemma lpUnrevealedBlockObj_nonneg (A B : SimpleGraph V) (R : Finset V) (πR : V → V)
    (D : Matrix V V ℝ) : 0 ≤ lpUnrevealedBlockObj A B R πR D := by
  classical rw [lpUnrevealedBlockObj_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- When `π` stabilizes `R` and `πR` agrees with `π` on `R`, `V \ π_R(R) = U`, so
`lpUnrevealedBlockObj` sums over `U × U`. -/
lemma lpUnrevealedBlockObj_eq_of_stabilizesSeeds (A B : SimpleGraph V)
    [DecidableRel A.Adj] [DecidableRel B.Adj] {R : Finset V} {πR : V → V} {π : Equiv.Perm V}
    (hstab : StabilizesSeeds R π) (hπR : ∀ r ∈ R, πR r = π r) (D : Matrix V V ℝ) :
    lpUnrevealedBlockObj A B R πR D = ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
      |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u v)| := by
  rw [lpUnrevealedBlockObj_eq_sum, unrevealedTarget_congr hπR,
    unrevealedTarget_eq_unrevealedSet_of_stabilizesSeeds hstab]

/-- Any seed-fixed doubly stochastic matrix certifies injectivity of `πR` on `R`. -/
lemma injOn_of_isSeedFixedDoublyStochastic {R : Finset V} {πR : V → V} {D : Matrix V V ℝ}
    (hD : IsSeedFixedDoublyStochastic R πR D) : Set.InjOn πR R := by
  intro r₁ hr₁ r₂ hr₂ heq; by_contra hne
  have hzero := isSeedFixedDoublyStochastic_entry_col_of_mem hD hr₁ (Ne.symm hne)
  rw [heq, hD.2 r₂ hr₂] at hzero; exact one_ne_zero hzero

private lemma isSeedFixed_zero_rt {R : Finset V} {πR : V → V} {D : Matrix V V ℝ}
    (hD : IsSeedFixedDoublyStochastic R πR D) {r : V} (hr : r ∈ R)
    {v : V} (hv : v ∈ unrevealedTarget R πR) : D r v = 0 :=
  isSeedFixedDoublyStochastic_entry_of_mem hD hr
    (Ne.symm ((mem_unrevealedTarget R πR v).mp hv r hr))

private lemma isSeedFixed_zero_ur {R : Finset V} {πR : V → V} {D : Matrix V V ℝ}
    (hD : IsSeedFixedDoublyStochastic R πR D) {u : V} (hu : u ∈ unrevealedSet R)
    {w : V} (hw : w ∈ revealedTarget R πR) : D u w = 0 := by
  obtain ⟨r, hr, rfl⟩ := (mem_revealedTarget R πR w).mp hw
  exact isSeedFixedDoublyStochastic_entry_col_of_mem hD hr fun h ↦
    (mem_unrevealedSet R u).mp hu (h ▸ hr)

private lemma isSeedFixed_sum_row_target {R : Finset V} {πR : V → V} {D : Matrix V V ℝ}
    (hD : IsSeedFixedDoublyStochastic R πR D) {u : V} (hu : u ∈ unrevealedSet R) :
    ∑ v ∈ unrevealedTarget R πR, D u v = 1 := by
  have h := Finset.sum_add_sum_compl (revealedTarget R πR) (fun v ↦ D u v)
  rw [Finset.sum_eq_zero fun w hw ↦ isSeedFixed_zero_ur hD hu hw, zero_add,
    ← unrevealedTarget_def] at h
  exact h.trans (sum_row_of_mem_doublyStochastic hD.1 u)

private lemma isSeedFixed_sum_col_unrevealed {R : Finset V} {πR : V → V} {D : Matrix V V ℝ}
    (hD : IsSeedFixedDoublyStochastic R πR D) {v : V} (hv : v ∈ unrevealedTarget R πR) :
    ∑ u ∈ unrevealedSet R, D u v = 1 := by
  have h := Finset.sum_add_sum_compl R (fun u ↦ D u v)
  rw [Finset.sum_eq_zero fun r hr ↦ isSeedFixed_zero_rt hD hr hv, zero_add,
    ← unrevealedSet_def] at h
  exact h.trans (sum_col_of_mem_doublyStochastic hD.1 v)

private lemma adjMatrix_mul_seed_col (A : SimpleGraph V) [DecidableRel A.Adj]
    {R : Finset V} {πR : V → V} {D : Matrix V V ℝ} (hD : IsSeedFixedDoublyStochastic R πR D)
    (u : V) {r : V} (hr : r ∈ R) :
    (A.adjMatrix ℝ * D) u (πR r) = if A.Adj u r then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r
    (fun w _ hne ↦ by rw [isSeedFixedDoublyStochastic_entry_col_of_mem hD hr hne, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ r) h)]
  simp [hD.2 r hr, SimpleGraph.adjMatrix_apply]

private lemma seed_row_mul_adjMatrix (B : SimpleGraph V) [DecidableRel B.Adj]
    {R : Finset V} {πR : V → V} {D : Matrix V V ℝ} (hD : IsSeedFixedDoublyStochastic R πR D)
    {r : V} (hr : r ∈ R) (v : V) :
    (D * B.adjMatrix ℝ) r v = if B.Adj (πR r) v then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (πR r)
    (fun w _ hne ↦ by rw [isSeedFixedDoublyStochastic_entry_of_mem hD hr hne, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ (πR r)) h)]
  simp [hD.2 r hr, SimpleGraph.adjMatrix_apply]

/-- The `D`-independent nonnegative constant `C` in the LP objective decomposition, summing the
`(R × π_R(R))` mismatch and twice the seed-to-unrevealed degree totals in `A` and `B`. -/
noncomputable def lpConst (A B : SimpleGraph V) (R : Finset V) (πR : V → V) : ℝ := by
  classical exact (∑ r₁ ∈ R, ∑ r₂ ∈ R,
      |(if A.Adj r₁ r₂ then (1 : ℝ) else 0) - (if B.Adj (πR r₁) (πR r₂) then 1 else 0)|) +
    2 * (∑ u ∈ unrevealedSet R, ((seedNeighborsA A R u).card : ℝ)) +
    2 * (∑ v ∈ unrevealedTarget R πR, ((seedNeighborsB B R πR v).card : ℝ))

lemma lpConst_def (A B : SimpleGraph V) (R : Finset V) (πR : V → V) :
    lpConst A B R πR = by
      classical exact (∑ r₁ ∈ R, ∑ r₂ ∈ R,
          |(if A.Adj r₁ r₂ then (1 : ℝ) else 0) - (if B.Adj (πR r₁) (πR r₂) then 1 else 0)|) +
        2 * (∑ u ∈ unrevealedSet R, ((seedNeighborsA A R u).card : ℝ)) +
        2 * (∑ v ∈ unrevealedTarget R πR, ((seedNeighborsB B R πR v).card : ℝ)) := by rfl

private lemma lpConst_eq_sum (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    (R : Finset V) (πR : V → V) :
    lpConst A B R πR = (∑ r₁ ∈ R, ∑ r₂ ∈ R,
        |(if A.Adj r₁ r₂ then (1 : ℝ) else 0) - (if B.Adj (πR r₁) (πR r₂) then 1 else 0)|) +
      2 * (∑ u ∈ unrevealedSet R, ((seedNeighborsA A R u).card : ℝ)) +
      2 * (∑ v ∈ unrevealedTarget R πR, ((seedNeighborsB B R πR v).card : ℝ)) := by
  rw [lpConst_def]; convert rfl

/-- Nonnegativity of the `D`-independent constant `lpConst`. -/
lemma lpConst_nonneg (A B : SimpleGraph V) (R : Finset V) (πR : V → V) :
    0 ≤ lpConst A B R πR := by
  classical
  rw [lpConst_eq_sum]
  have h1 : 0 ≤ ∑ r₁ ∈ R, ∑ r₂ ∈ R,
      |(if A.Adj r₁ r₂ then (1 : ℝ) else 0) - (if B.Adj (πR r₁) (πR r₂) then 1 else 0)| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

private lemma lpBlock_rr_eq (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    {R : Finset V} {πR : V → V} {D : Matrix V V ℝ} (hD : IsSeedFixedDoublyStochastic R πR D) :
    (∑ r₁ ∈ R, ∑ w ∈ revealedTarget R πR, |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) r₁ w)|) =
      ∑ r₁ ∈ R, ∑ r₂ ∈ R,
        |(if A.Adj r₁ r₂ then (1 : ℝ) else 0) - (if B.Adj (πR r₁) (πR r₂) then 1 else 0)| := by
  refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
  rw [revealedTarget_def, Finset.sum_image (injOn_of_isSeedFixedDoublyStochastic hD)]
  exact Finset.sum_congr rfl fun r₂ hr₂ ↦ by
    rw [Matrix.sub_apply, adjMatrix_mul_seed_col A hD r₁ hr₂,
      seed_row_mul_adjMatrix B hD hr₁ (πR r₂)]

private lemma lpBlock_ur_eq (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    {R : Finset V} {πR : V → V} {D : Matrix V V ℝ} (hD : IsSeedFixedDoublyStochastic R πR D) :
    (∑ u ∈ unrevealedSet R, ∑ w ∈ revealedTarget R πR,
        |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u w)|) =
      (∑ u ∈ unrevealedSet R, ((seedNeighborsA A R u).card : ℝ)) +
        (∑ v ∈ unrevealedTarget R πR, ((seedNeighborsB B R πR v).card : ℝ)) -
        2 * ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedTarget R πR,
          D u v * (overlapScore A B R πR u v : ℝ) := by
  set U := unrevealedSet R; set T := unrevealedTarget R πR
  have hrew : (∑ u ∈ U, ∑ w ∈ revealedTarget R πR,
        |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u w)|) =
      ∑ u ∈ U, ∑ r ∈ R, |(if A.Adj u r then (1 : ℝ) else 0) -
        ∑ v ∈ T, D u v * (if B.Adj v (πR r) then (1 : ℝ) else 0)| := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [revealedTarget_def, Finset.sum_image (injOn_of_isSeedFixedDoublyStochastic hD)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hDB : (D * B.adjMatrix ℝ) u (πR r) =
        ∑ v ∈ T, D u v * (if B.Adj v (πR r) then (1 : ℝ) else 0) := by
      rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl (revealedTarget R πR),
        Finset.sum_eq_zero fun w hw ↦ by rw [isSeedFixed_zero_ur hD hu hw, zero_mul],
        zero_add, ← unrevealedTarget_def]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [SimpleGraph.adjMatrix_apply]
    rw [Matrix.sub_apply, adjMatrix_mul_seed_col A hD u hr, hDB]
  rw [hrew, bistochastic_indicator_cross_sum U T R (fun u r ↦ A.Adj u r)
    (fun v r ↦ B.Adj v (πR r)) D (fun _ _ _ _ ↦ nonneg_of_mem_doublyStochastic hD.1)
    (fun _ hu ↦ isSeedFixed_sum_row_target hD hu)
    (fun _ hv ↦ isSeedFixed_sum_col_unrevealed hD hv)]
  simp_rw [← card_seedNeighborsA_eq_sum, ← card_seedNeighborsB_eq_sum, ← overlapScore_eq_sum]

private lemma lpBlock_ru_eq (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    {R : Finset V} {πR : V → V} {D : Matrix V V ℝ} (hD : IsSeedFixedDoublyStochastic R πR D) :
    (∑ r ∈ R, ∑ v ∈ unrevealedTarget R πR, |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) r v)|) =
      (∑ u ∈ unrevealedSet R, ((seedNeighborsA A R u).card : ℝ)) +
        (∑ v ∈ unrevealedTarget R πR, ((seedNeighborsB B R πR v).card : ℝ)) -
        2 * ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedTarget R πR,
          D u v * (overlapScore A B R πR u v : ℝ) := by
  set U := unrevealedSet R; set T := unrevealedTarget R πR
  have hrew : (∑ r ∈ R, ∑ v ∈ T, |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) r v)|) =
      ∑ v ∈ T, ∑ r ∈ R, |(if B.Adj v (πR r) then (1 : ℝ) else 0) -
        ∑ u ∈ U, D u v * (if A.Adj u r then (1 : ℝ) else 0)| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    have hAD : (A.adjMatrix ℝ * D) r v =
        ∑ u ∈ U, D u v * (if A.Adj u r then (1 : ℝ) else 0) := by
      rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl R,
        Finset.sum_eq_zero fun r' hr' ↦ by rw [isSeedFixed_zero_rt hD hr' hv, mul_zero],
        zero_add, ← unrevealedSet_def]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [SimpleGraph.adjMatrix_apply, A.adj_comm, mul_comm]
    rw [Matrix.sub_apply, hAD, seed_row_mul_adjMatrix B hD hr v, abs_sub_comm]
    congr 2; simp [B.adj_comm]
  rw [hrew, bistochastic_indicator_cross_sum T U R (fun v r ↦ B.Adj v (πR r))
      (fun u r ↦ A.Adj u r) (fun v u ↦ D u v)
      (fun _ _ _ _ ↦ nonneg_of_mem_doublyStochastic hD.1)
      (fun _ hv ↦ isSeedFixed_sum_col_unrevealed hD hv)
      (fun _ hu ↦ isSeedFixed_sum_row_target hD hu),
    Finset.sum_congr rfl fun v _ ↦ (card_seedNeighborsB_eq_sum B R πR v).symm,
    Finset.sum_congr rfl fun u _ ↦ (card_seedNeighborsA_eq_sum A R u).symm]
  have h3 : (∑ v ∈ T, ∑ u ∈ U, D u v *
        ∑ r ∈ R, if B.Adj v (πR r) ∧ A.Adj u r then (1 : ℝ) else 0) =
      ∑ u ∈ U, ∑ v ∈ T, D u v * (overlapScore A B R πR u v : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [overlapScore_eq_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [and_comm]
  rw [h3]; ring

/-- Exact decomposition of the bistochastic `ℓ₁` LP objective `‖A D - D B‖₁` into the
`D`-independent constant `lpConst`, `-4` times the linear seed-overlap objective on
`U × (V \ π_R(R))`, and the unrevealed-block residual `lpUnrevealedBlockObj`. -/
theorem lpMatchingObj_eq_decomp (A B : SimpleGraph V) {R : Finset V} {πR : V → V}
    {D : Matrix V V ℝ} (hD : IsSeedFixedDoublyStochastic R πR D) :
    lpMatchingObj A B D =
      lpConst A B R πR -
        4 * (∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedTarget R πR,
          D u v * (overlapScore A B R πR u v : ℝ)) +
        lpUnrevealedBlockObj A B R πR D := by
  classical
  let M := A.adjMatrix ℝ * D - D * B.adjMatrix ℝ
  have hsplit (S : Finset V) : (∑ u ∈ S, ∑ v : V, |M u v|) =
      (∑ u ∈ S, ∑ w ∈ revealedTarget R πR, |M u w|) +
        ∑ u ∈ S, ∑ v ∈ unrevealedTarget R πR, |M u v| := by
    rw [← Finset.sum_add_distrib, unrevealedTarget_def]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_sum_compl _ _).symm
  rw [lpMatchingObj_def, ← Finset.sum_add_sum_compl R, show Rᶜ = unrevealedSet R from
    (unrevealedSet_def R).symm, hsplit R, hsplit (unrevealedSet R), ← lpUnrevealedBlockObj_eq_sum,
    lpBlock_rr_eq A B hD, lpBlock_ru_eq A B hD, lpBlock_ur_eq A B hD, lpConst_eq_sum]
  ring

end LPAssignmentEquivalence

/-! ### 2. Unrevealed-block row-replacement Lipschitz bound and concentration -/

section UnrevealedConcentrationDet

variable {V : Type*}

/-- Degree `deg_{G, S}(u) = |{w ∈ S | G.Adj u w}|` of vertex `u` into vertex subset `S`. -/
noncomputable def unrevealedDeg (G : SimpleGraph V) (S : Finset V) (u : V) : ℕ := by
  classical exact (S.filter fun w ↦ G.Adj u w).card

lemma unrevealedDeg_def (G : SimpleGraph V) (S : Finset V) (u : V) :
    unrevealedDeg G S u = by classical exact (S.filter fun w ↦ G.Adj u w).card := by rfl

lemma unrevealedDeg_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) : unrevealedDeg G S u = (S.filter fun w ↦ G.Adj u w).card := by
  rw [unrevealedDeg_def]; convert rfl

private lemma unrevealedDeg_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) :
    (unrevealedDeg G S u : ℝ) = ∑ w ∈ S, if G.Adj u w then (1 : ℝ) else 0 := by
  rw [unrevealedDeg_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Matrix `D^x` obtained from `D` by replacing row `x` with row `x` of `Dstar`. -/
def lpRowReplace [DecidableEq V] (D Dstar : Matrix V V ℝ) (x : V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if u = x then Dstar x v else D u v

lemma lpRowReplace_def [DecidableEq V] (D Dstar : Matrix V V ℝ) (x : V) :
    lpRowReplace D Dstar x = Matrix.of fun u v ↦ if u = x then Dstar x v else D u v := by rfl

@[simp, grind =]
lemma lpRowReplace_apply [DecidableEq V] (D Dstar : Matrix V V ℝ) (x u v : V) :
    lpRowReplace D Dstar x u v = if u = x then Dstar x v else D u v := by rfl

private lemma lpUnrevealedBlockObj_sub_le_weighted [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) (R : Finset V) (πR : V → V) {D₁ D₂ : Matrix V V ℝ}
    (hRT : ∀ r ∈ R, ∀ v ∈ unrevealedTarget R πR, D₁ r v = D₂ r v)
    (hUR : ∀ u ∈ unrevealedSet R, ∀ w ∈ revealedTarget R πR, D₁ u w = D₂ u w) :
    |lpUnrevealedBlockObj A B R πR D₁ - lpUnrevealedBlockObj A B R πR D₂| ≤
      ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedTarget R πR,
        ((unrevealedDeg A (unrevealedSet R) u : ℝ) +
          (unrevealedDeg B (unrevealedTarget R πR) v : ℝ)) * |D₁ u v - D₂ u v| := by
  classical
  set U := unrevealedSet R; set T := unrevealedTarget R πR
  have htri : |lpUnrevealedBlockObj A B R πR D₁ - lpUnrevealedBlockObj A B R πR D₂| ≤
      (∑ u ∈ U, ∑ v ∈ T, |((A.adjMatrix ℝ * (D₁ - D₂)) u v)|) +
        ∑ u ∈ U, ∑ v ∈ T, |(((D₁ - D₂) * B.adjMatrix ℝ) u v)| := by
    rw [lpUnrevealedBlockObj_eq_sum, lpUnrevealedBlockObj_eq_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    have hlin : (A.adjMatrix ℝ * D₁ - D₁ * B.adjMatrix ℝ) u v -
        (A.adjMatrix ℝ * D₂ - D₂ * B.adjMatrix ℝ) u v =
        (A.adjMatrix ℝ * (D₁ - D₂)) u v - ((D₁ - D₂) * B.adjMatrix ℝ) u v := by
      simp only [Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul]; ring
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hlin ▸ abs_sub _ _)
  have h1 : (∑ u' ∈ U, ∑ v ∈ T, |((A.adjMatrix ℝ * (D₁ - D₂)) u' v)|) ≤
      ∑ u ∈ U, ∑ v ∈ T, (unrevealedDeg A U u : ℝ) * |D₁ u v - D₂ u v| := by
    calc (∑ u' ∈ U, ∑ v ∈ T, |((A.adjMatrix ℝ * (D₁ - D₂)) u' v)|)
        ≤ ∑ u' ∈ U, ∑ v ∈ T, ∑ u ∈ U, (if A.Adj u u' then (1 : ℝ) else 0) * |D₁ u v - D₂ u v| :=
          Finset.sum_le_sum fun u' _ ↦ Finset.sum_le_sum fun v hv ↦ by
            rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl R,
              Finset.sum_eq_zero fun r hr ↦ by simp [Matrix.sub_apply, hRT r hr v hv],
              zero_add, show Rᶜ = U from rfl]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ le_of_eq ?_)
            rw [SimpleGraph.adjMatrix_apply, Matrix.sub_apply, abs_mul, A.adj_comm]
            exact congrArg (· * |D₁ u v - D₂ u v|) (by split_ifs <;> simp)
      _ = ∑ u ∈ U, ∑ v ∈ T, (unrevealedDeg A U u : ℝ) * |D₁ u v - D₂ u v| := by
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun u _ ↦ ?_)).trans Finset.sum_comm
          rw [← Finset.sum_mul, ← unrevealedDeg_eq_sum]
  have h2 : (∑ u ∈ U, ∑ v' ∈ T, |(((D₁ - D₂) * B.adjMatrix ℝ) u v')|) ≤
      ∑ u ∈ U, ∑ v ∈ T, (unrevealedDeg B T v : ℝ) * |D₁ u v - D₂ u v| := by
    calc (∑ u ∈ U, ∑ v' ∈ T, |(((D₁ - D₂) * B.adjMatrix ℝ) u v')|)
        ≤ ∑ u ∈ U, ∑ v' ∈ T, ∑ v ∈ T, |D₁ u v - D₂ u v| * (if B.Adj v v' then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v' _ ↦ by
            rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl (revealedTarget R πR),
              Finset.sum_eq_zero fun w hw ↦ by simp [Matrix.sub_apply, hUR u hu w hw],
              zero_add, show (revealedTarget R πR)ᶜ = T from rfl]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ le_of_eq ?_)
            rw [SimpleGraph.adjMatrix_apply, Matrix.sub_apply, abs_mul]
            exact congrArg (|D₁ u v - D₂ u v| * ·) (by split_ifs <;> simp)
      _ = ∑ u ∈ U, ∑ v ∈ T, (unrevealedDeg B T v : ℝ) * |D₁ u v - D₂ u v| :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ by
            rw [unrevealedDeg_eq_sum, mul_comm, Finset.mul_sum])
  refine htri.trans ((add_le_add h1 h2).trans_eq ?_)
  simp_rw [← Finset.sum_add_distrib, ← add_mul]

/-- Deterministic single-row Lipschitz bound on `lpUnrevealedBlockObj`: if `x ∈ U`, `D'` and `D`
agree on all rows `u ≠ x`, and `D' x` agrees with `D x` on `revealedTarget R πR`, then using
looplessness of `A` (`A_{x x} = 0`), changing `D` to `D'` alters `lpUnrevealedBlockObj` by at most
`(deg_{A, U}(x) + max_{w ∈ V \ π_R(R)} deg_{B, V \ π_R(R)}(w))` times the unrevealed row `ℓ₁`
difference. -/
theorem lpUnrevealedBlockObj_rowReplace_le [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) (R : Finset V) (πR : V → V)
    {D D' : Matrix V V ℝ} {x : V} (hx : x ∈ unrevealedSet R)
    (hrow : ∀ u ≠ x, ∀ v, D' u v = D u v) (hrev : ∀ w ∈ revealedTarget R πR, D' x w = D x w) :
    |lpUnrevealedBlockObj A B R πR D' - lpUnrevealedBlockObj A B R πR D| ≤
      ((unrevealedDeg A (unrevealedSet R) x : ℝ) +
        (((unrevealedTarget R πR).sup (unrevealedDeg B (unrevealedTarget R πR)) : ℕ) : ℝ)) *
        ∑ v ∈ unrevealedTarget R πR, |D' x v - D x v| := by
  have hRT : ∀ r ∈ R, ∀ v ∈ unrevealedTarget R πR, D' r v = D r v := fun r hr v _ ↦
    hrow r (fun heq ↦ (mem_unrevealedSet R x).mp hx (heq ▸ hr)) v
  have hUR : ∀ u ∈ unrevealedSet R, ∀ w ∈ revealedTarget R πR, D' u w = D u w := fun u _ w hw ↦
    if hux : u = x then hux ▸ hrev w hw else hrow u hux w
  refine (lpUnrevealedBlockObj_sub_le_weighted A B R πR hRT hUR).trans ?_
  rw [Finset.sum_eq_single x (fun u _ hne ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hrow u hne v])
    (fun h ↦ absurd hx h), Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (Nat.cast_le.mpr (Finset.le_sup hv))) (abs_nonneg _)

end UnrevealedConcentrationDet

section UnrevealedConcentrationAsymp

/-- High-probability unrevealed-block row-replacement concentration: for an admissible SCSBM
sequence and `a, b > 0`, there exist `K > 0` and `err : ℕ → ℝ` tending to `0` such that with
probability at least `1 - err m`, uniformly over every `D` whose row `x ∈ U_n` vanishes on
`π_R(R_n)`, replacing row `x` with row `x` of `Equiv.Perm.permMatrix ℝ π` alters
`lpUnrevealedBlockObj` by at most `(deg_{A, U}(x) + max_v deg_{B, U_tgt}(v)) ≤ 2 K` times the
row `ℓ₁` distance. -/
theorem unrevealed_concentration {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval) :
    ∃ K : ℕ, 0 < K ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m : ℕ, ∀ (π : Equiv.Perm (Fin (2 * m + 2)))
        (πR : Fin (2 * m + 2) → Fin (2 * m + 2)),
        let n := 2 * m + 2
        (∀ r ∈ Rseq n, πR r = π r) →
        1 - err m ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | ∀ (D : Matrix (Fin n) (Fin n) ℝ) (x : Fin n),
              x ∈ unrevealedSet (Rseq n) →
              (∀ w ∈ revealedTarget (Rseq n) πR, D x w = 0) →
              let A := graphA ω; let B := graphB π ω
              let Dstar := Equiv.Perm.permMatrix ℝ π; let Dx := lpRowReplace D Dstar x
              let T := unrevealedTarget (Rseq n) πR; let l1 := ∑ v ∈ T, |D x v - Dstar x v|
              let degSum : ℝ :=
                (unrevealedDeg A (unrevealedSet (Rseq n)) x : ℝ) +
                  ((T.sup (unrevealedDeg B T) : ℕ) : ℝ)
              degSum ≤ 2 * (K : ℝ) ∧
                |lpUnrevealedBlockObj A B (Rseq n) πR Dx -
                    lpUnrevealedBlockObj A B (Rseq n) πR D| ≤ degSum * l1 ∧
                |lpUnrevealedBlockObj A B (Rseq n) πR Dx -
                    lpUnrevealedBlockObj A B (Rseq n) πR D| ≤ 2 * (K : ℝ) * l1 ∧
                (l1 ≠ 0 →
                  |lpUnrevealedBlockObj A B (Rseq n) πR Dx -
                      lpUnrevealedBlockObj A B (Rseq n) πR D| / l1 ≤ degSum)} := by
  obtain ⟨K, hK, err, herr, hdeg⟩ := unrevealedDegrees_bounded_whp hadm ha hb s
  refine ⟨K, hK, err, herr, fun m π πR hπR ↦ (hdeg m π).trans (measureReal_mono fun ω hω ↦ ?_)⟩
  rcases hω with ⟨hdegA, hdegB⟩; intro D x hx hDzero
  let n := 2 * m + 2; let A := graphA ω; let B := graphB π ω
  let Dstar := Equiv.Perm.permMatrix ℝ π; let Dx := lpRowReplace D Dstar x
  let T := unrevealedTarget (Rseq n) πR; let l1 := ∑ v ∈ T, |D x v - Dstar x v|
  have hT_eq : T = unrevealedTarget (Rseq n) π := unrevealedTarget_congr hπR
  have hA_le : (unrevealedDeg A (unrevealedSet (Rseq n)) x : ℝ) ≤ K :=
    Nat.cast_le.mpr (by classical simpa [A, unrevealedDeg_eq_card_filter] using hdegA x hx)
  have hB_le : ((T.sup (unrevealedDeg B T) : ℕ) : ℝ) ≤ K := Nat.cast_le.mpr
    (Finset.sup_le fun v hv ↦ by
      classical simpa [B, T, hT_eq, unrevealedDeg_eq_card_filter] using hdegB v (hT_eq ▸ hv))
  have hdegSum_le : (unrevealedDeg A (unrevealedSet (Rseq n)) x : ℝ) +
      ((T.sup (unrevealedDeg B T) : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by linarith
  have hDx_rev : ∀ w ∈ revealedTarget (Rseq n) πR, Dx x w = D x w := fun w hw ↦ by
    obtain ⟨r, hr, rfl⟩ := (mem_revealedTarget (Rseq n) πR w).mp hw
    have hne : πR r ≠ π x := hπR r hr ▸ fun h ↦
      (mem_unrevealedSet (Rseq n) x).mp hx (π.injective h ▸ hr)
    dsimp only [Dx, Dstar]
    rw [lpRowReplace_apply, permMatrix_apply, hDzero (πR r) hw]; simp [hne]
  have hlip := lpUnrevealedBlockObj_rowReplace_le A B (Rseq n) πR hx
    (D := D) (D' := Dx) (fun u hne v ↦ by simp [Dx, hne]) hDx_rev
  rw [show (∑ v ∈ T, |Dx x v - D x v|) = l1 from
    Finset.sum_congr rfl fun _ _ ↦ by simp [Dx, abs_sub_comm]] at hlip
  have hl1_nn : 0 ≤ l1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact ⟨hdegSum_le, hlip, hlip.trans (mul_le_mul_of_nonneg_right hdegSum_le hl1_nn),
    fun hne ↦ (div_le_iff₀ (lt_of_le_of_ne hl1_nn (Ne.symm hne))).mpr hlip⟩

end UnrevealedConcentrationAsymp

/-! ### 3. Simultaneous multi-row bound and exact recovery for Algorithm 3 -/

section LPRecoveryDet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Simultaneous multi-row Lipschitz bound on `lpUnrevealedBlockObj` between any two seed-fixed
doubly stochastic matrices when unrevealed-subgraph degrees in `A` and `B` are bounded by `K`. -/
lemma lpUnrevealedBlockObj_sub_le (A B : SimpleGraph V) {R : Finset V} {πR : V → V}
    {D D' : Matrix V V ℝ} (hD : IsSeedFixedDoublyStochastic R πR D)
    (hD' : IsSeedFixedDoublyStochastic R πR D') {K : ℕ}
    (hdegA : ∀ w ∈ unrevealedSet R, unrevealedDeg A (unrevealedSet R) w ≤ K)
    (hdegB : ∀ v ∈ unrevealedTarget R πR, unrevealedDeg B (unrevealedTarget R πR) v ≤ K) :
    |lpUnrevealedBlockObj A B R πR D - lpUnrevealedBlockObj A B R πR D'| ≤
      2 * (K : ℝ) * ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedTarget R πR, |D u v - D' u v| := by
  have hRT : ∀ r ∈ R, ∀ v ∈ unrevealedTarget R πR, D r v = D' r v := fun _ hr _ hv ↦ by
    rw [isSeedFixed_zero_rt hD hr hv, isSeedFixed_zero_rt hD' hr hv]
  have hUR : ∀ u ∈ unrevealedSet R, ∀ w ∈ revealedTarget R πR, D u w = D' u w :=
    fun _ hu _ hw ↦ by rw [isSeedFixed_zero_ur hD hu hw, isSeedFixed_zero_ur hD' hu hw]
  refine (lpUnrevealedBlockObj_sub_le_weighted A B R πR hRT hUR).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right ?_
    (abs_nonneg _)
  have hA : (unrevealedDeg A (unrevealedSet R) u : ℝ) ≤ K := Nat.cast_le.mpr (hdegA u hu)
  have hB : (unrevealedDeg B (unrevealedTarget R πR) v : ℝ) ≤ K := Nat.cast_le.mpr (hdegB v hv)
  linarith

/-- Simultaneous multi-row Lipschitz bound comparing `lpUnrevealedBlockObj` at any seed-fixed
doubly stochastic matrix `D` against the ground-truth permutation matrix
`Equiv.Perm.permMatrix ℝ π`. -/
theorem lpUnrevealedBlockObj_sub_permMatrix_le (A B : SimpleGraph V) {R : Finset V}
    {πR : V → V} {π : Equiv.Perm V} (hπR : ∀ r ∈ R, πR r = π r) {D : Matrix V V ℝ}
    (hD : IsSeedFixedDoublyStochastic R πR D) {K : ℕ}
    (hdegA : ∀ w ∈ unrevealedSet R, unrevealedDeg A (unrevealedSet R) w ≤ K)
    (hdegB : ∀ v ∈ unrevealedTarget R πR, unrevealedDeg B (unrevealedTarget R πR) v ≤ K) :
    |lpUnrevealedBlockObj A B R πR D -
        lpUnrevealedBlockObj A B R πR (Equiv.Perm.permMatrix ℝ π)| ≤
      2 * (K : ℝ) * ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedTarget R πR,
        |D u v - Equiv.Perm.permMatrix ℝ π u v| :=
  lpUnrevealedBlockObj_sub_le A B hD
    (permMatrix_isSeedFixedDoublyStochastic fun r hr ↦ (hπR r hr).symm) hdegA hdegB

private lemma row_score_diff_ge_of_scoreGap (A B : SimpleGraph V) {R : Finset V} {πR : V → V}
    {π : Equiv.Perm V} (hπR : ∀ r ∈ R, πR r = π r) {D : Matrix V V ℝ}
    (hD : IsSeedFixedDoublyStochastic R πR D) {x : V} (hx : x ∈ unrevealedSet R) {gap : ℝ}
    (hscore : ∀ d, IsOffTargetProbVec R π x d →
      ∑ v, d v * (overlapScore A B R π x v : ℝ) ≤
        (overlapScore A B R π x (π x) : ℝ) - gap) :
    (gap / 2) * (∑ v ∈ unrevealedTarget R πR, |D x v - Equiv.Perm.permMatrix ℝ π x v|) ≤
      ∑ v ∈ unrevealedTarget R πR,
        (Equiv.Perm.permMatrix ℝ π x v - D x v) * (overlapScore A B R πR x v : ℝ) := by
  let T := unrevealedTarget R πR; let Dstar := Equiv.Perm.permMatrix ℝ π
  have hT_eq : T = unrevealedTarget R π := unrevealedTarget_congr hπR
  have hπx_mem : π x ∈ T := (hT_eq ▸ mem_unrevealedTarget R π (π x)).mpr fun r hr heq ↦
    (mem_unrevealedSet R x).mp hx (π.injective heq ▸ hr)
  have hnn : ∀ v, 0 ≤ D x v := fun v ↦ nonneg_of_mem_doublyStochastic hD.1
  set ε : ℝ := 1 - D x (π x)
  have hε_nn : 0 ≤ ε := sub_nonneg.mpr (le_one_of_mem_doublyStochastic hD.1)
  have herase_sum : ∑ v ∈ T.erase (π x), D x v = ε := by
    have hsplit := Finset.add_sum_erase T (fun v ↦ D x v) hπx_mem
    rw [isSeedFixed_sum_row_target hD hx] at hsplit; linarith
  have hDstar_diag : Dstar x (π x) = 1 := by dsimp only [Dstar]; rw [permMatrix_apply]; simp
  have hDstar_off : ∀ v ∈ T.erase (π x), Dstar x v = 0 := fun v hv ↦ by
    dsimp only [Dstar]; rw [permMatrix_apply]; simp [(Finset.mem_erase.mp hv).1]
  have hl1_eq : (∑ v ∈ T, |D x v - Dstar x v|) = 2 * ε := by
    rw [← Finset.add_sum_erase T _ hπx_mem, hDstar_diag, abs_sub_comm, abs_of_nonneg hε_nn,
      Finset.sum_congr rfl fun v hv ↦ by rw [hDstar_off v hv, sub_zero, abs_of_nonneg (hnn v)],
      herase_sum]; ring
  have hsc_eq : (∑ v ∈ T, (Dstar x v - D x v) * (overlapScore A B R πR x v : ℝ)) =
      ε * (overlapScore A B R π x (π x) : ℝ) -
        ∑ v ∈ T.erase (π x), D x v * (overlapScore A B R π x v : ℝ) := by
    have hrest : (∑ v ∈ T.erase (π x), (Dstar x v - D x v) * (overlapScore A B R πR x v : ℝ)) =
        -(∑ v ∈ T.erase (π x), D x v * (overlapScore A B R π x v : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ by
        rw [hDstar_off v hv, overlapScore_congr A B hπR]; ring
    rw [← Finset.add_sum_erase T _ hπx_mem, hDstar_diag, overlapScore_congr A B hπR, hrest]; ring
  change (gap / 2) * (∑ v ∈ T, |D x v - Dstar x v|) ≤
    ∑ v ∈ T, (Dstar x v - D x v) * (overlapScore A B R πR x v : ℝ)
  rw [hl1_eq, hsc_eq]
  rcases hε_nn.eq_or_lt with hε0 | hε_pos
  · have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hnn v).mp
      (herase_sum.trans hε0.symm)
    rw [← hε0, Finset.sum_eq_zero fun v hv ↦ by rw [hall0 v hv, zero_mul]]; simp
  · let d : V → ℝ := fun v ↦ if v ∈ T.erase (π x) then D x v / ε else 0
    have hd : IsOffTargetProbVec R π x d := by
      rw [isOffTargetProbVec_iff]
      refine ⟨fun v ↦ ?_, ?_, by simp [d], fun v hv ↦ ite_eq_right_iff.mpr fun hm ↦
        absurd hm fun h ↦ hv (hT_eq ▸ Finset.mem_of_mem_erase h)⟩
      · dsimp only [d]; split_ifs
        · exact div_nonneg (hnn v) hε_pos.le
        · exact le_rfl
      · have hs : (∑ v : V, d v) = ∑ v ∈ T.erase (π x), D x v / ε := by
          dsimp only [d]; rw [← Finset.sum_filter]; congr 1; ext v; simp
        rw [hs, ← Finset.sum_div, herase_sum, div_self hε_pos.ne']
    have hgap_d := hscore d hd
    have hd_sum : (∑ v : V, d v * (overlapScore A B R π x v : ℝ)) =
        (∑ v ∈ T.erase (π x), D x v * (overlapScore A B R π x v : ℝ)) / ε := by
      have h1 : (∑ v : V, d v * (overlapScore A B R π x v : ℝ)) =
          ∑ v : V, if v ∈ T.erase (π x) then
            (D x v * (overlapScore A B R π x v : ℝ)) / ε else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by dsimp only [d]; split_ifs <;> ring
      rw [h1, ← Finset.sum_filter, ← Finset.sum_div]; congr 2; ext v; simp
    rw [hd_sum, div_le_iff₀ hε_pos] at hgap_d; linarith

private lemma eq_perm_of_isLPMatchingOutput {A B : SimpleGraph V} {R : Finset V} {πR : V → V}
    {π : Equiv.Perm V} (hπR : ∀ r ∈ R, πR r = π r)
    (huniq : ∀ D : Matrix V V ℝ, IsLPMatchingMinimizer A B R πR D →
      ∀ x ∈ unrevealedSet R, ∀ v ∈ unrevealedTarget R πR,
        D x v = Equiv.Perm.permMatrix ℝ π x v)
    {πhat : V → V} (hout : IsLPMatchingOutput R A B πR πhat) : πhat = π := by
  rcases hout with ⟨D, πU, hmin, rfl, hmatch⟩
  have hD_eq := huniq D hmin
  let πU_true : unrevealedSet R ≃ unrevealedTarget R πR :=
    { toFun := fun u ↦ ⟨π u.1, (mem_unrevealedTarget R πR _).mpr fun r hr heq ↦
        (mem_unrevealedSet R u.1).mp u.2 (π.injective ((hπR r hr).symm.trans heq) ▸ hr)⟩
      invFun := fun v ↦ ⟨π.symm v.1, (mem_unrevealedSet R _).mpr fun hr ↦
        (mem_unrevealedTarget R πR v.1).mp v.2 (π.symm v.1) hr
          ((hπR _ hr).trans (π.apply_symm_apply v.1))⟩
      left_inv := fun u ↦ Subtype.ext (π.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (π.apply_symm_apply v.1) }
  have hweight := hmatch.2 πU_true (fun _ ↦ trivial)
  simp only [BipartiteAssignment.matchingWeight_def, Finset.sum_neg_distrib, neg_le_neg_iff]
    at hweight
  have htrue_sum : (∑ u : unrevealedSet R, D u.1 (πU_true u).1) = ∑ _u : unrevealedSet R, 1 :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [hD_eq u.1 u.2 (πU_true u).1 (πU_true u).2, permMatrix_apply]; simp [πU_true]
  have hpiU_le : ∀ u : unrevealedSet R, D u.1 (πU u).1 ≤ 1 := fun u ↦ by
    rw [hD_eq u.1 u.2 (πU u).1 (πU u).2, permMatrix_apply]; split_ifs <;> norm_num
  have hpiU_eq : ∀ u : unrevealedSet R, (πU u).1 = π u.1 := fun u₀ ↦ by
    by_contra hne
    have hlt_u₀ : D u₀.1 (πU u₀).1 < 1 := by
      rw [hD_eq u₀.1 u₀.2 (πU u₀).1 (πU u₀).2, permMatrix_apply]; simp [hne]
    have hsum_lt := Finset.sum_lt_sum (fun u _ ↦ hpiU_le u) ⟨u₀, Finset.mem_univ u₀, hlt_u₀⟩
    linarith
  ext u; by_cases hu : u ∈ R
  · rw [combineMatchings_of_mem πU hu, hπR u hu]
  · rw [combineMatchings_of_notMem πU hu, hpiU_eq ⟨u, (mem_unrevealedSet R u).mpr hu⟩]

end LPRecoveryDet

section LPRecoveryAsymp

private lemma probReal_inter_ge {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {S₁ S₂ : Set Ω} {e₁ e₂ : ℝ}
    (h₁ : 1 - e₁ ≤ P.real S₁) (h₂ : 1 - e₂ ≤ P.real S₂) : 1 - (e₁ + e₂) ≤ P.real (S₁ ∩ S₂) := by
  have hc₁ : P.real S₁ᶜ ≤ e₁ := by rw [measureReal_compl (.of_discrete), probReal_univ]; linarith
  have hc₂ : P.real S₂ᶜ ≤ e₂ := by rw [measureReal_compl (.of_discrete), probReal_univ]; linarith
  have hc := (Set.compl_inter S₁ S₂ ▸ measureReal_union_le S₁ᶜ S₂ᶜ (μ := P)).trans
    (add_le_add hc₁ hc₂)
  rw [measureReal_compl (.of_discrete), probReal_univ] at hc; linarith

/-- Exact recovery for any valid bistochastic LP + Hungarian projection output: for an admissible
SCSBM sequence above the threshold `((a + b) / 2) * s^2 > 1 - α`, there exists `err : ℕ → ℝ`
tending to `0` such that with probability at least `1 - err m`, every output satisfying
`IsLPMatchingOutput` equals the ground-truth permutation `π`. -/
theorem isLPMatchingOutput_exactRecovery {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s : unitInterval) (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m : ℕ, ∀ (π : Equiv.Perm (Fin (2 * m + 2)))
        (πR : Fin (2 * m + 2) → Fin (2 * m + 2)),
        let n := 2 * m + 2
        (∀ r ∈ Rseq n, πR r = π r) →
        1 - err m ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | ∀ πhat : Fin n → Fin n,
              IsLPMatchingOutput (Rseq n) (graphA ω) (graphB π ω) πR πhat → πhat = π} := by
  have hs_pos : 0 < (s : ℝ) := by
    have hpos : 0 < ((a + b) / 2) * (s : ℝ) ^ 2 := lt_trans (sub_pos.mpr hadm.alpha_mem.2) hgap
    exact lt_of_le_of_ne (unitInterval.nonneg s)
      (fun h0 : (0 : ℝ) = s ↦ by rw [← h0] at hpos; norm_num at hpos)
  obtain ⟨c₀, hc₀, err₁, herr₁, hscore_whp⟩ := scoreGapLP_all hadm ha hb hs_pos hgap
  obtain ⟨K, _, err₂, herr₂, hdeg_whp⟩ := unrevealedDegrees_bounded_whp hadm ha hb s
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (((Real.tendsto_log_atTop.comp tendsto_atTop_two_mul_add_two).const_mul_atTop
      hc₀).eventually_gt_atTop (K : ℝ))
  let err : ℕ → ℝ := fun m ↦ if m < M₀ then 1 else err₁ m + err₂ m
  have herr_tend : Tendsto err atTop (nhds 0) :=
    (by simpa using herr₁.add herr₂ : Tendsto (fun m ↦ err₁ m + err₂ m) atTop (nhds 0)).congr'
      (eventually_atTop.mpr ⟨M₀, fun m hm ↦ by simp [err, Nat.not_lt.mpr hm]⟩)
  refine ⟨err, herr_tend, fun m π πR hπR ↦ ?_⟩
  by_cases hm : m < M₀
  · simp only [err, hm, ↓reduceIte, sub_self]; exact measureReal_nonneg
  · simp only [err, hm, ↓reduceIte]
    let n := 2 * m + 2
    have hK_lt : (K : ℝ) < c₀ * Real.log (n : ℝ) := by
      simpa [n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hM₀ m (Nat.not_lt.mp hm)
    refine (probReal_inter_ge (scbmModelMeasure a b s (labSeq n))
      (hscore_whp m π) (hdeg_whp m π)).trans (measureReal_mono fun ω ⟨hω₁, hω₂⟩ πhat hout ↦ ?_)
    refine eq_perm_of_isLPMatchingOutput hπR (fun D hmin x hx v hv ↦ ?_) hout
    rcases hmin with ⟨hD, hopt⟩; rcases hω₂ with ⟨hdegA, hdegB⟩
    let R := Rseq n; let U := unrevealedSet R; let T := unrevealedTarget R πR
    let A := graphA ω; let B := graphB π ω; let Dstar := Equiv.Perm.permMatrix ℝ π
    have hDstar := permMatrix_isSeedFixedDoublyStochastic (R := R) fun r hr ↦ (hπR r hr).symm
    have hle_obj : lpMatchingObj A B D - lpMatchingObj A B Dstar ≤ 0 :=
      sub_nonpos.mpr (hopt Dstar hDstar)
    have hdecomp_diff : lpMatchingObj A B D - lpMatchingObj A B Dstar =
        4 * (∑ u ∈ U, ∑ w ∈ T, (Dstar u w - D u w) * (overlapScore A B R πR u w : ℝ)) +
          (lpUnrevealedBlockObj A B R πR D - lpUnrevealedBlockObj A B R πR Dstar) := by
      rw [lpMatchingObj_eq_decomp A B hD, lpMatchingObj_eq_decomp A B hDstar]
      have hsub : (∑ u ∈ U, ∑ w ∈ T, Dstar u w * (overlapScore A B R πR u w : ℝ)) -
          ∑ u ∈ U, ∑ w ∈ T, D u w * (overlapScore A B R πR u w : ℝ) =
          ∑ u ∈ U, ∑ w ∈ T, (Dstar u w - D u w) * (overlapScore A B R πR u w : ℝ) := by
        simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
      linarith
    let L1 := ∑ u ∈ U, ∑ w ∈ T, |D u w - Dstar u w|
    have hscore_sum : ((c₀ * Real.log n) / 2) * L1 ≤
        ∑ u ∈ U, ∑ w ∈ T, (Dstar u w - D u w) * (overlapScore A B R πR u w : ℝ) := by
      dsimp only [L1]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u hu ↦ row_score_diff_ge_of_scoreGap A B hπR hD hu (hω₁ u hu)
    have hT_eq : T = unrevealedTarget R π := unrevealedTarget_congr hπR
    have hphi_lower : -(2 * (K : ℝ) * L1) ≤
        lpUnrevealedBlockObj A B R πR D - lpUnrevealedBlockObj A B R πR Dstar :=
      neg_le_of_abs_le (lpUnrevealedBlockObj_sub_permMatrix_le A B hπR hD
        (fun w hw ↦ by classical simpa [A, unrevealedDeg_eq_card_filter] using hdegA w hw)
        (fun w hw ↦ by
          classical
          change (T.filter fun u ↦ B.Adj w u).card ≤ K
          rw [hT_eq]; exact hdegB w (hT_eq ▸ hw)))
    have hL1_nn : 0 ≤ L1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hL1_zero : L1 = 0 := by
      by_contra hne
      have := mul_pos (by linarith : 0 < 2 * (c₀ * Real.log n - K))
        (lt_of_le_of_ne hL1_nn (Ne.symm hne))
      linarith
    have hrow_zero := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun w _ ↦ abs_nonneg (D u w - Dstar u w)).mp hL1_zero x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      abs_nonneg (D x w - Dstar x w)).mp hrow_zero v hv))

/-- Exact recovery for the concrete bistochastic LP + Hungarian estimator `lpMatchingEstimator`:
for an admissible SCSBM sequence above the threshold `((a + b) / 2) * s^2 > 1 - α`, there exists
`err : ℕ → ℝ` tending to `0` such that with probability at least `1 - err m`,
`lpMatchingEstimator` recovers the ground-truth permutation `π`. -/
theorem lpMatching_exactRecovery {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s : unitInterval) (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m : ℕ, ∀ (π : Equiv.Perm (Fin (2 * m + 2)))
        (πR : Fin (2 * m + 2) → Fin (2 * m + 2)) (σR : Fin (2 * m + 2) → Bool),
        let n := 2 * m + 2
        (∀ r ∈ Rseq n, πR r = π r) →
        1 - err m ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | lpMatchingEstimator (Rseq n) (graphA ω) (graphB π ω) πR σR = π} := by
  obtain ⟨err, herr, hrec⟩ := isLPMatchingOutput_exactRecovery hadm ha hb s hgap
  refine ⟨err, herr, fun m π πR σR hπR ↦ ?_⟩
  have hinj : Set.InjOn πR (Rseq (2 * m + 2)) := fun r₁ hr₁ r₂ hr₂ heq ↦
    π.injective ((hπR r₁ hr₁).symm.trans (heq.trans (hπR r₂ hr₂)))
  exact (hrec m π πR hπR).trans (measureReal_mono fun ω hω ↦
    hω _ (isLPMatchingOutput_lpMatchingEstimator (graphA ω) (graphB π ω) hinj σR))

end LPRecoveryAsymp

end Papers.arxiv_2602_06832
