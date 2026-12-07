module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tati V D N Eswar and Jithin Ravi, "Heterogeneous Demand-Private Coded Caching: Exact
Characterization for Two Users and Two Files", arXiv:2610.13914 (v1),
https://arxiv.org/abs/2610.13914. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# Polyhedral Structure of the Two-User Two-File Demand-Private Capacity Region

Formalizes the eight linear rate-memory lower bounds `(DP1)`–`(DP8)`, the fourteen corner vertices
$V_1, \dots, V_9'$ of the demand-private memory–rate polytope for $F_0 \ge F_1 \ge 0$, the eight
polygonal regions $\mathcal{R}_1, \dots, \mathcal{R}_8$ partitioning $[0, F_0 + F_1]^2$, their
explicit convex-hull decompositions in terms of facet vertices, and the non-monotonic cache
saturation threshold $M_1^{\mathrm{sat}}(M_0)$.

## Main declarations

- `Papers.arxiv_2610_13914.dpBound`,
  `Papers.arxiv_2610_13914.SatisfiesDPBounds`,
  `Papers.arxiv_2610_13914.dpMinRate`: the eight linear rate lower bounds
  `(DP1)`–`(DP8)` and their pointwise maximum.
- `Papers.arxiv_2610_13914.dpVertex`: the fourteen corner vertices $V_1, \dots, V_9'$
  of the demand-private rate-memory region for $F_0 \ge F_1$.
- `Papers.arxiv_2610_13914.dpRegion`: the eight active-facet regions
  $\mathcal{R}_1, \dots, \mathcal{R}_8$ in $[0, F_0 + F_1]^2$.
- `Papers.arxiv_2610_13914.dpRegion_eq_table_zero`, ...,
  `Papers.arxiv_2610_13914.dpRegion_eq_table_seven`: equivalence of $\mathcal{R}_i$
  with the explicit linear inequalities of Table III.
- `Papers.arxiv_2610_13914.iUnion_dpRegion_eq_square`,
  `Papers.arxiv_2610_13914.disjoint_interior_dpRegion`: complete coverage of
  $[0, F_0 + F_1]^2$ and pairwise disjointness of interiors.
- `Papers.arxiv_2610_13914.exists_convex_comb_dpVertex`: explicit convex-combination
  representation of every boundary point $(M_0, M_1, \mathrm{dpMinRate}(F_0, F_1, M_0, M_1))$ in
  $[0, F_0 + F_1]^2$ in terms of the fourteen corner vertices.
- `Papers.arxiv_2610_13914.satThreshold`,
  `Papers.arxiv_2610_13914.dpMinRate_eq_satThreshold_of_ge`: piecewise-linear cache
  saturation threshold and invariance of the optimal rate for $M_1 \ge M_1^{\mathrm{sat}}(M_0)$.

## Source correspondence

In `results.tex`, `plots.tex`, `discussion.tex`, and `apdx2.tex`:
- Equations `(DP1)`–`(DP8)` (`results.tex`, Section III-B):
  `dpBound`, `SatisfiesDPBounds`, `dpMinRate`.
- Table II (`results.tex`): `dpVertex`, `dpVertex_mem_square`,
  `dpMinRate_dpVertex`.
- Active-facet regions $\mathcal{R}_1, \dots, \mathcal{R}_8$ (`results.tex`, Section IV-A) and
  Table III (`plots.tex`): `dpRegion`, `dpRegion_eq_table_zero` through `dpRegion_eq_table_seven`.
- Claim 1 (`results.tex`, proved in `apdx2.tex`): `iUnion_dpRegion_eq_square`,
  `disjoint_interior_dpRegion`.
- Convex-hull memory-sharing synthesis (`results.tex`, Section IV-A): `exists_convex_comb_dpVertex`.
- Section V (`discussion.tex`): `satThreshold`, `dpMinRate_eq_satThreshold_of_ge`,
  `satThreshold_le_peak`, `max_nonPrivate_le_dpMinRate`, `dpMinRate_eq_nonPrivate_of_mem_upper`.

## Formalization Notes

None for the polyhedral geometry once the standing parameter domain $0 \le F_1 \le F_0$ (stated as
$F_0 \ge F_1 > 0$ in `apdx2.tex` line 741) is made explicit.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_13914

open Set

section BoundsAndVertices

/-- The eight affine lower-bound functions $f_1, \dots, f_8$ appearing on the right-hand sides
of `(DP1)`–`(DP8)`. -/
@[expose] def dpBound (F₀ F₁ M₀ M₁ : ℝ) : Fin 8 → ℝ
  | 0 => F₀ + F₁ - 2 * M₀
  | 1 => F₀ + F₁ - 2 * M₁
  | 2 => (3 * F₀ + 2 * F₁ - 2 * M₀ - M₁) / 3
  | 3 => (3 * F₀ + 2 * F₁ - M₀ - 2 * M₁) / 3
  | 4 => F₀ + F₁ / 2 - M₀
  | 5 => F₀ + F₁ / 2 - M₁
  | 6 => (F₀ + F₁ - M₀) / 2
  | 7 => (F₀ + F₁ - M₁) / 2

/-- Definitional unfolding of `dpBound`. -/
lemma dpBound_def (F₀ F₁ M₀ M₁ : ℝ) (i : Fin 8) :
    dpBound F₀ F₁ M₀ M₁ i = match i with
      | 0 => F₀ + F₁ - 2 * M₀
      | 1 => F₀ + F₁ - 2 * M₁
      | 2 => (3 * F₀ + 2 * F₁ - 2 * M₀ - M₁) / 3
      | 3 => (3 * F₀ + 2 * F₁ - M₀ - 2 * M₁) / 3
      | 4 => F₀ + F₁ / 2 - M₀
      | 5 => F₀ + F₁ / 2 - M₁
      | 6 => (F₀ + F₁ - M₀) / 2
      | 7 => (F₀ + F₁ - M₁) / 2 := by
  fin_cases i <;> dsimp only <;> rfl

@[simp, grind =] lemma dpBound_zero (F₀ F₁ M₀ M₁ : ℝ) :
    dpBound F₀ F₁ M₀ M₁ 0 = F₀ + F₁ - 2 * M₀ := rfl

@[simp, grind =] lemma dpBound_one (F₀ F₁ M₀ M₁ : ℝ) :
    dpBound F₀ F₁ M₀ M₁ 1 = F₀ + F₁ - 2 * M₁ := rfl

@[simp, grind =] lemma dpBound_two (F₀ F₁ M₀ M₁ : ℝ) :
    dpBound F₀ F₁ M₀ M₁ 2 = (3 * F₀ + 2 * F₁ - 2 * M₀ - M₁) / 3 := rfl

@[simp, grind =] lemma dpBound_three (F₀ F₁ M₀ M₁ : ℝ) :
    dpBound F₀ F₁ M₀ M₁ 3 = (3 * F₀ + 2 * F₁ - M₀ - 2 * M₁) / 3 := rfl

@[simp, grind =] lemma dpBound_four (F₀ F₁ M₀ M₁ : ℝ) :
    dpBound F₀ F₁ M₀ M₁ 4 = F₀ + F₁ / 2 - M₀ := rfl

@[simp, grind =] lemma dpBound_five (F₀ F₁ M₀ M₁ : ℝ) :
    dpBound F₀ F₁ M₀ M₁ 5 = F₀ + F₁ / 2 - M₁ := rfl

@[simp, grind =] lemma dpBound_six (F₀ F₁ M₀ M₁ : ℝ) :
    dpBound F₀ F₁ M₀ M₁ 6 = (F₀ + F₁ - M₀) / 2 := rfl

@[simp, grind =] lemma dpBound_seven (F₀ F₁ M₀ M₁ : ℝ) :
    dpBound F₀ F₁ M₀ M₁ 7 = (F₀ + F₁ - M₁) / 2 := rfl

/-- Predicate stating that `(M₀, M₁, R)` satisfies all eight linear inequalities `(DP1)`–`(DP8)`. -/
@[expose] def SatisfiesDPBounds (F₀ F₁ M₀ M₁ R : ℝ) : Prop :=
  ∀ i : Fin 8, dpBound F₀ F₁ M₀ M₁ i ≤ R

/-- Definitional unfolding of `SatisfiesDPBounds`. -/
lemma satisfiesDPBounds_def (F₀ F₁ M₀ M₁ R : ℝ) :
    SatisfiesDPBounds F₀ F₁ M₀ M₁ R = ∀ i : Fin 8, dpBound F₀ F₁ M₀ M₁ i ≤ R := rfl

/-- Pointwise maximum $\max_{i \in \{1,\dots,8\}} f_i(M_0, M_1)$ of the eight rate bounds. -/
@[expose] def dpMinRate (F₀ F₁ M₀ M₁ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => dpBound F₀ F₁ M₀ M₁ i)

/-- Definitional unfolding of `dpMinRate`. -/
lemma dpMinRate_def (F₀ F₁ M₀ M₁ : ℝ) :
    dpMinRate F₀ F₁ M₀ M₁ =
      Finset.univ.sup' Finset.univ_nonempty (fun i => dpBound F₀ F₁ M₀ M₁ i) := rfl

/-- `SatisfiesDPBounds F₀ F₁ M₀ M₁ R` holds if and only if `dpMinRate F₀ F₁ M₀ M₁ ≤ R`. -/
@[simp, grind =] theorem satisfiesDPBounds_iff_dpMinRate_le (F₀ F₁ M₀ M₁ R : ℝ) :
    SatisfiesDPBounds F₀ F₁ M₀ M₁ R ↔ dpMinRate F₀ F₁ M₀ M₁ ≤ R := by
  simp [SatisfiesDPBounds, dpMinRate]

/-- Every individual bound `dpBound F₀ F₁ M₀ M₁ i` is at most `dpMinRate F₀ F₁ M₀ M₁`. -/
theorem dpBound_le_dpMinRate (F₀ F₁ M₀ M₁ : ℝ) (i : Fin 8) :
    dpBound F₀ F₁ M₀ M₁ i ≤ dpMinRate F₀ F₁ M₀ M₁ :=
  Finset.le_sup' (fun j => dpBound F₀ F₁ M₀ M₁ j) (Finset.mem_univ i)

/-- Index involution on `Fin 8` pairing `(DP1)↔(DP2)`, `(DP3)↔(DP4)`, `(DP5)↔(DP6)`, and
`(DP7)↔(DP8)` under user exchange `M₀ ↔ M₁`. -/
@[expose] def swapBoundIdx : Fin 8 ≃ Fin 8 where
  toFun
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
    | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6
  invFun
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
    | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Exchanging `M₀` and `M₁` permutes `dpBound` via `swapBoundIdx`. -/
theorem dpBound_swap (F₀ F₁ M₀ M₁ : ℝ) (i : Fin 8) :
    dpBound F₀ F₁ M₁ M₀ i = dpBound F₀ F₁ M₀ M₁ (swapBoundIdx i) := by
  fin_cases i <;> simp [swapBoundIdx, dpBound] <;> ring

/-- `dpMinRate` is symmetric in `M₀` and `M₁`. -/
theorem dpMinRate_swap (F₀ F₁ M₀ M₁ : ℝ) :
    dpMinRate F₀ F₁ M₁ M₀ = dpMinRate F₀ F₁ M₀ M₁ := by
  refine le_antisymm ?_ ?_
  · rw [← satisfiesDPBounds_iff_dpMinRate_le]
    intro i; rw [dpBound_swap]; exact dpBound_le_dpMinRate _ _ _ _ _
  · rw [← satisfiesDPBounds_iff_dpMinRate_le]
    intro i; rw [dpBound_swap]; exact dpBound_le_dpMinRate _ _ _ _ _

/-- Fourteen corner vertices $(M_0, M_1, R)$ of the lower boundary of the two-user, two-file
demand-private rate-memory polytope for $F_0 \ge F_1 \ge 0$: indices `0..8` are the symmetric and
upper-triangle vertices $V_1, \dots, V_9$, and indices `9..13` are their user-swapped
counterparts $V_3', V_4', V_7', V_8', V_9'$. -/
@[expose] def dpVertex (F₀ F₁ : ℝ) : Fin 14 → ℝ × ℝ × ℝ
  | 0 => (0, 0, F₀ + F₁)
  | 1 => (F₁ / 3, F₁ / 3, F₀ + F₁ / 3)
  | 2 => (F₁ / 2, F₁, F₀)
  | 3 => (F₀, F₀ + F₁ / 2, F₁ / 2)
  | 4 => (F₀ + F₁ / 3, F₀ + F₁ / 3, F₁ / 3)
  | 5 => (F₀ + F₁, F₀ + F₁, 0)
  | 6 => (0, F₀ + F₁, F₀ + F₁)
  | 7 => (F₁ / 2, F₀ + F₁, F₀)
  | 8 => (F₀, F₀ + F₁, F₁ / 2)
  | 9 => (F₁, F₁ / 2, F₀)
  | 10 => (F₀ + F₁ / 2, F₀, F₁ / 2)
  | 11 => (F₀ + F₁, 0, F₀ + F₁)
  | 12 => (F₀ + F₁, F₁ / 2, F₀)
  | 13 => (F₀ + F₁, F₀, F₁ / 2)

/-- Definitional unfolding of `dpVertex`. -/
lemma dpVertex_def (F₀ F₁ : ℝ) (v : Fin 14) :
    dpVertex F₀ F₁ v = match v with
      | 0 => (0, 0, F₀ + F₁)
      | 1 => (F₁ / 3, F₁ / 3, F₀ + F₁ / 3)
      | 2 => (F₁ / 2, F₁, F₀)
      | 3 => (F₀, F₀ + F₁ / 2, F₁ / 2)
      | 4 => (F₀ + F₁ / 3, F₀ + F₁ / 3, F₁ / 3)
      | 5 => (F₀ + F₁, F₀ + F₁, 0)
      | 6 => (0, F₀ + F₁, F₀ + F₁)
      | 7 => (F₁ / 2, F₀ + F₁, F₀)
      | 8 => (F₀, F₀ + F₁, F₁ / 2)
      | 9 => (F₁, F₁ / 2, F₀)
      | 10 => (F₀ + F₁ / 2, F₀, F₁ / 2)
      | 11 => (F₀ + F₁, 0, F₀ + F₁)
      | 12 => (F₀ + F₁, F₁ / 2, F₀)
      | 13 => (F₀ + F₁, F₀, F₁ / 2) := by
  fin_cases v <;> dsimp only <;> rfl

/-- When $0 \le F_1 \le F_0$, every corner vertex `dpVertex F₀ F₁ v` projects into
$[0, F_0 + F_1]^2$. -/
theorem dpVertex_mem_square {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) (v : Fin 14) :
    (dpVertex F₀ F₁ v).1 ∈ Icc 0 (F₀ + F₁) ∧ (dpVertex F₀ F₁ v).2.1 ∈ Icc 0 (F₀ + F₁) := by
  fin_cases v <;> dsimp [dpVertex] <;> constructor <;> constructor <;> linarith

/-- When $0 \le F_1 \le F_0$, every corner vertex `dpVertex F₀ F₁ v` lies on the lower boundary
$R = \mathrm{dpMinRate}(F_0, F_1, M_0, M_1)$. -/
theorem dpMinRate_dpVertex {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) (v : Fin 14) :
    dpMinRate F₀ F₁ (dpVertex F₀ F₁ v).1 (dpVertex F₀ F₁ v).2.1 = (dpVertex F₀ F₁ v).2.2 := by
  fin_cases v <;> dsimp [dpVertex]
  · refine le_antisymm ?_
      (le_trans (by simp only [dpBound_zero]; linarith) (dpBound_le_dpMinRate F₀ F₁ 0 0 0))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · refine le_antisymm ?_
      (le_trans (by simp only [dpBound_zero]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 0))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · refine le_antisymm ?_
      (le_trans (by simp only [dpBound_zero]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 0))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · refine le_antisymm ?_
      (le_trans (by simp only [dpBound_four]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 4))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · refine le_antisymm ?_
      (le_trans (by simp only [dpBound_two]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 2))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · refine le_antisymm ?_
      (le_trans (by simp only [dpBound_six]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 6))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · refine le_antisymm ?_
      (le_trans (by simp only [dpBound_zero]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 0))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · refine le_antisymm ?_
      (le_trans (by simp only [dpBound_zero]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 0))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · refine le_antisymm ?_
      (le_trans (by simp only [dpBound_four]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 4))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · rw [dpMinRate_swap]
    refine le_antisymm ?_
      (le_trans (by simp only [dpBound_zero]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 0))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · rw [dpMinRate_swap]
    refine le_antisymm ?_
      (le_trans (by simp only [dpBound_four]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 4))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · rw [dpMinRate_swap]
    refine le_antisymm ?_
      (le_trans (by simp only [dpBound_zero]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 0))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · rw [dpMinRate_swap]
    refine le_antisymm ?_
      (le_trans (by simp only [dpBound_zero]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 0))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith
  · rw [dpMinRate_swap]
    refine le_antisymm ?_
      (le_trans (by simp only [dpBound_four]; linarith) (dpBound_le_dpMinRate F₀ F₁ _ _ 4))
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i; fin_cases i <;> simp <;> linarith

end BoundsAndVertices

section RegionsAndPartition

/-- The $i$-th active-facet region $\mathcal{R}_i \subseteq [0, F_0 + F_1]^2$ where the
$i$-th affine lower bound `dpBound F₀ F₁ p.1 p.2 i` attains the pointwise maximum `dpMinRate`. -/
@[expose] def dpRegion (F₀ F₁ : ℝ) (i : Fin 8) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 (F₀ + F₁) ∧ p.2 ∈ Icc 0 (F₀ + F₁) ∧
    ∀ j : Fin 8, dpBound F₀ F₁ p.1 p.2 j ≤ dpBound F₀ F₁ p.1 p.2 i}

/-- Definitional unfolding of `dpRegion`. -/
lemma dpRegion_def (F₀ F₁ : ℝ) (i : Fin 8) :
    dpRegion F₀ F₁ i = {p | p.1 ∈ Icc 0 (F₀ + F₁) ∧ p.2 ∈ Icc 0 (F₀ + F₁) ∧
      ∀ j : Fin 8, dpBound F₀ F₁ p.1 p.2 j ≤ dpBound F₀ F₁ p.1 p.2 i} := rfl

/-- Membership characterization of `dpRegion`. -/
@[simp, grind =] lemma mem_dpRegion_iff (F₀ F₁ : ℝ) (i : Fin 8) (p : ℝ × ℝ) :
    p ∈ dpRegion F₀ F₁ i ↔ p.1 ∈ Icc 0 (F₀ + F₁) ∧ p.2 ∈ Icc 0 (F₀ + F₁) ∧
      ∀ j : Fin 8, dpBound F₀ F₁ p.1 p.2 j ≤ dpBound F₀ F₁ p.1 p.2 i := Iff.rfl

/-- On `dpRegion F₀ F₁ i`, `dpMinRate` coincides with `dpBound F₀ F₁ p.1 p.2 i`. -/
theorem dpMinRate_eq_of_mem_dpRegion {F₀ F₁ : ℝ} {i : Fin 8} {p : ℝ × ℝ}
    (hp : p ∈ dpRegion F₀ F₁ i) :
    dpMinRate F₀ F₁ p.1 p.2 = dpBound F₀ F₁ p.1 p.2 i :=
  le_antisymm ((satisfiesDPBounds_iff_dpMinRate_le _ _ _ _ _).1 hp.2.2)
    (dpBound_le_dpMinRate _ _ _ _ i)

/-- Reflection symmetry
$(M_0, M_1) \in \mathcal{R}_i \iff (M_1, M_0) \in \mathcal{R}_{\sigma(i)}$. -/
theorem swap_mem_dpRegion_iff (F₀ F₁ M₀ M₁ : ℝ) (i : Fin 8) :
    (M₁, M₀) ∈ dpRegion F₀ F₁ i ↔ (M₀, M₁) ∈ dpRegion F₀ F₁ (swapBoundIdx i) := by
  simp only [mem_dpRegion_iff]
  refine ⟨fun ⟨h1, h0, hle⟩ => ⟨h0, h1, fun j => ?_⟩, fun ⟨h0, h1, hle⟩ => ⟨h1, h0, fun j => ?_⟩⟩
  · exact (dpBound_swap F₀ F₁ M₁ M₀ j).trans_le
      ((hle (swapBoundIdx j)).trans_eq (dpBound_swap F₀ F₁ M₀ M₁ i))
  · exact (dpBound_swap F₀ F₁ M₀ M₁ j).trans_le
      ((hle (swapBoundIdx j)).trans_eq (dpBound_swap F₀ F₁ M₀ M₁ i).symm)

/-- Explicit linear-inequality characterization of the active-facet region `dpRegion F₀ F₁ 0`
for $F_1 \le F_0$. -/
theorem dpRegion_eq_table_zero {F₀ F₁ : ℝ} (hF : F₁ ≤ F₀) :
    dpRegion F₀ F₁ 0 = {p | 0 ≤ p.1 ∧ p.1 ≤ F₁ / 2 ∧ p.1 ≤ p.2 ∧
      4 * p.1 - F₁ ≤ p.2 ∧ p.2 ≤ F₀ + F₁} := by
  ext ⟨M₀, M₁⟩
  simp only [mem_dpRegion_iff, mem_Icc, mem_ofPred_eq]
  refine ⟨fun ⟨⟨hM₀, _⟩, ⟨_, hM₁⟩, hle⟩ => ?_, fun ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  · have h01 := hle 1; have h02 := hle 2; have h04 := hle 4
    simp only [dpBound_zero, dpBound_one, dpBound_two, dpBound_four] at h01 h02 h04
    exact ⟨hM₀, by linarith, by linarith, by linarith, hM₁⟩
  · refine ⟨⟨h1, by linarith⟩, ⟨by linarith, h5⟩, fun j => ?_⟩
    fin_cases j <;> simp <;> linarith

/-- Explicit linear-inequality characterization of the active-facet region `dpRegion F₀ F₁ 1`
for $F_1 \le F_0$. -/
theorem dpRegion_eq_table_one {F₀ F₁ : ℝ} (hF : F₁ ≤ F₀) :
    dpRegion F₀ F₁ 1 = {p | 0 ≤ p.2 ∧ p.2 ≤ F₁ / 2 ∧ p.2 ≤ p.1 ∧
      4 * p.2 - F₁ ≤ p.1 ∧ p.1 ≤ F₀ + F₁} := by
  ext ⟨M₀, M₁⟩
  have h := swap_mem_dpRegion_iff F₀ F₁ M₁ M₀ 1
  change (M₀, M₁) ∈ dpRegion F₀ F₁ 1 ↔ (M₁, M₀) ∈ dpRegion F₀ F₁ 0 at h
  rw [h, dpRegion_eq_table_zero hF]; rfl

/-- Explicit linear-inequality characterization of the active-facet region `dpRegion F₀ F₁ 2`
for $0 \le F_1$. -/
theorem dpRegion_eq_table_two {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) :
    dpRegion F₀ F₁ 2 = {p | p.1 ≤ p.2 ∧ p.2 ≤ 4 * p.1 - F₁ ∧
      p.2 ≤ p.1 + F₁ / 2 ∧ p.2 ≤ 3 / 2 * F₀ + F₁ / 2 - p.1 / 2} := by
  ext ⟨M₀, M₁⟩
  simp only [mem_dpRegion_iff, mem_Icc, mem_ofPred_eq]
  refine ⟨fun ⟨_, _, hle⟩ => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  · have h23 := hle 3; have h20 := hle 0; have h24 := hle 4; have h26 := hle 6
    simp only [dpBound_two, dpBound_three, dpBound_zero, dpBound_four, dpBound_six]
      at h23 h20 h24 h26
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun j => ?_⟩
    fin_cases j <;> simp <;> linarith

/-- Explicit linear-inequality characterization of the active-facet region `dpRegion F₀ F₁ 3`
for $0 \le F_1$. -/
theorem dpRegion_eq_table_three {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) :
    dpRegion F₀ F₁ 3 = {p | p.2 ≤ p.1 ∧ p.1 ≤ 4 * p.2 - F₁ ∧
      p.1 ≤ p.2 + F₁ / 2 ∧ p.1 ≤ 3 / 2 * F₀ + F₁ / 2 - p.2 / 2} := by
  ext ⟨M₀, M₁⟩
  have h := swap_mem_dpRegion_iff F₀ F₁ M₁ M₀ 3
  change (M₀, M₁) ∈ dpRegion F₀ F₁ 3 ↔ (M₁, M₀) ∈ dpRegion F₀ F₁ 2 at h
  rw [h, dpRegion_eq_table_two hF₁]; rfl

/-- Explicit linear-inequality characterization of the active-facet region `dpRegion F₀ F₁ 4`
for $0 \le F_1$. -/
theorem dpRegion_eq_table_four {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) :
    dpRegion F₀ F₁ 4 = {p | F₁ / 2 ≤ p.1 ∧ p.1 ≤ F₀ ∧
      p.1 + F₁ / 2 ≤ p.2 ∧ p.2 ≤ F₀ + F₁} := by
  ext ⟨M₀, M₁⟩
  simp only [mem_dpRegion_iff, mem_Icc, mem_ofPred_eq]
  refine ⟨fun ⟨_, ⟨_, hM₁⟩, hle⟩ => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  · have h40 := hle 0; have h46 := hle 6; have h42 := hle 2
    simp only [dpBound_four, dpBound_zero, dpBound_six, dpBound_two] at h40 h46 h42
    exact ⟨by linarith, by linarith, by linarith, hM₁⟩
  · refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h4⟩, fun j => ?_⟩
    fin_cases j <;> simp <;> linarith

/-- Explicit linear-inequality characterization of the active-facet region `dpRegion F₀ F₁ 5`
for $0 \le F_1$. -/
theorem dpRegion_eq_table_five {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) :
    dpRegion F₀ F₁ 5 = {p | F₁ / 2 ≤ p.2 ∧ p.2 ≤ F₀ ∧
      p.2 + F₁ / 2 ≤ p.1 ∧ p.1 ≤ F₀ + F₁} := by
  ext ⟨M₀, M₁⟩
  have h := swap_mem_dpRegion_iff F₀ F₁ M₁ M₀ 5
  change (M₀, M₁) ∈ dpRegion F₀ F₁ 5 ↔ (M₁, M₀) ∈ dpRegion F₀ F₁ 4 at h
  rw [h, dpRegion_eq_table_four hF₁]; rfl

/-- Explicit linear-inequality characterization of the active-facet region `dpRegion F₀ F₁ 6`
for $0 \le F_1 \le F_0$. -/
theorem dpRegion_eq_table_six {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) :
    dpRegion F₀ F₁ 6 = {p | F₀ ≤ p.1 ∧ p.1 ≤ p.2 ∧
      3 / 2 * F₀ + F₁ / 2 - p.1 / 2 ≤ p.2 ∧ p.2 ≤ F₀ + F₁} := by
  ext ⟨M₀, M₁⟩
  simp only [mem_dpRegion_iff, mem_Icc, mem_ofPred_eq]
  refine ⟨fun ⟨_, ⟨_, hM₁⟩, hle⟩ => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  · have h64 := hle 4; have h67 := hle 7; have h62 := hle 2
    simp only [dpBound_six, dpBound_four, dpBound_seven, dpBound_two] at h64 h67 h62
    exact ⟨by linarith, by linarith, by linarith, hM₁⟩
  · refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h4⟩, fun j => ?_⟩
    fin_cases j <;> simp <;> linarith

/-- Explicit linear-inequality characterization of the active-facet region `dpRegion F₀ F₁ 7`
for $0 \le F_1 \le F_0$. -/
theorem dpRegion_eq_table_seven {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) :
    dpRegion F₀ F₁ 7 = {p | F₀ ≤ p.2 ∧ p.2 ≤ p.1 ∧
      3 / 2 * F₀ + F₁ / 2 - p.2 / 2 ≤ p.1 ∧ p.1 ≤ F₀ + F₁} := by
  ext ⟨M₀, M₁⟩
  have h := swap_mem_dpRegion_iff F₀ F₁ M₁ M₀ 7
  change (M₀, M₁) ∈ dpRegion F₀ F₁ 7 ↔ (M₁, M₀) ∈ dpRegion F₀ F₁ 6 at h
  rw [h, dpRegion_eq_table_six hF₁ hF]; rfl

/-- Complete coverage: the eight active-facet regions `dpRegion F₀ F₁ i` cover the entire
cache-size square $[0, F_0 + F_1]^2$. -/
theorem iUnion_dpRegion_eq_square (F₀ F₁ : ℝ) :
    (⋃ i : Fin 8, dpRegion F₀ F₁ i) = Icc 0 (F₀ + F₁) ×ˢ Icc 0 (F₀ + F₁) := by
  ext ⟨M₀, M₁⟩
  simp only [mem_iUnion, mem_dpRegion_iff, mem_prod]
  refine ⟨fun ⟨i, h0, h1, _⟩ => ⟨h0, h1⟩, fun ⟨h0, h1⟩ => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin 8 => dpBound F₀ F₁ M₀ M₁ j) Finset.univ_nonempty
  exact ⟨i, h0, h1, fun j => hi j (Finset.mem_univ j)⟩

private def dpGrad : Fin 8 → ℝ × ℝ
  | 0 => (-2, 0)
  | 1 => (0, -2)
  | 2 => (-2 / 3, -1 / 3)
  | 3 => (-1 / 3, -2 / 3)
  | 4 => (-1, 0)
  | 5 => (0, -1)
  | 6 => (-1 / 2, 0)
  | 7 => (0, -1 / 2)

private lemma dpBound_add_dir (F₀ F₁ M₀ M₁ dx dy : ℝ) (i : Fin 8) :
    dpBound F₀ F₁ (M₀ + dx) (M₁ + dy) i =
      dpBound F₀ F₁ M₀ M₁ i + (dpGrad i).1 * dx + (dpGrad i).2 * dy := by
  fin_cases i <;> simp [dpBound, dpGrad] <;> ring

private lemma dpGrad_ne_of_ne {i j : Fin 8} (hij : i ≠ j) :
    (dpGrad i).1 ≠ (dpGrad j).1 ∨ (dpGrad i).2 ≠ (dpGrad j).2 := by
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;> simp_all [dpGrad] <;> norm_num

/-- Pairwise disjointness of interiors: the topological interiors of `dpRegion F₀ F₁ i` and
`dpRegion F₀ F₁ j` in $\mathbb{R}^2$ are disjoint whenever $i \ne j$. -/
theorem disjoint_interior_dpRegion (F₀ F₁ : ℝ) {i j : Fin 8} (hij : i ≠ j) :
    Disjoint (interior (dpRegion F₀ F₁ i)) (interior (dpRegion F₀ F₁ j)) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  have hmem : ∀ᶠ q in nhds p, q ∈ dpRegion F₀ F₁ i ∩ dpRegion F₀ F₁ j :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.mp hpi) (mem_interior_iff_mem_nhds.mp hpj)
  rw [Metric.eventually_nhds_iff] at hmem
  obtain ⟨ε, hε, hball⟩ := hmem
  let gx := (dpGrad i).1 - (dpGrad j).1
  let gy := (dpGrad i).2 - (dpGrad j).2
  have hg_pos : 0 < gx ^ 2 + gy ^ 2 := by
    rcases dpGrad_ne_of_ne hij with hx | hy
    · have : gx ≠ 0 := sub_ne_zero.mpr hx
      positivity
    · have : gy ≠ 0 := sub_ne_zero.mpr hy
      positivity
  let δ := ε / (2 * (|gx| + |gy| + 1))
  have hδ_pos : 0 < δ := by positivity
  let q : ℝ × ℝ := (p.1 + δ * gx, p.2 + δ * gy)
  have hdist : dist q p < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [q, add_sub_cancel_left, abs_mul, abs_of_pos hδ_pos]
    have h1 : δ * |gx| ≤ δ * (|gx| + |gy| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg gy]) hδ_pos.le
    have h2 : δ * |gy| ≤ δ * (|gx| + |gy| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg gx]) hδ_pos.le
    have h3 : δ * (|gx| + |gy| + 1) = ε / 2 := by
      dsimp [δ]; field_simp
    exact max_lt (h1.trans_lt (by linarith)) (h2.trans_lt (by linarith))
  obtain ⟨hqi, hqj⟩ := hball hdist
  have h1 := hqi.2.2 j
  have h2 := hqj.2.2 i
  have hp_eq : dpBound F₀ F₁ p.1 p.2 i = dpBound F₀ F₁ p.1 p.2 j :=
    le_antisymm ((interior_subset hpj).2.2 i) ((interior_subset hpi).2.2 j)
  dsimp only [q] at h1 h2
  rw [dpBound_add_dir, dpBound_add_dir] at h1 h2
  have heq : (dpGrad i).1 * (δ * gx) + (dpGrad i).2 * (δ * gy) =
      (dpGrad j).1 * (δ * gx) + (dpGrad j).2 * (δ * gy) := by linarith
  have hprod : δ * (gx ^ 2 + gy ^ 2) = 0 := by
    dsimp [gx, gy]; linear_combination heq
  linarith [mul_pos hδ_pos hg_pos]

end RegionsAndPartition

section ConvexHullSynthesis

/-- Helper packaging a 3-vertex convex combination of `dpVertex F₀ F₁` entries. -/
private lemma convex_comb_three {F₀ F₁ M₀ M₁ : ℝ} (v₁ v₂ v₃ : Fin 14) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hM₀ : w₁ * (dpVertex F₀ F₁ v₁).1 + w₂ * (dpVertex F₀ F₁ v₂).1 +
      w₃ * (dpVertex F₀ F₁ v₃).1 = M₀)
    (hM₁ : w₁ * (dpVertex F₀ F₁ v₁).2.1 + w₂ * (dpVertex F₀ F₁ v₂).2.1 +
      w₃ * (dpVertex F₀ F₁ v₃).2.1 = M₁)
    (hR : w₁ * (dpVertex F₀ F₁ v₁).2.2 + w₂ * (dpVertex F₀ F₁ v₂).2.2 +
      w₃ * (dpVertex F₀ F₁ v₃).2.2 = dpMinRate F₀ F₁ M₀ M₁) :
    ∃ (m : ℕ) (idx : Fin m → Fin 14) (w : Fin m → ℝ),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧
      (∑ r, w r * (dpVertex F₀ F₁ (idx r)).1 = M₀) ∧
      (∑ r, w r * (dpVertex F₀ F₁ (idx r)).2.1 = M₁) ∧
      (∑ r, w r * (dpVertex F₀ F₁ (idx r)).2.2 = dpMinRate F₀ F₁ M₀ M₁) := by
  refine ⟨3, ![v₁, v₂, v₃], ![w₁, w₂, w₃], ?_, ?_, ?_, ?_, ?_⟩
  · intro r; fin_cases r <;> assumption
  · simp [Fin.sum_univ_three, hsum]
  · simp [Fin.sum_univ_three, hM₀]
  · simp [Fin.sum_univ_three, hM₁]
  · simp [Fin.sum_univ_three, hR]

private def swapVertexIdx : Fin 14 → Fin 14
  | 0 => 0 | 1 => 1 | 2 => 9 | 3 => 10 | 4 => 4 | 5 => 5
  | 6 => 11 | 7 => 12 | 8 => 13 | 9 => 2 | 10 => 3 | 11 => 6 | 12 => 7 | 13 => 8

private lemma dpVertex_swap (F₀ F₁ : ℝ) (v : Fin 14) :
    dpVertex F₀ F₁ (swapVertexIdx v) =
      ((dpVertex F₀ F₁ v).2.1, (dpVertex F₀ F₁ v).1, (dpVertex F₀ F₁ v).2.2) := by
  fin_cases v <;> dsimp only <;> rfl

private lemma exists_convex_comb_upper {F₀ F₁ M₀ M₁ : ℝ} (hF₁ : 0 < F₁) (hF : F₁ ≤ F₀)
    (hM₀ : M₀ ∈ Icc 0 (F₀ + F₁)) (hM₁ : M₁ ∈ Icc 0 (F₀ + F₁)) (hdiag : M₀ ≤ M₁) :
    ∃ (m : ℕ) (idx : Fin m → Fin 14) (w : Fin m → ℝ),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧
      (∑ r, w r * (dpVertex F₀ F₁ (idx r)).1 = M₀) ∧
      (∑ r, w r * (dpVertex F₀ F₁ (idx r)).2.1 = M₁) ∧
      (∑ r, w r * (dpVertex F₀ F₁ (idx r)).2.2 = dpMinRate F₀ F₁ M₀ M₁) := by
  have hF₀ : 0 < F₀ := lt_of_lt_of_le hF₁ hF
  have hF01 : 0 < F₀ + F₁ := by linarith
  have hsq : (M₀, M₁) ∈ Icc 0 (F₀ + F₁) ×ˢ Icc 0 (F₀ + F₁) := ⟨hM₀, hM₁⟩
  rw [← iUnion_dpRegion_eq_square F₀ F₁, mem_iUnion] at hsq
  obtain ⟨i, hi⟩ := hsq
  have hrate := dpMinRate_eq_of_mem_dpRegion hi
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    fin_cases i <;> simp
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Region R₁
    have hR := hrate.trans (dpBound_zero F₀ F₁ M₀ M₁)
    rw [dpRegion_eq_table_zero hF] at hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hi
    rcases le_or_gt M₁ (2 * M₀) with h1a | h1bc
    · refine convex_comb_three 0 1 2
        (w₁ := (F₁ - 4 * M₀ + M₁) / F₁) (w₂ := (6 * M₀ - 3 * M₁) / F₁)
        (w₃ := (2 * M₁ - 2 * M₀) / F₁)
        (div_nonneg (by linarith) hF₁.le) (div_nonneg (by linarith) hF₁.le)
        (div_nonneg (by linarith) hF₁.le) ?_ ?_ ?_ ?_
      · field_simp; ring
      · dsimp [dpVertex]; field_simp; ring
      · dsimp [dpVertex]; field_simp; ring
      · rw [hR]; dsimp [dpVertex]; field_simp; ring
    · rcases le_or_gt (F₁ * (M₁ - 2 * M₀)) (2 * F₀ * M₀) with h1b | h1c
      · have hw3 : 0 ≤ 2 * M₀ / F₁ - (M₁ - 2 * M₀) / F₀ := by
          rw [sub_nonneg, div_le_div_iff₀ hF₀ hF₁]; linarith
        refine convex_comb_three 0 2 7
          (w₁ := 1 - 2 * M₀ / F₁) (w₂ := 2 * M₀ / F₁ - (M₁ - 2 * M₀) / F₀)
          (w₃ := (M₁ - 2 * M₀) / F₀)
          (sub_nonneg.mpr ((div_le_one hF₁).mpr (by linarith))) hw3
          (div_nonneg (by linarith) hF₀.le) ?_ ?_ ?_ ?_
        · ring
        · dsimp [dpVertex]; field_simp; ring
        · dsimp [dpVertex]; field_simp; ring
        · rw [hR]; dsimp [dpVertex]; field_simp; ring
      · have hw7 : 0 ≤ M₁ / (F₀ + F₁) - 2 * M₀ / F₁ := by
          rw [sub_nonneg, div_le_div_iff₀ hF₁ hF01]; linarith
        refine convex_comb_three 0 7 6
          (w₁ := 1 - M₁ / (F₀ + F₁)) (w₂ := 2 * M₀ / F₁)
          (w₃ := M₁ / (F₀ + F₁) - 2 * M₀ / F₁)
          (sub_nonneg.mpr ((div_le_one hF01).mpr h5)) (div_nonneg (by linarith) hF₁.le)
          hw7 ?_ ?_ ?_ ?_
        · ring
        · dsimp [dpVertex]; field_simp; ring
        · dsimp [dpVertex]; field_simp; ring
        · rw [hR]; dsimp [dpVertex]; field_simp; ring
  · -- Region R₂ (impossible when M₀ < M₁; if M₀ = M₁, falls in R₁, R₃, or R₇)
    rw [dpRegion_eq_table_one hF] at hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hi
    have hM : M₁ = M₀ := le_antisymm h3 hdiag
    subst M₁
    have hR := hrate.trans (dpBound_one F₀ F₁ M₀ M₀)
    refine convex_comb_three 0 1 2
      (w₁ := (F₁ - 3 * M₀) / F₁) (w₂ := 3 * M₀ / F₁) (w₃ := 0)
      (div_nonneg (by linarith) hF₁.le) (div_nonneg (by linarith) hF₁.le) le_rfl ?_ ?_ ?_ ?_
    · field_simp; ring
    · dsimp [dpVertex]; field_simp; ring
    · dsimp [dpVertex]; field_simp; ring
    · rw [hR]; dsimp [dpVertex]; field_simp; ring
  · -- Region R₃
    have hR := hrate.trans (dpBound_two F₀ F₁ M₀ M₁)
    rw [dpRegion_eq_table_two hF₁.le] at hi
    obtain ⟨h1, h2, h3, h4⟩ := hi
    let Δ := (F₀ - F₁ / 3) * (M₁ - F₁ / 3) - (F₀ + F₁ / 6) * (M₀ - F₁ / 3)
    rcases le_or_gt 0 Δ with h3a | h3b
    · have hD : 0 < F₁ * (2 * F₀ - F₁) / 4 := by nlinarith
      have h2F1 : F₀ * 2 - F₁ ≠ 0 := by linarith
      have h2F2 : -F₁ + F₀ * 2 ≠ 0 := by linarith
      refine convex_comb_three 1 2 3
        (w₁ := (F₀ - F₁ / 2) * (M₀ - M₁ + F₁ / 2) / (F₁ * (2 * F₀ - F₁) / 4))
        (w₂ := Δ / (F₁ * (2 * F₀ - F₁) / 4))
        (w₃ := (F₁ * (4 * M₀ - M₁ - F₁) / 6) / (F₁ * (2 * F₀ - F₁) / 4))
        (div_nonneg (mul_nonneg (by linarith) (by linarith)) hD.le)
        (div_nonneg h3a hD.le)
        (div_nonneg (by nlinarith) hD.le) ?_ ?_ ?_ ?_
      · dsimp [Δ]; field_simp; ring
      · dsimp [dpVertex, Δ]; field_simp; ring
      · dsimp [dpVertex, Δ]; field_simp; ring
      · rw [hR]; dsimp [dpVertex, Δ]; field_simp; ring
    · have hD : 0 < F₀ * F₁ / 2 := by positivity
      refine convex_comb_three 1 3 4
        (w₁ := (3 * F₀ + F₁ - M₀ - 2 * M₁) / (3 * F₀))
        (w₂ := 2 * (M₁ - M₀) / F₁)
        (w₃ := (-Δ) / (F₀ * F₁ / 2))
        (div_nonneg (by linarith) (by positivity))
        (div_nonneg (by linarith) hF₁.le)
        (div_nonneg (by linarith) hD.le) ?_ ?_ ?_ ?_
      · dsimp [Δ]; field_simp; ring
      · dsimp [dpVertex, Δ]; field_simp; ring
      · dsimp [dpVertex, Δ]; field_simp; ring
      · rw [hR]; dsimp [dpVertex, Δ]; field_simp; ring
  · -- Region R₄ (on diagonal M₀ = M₁)
    rw [dpRegion_eq_table_three hF₁.le] at hi
    obtain ⟨h1, h2, h3, h4⟩ := hi
    have hM : M₁ = M₀ := le_antisymm h1 hdiag
    subst M₁
    have hR := hrate.trans (dpBound_three F₀ F₁ M₀ M₀)
    refine convex_comb_three 1 4 3
      (w₁ := (F₀ + F₁ / 3 - M₀) / F₀) (w₂ := (M₀ - F₁ / 3) / F₀) (w₃ := 0)
      (div_nonneg (by linarith) hF₀.le) (div_nonneg (by linarith) hF₀.le) le_rfl ?_ ?_ ?_ ?_
    · field_simp; ring
    · dsimp [dpVertex]; field_simp; ring
    · dsimp [dpVertex]; field_simp; ring
    · rw [hR]; dsimp [dpVertex]; field_simp; ring
  · -- Region R₅
    have hR := hrate.trans (dpBound_four F₀ F₁ M₀ M₁)
    rw [dpRegion_eq_table_four hF₁.le] at hi
    obtain ⟨h1, h2, h3, h4⟩ := hi
    have hden : 0 < F₀ - F₁ / 2 := by linarith
    have h2F1 : F₀ * 2 - F₁ ≠ 0 := by linarith
    have h2F2 : -F₁ + F₀ * 2 ≠ 0 := by linarith
    rcases le_or_gt ((F₀ - F₁ / 2) * (M₁ - F₁)) (F₀ * (M₀ - F₁ / 2)) with h5a | h5b
    · have hw4 : 0 ≤ (M₀ - F₁ / 2) / (F₀ - F₁ / 2) - (M₁ - M₀ - F₁ / 2) / (F₁ / 2) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) hden]; linarith
      refine convex_comb_three 2 3 8
        (w₁ := (F₀ - M₀) / (F₀ - F₁ / 2))
        (w₂ := (M₀ - F₁ / 2) / (F₀ - F₁ / 2) - (M₁ - M₀ - F₁ / 2) / (F₁ / 2))
        (w₃ := (M₁ - M₀ - F₁ / 2) / (F₁ / 2))
        (div_nonneg (by linarith) hden.le) hw4
        (div_nonneg (by linarith) (by positivity)) ?_ ?_ ?_ ?_
      · field_simp; ring
      · dsimp [dpVertex]; field_simp; ring
      · dsimp [dpVertex]; field_simp; ring
      · rw [hR]; dsimp [dpVertex]; field_simp; ring
    · have hw8 : 0 ≤ (M₁ - F₁) / F₀ - (M₀ - F₁ / 2) / (F₀ - F₁ / 2) := by
        rw [sub_nonneg, div_le_div_iff₀ hden hF₀]; linarith
      refine convex_comb_three 2 7 8
        (w₁ := (F₀ + F₁ - M₁) / F₀)
        (w₂ := (M₁ - F₁) / F₀ - (M₀ - F₁ / 2) / (F₀ - F₁ / 2))
        (w₃ := (M₀ - F₁ / 2) / (F₀ - F₁ / 2))
        (div_nonneg (by linarith) hF₀.le) hw8
        (div_nonneg (by linarith) hden.le) ?_ ?_ ?_ ?_
      · field_simp; ring
      · dsimp [dpVertex]; field_simp; ring
      · dsimp [dpVertex]; field_simp; ring
      · rw [hR]; dsimp [dpVertex]; field_simp; ring
  · -- Region R₆ (impossible since M₀ ≤ M₁ and M₀ ≥ M₁ + F₁/2 > M₁)
    rw [dpRegion_eq_table_five hF₁.le] at hi
    linarith [hi.2.2.1]
  · -- Region R₇
    have hR := hrate.trans (dpBound_six F₀ F₁ M₀ M₁)
    rw [dpRegion_eq_table_six hF₁.le hF] at hi
    obtain ⟨h1, h2, h3, h4⟩ := hi
    rcases le_or_gt (2 * M₀ + M₁) (3 * F₀ + F₁) with h7a | h7b
    · refine convex_comb_three 3 4 8
        (w₁ := 2 * (3 * F₀ + F₁ - 2 * M₀ - M₁) / F₁)
        (w₂ := 3 * (M₀ - F₀) / F₁)
        (w₃ := (2 * M₁ + M₀ - 3 * F₀ - F₁) / F₁)
        (div_nonneg (by linarith) hF₁.le) (div_nonneg (by linarith) hF₁.le)
        (div_nonneg (by linarith) hF₁.le) ?_ ?_ ?_ ?_
      · field_simp; ring
      · dsimp [dpVertex]; field_simp; ring
      · dsimp [dpVertex]; field_simp; ring
      · rw [hR]; dsimp [dpVertex]; field_simp; ring
    · refine convex_comb_three 4 8 5
        (w₁ := 3 * (F₀ + F₁ - M₁) / (2 * F₁))
        (w₂ := (M₁ - M₀) / F₁)
        (w₃ := (2 * M₀ + M₁ - 3 * F₀ - F₁) / (2 * F₁))
        (div_nonneg (by linarith) (by positivity)) (div_nonneg (by linarith) hF₁.le)
        (div_nonneg (by linarith) (by positivity)) ?_ ?_ ?_ ?_
      · field_simp; ring
      · dsimp [dpVertex]; field_simp; ring
      · dsimp [dpVertex]; field_simp; ring
      · rw [hR]; dsimp [dpVertex]; field_simp; ring
  · -- Region R₈ (on diagonal M₀ = M₁)
    rw [dpRegion_eq_table_seven hF₁.le hF] at hi
    obtain ⟨h1, h2, h3, h4⟩ := hi
    have hM : M₁ = M₀ := le_antisymm h2 hdiag
    subst M₁
    have hR := hrate.trans (dpBound_seven F₀ F₁ M₀ M₀)
    refine convex_comb_three 4 5 3
      (w₁ := 3 * (F₀ + F₁ - M₀) / (2 * F₁))
      (w₂ := (3 * M₀ - 3 * F₀ - F₁) / (2 * F₁)) (w₃ := 0)
      (div_nonneg (by linarith) (by positivity))
      (div_nonneg (by linarith) (by positivity)) le_rfl ?_ ?_ ?_ ?_
    · field_simp; ring
    · dsimp [dpVertex]; field_simp; ring
    · dsimp [dpVertex]; field_simp; ring
    · rw [hR]; dsimp [dpVertex]; field_simp; ring

/-- Convex-hull synthesis: for any $0 \le F_1 \le F_0$ and any $(M_0, M_1) \in [0, F_0 + F_1]^2$,
the boundary triple $(M_0, M_1, \mathrm{dpMinRate}(F_0, F_1, M_0, M_1))$ is a convex combination of
the fourteen corner vertices `dpVertex F₀ F₁`. -/
theorem exists_convex_comb_dpVertex {F₀ F₁ M₀ M₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀)
    (hM₀ : M₀ ∈ Icc 0 (F₀ + F₁)) (hM₁ : M₁ ∈ Icc 0 (F₀ + F₁)) :
    ∃ (m : ℕ) (idx : Fin m → Fin 14) (w : Fin m → ℝ),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧
      (∑ r, w r * (dpVertex F₀ F₁ (idx r)).1 = M₀) ∧
      (∑ r, w r * (dpVertex F₀ F₁ (idx r)).2.1 = M₁) ∧
      (∑ r, w r * (dpVertex F₀ F₁ (idx r)).2.2 = dpMinRate F₀ F₁ M₀ M₁) := by
  rcases eq_or_lt_of_le hF₁ with rfl | hF₁_pos
  · -- Degenerate boundary F₁ = 0
    rcases eq_or_lt_of_le hF with rfl | hF₀_pos
    · have h0 : M₀ = 0 := le_antisymm (by linarith [hM₀.2]) hM₀.1
      have h1 : M₁ = 0 := le_antisymm (by linarith [hM₁.2]) hM₁.1
      subst h0; subst h1
      have hr : dpMinRate 0 0 0 0 = 0 := by
        simpa [dpVertex] using dpMinRate_dpVertex (F₀ := 0) (F₁ := 0) le_rfl le_rfl 0
      exact convex_comb_three 0 0 0 (w₁ := 1) (w₂ := 0) (w₃ := 0)
        zero_le_one le_rfl le_rfl (by ring) (by simp [dpVertex]) (by simp [dpVertex])
        (by rw [hr]; simp [dpVertex])
    · rcases le_total M₀ M₁ with hdiag | hdiag
      · have hr : dpMinRate F₀ 0 M₀ M₁ = F₀ - M₀ := by
          refine le_antisymm ?_
            (le_trans (by simp only [dpBound_four]; linarith) (dpBound_le_dpMinRate F₀ 0 M₀ M₁ 4))
          rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro j
          fin_cases j <;> simp <;> linarith [hM₀.1, hM₀.2, hM₁.1, hM₁.2]
        refine convex_comb_three 0 6 5
          (w₁ := 1 - M₁ / F₀) (w₂ := (M₁ - M₀) / F₀) (w₃ := M₀ / F₀)
          (sub_nonneg.mpr ((div_le_one hF₀_pos).mpr (by linarith [hM₁.2])))
          (div_nonneg (by linarith) hF₀_pos.le)
          (div_nonneg hM₀.1 hF₀_pos.le) ?_ ?_ ?_ ?_
        · field_simp; ring
        · dsimp [dpVertex]; field_simp; ring
        · dsimp [dpVertex]; field_simp; ring
        · rw [hr]; dsimp [dpVertex]; field_simp; ring
      · have hr : dpMinRate F₀ 0 M₀ M₁ = F₀ - M₁ := by
          refine le_antisymm ?_
            (le_trans (by simp only [dpBound_five]; linarith) (dpBound_le_dpMinRate F₀ 0 M₀ M₁ 5))
          rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro j
          fin_cases j <;> simp <;> linarith [hM₀.1, hM₀.2, hM₁.1, hM₁.2]
        refine convex_comb_three 0 11 5
          (w₁ := 1 - M₀ / F₀) (w₂ := (M₀ - M₁) / F₀) (w₃ := M₁ / F₀)
          (sub_nonneg.mpr ((div_le_one hF₀_pos).mpr (by linarith [hM₀.2])))
          (div_nonneg (by linarith) hF₀_pos.le)
          (div_nonneg hM₁.1 hF₀_pos.le) ?_ ?_ ?_ ?_
        · field_simp; ring
        · dsimp [dpVertex]; field_simp; ring
        · dsimp [dpVertex]; field_simp; ring
        · rw [hr]; dsimp [dpVertex]; field_simp; ring
  · rcases le_total M₀ M₁ with hdiag | hdiag
    · exact exists_convex_comb_upper hF₁_pos hF hM₀ hM₁ hdiag
    · obtain ⟨m, idx, w, hw, hsum, h1, h0, hR⟩ :=
        exists_convex_comb_upper hF₁_pos hF hM₁ hM₀ hdiag
      refine ⟨m, fun r => swapVertexIdx (idx r), w, hw, hsum, ?_, ?_, ?_⟩
      · simpa [dpVertex_swap] using h0
      · simpa [dpVertex_swap] using h1
      · rw [← dpMinRate_swap]; simpa [dpVertex_swap] using hR

/-- Clamping cache capacities `M₀, M₁ ≥ 0` to `[0, F₀ + F₁]` preserves `dpMinRate` up to `max 0`:
for all `0 ≤ F₁ ≤ F₀` and `0 ≤ M₀, M₁`, `max 0 (dpMinRate F₀ F₁ M₀ M₁)` equals
`dpMinRate F₀ F₁ (min M₀ (F₀ + F₁)) (min M₁ (F₀ + F₁))`. -/
theorem max_zero_dpMinRate_eq_clamp {F₀ F₁ M₀ M₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    max 0 (dpMinRate F₀ F₁ M₀ M₁) =
      dpMinRate F₀ F₁ (min M₀ (F₀ + F₁)) (min M₁ (F₀ + F₁)) := by
  let m₀ := min M₀ (F₀ + F₁)
  let m₁ := min M₁ (F₀ + F₁)
  have hm₀_mem : m₀ ∈ Icc 0 (F₀ + F₁) := ⟨le_min hM₀ (by linarith), min_le_right _ _⟩
  have hm₁_mem : m₁ ∈ Icc 0 (F₀ + F₁) := ⟨le_min hM₁ (by linarith), min_le_right _ _⟩
  have hnonneg : 0 ≤ dpMinRate F₀ F₁ m₀ m₁ := by
    have h6 := dpBound_le_dpMinRate F₀ F₁ m₀ m₁ 6
    simp only [dpBound_six] at h6
    linarith [hm₀_mem.2]
  have hle : dpMinRate F₀ F₁ M₀ M₁ ≤ dpMinRate F₀ F₁ m₀ m₁ := by
    rw [← satisfiesDPBounds_iff_dpMinRate_le]; intro i
    have hm₀_le : m₀ ≤ M₀ := min_le_left _ _
    have hm₁_le : m₁ ≤ M₁ := min_le_left _ _
    refine le_trans ?_ (dpBound_le_dpMinRate F₀ F₁ m₀ m₁ i)
    fin_cases i <;> simp <;> linarith
  refine le_antisymm (max_le hnonneg hle) ?_
  have hsq : (m₀, m₁) ∈ Icc 0 (F₀ + F₁) ×ˢ Icc 0 (F₀ + F₁) := ⟨hm₀_mem, hm₁_mem⟩
  rw [← iUnion_dpRegion_eq_square F₀ F₁, mem_iUnion] at hsq
  obtain ⟨i, hi⟩ := hsq
  rw [dpMinRate_eq_of_mem_dpRegion hi]
  have hcase : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      dpBound F₀ F₁ (min a (F₀ + F₁)) (min b (F₀ + F₁)) 0 ≤ max 0 (dpMinRate F₀ F₁ a b) ∧
      dpBound F₀ F₁ (min a (F₀ + F₁)) (min b (F₀ + F₁)) 2 ≤ max 0 (dpMinRate F₀ F₁ a b) ∧
      dpBound F₀ F₁ (min a (F₀ + F₁)) (min b (F₀ + F₁)) 4 ≤ max 0 (dpMinRate F₀ F₁ a b) ∧
      dpBound F₀ F₁ (min a (F₀ + F₁)) (min b (F₀ + F₁)) 6 ≤ max 0 (dpMinRate F₀ F₁ a b) := by
    intro a b ha hb
    rcases le_total a (F₀ + F₁) with ha_le | ha_ge <;>
      rcases le_total b (F₀ + F₁) with hb_le | hb_ge
    · rw [min_eq_left ha_le, min_eq_left hb_le]
      exact ⟨le_max_of_le_right (dpBound_le_dpMinRate _ _ _ _ 0),
        le_max_of_le_right (dpBound_le_dpMinRate _ _ _ _ 2),
        le_max_of_le_right (dpBound_le_dpMinRate _ _ _ _ 4),
        le_max_of_le_right (dpBound_le_dpMinRate _ _ _ _ 6)⟩
    · rw [min_eq_left ha_le, min_eq_right hb_ge]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (dpBound_le_dpMinRate F₀ F₁ a b 0).trans (le_max_right 0 _)
      · have h0 := (dpBound_le_dpMinRate F₀ F₁ a b 0).trans (le_max_right 0 _)
        have h4 := (dpBound_le_dpMinRate F₀ F₁ a b 4).trans (le_max_right 0 _)
        have h6 := (dpBound_le_dpMinRate F₀ F₁ a b 6).trans (le_max_right 0 _)
        simp only [dpBound_zero, dpBound_four, dpBound_six] at h0 h4 h6
        simp only [dpBound_two]
        rcases le_total a (F₁ / 2) with ha1 | ha1
        · linarith
        · rcases le_total a F₀ with ha2 | ha2 <;> linarith
      · exact (dpBound_le_dpMinRate F₀ F₁ a b 4).trans (le_max_right 0 _)
      · exact (dpBound_le_dpMinRate F₀ F₁ a b 6).trans (le_max_right 0 _)
    · rw [min_eq_right ha_ge, min_eq_left hb_le]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [dpBound_zero]; exact le_max_of_le_left (by linarith)
      · simp only [dpBound_two]
        have h1 := (dpBound_le_dpMinRate F₀ F₁ a b 1).trans (le_max_right 0 _)
        have h5 := (dpBound_le_dpMinRate F₀ F₁ a b 5).trans (le_max_right 0 _)
        have h7 := (dpBound_le_dpMinRate F₀ F₁ a b 7).trans (le_max_right 0 _)
        simp only [dpBound_one, dpBound_five, dpBound_seven] at h1 h5 h7
        rcases le_total b (F₁ / 2) with hb1 | hb1
        · linarith
        · rcases le_total b F₀ with hb2 | hb2 <;> linarith
      · simp only [dpBound_four]; exact le_max_of_le_left (by linarith)
      · simp only [dpBound_six]; exact le_max_of_le_left (by linarith)
    · rw [min_eq_right ha_ge, min_eq_right hb_ge]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [dpBound_zero]; exact le_max_of_le_left (by linarith)
      · simp only [dpBound_two]; exact le_max_of_le_left (by linarith)
      · simp only [dpBound_four]; exact le_max_of_le_left (by linarith)
      · simp only [dpBound_six]; exact le_max_of_le_left (by linarith)
  have h1 := hcase M₀ M₁ hM₀ hM₁
  have h2 := hcase M₁ M₀ hM₁ hM₀
  rw [dpMinRate_swap] at h2
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    fin_cases i <;> simp
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1.1
  · exact (dpBound_swap F₀ F₁ m₀ m₁ 0).symm.trans_le h2.1
  · exact h1.2.1
  · exact (dpBound_swap F₀ F₁ m₀ m₁ 2).symm.trans_le h2.2.1
  · exact h1.2.2.1
  · exact (dpBound_swap F₀ F₁ m₀ m₁ 4).symm.trans_le h2.2.2.1
  · exact h1.2.2.2
  · exact (dpBound_swap F₀ F₁ m₀ m₁ 6).symm.trans_le h2.2.2.2

end ConvexHullSynthesis

section DiscussionProperties

/-- Piecewise-linear cache saturation threshold $M_1^{\mathrm{sat}}(M_0)$ for User 1 when
$M_0 \le M_1$ and $0 \le F_1 \le F_0$. -/
@[expose] def satThreshold (F₀ F₁ M₀ : ℝ) : ℝ :=
  if M₀ ≤ F₁ / 3 then M₀
  else if M₀ ≤ F₁ / 2 then 4 * M₀ - F₁
  else if M₀ ≤ F₀ then M₀ + F₁ / 2
  else if M₀ ≤ F₀ + F₁ / 3 then 3 / 2 * F₀ + F₁ / 2 - M₀ / 2
  else M₀

/-- Definitional unfolding of `satThreshold`. -/
lemma satThreshold_def (F₀ F₁ M₀ : ℝ) :
    satThreshold F₀ F₁ M₀ =
      if M₀ ≤ F₁ / 3 then M₀
      else if M₀ ≤ F₁ / 2 then 4 * M₀ - F₁
      else if M₀ ≤ F₀ then M₀ + F₁ / 2
      else if M₀ ≤ F₀ + F₁ / 3 then 3 / 2 * F₀ + F₁ / 2 - M₀ / 2
      else M₀ := rfl

/-- For any $M_0 \in [0, F_0 + F_1]$, the saturation threshold satisfies
$M_0 \le M_1^{\mathrm{sat}}(M_0) \le F_0 + F_1$. -/
theorem satThreshold_mem_Icc {F₀ F₁ M₀ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀)
    (hM₀ : M₀ ∈ Icc 0 (F₀ + F₁)) :
    satThreshold F₀ F₁ M₀ ∈ Icc M₀ (F₀ + F₁) := by
  dsimp [satThreshold]
  split_ifs with h1 h2 h3 h4 <;> constructor <;> linarith [hM₀.1, hM₀.2]

/-- Above the saturation threshold ($M_1 \ge M_1^{\mathrm{sat}}(M_0)$), increasing $M_1$ provides no
further rate reduction: `dpMinRate F₀ F₁ M₀ M₁ = dpMinRate F₀ F₁ M₀ (satThreshold F₀ F₁ M₀)`. -/
theorem dpMinRate_eq_satThreshold_of_ge {F₀ F₁ M₀ M₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀)
    (hM₀ : M₀ ∈ Icc 0 (F₀ + F₁)) (hM₁_le : M₁ ≤ F₀ + F₁)
    (hsat : satThreshold F₀ F₁ M₀ ≤ M₁) :
    dpMinRate F₀ F₁ M₀ M₁ = dpMinRate F₀ F₁ M₀ (satThreshold F₀ F₁ M₀) := by
  dsimp [satThreshold] at hsat ⊢
  split_ifs at hsat ⊢ with h1 h2 h3 h4
  · have hm : (M₀, M₁) ∈ dpRegion F₀ F₁ 0 := by
      rw [dpRegion_eq_table_zero hF]
      exact ⟨hM₀.1, by linarith, hsat, by linarith, hM₁_le⟩
    have hs : (M₀, M₀) ∈ dpRegion F₀ F₁ 0 := by
      rw [dpRegion_eq_table_zero hF]
      exact ⟨hM₀.1, by linarith, le_rfl, by linarith, by linarith⟩
    rw [dpMinRate_eq_of_mem_dpRegion hm, dpMinRate_eq_of_mem_dpRegion hs]; simp
  · have hm : (M₀, M₁) ∈ dpRegion F₀ F₁ 0 := by
      rw [dpRegion_eq_table_zero hF]
      exact ⟨hM₀.1, h2, by linarith, hsat, hM₁_le⟩
    have hs : (M₀, 4 * M₀ - F₁) ∈ dpRegion F₀ F₁ 0 := by
      rw [dpRegion_eq_table_zero hF]
      exact ⟨hM₀.1, h2, by linarith, le_rfl, by linarith⟩
    rw [dpMinRate_eq_of_mem_dpRegion hm, dpMinRate_eq_of_mem_dpRegion hs]; simp
  · have hm : (M₀, M₁) ∈ dpRegion F₀ F₁ 4 := by
      rw [dpRegion_eq_table_four hF₁]
      exact ⟨by linarith, h3, hsat, hM₁_le⟩
    have hs : (M₀, M₀ + F₁ / 2) ∈ dpRegion F₀ F₁ 4 := by
      rw [dpRegion_eq_table_four hF₁]
      exact ⟨by linarith, h3, le_rfl, by linarith⟩
    rw [dpMinRate_eq_of_mem_dpRegion hm, dpMinRate_eq_of_mem_dpRegion hs]; simp
  · have hm : (M₀, M₁) ∈ dpRegion F₀ F₁ 6 := by
      rw [dpRegion_eq_table_six hF₁ hF]
      exact ⟨by linarith, by linarith, hsat, hM₁_le⟩
    have hs : (M₀, 3 / 2 * F₀ + F₁ / 2 - M₀ / 2) ∈ dpRegion F₀ F₁ 6 := by
      rw [dpRegion_eq_table_six hF₁ hF]
      exact ⟨by linarith, by linarith, le_rfl, by linarith⟩
    rw [dpMinRate_eq_of_mem_dpRegion hm, dpMinRate_eq_of_mem_dpRegion hs]; simp
  · have hm : (M₀, M₁) ∈ dpRegion F₀ F₁ 6 := by
      rw [dpRegion_eq_table_six hF₁ hF]
      exact ⟨by linarith, hsat, by linarith, hM₁_le⟩
    have hs : (M₀, M₀) ∈ dpRegion F₀ F₁ 6 := by
      rw [dpRegion_eq_table_six hF₁ hF]
      exact ⟨by linarith, le_rfl, by linarith, hM₀.2⟩
    rw [dpMinRate_eq_of_mem_dpRegion hm, dpMinRate_eq_of_mem_dpRegion hs]; simp

/-- Non-monotonicity of the saturation threshold: on the non-diagonal regime
$M_0 \in [0, F_0 + F_1 / 3]$ (up to $V_5$), $M_1^{\mathrm{sat}}(M_0)$ attains its maximum value
$F_0 + F_1 / 2$ at $M_0 = F_0$ (for $0 \le F_1 \le F_0$). -/
theorem satThreshold_le_peak {F₀ F₁ M₀ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀)
    (hM₀ : M₀ ∈ Icc 0 (F₀ + F₁ / 3)) :
    satThreshold F₀ F₁ M₀ ≤ F₀ + F₁ / 2 := by
  dsimp [satThreshold]
  split_ifs with h1 h2 h3 h4 <;> linarith [hM₀.1, hM₀.2]

/-- At $M_0 = F_1 / 3$ (vertex $V_2$), $M_1^{\mathrm{sat}}(F_1 / 3) = F_1 / 3$. -/
@[simp] theorem satThreshold_at_third_F₁ (F₀ F₁ : ℝ) :
    satThreshold F₀ F₁ (F₁ / 3) = F₁ / 3 := by
  dsimp [satThreshold]
  split_ifs with h1 <;> linarith

/-- At $M_0 = F_0$ (vertex $V_4$, when $0 \le F_1 \le F_0$),
$M_1^{\mathrm{sat}}(F_0) = F_0 + F_1 / 2$. -/
@[simp] theorem satThreshold_at_F₀ {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) :
    satThreshold F₀ F₁ F₀ = F₀ + F₁ / 2 := by
  dsimp [satThreshold]
  split_ifs with h1 h2 h3 <;> linarith

/-- At $M_0 = F_0 + F_1 / 3$ (vertex $V_5$, when $0 \le F_1 \le F_0$),
$M_1^{\mathrm{sat}}(F_0 + F_1 / 3) = F_0 + F_1 / 3$. -/
@[simp] theorem satThreshold_at_V₅ {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) :
    satThreshold F₀ F₁ (F₀ + F₁ / 3) = F₀ + F₁ / 3 := by
  dsimp [satThreshold]
  split_ifs with h1 h2 h3 h4 <;> linarith

/-- The non-private heterogeneous lower bound $\max((F_0 + F_1 - M_0)/2, (F_0 + F_1 - M_1)/2)$
(given by `(DP7)` and `(DP8)`) is always at most `dpMinRate F₀ F₁ M₀ M₁`, and coincides with it
on $\mathcal{R}_7 \cup \mathcal{R}_8$ (where demand privacy incurs zero rate penalty). -/
theorem max_nonPrivate_le_dpMinRate (F₀ F₁ M₀ M₁ : ℝ) :
    max (dpBound F₀ F₁ M₀ M₁ 6) (dpBound F₀ F₁ M₀ M₁ 7) ≤ dpMinRate F₀ F₁ M₀ M₁ :=
  max_le (dpBound_le_dpMinRate _ _ _ _ 6) (dpBound_le_dpMinRate _ _ _ _ 7)

/-- On $\mathcal{R}_7 \cup \mathcal{R}_8$, the demand-private rate equals the non-private bound. -/
theorem dpMinRate_eq_nonPrivate_of_mem_upper {F₀ F₁ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ dpRegion F₀ F₁ 6 ∪ dpRegion F₀ F₁ 7) :
    dpMinRate F₀ F₁ p.1 p.2 = max (dpBound F₀ F₁ p.1 p.2 6) (dpBound F₀ F₁ p.1 p.2 7) := by
  refine le_antisymm ?_ (max_nonPrivate_le_dpMinRate F₀ F₁ p.1 p.2)
  rcases hp with h6 | h7
  · rw [dpMinRate_eq_of_mem_dpRegion h6]; exact le_max_left _ _
  · rw [dpMinRate_eq_of_mem_dpRegion h7]; exact le_max_right _ _

end DiscussionProperties

end Papers.arxiv_2610_13914
