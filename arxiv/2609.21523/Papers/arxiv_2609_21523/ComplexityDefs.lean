module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.Defs
public import PaperLib.Computability.Complexity.ThreePartition.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import Papers.arxiv_2609_21523.ExactFrontier
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Complexity Carriers, Encodings, and Task-Frontier Decision Languages

Defines the explicit integer-matrix representation `LinearTaskFrontierInstance` of a linear task
family $\{T_u : \mathbb{R}^n \to \mathbb{R}^{r_u}\}_{u \in [m]}$ together with advice budget $K$
and retained-state threshold $B$, canonical zigzag integer bijection `intToNat`/`natToInt`,
binary and unary encodings (`encodeBinaryTaskFrontier`, `encodeUnaryTaskFrontier`), exact and
approximate task-frontier decision languages (`exactTaskFrontierLanguage`,
`disjointCoordTaskFrontierLanguage`, `approxTaskFrontierLanguage`), and concrete yes/no witnesses
for Corollary 2.5 (`cor:nphard`) and Corollary 2.9 (`cor:approxhard`) of Katende
(arXiv:2609.21523v2).

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Corollary 2.5 (`cor:nphard`,
  L225–235) and Corollary 2.9 (`cor:approxhard`, L315–330).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Computability Module

/-! ### Section 1: Zigzag Integer Bijection -/

section IntegerZigzag

/-- Canonical zigzag bijection mapping integers to natural numbers:
`0 ↦ 0`, `1 ↦ 2`, `-1 ↦ 1`, `2 ↦ 4`, `-2 ↦ 3`, etc. -/
def intToNat (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs - 1

lemma intToNat_def (z : ℤ) :
    intToNat z = if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs - 1 := by
  rfl

/-- Inverse of `intToNat`: even `2k` maps to `k`, odd `2k + 1` maps to `-(k + 1)`. -/
def natToInt (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 + 1 : ℕ) : ℤ)

lemma natToInt_def (n : ℕ) :
    natToInt n = if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 + 1 : ℕ) : ℤ) := by
  rfl

@[simp]
lemma intToNat_zero : intToNat 0 = 0 := by
  simp [intToNat]

@[simp]
lemma intToNat_one : intToNat 1 = 2 := by
  simp [intToNat]

@[simp]
lemma intToNat_natCast (k : ℕ) : intToNat (k : ℤ) = 2 * k := by
  simp [intToNat]

@[simp]
lemma natToInt_zero : natToInt 0 = 0 := by
  simp [natToInt]

@[simp]
lemma natToInt_intToNat (z : ℤ) : natToInt (intToNat z) = z := by
  rw [intToNat_def, natToInt_def]
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact Int.ofNat_natAbs_of_nonneg hz
  · have hlt : z < 0 := lt_of_not_ge hz
    have hpos : 1 ≤ z.natAbs := Int.natAbs_pos.mpr hlt.ne
    have hmod : (2 * z.natAbs - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * z.natAbs - 1) / 2 + 1 = z.natAbs := by omega
    simp only [hz, ↓reduceIte, hmod, hdiv]
    have habs := Int.ofNat_natAbs_of_nonpos hlt.le
    omega

@[simp]
lemma intToNat_natToInt (n : ℕ) : intToNat (natToInt n) = n := by
  rw [natToInt_def, intToNat_def]
  by_cases he : n % 2 = 0
  · have hnonneg : (0 : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
    simp only [he, ↓reduceIte, hnonneg, Int.natAbs_natCast]
    omega
  · have hneg : ¬ (0 : ℤ) ≤ -((n / 2 + 1 : ℕ) : ℤ) := by omega
    simp only [he, ↓reduceIte, hneg, Int.natAbs_neg, Int.natAbs_natCast]
    omega

theorem intToNat_injective : Function.Injective intToNat := by
  intro a b h
  have := congrArg natToInt h
  simpa using this

theorem natToInt_injective : Function.Injective natToInt := by
  intro a b h
  have := congrArg intToNat h
  simpa using this

theorem natAbs_le_intToNat (z : ℤ) : z.natAbs ≤ intToNat z := by
  rw [intToNat_def]
  split_ifs with hz
  · omega
  · have hpos : 1 ≤ z.natAbs := Int.natAbs_pos.mpr (lt_of_not_ge hz).ne
    omega

end IntegerZigzag

/-! ### Section 2: Explicit Linear Task-Frontier Instance and Operators -/

/-- Explicit integer-matrix representation of a finite linear task family together with an advice
budget `adviceBudget` ($K$) and retained-state bound `stateBound` ($B$). -/
@[ext] structure LinearTaskFrontierInstance where
  /-- Ambient Euclidean domain dimension $n$. -/
  ambientDim : ℕ
  /-- Advice alphabet size $K$. -/
  adviceBudget : ℕ
  /-- Retained-state dimension threshold $B$. -/
  stateBound : ℕ
  /-- Task codomain dimensions $[r_0, \dots, r_{m-1}]$. -/
  rowDims : List ℕ
  /-- Row-major integer entries across all tasks, concatenated in order $u = 0, \dots, m - 1$. -/
  entries : List ℤ
  deriving DecidableEq, Repr

namespace LinearTaskFrontierInstance

/-- Codomain dimension $r_u$ of task $u \in \mathrm{Fin}\,m$. -/
def rowDimAt (I : LinearTaskFrontierInstance) (u : Fin I.rowDims.length) : ℕ :=
  I.rowDims[u.1]

lemma rowDimAt_def (I : LinearTaskFrontierInstance) (u : Fin I.rowDims.length) :
    I.rowDimAt u = I.rowDims[u.1] := by
  rfl

/-- Starting global row offset $\sum_{v < k} r_v$ of task $k$. -/
def rowOffset (I : LinearTaskFrontierInstance) (k : ℕ) : ℕ :=
  (I.rowDims.take k).sum

lemma rowOffset_def (I : LinearTaskFrontierInstance) (k : ℕ) :
    I.rowOffset k = (I.rowDims.take k).sum := by
  rfl

@[simp]
lemma rowOffset_zero (I : LinearTaskFrontierInstance) : I.rowOffset 0 = 0 := by
  simp [rowOffset]

lemma rowOffset_succ (I : LinearTaskFrontierInstance) {k : ℕ} (hk : k < I.rowDims.length) :
    I.rowOffset (k + 1) = I.rowOffset k + I.rowDims[k] := by
  rw [rowOffset, rowOffset, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.sum_append, List.sum_singleton]

lemma rowOffset_le_of_le (I : LinearTaskFrontierInstance) {a b : ℕ} (hab : a ≤ b) :
    I.rowOffset a ≤ I.rowOffset b := by
  induction hab with
  | refl => exact le_rfl
  | @step c hbc ih =>
    refine ih.trans ?_
    by_cases hc : c < I.rowDims.length
    · rw [I.rowOffset_succ hc]; exact Nat.le_add_right _ _
    · have hge : I.rowDims.length ≤ c := Nat.le_of_not_lt hc
      simp only [rowOffset, List.take_of_length_le hge,
        List.take_of_length_le (Nat.le_succ_of_le hge), le_refl]

lemma rowOffset_length (I : LinearTaskFrontierInstance) :
    I.rowOffset I.rowDims.length = I.rowDims.sum := by
  simp [rowOffset]

/-- Integer matrix $T_u \in \mathbb{Z}^{r_u \times n}$ of task $u$. -/
def taskIntMatrix (I : LinearTaskFrontierInstance) (u : Fin I.rowDims.length) :
    Matrix (Fin (I.rowDimAt u)) (Fin I.ambientDim) ℤ :=
  Matrix.of fun i j ↦
    I.entries.getD ((I.rowOffset u.1 + i.1) * I.ambientDim + j.1) 0

@[simp]
lemma taskIntMatrix_apply (I : LinearTaskFrontierInstance) (u : Fin I.rowDims.length)
    (i : Fin (I.rowDimAt u)) (j : Fin I.ambientDim) :
    I.taskIntMatrix u i j =
      I.entries.getD ((I.rowOffset u.1 + i.1) * I.ambientDim + j.1) 0 := by
  rfl

/-- Real matrix $T_u \in \mathbb{R}^{r_u \times n}$ of task $u$. -/
def taskMatrix (I : LinearTaskFrontierInstance) (u : Fin I.rowDims.length) :
    Matrix (Fin (I.rowDimAt u)) (Fin I.ambientDim) ℝ :=
  (I.taskIntMatrix u).map ((↑) : ℤ → ℝ)

@[simp]
lemma taskMatrix_apply (I : LinearTaskFrontierInstance) (u : Fin I.rowDims.length)
    (i : Fin (I.rowDimAt u)) (j : Fin I.ambientDim) :
    I.taskMatrix u i j =
      (I.entries.getD ((I.rowOffset u.1 + i.1) * I.ambientDim + j.1) 0 : ℝ) := by
  rfl

/-- Linear task operator $T_u : \mathbb{R}^n \to \mathbb{R}^{r_u}$ induced by `taskMatrix I u`. -/
noncomputable def toLinearMaps (I : LinearTaskFrontierInstance) (u : Fin I.rowDims.length) :
    EuclideanSpace ℝ (Fin I.ambientDim) →ₗ[ℝ] EuclideanSpace ℝ (Fin (I.rowDimAt u)) :=
  (I.taskMatrix u).toEuclideanLin

lemma toLinearMaps_def (I : LinearTaskFrontierInstance) (u : Fin I.rowDims.length) :
    I.toLinearMaps u = (I.taskMatrix u).toEuclideanLin := by
  rfl

/-- Well-formedness of an explicit linear task-frontier instance: at least one task, positive
advice budget, and exact entry-list length `rowDims.sum * ambientDim`. -/
def IsWellFormed (I : LinearTaskFrontierInstance) : Prop :=
  1 ≤ I.rowDims.length ∧
    1 ≤ I.adviceBudget ∧
    I.entries.length = I.rowDims.sum * I.ambientDim

lemma isWellFormed_def (I : LinearTaskFrontierInstance) :
    I.IsWellFormed = (1 ≤ I.rowDims.length ∧ 1 ≤ I.adviceBudget ∧
      I.entries.length = I.rowDims.sum * I.ambientDim) := by
  rfl

@[simp]
lemma isWellFormed_iff {I : LinearTaskFrontierInstance} :
    I.IsWellFormed ↔ 1 ≤ I.rowDims.length ∧ 1 ≤ I.adviceBudget ∧
      I.entries.length = I.rowDims.sum * I.ambientDim := Iff.rfl

instance instDecidableIsWellFormed (I : LinearTaskFrontierInstance) : Decidable I.IsWellFormed :=
  inferInstanceAs (Decidable (1 ≤ I.rowDims.length ∧ 1 ≤ I.adviceBudget ∧
    I.entries.length = I.rowDims.sum * I.ambientDim))

/-- Disjoint-coordinate-subspace structural predicate for Corollary 2.5 (`cor:nphard`):
at least two tasks, $0/1$ entries, each row has a unique `1`, and each column has at most one
`1`. -/
def IsDisjointCoord (I : LinearTaskFrontierInstance) : Prop :=
  2 ≤ I.rowDims.length ∧
    (∀ z ∈ I.entries, z = 0 ∨ z = 1) ∧
    (∀ r < I.rowDims.sum,
      (∑ j : Fin I.ambientDim,
        if I.entries.getD (r * I.ambientDim + j.1) 0 = 1 then 1 else 0) = 1) ∧
    (∀ j < I.ambientDim,
      (∑ r ∈ Finset.range I.rowDims.sum,
        if I.entries.getD (r * I.ambientDim + j) 0 = 1 then 1 else 0) ≤ 1)

lemma isDisjointCoord_def (I : LinearTaskFrontierInstance) :
    I.IsDisjointCoord = (2 ≤ I.rowDims.length ∧
      (∀ z ∈ I.entries, z = 0 ∨ z = 1) ∧
      (∀ r < I.rowDims.sum,
        (∑ j : Fin I.ambientDim,
          if I.entries.getD (r * I.ambientDim + j.1) 0 = 1 then 1 else 0) = 1) ∧
      (∀ j < I.ambientDim,
        (∑ r ∈ Finset.range I.rowDims.sum,
          if I.entries.getD (r * I.ambientDim + j) 0 = 1 then 1 else 0) ≤ 1)) := by
  rfl

lemma rowOffset_add_lt (I : LinearTaskFrontierInstance) (u : Fin I.rowDims.length)
    (i : Fin (I.rowDimAt u)) : I.rowOffset u.1 + i.1 < I.rowDims.sum := by
  have hi : i.1 < I.rowDims[u.1] := i.2
  have h1 : I.rowOffset u.1 + I.rowDims[u.1] = I.rowOffset (u.1 + 1) :=
    (I.rowOffset_succ u.2).symm
  have h2 : I.rowOffset (u.1 + 1) ≤ I.rowOffset I.rowDims.length :=
    I.rowOffset_le_of_le u.2
  rw [I.rowOffset_length] at h2
  omega

lemma rowOffset_add_inj (I : LinearTaskFrontierInstance)
    {u₁ u₂ : Fin I.rowDims.length} {i₁ : Fin (I.rowDimAt u₁)} {i₂ : Fin (I.rowDimAt u₂)}
    (h : I.rowOffset u₁.1 + i₁.1 = I.rowOffset u₂.1 + i₂.1) :
    u₁ = u₂ ∧ i₁.1 = i₂.1 := by
  rcases lt_trichotomy u₁.1 u₂.1 with hlt | heq | hgt
  · have hsucc := I.rowOffset_succ u₁.2
    have hle := I.rowOffset_le_of_le (show u₁.1 + 1 ≤ u₂.1 from hlt)
    have hi1 : i₁.1 < I.rowDims[u₁.1] := i₁.2
    omega
  · have hu : u₁ = u₂ := Fin.ext heq
    subst hu
    exact ⟨rfl, by omega⟩
  · have hsucc := I.rowOffset_succ u₂.2
    have hle := I.rowOffset_le_of_le (show u₂.1 + 1 ≤ u₁.1 from hgt)
    have hi2 : i₂.1 < I.rowDims[u₂.1] := i₂.2
    omega

/-- Under `IsWellFormed` and `IsDisjointCoord`, distinct task row spaces are pairwise disjoint
coordinate subspaces and the common core is trivial ($\bot$). -/
theorem IsDisjointCoord.pairwise_disjoint_rowSpace_and_commonCore_eq_bot
    {I : LinearTaskFrontierInstance} (hW : I.IsWellFormed) (hD : I.IsDisjointCoord) :
    Pairwise (fun u v ↦ Disjoint (rowSpace (I.toLinearMaps u)) (rowSpace (I.toLinearMaps v))) ∧
      commonCore I.toLinearMaps = ⊥ := by
  classical
  have hrow_unique : ∀ r < I.rowDims.sum,
      ∃! j : Fin I.ambientDim, I.entries.getD (r * I.ambientDim + j.1) 0 = 1 := by
    intro r hr
    let S : Finset (Fin I.ambientDim) :=
      Finset.univ.filter fun j ↦ I.entries.getD (r * I.ambientDim + j.1) 0 = 1
    have hcard : S.card = 1 := by
      have hsum := hD.2.2.1 r hr
      simpa [S, Finset.sum_boole] using hsum
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    refine ⟨j, ?_, fun j' hj' ↦ ?_⟩
    · have hmem : j ∈ S := hj ▸ Finset.mem_singleton_self j
      exact (Finset.mem_filter.mp hmem).2
    · have hmem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
      rw [hj, Finset.mem_singleton] at hmem
      exact hmem
  let colOf (u : Fin I.rowDims.length) (i : Fin (I.rowDimAt u)) : Fin I.ambientDim :=
    (hrow_unique (I.rowOffset u.1 + i.1) (I.rowOffset_add_lt u i)).choose
  have hcol_one : ∀ u (i : Fin (I.rowDimAt u)),
      I.entries.getD ((I.rowOffset u.1 + i.1) * I.ambientDim + (colOf u i).1) 0 = 1 :=
    fun u i ↦ (hrow_unique (I.rowOffset u.1 + i.1) (I.rowOffset_add_lt u i)).choose_spec.1
  have hcol_zero : ∀ u (i : Fin (I.rowDimAt u)) (j : Fin I.ambientDim), j ≠ colOf u i →
      I.entries.getD ((I.rowOffset u.1 + i.1) * I.ambientDim + j.1) 0 = 0 := by
    intro u i j hjne
    have hidx : (I.rowOffset u.1 + i.1) * I.ambientDim + j.1 < I.entries.length := by
      rw [hW.2.2]
      have h1 := I.rowOffset_add_lt u i
      have h2 := j.2
      nlinarith
    have hmem : I.entries.getD ((I.rowOffset u.1 + i.1) * I.ambientDim + j.1) 0 ∈ I.entries := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact List.getElem_mem hidx
    rcases hD.2.1 _ hmem with h0 | h1
    · exact h0
    · exact absurd
        ((hrow_unique (I.rowOffset u.1 + i.1) (I.rowOffset_add_lt u i)).choose_spec.2 j h1) hjne
  have hcol_inj : ∀ {u₁ u₂ : Fin I.rowDims.length} {i₁ : Fin (I.rowDimAt u₁)}
      {i₂ : Fin (I.rowDimAt u₂)}, colOf u₁ i₁ = colOf u₂ i₂ → u₁ = u₂ ∧ i₁.1 = i₂.1 := by
    intro u₁ u₂ i₁ i₂ heq
    by_contra hne
    have hrne : I.rowOffset u₁.1 + i₁.1 ≠ I.rowOffset u₂.1 + i₂.1 :=
      fun hr ↦ hne (I.rowOffset_add_inj hr)
    let r₁ := I.rowOffset u₁.1 + i₁.1
    let r₂ := I.rowOffset u₂.1 + i₂.1
    let j := colOf u₁ i₁
    have hj_lt : j.1 < I.ambientDim := j.2
    have hr1 : r₁ ∈ Finset.range I.rowDims.sum :=
      Finset.mem_range.mpr (I.rowOffset_add_lt u₁ i₁)
    have hr2 : r₂ ∈ Finset.range I.rowDims.sum :=
      Finset.mem_range.mpr (I.rowOffset_add_lt u₂ i₂)
    have hpair : 2 ≤ ∑ r ∈ Finset.range I.rowDims.sum,
        if I.entries.getD (r * I.ambientDim + j.1) 0 = 1 then 1 else 0 := by
      have hsub : {r₁, r₂} ⊆ Finset.range I.rowDims.sum := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hr1
        · rw [Finset.mem_singleton.mp hx']; exact hr2
      have hsum_pair : ∑ r ∈ ({r₁, r₂} : Finset ℕ),
          (if I.entries.getD (r * I.ambientDim + j.1) 0 = 1 then 1 else 0) = 2 := by
        rw [Finset.sum_pair hrne]
        have h1 : I.entries.getD (r₁ * I.ambientDim + j.1) 0 = 1 := hcol_one u₁ i₁
        have h2 : I.entries.getD (r₂ * I.ambientDim + j.1) 0 = 1 := by
          simpa [j, heq] using hcol_one u₂ i₂
        have ht1 : (if I.entries.getD (r₁ * I.ambientDim + j.1) 0 = 1 then 1 else 0) = 1 := by
          rw [h1]; rfl
        have ht2 : (if I.entries.getD (r₂ * I.ambientDim + j.1) 0 = 1 then 1 else 0) = 1 := by
          rw [h2]; rfl
        change (if I.entries.getD (r₁ * I.ambientDim + j.1) 0 = 1 then 1 else 0) +
          (if I.entries.getD (r₂ * I.ambientDim + j.1) 0 = 1 then 1 else 0) = 2
        rw [ht1, ht2]
      calc 2 = ∑ r ∈ ({r₁, r₂} : Finset ℕ),
            (if I.entries.getD (r * I.ambientDim + j.1) 0 = 1 then 1 else 0) := hsum_pair.symm
        _ ≤ ∑ r ∈ Finset.range I.rowDims.sum,
            (if I.entries.getD (r * I.ambientDim + j.1) 0 = 1 then 1 else 0) :=
          Finset.sum_le_sum_of_subset hsub
    have hle1 := hD.2.2.2 j.1 hj_lt
    omega
  have happly : ∀ u (x : EuclideanSpace ℝ (Fin I.ambientDim)) (i : Fin (I.rowDimAt u)),
      I.toLinearMaps u x i = x (colOf u i) := fun u x i ↦ by
    rw [toLinearMaps_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single (colOf u i)]
    · rw [taskMatrix_apply, hcol_one u i]; simp
    · intro j _ hjne
      rw [taskMatrix_apply, hcol_zero u i j hjne]; simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hrow_supp : ∀ u (x : EuclideanSpace ℝ (Fin I.ambientDim)),
      x ∈ rowSpace (I.toLinearMaps u) →
      ∀ j : Fin I.ambientDim, (∀ i : Fin (I.rowDimAt u), colOf u i ≠ j) → x j = 0 := by
    intro u x hx j hj
    rw [rowSpace_def, Submodule.mem_orthogonal] at hx
    let e_j : EuclideanSpace ℝ (Fin I.ambientDim) := EuclideanSpace.single j 1
    have hker : e_j ∈ LinearMap.ker (I.toLinearMaps u) := by
      rw [LinearMap.mem_ker]
      ext i
      rw [happly u e_j i]
      simp [e_j, (hj i).symm]
    have hinn := hx e_j hker
    simpa [e_j, EuclideanSpace.inner_single_left] using hinn
  have hpair : Pairwise fun u v ↦
      Disjoint (rowSpace (I.toLinearMaps u)) (rowSpace (I.toLinearMaps v)) := by
    intro u v huv
    rw [Submodule.disjoint_def]
    intro x hxu hxv
    ext j
    by_cases hex : ∃ i : Fin (I.rowDimAt u), colOf u i = j
    · obtain ⟨i, hi⟩ := hex
      refine hrow_supp v x hxv j fun i' hi' ↦ ?_
      exact huv (hcol_inj (hi'.trans hi.symm)).1.symm
    · push Not at hex
      exact hrow_supp u x hxu j hex
  refine ⟨hpair, le_antisymm ?_ bot_le⟩
  have h1 : 1 < I.rowDims.length := hD.1
  have h0 : 0 < I.rowDims.length := by omega
  have hne01 : (⟨0, h0⟩ : Fin I.rowDims.length) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
  have hdisj := hpair hne01
  rw [commonCore_def]
  calc ⨅ u, rowSpace (I.toLinearMaps u)
      ≤ rowSpace (I.toLinearMaps ⟨0, h0⟩) ⊓ rowSpace (I.toLinearMaps ⟨1, h1⟩) :=
        le_inf (iInf_le _ _) (iInf_le _ _)
    _ = ⊥ := hdisj.eq_bot

/-! ### Section 3: Flattened Nat-List Encodings and Decision Languages -/

/-- Prefix-free flattened `List ℕ` representation of `I : LinearTaskFrontierInstance`:
`[ambientDim, adviceBudget, stateBound, rowDims.length] ++ rowDims ++ entries.map intToNat`. -/
def toNatList (I : LinearTaskFrontierInstance) : List ℕ :=
  [I.ambientDim, I.adviceBudget, I.stateBound, I.rowDims.length] ++
    I.rowDims ++ I.entries.map intToNat

lemma toNatList_def (I : LinearTaskFrontierInstance) :
    I.toNatList = [I.ambientDim, I.adviceBudget, I.stateBound, I.rowDims.length] ++
      I.rowDims ++ I.entries.map intToNat := by
  rfl

theorem toNatList_injective : Function.Injective toNatList := by
  intro I₁ I₂ h
  have h0 : I₁.ambientDim = I₂.ambientDim := by
    simpa [toNatList] using congrArg (fun xs : List ℕ ↦ xs.getD 0 0) h
  have h1 : I₁.adviceBudget = I₂.adviceBudget := by
    simpa [toNatList] using congrArg (fun xs : List ℕ ↦ xs.getD 1 0) h
  have h2 : I₁.stateBound = I₂.stateBound := by
    simpa [toNatList] using congrArg (fun xs : List ℕ ↦ xs.getD 2 0) h
  have h3 : I₁.rowDims.length = I₂.rowDims.length := by
    simpa [toNatList] using congrArg (fun xs : List ℕ ↦ xs.getD 3 0) h
  have hdrop : I₁.rowDims ++ I₁.entries.map intToNat =
      I₂.rowDims ++ I₂.entries.map intToNat := by
    simpa [toNatList, List.append_assoc] using congrArg (List.drop 4) h
  obtain ⟨hr, he_map⟩ := (List.append_inj hdrop h3)
  have he : I₁.entries = I₂.entries :=
    (List.map_injective_iff.mpr intToNat_injective) he_map
  exact LinearTaskFrontierInstance.ext h0 h1 h2 hr he

end LinearTaskFrontierInstance

/-- Compact binary encoding of `LinearTaskFrontierInstance` via `encodeBinaryNatList`. -/
def encodeBinaryTaskFrontier (I : LinearTaskFrontierInstance) : List Bool :=
  encodeBinaryNatList I.toNatList

lemma encodeBinaryTaskFrontier_def (I : LinearTaskFrontierInstance) :
    encodeBinaryTaskFrontier I = encodeBinaryNatList I.toNatList := by
  rfl

/-- Unary encoding of `LinearTaskFrontierInstance` via `encodeUnaryNatList`, used for strong
$\mathrm{NP}$-hardness and strong $\mathrm{NP}$-completeness. -/
def encodeUnaryTaskFrontier (I : LinearTaskFrontierInstance) : List Bool :=
  encodeUnaryNatList I.toNatList

lemma encodeUnaryTaskFrontier_def (I : LinearTaskFrontierInstance) :
    encodeUnaryTaskFrontier I = encodeUnaryNatList I.toNatList := by
  rfl

theorem encodeBinaryTaskFrontier_injective :
    Function.Injective encodeBinaryTaskFrontier :=
  encodeBinaryNatList_injective.comp LinearTaskFrontierInstance.toNatList_injective

theorem encodeUnaryTaskFrontier_injective :
    Function.Injective encodeUnaryTaskFrontier :=
  encodeUnaryNatList_injective.comp LinearTaskFrontierInstance.toNatList_injective

/-- Decision language for exact task-frontier feasibility ($p^*(K) \le B$) on explicitly
represented linear task families. -/
def exactTaskFrontierLanguage : Set LinearTaskFrontierInstance :=
  { I | I.IsWellFormed ∧ exactFrontier I.toLinearMaps I.adviceBudget ≤ I.stateBound }

lemma exactTaskFrontierLanguage_def :
    exactTaskFrontierLanguage =
      { I : LinearTaskFrontierInstance |
        I.IsWellFormed ∧ exactFrontier I.toLinearMaps I.adviceBudget ≤ I.stateBound } := by
  rfl

@[simp]
lemma mem_exactTaskFrontierLanguage_iff {I : LinearTaskFrontierInstance} :
    I ∈ exactTaskFrontierLanguage ↔
      I.IsWellFormed ∧ exactFrontier I.toLinearMaps I.adviceBudget ≤ I.stateBound := by
  rfl

/-- Restricted exact task-frontier decision language where task row spaces are pairwise disjoint
coordinate subspaces with trivial common core (`cor:nphard`). -/
def disjointCoordTaskFrontierLanguage : Set LinearTaskFrontierInstance :=
  { I | I.IsWellFormed ∧ I.IsDisjointCoord ∧
    exactFrontier I.toLinearMaps I.adviceBudget ≤ I.stateBound }

lemma disjointCoordTaskFrontierLanguage_def :
    disjointCoordTaskFrontierLanguage =
      { I : LinearTaskFrontierInstance | I.IsWellFormed ∧ I.IsDisjointCoord ∧
        exactFrontier I.toLinearMaps I.adviceBudget ≤ I.stateBound } := by
  rfl

@[simp]
lemma mem_disjointCoordTaskFrontierLanguage_iff {I : LinearTaskFrontierInstance} :
    I ∈ disjointCoordTaskFrontierLanguage ↔
      I.IsWellFormed ∧ I.IsDisjointCoord ∧
        exactFrontier I.toLinearMaps I.adviceBudget ≤ I.stateBound := by
  rfl

/-- Decision language for $\varepsilon$-approximate task-frontier feasibility ($p^*_{K,\varepsilon}
\le B$) for Corollary 2.9 (`cor:approxhard`). -/
def approxTaskFrontierLanguage (ε : ℝ) : Set LinearTaskFrontierInstance :=
  { I | I.IsWellFormed ∧ approxFrontier I.toLinearMaps I.adviceBudget ε ≤ I.stateBound }

lemma approxTaskFrontierLanguage_def (ε : ℝ) :
    approxTaskFrontierLanguage ε =
      { I : LinearTaskFrontierInstance |
        I.IsWellFormed ∧ approxFrontier I.toLinearMaps I.adviceBudget ε ≤ I.stateBound } := by
  rfl

@[simp]
lemma mem_approxTaskFrontierLanguage_iff {ε : ℝ} {I : LinearTaskFrontierInstance} :
    I ∈ approxTaskFrontierLanguage ε ↔
      I.IsWellFormed ∧ approxFrontier I.toLinearMaps I.adviceBudget ε ≤ I.stateBound := by
  rfl

/-! ### Section 4: Concrete Yes/No Witnesses and Non-Vacuity -/

/-- Canonical positive witness: $m = 2$ disjoint unit coordinate tasks on $\mathbb{R}^2$,
$K = 2$, $B = 1$ ($p^*(2) = 1 \le 1$). -/
def yesWitnessTaskFrontier : LinearTaskFrontierInstance :=
  ⟨2, 2, 1, [1, 1], [1, 0, 0, 1]⟩

/-- Canonical negative witness: $m = 2$ disjoint unit coordinate tasks on $\mathbb{R}^2$,
$K = 1$, $B = 1$ ($p^*(1) = 2 > 1$). -/
def noWitnessTaskFrontier : LinearTaskFrontierInstance :=
  ⟨2, 1, 1, [1, 1], [1, 0, 0, 1]⟩

theorem yesWitnessTaskFrontier_isWellFormed : yesWitnessTaskFrontier.IsWellFormed := by
  decide

theorem noWitnessTaskFrontier_isWellFormed : noWitnessTaskFrontier.IsWellFormed := by
  decide

theorem yesWitnessTaskFrontier_isDisjointCoord : yesWitnessTaskFrontier.IsDisjointCoord := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro r hr
    change r < 2 at hr
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> decide
  · intro j hj
    change j < 2 at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide

theorem noWitnessTaskFrontier_isDisjointCoord : noWitnessTaskFrontier.IsDisjointCoord := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro r hr
    change r < 2 at hr
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> decide
  · intro j hj
    change j < 2 at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide

private lemma yesWitness_exactFrontier_le_one :
    exactFrontier yesWitnessTaskFrontier.toLinearMaps 2 ≤ 1 := by
  rw [exactFrontier_le_iff yesWitnessTaskFrontier.toLinearMaps (by decide), hasExactRecovery_def]
  let φ : Fin 2 → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 1) :=
    fun j x ↦ WithLp.toLp 2 (fun _ ↦ x.1 j)
  let ψ : ∀ u : Fin yesWitnessTaskFrontier.rowDims.length,
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (yesWitnessTaskFrontier.rowDimAt u)) :=
    fun _ z ↦ WithLp.toLp 2 (fun _ ↦ z 0)
  have hφ : ∀ j, Continuous (φ j) := fun j ↦
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
        continuous_subtype_val)
  have hψ : ∀ u, Continuous (ψ u) := fun _ ↦
    (PiLp.continuous_toLp (p := 2) (β := fun _ ↦ ℝ)).comp
      (continuous_pi fun _ ↦ PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  refine ⟨fun u ↦ ⟨u.1, u.2⟩, φ, ψ, hφ, hψ, fun u x ↦ ?_⟩
  ext i
  rcases u with ⟨u, hu⟩
  rcases i with ⟨i, hi⟩
  change u < 2 at hu
  have hi0 : i = 0 := by
    have : i < 1 := by
      rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> exact hi
    omega
  subst hi0
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
  · change x.1 ⟨0, by decide⟩ = (yesWitnessTaskFrontier.toLinearMaps ⟨0, hu⟩ x.1) ⟨0, hi⟩
    rw [LinearTaskFrontierInstance.toLinearMaps_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, LinearTaskFrontierInstance.taskMatrix_apply]
    symm
    rw [Finset.sum_eq_single ⟨0, by decide⟩]
    · simp [yesWitnessTaskFrontier, LinearTaskFrontierInstance.rowOffset]
    · intro j _ hjne
      have hj1 : j.1 = 1 := by
        have hlt : j.1 < 2 := j.2
        have h0 : j.1 ≠ 0 := fun h ↦ hjne (Fin.ext h)
        omega
      simp [yesWitnessTaskFrontier, LinearTaskFrontierInstance.rowOffset, hj1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · change x.1 ⟨1, by decide⟩ = (yesWitnessTaskFrontier.toLinearMaps ⟨1, hu⟩ x.1) ⟨0, hi⟩
    rw [LinearTaskFrontierInstance.toLinearMaps_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, LinearTaskFrontierInstance.taskMatrix_apply]
    symm
    rw [Finset.sum_eq_single ⟨1, by decide⟩]
    · simp [yesWitnessTaskFrontier, LinearTaskFrontierInstance.rowOffset]
    · intro j _ hjne
      have hj0 : j.1 = 0 := by
        have hlt : j.1 < 2 := j.2
        have h1 : j.1 ≠ 1 := fun h ↦ hjne (Fin.ext h)
        omega
      simp [yesWitnessTaskFrontier, LinearTaskFrontierInstance.rowOffset, hj0]
    · intro hm; exact absurd (Finset.mem_univ _) hm

theorem yesWitnessTaskFrontier_mem :
    yesWitnessTaskFrontier ∈ disjointCoordTaskFrontierLanguage ∧
      yesWitnessTaskFrontier ∈ exactTaskFrontierLanguage := by
  refine ⟨⟨yesWitnessTaskFrontier_isWellFormed, yesWitnessTaskFrontier_isDisjointCoord, ?_⟩,
    ⟨yesWitnessTaskFrontier_isWellFormed, ?_⟩⟩
  · exact yesWitness_exactFrontier_le_one
  · exact yesWitness_exactFrontier_le_one

private lemma noWitness_one_lt_exactFrontier :
    1 < exactFrontier noWitnessTaskFrontier.toLinearMaps 1 := by
  by_contra! hle
  obtain ⟨P, hcard, hrank⟩ :=
    (exactFrontier_le_iff_finpartition noWitnessTaskFrontier.toLinearMaps (by decide)).mp hle
  have hP1 : P.parts.card ≤ 1 := hcard
  let u₀ : Fin noWitnessTaskFrontier.rowDims.length := ⟨0, by decide⟩
  let u₁ : Fin noWitnessTaskFrontier.rowDims.length := ⟨1, by decide⟩
  obtain ⟨C, hC, h0C⟩ := P.exists_mem (Finset.mem_univ u₀)
  obtain ⟨C', hC', h1C'⟩ := P.exists_mem (Finset.mem_univ u₁)
  have hCC' : C = C' := by
    by_contra hne
    have h2 : 2 ≤ P.parts.card :=
      Finset.one_lt_card.mpr ⟨C, hC, C', hC', hne⟩
    omega
  subst hCC'
  have hfull : C = Finset.univ := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, iff_true]
    change u < 2 at hu
    rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
    · exact h0C
    · exact h1C'
  have hrC := hrank C hC
  rw [hfull] at hrC
  have hrank2 : stackedRank noWitnessTaskFrontier.toLinearMaps Finset.univ = 2 := by
    have eval0 : ∀ x : EuclideanSpace ℝ (Fin noWitnessTaskFrontier.ambientDim),
        (noWitnessTaskFrontier.toLinearMaps u₀ x) ⟨0, by decide⟩ = x ⟨0, by decide⟩ := by
      intro x
      rw [LinearTaskFrontierInstance.toLinearMaps_def]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp, LinearTaskFrontierInstance.taskMatrix_apply]
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · simp [u₀, noWitnessTaskFrontier, LinearTaskFrontierInstance.rowOffset]
      · intro j _ hjne
        have hj1 : j.1 = 1 := by
          have hlt : j.1 < 2 := j.2
          have h0 : j.1 ≠ 0 := fun h ↦ hjne (Fin.ext h)
          omega
        simp [u₀, noWitnessTaskFrontier, LinearTaskFrontierInstance.rowOffset, hj1]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have eval1 : ∀ x : EuclideanSpace ℝ (Fin noWitnessTaskFrontier.ambientDim),
        (noWitnessTaskFrontier.toLinearMaps u₁ x) ⟨0, by decide⟩ = x ⟨1, by decide⟩ := by
      intro x
      rw [LinearTaskFrontierInstance.toLinearMaps_def]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp, LinearTaskFrontierInstance.taskMatrix_apply]
      rw [Finset.sum_eq_single ⟨1, by decide⟩]
      · simp [u₁, noWitnessTaskFrontier, LinearTaskFrontierInstance.rowOffset]
      · intro j _ hjne
        have hj0 : j.1 = 0 := by
          have hlt : j.1 < 2 := j.2
          have h1 : j.1 ≠ 1 := fun h ↦ hjne (Fin.ext h)
          omega
        simp [u₁, noWitnessTaskFrontier, LinearTaskFrontierInstance.rowOffset, hj0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hinj : Function.Injective
        (stackedOp noWitnessTaskFrontier.toLinearMaps Finset.univ) := by
      intro x y hxy
      ext ⟨j, hj⟩
      change j < 2 at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have h0 := congrArg (fun z ↦ z ⟨u₀, Finset.mem_univ _⟩) hxy
        rw [stackedOp_apply, stackedOp_apply] at h0
        have h0' := congrArg (fun w ↦ w ⟨0, by decide⟩) h0
        simpa [eval0] using h0'
      · have h1 := congrArg (fun z ↦ z ⟨u₁, Finset.mem_univ _⟩) hxy
        rw [stackedOp_apply, stackedOp_apply] at h1
        have h1' := congrArg (fun w ↦ w ⟨0, by decide⟩) h1
        simpa [eval1] using h1'
    rw [stackedRank_def, taskRank_def]
    have hker : LinearMap.ker (stackedOp noWitnessTaskFrontier.toLinearMaps Finset.univ) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hdim := LinearMap.finrank_range_add_finrank_ker
      (stackedOp noWitnessTaskFrontier.toLinearMaps Finset.univ)
    rw [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hdim
    exact hdim
  omega

theorem noWitnessTaskFrontier_not_mem :
    noWitnessTaskFrontier ∉ exactTaskFrontierLanguage ∧
      noWitnessTaskFrontier ∉ disjointCoordTaskFrontierLanguage := by
  have hgt := noWitness_one_lt_exactFrontier
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.2; change exactFrontier noWitnessTaskFrontier.toLinearMaps 1 ≤ 1 at this; omega
  · have := h.2.2; change exactFrontier noWitnessTaskFrontier.toLinearMaps 1 ≤ 1 at this; omega

end Papers.arxiv_2609_21523
