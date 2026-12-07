module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Demin and Fabrice Rouillier,
   "Fast Rational Univariate Representation via Gaussian Elimination", arXiv:2607.06397 (v2),
   https://arxiv.org/abs/2607.06397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Incremental Row-Echelon Decomposition, Algorithm 2, and Delayed Modular Reduction

This file formalizes Section 4.2 of Demin and Rouillier,
*Fast Rational Univariate Representation via Gaussian Elimination* (`arXiv:2607.06397v2`),
covering the incremental LU / row-echelon decomposition used to find the first linear dependence
among a sequence of vectors $v(1), v(T), v(T^2), \dots \in k^D$, the incremental update
procedure (Algorithm 2), the single-matrix packed storage of the factors $L^{(i)}$ and $U^{(i)}$,
and the 64-bit integer accumulation bound for delayed modular reduction over 28-bit primes.

## Main declarations

* `Papers.arxiv_2607_06397.prefixRowMatrix`,
  `Papers.arxiv_2607_06397.IsLowerTriangularNonzeroDiag`,
  `Papers.arxiv_2607_06397.IsMonicPivotEchelon`,
  `Papers.arxiv_2607_06397.IsMonicPivotEchelon.injective_pivot`,
  `Papers.arxiv_2607_06397.IsMonicPivotEchelon.le_dim`,
  `Papers.arxiv_2607_06397.IsMonicPivotEchelon.linearIndependent_rows`: matrix $V^{(i)}$,
  lower-triangular nonzero-diagonal predicate on $L^{(i)}$, and monic pivot-echelon predicate
  on $U^{(i)}$ (with pivot injectivity, $i \le D$, and linear independence of rows).
* `Papers.arxiv_2607_06397.IsIncrementalEchelonDecomp`,
  `Papers.arxiv_2607_06397.IsIncrementalEchelonDecomp.linearIndependent_prefix`,
  `Papers.arxiv_2607_06397.IsIncrementalEchelonDecomp.span_range_eq`,
  `Papers.arxiv_2607_06397.isIncrementalEchelonDecomp_one_of_unit`: decomposition invariant
  $L^{(i)} V^{(i)} = U^{(i)}$, linear independence and span equality of the first $i$ vectors,
  and base case $i = 1$ when $v(0) = e_{p_0}$.
* `Papers.arxiv_2607_06397.alg2ReducedVec`, `Papers.arxiv_2607_06397.alg2RelationCoeffs`,
  `Papers.arxiv_2607_06397.alg2ReducedVec_zero`,
  `Papers.arxiv_2607_06397.alg2RelationCoeffs_zero`,
  `Papers.arxiv_2607_06397.alg2ReducedVec_eq_sum_add`,
  `Papers.arxiv_2607_06397.alg2ReducedVec_pivot_eq_zero`,
  `Papers.arxiv_2607_06397.IsIncrementalEchelonDecomp.alg2ReducedVec_eq_zero_iff_mem_span`:
  Algorithm 2 Steps 1–2 reduction, zero-vector vanishing, relation/pivot invariants, and general
  span characterization.
* `Papers.arxiv_2607_06397.alg2_dependence_of_reducedVec_eq_zero`,
  `Papers.arxiv_2607_06397.alg2_reducedVec_eq_zero_iff_mem_span`,
  `Papers.arxiv_2607_06397.alg2RelationCoeffs_unique`: Step 3 monic linear dependence when
  $r = 0$, span equivalence, and uniqueness of the relation coefficients.
* `Papers.arxiv_2607_06397.alg2NewPivot`, `Papers.arxiv_2607_06397.alg2UpdatePivot`,
  `Papers.arxiv_2607_06397.alg2UpdateU`, `Papers.arxiv_2607_06397.alg2UpdateL`,
  `Papers.arxiv_2607_06397.isIncrementalEchelonDecomp_alg2Update`: Steps 4–5 update and
  soundness when $r \neq 0$.
* `Papers.arxiv_2607_06397.nilpotentEchelonSeq`,
  `Papers.arxiv_2607_06397.alg2RelationCoeffs_eq_zero_of_nilpotent`: concrete nilpotent
  counterexample to the *"not all zero"* output remark on $(c_0, \dots, c_{i-1})$ in Algorithm 2.
* `Papers.arxiv_2607_06397.packEchelonLU`, `Papers.arxiv_2607_06397.unpackEchelonL`,
  `Papers.arxiv_2607_06397.unpackEchelonU`,
  `Papers.arxiv_2607_06397.unpackEchelonL_packEchelonLU`,
  `Papers.arxiv_2607_06397.unpackEchelonU_packEchelonLU`,
  `Papers.arxiv_2607_06397.card_packed_echelon_entries`: lossless packed $i \times D$
  storage of $(L^{(i)}, U^{(i)})$.
* `Papers.arxiv_2607_06397.delayed_axpy_accum_lt_two_pow_63`,
  `Papers.arxiv_2607_06397.delayed_axpy_accum_lt_two_pow_64`,
  `Papers.arxiv_2607_06397.delayed_axpy_accum_zmod_eq`: overflow-free 64-bit accumulation
  for $N \le 2^7$ unreduced products modulo a 28-bit prime $p \le 2^{28}$.

## Source correspondence

* Section 4.2, Eq. (2) (ll. 259–265) & base case (ll. 303–310):
  `Papers.arxiv_2607_06397.prefixRowMatrix`,
  `Papers.arxiv_2607_06397.IsLowerTriangularNonzeroDiag`,
  `Papers.arxiv_2607_06397.IsMonicPivotEchelon`,
  `Papers.arxiv_2607_06397.IsIncrementalEchelonDecomp`,
  `Papers.arxiv_2607_06397.IsIncrementalEchelonDecomp.linearIndependent_prefix`,
  `Papers.arxiv_2607_06397.IsIncrementalEchelonDecomp.span_range_eq`,
  `Papers.arxiv_2607_06397.isIncrementalEchelonDecomp_one_of_unit`.
* Section 4.2, Algorithm 2 (ll. 266–301):
  `Papers.arxiv_2607_06397.alg2ReducedVec`, `Papers.arxiv_2607_06397.alg2RelationCoeffs`,
  `Papers.arxiv_2607_06397.alg2ReducedVec_zero`,
  `Papers.arxiv_2607_06397.alg2RelationCoeffs_zero`,
  `Papers.arxiv_2607_06397.alg2ReducedVec_eq_sum_add`,
  `Papers.arxiv_2607_06397.alg2ReducedVec_pivot_eq_zero`,
  `Papers.arxiv_2607_06397.IsIncrementalEchelonDecomp.alg2ReducedVec_eq_zero_iff_mem_span`,
  `Papers.arxiv_2607_06397.alg2_dependence_of_reducedVec_eq_zero`,
  `Papers.arxiv_2607_06397.alg2_reducedVec_eq_zero_iff_mem_span`,
  `Papers.arxiv_2607_06397.alg2RelationCoeffs_unique`,
  `Papers.arxiv_2607_06397.alg2UpdateL`, `Papers.arxiv_2607_06397.alg2UpdateU`,
  `Papers.arxiv_2607_06397.alg2UpdatePivot`,
  `Papers.arxiv_2607_06397.isIncrementalEchelonDecomp_alg2Update`,
  `Papers.arxiv_2607_06397.nilpotentEchelonSeq`,
  `Papers.arxiv_2607_06397.alg2RelationCoeffs_eq_zero_of_nilpotent`.
* Section 4.2, Packed matrix (l. 313) & delayed modular reduction (ll. 315–318):
  `Papers.arxiv_2607_06397.packEchelonLU`, `Papers.arxiv_2607_06397.unpackEchelonL`,
  `Papers.arxiv_2607_06397.unpackEchelonU`,
  `Papers.arxiv_2607_06397.unpackEchelonL_packEchelonLU`,
  `Papers.arxiv_2607_06397.unpackEchelonU_packEchelonLU`,
  `Papers.arxiv_2607_06397.card_packed_echelon_entries`,
  `Papers.arxiv_2607_06397.delayed_axpy_accum_lt_two_pow_63`,
  `Papers.arxiv_2607_06397.delayed_axpy_accum_lt_two_pow_64`,
  `Papers.arxiv_2607_06397.delayed_axpy_accum_zmod_eq`.
-/

public section

namespace Papers.arxiv_2607_06397

/-! ### 1. Equation (2): Incremental LU / Row-Echelon Decomposition -/

section PrefixRowMatrix

variable {D : ℕ} {k : Type*}

/-- The $i \times D$ matrix $V^{(i)}$ whose rows are the first $i$ vectors
$v(0), \dots, v(i-1)$ of a sequence $v : \mathbb{N} \to (\mathrm{Fin}\ D \to k)$. -/
def prefixRowMatrix (v : ℕ → (Fin D → k)) (i : ℕ) : Matrix (Fin i) (Fin D) k :=
  fun r c ↦ v r.1 c

lemma prefixRowMatrix_def (v : ℕ → (Fin D → k)) (i : ℕ) :
    prefixRowMatrix v i = fun r c ↦ v r.1 c := by rfl

@[simp, grind =]
lemma prefixRowMatrix_apply (v : ℕ → (Fin D → k)) (i : ℕ) (r : Fin i) (c : Fin D) :
    prefixRowMatrix v i r c = v r.1 c := by rfl

@[simp]
lemma prefixRowMatrix_row (v : ℕ → (Fin D → k)) (i : ℕ) (r : Fin i) :
    prefixRowMatrix v i r = v r.1 := by rfl

end PrefixRowMatrix

section EchelonPredicates

variable {i D : ℕ} {k : Type*}

/-- An $i \times i$ matrix $L$ is lower triangular with nonzero diagonal if all entries strictly
above the diagonal vanish and every diagonal entry is nonzero. -/
def IsLowerTriangularNonzeroDiag [Zero k] (L : Matrix (Fin i) (Fin i) k) : Prop :=
  (∀ r c : Fin i, r < c → L r c = 0) ∧ (∀ r : Fin i, L r r ≠ 0)

lemma isLowerTriangularNonzeroDiag_def [Zero k] (L : Matrix (Fin i) (Fin i) k) :
    IsLowerTriangularNonzeroDiag L =
      ((∀ r c : Fin i, r < c → L r c = 0) ∧ (∀ r : Fin i, L r r ≠ 0)) := by rfl

@[simp, grind =]
lemma isLowerTriangularNonzeroDiag_iff [Zero k] (L : Matrix (Fin i) (Fin i) k) :
    IsLowerTriangularNonzeroDiag L ↔
      (∀ r c : Fin i, r < c → L r c = 0) ∧ (∀ r : Fin i, L r r ≠ 0) := Iff.rfl

lemma IsLowerTriangularNonzeroDiag.eq_zero_of_lt [Zero k] {L : Matrix (Fin i) (Fin i) k}
    (hL : IsLowerTriangularNonzeroDiag L) {r c : Fin i} (hrc : r < c) : L r c = 0 :=
  hL.1 r c hrc

lemma IsLowerTriangularNonzeroDiag.diag_ne_zero [Zero k] {L : Matrix (Fin i) (Fin i) k}
    (hL : IsLowerTriangularNonzeroDiag L) (r : Fin i) : L r r ≠ 0 :=
  hL.2 r

/-- An $i \times D$ matrix $U$ is in monic pivot-echelon form with pivot column map
`pivot : Fin i → Fin D` if:
1. Every row $r$ has unit entry $U_{r, \mathrm{pivot}(r)} = 1$ at its pivot column;
2. Every row $r$ has zero entries at all previous pivot columns $\mathrm{pivot}(s)$ for $s < r$;
3. Every row $r$ has zero entries in all columns strictly to the left of $\mathrm{pivot}(r)$. -/
def IsMonicPivotEchelon [Zero k] [One k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) : Prop :=
  (∀ r : Fin i, U r (pivot r) = 1) ∧
    (∀ r s : Fin i, s < r → U r (pivot s) = 0) ∧
    (∀ r : Fin i, ∀ c : Fin D, c < pivot r → U r c = 0)

lemma isMonicPivotEchelon_def [Zero k] [One k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) :
    IsMonicPivotEchelon U pivot =
      ((∀ r : Fin i, U r (pivot r) = 1) ∧
        (∀ r s : Fin i, s < r → U r (pivot s) = 0) ∧
        (∀ r : Fin i, ∀ c : Fin D, c < pivot r → U r c = 0)) := by rfl

@[simp, grind =]
lemma isMonicPivotEchelon_iff [Zero k] [One k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) :
    IsMonicPivotEchelon U pivot ↔
      (∀ r : Fin i, U r (pivot r) = 1) ∧
        (∀ r s : Fin i, s < r → U r (pivot s) = 0) ∧
        (∀ r : Fin i, ∀ c : Fin D, c < pivot r → U r c = 0) := Iff.rfl

lemma IsMonicPivotEchelon.pivot_eq_one [Zero k] [One k]
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hU : IsMonicPivotEchelon U pivot) (r : Fin i) : U r (pivot r) = 1 :=
  hU.1 r

lemma IsMonicPivotEchelon.eq_zero_of_lt_row [Zero k] [One k]
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hU : IsMonicPivotEchelon U pivot) {r s : Fin i} (hsr : s < r) : U r (pivot s) = 0 :=
  hU.2.1 r s hsr

lemma IsMonicPivotEchelon.eq_zero_of_lt_pivot [Zero k] [One k]
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hU : IsMonicPivotEchelon U pivot) (r : Fin i) {c : Fin D} (hc : c < pivot r) : U r c = 0 :=
  hU.2.2 r c hc

/-- In a monic pivot-echelon matrix over a nontrivial type with `0 ≠ 1`, the pivot column map
`pivot : Fin i → Fin D` is injective. -/
theorem IsMonicPivotEchelon.injective_pivot [Zero k] [One k] [NeZero (1 : k)]
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hU : IsMonicPivotEchelon U pivot) : Function.Injective pivot := by
  intro r s hrs
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · have h0 : U s (pivot r) = 0 := hU.eq_zero_of_lt_row hlt
    rw [hrs, hU.pivot_eq_one s] at h0
    exact False.elim (one_ne_zero h0)
  · rfl
  · have h0 : U r (pivot s) = 0 := hU.eq_zero_of_lt_row hgt
    rw [← hrs, hU.pivot_eq_one r] at h0
    exact False.elim (one_ne_zero h0)

/-- If an $i \times D$ matrix is in monic pivot-echelon form over a type with `0 ≠ 1`, then the
number of rows satisfies $i \le D$. -/
theorem IsMonicPivotEchelon.le_dim [Zero k] [One k] [NeZero (1 : k)]
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hU : IsMonicPivotEchelon U pivot) : i ≤ D := by
  simpa using Fintype.card_le_of_injective pivot hU.injective_pivot

end EchelonPredicates

section EchelonLinearAlgebra

variable {i D : ℕ} {k : Type*}

/-- If $U$ is in monic pivot-echelon form and a linear combination $\sum_r c_r U_r$ vanishes at
every pivot column $\mathrm{pivot}(s)$, then every coefficient $c_r$ vanishes. -/
lemma IsMonicPivotEchelon.coeff_eq_zero_of_eval_pivot_eq_zero [Semiring k]
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hU : IsMonicPivotEchelon U pivot) {c : Fin i → k}
    (heval : ∀ s : Fin i, (∑ r : Fin i, c r • U r) (pivot s) = 0) : c = 0 := by
  ext s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    have hs := heval s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at hs
    have hrest : ∑ r ∈ Finset.univ.erase s, c r * U r (pivot s) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hr) with hlt | hgt
      · simp [ih r hlt]
      · simp [hU.eq_zero_of_lt_row hgt]
    rw [hrest, add_zero, hU.pivot_eq_one s, mul_one] at hs
    exact hs

/-- If $U$ is in monic pivot-echelon form, any vector in the row span of $U$ that vanishes at all
pivot columns $\mathrm{pivot}(s)$ is the zero vector. -/
theorem IsMonicPivotEchelon.eq_zero_of_mem_span_of_eval_pivot_eq_zero [Semiring k]
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hU : IsMonicPivotEchelon U pivot) {w : Fin D → k}
    (hw : w ∈ Submodule.span k (Set.range U))
    (heval : ∀ s : Fin i, w (pivot s) = 0) : w = 0 := by
  rcases (Submodule.mem_span_range_iff_exists_fun k).mp hw with ⟨c, rfl⟩
  simp [hU.coeff_eq_zero_of_eval_pivot_eq_zero heval]

/-- The rows of a matrix $U$ in monic pivot-echelon form are linearly independent over any field
(and more generally any ring). -/
theorem IsMonicPivotEchelon.linearIndependent_rows [Ring k]
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hU : IsMonicPivotEchelon U pivot) : LinearIndependent k U := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have heval : ∀ s : Fin i, (∑ r : Fin i, c r • U r) (pivot s) = 0 :=
    fun s ↦ congrFun hc (pivot s)
  exact congrFun (hU.coeff_eq_zero_of_eval_pivot_eq_zero heval)

end EchelonLinearAlgebra

section IncrementalDecomp

variable {i D : ℕ} {k : Type*}

/-- The incremental LU / row-echelon decomposition predicate for Equation (2) of Section 4.2:
$L V^{(i)} = U$, where $L \in k^{i \times i}$ is lower triangular with nonzero diagonal and
$U \in k^{i \times D}$ is in monic pivot-echelon form with respect to `pivot`. -/
structure IsIncrementalEchelonDecomp [CommRing k]
    (v : ℕ → (Fin D → k)) (L : Matrix (Fin i) (Fin i) k)
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) : Prop where
  /-- Matrix equation $L V^{(i)} = U$. -/
  mul_prefixRowMatrix : L * prefixRowMatrix v i = U
  /-- $L$ is lower triangular with nonzero diagonal entries. -/
  isLowerTriangularNonzeroDiag : IsLowerTriangularNonzeroDiag L
  /-- $U$ is in monic pivot-echelon form with respect to `pivot`. -/
  isMonicPivotEchelon : IsMonicPivotEchelon U pivot

@[simp, grind =]
lemma isIncrementalEchelonDecomp_iff [CommRing k]
    (v : ℕ → (Fin D → k)) (L : Matrix (Fin i) (Fin i) k)
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) :
    IsIncrementalEchelonDecomp v L U pivot ↔
      L * prefixRowMatrix v i = U ∧
        IsLowerTriangularNonzeroDiag L ∧ IsMonicPivotEchelon U pivot :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

lemma isIncrementalEchelonDecomp_def [CommRing k]
    (v : ℕ → (Fin D → k)) (L : Matrix (Fin i) (Fin i) k)
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) :
    IsIncrementalEchelonDecomp v L U pivot =
      (L * prefixRowMatrix v i = U ∧
        IsLowerTriangularNonzeroDiag L ∧ IsMonicPivotEchelon U pivot) :=
  propext (isIncrementalEchelonDecomp_iff v L U pivot)

/-- Every row $s$ of $L \cdot V^{(i)}$ is the linear combination $\sum_j L_{s, j} v(j)$. -/
lemma mul_prefixRowMatrix_row [CommRing k]
    (v : ℕ → (Fin D → k)) (L : Matrix (Fin i) (Fin i) k) (s : Fin i) :
    (L * prefixRowMatrix v i) s = ∑ j : Fin i, L s j • v j.1 := by
  ext col
  simp [Matrix.mul_apply]

/-- Under `IsIncrementalEchelonDecomp v L U pivot`, each row $U_s$ of $U$ equals
$\sum_j L_{s, j} v(j)$. -/
lemma IsIncrementalEchelonDecomp.row_eq_sum [CommRing k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (h : IsIncrementalEchelonDecomp v L U pivot) (s : Fin i) :
    U s = ∑ j : Fin i, L s j • v j.1 := by
  rw [← h.mul_prefixRowMatrix, mul_prefixRowMatrix_row]

/-- Over a field $k$, for any lower-triangular matrix $L \in k^{i \times i}$ with nonzero diagonal
and any target vector $c \in k^i$, there exists $d \in k^i$ such that $d^T L = c^T$. -/
lemma IsLowerTriangularNonzeroDiag.exists_vecMul_eq [Field k]
    {L : Matrix (Fin i) (Fin i) k} (hL : IsLowerTriangularNonzeroDiag L) (c : Fin i → k) :
    ∃ d : Fin i → k, ∀ j : Fin i, ∑ s : Fin i, d s * L s j = c j := by
  suffices h : ∀ m : ℕ, ∃ d : Fin i → k,
      ∀ j : Fin i, i ≤ j.1 + m → ∑ s : Fin i, d s * L s j = c j by
    rcases h i with ⟨d, hd⟩
    exact ⟨d, fun j ↦ hd j (Nat.le_add_left i j.1)⟩
  intro m
  induction m with
  | zero =>
    exact ⟨0, fun j hj ↦ False.elim (Nat.not_lt.mpr hj j.2)⟩
  | succ m ih =>
    rcases ih with ⟨d, hd⟩
    by_cases hm : m < i
    · let r : Fin i := ⟨i - 1 - m, by omega⟩
      let α : k := (c r - ∑ s : Fin i, d s * L s r) * (L r r)⁻¹
      refine ⟨fun s ↦ d s + if s = r then α else 0, fun j hj ↦ ?_⟩
      have hsum : ∑ s : Fin i, (d s + if s = r then α else 0) * L s j =
          (∑ s : Fin i, d s * L s j) + α * L r j := by
        simp [add_mul, Finset.sum_add_distrib]
      rw [hsum]
      rcases eq_or_lt_of_le hj with heq | hgt
      · have hjr : j = r := by ext; dsimp [r]; omega
        subst hjr
        dsimp [α]
        rw [mul_assoc, inv_mul_cancel₀ (hL.diag_ne_zero r), mul_one, add_sub_cancel]
      · have hrj : r < j := by rw [Fin.lt_def]; dsimp [r]; omega
        rw [hd j (by omega), hL.eq_zero_of_lt hrj, mul_zero, add_zero]
    · exact ⟨d, fun j _ ↦ hd j (by omega)⟩

/-- Under `IsIncrementalEchelonDecomp v L U pivot` over a field $k$, any linear combination of the
first $i$ vectors $v(0), \dots, v(i-1)$ is a linear combination of the rows of $U$. -/
lemma IsIncrementalEchelonDecomp.exists_sum_smul_row_eq [Field k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (h : IsIncrementalEchelonDecomp v L U pivot) (c : Fin i → k) :
    ∃ d : Fin i → k, (∀ j : Fin i, ∑ s : Fin i, d s * L s j = c j) ∧
      ∑ s : Fin i, d s • U s = ∑ j : Fin i, c j • v j.1 := by
  rcases h.isLowerTriangularNonzeroDiag.exists_vecMul_eq c with ⟨d, hd⟩
  refine ⟨d, hd, ?_⟩
  ext col
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h.row_eq_sum]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hd j]

/-- If `IsIncrementalEchelonDecomp v L U pivot` holds over a field $k$, then the first $i$ vectors
`fun r : Fin i ↦ v r.1` are linearly independent over $k$. -/
theorem IsIncrementalEchelonDecomp.linearIndependent_prefix [Field k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (h : IsIncrementalEchelonDecomp v L U pivot) :
    LinearIndependent k (fun r : Fin i ↦ v r.1) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  rcases h.exists_sum_smul_row_eq c with ⟨d, hd, hsum⟩
  have hd0 : ∀ s : Fin i, d s = 0 :=
    Fintype.linearIndependent_iff.mp h.isMonicPivotEchelon.linearIndependent_rows d
      (hsum.trans hc)
  intro j
  rw [← hd j]
  simp [hd0]

/-- If `IsIncrementalEchelonDecomp v L U pivot` holds over a field $k$, then the row span of $U$
equals the span of the first $i$ vectors $\{v(0), \dots, v(i-1)\}$. -/
theorem IsIncrementalEchelonDecomp.span_range_eq [Field k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (h : IsIncrementalEchelonDecomp v L U pivot) :
    Submodule.span k (Set.range U) =
      Submodule.span k (Set.range (fun r : Fin i ↦ v r.1)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, h.row_eq_sum s]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe]
    dsimp only
    rcases h.exists_sum_smul_row_eq (fun j ↦ if j = r then 1 else 0) with ⟨d, _, hsum⟩
    have hr : ∑ j : Fin i, (if j = r then (1 : k) else 0) • v j.1 = v r.1 := by simp
    rw [← hr, ← hsum]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- If `IsIncrementalEchelonDecomp v L U pivot` holds over a field $k$, then the row span of $U$
equals the span of $\{v(r) \mid r < i\}$. -/
theorem IsIncrementalEchelonDecomp.span_range_eq_image_lt [Field k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (h : IsIncrementalEchelonDecomp v L U pivot) :
    Submodule.span k (Set.range U) = Submodule.span k (v '' {r : ℕ | r < i}) := by
  rw [h.span_range_eq]
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.1, r.2, hr⟩, fun ⟨r, hr, hw⟩ ↦ ⟨⟨r, hr⟩, hw⟩⟩

end IncrementalDecomp

/-! ### 2. Base Case $i = 1$ -/

section BaseCase

variable {D : ℕ} {k : Type*}

/-- At the initial step $i = 1$, when $v(0) = e_{p_0}$ (`Pi.single p₀ 1`) is the standard unit
vector for column $p_0 \in \mathrm{Fin}\ D$, the matrices $L^{(1)} = [1]$ and
$U^{(1)} = V^{(1)} = [v(0)]$ with constant pivot column $p_0$ form a valid incremental
row-echelon decomposition. -/
theorem isIncrementalEchelonDecomp_one_of_unit [CommRing k] [Nontrivial k]
    (v : ℕ → (Fin D → k)) (p₀ : Fin D) (hv₀ : v 0 = Pi.single p₀ 1) :
    IsIncrementalEchelonDecomp v (1 : Matrix (Fin 1) (Fin 1) k)
      (prefixRowMatrix v 1) (fun _ ↦ p₀) := by
  refine ⟨Matrix.one_mul (prefixRowMatrix v 1), ?_, ?_⟩
  · refine ⟨fun r c _ ↦ False.elim (by omega), fun r ↦ ?_⟩
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    exact one_ne_zero
  · refine ⟨fun r ↦ ?_, fun r s _ ↦ False.elim (by omega), fun r c hc ↦ ?_⟩
    · have hr : r.1 = 0 := by omega
      rw [prefixRowMatrix_apply, hr, hv₀]
      simp
    · have hr : r.1 = 0 := by omega
      rw [prefixRowMatrix_apply, hr, hv₀]
      exact Pi.single_eq_of_ne (ne_of_lt hc) 1

end BaseCase

/-! ### 3. Algorithm 2: Update in Incremental Minimal Polynomial Computation -/

section Algorithm2

variable {i D : ℕ} {k : Type*}

/-- Auxiliary step function for Steps 1–2 of Algorithm 2: after $m$ pivot-elimination steps
against the rows of $U$, returns the partially reduced vector $r_m \in k^D$. -/
def alg2ReducedVecAux [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k) :
    ℕ → (Fin D → k)
  | 0 => w
  | m + 1 =>
    let r := alg2ReducedVecAux U pivot w m
    if h : m < i then r - r (pivot ⟨m, h⟩) • U ⟨m, h⟩ else r

/-- Auxiliary step function for Steps 1–2 of Algorithm 2: after $m$ pivot-elimination steps
tracking row operations via the rows of $L$, returns the accumulated relation coefficient vector
$c_m \in k^i$. -/
def alg2RelationCoeffsAux [Ring k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k) :
    ℕ → (Fin i → k)
  | 0 => 0
  | m + 1 =>
    let c := alg2RelationCoeffsAux L U pivot w m
    let r := alg2ReducedVecAux U pivot w m
    if h : m < i then c - r (pivot ⟨m, h⟩) • L ⟨m, h⟩ else c

@[simp]
lemma alg2ReducedVecAux_zero [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k) :
    alg2ReducedVecAux U pivot w 0 = w := by rfl

lemma alg2ReducedVecAux_succ [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k) (m : ℕ) :
    alg2ReducedVecAux U pivot w (m + 1) =
      let r := alg2ReducedVecAux U pivot w m
      if h : m < i then r - r (pivot ⟨m, h⟩) • U ⟨m, h⟩ else r := by rfl

lemma alg2ReducedVecAux_succ_of_lt [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    {m : ℕ} (hm : m < i) :
    alg2ReducedVecAux U pivot w (m + 1) =
      alg2ReducedVecAux U pivot w m -
        (alg2ReducedVecAux U pivot w m (pivot ⟨m, hm⟩)) • U ⟨m, hm⟩ := by
  simp [alg2ReducedVecAux, hm]

@[simp]
lemma alg2RelationCoeffsAux_zero [Ring k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k) :
    alg2RelationCoeffsAux L U pivot w 0 = 0 := by rfl

lemma alg2RelationCoeffsAux_succ [Ring k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k) (m : ℕ) :
    alg2RelationCoeffsAux L U pivot w (m + 1) =
      let c := alg2RelationCoeffsAux L U pivot w m
      let r := alg2ReducedVecAux U pivot w m
      if h : m < i then c - r (pivot ⟨m, h⟩) • L ⟨m, h⟩ else c := by rfl

lemma alg2RelationCoeffsAux_succ_of_lt [Ring k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k) {m : ℕ} (hm : m < i) :
    alg2RelationCoeffsAux L U pivot w (m + 1) =
      alg2RelationCoeffsAux L U pivot w m -
        (alg2ReducedVecAux U pivot w m (pivot ⟨m, hm⟩)) • L ⟨m, hm⟩ := by
  simp [alg2RelationCoeffsAux, hm]

/-- The reduced vector $r \in k^D$ obtained in Steps 1–2 of Algorithm 2 after reducing input
vector $w$ (such as $v(i)$) against all $i$ rows of $U^{(i)}$. -/
def alg2ReducedVec [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k) : Fin D → k :=
  alg2ReducedVecAux U pivot w i

lemma alg2ReducedVec_def [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k) :
    alg2ReducedVec U pivot w = alg2ReducedVecAux U pivot w i := by rfl

/-- The relation coefficient tuple $(c_0, \dots, c_{i-1}) \in k^i$ obtained in Steps 1–2 of
Algorithm 2 by mirroring the row reduction of $w$ on the rows of $L^{(i)}$. -/
def alg2RelationCoeffs [Ring k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k) : Fin i → k :=
  alg2RelationCoeffsAux L U pivot w i

lemma alg2RelationCoeffs_def [Ring k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k) :
    alg2RelationCoeffs L U pivot w = alg2RelationCoeffsAux L U pivot w i := by rfl

private lemma alg2ReducedVecAux_zero_vec [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) :
    ∀ m : ℕ, alg2ReducedVecAux U pivot (0 : Fin D → k) m = 0
  | 0 => by rfl
  | m + 1 => by
    have ih := alg2ReducedVecAux_zero_vec U pivot m
    by_cases hm : m < i <;> simp [alg2ReducedVecAux, hm, ih]

private lemma alg2RelationCoeffsAux_zero_vec [Ring k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) :
    ∀ m : ℕ, alg2RelationCoeffsAux L U pivot (0 : Fin D → k) m = 0
  | 0 => by rfl
  | m + 1 => by
    have ih := alg2RelationCoeffsAux_zero_vec L U pivot m
    have ih_r := alg2ReducedVecAux_zero_vec U pivot m
    by_cases hm : m < i <;> simp [alg2RelationCoeffsAux, hm, ih, ih_r]

/-- Reducing the zero vector `0 : Fin D → k` in Steps 1–2 of Algorithm 2 yields the zero reduced
vector `0 : Fin D → k`. -/
@[simp]
theorem alg2ReducedVec_zero [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) :
    alg2ReducedVec U pivot (0 : Fin D → k) = 0 :=
  alg2ReducedVecAux_zero_vec U pivot i

/-- Reducing the zero vector `0 : Fin D → k` in Steps 1–2 of Algorithm 2 yields the zero relation
coefficient tuple `0 : Fin i → k`. -/
@[simp]
theorem alg2RelationCoeffs_zero [Ring k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) :
    alg2RelationCoeffs L U pivot (0 : Fin D → k) = 0 :=
  alg2RelationCoeffsAux_zero_vec L U pivot i

/-- Step-wise relation invariant of Algorithm 2: at every step $m$, if $L V^{(i)} = U$, then
$r_m = \sum_{j < i} c_{m, j} v(j) + w$. -/
lemma alg2ReducedVecAux_eq_sum_add [CommRing k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} (hLU : L * prefixRowMatrix v i = U)
    (pivot : Fin i → Fin D) (w : Fin D → k) (m : ℕ) :
    alg2ReducedVecAux U pivot w m =
      (∑ j : Fin i, alg2RelationCoeffsAux L U pivot w m j • v j.1) + w := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < i
    · let s : Fin i := ⟨m, hm⟩
      rw [alg2ReducedVecAux_succ_of_lt U pivot w hm,
        alg2RelationCoeffsAux_succ_of_lt L U pivot w hm]
      ext col
      have ih_col := congrFun ih col
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul] at ih_col ⊢
      have hUs : U s col = ∑ j : Fin i, L s j * v j.1 col := by
        rw [← hLU, Matrix.mul_apply]; rfl
      rw [ih_col, hUs, Finset.mul_sum]
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc]
      ring
    · simp [alg2ReducedVecAux, alg2RelationCoeffsAux, hm, ih]

/-- **Relation invariant of Algorithm 2 (Steps 1–2)**: if $L V^{(i)} = U$, then reducing any
vector $w \in k^D$ against the rows of $U$ while tracking coefficients via $L$ satisfies
$r = \sum_{j < i} c_j v(j) + w$. -/
theorem alg2ReducedVec_eq_sum_add [CommRing k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} (hLU : L * prefixRowMatrix v i = U)
    (pivot : Fin i → Fin D) (w : Fin D → k) :
    alg2ReducedVec U pivot w =
      (∑ j : Fin i, alg2RelationCoeffs L U pivot w j • v j.1) + w :=
  alg2ReducedVecAux_eq_sum_add hLU pivot w i

/-- Step-wise pivot-clearing invariant of Algorithm 2: if $U$ is in monic pivot-echelon form, then
after $m$ steps the partially reduced vector vanishes at `pivot t` for every $t < m$. -/
lemma alg2ReducedVecAux_pivot_eq_zero [Ring k]
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hU : IsMonicPivotEchelon U pivot) (w : Fin D → k) :
    ∀ {m : ℕ} (t : Fin i), t.1 < m → alg2ReducedVecAux U pivot w m (pivot t) = 0
  | 0, t, ht => False.elim (Nat.not_lt_zero t.1 ht)
  | m + 1, t, ht => by
    by_cases hm : m < i
    · rw [alg2ReducedVecAux_succ_of_lt U pivot w hm]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
      · have h1 := alg2ReducedVecAux_pivot_eq_zero hU w t hlt
        have h2 : U ⟨m, hm⟩ (pivot t) = 0 := hU.eq_zero_of_lt_row hlt
        simp [h1, h2]
      · have hts : t = ⟨m, hm⟩ := Fin.ext heq
        subst hts
        rw [hU.pivot_eq_one ⟨m, hm⟩, mul_one, sub_self]
    · have hlt : t.1 < m := Nat.lt_of_lt_of_le t.2 (Nat.not_lt.mp hm)
      simpa [alg2ReducedVecAux, hm] using alg2ReducedVecAux_pivot_eq_zero hU w t hlt

/-- **Pivot-clearing invariant of Algorithm 2 (Steps 1–2)**: if $U$ is in monic pivot-echelon form
with respect to `pivot`, then `alg2ReducedVec U pivot w` vanishes at every pivot column `pivot s`
for $s \in \mathrm{Fin}\ i$. -/
theorem alg2ReducedVec_pivot_eq_zero [Ring k]
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hU : IsMonicPivotEchelon U pivot) (w : Fin D → k) (s : Fin i) :
    alg2ReducedVec U pivot w (pivot s) = 0 :=
  alg2ReducedVecAux_pivot_eq_zero hU w s s.2

/-- **Step 3 of Algorithm 2 (Linear dependence found)**: if $L V^{(i)} = U$ and the reduced vector
`alg2ReducedVec U pivot (v i)` is zero, then the relation coefficients
`c := alg2RelationCoeffs L U pivot (v i)` satisfy the monic linear dependence
$\sum_{j < i} c_j v(j) + v(i) = 0$. -/
theorem alg2_dependence_of_reducedVec_eq_zero [CommRing k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hLU : L * prefixRowMatrix v i = U) (hr : alg2ReducedVec U pivot (v i) = 0) :
    (∑ j : Fin i, alg2RelationCoeffs L U pivot (v i) j • v j.1) + v i = 0 := by
  rw [← alg2ReducedVec_eq_sum_add hLU pivot (v i), hr]

/-- General span-membership characterization for Steps 1–2 of Algorithm 2: under
`IsIncrementalEchelonDecomp v L U pivot` over a field `k`, for any vector `w : Fin D → k`, the
reduced vector `alg2ReducedVec U pivot w` vanishes if and only if `w` lies in the span of the
first `i` rows `{v 0, ..., v (i - 1)}`. -/
theorem IsIncrementalEchelonDecomp.alg2ReducedVec_eq_zero_iff_mem_span [Field k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hDecomp : IsIncrementalEchelonDecomp v L U pivot) (w : Fin D → k) :
    alg2ReducedVec U pivot w = 0 ↔
      w ∈ Submodule.span k (Set.range (fun j : Fin i ↦ v j.1)) := by
  constructor
  · intro hr
    have hdep : (∑ j : Fin i, alg2RelationCoeffs L U pivot w j • v j.1) + w = 0 := by
      rw [← alg2ReducedVec_eq_sum_add hDecomp.mul_prefixRowMatrix pivot w, hr]
    rw [eq_neg_of_add_eq_zero_right hdep]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hmem
    have hr_mem : alg2ReducedVec U pivot w ∈ Submodule.span k (Set.range U) := by
      rw [hDecomp.span_range_eq,
        alg2ReducedVec_eq_sum_add hDecomp.mul_prefixRowMatrix pivot w]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_) hmem
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact hDecomp.isMonicPivotEchelon.eq_zero_of_mem_span_of_eval_pivot_eq_zero hr_mem
      (alg2ReducedVec_pivot_eq_zero hDecomp.isMonicPivotEchelon w)

/-- Under `IsIncrementalEchelonDecomp v L U pivot` over a field $k$, the reduced vector
`alg2ReducedVec U pivot (v i)` vanishes if and only if $v(i)$ lies in the span of the preceding
vectors $\{v(0), \dots, v(i-1)\}$. -/
theorem alg2_reducedVec_eq_zero_iff_mem_span [Field k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hDecomp : IsIncrementalEchelonDecomp v L U pivot) :
    alg2ReducedVec U pivot (v i) = 0 ↔
      v i ∈ Submodule.span k (Set.range (fun j : Fin i ↦ v j.1)) :=
  hDecomp.alg2ReducedVec_eq_zero_iff_mem_span (v i)

/-- Under `IsIncrementalEchelonDecomp v L U pivot` over a field $k$, when
`alg2ReducedVec U pivot (v i) = 0`, the coefficient tuple `alg2RelationCoeffs L U pivot (v i)` is
the unique tuple $c \in k^i$ satisfying $\sum_{j < i} c_j v(j) + v(i) = 0$. -/
theorem alg2RelationCoeffs_unique [Field k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hDecomp : IsIncrementalEchelonDecomp v L U pivot)
    (hr : alg2ReducedVec U pivot (v i) = 0) (c : Fin i → k) :
    (∑ j : Fin i, c j • v j.1) + v i = 0 ↔ c = alg2RelationCoeffs L U pivot (v i) := by
  constructor
  · intro hc
    have h0 := alg2_dependence_of_reducedVec_eq_zero hDecomp.mul_prefixRowMatrix hr
    have hsum_eq : ∑ j : Fin i, c j • v j.1 =
        ∑ j : Fin i, alg2RelationCoeffs L U pivot (v i) j • v j.1 :=
      add_right_cancel (hc.trans h0.symm)
    have hsub : ∑ j : Fin i, (c - alg2RelationCoeffs L U pivot (v i)) j • v j.1 = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hzero :=
      Fintype.linearIndependent_iff.mp hDecomp.linearIndependent_prefix
        (c - alg2RelationCoeffs L U pivot (v i)) hsub
    ext j
    exact sub_eq_zero.mp (hzero j)
  · rintro rfl
    exact alg2_dependence_of_reducedVec_eq_zero hDecomp.mul_prefixRowMatrix hr

/-- Under `IsIncrementalEchelonDecomp v L U pivot` over a field $k$, when
`alg2ReducedVec U pivot (v i) = 0`, there exists a unique coefficient tuple $c \in k^i$ satisfying
$\sum_{j < i} c_j v(j) + v(i) = 0$. -/
theorem alg2_existsUnique_dependence_of_reducedVec_eq_zero [Field k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hDecomp : IsIncrementalEchelonDecomp v L U pivot)
    (hr : alg2ReducedVec U pivot (v i) = 0) :
    ∃! c : Fin i → k, (∑ j : Fin i, c j • v j.1) + v i = 0 :=
  ⟨alg2RelationCoeffs L U pivot (v i),
    alg2_dependence_of_reducedVec_eq_zero hDecomp.mul_prefixRowMatrix hr,
    fun c hc ↦ (alg2RelationCoeffs_unique hDecomp hr c).mp hc⟩

/-! #### Steps 4–5 of Algorithm 2: Matrix Update When $r \neq 0$ -/

private lemma exists_col_ne_zero [Zero k] {r : Fin D → k} (hr : r ≠ 0) :
    ({c : Fin D | r c ≠ 0}).Nonempty := by
  by_contra h
  apply hr
  ext c
  by_contra hc
  exact Set.notMem_empty c (Set.not_nonempty_iff_eq_empty.mp h ▸ hc)

/-- The first nonzero column index of a nonzero vector $r \in k^D$. -/
noncomputable def firstNonzeroCol [Zero k] (r : Fin D → k) (hr : r ≠ 0) : Fin D :=
  wellFounded_lt.min {c : Fin D | r c ≠ 0} (exists_col_ne_zero hr)

lemma firstNonzeroCol_ne_zero [Zero k] (r : Fin D → k) (hr : r ≠ 0) :
    r (firstNonzeroCol r hr) ≠ 0 :=
  wellFounded_lt.min_mem {c : Fin D | r c ≠ 0} (exists_col_ne_zero hr)

lemma firstNonzeroCol_eq_zero_of_lt [Zero k] (r : Fin D → k) (hr : r ≠ 0)
    {c : Fin D} (hc : c < firstNonzeroCol r hr) : r c = 0 := by
  by_contra hne
  exact wellFounded_lt.not_lt_min {c : Fin D | r c ≠ 0} hne hc

/-- The new pivot column $p_{\mathrm{new}} \in \mathrm{Fin}\ D$ of a nonzero reduced vector
`alg2ReducedVec U pivot w`, defined as its first nonzero column index. -/
noncomputable def alg2NewPivot [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) : Fin D :=
  firstNonzeroCol (alg2ReducedVec U pivot w) hr

lemma alg2NewPivot_def [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) :
    alg2NewPivot U pivot w hr = firstNonzeroCol (alg2ReducedVec U pivot w) hr := by rfl

lemma alg2ReducedVec_alg2NewPivot_ne_zero [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) :
    alg2ReducedVec U pivot w (alg2NewPivot U pivot w hr) ≠ 0 :=
  firstNonzeroCol_ne_zero (alg2ReducedVec U pivot w) hr

lemma alg2ReducedVec_eq_zero_of_lt_alg2NewPivot [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) {c : Fin D} (hc : c < alg2NewPivot U pivot w hr) :
    alg2ReducedVec U pivot w c = 0 :=
  firstNonzeroCol_eq_zero_of_lt (alg2ReducedVec U pivot w) hr hc

/-- The updated pivot column map $\mathrm{pivot}^{(i+1)} : \mathrm{Fin}(i+1) \to \mathrm{Fin}\ D$
obtained in Steps 4–5 of Algorithm 2 by appending `alg2NewPivot U pivot w hr` as the last
pivot. -/
noncomputable def alg2UpdatePivot [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) : Fin (i + 1) → Fin D :=
  Fin.snoc pivot (alg2NewPivot U pivot w hr)

lemma alg2UpdatePivot_def [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) :
    alg2UpdatePivot U pivot w hr = Fin.snoc pivot (alg2NewPivot U pivot w hr) := by rfl

@[simp, grind =]
lemma alg2UpdatePivot_castSucc [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) (s : Fin i) :
    alg2UpdatePivot U pivot w hr (Fin.castSucc s) = pivot s := by simp [alg2UpdatePivot]

@[simp, grind =]
lemma alg2UpdatePivot_last [Ring k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) :
    alg2UpdatePivot U pivot w hr (Fin.last i) = alg2NewPivot U pivot w hr := by
  simp [alg2UpdatePivot]

/-- The updated $(i+1) \times D$ echelon matrix $U^{(i+1)}$ obtained in Steps 4–5 of Algorithm 2
by normalizing the nonzero reduced vector $r$ at its first nonzero column and appending it as row
`Fin.last i`. -/
noncomputable def alg2UpdateU [Field k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) : Matrix (Fin (i + 1)) (Fin D) k :=
  let r := alg2ReducedVec U pivot w
  let p_new := alg2NewPivot U pivot w hr
  Fin.snoc (fun s ↦ U s) ((r p_new)⁻¹ • r)

lemma alg2UpdateU_def [Field k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) :
    alg2UpdateU U pivot w hr =
      Fin.snoc (fun s ↦ U s) ((alg2ReducedVec U pivot w (alg2NewPivot U pivot w hr))⁻¹ •
        alg2ReducedVec U pivot w) := by rfl

@[simp, grind =]
lemma alg2UpdateU_castSucc [Field k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) (s : Fin i) (c : Fin D) :
    alg2UpdateU U pivot w hr (Fin.castSucc s) c = U s c := by simp [alg2UpdateU]

@[simp, grind =]
lemma alg2UpdateU_last [Field k]
    (U : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) (c : Fin D) :
    alg2UpdateU U pivot w hr (Fin.last i) c =
      (alg2ReducedVec U pivot w (alg2NewPivot U pivot w hr))⁻¹ *
        alg2ReducedVec U pivot w c := by
  simp [alg2UpdateU]

/-- The updated $(i+1) \times (i+1)$ lower-triangular transformation matrix $L^{(i+1)}$ obtained
in Steps 4–5 of Algorithm 2 by extending $L^{(i)}$ with zeros in the last column and appending
the normalized relation vector $(r_{p_{\mathrm{new}}})^{-1} (c_0, \dots, c_{i-1}, 1)$ as row
`Fin.last i`. -/
noncomputable def alg2UpdateL [Field k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) : Matrix (Fin (i + 1)) (Fin (i + 1)) k :=
  let r := alg2ReducedVec U pivot w
  let c := alg2RelationCoeffs L U pivot w
  let α := (r (alg2NewPivot U pivot w hr))⁻¹
  Fin.snoc (fun s ↦ Fin.snoc (L s) 0) (Fin.snoc (α • c) α)

lemma alg2UpdateL_def [Field k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) :
    alg2UpdateL L U pivot w hr =
      let α := (alg2ReducedVec U pivot w (alg2NewPivot U pivot w hr))⁻¹
      Fin.snoc (fun s ↦ Fin.snoc (L s) 0)
        (Fin.snoc (α • alg2RelationCoeffs L U pivot w) α) := by rfl

@[simp, grind =]
lemma alg2UpdateL_castSucc_castSucc [Field k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) (s j : Fin i) :
    alg2UpdateL L U pivot w hr (Fin.castSucc s) (Fin.castSucc j) = L s j := by
  simp [alg2UpdateL]

@[simp, grind =]
lemma alg2UpdateL_castSucc_last [Field k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) (s : Fin i) :
    alg2UpdateL L U pivot w hr (Fin.castSucc s) (Fin.last i) = 0 := by simp [alg2UpdateL]

@[simp, grind =]
lemma alg2UpdateL_last_castSucc [Field k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) (j : Fin i) :
    alg2UpdateL L U pivot w hr (Fin.last i) (Fin.castSucc j) =
      (alg2ReducedVec U pivot w (alg2NewPivot U pivot w hr))⁻¹ *
        alg2RelationCoeffs L U pivot w j := by
  simp [alg2UpdateL]

@[simp, grind =]
lemma alg2UpdateL_last_last [Field k]
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (w : Fin D → k)
    (hr : alg2ReducedVec U pivot w ≠ 0) :
    alg2UpdateL L U pivot w hr (Fin.last i) (Fin.last i) =
      (alg2ReducedVec U pivot w (alg2NewPivot U pivot w hr))⁻¹ := by
  simp [alg2UpdateL]

/-- **Algorithm 2 Update Soundness (Steps 4–5)**: if `(L, U, pivot)` satisfies
`IsIncrementalEchelonDecomp v L U pivot` over a field $k$ and the reduced vector
`alg2ReducedVec U pivot (v i)` is nonzero, then the updated triple
`(alg2UpdateL L U pivot (v i) hr, alg2UpdateU U pivot (v i) hr, alg2UpdatePivot U pivot (v i) hr)`
satisfies `IsIncrementalEchelonDecomp` at step $i + 1$. -/
theorem isIncrementalEchelonDecomp_alg2Update [Field k]
    {v : ℕ → (Fin D → k)} {L : Matrix (Fin i) (Fin i) k}
    {U : Matrix (Fin i) (Fin D) k} {pivot : Fin i → Fin D}
    (hDecomp : IsIncrementalEchelonDecomp v L U pivot)
    (hr : alg2ReducedVec U pivot (v i) ≠ 0) :
    IsIncrementalEchelonDecomp v
      (alg2UpdateL L U pivot (v i) hr)
      (alg2UpdateU U pivot (v i) hr)
      (alg2UpdatePivot U pivot (v i) hr) := by
  refine ⟨?_, ?_, ?_⟩
  · ext r col
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction r using Fin.lastCases with
    | last =>
      simp only [alg2UpdateL_last_castSucc, prefixRowMatrix_apply, Fin.val_castSucc,
        alg2UpdateL_last_last, Fin.val_last, alg2UpdateU_last]
      have hrel :=
        congrFun (alg2ReducedVec_eq_sum_add hDecomp.mul_prefixRowMatrix pivot (v i)) col
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrel
      rw [hrel, mul_add, Finset.mul_sum]
      exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by ring)
    | cast s =>
      simp only [alg2UpdateL_castSucc_castSucc, prefixRowMatrix_apply, Fin.val_castSucc,
        alg2UpdateL_castSucc_last, zero_mul, add_zero, alg2UpdateU_castSucc]
      simpa using (congrFun (hDecomp.row_eq_sum s) col).symm
  · refine ⟨fun r c hrc ↦ ?_, fun r ↦ ?_⟩
    · induction r using Fin.lastCases with
      | last => exact False.elim (Nat.not_lt.mpr (Fin.le_last c) hrc)
      | cast s =>
        induction c using Fin.lastCases with
        | last => exact alg2UpdateL_castSucc_last L U pivot (v i) hr s
        | cast j =>
          rw [alg2UpdateL_castSucc_castSucc]
          exact hDecomp.isLowerTriangularNonzeroDiag.eq_zero_of_lt
            (Fin.castSucc_lt_castSucc_iff.mp hrc)
    · induction r using Fin.lastCases with
      | last =>
        rw [alg2UpdateL_last_last]
        exact inv_ne_zero (alg2ReducedVec_alg2NewPivot_ne_zero U pivot (v i) hr)
      | cast s =>
        rw [alg2UpdateL_castSucc_castSucc]
        exact hDecomp.isLowerTriangularNonzeroDiag.diag_ne_zero s
  · refine ⟨fun r ↦ ?_, fun r s hsr ↦ ?_, fun r col hcol ↦ ?_⟩
    · induction r using Fin.lastCases with
      | last =>
        rw [alg2UpdatePivot_last, alg2UpdateU_last]
        exact inv_mul_cancel₀ (alg2ReducedVec_alg2NewPivot_ne_zero U pivot (v i) hr)
      | cast s =>
        rw [alg2UpdatePivot_castSucc, alg2UpdateU_castSucc]
        exact hDecomp.isMonicPivotEchelon.pivot_eq_one s
    · induction s using Fin.lastCases with
      | last => exact False.elim (Nat.not_lt.mpr (Fin.le_last r) hsr)
      | cast t =>
        induction r using Fin.lastCases with
        | last =>
          rw [alg2UpdatePivot_castSucc, alg2UpdateU_last,
            alg2ReducedVec_pivot_eq_zero hDecomp.isMonicPivotEchelon (v i) t, mul_zero]
        | cast u =>
          rw [alg2UpdatePivot_castSucc, alg2UpdateU_castSucc]
          exact hDecomp.isMonicPivotEchelon.eq_zero_of_lt_row
            (Fin.castSucc_lt_castSucc_iff.mp hsr)
    · induction r using Fin.lastCases with
      | last =>
        rw [alg2UpdatePivot_last] at hcol
        rw [alg2UpdateU_last,
          alg2ReducedVec_eq_zero_of_lt_alg2NewPivot U pivot (v i) hr hcol, mul_zero]
      | cast s =>
        rw [alg2UpdatePivot_castSucc] at hcol
        rw [alg2UpdateU_castSucc]
        exact hDecomp.isMonicPivotEchelon.eq_zero_of_lt_pivot s hcol

/-! #### Nilpotent Counterexample to the "Not All Zero" Output Claim (`main.tex:274`) -/

/-- The Krylov-type vector sequence $v(0) = (1, 0)$, $v(1) = (0, 1)$, $v(r) = (0, 0)$ ($r \ge 2$)
over $\mathbb{Q}^2$, corresponding to multiplication by $t = x_0$ in
$\mathbb{Q}[x_0]/\langle x_0^2 \rangle$ in the standard monomial basis $\{1, x_0\}$. -/
def nilpotentEchelonSeq : ℕ → (Fin 2 → ℚ)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | _ => 0

lemma nilpotentEchelonSeq_def :
    nilpotentEchelonSeq = fun n ↦ match n with
      | 0 => ![1, 0]
      | 1 => ![0, 1]
      | _ + 2 => 0 := by
  funext n
  rcases n with _ | _ | _ <;> rfl

@[simp, grind =]
lemma nilpotentEchelonSeq_zero : nilpotentEchelonSeq 0 = ![1, 0] := by rfl

@[simp, grind =]
lemma nilpotentEchelonSeq_one : nilpotentEchelonSeq 1 = ![0, 1] := by rfl

@[simp, grind =]
lemma nilpotentEchelonSeq_add_two (n : ℕ) : nilpotentEchelonSeq (n + 2) = 0 := by rfl

lemma nilpotentEchelonSeq_two : nilpotentEchelonSeq 2 = 0 := by rfl

lemma nilpotentEchelonSeq_of_two_le {n : ℕ} (hn : 2 ≤ n) : nilpotentEchelonSeq n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- `nilpotentEchelonSeq` is the Krylov sequence $(M^n) e_0$ of the nilpotent Jordan block
$M = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ (representing multiplication by $t = x_0$ on
$\mathbb{Q}[x_0]/\langle x_0^2 \rangle$ in the basis $\{1, x_0\}$). -/
theorem nilpotentEchelonSeq_eq_pow_mulVec (n : ℕ) :
    nilpotentEchelonSeq n =
      (Matrix.of ![![(0 : ℚ), 0], ![1, 0]] ^ n).mulVec ![1, 0] := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 0], ![1, 0]]
  change nilpotentEchelonSeq n = (M ^ n).mulVec ![1, 0]
  have hM2 : M ^ 2 = 0 := by
    rw [sq]
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [M]
  match n with
  | 0 =>
    rw [nilpotentEchelonSeq_zero, pow_zero, Matrix.one_mulVec]
  | 1 =>
    rw [nilpotentEchelonSeq_one, pow_one]
    ext r
    fin_cases r <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | m + 2 =>
    rw [nilpotentEchelonSeq_add_two, pow_add, hM2, mul_zero, Matrix.zero_mulVec]

/-- **Nilpotent Coefficient Witness (`main.tex:274`)**: Algorithm 2 Output states that when a
dependence is found at step $i$, the coefficients $c_0, \ldots, c_{i-1} \in k$ are *"not all
zero"*. For `nilpotentEchelonSeq` at step $i = 2$, $(L^{(2)}, U^{(2)}, \mathrm{pivot}) = (I_2,
I_2, \mathrm{id})$ is a valid decomposition and Algorithm 2 reduces $v(T^2) = (0, 0)$ to $0$, yet
returns $(c_0, c_1) = (0, 0)$; only the full vector $\gamma = (c_0, c_1, 1)$ in Step 3
(`main.tex:291`) is guaranteed nonzero. -/
theorem alg2RelationCoeffs_eq_zero_of_nilpotent :
    IsIncrementalEchelonDecomp nilpotentEchelonSeq (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 id ∧
      alg2ReducedVec (1 : Matrix (Fin 2) (Fin 2) ℚ) id (nilpotentEchelonSeq 2) = 0 ∧
      alg2RelationCoeffs (1 : Matrix (Fin 2) (Fin 2) ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ) id
        (nilpotentEchelonSeq 2) = 0 ∧
      Fin.snoc (α := fun _ ↦ ℚ)
        (alg2RelationCoeffs (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 id (nilpotentEchelonSeq 2))
        (1 : ℚ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.one_mul]
      ext r c
      fin_cases r <;> fin_cases c <;> simp [prefixRowMatrix_apply]
    · refine ⟨fun r c hrc ↦ Matrix.one_apply_ne hrc.ne, fun r ↦ ?_⟩
      rw [Matrix.one_apply_eq]
      exact one_ne_zero
    · refine ⟨fun r ↦ Matrix.one_apply_eq r, fun r s hsr ↦ Matrix.one_apply_ne hsr.ne',
        fun r c hcr ↦ Matrix.one_apply_ne hcr.ne'⟩
  · rw [nilpotentEchelonSeq_two, alg2ReducedVec_zero]
  · rw [nilpotentEchelonSeq_two, alg2RelationCoeffs_zero]
  · intro h
    have hlast := congrFun h (Fin.last 2)
    rw [nilpotentEchelonSeq_two, alg2RelationCoeffs_zero, Fin.snoc_last] at hlast
    exact one_ne_zero hlast

end Algorithm2

/-! ### 4. Packed Matrix Storage ($d \cdot D$ Field Elements) -/

section PackedStorage

variable {i D : ℕ} {k : Type*}

/-- Packed single-matrix storage of $L^{(i)} \in k^{i \times i}$ and $U^{(i)} \in k^{i \times D}$:
in row $r$, at any column $c = \mathrm{pivot}(s)$ with $s \le r$, stores $L_{r, s}$; at all other
columns $c$, stores $U_{r, c}$. -/
noncomputable def packEchelonLU
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) : Matrix (Fin i) (Fin D) k :=
  fun r c ↦ if h : ∃ s : Fin i, s ≤ r ∧ pivot s = c then L r h.choose else U r c

lemma packEchelonLU_def
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) :
    packEchelonLU L U pivot =
      fun r c ↦ if h : ∃ s : Fin i, s ≤ r ∧ pivot s = c then L r h.choose else U r c := by rfl

/-- At any pivot column $\mathrm{pivot}(s)$ with $s \le r$, when `pivot` is injective, the packed
matrix stores $L_{r, s}$. -/
@[simp]
lemma packEchelonLU_pivot_of_le
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    {pivot : Fin i → Fin D} (hpiv : Function.Injective pivot)
    {r s : Fin i} (hsr : s ≤ r) :
    packEchelonLU L U pivot r (pivot s) = L r s := by
  have hex : ∃ t : Fin i, t ≤ r ∧ pivot t = pivot s := ⟨s, hsr, rfl⟩
  dsimp [packEchelonLU]
  split_ifs
  exact congrArg (L r) (hpiv hex.choose_spec.2)

/-- At any column $c$ that is not of the form $\mathrm{pivot}(s)$ for $s \le r$, the packed matrix
stores $U_{r, c}$. -/
@[simp]
lemma packEchelonLU_of_not_exists
    (L : Matrix (Fin i) (Fin i) k) (U : Matrix (Fin i) (Fin D) k)
    (pivot : Fin i → Fin D) (r : Fin i) (c : Fin D)
    (h : ¬∃ s : Fin i, s ≤ r ∧ pivot s = c) :
    packEchelonLU L U pivot r c = U r c := by dsimp [packEchelonLU]; split_ifs; rfl

/-- Unpacks the lower-triangular matrix $L^{(i)} \in k^{i \times i}$ from a packed $i \times D$
matrix $P$ by reading entry $(r, \mathrm{pivot}(s))$ for $s \le r$ and $0$ for $r < s$. -/
def unpackEchelonL [Zero k] (P : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) :
    Matrix (Fin i) (Fin i) k :=
  fun r s ↦ if s ≤ r then P r (pivot s) else 0

lemma unpackEchelonL_def [Zero k] (P : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) :
    unpackEchelonL P pivot = fun r s ↦ if s ≤ r then P r (pivot s) else 0 := by rfl

@[simp, grind =]
lemma unpackEchelonL_apply [Zero k] (P : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D)
    (r s : Fin i) :
    unpackEchelonL P pivot r s = if s ≤ r then P r (pivot s) else 0 := by rfl

/-- Unpacks the monic pivot-echelon matrix $U^{(i)} \in k^{i \times D}$ from a packed $i \times D$
matrix $P$ by setting entry $(r, \mathrm{pivot}(r))$ to $1$, entry $(r, \mathrm{pivot}(s))$ to $0$
for $s < r$, and entry $(r, c)$ to $P_{r, c}$ otherwise. -/
def unpackEchelonU [Zero k] [One k]
    (P : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) : Matrix (Fin i) (Fin D) k :=
  fun r c ↦
    if c = pivot r then 1
    else if ∃ s : Fin i, s < r ∧ pivot s = c then 0
    else P r c

lemma unpackEchelonU_def [Zero k] [One k]
    (P : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) :
    unpackEchelonU P pivot =
      fun r c ↦
        if c = pivot r then 1
        else if ∃ s : Fin i, s < r ∧ pivot s = c then 0
        else P r c := by rfl

@[simp, grind =]
lemma unpackEchelonU_apply [Zero k] [One k]
    (P : Matrix (Fin i) (Fin D) k) (pivot : Fin i → Fin D) (r : Fin i) (c : Fin D) :
    unpackEchelonU P pivot r c =
      if c = pivot r then 1
      else if ∃ s : Fin i, s < r ∧ pivot s = c then 0
      else P r c := by rfl

/-- **Lossless recovery of $L^{(i)}$ from packed storage**: if $L$ is lower triangular and $U$ is
in monic pivot-echelon form, unpacking $L$ from `packEchelonLU L U pivot` recovers $L$ exactly. -/
theorem unpackEchelonL_packEchelonLU [Zero k] [One k] [NeZero (1 : k)]
    {L : Matrix (Fin i) (Fin i) k} {U : Matrix (Fin i) (Fin D) k}
    {pivot : Fin i → Fin D} (hL : ∀ r c : Fin i, r < c → L r c = 0)
    (hU : IsMonicPivotEchelon U pivot) :
    unpackEchelonL (packEchelonLU L U pivot) pivot = L := by
  ext r s
  simp only [unpackEchelonL_apply]
  split_ifs with hsr
  · exact packEchelonLU_pivot_of_le L U hU.injective_pivot hsr
  · exact (hL r s (not_le.mp hsr)).symm

/-- **Lossless recovery of $U^{(i)}$ from packed storage**: if $U$ is in monic pivot-echelon form,
unpacking $U$ from `packEchelonLU L U pivot` recovers $U$ exactly. -/
theorem unpackEchelonU_packEchelonLU [Zero k] [One k]
    (L : Matrix (Fin i) (Fin i) k) {U : Matrix (Fin i) (Fin D) k}
    {pivot : Fin i → Fin D} (hU : IsMonicPivotEchelon U pivot) :
    unpackEchelonU (packEchelonLU L U pivot) pivot = U := by
  ext r c
  simp only [unpackEchelonU_apply]
  split_ifs with hcr hlt
  · subst hcr
    exact (hU.pivot_eq_one r).symm
  · rcases hlt with ⟨s, hsr, rfl⟩
    exact (hU.eq_zero_of_lt_row hsr).symm
  · refine packEchelonLU_of_not_exists L U pivot r c ?_
    rintro ⟨s, hsr, hsc⟩
    rcases lt_or_eq_of_le hsr with hslt | rfl
    · exact hlt ⟨s, hslt, hsc⟩
    · exact hcr hsc.symm

/-- Storing the packed echelon matrix of dimension $d \times D$ requires exactly $d \cdot D$
field elements. -/
theorem card_packed_echelon_entries (d D : ℕ) :
    Fintype.card (Fin d × Fin D) = d * D := by simp [Fintype.card_prod]

end PackedStorage

/-! ### 5. Delayed Modular Reduction Bound for 28-Bit Primes in 64-Bit Integers -/

section DelayedModularReduction

/-- **Delayed modular reduction bound for 28-bit primes**: for any modulus $p \le 2^{28}$, any
initial residue $y_0 < p$, and any $N \le 2^7$ ($N \le 128$) pairs $\alpha_m, x_m < p$, the
unreduced accumulated integer $y_0 + \sum_{m < N} \alpha_m x_m$ is strictly less than $2^{63}$
(and thus fits without overflow in a signed or unsigned 64-bit integer). -/
theorem delayed_axpy_accum_lt_two_pow_63
    {p N y₀ : ℕ} {α x : ℕ → ℕ}
    (hp : p ≤ 2 ^ 28) (hN : N ≤ 2 ^ 7) (hy₀ : y₀ < p)
    (hα : ∀ m < N, α m < p) (hx : ∀ m < N, x m < p) :
    y₀ + ∑ m ∈ Finset.range N, α m * x m < 2 ^ 63 := by
  have hy_bound : y₀ ≤ 2 ^ 28 - 1 := by omega
  have hsum_bound :
      ∑ m ∈ Finset.range N, α m * x m ≤
        ∑ _m ∈ Finset.range N, (2 ^ 28 - 1) * (2 ^ 28 - 1) := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hαm := hα m hm
    have hxm := hx m hm
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_bound
  have hN_mul : N * ((2 ^ 28 - 1) * (2 ^ 28 - 1)) ≤
      2 ^ 7 * ((2 ^ 28 - 1) * (2 ^ 28 - 1)) := Nat.mul_le_mul_right _ hN
  omega

/-- Corollary of `delayed_axpy_accum_lt_two_pow_63`: the unreduced accumulated sum of $N \le 2^7$
products modulo $p \le 2^{28}$ is strictly less than $2^{64}$ (unsigned 64-bit capacity). -/
theorem delayed_axpy_accum_lt_two_pow_64
    {p N y₀ : ℕ} {α x : ℕ → ℕ}
    (hp : p ≤ 2 ^ 28) (hN : N ≤ 2 ^ 7) (hy₀ : y₀ < p)
    (hα : ∀ m < N, α m < p) (hx : ∀ m < N, x m < p) :
    y₀ + ∑ m ∈ Finset.range N, α m * x m < 2 ^ 64 := by
  have h63 := delayed_axpy_accum_lt_two_pow_63 hp hN hy₀ hα hx; omega

/-- Reducing the accumulated unreduced integer $y_0 + \sum_{m < N} \alpha_m x_m$ once modulo $p$
in `ZMod p` yields the exact modular AXPY sum
$(y_0 : \mathrm{ZMod}\ p) +
\sum_{m < N} (\alpha_m : \mathrm{ZMod}\ p) (x_m : \mathrm{ZMod}\ p)$. -/
theorem delayed_axpy_accum_zmod_eq
    (p N y₀ : ℕ) (α x : ℕ → ℕ) :
    ((y₀ + ∑ m ∈ Finset.range N, α m * x m : ℕ) : ZMod p) =
      (y₀ : ZMod p) + ∑ m ∈ Finset.range N, (α m : ZMod p) * (x m : ZMod p) := by
  push_cast; rfl

end DelayedModularReduction

end Papers.arxiv_2607_06397
