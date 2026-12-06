module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Jablonowski, "Squarefree Matrix
   Formulas for the CWR Invariant of Alternating Knots and Links", arXiv:2608.06372,
   https://arxiv.org/abs/2608.06372. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Sachs.Subgraphs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2608_06372.SquarefreeDefs

import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Vertex-Marked Walk Expansion and Squarefree Simple-Cycle Extraction

This module formalizes the vertex-marked closed-walk expansion of $\mathrm{tr}((X M)^k)$, the
squarefree simple-cycle extraction theorem for $k \ge 3$, diagram-level $CB_k / CW_k$ formulas,
and the exceptional low-degree cases $k = 1$ and $k = 2$ (including recovery of $CB_2$ and $CW_2$
by halving even exponents) under standard Lean axioms:

1. **Vertex-marked closed-walk expansion**:
   Expands $\mathrm{tr}((X M)^k)$ over cyclic vertex sequences `w : Fin k → V` (`k ≥ 1`), proves
   homogeneity of degree `k` in the vertex variables, specializes $x_i = 1$ to $\mathrm{tr}(M^k)$,
   and characterizes nonzero walk terms for `weightedAdjMatrix G wg` as genuine closed walks in `G`.
2. **Squarefree simple-cycle extraction ($k \ge 3$)**:
   Proves $\mathrm{SF}(\mathrm{tr}((X M)^k)) = 2 k \sum_{C \in \mathcal{C}_k(G)} \mathrm{wg}(C)
   \prod_{v \in V(C)} x_v$ and $\mathrm{sq}(\mathrm{tr}((X M)^k)) = 2 k \, C_k(M)$ via the
   $2 k$-to-1 orientation-and-basepoint fiber over unoriented simple $k$-cycles, together with
   exact $1 / (2k)$ formulas over $\mathbb{Q}$-algebras and diagram-level formulas for $CB_k$ and
   $CW_k$.
3. **Exceptional indices $k = 1, 2$ and even-exponent halving**:
   Proves $\mathrm{tr}(X M) = 0$ on zero-diagonal matrices ($k = 1$), proves
   $\mathrm{sq}(\mathrm{tr}((X M)^2)) = \sum_{u \ne v} m_{u v} m_{v u} = 2 \sum_{e \in E(G)}
   \mathrm{wg}(e)^2$ ($k = 2$), relates the Tait specialization to $2 \, CB_2(w^2, r^2)$ and
   $2 \, CW_2(w^2, r^2)$, and constructs the linear left-inverse `evenExpHalf` satisfying
   `evenExpHalf (KnotTheory.cwrSqSubst P) = P`.

## Main declarations

* `Papers.arxiv_2608_06372.trace_vertexVarMatrix_mul_pow_finRotate`,
  `Papers.arxiv_2608_06372.trace_vertexVarMatrix_mul_pow`,
  `Papers.arxiv_2608_06372.isHomogeneous_trace_vertexVarMatrix_mul_pow`,
  `Papers.arxiv_2608_06372.walk_weight_ne_zero_iff_forall_adj`.
* `Papers.arxiv_2608_06372.squarefreePart_trace_vertexVarMatrix_mul_pow`,
  `Papers.arxiv_2608_06372.squarefreeExtract_trace_vertexVarMatrix_mul_pow`,
  `Papers.arxiv_2608_06372.cycleWeightSum_eq_div_two_mul_squarefreeExtract`,
  `Papers.arxiv_2608_06372.two_mul_cbPoly_eq_squarefreeExtract_trace`,
  `Papers.arxiv_2608_06372.two_mul_cwPoly_eq_squarefreeExtract_trace`.
* `Papers.arxiv_2608_06372.trace_vertexVarMatrix_mul_one_eq_zero`,
  `Papers.arxiv_2608_06372.squarefreeExtract_trace_vertexVarMatrix_mul_two`,
  `Papers.arxiv_2608_06372.squarefreeExtract_trace_vertexVarMatrix_mul_two_weightedAdjMatrix`,
  `Papers.arxiv_2608_06372.squarefreeExtract_trace_blackWeightedAdjMatrix_two`,
  `Papers.arxiv_2608_06372.squarefreeExtract_trace_whiteWeightedAdjMatrix_two`,
  `Papers.arxiv_2608_06372.evenExpHalf`,
  `Papers.arxiv_2608_06372.evenExpHalf_cwrSqSubst`.

## Source correspondence

Corresponds to Section 3 (`\label{sec:vertex-variables}`) of
`p19_grmat_17d.tex` (`arXiv:2608.06372`):
* Lemma `\label{lem:walk-expansion}` (`p19_grmat_17d.tex:797-828`):
  `trace_vertexVarMatrix_mul_pow_finRotate`, `trace_vertexVarMatrix_mul_pow`,
  `isHomogeneous_trace_vertexVarMatrix_mul_pow`, `walk_weight_eq_prod_of_forall_adj`,
  `walk_weight_ne_zero_iff_forall_adj`, `walk_term_ne_zero_iff_forall_adj`.
* Spectral-moment specialization remark (`p19_grmat_17d.tex:830-842`):
  `eval_one_trace_vertexVarMatrix_mul_pow`.
* Theorem `\label{thm:sq-extraction}` (`p19_grmat_17d.tex:845-895`):
  `squarefreePart_trace_vertexVarMatrix_mul_pow`,
  `squarefreeExtract_trace_vertexVarMatrix_mul_pow`,
  `cycleWeightSum_eq_div_two_mul_squarefreeExtract`,
  `cycleWeightSum_eq_div_squarefreeExtract`,
  `cycleWeightSum_mvPolynomial_rat_eq_C_div_mul_squarefreeExtract`.
* Diagram-level part of Corollary `\label{cor:cwrk-sq}` (`p19_grmat_17d.tex:897-917`):
  `two_mul_cbPoly_eq_squarefreeExtract_trace`, `two_mul_cwPoly_eq_squarefreeExtract_trace`,
  `map_rat_cbPoly_eq_C_div_mul_squarefreeExtract_trace`,
  `map_rat_cwPoly_eq_C_div_mul_squarefreeExtract_trace`.
* Remark `\label{rem:k12}` (`p19_grmat_17d.tex:919-940`):
  `trace_vertexVarMatrix_mul_one_eq_zero`, `squarefreeExtract_trace_vertexVarMatrix_mul_two`,
  `squarefreeExtract_trace_vertexVarMatrix_mul_two_weightedAdjMatrix`,
  `squarefreeExtract_trace_blackWeightedAdjMatrix_two`,
  `squarefreeExtract_trace_whiteWeightedAdjMatrix_two`, `evenExpHalf`, `evenExpHalf_cwrSqSubst`,
  `evenExpHalf_squarefreeExtract_trace_blackWeightedAdjMatrix_two`,
  `evenExpHalf_squarefreeExtract_trace_whiteWeightedAdjMatrix_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_06372

open scoped Matrix
open SimpleGraph TauCeti

/-! ### 1. Vertex-Marked Closed-Walk Expansion -/

section WalkExpansion

/-- Closed-walk expansion of $\mathrm{tr}((X M)^k)$ for `k ≠ 0` indexed via `finRotate k`. -/
theorem trace_vertexVarMatrix_mul_pow_finRotate {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (M : Matrix V V R) {k : ℕ} (hk : k ≠ 0) :
    ((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace =
      ∑ w : Fin k → V,
        (∏ j : Fin k, MvPolynomial.X (w j)) *
          MvPolynomial.C (∏ j : Fin k, M (w j) (w (finRotate k j))) := by
  rw [Matrix.trace_pow_eq_sum_prod _ hk]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hterm :
      (∏ t : Fin k, (vertexVarMatrix V R * M.map (MvPolynomial.C (σ := V)))
          (w t) (w (finRotate k t))) =
        (∏ t : Fin k, (MvPolynomial.X (w t) : MvPolynomial V R)) *
          ∏ t : Fin k, MvPolynomial.C (M (w t) (w (finRotate k t))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ ↦
      vertexVarMatrix_mul_map_apply M (w t) (w (finRotate k t))
  rw [hterm, map_prod]

/-- Closed-walk expansion of $\mathrm{tr}((X M)^k)$ for `k ≥ 1` (`[NeZero k]`) with cyclic
addition `j + 1` on `Fin k`. -/
theorem trace_vertexVarMatrix_mul_pow {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (M : Matrix V V R) {k : ℕ} [NeZero k] :
    ((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace =
      ∑ w : Fin k → V,
        (∏ j : Fin k, MvPolynomial.X (w j)) *
          MvPolynomial.C (∏ j : Fin k, M (w j) (w (j + 1))) := by
  rw [trace_vertexVarMatrix_mul_pow_finRotate M (NeZero.ne k)]
  simp only [finRotate_apply]

/-- The vertex-marked trace $\mathrm{tr}((X M)^k)$ is homogeneous of degree `k` in the vertex
variables `MvPolynomial.X v`. -/
theorem isHomogeneous_trace_vertexVarMatrix_mul_pow {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (M : Matrix V V R) (k : ℕ) :
    (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace).IsHomogeneous k := by
  have hentry : ∀ (n : ℕ) (i j : V),
      (((vertexVarMatrix V R * M.map (MvPolynomial.C (σ := V))) ^ n) i j).IsHomogeneous n := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one (σ := V) R
      · exact MvPolynomial.isHomogeneous_zero (σ := V) R 0
    | succ n ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ ↦ ?_
      have h1 :
          ((vertexVarMatrix V R * M.map (MvPolynomial.C (σ := V))) i r).IsHomogeneous 1 := by
        rw [vertexVarMatrix_mul_map_apply, mul_comm]
        exact MvPolynomial.isHomogeneous_C_mul_X (M i r) i
      simpa only [add_comm 1 n] using h1.mul (ih r j)
  rw [Matrix.trace]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ hentry k i i

/-- Specializing all vertex variables $x_i = 1$ before squarefree extraction recovers the ordinary
matrix-power trace $\mathrm{tr}(M^k)$. -/
theorem eval_one_trace_vertexVarMatrix_mul_pow {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (M : Matrix V V R) (k : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : R))
        (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace) =
      (M ^ k).trace := by
  let φ : MvPolynomial V R →+* R := MvPolynomial.eval fun _ ↦ (1 : R)
  let A : Matrix V V (MvPolynomial V R) :=
    vertexVarMatrix V R * M.map (MvPolynomial.C (σ := V))
  have hM : A.map φ = M := by
    refine Matrix.ext fun i j ↦ ?_
    simp [A, φ, vertexVarMatrix_mul_map_apply]
  have hpow : ∀ n : ℕ, (A ^ n).map φ = M ^ n := by
    intro n
    induction n with
    | zero =>
      refine Matrix.ext fun i j ↦ ?_
      simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih, ← hM]
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  calc φ ((A ^ k).trace)
      = ((A ^ k).map φ).trace := by simp [Matrix.trace, map_sum]
    _ = (M ^ k).trace := by rw [hpow k]

/-- Along any closed walk `w : Fin k → V` (`∀ j, G.Adj (w j) (w (j + 1))`), the entrywise product
of `weightedAdjMatrix G wg` equals the product of edge weights `∏ j, wg s(w j, w (j + 1))`. -/
theorem walk_weight_eq_prod_of_forall_adj {V R : Type*} [CommSemiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wg : Sym2 V → R) {k : ℕ} [NeZero k] {w : Fin k → V}
    (hw : ∀ j : Fin k, G.Adj (w j) (w (j + 1))) :
    ∏ j : Fin k, weightedAdjMatrix G wg (w j) (w (j + 1)) =
      ∏ j : Fin k, wg s(w j, w (j + 1)) :=
  Finset.prod_congr rfl fun j _ ↦ weightedAdjMatrix_of_adj wg (hw j)

/-- If `w : Fin k → V` fails adjacency at some step, its `weightedAdjMatrix` product vanishes. -/
theorem walk_weight_eq_zero_of_not_forall_adj {V R : Type*} [CommSemiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wg : Sym2 V → R) {k : ℕ} [NeZero k] {w : Fin k → V}
    (hw : ¬ ∀ j : Fin k, G.Adj (w j) (w (j + 1))) :
    ∏ j : Fin k, weightedAdjMatrix G wg (w j) (w (j + 1)) = 0 := by
  push Not at hw
  obtain ⟨j₀, hj₀⟩ := hw
  exact Finset.prod_eq_zero (Finset.mem_univ j₀) (weightedAdjMatrix_eq_zero_of_not_adj wg hj₀)

/-- Over a nontrivial semiring without zero divisors, when every edge of `G` has nonzero weight, a
cyclic tuple `w : Fin k → V` has nonzero walk weight iff consecutive vertices are adjacent in
`G`. -/
theorem walk_weight_ne_zero_iff_forall_adj {V R : Type*} [CommSemiring R] [NoZeroDivisors R]
    [Nontrivial R] (G : SimpleGraph V) [DecidableRel G.Adj] {wg : Sym2 V → R}
    (hwg : ∀ e ∈ G.edgeSet, wg e ≠ 0) {k : ℕ} [NeZero k] (w : Fin k → V) :
    ∏ j : Fin k, weightedAdjMatrix G wg (w j) (w (j + 1)) ≠ 0 ↔
      ∀ j : Fin k, G.Adj (w j) (w (j + 1)) := by
  refine ⟨fun hne ↦ ?_, fun hadj ↦ ?_⟩
  · by_contra hnot
    exact hne (walk_weight_eq_zero_of_not_forall_adj G wg hnot)
  · rw [walk_weight_eq_prod_of_forall_adj G wg hadj]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hwg s(w j, w (j + 1)) (hadj j)

private lemma prod_X_tuple_eq_monomial {V R : Type*} [CommSemiring R] {k : ℕ} (w : Fin k → V) :
    (∏ j : Fin k, (MvPolynomial.X (w j) : MvPolynomial V R)) =
      MvPolynomial.monomial (∑ j : Fin k, Finsupp.single (w j) 1) 1 := by
  have hind : ∀ s : Finset (Fin k),
      (∏ j ∈ s, (MvPolynomial.X (w j) : MvPolynomial V R)) =
        MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (w j) 1) 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact hind Finset.univ

/-- Polynomial summand form of `walk_weight_ne_zero_iff_forall_adj`: the `w`-summand in
$\mathrm{tr}((X M)^k)$ is nonzero iff `w` is a closed walk of length `k` in `G`. -/
theorem walk_term_ne_zero_iff_forall_adj {V R : Type*} [CommSemiring R] [NoZeroDivisors R]
    [Nontrivial R] (G : SimpleGraph V) [DecidableRel G.Adj] {wg : Sym2 V → R}
    (hwg : ∀ e ∈ G.edgeSet, wg e ≠ 0) {k : ℕ} [NeZero k] (w : Fin k → V) :
    (∏ j : Fin k, (MvPolynomial.X (w j) : MvPolynomial V R)) *
        MvPolynomial.C (∏ j : Fin k, weightedAdjMatrix G wg (w j) (w (j + 1))) ≠ 0 ↔
      ∀ j : Fin k, G.Adj (w j) (w (j + 1)) := by
  rw [prod_X_tuple_eq_monomial w, mul_comm, MvPolynomial.C_mul_monomial, mul_one, ne_eq,
    MvPolynomial.monomial_eq_zero, ← ne_eq]
  exact walk_weight_ne_zero_iff_forall_adj G hwg w

end WalkExpansion

/-! ### 2. Squarefree Simple-Cycle Extraction for $k \ge 3$ -/

section CycleExtraction

private def walkOfSeqFrom {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ (start len : ℕ), (∀ i < len, G.Adj (f (start + i)) (f (start + i + 1))) →
      G.Walk (f start) (f (start + len))
  | _, 0, _ => Walk.nil
  | start, len + 1, hadj =>
    Walk.cons (hadj 0 (Nat.zero_lt_succ len))
      ((walkOfSeqFrom f (start + 1) len fun i hi ↦ by
          have h := hadj (i + 1) (Nat.succ_lt_succ hi)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h).copy
        rfl (by congr 1; omega))

private lemma length_walkOfSeqFrom {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (start len : ℕ) (hadj : ∀ i < len, G.Adj (f (start + i)) (f (start + i + 1))) :
    (walkOfSeqFrom f start len hadj).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
    change ((walkOfSeqFrom f (start + 1) len _).copy _ _).length + 1 = len + 1
    rw [Walk.length_copy, ih]

private lemma getVert_walkOfSeqFrom {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (start len : ℕ) (hadj : ∀ i < len, G.Adj (f (start + i)) (f (start + i + 1)))
    {t : ℕ} (ht : t ≤ len) :
    (walkOfSeqFrom f start len hadj).getVert t = f (start + t) := by
  induction len generalizing start t with
  | zero =>
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    rfl
  | succ len ih =>
    cases t with
    | zero => rfl
    | succ t =>
      change ((walkOfSeqFrom f (start + 1) len _).copy _ _).getVert t = f (start + (t + 1))
      rw [Walk.getVert_copy, ih (start + 1) _ (Nat.le_of_succ_le_succ ht)]
      congr 1
      omega

private lemma finOfNat_succ {k : ℕ} [NeZero k] (i : ℕ) :
    Fin.ofNat k (i + 1) = Fin.ofNat k i + 1 :=
  Fin.ext (by simp [Fin.val_add])

private lemma finOfNat_self (k : ℕ) [NeZero k] : Fin.ofNat k k = 0 :=
  Fin.ext (by simp)

private lemma finOfNat_val {k : ℕ} [NeZero k] (j : Fin k) : Fin.ofNat k j.val = j :=
  Fin.ext (by simp)

private def walkOfTuple {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k] (w : Fin k → V)
    (hadj : ∀ j : Fin k, G.Adj (w j) (w (j + 1))) : G.Walk (w 0) (w 0) :=
  (walkOfSeqFrom (fun n : ℕ ↦ w (Fin.ofNat k n)) 0 k fun i _ ↦ by
    rw [Nat.zero_add, finOfNat_succ]; exact hadj (Fin.ofNat k i)).copy
    rfl (by rw [Nat.zero_add, finOfNat_self])

private lemma length_walkOfTuple {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (w : Fin k → V) (hadj : ∀ j : Fin k, G.Adj (w j) (w (j + 1))) :
    (walkOfTuple w hadj).length = k := by
  rw [walkOfTuple, Walk.length_copy, length_walkOfSeqFrom]

private lemma getVert_walkOfTuple {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (w : Fin k → V) (hadj : ∀ j : Fin k, G.Adj (w j) (w (j + 1))) {t : ℕ} (ht : t ≤ k) :
    (walkOfTuple w hadj).getVert t = w (Fin.ofNat k t) := by
  rw [walkOfTuple, Walk.getVert_copy, getVert_walkOfSeqFrom _ 0 k _ ht, Nat.zero_add]

private lemma isCycle_walkOfTuple {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (w : Fin k → V) (hinj : Function.Injective w)
    (hadj : ∀ j : Fin k, G.Adj (w j) (w (j + 1))) :
    (walkOfTuple w hadj).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by rw [length_walkOfTuple]; exact hk⟩
  rw [← Walk.IsPath.getVert_injOn_iff]
  have hnot_nil : ¬ (walkOfTuple w hadj).Nil := by
    rw [Walk.not_nil_iff_lt_length, length_walkOfTuple]; omega
  have htail_len : (walkOfTuple w hadj).tail.length = k - 1 := by
    have h := Walk.length_tail_add_one hnot_nil
    rw [length_walkOfTuple] at h; omega
  intro a ha b hb heq
  rw [Set.mem_ofPred_eq, htail_len] at ha hb
  simp only [Walk.getVert_tail] at heq
  rw [getVert_walkOfTuple w hadj (by omega), getVert_walkOfTuple w hadj (by omega)] at heq
  have hval : (a + 1) % k = (b + 1) % k := congrArg Fin.val (hinj heq)
  by_cases ha' : a + 1 < k <;> by_cases hb' : b + 1 < k
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hval; omega
  · have hb_eq : b + 1 = k := by omega
    rw [Nat.mod_eq_of_lt ha', hb_eq, Nat.mod_self] at hval; omega
  · have ha_eq : a + 1 = k := by omega
    rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hval; omega
  · omega

private noncomputable def cycleTupleEquivCycleWalk {V : Type*} {G : SimpleGraph V} {k : ℕ}
    [NeZero k] (hk : 3 ≤ k) :
    {w : Fin k → V // Function.Injective w ∧ ∀ j : Fin k, G.Adj (w j) (w (j + 1))} ≃
      {x : Σ u : V, {c : G.Walk u u // c.length = k} // x.2.1.IsCycle} := by
  let toFun :
      {w : Fin k → V // Function.Injective w ∧ ∀ j : Fin k, G.Adj (w j) (w (j + 1))} →
        {x : Σ u : V, {c : G.Walk u u // c.length = k} // x.2.1.IsCycle} :=
    fun ⟨w, hinj, hadj⟩ ↦
      ⟨⟨w 0, ⟨walkOfTuple w hadj, length_walkOfTuple w hadj⟩⟩,
        isCycle_walkOfTuple hk w hinj hadj⟩
  let invFun :
      {x : Σ u : V, {c : G.Walk u u // c.length = k} // x.2.1.IsCycle} →
        {w : Fin k → V // Function.Injective w ∧ ∀ j : Fin k, G.Adj (w j) (w (j + 1))} :=
    fun ⟨⟨u, ⟨c, hlen⟩⟩, hc⟩ ↦
      ⟨fun j ↦ c.getVert j.1,
        fun j₁ j₂ heq ↦ Fin.ext (hc.getVert_injOn'
          (by rw [hlen]; exact Nat.le_pred_of_lt j₁.2)
          (by rw [hlen]; exact Nat.le_pred_of_lt j₂.2) heq),
        fun j ↦ by
          by_cases hj : j.1 + 1 < k
          · have h1 : (j + 1).1 = j.1 + 1 := by
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt hj]
            change G.Adj (c.getVert j.1) (c.getVert (j + 1).1)
            rw [h1]
            exact c.adj_getVert_succ (by omega)
          · have hj_eq : j.1 + 1 = k := by omega
            have h1 : j + 1 = 0 := Fin.ext (by
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k), hj_eq])
            change G.Adj (c.getVert j.1) (c.getVert (j + 1).1)
            rw [h1, Fin.val_zero, Walk.getVert_zero]
            have hadj := c.adj_getVert_succ (i := j.1) (by omega)
            have hlen_vert : c.getVert k = u := hlen ▸ c.getVert_length
            rw [hj_eq] at hadj; rwa [hlen_vert] at hadj⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨w, hinj, hadj⟩
    refine Subtype.ext (funext fun j ↦ ?_)
    dsimp [toFun, invFun]
    rw [getVert_walkOfTuple w hadj (Nat.le_of_lt j.isLt), finOfNat_val]
  · rintro ⟨⟨u, ⟨c, hlen⟩⟩, hc⟩
    apply Subtype.ext
    dsimp [toFun, invFun]
    have hu : c.getVert (0 : Fin k).1 = u := by simp [c.getVert_zero]
    have hwalk :
        (walkOfTuple (k := k) (fun j ↦ c.getVert j.1)
          (invFun ⟨⟨u, ⟨c, hlen⟩⟩, hc⟩).2.2).copy hu hu = c := by
      refine Walk.ext_getVert_le_length (by rw [Walk.length_copy, length_walkOfTuple, hlen])
        fun t ht ↦ ?_
      have htk_le : t ≤ k := by
        rw [Walk.length_copy, length_walkOfTuple (k := k)] at ht; exact ht
      rw [Walk.getVert_copy, getVert_walkOfTuple (k := k) _ _ htk_le]
      by_cases htk : t < k
      · simp [Nat.mod_eq_of_lt htk]
      · have htk_eq : t = k := by omega
        rw [htk_eq, finOfNat_self k, hu, ← hlen, c.getVert_length]
    have hcopy_heq :
        ∀ {v : V} (p : G.Walk v v) (hv : v = u), p.copy hv hv ≍ p := by
      intro v p hv; subst hv; rfl
    have hwalk_heq :
        walkOfTuple (k := k) (fun j ↦ c.getVert j.1)
          (invFun ⟨⟨u, ⟨c, hlen⟩⟩, hc⟩).2.2 ≍ c :=
      (hcopy_heq _ hu).symm.trans (heq_of_eq hwalk)
    refine Sigma.ext hu ?_
    have hsub_heq :
        ∀ {v : V} {p : G.Walk v v} {q : G.Walk u u} {hp : p.length = k} {hq : q.length = k},
          v = u → p ≍ q → (⟨p, hp⟩ : {c : G.Walk v v // c.length = k}) ≍
            (⟨q, hq⟩ : {c : G.Walk u u // c.length = k}) := by
      intro v p q hp hq hv hpq; subst hv; cases eq_of_heq hpq; rfl
    exact hsub_heq hu hwalk_heq

private lemma verts_ofWalk_walkOfTuple_eq_image {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (w : Fin k → V) (hinj : Function.Injective w)
    (hadj : ∀ j : Fin k, G.Adj (w j) (w (j + 1))) :
    (SimpleCycle.ofWalk (walkOfTuple w hadj) (isCycle_walkOfTuple hk w hinj hadj)).verts =
      Finset.univ.image w := by
  let c := walkOfTuple w hadj
  rw [SimpleCycle.verts_def]
  ext v
  simp only [Finset.mem_biUnion, SimpleCycle.mem_edges_ofWalk_iff, Sym2.mem_toFinset,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he_edges, hv_mem⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he_edges
    rw [c.length_edges, length_walkOfTuple] at hi
    rw [c.getElem_edges (by rw [c.length_edges, length_walkOfTuple]; exact hi)] at hv_mem
    rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
    · exact ⟨Fin.ofNat k i, (getVert_walkOfTuple w hadj (Nat.le_of_lt hi)).symm⟩
    · exact ⟨Fin.ofNat k (i + 1), (getVert_walkOfTuple w hadj (Nat.succ_le_of_lt hi)).symm⟩
  · rintro ⟨j, rfl⟩
    have hj_lt : j.1 < c.edges.length := by rw [c.length_edges, length_walkOfTuple]; exact j.isLt
    refine ⟨c.edges[j.1], List.getElem_mem hj_lt, ?_⟩
    rw [c.getElem_edges hj_lt, getVert_walkOfTuple w hadj (Nat.le_of_lt j.isLt), finOfNat_val]
    exact Sym2.mem_mk_left _ _

private lemma prod_weightedAdjMatrix_walkOfTuple {V R : Type*} [CommSemiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (w : Fin k → V) (hinj : Function.Injective w) (hadj : ∀ j : Fin k, G.Adj (w j) (w (j + 1))) :
    ∏ j : Fin k, weightedAdjMatrix G wg (w j) (w (j + 1)) =
      cycleWeight wg
        (SimpleCycle.ofWalk (walkOfTuple w hadj) (isCycle_walkOfTuple hk w hinj hadj)) := by
  let c := walkOfTuple w hadj
  let hc := isCycle_walkOfTuple hk w hinj hadj
  have hc_len : c.edges.length = k := by rw [c.length_edges, length_walkOfTuple]
  have hedge : ∀ j : Fin k, c.edges[j.1]'(j.isLt.trans_eq hc_len.symm) = s(w j, w (j + 1)) :=
    fun j ↦ by
      rw [c.getElem_edges (j.isLt.trans_eq hc_len.symm),
        getVert_walkOfTuple w hadj (Nat.le_of_lt j.isLt),
        getVert_walkOfTuple w hadj (Nat.succ_le_of_lt j.isLt),
        finOfNat_succ, finOfNat_val]
  rw [walk_weight_eq_prod_of_forall_adj G wg hadj, cycleWeight_def]
  refine Finset.prod_bij (fun j _ ↦ c.edges[j.1]'(j.isLt.trans_eq hc_len.symm)) ?_ ?_ ?_ ?_
  · intro j _; exact (SimpleCycle.mem_edges_ofWalk_iff c hc _).mpr (List.getElem_mem _)
  · intro j₁ _ j₂ _ heq
    have hinj_e := List.nodup_iff_injective_getElem.mp hc.isTrail.edges_nodup
    exact Fin.ext (Fin.mk.inj (hinj_e (a₁ := ⟨j₁.1, j₁.isLt.trans_eq hc_len.symm⟩)
      (a₂ := ⟨j₂.1, j₂.isLt.trans_eq hc_len.symm⟩) heq))
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((SimpleCycle.mem_edges_ofWalk_iff c hc _).mp he)
    exact ⟨⟨i, hc_len ▸ hi⟩, Finset.mem_univ _, rfl⟩
  · intro j _; rw [hedge j]

/-- **Squarefree simple-cycle extraction at polynomial level**: for `3 ≤ k`, the squarefree part
of $\mathrm{tr}((X M)^k)$ for `M = weightedAdjMatrix G wg` equals $2 k$ times the sum over all
unoriented simple $k$-cycles $\gamma \in \mathcal{C}_k(G)$ of
$\mathrm{wg}(\gamma) \prod_{v \in V(\gamma)} x_v$. -/
theorem squarefreePart_trace_vertexVarMatrix_mul_pow {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R)
    {k : ℕ} (hk : 3 ≤ k) :
    squarefreePart
        (((vertexVarMatrix V R * (weightedAdjMatrix G wg).map MvPolynomial.C) ^ k).trace) =
      (2 * k) • ∑ γ ∈ G.cyclesOfLength k,
        MvPolynomial.C (cycleWeight wg γ) * ∏ v ∈ γ.verts, MvPolynomial.X v := by
  have : NeZero k := ⟨by omega⟩
  let M := weightedAdjMatrix G wg
  rw [trace_vertexVarMatrix_mul_pow M, squarefreePart_sum]
  let P : (Fin k → V) → Prop :=
    fun w ↦ Function.Injective w ∧ ∀ j : Fin k, G.Adj (w j) (w (j + 1))
  have hterm : ∀ w : Fin k → V,
      squarefreePart
          ((∏ j : Fin k, MvPolynomial.X (w j)) *
            MvPolynomial.C (∏ j : Fin k, M (w j) (w (j + 1)))) =
        if P w then
          MvPolynomial.C (∏ j : Fin k, M (w j) (w (j + 1))) *
            ∏ j : Fin k, MvPolynomial.X (w j)
        else 0 := by
    intro w
    let d : V →₀ ℕ := ∑ j : Fin k, Finsupp.single (w j) 1
    have hmon :
        (∏ j : Fin k, MvPolynomial.X (w j)) *
            MvPolynomial.C (∏ j : Fin k, M (w j) (w (j + 1))) =
          MvPolynomial.monomial d (∏ j : Fin k, M (w j) (w (j + 1))) := by
      rw [prod_X_tuple_eq_monomial w, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    have hd_inj : IsSquarefreeMonomial d ↔ Function.Injective w := by
      have hd_apply : ∀ v : V, d v = (Finset.univ.filter fun j : Fin k ↦ w j = v).card :=
        fun v ↦ by
          simp [d, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Finset.sum_boole]
      rw [isSquarefreeMonomial_iff]
      constructor
      · intro hd j₁ j₂ heq
        by_contra hne
        have hsub :
            ({j₁, j₂} : Finset (Fin k)) ⊆ Finset.univ.filter fun j : Fin k ↦ w j = w j₁ := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
        have h2 : 2 ≤ d (w j₁) := by
          rw [hd_apply, ← Finset.card_pair hne]; exact Finset.card_le_card hsub
        have h1 := hd (w j₁); omega
      · intro hinj v
        rw [hd_apply]
        exact Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
          hinj ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)
    classical
    by_cases hPw : P w
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hPw h, hmon, squarefreePart_monomial,
        ite_eq_left_iff.mpr fun h ↦ absurd (hd_inj.mpr hPw.1) h, prod_X_tuple_eq_monomial w,
        MvPolynomial.C_mul_monomial, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hPw h).elim]
      by_cases hinj : Function.Injective w
      · have hnotadj : ¬ ∀ j : Fin k, G.Adj (w j) (w (j + 1)) := fun hadj ↦ hPw ⟨hinj, hadj⟩
        rw [hmon, walk_weight_eq_zero_of_not_forall_adj G wg hnotadj, MvPolynomial.monomial_zero,
          squarefreePart_zero]
      · rw [hmon, squarefreePart_monomial,
          ite_eq_right_iff.mpr fun h ↦ (hinj (hd_inj.mp h)).elim]
  classical
  have hrestrict :
      (∑ w : Fin k → V,
          squarefreePart
            ((∏ j : Fin k, MvPolynomial.X (w j)) *
              MvPolynomial.C (∏ j : Fin k, M (w j) (w (j + 1))))) =
        ∑ w : Subtype P,
          MvPolynomial.C (∏ j : Fin k, M (w.1 j) (w.1 (j + 1))) *
            ∏ j : Fin k, MvPolynomial.X (w.1 j) := by
    simp_rw [hterm, ← Finset.sum_filter]
    exact (Finset.sum_bij (fun (w : Subtype P) _ ↦ w.1)
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  let toCycle : Subtype P → SimpleCycle G := fun w ↦
    SimpleCycle.ofWalk (walkOfTuple w.1 w.2.2) (isCycle_walkOfTuple hk w.1 w.2.1 w.2.2)
  have hterm_cycle : ∀ w : Subtype P,
      MvPolynomial.C (∏ j : Fin k, M (w.1 j) (w.1 (j + 1))) *
          (∏ j : Fin k, (MvPolynomial.X (w.1 j) : MvPolynomial V R)) =
        MvPolynomial.C (cycleWeight wg (toCycle w)) *
          ∏ v ∈ (toCycle w).verts, MvPolynomial.X v := by
    intro w
    rw [prod_weightedAdjMatrix_walkOfTuple G wg hk w.1 w.2.1 w.2.2,
      verts_ofWalk_walkOfTuple_eq_image hk w.1 w.2.1 w.2.2,
      Finset.prod_image fun _ _ _ _ h ↦ w.2.1 h]
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Subtype P)), toCycle w ∈ G.cyclesOfLength k := by
    intro w _
    rw [mem_cyclesOfLength]
    dsimp [toCycle]
    rw [SimpleCycle.length_ofWalk, length_walkOfTuple]
  rw [hrestrict]
  simp_rw [hterm_cycle]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [Finset.sum_eq_card_nsmul fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]]
  congr 1
  have hγ_len : γ.length = k := (mem_cyclesOfLength G k γ).mp hγ
  let e := cycleTupleEquivCycleWalk hk (G := G)
  have htoCycle_e : ∀ w : Subtype P,
      toCycle w = SimpleCycle.ofWalk (e w).1.2.1 (e w).2 := fun _ ↦ rfl
  have htoCycle_symm : ∀ x : {x : Σ u : V, {c : G.Walk u u // c.length = k} // x.2.1.IsCycle},
      toCycle (e.symm x) = SimpleCycle.ofWalk x.1.2.1 x.2 := fun x ↦ by
    rw [htoCycle_e, e.apply_symm_apply]
  have heq_card :
      (Finset.univ.filter (fun w : Subtype P ↦ toCycle w = γ)).card =
        Nat.card {x : Σ u : V, {c : G.Walk u u // c.length = γ.length} //
          ∃ hc : x.2.1.IsCycle, SimpleCycle.ofWalk x.2.1 hc = γ} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    have h1 :
        ↥(Finset.univ.filter (fun w : Subtype P ↦ toCycle w = γ)) ≃
          {x : Σ u : V, {c : G.Walk u u // c.length = k} //
            ∃ hc : x.2.1.IsCycle, SimpleCycle.ofWalk x.2.1 hc = γ} :=
      ⟨fun x ↦ ⟨(e x.1).1, (e x.1).2,
          by rw [← htoCycle_e x.1]; exact (Finset.mem_filter.mp x.2).2⟩,
        fun x ↦ ⟨e.symm ⟨x.1, x.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [htoCycle_symm ⟨x.1, x.2.1⟩]; exact x.2.2⟩⟩,
        fun x ↦ Subtype.ext (e.left_inv x.1),
        fun x ↦ by
          have hr : (e (e.symm ⟨x.1, x.2.1⟩)).1 = x.1 :=
            congrArg Subtype.val (e.right_inv ⟨x.1, x.2.1⟩)
          exact Subtype.ext hr⟩
    exact h1.trans (by subst hγ_len; exact Equiv.refl _)
  rw [heq_card, card_cycleWalkFiber γ, hγ_len]

/-- **Squarefree simple-cycle extraction at scalar level**: for `3 ≤ k`, `squarefreeExtract` of
$\mathrm{tr}((X M)^k)$ for `M = weightedAdjMatrix G wg` equals `(2 * k) • cycleWeightSum G wg k`. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_pow {V R : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wg : Sym2 V → R) {k : ℕ} (hk : 3 ≤ k) :
    squarefreeExtract
        (((vertexVarMatrix V R * (weightedAdjMatrix G wg).map MvPolynomial.C) ^ k).trace) =
      (2 * k) • cycleWeightSum G wg k := by
  rw [squarefreeExtract_def, squarefreePart_trace_vertexVarMatrix_mul_pow G wg hk,
    map_nsmul, MvPolynomial.eval_sum, cycleWeightSum_def]
  congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  simp

/-- Ring-multiplication form of `squarefreeExtract_trace_vertexVarMatrix_mul_pow`. -/
theorem two_mul_cycleWeightSum_eq_squarefreeExtract {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R)
    {k : ℕ} (hk : 3 ≤ k) :
    (2 * (k : R)) * cycleWeightSum G wg k =
      squarefreeExtract
        (((vertexVarMatrix V R * (weightedAdjMatrix G wg).map MvPolynomial.C) ^ k).trace) := by
  rw [squarefreeExtract_trace_vertexVarMatrix_mul_pow G wg hk, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]

/-- **Exact fraction form over any $\mathbb{Q}$-algebra**: for `3 ≤ k`,
$C_k(M) = \frac{1}{2 k} \, \mathrm{sq}(\mathrm{tr}((X M)^k))$. -/
theorem cycleWeightSum_eq_div_two_mul_squarefreeExtract {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wg : Sym2 V → R) {k : ℕ} (hk : 3 ≤ k) :
    cycleWeightSum G wg k =
      (1 / (2 * (k : ℚ)) : ℚ) •
        squarefreeExtract
          (((vertexVarMatrix V R * (weightedAdjMatrix G wg).map MvPolynomial.C) ^ k).trace) := by
  rw [squarefreeExtract_trace_vertexVarMatrix_mul_pow G wg hk,
    ← Nat.cast_smul_eq_nsmul ℚ (2 * k), smul_smul, Nat.cast_mul, Nat.cast_ofNat]
  have hk0 : (2 * (k : ℚ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [one_div_mul_cancel hk0, one_smul]

/-- Field-division form of `cycleWeightSum_eq_div_two_mul_squarefreeExtract` over any
characteristic-zero field `K`. -/
theorem cycleWeightSum_eq_div_squarefreeExtract {V K : Type*} [Fintype V] [DecidableEq V]
    [Field K] [CharZero K] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → K)
    {k : ℕ} (hk : 3 ≤ k) :
    cycleWeightSum G wg k =
      squarefreeExtract
        (((vertexVarMatrix V K * (weightedAdjMatrix G wg).map MvPolynomial.C) ^ k).trace) /
        (2 * (k : K)) := by
  have hk0 : (2 * (k : K)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [eq_div_iff hk0, mul_comm, two_mul_cycleWeightSum_eq_squarefreeExtract G wg hk]

/-- Rational multivariate polynomial specialization: for edge weights in `MvPolynomial σ ℚ` and
`3 ≤ k`, `cycleWeightSum G wg k` equals `MvPolynomial.C (1 / (2 * k))` times the squarefree
extraction of $\mathrm{tr}((X M)^k)$. -/
theorem cycleWeightSum_mvPolynomial_rat_eq_C_div_mul_squarefreeExtract {V σ : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → MvPolynomial σ ℚ)
    {k : ℕ} (hk : 3 ≤ k) :
    cycleWeightSum G wg k =
      MvPolynomial.C (1 / (2 * (k : ℚ))) *
        squarefreeExtract
          (((vertexVarMatrix V (MvPolynomial σ ℚ) *
            (weightedAdjMatrix G wg).map MvPolynomial.C) ^ k).trace) := by
  rw [cycleWeightSum_eq_div_two_mul_squarefreeExtract G wg hk, MvPolynomial.smul_eq_C_mul]

/-- Diagram-level squarefree trace formula for $2 k \, CB_k(D; w, r)$ (`3 ≤ k`). -/
theorem two_mul_cbPoly_eq_squarefreeExtract_trace {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 3 ≤ k) :
    (2 * (k : MvPolynomial (Fin 2) ℤ)) * D.cbPoly hAlt k =
      squarefreeExtract
        (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℤ) *
          (D.blackWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace) := by
  rw [cbPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega),
    blackWeightedAdjMatrix_eq_weightedAdjMatrix,
    two_mul_cycleWeightSum_eq_squarefreeExtract _ _ hk]

/-- Diagram-level squarefree trace formula for $2 k \, CW_k(D; w, r)$ (`3 ≤ k`). -/
theorem two_mul_cwPoly_eq_squarefreeExtract_trace {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 3 ≤ k) :
    (2 * (k : MvPolynomial (Fin 2) ℤ)) * D.cwPoly hAlt k =
      squarefreeExtract
        (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℤ) *
          (D.whiteWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace) := by
  rw [cwPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega),
    whiteWeightedAdjMatrix_eq_weightedAdjMatrix,
    two_mul_cycleWeightSum_eq_squarefreeExtract _ _ hk]

/-- Exact $1 / (2 k)$ formula in $\mathbb{Q}[w, r]$ for $CB_k(D; w, r)$ (`3 ≤ k`). -/
theorem map_rat_cbPoly_eq_C_div_mul_squarefreeExtract_trace {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 3 ≤ k) :
    MvPolynomial.map (Int.castRingHom ℚ) (D.cbPoly hAlt k) =
      MvPolynomial.C (1 / (2 * (k : ℚ))) *
        MvPolynomial.map (Int.castRingHom ℚ)
          (squarefreeExtract
            (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℤ) *
              (D.blackWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace)) := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom ℚ))
    (two_mul_cbPoly_eq_squarefreeExtract_trace D hAlt hk)
  rw [map_mul, map_mul, map_ofNat, map_natCast] at h
  rw [← h, ← mul_assoc]
  have hk0 : (2 * (k : ℚ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hC :
      MvPolynomial.C (1 / (2 * (k : ℚ))) *
          (2 * (k : MvPolynomial (Fin 2) ℚ)) = 1 := by
    have hcast : (2 * (k : MvPolynomial (Fin 2) ℚ)) = MvPolynomial.C (2 * (k : ℚ)) := by
      rw [map_mul, map_ofNat, map_natCast]
    rw [hcast, ← MvPolynomial.C_mul, one_div_mul_cancel hk0, MvPolynomial.C_1]
  rw [hC, one_mul]

/-- Exact $1 / (2 k)$ formula in $\mathbb{Q}[w, r]$ for $CW_k(D; w, r)$ (`3 ≤ k`). -/
theorem map_rat_cwPoly_eq_C_div_mul_squarefreeExtract_trace {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 3 ≤ k) :
    MvPolynomial.map (Int.castRingHom ℚ) (D.cwPoly hAlt k) =
      MvPolynomial.C (1 / (2 * (k : ℚ))) *
        MvPolynomial.map (Int.castRingHom ℚ)
          (squarefreeExtract
            (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℤ) *
              (D.whiteWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace)) := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom ℚ))
    (two_mul_cwPoly_eq_squarefreeExtract_trace D hAlt hk)
  rw [map_mul, map_mul, map_ofNat, map_natCast] at h
  rw [← h, ← mul_assoc]
  have hk0 : (2 * (k : ℚ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hC :
      MvPolynomial.C (1 / (2 * (k : ℚ))) *
          (2 * (k : MvPolynomial (Fin 2) ℚ)) = 1 := by
    have hcast : (2 * (k : MvPolynomial (Fin 2) ℚ)) = MvPolynomial.C (2 * (k : ℚ)) := by
      rw [map_mul, map_ofNat, map_natCast]
    rw [hcast, ← MvPolynomial.C_mul, one_div_mul_cancel hk0, MvPolynomial.C_1]
  rw [hC, one_mul]

end CycleExtraction

/-! ### 3. Exceptional Indices $k = 1, 2$ and Even-Exponent Halving -/

section ExceptionalIndices

/-- For $k = 1$, if `M` has zero diagonal then $\mathrm{tr}(X M) = 0$. -/
theorem trace_vertexVarMatrix_mul_one_eq_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] {M : Matrix V V R} (hdiag : ∀ i, M i i = 0) :
    (vertexVarMatrix V R * M.map MvPolynomial.C).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, vertexVarMatrix_mul_map_apply, hdiag i, map_zero, mul_zero]

/-- Power-`1` form of `trace_vertexVarMatrix_mul_one_eq_zero`. -/
theorem trace_vertexVarMatrix_mul_pow_one_eq_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] {M : Matrix V V R} (hdiag : ∀ i, M i i = 0) :
    ((vertexVarMatrix V R * M.map MvPolynomial.C) ^ 1).trace = 0 := by
  rw [pow_one, trace_vertexVarMatrix_mul_one_eq_zero hdiag]

/-- For $k = 1$, `squarefreeExtract` of $\mathrm{tr}(X M)$ vanishes when `M` has zero diagonal. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_one_eq_zero {V R : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] {M : Matrix V V R} (hdiag : ∀ i, M i i = 0) :
    squarefreeExtract ((vertexVarMatrix V R * M.map MvPolynomial.C).trace) = 0 := by
  rw [trace_vertexVarMatrix_mul_one_eq_zero hdiag, squarefreeExtract_zero]

/-- Power-`1` form of `squarefreeExtract_trace_vertexVarMatrix_mul_one_eq_zero`. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_pow_one_eq_zero {V R : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] {M : Matrix V V R} (hdiag : ∀ i, M i i = 0) :
    squarefreeExtract (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ 1).trace) = 0 := by
  rw [trace_vertexVarMatrix_mul_pow_one_eq_zero hdiag, squarefreeExtract_zero]

/-- For any `weightedAdjMatrix G wg`, $\mathrm{tr}(X M) = 0$. -/
@[simp]
theorem trace_vertexVarMatrix_mul_weightedAdjMatrix_eq_zero {V R : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wg : Sym2 V → R) :
    (vertexVarMatrix V R * (weightedAdjMatrix G wg).map MvPolynomial.C).trace = 0 :=
  trace_vertexVarMatrix_mul_one_eq_zero (weightedAdjMatrix_diag G wg)

/-- For $k = 2$ and any matrix `M`, `squarefreeExtract` of $\mathrm{tr}((X M)^2)$ sums the
off-diagonal products `M u v * M v u` over `v ≠ u`. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_two {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (M : Matrix V V R) :
    squarefreeExtract (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ 2).trace) =
      ∑ u : V, ∑ v ∈ Finset.univ with v ≠ u, M u v * M v u := by
  rw [trace_vertexVarMatrix_mul_pow M (k := 2), squarefreeExtract_sum,
    ← (piFinTwoEquiv (fun _ ↦ V)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hprodX :
      (∏ t : Fin 2, (MvPolynomial.X ((piFinTwoEquiv (fun _ ↦ V)).symm (u, v) t) :
        MvPolynomial V R)) = MvPolynomial.X u * MvPolynomial.X v := by
    rw [Fin.prod_univ_two]; rfl
  have hprodM :
      (∏ t : Fin 2, M ((piFinTwoEquiv (fun _ ↦ V)).symm (u, v) t)
          ((piFinTwoEquiv (fun _ ↦ V)).symm (u, v) (t + 1))) = M u v * M v u := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprodX, hprodM]
  by_cases hvu : v = u
  · subst hvu
    have hmon :
        (MvPolynomial.X v * MvPolynomial.X v : MvPolynomial V R) *
            MvPolynomial.C (M v v * M v v) =
          MvPolynomial.monomial (Finsupp.single v 2) (M v v * M v v) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_comm,
        MvPolynomial.C_mul_monomial, mul_one, ← Finsupp.single_add]
    have hnot_sf : ¬ IsSquarefreeMonomial (Finsupp.single v 2) := by
      rw [isSquarefreeMonomial_single]; omega
    rw [hmon, squarefreeExtract_monomial, ite_eq_right_iff.mpr fun h ↦ (hnot_sf h).elim]
    simp
  · have hsf : IsSquarefreeMonomial (Finsupp.single u 1 + Finsupp.single v 1) := by
      rw [isSquarefreeMonomial_iff]
      intro x
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hux : u = x
      · have hvx : v ≠ x := fun h ↦ hvu (h.trans hux.symm)
        simp [hux, hvx]
      · by_cases hvx : v = x <;> simp [hux, hvx]
    have hmon :
        (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V R) *
            MvPolynomial.C (M u v * M v u) =
          MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (M u v * M v u) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_comm,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, squarefreeExtract_monomial, ite_eq_left_iff.mpr fun h ↦ absurd hsf h,
      ite_eq_left_iff.mpr fun h ↦ absurd hvu h]

/-- Symmetric-matrix form of `squarefreeExtract_trace_vertexVarMatrix_mul_two`:
$\mathrm{sq}(\mathrm{tr}((X M)^2)) = \sum_{u \ne v} m_{u v}^2$. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_two_of_isSymm {V R : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] {M : Matrix V V R} (hM : Mᵀ = M) :
    squarefreeExtract (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ 2).trace) =
      ∑ u : V, ∑ v ∈ Finset.univ with v ≠ u, M u v ^ 2 := by
  rw [squarefreeExtract_trace_vertexVarMatrix_mul_two]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hsym : M v u = M u v := congrFun (congrFun hM u) v
  rw [hsym, sq]

/-- For $k = 2$ and `M = weightedAdjMatrix G wg`,
$\mathrm{sq}(\mathrm{tr}((X M)^2)) = 2 \sum_{e \in E(G)} \mathrm{wg}(e)^2$. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_two_weightedAdjMatrix {V R : Type*}
    [Fintype V] [DecidableEq V] [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wg : Sym2 V → R) :
    squarefreeExtract
        (((vertexVarMatrix V R * (weightedAdjMatrix G wg).map MvPolynomial.C) ^ 2).trace) =
      2 * ∑ e ∈ G.edgeFinset, wg e ^ 2 := by
  rw [squarefreeExtract_trace_vertexVarMatrix_mul_two_of_isSymm (transpose_weightedAdjMatrix G wg)]
  let S : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  have h1 :
      (∑ u : V, ∑ v ∈ Finset.univ with v ≠ u, weightedAdjMatrix G wg u v ^ 2) =
        ∑ p ∈ S, wg s(p.1, p.2) ^ 2 := by
    calc (∑ u : V, ∑ v ∈ Finset.univ with v ≠ u, weightedAdjMatrix G wg u v ^ 2)
        = ∑ u : V, ∑ v : V, if G.Adj u v then wg s(u, v) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases h : G.Adj u v
            · have hvu : v ≠ u := h.ne.symm
              simp [h, hvu]
            · by_cases hvu : v = u <;> simp [h, hvu]
      _ = ∑ p ∈ S, wg s(p.1, p.2) ^ 2 := by
            rw [← Fintype.sum_prod_type', Finset.sum_filter]
  have hmaps : ∀ p ∈ S, (fun q : V × V ↦ s(q.1, q.2)) p ∈ G.edgeFinset := fun p hp ↦
    G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hfilt : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨r₁, r₂⟩ ↦ Or.inl (Prod.ext r₁ r₂))
          (fun ⟨r₁, r₂⟩ ↦ Or.inr (Prod.ext r₁ r₂)),
        fun h ↦ h.elim (fun h' ↦ h' ▸ ⟨huv, Or.inl ⟨rfl, rfl⟩⟩)
          (fun h' ↦ h' ▸ ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩)⟩
    have hne : (u, v) ≠ (v, u) := fun h ↦ huv.ne (congrArg Prod.fst h)
    rw [hfilt, Finset.sum_pair hne]
    simp only [Sym2.eq_swap]
    ring

/-- Consolidated black Tait specialization at $k = 2$: `squarefreeExtract` of
$\mathrm{tr}((X_B \overline{A}_B)^2)$ equals $2 \, CB_2(D; w^2, r^2)$. -/
theorem squarefreeExtract_trace_blackWeightedAdjMatrix_two {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    squarefreeExtract
        (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℤ) *
          (D.blackWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ 2).trace) =
      2 * KnotTheory.cwrSqSubst (D.cbPoly hAlt 2) := by
  rw [blackWeightedAdjMatrix_eq_weightedAdjMatrix,
    squarefreeExtract_trace_vertexVarMatrix_mul_two_weightedAdjMatrix, D.cwrSqSubst_cbPoly_two]

/-- Consolidated white Tait specialization at $k = 2$: `squarefreeExtract` of
$\mathrm{tr}((X_W \overline{A}_W)^2)$ equals $2 \, CW_2(D; w^2, r^2)$. -/
theorem squarefreeExtract_trace_whiteWeightedAdjMatrix_two {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    squarefreeExtract
        (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℤ) *
          (D.whiteWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ 2).trace) =
      2 * KnotTheory.cwrSqSubst (D.cwPoly hAlt 2) := by
  rw [whiteWeightedAdjMatrix_eq_weightedAdjMatrix,
    squarefreeExtract_trace_vertexVarMatrix_mul_two_weightedAdjMatrix, D.cwrSqSubst_cwPoly_two]

private lemma even_and_half_eq_iff (d m : Fin 2 →₀ ℕ) :
    ((Even (d 0) ∧ Even (d 1)) ∧
      (Finsupp.equivFunOnFinite.symm fun i ↦ d i / 2) = m) ↔ d = 2 • m := by
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hm⟩
    have hm_apply : ∀ i : Fin 2, d i / 2 = m i := fun i ↦ by
      rw [← hm, Finsupp.coe_equivFunOnFinite_symm]
    ext i
    have h0 := hm_apply 0
    have h1 := hm_apply 1
    fin_cases i
    · simp only [Fin.zero_eta, Finsupp.smul_apply, smul_eq_mul]; omega
    · simp only [Fin.mk_one, Finsupp.smul_apply, smul_eq_mul]; omega
  · rintro rfl
    refine ⟨⟨⟨m 0, ?_⟩, ⟨m 1, ?_⟩⟩, ?_⟩
    · simp only [Finsupp.smul_apply, smul_eq_mul]; omega
    · simp only [Finsupp.smul_apply, smul_eq_mul]; omega
    · ext i
      rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.smul_apply, smul_eq_mul]
      omega

private noncomputable def evenExpHalfFun {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  ∑ d ∈ P.support,
    if Even (d 0) ∧ Even (d 1) then
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ d i / 2) (P.coeff d)
    else 0

private lemma coeff_evenExpHalfFun {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin 2) R)
    (m : Fin 2 →₀ ℕ) :
    (evenExpHalfFun P).coeff m = P.coeff (2 • m) := by
  classical
  rw [evenExpHalfFun, MvPolynomial.coeff_sum]
  have hterm : ∀ d : Fin 2 →₀ ℕ,
      (if Even (d 0) ∧ Even (d 1) then
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ d i / 2) (P.coeff d)
        else 0).coeff m =
        if d = 2 • m then P.coeff d else 0 := by
    intro d
    by_cases hev : Even (d 0) ∧ Even (d 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, MvPolynomial.coeff_monomial]
      by_cases hdm : (Finsupp.equivFunOnFinite.symm fun i ↦ d i / 2) = m
      · have hd : d = 2 • m := (even_and_half_eq_iff d m).mp ⟨hev, hdm⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hdm h, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
      · have hd : d ≠ 2 • m := fun h ↦ hdm ((even_and_half_eq_iff d m).mpr h).2
        rw [ite_eq_right_iff.mpr fun h ↦ (hdm h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
    · have hd : d ≠ 2 • m := fun h ↦ hev ((even_and_half_eq_iff d m).mpr h).1
      rw [ite_eq_right_iff.mpr fun h ↦ (hev h).elim, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hm : 2 • m ∈ P.support
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    exact (MvPolynomial.notMem_support_iff.mp hm).symm

/-- Linear map $w^2 \mapsto w, r^2 \mapsto r$ sending `monomial d c` to
`monomial (d / 2) c` when `d 0` and `d 1` are both even, and to `0` otherwise. -/
noncomputable def evenExpHalf {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R where
  toFun := evenExpHalfFun
  map_add' P Q := by
    ext m
    simp [coeff_evenExpHalfFun, AddMonoidAlgebra.coeff_add]
  map_smul' r P := by
    ext m
    simp [coeff_evenExpHalfFun]

/-- Support-sum formula for `evenExpHalf`. -/
theorem evenExpHalf_def {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin 2) R) :
    evenExpHalf P =
      ∑ d ∈ P.support,
        if Even (d 0) ∧ Even (d 1) then
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ d i / 2) (P.coeff d)
        else 0 := by
  rfl

/-- Coefficientwise characterization of `evenExpHalf`: the `m`-th coefficient of `evenExpHalf P`
is `P.coeff (2 • m)`. -/
@[simp, grind =]
theorem coeff_evenExpHalf {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin 2) R)
    (m : Fin 2 →₀ ℕ) :
    (evenExpHalf P).coeff m = P.coeff (2 • m) := by
  exact coeff_evenExpHalfFun P m

/-- Action of `evenExpHalf` on a single monomial `monomial d c`. -/
@[simp]
theorem evenExpHalf_monomial {R : Type*} [CommSemiring R] (d : Fin 2 →₀ ℕ) (c : R) :
    evenExpHalf (MvPolynomial.monomial d c) =
      if Even (d 0) ∧ Even (d 1) then
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ d i / 2) c
      else 0 := by
  classical
  ext m
  rw [coeff_evenExpHalf, MvPolynomial.coeff_monomial]
  by_cases hev : Even (d 0) ∧ Even (d 1)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, MvPolynomial.coeff_monomial]
    by_cases hd : d = 2 • m
    · have hdm : (Finsupp.equivFunOnFinite.symm fun i ↦ d i / 2) = m :=
        ((even_and_half_eq_iff d m).mpr hd).2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h, ite_eq_left_iff.mpr fun h ↦ absurd hdm h]
    · have hdm : (Finsupp.equivFunOnFinite.symm fun i ↦ d i / 2) ≠ m :=
        fun h ↦ hd ((even_and_half_eq_iff d m).mp ⟨hev, h⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim, ite_eq_right_iff.mpr fun h ↦ (hdm h).elim]
  · have hd : d ≠ 2 • m := fun h ↦ hev ((even_and_half_eq_iff d m).mpr h).1
    rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim, ite_eq_right_iff.mpr fun h ↦ (hev h).elim,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- `evenExpHalf` is a left inverse to the squaring substitution `KnotTheory.cwrSqSubst`
($w \mapsto w^2, r \mapsto r^2$) on $\mathbb{Z}[w, r]$. -/
@[simp]
theorem evenExpHalf_cwrSqSubst (P : MvPolynomial (Fin 2) ℤ) :
    evenExpHalf (KnotTheory.cwrSqSubst P) = P := by
  have hmon_rep : ∀ (e : Fin 2 →₀ ℕ) (c : ℤ),
      c • ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ e 0 * MvPolynomial.X 1 ^ e 1) =
        MvPolynomial.monomial e c := fun e c ↦ by
    have he : Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
      ext i; fin_cases i <;> simp
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
      one_pow, one_pow, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one,
      Finsupp.smul_single_one, Finsupp.smul_single_one, he]
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hsubst :
        KnotTheory.cwrSqSubst (MvPolynomial.monomial d c) =
          MvPolynomial.monomial (2 • d) c := by
      rw [← hmon_rep d c, map_zsmul, map_mul, map_pow, map_pow,
        KnotTheory.cwrSqSubst_X, KnotTheory.cwrSqSubst_X, ← pow_mul, ← pow_mul]
      have h0 : 2 * d 0 = (2 • d) 0 := by simp
      have h1 : 2 * d 1 = (2 • d) 1 := by simp
      rw [h0, h1, hmon_rep (2 • d) c]
    rw [hsubst]
    ext m
    rw [coeff_evenExpHalf, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hinj : (2 • d = 2 • m) ↔ d = m := by
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      ext i
      have hi := congrArg (fun f : Fin 2 →₀ ℕ ↦ f i) h
      simp only [Finsupp.smul_apply, smul_eq_mul] at hi
      omega
    simp only [hinj]
  | add P Q ihP ihQ =>
    rw [map_add, map_add, ihP, ihQ]

/-- Applying `evenExpHalf` to the $k = 2$ squarefree trace extraction on `blackWeightedAdjMatrix`
recovers $2 \, CB_2(D; w, r)$ itself. -/
theorem evenExpHalf_squarefreeExtract_trace_blackWeightedAdjMatrix_two {n : ℕ}
    (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    evenExpHalf
        (squarefreeExtract
          (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℤ) *
            (D.blackWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ 2).trace)) =
      2 * D.cbPoly hAlt 2 := by
  rw [squarefreeExtract_trace_blackWeightedAdjMatrix_two, two_mul, map_add,
    evenExpHalf_cwrSqSubst, ← two_mul]

/-- Applying `evenExpHalf` to the $k = 2$ squarefree trace extraction on `whiteWeightedAdjMatrix`
recovers $2 \, CW_2(D; w, r)$ itself. -/
theorem evenExpHalf_squarefreeExtract_trace_whiteWeightedAdjMatrix_two {n : ℕ}
    (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    evenExpHalf
        (squarefreeExtract
          (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℤ) *
            (D.whiteWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ 2).trace)) =
      2 * D.cwPoly hAlt 2 := by
  rw [squarefreeExtract_trace_whiteWeightedAdjMatrix_two, two_mul, map_add,
    evenExpHalf_cwrSqSubst, ← two_mul]

end ExceptionalIndices

end Papers.arxiv_2608_06372
