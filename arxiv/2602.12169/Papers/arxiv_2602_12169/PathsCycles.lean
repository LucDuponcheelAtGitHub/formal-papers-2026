module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ton That Quoc Tan, "Independence
   Polynomials of graphs and degree of $h$-polynomials of edge ideals", arXiv:2602.12169v2,
   https://arxiv.org/abs/2602.12169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12169.Elimination
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Section 4.1: Paths and Cycles (`arXiv:2602.12169v2`)

Formalizes Section 4.1 on paths `P_n` (`n ≥ 1`) and cycles `C_n` (`n ≥ 3`), using canonical
`SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, and `SimpleGraph.IsLeaf`.

## Source correspondence

`h-polynomialV5.tex:715-793`:
- Path recurrences (`Lemma \ref{Recusive}`, `L727-743`): `independencePolynomial_pathGraph_add_two`,
  `independencePolynomial_pathGraph_add_three`, `isElimVertex_pathGraph_two`.
- Path `-1` evaluations and derivative (`L729-748`, `\ref{3k}`, `\ref{3k+2}`):
  `independencePolynomial_eval_neg_one_pathGraph_three_mul`,
  `independencePolynomial_eval_neg_one_pathGraph_three_mul_add_two`,
  `independencePolynomial_eval_neg_one_pathGraph_three_mul_add_one`,
  `derivative_independencePolynomial_eval_neg_one_pathGraph_three_mul_add_one`.
- `Theorem \ref{pathmain}` and $a$-invariant `Corollary` (`L719-755`):
  `natDegree_hPoly_pathGraph_eq_iff`, `natDegree_hPoly_pathGraph_eq_sub_one_iff`, `pathmain`,
  `aInvariant_pathGraph_eq`, `aInvariant_pathGraph`.
- `Lemma \ref{cycle}`, `Theorem \ref{cyclemain}`, and `Corollary` (`L759-793`):
  `independencePolynomial_cycleGraph_of_four_le`,
  `independencePolynomial_eval_neg_one_cycleGraph`, `natDegree_hPoly_cycleGraph`,
  `aInvariant_cycleGraph`.
-/

public section

namespace Papers.arxiv_2602_12169

open SimpleGraph

/-! ### Helper for First-Derivative Degree Drop -/

private lemma natDegree_hPoly_eq_indepNum_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h0 : G.independencePolynomial.eval (-1) = 0)
    (h1 : (Polynomial.derivative G.independencePolynomial).eval (-1) ≠ 0) :
    (hPoly G).natDegree = G.indepNum - 1 := by
  classical
  have hfind : Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G) = 1 := by
    refine le_antisymm ?_ ?_
    · exact Nat.find_min' (exists_iterate_derivative_eval_neg_one_ne_zero G) (by simpa using h1)
    · by_contra hlt
      have hzero : Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G) = 0 := by omega
      have hspec := Nat.find_spec (exists_iterate_derivative_eval_neg_one_ne_zero G)
      rw [hzero] at hspec
      exact hspec (by simpa using h0)
  rw [natDegree_hPoly_eq_indepNum_sub_min G, hfind]

private lemma one_le_indepNum_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    1 ≤ G.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hind : G.IsIndepSet ({v} : Finset V) := by simp [IsIndepSet]
  simpa using SimpleGraph.IsIndepSet.card_le_indepNum hind

/-! ### Path Recurrences and Elimination Step -/

section PathRecurrences

/-- The empty path `P_0` has independence polynomial `1`. -/
theorem independencePolynomial_pathGraph_zero :
    (pathGraph 0).independencePolynomial = 1 :=
  independencePolynomial_of_isEmpty (pathGraph 0)

/-- The single-vertex path `P_1` has independence polynomial `1 + t`. -/
theorem independencePolynomial_pathGraph_one :
    (pathGraph 1).independencePolynomial = 1 + Polynomial.X :=
  independencePolynomial_of_unique (pathGraph 1)

/-- Deleting endpoint `0` from `pathGraph (n + 2)` yields a graph isomorphic to
`pathGraph (n + 1)`. -/
def pathGraph_add_two_deleteVertex_zero_iso (n : ℕ) :
    (pathGraph (n + 2)).deleteVertex 0 ≃g pathGraph (n + 1) where
  toFun x := ⟨x.1.val - 1, by
    have hx : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
    have hlt := x.1.isLt
    omega⟩
  invFun j := ⟨⟨j.val + 1, by have := j.isLt; omega⟩, by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero] at this
    omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have hx : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
    dsimp only
    omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    omega
  map_rel_iff' {a b} := by
    have ha : a.1.val ≠ 0 := fun h ↦ a.2 (Fin.ext h)
    have hb : b.1.val ≠ 0 := fun h ↦ b.2 (Fin.ext h)
    simp only [Equiv.coe_fn_mk, pathGraph_adj, SimpleGraph.deleteVertex_adj]
    omega

/-- Deleting the closed neighborhood of endpoint `0` from `pathGraph (n + 2)` yields a graph
isomorphic to `pathGraph n`. -/
def pathGraph_add_two_deleteClosedNeighborhood_zero_iso (n : ℕ) :
    (pathGraph (n + 2)).deleteClosedNeighborhood 0 ≃g pathGraph n where
  toFun x := ⟨x.1.val - 2, by
    have hnot : x.1 ≠ 0 ∧ ¬ (pathGraph (n + 2)).Adj 0 x.1 := by
      simpa [SimpleGraph.mem_closedNeighborSet, not_or] using x.2
    have h0 : x.1.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
    have h1 : x.1.val ≠ 1 := fun h ↦ hnot.2 ((pathGraph_adj).mpr (Or.inl (by simp [h])))
    have hlt := x.1.isLt
    omega⟩
  invFun j := ⟨⟨j.val + 2, by have := j.isLt; omega⟩, by
    rw [SimpleGraph.mem_closedNeighborSet]
    rintro (h | hadj)
    · have := congrArg Fin.val h
      simp only [Fin.val_zero] at this
      omega
    · rw [pathGraph_adj] at hadj
      simp only [Fin.val_zero] at hadj
      omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have hnot : x.1 ≠ 0 ∧ ¬ (pathGraph (n + 2)).Adj 0 x.1 := by
      simpa [SimpleGraph.mem_closedNeighborSet, not_or] using x.2
    have h0 : x.1.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
    have h1 : x.1.val ≠ 1 := fun h ↦ hnot.2 ((pathGraph_adj).mpr (Or.inl (by simp [h])))
    dsimp only
    omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    omega
  map_rel_iff' {a b} := by
    have ha_not : a.1 ≠ 0 ∧ ¬ (pathGraph (n + 2)).Adj 0 a.1 := by
      simpa [SimpleGraph.mem_closedNeighborSet, not_or] using a.2
    have hb_not : b.1 ≠ 0 ∧ ¬ (pathGraph (n + 2)).Adj 0 b.1 := by
      simpa [SimpleGraph.mem_closedNeighborSet, not_or] using b.2
    have ha0 : a.1.val ≠ 0 := fun h ↦ ha_not.1 (Fin.ext h)
    have ha1 : a.1.val ≠ 1 := fun h ↦ ha_not.2 ((pathGraph_adj).mpr (Or.inl (by simp [h])))
    have hb0 : b.1.val ≠ 0 := fun h ↦ hb_not.1 (Fin.ext h)
    have hb1 : b.1.val ≠ 1 := fun h ↦ hb_not.2 ((pathGraph_adj).mpr (Or.inl (by simp [h])))
    simp only [Equiv.coe_fn_mk, pathGraph_adj, SimpleGraph.deleteClosedNeighborhood_adj]
    omega

/-- Vertex-deletion recurrence for paths: `I(P_{n+2}, t) = I(P_{n+1}, t) + t * I(P_n, t)`. -/
theorem independencePolynomial_pathGraph_add_two (n : ℕ) :
    (pathGraph (n + 2)).independencePolynomial =
      (pathGraph (n + 1)).independencePolynomial +
        Polynomial.X * (pathGraph n).independencePolynomial := by
  classical
  rw [independencePolynomial_vertex_deletion (pathGraph (n + 2)) 0,
    (pathGraph_add_two_deleteVertex_zero_iso n).independencePolynomial_eq,
    (pathGraph_add_two_deleteClosedNeighborhood_zero_iso n).independencePolynomial_eq]

/-- `I(P_2, t) = 1 + 2 * t`. -/
theorem independencePolynomial_pathGraph_two :
    (pathGraph 2).independencePolynomial = 1 + 2 * Polynomial.X := by
  rw [independencePolynomial_pathGraph_add_two 0, independencePolynomial_pathGraph_one,
    independencePolynomial_pathGraph_zero]
  ring

/-- `I(P_3, t) = 1 + 3 * t + t ^ 2`. -/
theorem independencePolynomial_pathGraph_three :
    (pathGraph 3).independencePolynomial = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [independencePolynomial_pathGraph_add_two 1, independencePolynomial_pathGraph_two,
    independencePolynomial_pathGraph_one]
  ring

/-- Three-step recurrence for paths: `I(P_{n+3}, t) = (1 + t) * I(P_{n+2}, t) - t^2 * I(P_n, t)`. -/
theorem independencePolynomial_pathGraph_add_three (n : ℕ) :
    (pathGraph (n + 3)).independencePolynomial =
      (1 + Polynomial.X) * (pathGraph (n + 2)).independencePolynomial -
        Polynomial.X ^ 2 * (pathGraph n).independencePolynomial := by
  have h1 := independencePolynomial_pathGraph_add_two (n + 1)
  have h2 := independencePolynomial_pathGraph_add_two n
  rw [h1, h2]
  ring

/-- Endpoint `0` is a leaf in `pathGraph n` for `n ≥ 2`. -/
lemma isLeaf_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsLeaf ⟨0, by omega⟩ := by
  rw [SimpleGraph.isLeaf_def]
  refine ⟨⟨1, by omega⟩, (pathGraph_adj).mpr (Or.inl rfl), fun w hw ↦ ?_⟩
  dsimp only at hw
  rw [pathGraph_adj] at hw
  apply Fin.ext
  dsimp only at hw ⊢
  omega

/-- Endpoint `n - 1` is a leaf in `pathGraph n` for `n ≥ 2`. -/
lemma isLeaf_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsLeaf ⟨n - 1, by omega⟩ := by
  rw [SimpleGraph.isLeaf_def]
  refine ⟨⟨n - 2, by omega⟩, (pathGraph_adj).mpr (Or.inr (by dsimp; omega)), fun w hw ↦ ?_⟩
  dsimp only at hw
  rw [pathGraph_adj] at hw
  apply Fin.ext
  dsimp only at hw ⊢
  omega

/-- For `n ≥ 2`, vertex `2` of `pathGraph (n + 3)` is an elimination vertex (`IsElimVertex`). -/
theorem isElimVertex_pathGraph_two {n : ℕ} (hn : 2 ≤ n) :
    IsElimVertex (pathGraph (n + 3)) ⟨2, by omega⟩ := by
  rw [isElimVertex_def]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by simp [Fin.ext_iff],
      (pathGraph_adj).mpr (Or.inr rfl), (pathGraph_adj).mpr (Or.inl rfl)⟩
  · intro u hu hadj
    rw [pathGraph_adj] at hadj
    rw [SimpleGraph.isLeaf_def] at hu
    obtain ⟨w, _, hw_uniq⟩ := hu
    rcases hadj with h | h
    · have hu3 : u = ⟨3, by omega⟩ := Fin.ext (by dsimp only at h ⊢; omega)
      rw [hu3] at hw_uniq
      have h2 : (⟨2, by omega⟩ : Fin (n + 3)) = w :=
        hw_uniq ⟨2, by omega⟩ ((pathGraph_adj).mpr (Or.inr rfl))
      have h4 : (⟨4, by omega⟩ : Fin (n + 3)) = w :=
        hw_uniq ⟨4, by omega⟩ ((pathGraph_adj).mpr (Or.inl rfl))
      have h24 : (2 : ℕ) = 4 := congrArg Fin.val (h2.trans h4.symm)
      omega
    · have hu1 : u = ⟨1, by omega⟩ := Fin.ext (by dsimp only at h ⊢; omega)
      rw [hu1] at hw_uniq
      have h0 : (⟨0, by omega⟩ : Fin (n + 3)) = w :=
        hw_uniq ⟨0, by omega⟩ ((pathGraph_adj).mpr (Or.inr rfl))
      have h2 : (⟨2, by omega⟩ : Fin (n + 3)) = w :=
        hw_uniq ⟨2, by omega⟩ ((pathGraph_adj).mpr (Or.inl rfl))
      have h02 : (0 : ℕ) = 2 := congrArg Fin.val (h0.trans h2.symm)
      omega
  · refine ⟨⟨0, by omega⟩, isLeaf_pathGraph_zero (by omega), ?_⟩
    let wWalk : (pathGraph (n + 3)).Walk ⟨2, by omega⟩ ⟨0, by omega⟩ :=
      Walk.cons ((pathGraph_adj).mpr (Or.inr rfl) :
          (pathGraph (n + 3)).Adj ⟨2, by omega⟩ ⟨1, by omega⟩)
        (Walk.cons ((pathGraph_adj).mpr (Or.inr rfl) :
          (pathGraph (n + 3)).Adj ⟨1, by omega⟩ ⟨0, by omega⟩) Walk.nil)
    have hle2 : (pathGraph (n + 3)).edist ⟨2, by omega⟩ ⟨0, by omega⟩ ≤ 2 :=
      (pathGraph (n + 3)).edist_le wWalk
    rcases eq_or_lt_of_le hle2 with h2 | hlt2
    · exact h2
    · exfalso
      have h1 : (pathGraph (n + 3)).edist ⟨2, by omega⟩ ⟨0, by omega⟩ ≤ 1 :=
        Order.le_of_lt_add_one (lt_of_lt_of_eq hlt2 (by decide))
      rcases edist_le_one_iff_adj_or_eq.mp h1 with hadj | heq
      · rw [pathGraph_adj] at hadj
        dsimp only at hadj
        omega
      · have := congrArg Fin.val heq
        dsimp only at this
        omega

/-- Deleting vertex `2` from `pathGraph (n + 3)` splits it into the disjoint union
`pathGraph 2 ⊕g pathGraph n`, realizing one step of the elimination process on paths. -/
def pathGraph_add_three_deleteVertex_two_iso (n : ℕ) :
    (pathGraph (n + 3)).deleteVertex ⟨2, by omega⟩ ≃g pathGraph 2 ⊕g pathGraph n where
  toFun x :=
    if hx : x.1.val < 2 then Sum.inl ⟨x.1.val, hx⟩
    else Sum.inr ⟨x.1.val - 3, by
      have hne : x.1.val ≠ 2 := fun h ↦ x.2 (Fin.ext h)
      have hlt := x.1.isLt
      omega⟩
  invFun
    | Sum.inl j => ⟨⟨j.val, by have := j.isLt; omega⟩, by
        intro h
        have hj := j.isLt
        have := congrArg Fin.val h
        dsimp only at this
        omega⟩
    | Sum.inr j => ⟨⟨j.val + 3, by have := j.isLt; omega⟩, by
        intro h
        have := congrArg Fin.val h
        dsimp only at this
        omega⟩
  left_inv x := by
    have hne : x.1.val ≠ 2 := fun h ↦ x.2 (Fin.ext h)
    by_cases hx : x.1.val < 2
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      apply Subtype.ext
      apply Fin.ext
      dsimp only
      omega
  right_inv
    | Sum.inl j => by
      have hj : j.val < 2 := j.isLt
      simp [hj]
    | Sum.inr j => by
      have hj : ¬ j.val + 3 < 2 := by omega
      simp [hj]
  map_rel_iff' {a b} := by
    have ha : a.1.val ≠ 2 := fun h ↦ a.2 (Fin.ext h)
    have hb : b.1.val ≠ 2 := fun h ↦ b.2 (Fin.ext h)
    by_cases ha2 : a.1.val < 2 <;> by_cases hb2 : b.1.val < 2
    · simp only [Equiv.coe_fn_mk, ha2, hb2, ↓reduceDIte, SimpleGraph.sum_adj_inl,
        pathGraph_adj, SimpleGraph.deleteVertex_adj]
    · simp only [Equiv.coe_fn_mk, ha2, hb2, ↓reduceDIte, SimpleGraph.sum_adj,
        SimpleGraph.deleteVertex_adj, pathGraph_adj, false_iff]
      omega
    · simp only [Equiv.coe_fn_mk, ha2, hb2, ↓reduceDIte, SimpleGraph.sum_adj,
        SimpleGraph.deleteVertex_adj, pathGraph_adj, false_iff]
      omega
    · simp only [Equiv.coe_fn_mk, ha2, hb2, ↓reduceDIte, SimpleGraph.sum_adj_inr,
        pathGraph_adj, SimpleGraph.deleteVertex_adj]
      omega

/-- Periodicity of `I(P_n, -1)` mod `3`: `I(P_{n+3}, -1) = -I(P_n, -1)`. -/
theorem independencePolynomial_eval_neg_one_pathGraph_add_three (n : ℕ) :
    (pathGraph (n + 3)).independencePolynomial.eval (-1) =
      -(pathGraph n).independencePolynomial.eval (-1) := by
  rw [independencePolynomial_pathGraph_add_three n]
  simp

/-- Formula `I(P_{3k}, -1) = (-1)^{3k}`. -/
theorem independencePolynomial_eval_neg_one_pathGraph_three_mul (k : ℕ) :
    (pathGraph (3 * k)).independencePolynomial.eval (-1) = (-1 : ℤ) ^ (3 * k) := by
  induction k with
  | zero =>
    rw [mul_zero, independencePolynomial_pathGraph_zero]
    simp
  | succ k ih =>
    have hstep := independencePolynomial_eval_neg_one_pathGraph_add_three (3 * k)
    have heq : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [heq, hstep, ih, pow_add]
    ring

/-- Formula `I(P_{3k+2}, -1) = (-1)^{3k+1}`. -/
theorem independencePolynomial_eval_neg_one_pathGraph_three_mul_add_two (k : ℕ) :
    (pathGraph (3 * k + 2)).independencePolynomial.eval (-1) = (-1 : ℤ) ^ (3 * k + 1) := by
  induction k with
  | zero =>
    simp [independencePolynomial_pathGraph_two]
  | succ k ih =>
    have hstep := independencePolynomial_eval_neg_one_pathGraph_add_three (3 * k + 2)
    have heq : 3 * (k + 1) + 2 = (3 * k + 2) + 3 := by omega
    rw [heq, hstep, ih, show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, pow_add]
    ring

/-- Vanishing at `-1` for `3k + 1` paths: `I(P_{3k+1}, -1) = 0`. -/
theorem independencePolynomial_eval_neg_one_pathGraph_three_mul_add_one (k : ℕ) :
    (pathGraph (3 * k + 1)).independencePolynomial.eval (-1) = 0 := by
  induction k with
  | zero =>
    simp [independencePolynomial_pathGraph_one]
  | succ k ih =>
    have hstep := independencePolynomial_eval_neg_one_pathGraph_add_three (3 * k + 1)
    have heq : 3 * (k + 1) + 1 = (3 * k + 1) + 3 := by omega
    rw [heq, hstep, ih, neg_zero]

/-- Derivative formula for `3k + 1` paths: `I'(P_{3k+1}, -1) = (k + 1) * (-1)^{3k}`. -/
theorem derivative_independencePolynomial_eval_neg_one_pathGraph_three_mul_add_one (k : ℕ) :
    (Polynomial.derivative (pathGraph (3 * k + 1)).independencePolynomial).eval (-1) =
      ((k : ℤ) + 1) * (-1 : ℤ) ^ (3 * k) := by
  induction k with
  | zero =>
    simp [independencePolynomial_pathGraph_one]
  | succ k ih =>
    have hrec := independencePolynomial_pathGraph_add_three (3 * k + 1)
    have heq1 : 3 * (k + 1) + 1 = (3 * k + 1) + 3 := by omega
    have heq2 : (3 * k + 1) + 2 = 3 * (k + 1) := by omega
    rw [heq1, hrec, heq2]
    have hderiv :
        Polynomial.derivative
          ((1 + Polynomial.X) * (pathGraph (3 * (k + 1))).independencePolynomial -
            Polynomial.X ^ 2 * (pathGraph (3 * k + 1)).independencePolynomial) =
        (pathGraph (3 * (k + 1))).independencePolynomial +
          (1 + Polynomial.X) *
            Polynomial.derivative (pathGraph (3 * (k + 1))).independencePolynomial -
          (2 * Polynomial.X * (pathGraph (3 * k + 1)).independencePolynomial +
            Polynomial.X ^ 2 *
              Polynomial.derivative (pathGraph (3 * k + 1)).independencePolynomial) := by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_add,
        Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.derivative_pow,
        Nat.cast_ofNat, map_ofNat]
      ring
    rw [hderiv]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]
    rw [independencePolynomial_eval_neg_one_pathGraph_three_mul (k + 1),
      independencePolynomial_eval_neg_one_pathGraph_three_mul_add_one k, ih]
    have hexp : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [hexp, pow_add]
    push_cast
    ring

end PathRecurrences

/-! ### Path Degree Characterization and $a$-Invariant -/

section PathMain

/-- For `n ≥ 1`, `deg h_{R/I(P_n)} = α(P_n)` iff `n % 3 = 0 ∨ n % 3 = 2`. -/
theorem natDegree_hPoly_pathGraph_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    (hPoly (pathGraph n)).natDegree = (pathGraph n).indepNum ↔
      n % 3 = 0 ∨ n % 3 = 2 := by
  rw [natDegree_hPoly_eq_indepNum_iff]
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 3
  · have hpos : 1 ≤ n / 3 := by omega
    rw [show n = 3 * (n / 3 - 1) + 3 by omega,
      independencePolynomial_eval_neg_one_pathGraph_add_three,
      independencePolynomial_eval_neg_one_pathGraph_three_mul]
    simp
  · rw [show n = 3 * (n / 3) + 1 by omega,
      independencePolynomial_eval_neg_one_pathGraph_three_mul_add_one]
    simp
  · rw [show n = 3 * (n / 3) + 2 by omega,
      independencePolynomial_eval_neg_one_pathGraph_three_mul_add_two]
    simp

/-- For `n ≥ 1`, `deg h_{R/I(P_n)} = α(P_n) - 1` iff `n % 3 = 1`. -/
theorem natDegree_hPoly_pathGraph_eq_sub_one_iff {n : ℕ} (hn : 1 ≤ n) :
    (hPoly (pathGraph n)).natDegree = (pathGraph n).indepNum - 1 ↔ n % 3 = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hpos : 1 ≤ (pathGraph n).indepNum := one_le_indepNum_of_nonempty (pathGraph n)
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 3
  · have hdeg : (hPoly (pathGraph n)).natDegree = (pathGraph n).indepNum :=
      (natDegree_hPoly_pathGraph_eq_iff hn).mpr (Or.inl hr)
    rw [hdeg]
    constructor <;> intro h <;> omega
  · have h0 : (pathGraph n).independencePolynomial.eval (-1) = 0 := by
      rw [show n = 3 * (n / 3) + 1 by omega]
      exact independencePolynomial_eval_neg_one_pathGraph_three_mul_add_one (n / 3)
    have h1 : (Polynomial.derivative (pathGraph n).independencePolynomial).eval (-1) ≠ 0 := by
      rw [show n = 3 * (n / 3) + 1 by omega,
        derivative_independencePolynomial_eval_neg_one_pathGraph_three_mul_add_one]
      refine mul_ne_zero (by positivity) (pow_ne_zero _ (by norm_num))
    simp [natDegree_hPoly_eq_indepNum_sub_one (pathGraph n) h0 h1]
  · have hdeg : (hPoly (pathGraph n)).natDegree = (pathGraph n).indepNum :=
      (natDegree_hPoly_pathGraph_eq_iff hn).mpr (Or.inr hr)
    rw [hdeg]
    constructor <;> intro h <;> omega

/-- Combined characterization of `deg h_{R/I(P_n)}` for all paths `P_n` (`n ≥ 1`). -/
theorem pathmain {n : ℕ} (hn : 1 ≤ n) :
    ((hPoly (pathGraph n)).natDegree = (pathGraph n).indepNum ↔ n % 3 = 0 ∨ n % 3 = 2) ∧
      ((hPoly (pathGraph n)).natDegree = (pathGraph n).indepNum - 1 ↔ n % 3 = 1) :=
  ⟨natDegree_hPoly_pathGraph_eq_iff hn, natDegree_hPoly_pathGraph_eq_sub_one_iff hn⟩

/-- Exact mod-`3` formula for the `a`-invariant of `P_n` (`n ≥ 1`). -/
theorem aInvariant_pathGraph_eq {n : ℕ} (hn : 1 ≤ n) :
    aInvariant (pathGraph n) = if n % 3 = 1 then -1 else 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hpos : 1 ≤ (pathGraph n).indepNum := one_le_indepNum_of_nonempty (pathGraph n)
  rw [aInvariant_def]
  split_ifs with h1
  · have hdeg := (natDegree_hPoly_pathGraph_eq_sub_one_iff hn).mpr h1
    rw [hdeg]
    omega
  · have h02 : n % 3 = 0 ∨ n % 3 = 2 := by omega
    have hdeg := (natDegree_hPoly_pathGraph_eq_iff hn).mpr h02
    rw [hdeg]
    omega

/-- For every path `P_n` (`n ≥ 1`), `a(R/I(P_n)) ∈ {-1, 0}`. -/
theorem aInvariant_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    aInvariant (pathGraph n) = 0 ∨ aInvariant (pathGraph n) = -1 := by
  rw [aInvariant_pathGraph_eq hn]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

end PathMain

/-! ### Cycle Independence Polynomials, Degree Characterization, and $a$-Invariant -/

section CycleMain

/-- Independence polynomial of the triangle `C_3`: `I(C_3, t) = 1 + 3 * t`. -/
theorem independencePolynomial_cycleGraph_three :
    (cycleGraph 3).independencePolynomial = 1 + 3 * Polynomial.X := by
  ext k
  rw [coeff_independencePolynomial, SimpleGraph.cycleGraph_three_eq_top]
  rcases k with _ | _ | k
  · simp [SimpleGraph.indepSetCount_zero]
  · rw [PaperLib.SimpleGraph.indepSetCount_one, Nat.card_fin]
    simp [Polynomial.coeff_one]
  · have h0 : (⊤ : SimpleGraph (Fin 3)).indepSetCount (k + 2) = 0 := by
      rw [indepSetCount_def]
      have hemp : IsEmpty {I : Finset (Fin 3) // (⊤ : SimpleGraph (Fin 3)).IsNIndepSet (k + 2) I} :=
        ⟨fun ⟨I, hI, hcard⟩ ↦ by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
          exact hI ha hb hab hab⟩
      exact @Nat.card_of_isEmpty _ hemp
    rw [h0, Nat.cast_zero]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]

private lemma fin_sub_val_eq_one_iff {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    (x - y).val = 1 ↔ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = n - 1) := by
  have hx := x.isLt
  have hy := y.isLt
  rw [Fin.val_sub]
  by_cases hle : y.val ≤ x.val
  · have hlt : x.val - y.val < n := by omega
    have hmod : (n - y.val + x.val) % n = x.val - y.val := by
      have h1 : n - y.val + x.val = (x.val - y.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    omega
  · have hlt : n - y.val + x.val < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

private lemma deleteEdge_cycleGraph_eq_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    deleteEdge (cycleGraph n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = pathGraph n := by
  ext x y
  rw [deleteEdge_adj, SimpleGraph.cycleGraph_adj', pathGraph_adj,
    fin_sub_val_eq_one_iff (by omega) x y, fin_sub_val_eq_one_iff (by omega) y x,
    ne_eq, Sym2.eq_iff]
  simp only [Fin.ext_iff]
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · rintro ⟨(h | ⟨hx0, hy1⟩) | (h | ⟨hy0, hx1⟩), hne⟩
    · exact Or.inr h
    · exact (hne (Or.inl ⟨hx0, hy1⟩)).elim
    · exact Or.inl h
    · exact (hne (Or.inr ⟨hx1, hy0⟩)).elim
  · rintro (h | h)
    · refine ⟨Or.inr (Or.inl h), ?_⟩
      rintro (⟨hx0, hy1⟩ | ⟨hx1, hy0⟩) <;> omega
    · refine ⟨Or.inl (Or.inl h), ?_⟩
      rintro (⟨hx0, hy1⟩ | ⟨hx1, hy0⟩) <;> omega

private lemma mem_cycleGraph_edge_neighborSet_union {n : ℕ} (hn : 4 ≤ n) (x : Fin n) :
    x ∈ (cycleGraph n).neighborSet ⟨0, by omega⟩ ∪ (cycleGraph n).neighborSet ⟨n - 1, by omega⟩ ↔
      x.val = 0 ∨ x.val = 1 ∨ x.val = n - 2 ∨ x.val = n - 1 := by
  simp only [Set.mem_union, mem_neighborSet, SimpleGraph.cycleGraph_adj']
  rw [fin_sub_val_eq_one_iff (by omega), fin_sub_val_eq_one_iff (by omega),
    fin_sub_val_eq_one_iff (by omega), fin_sub_val_eq_one_iff (by omega)]
  have hx := x.isLt
  constructor
  · rintro (((h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩)) | ((h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩))) <;>
      dsimp only at * <;> omega
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
    · exact Or.inl (Or.inr (Or.inl (by dsimp only; omega)))
    · exact Or.inr (Or.inl (Or.inl (by dsimp only; omega)))
    · exact Or.inl (Or.inl (Or.inr ⟨rfl, h⟩))

private def cycleGraph_deleteEdgeNbrs_iso_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    deleteVertices (cycleGraph n)
      ((cycleGraph n).neighborSet ⟨0, by omega⟩ ∪ (cycleGraph n).neighborSet ⟨n - 1, by omega⟩) ≃g
      pathGraph (n - 4) where
  toFun x := ⟨x.1.val - 2, by
    have hnot := (mem_cycleGraph_edge_neighborSet_union hn x.1).not.mp x.2
    push Not at hnot
    have hx := x.1.isLt
    omega⟩
  invFun j := ⟨⟨j.val + 2, by have := j.isLt; omega⟩, by
    rw [mem_cycleGraph_edge_neighborSet_union hn]
    have hj := j.isLt
    dsimp only
    omega⟩
  left_inv x := by
    have hnot := (mem_cycleGraph_edge_neighborSet_union hn x.1).not.mp x.2
    push Not at hnot
    have hx := x.1.isLt
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    omega
  map_rel_iff' {a b} := by
    have ha_not := (mem_cycleGraph_edge_neighborSet_union hn a.1).not.mp a.2
    have hb_not := (mem_cycleGraph_edge_neighborSet_union hn b.1).not.mp b.2
    push Not at ha_not hb_not
    have ha := a.1.isLt
    have hb := b.1.isLt
    simp only [Equiv.coe_fn_mk, pathGraph_adj, deleteVertices_adj, SimpleGraph.cycleGraph_adj']
    rw [fin_sub_val_eq_one_iff (by omega), fin_sub_val_eq_one_iff (by omega)]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (Or.inl (by omega))
    · rintro ((h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩))
      · exact Or.inr (by omega)
      · omega
      · exact Or.inl (by omega)
      · omega

/-- Edge-deletion identity for cycles: for `n ≥ 4`,
`I(C_n, t) = I(P_n, t) - t^2 * I(P_{n-4}, t)`. -/
theorem independencePolynomial_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).independencePolynomial =
      (pathGraph n).independencePolynomial -
        Polynomial.X ^ 2 * (pathGraph (n - 4)).independencePolynomial := by
  classical
  have hadj : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
    rw [SimpleGraph.cycleGraph_adj', fin_sub_val_eq_one_iff (by omega)]
    exact Or.inl (Or.inr ⟨rfl, rfl⟩)
  rw [independencePolynomial_edge_deletion (cycleGraph n) hadj,
    deleteEdge_cycleGraph_eq_pathGraph hn,
    (cycleGraph_deleteEdgeNbrs_iso_pathGraph hn).independencePolynomial_eq]

/-- For `n ≥ 3`, `I(C_n, -1) = 2 * (-1)^n` if `n ≡ 0 (mod 3)`, and `(-1)^{n-1}` if
`n ≡ 1, 2 (mod 3)`. -/
theorem independencePolynomial_eval_neg_one_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).independencePolynomial.eval (-1) =
      if n % 3 = 0 then 2 * (-1 : ℤ) ^ n else (-1 : ℤ) ^ (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [independencePolynomial_cycleGraph_three]
  · have hn4 : 4 ≤ n := hgt
    rw [independencePolynomial_cycleGraph_of_four_le hn4]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      even_two, Even.neg_pow, one_pow, one_mul]
    set k := n / 3
    have hdiv : n = 3 * k + n % 3 := (Nat.div_add_mod n 3).symm
    have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
    interval_cases hr : n % 3
    · have hk2 : 2 ≤ k := by omega
      have h1 : n = 3 * k := by omega
      have h2 : n - 4 = 3 * (k - 2) + 2 := by omega
      have hexp : 3 * k = (3 * (k - 2) + 1) + 5 := by omega
      rw [h2, independencePolynomial_eval_neg_one_pathGraph_three_mul_add_two,
        ite_eq_left rfl, h1, independencePolynomial_eval_neg_one_pathGraph_three_mul,
        hexp, pow_add]
      ring
    · have hk1 : 1 ≤ k := by omega
      have h1 : n = 3 * k + 1 := by omega
      have h2 : n - 4 = 3 * (k - 1) := by omega
      have hexp : n - 1 = 3 * (k - 1) + 3 := by omega
      rw [h2, independencePolynomial_eval_neg_one_pathGraph_three_mul,
        ite_eq_right (by decide), hexp, pow_add,
        h1, independencePolynomial_eval_neg_one_pathGraph_three_mul_add_one]
      ring
    · have hk1 : 1 ≤ k := by omega
      have h1 : n = 3 * k + 2 := by omega
      have h2 : n - 4 = 3 * (k - 1) + 1 := by omega
      rw [h2, independencePolynomial_eval_neg_one_pathGraph_three_mul_add_one,
        ite_eq_right (by decide), show n - 1 = 3 * k + 1 by omega,
        h1, independencePolynomial_eval_neg_one_pathGraph_three_mul_add_two, sub_zero]

/-- For every cycle `C_n` (`n ≥ 3`), `deg h_{R/I(C_n)} = α(C_n)`. -/
theorem natDegree_hPoly_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (hPoly (cycleGraph n)).natDegree = (cycleGraph n).indepNum := by
  rw [natDegree_hPoly_eq_indepNum_iff, independencePolynomial_eval_neg_one_cycleGraph hn]
  split_ifs
  · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  · exact pow_ne_zero _ (by norm_num)

/-- For every cycle `C_n` (`n ≥ 3`), `a(R/I(C_n)) = 0`. -/
theorem aInvariant_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    aInvariant (cycleGraph n) = 0 := by
  rw [aInvariant_def, natDegree_hPoly_cycleGraph hn, sub_self]

end CycleMain

end Papers.arxiv_2602_12169
