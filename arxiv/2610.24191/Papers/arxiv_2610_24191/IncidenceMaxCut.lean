module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2610_24191.Basic

/-!
# Oriented Incidence Matrices, Laplacian Factorization, and Sign-Invariant MaxCut Recovery

This file formalizes the algebraic link between maximum graph cuts and sign-invariant Fréchet
means from Section 2.3 (`CurrentState.tex`) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms:

* Oriented edge-vertex incidence matrix $X \in \mathbb{R}^{|E(H)| \times n}$ of a finite simple
  graph $H$, explicit entry specification (`+1` at the smaller endpoint, `-1` at the larger
  endpoint, `0` elsewhere), and Laplacian factorization $X^{\mathsf{T}} X = L_H$.
* Quadratic $\mathrm{MaxCut}$ representations
  $\mathrm{MaxCut}(H) = \max_{\varepsilon \in \{\pm 1\}^n}
  \frac{1}{4} \varepsilon^{\mathsf{T}} L_H \varepsilon
  = \frac{1}{4} \max_{\varepsilon \in \{\pm 1\}^n} \|X\varepsilon\|^2$.
* Exact formula for the global minimum of the sign-invariant Fréchet functional on any nonempty
  finite point cloud in an inner product space, and exact algebraic recovery of
  $\mathrm{MaxCut}(H)$ both from $\inf_{m \in \mathbb{R}^d} F(m)$ (for all $n \in \mathbb{N}$) and
  from any Fréchet mean $[m_0] \in \mathbb{R}^d / \pm$ (for $n > 0$).

## Source correspondence

* `CurrentState.tex`, Section 2.3 (`\label{prop.np hard}`, lines 161–213):
  `orientedEdgeEntry`, `orientedIncMatrix`, `orientedIncMatrix_apply_of_lt`,
  `orientedIncMatrix_transpose_mul_self`, `pmVec`,
  `quarter_norm_sq_orientedIncMatrix_mulVec_pmVec`,
  `maxCutSize_eq_sup_norm_sq_orientedIncMatrix`, `maxCutSize_eq_sup_lapMatrix_quad`, `incCols`,
  `frechetFunctional_signGroup_eq_inf_pmVec`, `ciInf_frechetFunctional_signGroup`,
  `ciInf_frechetFunctional_signGroup_incCols`, `maxCutSize_eq_frechet_recovery`,
  `maxCutSize_eq_of_isFrechetMeanMetric`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix RealInnerProductSpace

/-! ## Oriented Incidence Matrix, Laplacian Factorization, and MaxCut Recovery -/

section SignFrechetAlgebra

/-- Edge-vertex incidence entry for an undirected edge `e = s(j, k)` with `j ≠ k`: `+1` at the
smaller endpoint, `-1` at the larger endpoint, and `0` elsewhere. -/
noncomputable def orientedEdgeEntry {n : ℕ} (e : Sym2 (Fin n)) (v : Fin n) : ℝ :=
  Sym2.lift ⟨fun j k ↦
    if j < k then (if v = j then 1 else if v = k then -1 else 0)
    else if k < j then (if v = k then 1 else if v = j then -1 else 0)
    else 0, by
    intro j k
    by_cases hjk : j < k
    · have hkj : ¬ k < j := not_lt.mpr hjk.le
      simp [hjk, hkj]
    · by_cases hkj : k < j <;> simp [hjk, hkj]⟩ e

theorem orientedEdgeEntry_def {n : ℕ} :
    orientedEdgeEntry (n := n) = fun e v ↦
      Sym2.lift ⟨fun j k ↦
        if j < k then (if v = j then 1 else if v = k then -1 else 0)
        else if k < j then (if v = k then 1 else if v = j then -1 else 0)
        else 0, by
        intro j k
        by_cases hjk : j < k
        · have hkj : ¬ k < j := not_lt.mpr hjk.le
          simp [hjk, hkj]
        · by_cases hkj : k < j <;> simp [hjk, hkj]⟩ e := by
  rfl

@[simp, grind =]
theorem orientedEdgeEntry_apply {n : ℕ} (e : Sym2 (Fin n)) (v : Fin n) :
    orientedEdgeEntry e v =
      Sym2.lift ⟨fun j k ↦
        if j < k then (if v = j then 1 else if v = k then -1 else 0)
        else if k < j then (if v = k then 1 else if v = j then -1 else 0)
        else 0, by
        intro j k
        by_cases hjk : j < k
        · have hkj : ¬ k < j := not_lt.mpr hjk.le
          simp [hjk, hkj]
        · by_cases hkj : k < j <;> simp [hjk, hkj]⟩ e := by
  rfl

theorem orientedEdgeEntry_mk_of_lt {n : ℕ} {j k : Fin n} (h : j < k) (v : Fin n) :
    orientedEdgeEntry s(j, k) v = if v = j then 1 else if v = k then -1 else 0 := by
  simp [h]

theorem orientedEdgeEntry_mk_of_gt {n : ℕ} {j k : Fin n} (h : k < j) (v : Fin n) :
    orientedEdgeEntry s(j, k) v = if v = k then 1 else if v = j then -1 else 0 := by
  have h1 : ¬ j < k := not_lt.mpr h.le
  simp [h1, h]

theorem orientedEdgeEntry_mul_self {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (v : Fin n) :
    orientedEdgeEntry s(j, k) v * orientedEdgeEntry s(j, k) v =
      if v = j ∨ v = k then 1 else 0 := by
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [orientedEdgeEntry_mk_of_lt h]
    by_cases hvj : v = j
    · subst hvj; simp
    · by_cases hvk : v = k
      · subst hvk; simp [h.ne']
      · simp [hvj, hvk]
  · rw [orientedEdgeEntry_mk_of_gt h]
    by_cases hvk : v = k
    · subst hvk; simp
    · by_cases hvj : v = j
      · subst hvj; simp [h.ne']
      · simp [hvj, hvk]

private theorem orientedEdgeEntry_mul_of_lt {n : ℕ} {a b u v : Fin n}
    (hab : a < b) (huv : u ≠ v) :
    orientedEdgeEntry s(a, b) u * orientedEdgeEntry s(a, b) v =
      if s(a, b) = s(u, v) then -1 else 0 := by
  simp_rw [orientedEdgeEntry_mk_of_lt hab]
  by_cases hua : u = a
  · subst hua
    by_cases hvb : v = b
    · subst hvb; simp [hab.ne']
    · have hva : v ≠ u := huv.symm
      have hne : s(u, b) ≠ s(u, v) := by
        intro heq
        simp only [Sym2.eq_iff, true_and] at heq
        rcases heq with hbv | ⟨huv', _⟩
        · exact hvb hbv.symm
        · exact huv huv'
      simp [hva, hvb, hne]
  · by_cases hub : u = b
    · subst hub
      by_cases hva : v = a
      · subst hva; simp [hab.ne', Sym2.eq_swap]
      · have hvb : v ≠ u := huv.symm
        have hne : s(a, u) ≠ s(u, v) := by
          intro heq
          have hmem : v ∈ s(a, u) := heq ▸ Sym2.mem_mk_right u v
          simp only [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl <;> contradiction
        simp [hua, hva, hvb, hne]
    · have hne : s(a, b) ≠ s(u, v) := by
        intro heq
        have hmem : u ∈ s(a, b) := heq ▸ Sym2.mem_mk_left u v
        simp only [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl <;> contradiction
      simp [hua, hub, hne]

theorem orientedEdgeEntry_mul_of_ne {n : ℕ} {j k u v : Fin n} (hjk : j ≠ k) (huv : u ≠ v) :
    orientedEdgeEntry s(j, k) u * orientedEdgeEntry s(j, k) v =
      if s(j, k) = s(u, v) then -1 else 0 := by
  rcases lt_or_gt_of_ne hjk with h | h
  · exact orientedEdgeEntry_mul_of_lt h huv
  · rw [Sym2.eq_swap]
    exact orientedEdgeEntry_mul_of_lt h huv

/-- Oriented edge-vertex incidence matrix $X \in \mathbb{R}^{|E(H)| \times n}$ of a finite simple
graph `H` on `Fin n`, enumerating `H.edgeFinset` via `Finset.equivFin`. -/
noncomputable def orientedIncMatrix {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    Matrix (Fin H.edgeFinset.card) (Fin n) ℝ :=
  fun r v ↦ orientedEdgeEntry ((H.edgeFinset.equivFin.symm r).1) v

theorem orientedIncMatrix_def {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    orientedIncMatrix H = fun r v ↦ orientedEdgeEntry ((H.edgeFinset.equivFin.symm r).1) v := by
  rfl

@[simp, grind =]
theorem orientedIncMatrix_apply {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (r : Fin H.edgeFinset.card) (v : Fin n) :
    orientedIncMatrix H r v = orientedEdgeEntry ((H.edgeFinset.equivFin.symm r).1) v := by
  rfl

/-- Explicit entry values of `orientedIncMatrix H` on an edge `s(j, k)` with `j < k`: `+1` at `j`,
`-1` at `k`, and `0` at every vertex `l ∉ {j, k}`. -/
theorem orientedIncMatrix_apply_of_lt {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {r : Fin H.edgeFinset.card} {j k : Fin n}
    (hr : (H.edgeFinset.equivFin.symm r).1 = s(j, k)) (hjk : j < k) :
    orientedIncMatrix H r j = 1 ∧
      orientedIncMatrix H r k = -1 ∧
      ∀ l : Fin n, l ≠ j → l ≠ k → orientedIncMatrix H r l = 0 := by
  simp only [orientedIncMatrix_apply, hr, orientedEdgeEntry_mk_of_lt hjk]
  exact ⟨by simp, by simp [ne_of_gt hjk], fun l hlj hlk ↦ by simp [hlj, hlk]⟩

private theorem sum_orientedEdgeEntry_mul {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (u v : Fin n) :
    ∑ r : Fin H.edgeFinset.card, orientedIncMatrix H r u * orientedIncMatrix H r v =
      ∑ e ∈ H.edgeFinset, orientedEdgeEntry e u * orientedEdgeEntry e v := by
  simp only [orientedIncMatrix_apply]
  rw [← Finset.sum_coe_sort H.edgeFinset]
  exact Fintype.sum_equiv H.edgeFinset.equivFin.symm _ _ fun _ ↦ rfl

/-- The Laplacian matrix of a finite simple graph factors through its oriented edge-vertex
incidence matrix: $X^{\mathsf{T}} X = L_H$. -/
theorem orientedIncMatrix_transpose_mul_self {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] :
    (orientedIncMatrix H)ᵀ * orientedIncMatrix H = H.lapMatrix ℝ := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [sum_orientedEdgeEntry_mul]
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero]
    have hsum : ∑ e ∈ H.edgeFinset, orientedEdgeEntry e u * orientedEdgeEntry e u =
        ∑ e ∈ H.edgeFinset, if u ∈ e then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      rcases e with ⟨j, k⟩
      rw [orientedEdgeEntry_mul_self (H.ne_of_adj he') u]
      simp [Sym2.mem_iff]
    rw [hsum, Finset.sum_boole, ← SimpleGraph.card_incidenceFinset_eq_degree]
    have hfilt : H.edgeFinset.filter (fun e ↦ u ∈ e) = H.incidenceFinset u := by
      ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
    rw [hfilt]
  · simp only [huv, ↓reduceIte, zero_sub]
    have hsum : ∑ e ∈ H.edgeFinset, orientedEdgeEntry e u * orientedEdgeEntry e v =
        ∑ e ∈ H.edgeFinset, if e = s(u, v) then (-1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      rcases e with ⟨j, k⟩
      exact orientedEdgeEntry_mul_of_ne (H.ne_of_adj he') huv
    rw [hsum, Finset.sum_ite_eq']
    by_cases hadj : H.Adj u v
    · have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      simp [hmem, hadj]
    · have hmem : s(u, v) ∉ H.edgeFinset := by
        simpa [SimpleGraph.mem_edgeFinset] using hadj
      simp [hmem, hadj]

/-- Sign vector in $\{\pm 1\}^n$ associated with a Boolean assignment
$\varepsilon : \mathrm{Fin}\, n \to \mathrm{Bool}$. -/
def pmVec {n : ℕ} (ε : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if ε i then 1 else -1

theorem pmVec_def {n : ℕ} (ε : Fin n → Bool) :
    pmVec ε = fun i ↦ if ε i then 1 else -1 := by
  rfl

@[simp, grind =]
theorem pmVec_apply {n : ℕ} (ε : Fin n → Bool) (i : Fin n) :
    pmVec ε i = if ε i then 1 else -1 := by
  rfl

/-- Squared Euclidean norm of `orientedIncMatrix H *ᵥ x` equals the Laplacian quadratic form
$x^{\mathsf{T}} L_H x$. -/
theorem norm_toLp_orientedIncMatrix_mulVec_eq_lapQuad {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (orientedIncMatrix H *ᵥ x)‖ ^ 2 = x ⬝ᵥ (H.lapMatrix ℝ *ᵥ x) := by
  rw [← orientedIncMatrix_transpose_mul_self H, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  change (orientedIncMatrix H *ᵥ x) ⬝ᵥ star (orientedIncMatrix H *ᵥ x) = _
  simp only [star_trivial]
  nth_rw 1 [← Matrix.vecMul_transpose]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Explicit edge-difference expansion of `‖WithLp.toLp 2 (orientedIncMatrix H *ᵥ x)‖ ^ 2`. -/
theorem norm_toLp_orientedIncMatrix_mulVec_sq {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (orientedIncMatrix H *ᵥ x)‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, if H.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  rw [norm_toLp_orientedIncMatrix_mulVec_eq_lapQuad]
  have h2 := SimpleGraph.lapMatrix_toLinearMap₂' (G := H) (R := ℝ) x
  simpa [Matrix.toLinearMap₂'_apply'] using h2

private theorem sum_adj_ite_eq_four_mul_cutEdgeCount {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (ε : Fin n → Bool) (b : Bool) :
    (∑ i : Fin n, ∑ j : Fin n,
      if H.Adj i j ∧ ε i = b ∧ ε j = !b then (4 : ℝ) else 0) =
      4 * (H.cutEdgeCount (Finset.univ.filter fun i ↦ ε i = b)
        (Finset.univ.filter fun i ↦ ε i = !b) : ℝ) := by
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ ε i = b
  set T : Finset (Fin n) := Finset.univ.filter fun i ↦ ε i = !b
  rw [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left]
  simp only [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_def, Nat.cast_sum,
    Finset.mul_sum]
  have hstep : ∀ i : Fin n,
      (∑ j : Fin n, if H.Adj i j ∧ ε i = b ∧ ε j = !b then (4 : ℝ) else 0) =
        if i ∈ S then 4 * ((T.filter (H.Adj i)).card : ℝ) else 0 := by
    intro i
    by_cases hi : ε i = b
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simp only [hiS, ↓reduceIte, hi, true_and]
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : ε j = !b <;> by_cases hadj : H.Adj i j <;> simp [hj, hadj]
    · have hiS : i ∉ S := by simp [S, hi]
      simp [hiS, hi]
  simp_rw [hstep, Finset.sum_ite_mem, Finset.univ_inter]

/-- Quadratic cut-size identity for any sign assignment $\varepsilon \in \{\pm 1\}^n$:
$\frac{1}{4} \|X\varepsilon\|^2$ equals the cut edge count of the bipartition induced by
$\varepsilon$. -/
theorem quarter_norm_sq_orientedIncMatrix_mulVec_pmVec {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (ε : Fin n → Bool) :
    (1 / 4 : ℝ) * ‖WithLp.toLp 2 (orientedIncMatrix H *ᵥ pmVec ε)‖ ^ 2 =
      (H.cutEdgeCount (Finset.univ.filter fun i ↦ ε i = true)
        (Finset.univ.filter fun i ↦ ε i = false) : ℝ) := by
  have hterm : ∀ i j : Fin n,
      (if H.Adj i j then (pmVec ε i - pmVec ε j) ^ 2 else (0 : ℝ)) =
        (if H.Adj i j ∧ ε i = true ∧ ε j = false then (4 : ℝ) else 0) +
        (if H.Adj i j ∧ ε i = false ∧ ε j = true then (4 : ℝ) else 0) := by
    intro i j
    cases hi : ε i <;> cases hj : ε j <;> by_cases hadj : H.Adj i j <;>
      simp [pmVec_apply, hi, hj, hadj] <;> norm_num
  rw [norm_toLp_orientedIncMatrix_mulVec_sq]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 := sum_adj_ite_eq_four_mul_cutEdgeCount H ε true
  have h2 := sum_adj_ite_eq_four_mul_cutEdgeCount H ε false
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  rw [h1, h2, H.cutEdgeCount_comm (Finset.univ.filter fun i ↦ ε i = false)]
  ring

/-- Exact characterization of `H.maxCutSize` as
$\frac{1}{4} \max_{\varepsilon \in \{\pm 1\}^n} \|X\varepsilon\|^2$. -/
theorem maxCutSize_eq_sup_norm_sq_orientedIncMatrix {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] :
    (H.maxCutSize : ℝ) =
      (1 / 4 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun ε : Fin n → Bool ↦
        ‖WithLp.toLp 2 (orientedIncMatrix H *ᵥ pmVec ε)‖ ^ 2) := by
  have hcompl : ∀ ε : Fin n → Bool,
      (Finset.univ.filter fun i ↦ ε i = false) =
        (Finset.univ.filter fun i ↦ ε i = true)ᶜ := by
    intro ε; ext i; simp
  apply le_antisymm
  · obtain ⟨X, Y, hmax⟩ := H.exists_isMaxCut
    rw [SimpleGraph.isMaxCut_iff_cutEdgeCount_eq_maxCutSize] at hmax
    let ε : Fin n → Bool := fun i ↦ decide (i ∈ X)
    have hS : (Finset.univ.filter fun i ↦ ε i = true) = X := by ext i; simp [ε]
    have hT : (Finset.univ.filter fun i ↦ ε i = false) = Y := by
      rw [hcompl, hS, hmax.1.compl_eq]
    have hcut := quarter_norm_sq_orientedIncMatrix_mulVec_pmVec H ε
    rw [hS, hT, hmax.2] at hcut
    rw [← hcut]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun ε : Fin n → Bool ↦
        ‖WithLp.toLp 2 (orientedIncMatrix H *ᵥ pmVec ε)‖ ^ 2) (Finset.mem_univ ε))
      (by positivity)
  · have hle : (Finset.univ.sup' Finset.univ_nonempty fun ε : Fin n → Bool ↦
        ‖WithLp.toLp 2 (orientedIncMatrix H *ᵥ pmVec ε)‖ ^ 2) ≤ 4 * (H.maxCutSize : ℝ) := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun ε _ ↦ ?_
      have hcut := quarter_norm_sq_orientedIncMatrix_mulVec_pmVec H ε
      rw [hcompl] at hcut
      have hle_mc : (H.cutEdgeCount (Finset.univ.filter fun i ↦ ε i = true)
          (Finset.univ.filter fun i ↦ ε i = true)ᶜ : ℝ) ≤ (H.maxCutSize : ℝ) :=
        Nat.cast_le.mpr (H.cutEdgeCount_compl_le_maxCutSize _)
      linarith
    linarith

/-- Laplacian quadratic-form characterization of `H.maxCutSize`:
$\mathrm{MaxCut}(H) = \max_{\varepsilon \in \{\pm 1\}^n}
\frac{1}{4} \varepsilon^{\mathsf{T}} L_H \varepsilon$. -/
theorem maxCutSize_eq_sup_lapMatrix_quad {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] :
    (H.maxCutSize : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun ε : Fin n → Bool ↦
        (1 / 4 : ℝ) * (pmVec ε ⬝ᵥ (H.lapMatrix ℝ *ᵥ pmVec ε)) := by
  rw [maxCutSize_eq_sup_norm_sq_orientedIncMatrix H]
  apply le_antisymm
  · obtain ⟨ε₀, -, hε₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun ε : Fin n → Bool ↦ ‖WithLp.toLp 2 (orientedIncMatrix H *ᵥ pmVec ε)‖ ^ 2)
    rw [hε₀, norm_toLp_orientedIncMatrix_mulVec_eq_lapQuad]
    exact Finset.le_sup'
      (f := fun ε : Fin n → Bool ↦ (1 / 4 : ℝ) * (pmVec ε ⬝ᵥ (H.lapMatrix ℝ *ᵥ pmVec ε)))
      (Finset.mem_univ ε₀)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun ε _ ↦ ?_
    rw [← norm_toLp_orientedIncMatrix_mulVec_eq_lapQuad]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun ε' : Fin n → Bool ↦
        ‖WithLp.toLp 2 (orientedIncMatrix H *ᵥ pmVec ε')‖ ^ 2) (Finset.mem_univ ε))
      (by positivity)

/-- Columns $x_1, \dots, x_n \in \mathbb{R}^{|E(H)|}$ of the oriented incidence matrix
`orientedIncMatrix H`. -/
noncomputable def incCols {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (i : Fin n) : EuclideanSpace ℝ (Fin H.edgeFinset.card) :=
  WithLp.toLp 2 fun r ↦ orientedIncMatrix H r i

theorem incCols_def {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    incCols H = fun i ↦ WithLp.toLp 2 fun r ↦ orientedIncMatrix H r i := by
  rfl

@[simp, grind =]
theorem incCols_apply_ofLp {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (i : Fin n) (r : Fin H.edgeFinset.card) :
    (incCols H i).ofLp r = orientedIncMatrix H r i := by
  rfl

/-- Pointwise representation of the lifted sign-invariant Fréchet functional as a finite minimum
over sign assignments $\varepsilon \in \{\pm 1\}^n$:
$F(m) = \min_{\varepsilon \in \{\pm 1\}^n} \frac{1}{n} \sum_{i=1}^n \|m - \varepsilon_i x_i\|^2$.
-/
theorem frechetFunctional_signGroup_eq_inf_pmVec {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ} (x : Fin n → V) (m : V) :
    frechetFunctional (signGroup V) x m =
      Finset.univ.inf' Finset.univ_nonempty fun ε : Fin n → Bool ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - pmVec ε i • x i‖ ^ 2 := by
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun ε _ ↦ ?_
    rw [frechetFunctional_signGroup]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    cases hε : ε i <;> simp [pmVec_apply, hε, sub_neg_eq_add]
  · let ε₀ : Fin n → Bool := fun i ↦ decide (‖m - x i‖ ^ 2 ≤ ‖m + x i‖ ^ 2)
    refine (Finset.inf'_le (f := fun ε : Fin n → Bool ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - pmVec ε i • x i‖ ^ 2) (Finset.mem_univ ε₀)).trans_eq ?_
    rw [frechetFunctional_signGroup]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hle : ‖m - x i‖ ^ 2 ≤ ‖m + x i‖ ^ 2
    · simp [ε₀, hle, pmVec_apply]
    · have hgt : ‖m + x i‖ ^ 2 ≤ ‖m - x i‖ ^ 2 := le_of_not_ge hle
      simp [ε₀, hle, pmVec_apply, min_eq_right hgt, sub_neg_eq_add]

/-- General exact formula for the global minimum of the sign-invariant Fréchet functional on any
nonempty finite point cloud $x_1, \dots, x_n \in V$:
$\inf_{m \in V} F(m) = \frac{1}{n} \sum_{i=1}^n \|x_i\|^2
  - \frac{1}{n^2} \max_{\varepsilon \in \{\pm 1\}^n} \|\sum_{i=1}^n \varepsilon_i x_i\|^2$. -/
theorem ciInf_frechetFunctional_signGroup {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ} (hn : 0 < n) (x : Fin n → V) :
    (⨅ m : V, frechetFunctional (signGroup V) x m) =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) -
        ((n : ℝ) ^ 2)⁻¹ * (Finset.univ.sup' Finset.univ_nonempty fun ε : Fin n → Bool ↦
          ‖∑ i : Fin n, pmVec ε i • x i‖ ^ 2) := by
  have hnorm_smul : ∀ (ε : Fin n → Bool) (i : Fin n), ‖pmVec ε i • x i‖ ^ 2 = ‖x i‖ ^ 2 := by
    intro ε i; cases hε : ε i <;> simp [pmVec_apply, hε]
  have hmin_eps : ∀ (ε : Fin n → Bool),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖pmVec ε i • x i - euclideanMean (fun j ↦ pmVec ε j • x j)‖ ^ 2 =
        (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) -
          ((n : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin n, pmVec ε i • x i‖ ^ 2 := by
    intro ε
    rw [mean_sq_norm_sub_euclideanMean hn (fun j ↦ pmVec ε j • x j)]
    simp_rw [hnorm_smul, euclideanMean_apply, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), mul_pow, inv_pow]
  have hF_lower : ∀ m : V,
      (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) -
          ((n : ℝ) ^ 2)⁻¹ * (Finset.univ.sup' Finset.univ_nonempty fun ε : Fin n → Bool ↦
            ‖∑ i : Fin n, pmVec ε i • x i‖ ^ 2) ≤
        frechetFunctional (signGroup V) x m := by
    intro m
    rw [frechetFunctional_signGroup_eq_inf_pmVec]
    refine Finset.le_inf' Finset.univ_nonempty _ fun ε _ ↦ ?_
    rw [mean_sq_norm_sub_eq hn (fun j ↦ pmVec ε j • x j) m, hmin_eps ε]
    have hsup := Finset.le_sup' (f := fun ε' : Fin n → Bool ↦
      ‖∑ i : Fin n, pmVec ε' i • x i‖ ^ 2) (Finset.mem_univ ε)
    have hmul : ((n : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin n, pmVec ε i • x i‖ ^ 2 ≤
        ((n : ℝ) ^ 2)⁻¹ * (Finset.univ.sup' Finset.univ_nonempty fun ε' : Fin n → Bool ↦
          ‖∑ i : Fin n, pmVec ε' i • x i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsup (by positivity)
    linarith [sq_nonneg ‖m - euclideanMean (fun j ↦ pmVec ε j • x j)‖]
  have hbdd : BddBelow (Set.range (frechetFunctional (signGroup V) x)) :=
    ⟨_, by rintro _ ⟨m, rfl⟩; exact hF_lower m⟩
  apply le_antisymm
  · obtain ⟨ε₀, -, hε₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun ε : Fin n → Bool ↦ ‖∑ i : Fin n, pmVec ε i • x i‖ ^ 2)
    let m₀ := euclideanMean (fun j ↦ pmVec ε₀ j • x j)
    have hFm₀ : frechetFunctional (signGroup V) x m₀ ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m₀ - pmVec ε₀ i • x i‖ ^ 2 := by
      rw [frechetFunctional_signGroup_eq_inf_pmVec]
      exact Finset.inf'_le
        (f := fun ε : Fin n → Bool ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m₀ - pmVec ε i • x i‖ ^ 2)
        (Finset.mem_univ ε₀)
    calc (⨅ m : V, frechetFunctional (signGroup V) x m)
        ≤ frechetFunctional (signGroup V) x m₀ := ciInf_le hbdd m₀
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m₀ - pmVec ε₀ i • x i‖ ^ 2 := hFm₀
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖pmVec ε₀ i • x i - m₀‖ ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
      _ = (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) -
            ((n : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin n, pmVec ε₀ i • x i‖ ^ 2 := hmin_eps ε₀
      _ = (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) -
            ((n : ℝ) ^ 2)⁻¹ * (Finset.univ.sup' Finset.univ_nonempty fun ε : Fin n → Bool ↦
              ‖∑ i : Fin n, pmVec ε i • x i‖ ^ 2) := by rw [← hε₀]
  · exact le_ciInf hF_lower

/-- Exact Fréchet minimum formula on the columns of `orientedIncMatrix H`. -/
theorem ciInf_frechetFunctional_signGroup_incCols {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (⨅ m : EuclideanSpace ℝ (Fin H.edgeFinset.card),
      frechetFunctional (signGroup (EuclideanSpace ℝ (Fin H.edgeFinset.card))) (incCols H) m) =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ‖incCols H i‖ ^ 2) -
        ((n : ℝ) ^ 2)⁻¹ * (Finset.univ.sup' Finset.univ_nonempty fun ε : Fin n → Bool ↦
          ‖WithLp.toLp 2 (orientedIncMatrix H *ᵥ pmVec ε)‖ ^ 2) := by
  rw [ciInf_frechetFunctional_signGroup hn (incCols H)]
  congr 2
  refine Finset.sup'_congr (Finset.univ_nonempty) rfl fun ε _ ↦ ?_
  congr 2
  ext r
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    incCols_apply_ofLp, Matrix.mulVec, dotProduct, mul_comm]

/-- Algebraic recovery of `H.maxCutSize` from the global minimum of the lifted sign-invariant
Fréchet functional on the columns of `orientedIncMatrix H`, valid for all `n : ℕ`. -/
theorem maxCutSize_eq_frechet_recovery {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (H.maxCutSize : ℝ) =
      ((n : ℝ) ^ 2 / 4) *
        ((n : ℝ)⁻¹ * (∑ i : Fin n, ‖incCols H i‖ ^ 2) -
          ⨅ m : EuclideanSpace ℝ (Fin H.edgeFinset.card),
            frechetFunctional (signGroup (EuclideanSpace ℝ (Fin H.edgeFinset.card)))
              (incCols H) m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hH : H = ⊥ := by ext u; exact isEmptyElim u
    have hmc0 : H.maxCutSize = 0 :=
      Nat.eq_zero_of_le_zero (H.maxCutSize_le_card_edgeFinset.trans_eq (by simp [hH]))
    simp [hmc0]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [ciInf_frechetFunctional_signGroup_incCols hn H,
      maxCutSize_eq_sup_norm_sq_orientedIncMatrix H]
    field_simp [hn']
    ring

/-- Direct recovery of `H.maxCutSize` from any sign-invariant Fréchet mean
`μ : OrbitSpace (signGroup (EuclideanSpace ℝ (Fin H.edgeFinset.card))) _` of the column orbits of
`orientedIncMatrix H`, valid for all `n : ℕ`. -/
theorem maxCutSize_eq_of_isFrechetMeanMetric {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {μ : OrbitSpace (signGroup (EuclideanSpace ℝ (Fin H.edgeFinset.card)))
      (EuclideanSpace ℝ (Fin H.edgeFinset.card))}
    (hμ : IsFrechetMeanMetric
      (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin H.edgeFinset.card))) (incCols H i)) μ) :
    (H.maxCutSize : ℝ) =
      ((n : ℝ) ^ 2 / 4) *
        ((n : ℝ)⁻¹ * (∑ i : Fin n, ‖incCols H i‖ ^ 2) -
          frechetFunctionalMetric
            (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin H.edgeFinset.card)))
              (incCols H i)) μ) := by
  let V := EuclideanSpace ℝ (Fin H.edgeFinset.card)
  obtain ⟨m₀, rfl⟩ := orbitMk_surjective (signGroup V) μ
  have hmin : ∀ m : V,
      frechetFunctional (signGroup V) (incCols H) m₀ ≤
        frechetFunctional (signGroup V) (incCols H) m :=
    (isFrechetMeanMetric_orbitMk_iff (signGroup V) (incCols H) m₀).mp hμ
  have hbdd : BddBelow (Set.range (frechetFunctional (signGroup V) (incCols H))) :=
    ⟨frechetFunctional (signGroup V) (incCols H) m₀, by rintro _ ⟨m, rfl⟩; exact hmin m⟩
  have hinf : (⨅ m : V, frechetFunctional (signGroup V) (incCols H) m) =
      frechetFunctional (signGroup V) (incCols H) m₀ :=
    le_antisymm (ciInf_le hbdd m₀) (le_ciInf hmin)
  rw [frechetFunctionalMetric_orbitMk, ← hinf]
  exact maxCutSize_eq_frechet_recovery H

end SignFrechetAlgebra

end Papers.arxiv_2610_24191
