module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Alex Kokot,
   Jennifer Brennan, Marina Meilă, Christina Lee Yu, Maryam Fazel, "Optimal Design under
   Interference, Homophily, and Robustness Trade-offs", arXiv:2601.17145 (v3),
   https://arxiv.org/abs/2601.17145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.InternalPartition.Basic
public import PaperLib.Computability.Complexity.RaghavendraTan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Papers.arxiv_2601_17145.GaussianRounding

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Minimum Bisection SDP Relaxation, Raghavendra--Tan Bridge, and Goemans--Williamson Bound

Formalizes the quadratic and SDP reformulations of Minimum Bisection (Appendix I.1), the
randomized polynomial-time cut-value bridge to Theorem 15 (Raghavendra--Tan SODA 2012 Theorem 1.2,
Appendix I.1), and the Goemans--Williamson `0.878` MAXCUT approximation guarantee (Appendix K.1)
of `arXiv:2601.17145v3`.

## Main declarations

* `bisectionToRademacher`, `graphAdjMatrix`, `graphLaplacian`, `isWeightedGraph_adjMatrix`:
  Rademacher encoding of vertex bisections, graph adjacency matrices, and graph Laplacians.
* `trace_weightedLaplacian_mul_gram`, `trace_weightedLaplacian_mul_psd`,
  `card_interedges_eq_quadForm`, `quadForm_weightedLaplacian_rademacher_eq_sum_lt`,
  `quadForm_weightedLaplacian_eq_trace_vecMulVec`, `sdp_min_bisection_le_cut`: equivalence between
  cut size `#(G.interedges A B)`, `(1/4) xᵀ L x`, `(1/2) ∑_{i < j} W_{ij}(1 - x_i x_j)`, and
  the SDP relaxation `(1/4) Tr(L X)` (`∑_{i < j} W_{ij} ‖v_i - v_j‖² = Tr(L X)`).
* `raghavendra_tan_minBisection_cut_guarantee`: randomized polynomial-time cut-form guarantee
  derived from `PaperLib.Computability.raghavendra_tan_minBisection_edge_fraction`.
* `goemans_williamson_pointwise`, `goemans_williamson_maxcut_bound`,
  `goemans_williamson_maxcut_opt`: pointwise inequality `0.878 (1 - t) ≤ 1 - (2/π) arcsin t` on
  `[-1, 1]` and the `0.878` expected cut guarantee under symmetric (`p = 1 / 2`) Gaussian rounding.

## Source correspondence

* Appendix I.1: `bisectionToRademacher`, `card_interedges_eq_quadForm`,
  `trace_weightedLaplacian_mul_gram`, `sdp_min_bisection_le_cut`.
* Appendix I.1, Theorem 15: `raghavendra_tan_minBisection_cut_guarantee`.
* Appendix K.1: `goemans_williamson_pointwise`, `goemans_williamson_maxcut_bound`,
  `goemans_williamson_maxcut_opt`.

## Formalization notes

* In Appendix I.1 (`arXiv:2601.17145v3`), the vector- and matrix-form SDP objectives omit the
  factor `1 / 4` relative to `(1 / 2) ∑_{i < j} w_{ij}(1 - x_i x_j)`, matching
  `Tr(L X) = ∑_{i < j} w_{ij} ‖v_i - v_j‖² = 4 · cut`; `trace_weightedLaplacian_mul_gram` and
  `card_interedges_eq_quadForm` state the exact constants.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2601_17145

/-! ### 1. Min-Bisection, Quadratic Cut, and SDP Equivalence -/

section MinBisectionEquiv

/-- Rademacher encoding `x ∈ {-1, 1}ⁿ` of a left bisection shore `A ⊆ Fin n`:
`x_i = 1` for `i ∈ A` and `x_i = -1` for `i ∉ A`. -/
def bisectionToRademacher {n : ℕ} (A : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ A then 1 else -1

/-- Definitional expansion of `bisectionToRademacher`. -/
theorem bisectionToRademacher_def {n : ℕ} (A : Finset (Fin n)) :
    bisectionToRademacher A = fun i ↦ if i ∈ A then 1 else -1 := by
  funext i
  rw [bisectionToRademacher]

/-- Coordinatewise evaluation of `bisectionToRademacher`. -/
@[simp]
theorem bisectionToRademacher_apply {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    bisectionToRademacher A i = if i ∈ A then 1 else -1 := by
  rw [bisectionToRademacher]

/-- Every `bisectionToRademacher A` is a Rademacher vector in `{-1, 1}ⁿ`. -/
theorem isRademacherVec_bisectionToRademacher {n : ℕ} (A : Finset (Fin n)) :
    IsRademacherVec (bisectionToRademacher A) := by
  intro i
  by_cases hi : i ∈ A
  · exact Or.inr (by simp [hi])
  · exact Or.inl (by simp [hi])

/-- Real adjacency matrix `G.adjMatrix ℝ` of a finite simple graph `G`. -/
def graphAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

/-- Definitional expansion of `graphAdjMatrix`. -/
theorem graphAdjMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphAdjMatrix G = G.adjMatrix ℝ := by
  rw [graphAdjMatrix]

/-- Entrywise evaluation of `graphAdjMatrix`. -/
@[simp]
theorem graphAdjMatrix_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) : graphAdjMatrix G i j = if G.Adj i j then 1 else 0 := by
  rw [graphAdjMatrix, G.adjMatrix_apply]

/-- Graph Laplacian `weightedLaplacian (G.adjMatrix ℝ)` of a finite simple graph `G`. -/
def graphLaplacian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  weightedLaplacian (G.adjMatrix ℝ)

/-- Definitional expansion of `graphLaplacian`. -/
theorem graphLaplacian_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphLaplacian G = weightedLaplacian (G.adjMatrix ℝ) := by
  rw [graphLaplacian]

/-- The real adjacency matrix of any simple graph satisfies `IsWeightedGraph`. -/
theorem isWeightedGraph_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsWeightedGraph (G.adjMatrix ℝ) := by
  refine ⟨G.isSymm_adjMatrix, fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [G.adjMatrix_apply i j]
    split_ifs <;> norm_num
  · rw [G.adjMatrix_apply i i]
    simp

/-- For any bisection `(A, B)` of `Fin n`, `⟨bisectionToRademacher A, 1⟩ = #A - #B`, hence
`|⟨bisectionToRademacher A, 1⟩| ≤ 1` (and `0` when `n` is even). -/
theorem dotProduct_bisectionToRademacher_onesVec {n : ℕ} {A B : Finset (Fin n)}
    (hAB : SimpleGraph.IsBisection A B) :
    dotProduct (bisectionToRademacher A) (onesVec (Fin n)) = (A.card : ℝ) - (B.card : ℝ) ∧
      |dotProduct (bisectionToRademacher A) (onesVec (Fin n))| ≤ 1 ∧
      (dotProduct (bisectionToRademacher A) (onesVec (Fin n))) ^ 2 = ((n % 2 : ℕ) : ℝ) := by
  have hsum : A.card + B.card = n := by simpa [Fintype.card_fin] using hAB.card_add_card
  have hAc : (Finset.univ \ A) = B := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ ((SimpleGraph.isBisection_iff.mp hAB).2.1 i).resolve_left hi,
      fun hiB hiA ↦ Finset.disjoint_left.mp hAB.1 hiA hiB⟩
  have hBcard : (Finset.univ.filter fun i : Fin n ↦ i ∉ A).card = B.card := by
    rw [← hAc]
    congr 1
    ext i
    simp
  have hdot : dotProduct (bisectionToRademacher A) (onesVec (Fin n)) =
      (A.card : ℝ) - (B.card : ℝ) := by
    simp only [dotProduct, bisectionToRademacher_apply, onesVec_apply, mul_one]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i ∈ A)]
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ A),
          (if i ∈ A then (1 : ℝ) else -1) = (A.card : ℝ) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ A), (if i ∈ A then (1 : ℝ) else -1)
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ A), (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        _ = (A.card : ℝ) := by simp
    have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ∈ A),
          (if i ∈ A then (1 : ℝ) else -1) = -(B.card : ℝ) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ∈ A), (if i ∈ A then (1 : ℝ) else -1)
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ∈ A), (-1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        _ = -(B.card : ℝ) := by simp [hBcard]
    rw [hs1, hs2]
    ring
  have habs_int : |((A.card : ℤ) - B.card)| ≤ 1 :=
    (SimpleGraph.isBisection_iff_abs_sub_le_one.mp hAB).2.2
  have habs : |dotProduct (bisectionToRademacher A) (onesVec (Fin n))| ≤ 1 := by
    rw [hdot]
    exact_mod_cast habs_int
  have hsq_int : ((A.card : ℤ) - B.card) ^ 2 = ((n % 2 : ℕ) : ℤ) := by
    have hbal := (SimpleGraph.isBisection_iff.mp hAB).2.2
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hA : A.card = k := by omega
      have hB : B.card = k := by omega
      have hmod : (k + k) % 2 = 0 := by omega
      rw [hA, hB, hmod]
      norm_num
    · have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hcase : (A.card = k ∧ B.card = k + 1) ∨ (A.card = k + 1 ∧ B.card = k) := by omega
      rw [hmod]
      rcases hcase with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rw [hA, hB] <;> push_cast <;> ring
  have hsq : (dotProduct (bisectionToRademacher A) (onesVec (Fin n))) ^ 2 = ((n % 2 : ℕ) : ℝ) := by
    rw [hdot]
    have hcast := congrArg (Int.cast (R := ℝ)) hsq_int
    push_cast at hcast
    exact hcast
  exact ⟨hdot, habs, hsq⟩

/-- Helper splitting a symmetric zero-diagonal `Fin n × Fin n` sum into twice the upper triangle
`i < j`. -/
private lemma sum_fin_eq_two_mul_sum_lt {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, f j i = f i j) (hdiag : ∀ i, f i i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, f i j =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
  have hsplit : ∀ i j : Fin n,
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt_of_gt hij]
    · simp [hdiag i]
    · simp [hji, not_lt_of_gt hji]
  have hsplit_sum : ∑ i : Fin n, ∑ j : Fin n, f i j =
      ∑ i : Fin n, ∑ j : Fin n, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
  rw [hsplit_sum]
  simp_rw [Finset.sum_add_distrib]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, (if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j
    · simp only [h, ↓reduceIte]
      exact hsym i j
    · simp only [h, ↓reduceIte]
  rw [hswap, two_mul]

private lemma trace_weightedLaplacian_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W M : Matrix ι ι ℝ) :
    (weightedLaplacian W * M).trace =
      ∑ i, (∑ k, W i k) * M i i - ∑ i, ∑ j, W i j * M j i := by
  have hL : weightedLaplacian W = Matrix.diagonal (fun i ↦ ∑ k, W i k) - W := rfl
  rw [hL]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.diagonal_apply]
  have hsplit : ∀ i j : ι,
      ((if i = j then ∑ k, W i k else 0) - W i j) * M j i =
        (if i = j then (∑ k, W i k) * M i i else 0) - W i j * M j i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp [sub_mul]
    · simp [hij]
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Vector-form SDP objective identity: for symmetric `W` and any Gram matrix
`X i j = ⟪v i, v j⟫`, `Tr(L X) = (1/2) ∑_{i, j} W_{ij} ‖v_i - v_j‖²`. -/
theorem trace_weightedLaplacian_mul_gram {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W X : Matrix ι ι ℝ} (hSym : W.IsSymm)
    (v : ι → H) (hX : ∀ i j, X i j = ⟪v i, v j⟫) :
    (weightedLaplacian W * X).trace =
      (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * ‖v i - v j‖ ^ 2 := by
  have hW : ∀ i j, W j i = W i j := fun i j ↦ by
    simpa [Matrix.IsSymm] using congrFun (congrFun hSym i) j
  have htr : (weightedLaplacian W * X).trace =
      ∑ i, ∑ j, W i j * ‖v i‖ ^ 2 - ∑ i, ∑ j, W i j * ⟪v i, v j⟫ := by
    rw [trace_weightedLaplacian_mul W X]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hX i i, real_inner_self_eq_norm_sq]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hX j i, real_inner_comm]
  have hexp : ∀ i j : ι, W i j * ‖v i - v j‖ ^ 2 =
      W i j * ‖v i‖ ^ 2 + W i j * ‖v j‖ ^ 2 - 2 * (W i j * ⟪v i, v j⟫) := fun i j ↦ by
    rw [norm_sub_sq_real]
    ring
  have hswap : ∑ i : ι, ∑ j : ι, W i j * ‖v j‖ ^ 2 = ∑ i : ι, ∑ j : ι, W i j * ‖v i‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hW i j]
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap, htr]
  ring

/-- Upper-triangular vector-form SDP objective identity (Appendix I.1): for a
symmetric zero-diagonal weight matrix `W` on `Fin n` and Gram matrix `X i j = ⟪v i, v j⟫`,
`Tr(L X) = ∑_{i < j} W_{ij} ‖v_i - v_j‖²`. -/
theorem trace_weightedLaplacian_mul_gram_lt {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {W X : Matrix (Fin n) (Fin n) ℝ} (hSym : W.IsSymm)
    (hdiagW : ∀ i, W i i = 0) (v : Fin n → H) (hX : ∀ i j, X i j = ⟪v i, v j⟫) :
    (weightedLaplacian W * X).trace =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then W i j * ‖v i - v j‖ ^ 2 else 0 := by
  have hW : ∀ i j, W j i = W i j := fun i j ↦ by
    simpa [Matrix.IsSymm] using congrFun (congrFun hSym i) j
  rw [trace_weightedLaplacian_mul_gram hSym v hX,
    sum_fin_eq_two_mul_sum_lt (fun i j ↦ W i j * ‖v i - v j‖ ^ 2)
      (fun i j ↦ by rw [hW i j, norm_sub_rev]) (fun i ↦ by simp [hdiagW i])]
  ring

/-- PSD Gram reformulation of `(1/4) Tr(L X)` (Appendix I.1): for symmetric
zero-diagonal `W` on `Fin n` and PSD `X` with unit diagonal,
`(1/4) Tr(L X) = (1/2) ∑_{i < j} W_{ij} (1 - X_{ij})`. -/
theorem trace_weightedLaplacian_mul_psd {n : ℕ} {W X : Matrix (Fin n) (Fin n) ℝ}
    (hSym : W.IsSymm) (hdiagW : ∀ i, W i i = 0) (hX : X.PosSemidef) (hdiagX : ∀ i, X i i = 1) :
    (weightedLaplacian W * X).trace =
        (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * ‖sdpGramVec X i - sdpGramVec X j‖ ^ 2 ∧
      (1 / 4 : ℝ) * (weightedLaplacian W * X).trace =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if i < j then W i j * (1 - X i j) else 0 := by
  have h1 := trace_weightedLaplacian_mul_gram hSym (sdpGramVec X)
    (fun i j ↦ (inner_sdpGramVec hX i j).symm)
  have h2 := trace_weightedLaplacian_mul_gram_lt hSym hdiagW (sdpGramVec X)
    (fun i j ↦ (inner_sdpGramVec hX i j).symm)
  refine ⟨h1, ?_⟩
  rw [h2, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    rw [norm_sub_sq_real, norm_sdpGramVec hX (hdiagX i), norm_sdpGramVec hX (hdiagX j),
      inner_sdpGramVec hX]
    ring
  · simp [hij]

/-- Quadratic-form to upper-triangle cut identity for any symmetric zero-diagonal `W` and
Rademacher vector `x ∈ {-1, 1}ⁿ`:
`(1/4) xᵀ L x = (1/2) ∑_{i < j} W_{ij} (1 - x_i x_j)`. -/
theorem quadForm_weightedLaplacian_rademacher_eq_sum_lt {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSym : W.IsSymm) (hdiagW : ∀ i, W i i = 0) {x : Fin n → ℝ} (hx : IsRademacherVec x) :
    (1 / 4 : ℝ) * dotProduct x (weightedLaplacian W *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        if i < j then W i j * (1 - x i * x j) else 0 := by
  have hW : ∀ i j, W j i = W i j := fun i j ↦ by
    simpa [Matrix.IsSymm] using congrFun (congrFun hSym i) j
  have hdiff : ∀ i j : Fin n, (x i - x j) ^ 2 = 2 * (1 - x i * x j) := fun i j ↦ by
    rcases hx i with hi | hi <;> rcases hx j with hj | hj <;> simp [hi, hj] <;> ring
  have hterm : ∀ i j : Fin n, W i j * (x i - x j) ^ 2 = 2 * (W i j * (1 - x i * x j)) :=
    fun i j ↦ by rw [hdiff i j]; ring
  rw [quadForm_weightedLaplacian hSym]
  simp_rw [hterm]
  rw [sum_fin_eq_two_mul_sum_lt (fun i j ↦ 2 * (W i j * (1 - x i * x j)))
    (fun i j ↦ by rw [hW i j]; ring) (fun i ↦ by simp [hdiagW i])]
  have hfactor : ∀ i j : Fin n,
      (if i < j then 2 * (W i j * (1 - x i * x j)) else 0) =
        2 * (if i < j then W i j * (1 - x i * x j) else 0) := fun i j ↦ by
    split_ifs <;> ring
  simp_rw [hfactor, ← Finset.mul_sum]
  ring

/-- Lifting identity `(1/4) xᵀ L x = (1/4) Tr(L (x xᵀ))` for any square matrix `W`. -/
theorem quadForm_weightedLaplacian_eq_trace_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    (1 / 4 : ℝ) * dotProduct x (weightedLaplacian W *ᵥ x) =
      (1 / 4 : ℝ) * (weightedLaplacian W * Matrix.vecMulVec x x).trace := by
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma cut_minimization_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hSym : W.IsSymm) {x : ι → ℝ} (hx : IsRademacherVec x) :
    (1 / 4 : ℝ) * dotProduct x (weightedLaplacian W *ᵥ x) =
      ∑ i with x i = 1, ∑ j with x j ≠ 1, W i j := by
  have hW : ∀ i j, W j i = W i j := fun i j ↦ by
    simpa [Matrix.IsSymm] using congrFun (congrFun hSym i) j
  rw [quadForm_weightedLaplacian hSym]
  have hterm : ∀ i j, W i j * (x i - x j) ^ 2 =
      (if x i = 1 ∧ x j ≠ 1 then 4 * W i j else 0) +
      (if x i ≠ 1 ∧ x j = 1 then 4 * W i j else 0) := fun i j ↦ by
    rcases hx i with hi | hi <;> rcases hx j with hj | hj <;>
      simp [hi, hj, (by norm_num : (-1 : ℝ) ≠ 1)] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsymSum : ∑ i, ∑ j, (if x i ≠ 1 ∧ x j = 1 then 4 * W i j else 0) =
      ∑ i, ∑ j, (if x i = 1 ∧ x j ≠ 1 then 4 * W i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : x i = 1 ∧ x j ≠ 1
    · simp [h, hW i j]
    · have h' : ¬ (x j ≠ 1 ∧ x i = 1) := fun ⟨a, b⟩ ↦ h ⟨b, a⟩
      simp [h, h']
  have h1 : ∑ i, ∑ j, (if x i = 1 ∧ x j ≠ 1 then 4 * W i j else 0) =
      4 * ∑ i with x i = 1, ∑ j with x j ≠ 1, W i j := by
    simp_rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i = 1
    · simp only [hi, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : x j ≠ 1 <;> simp [hj]
    · simp [hi]
  rw [hsymSum, h1]
  ring

/-- **Min-Bisection ↔ Quadratic Cut & SDP Equivalence** (Appendix I.1):
for any bisection `(A, B)` of `Fin n` and `x = bisectionToRademacher A`,
the cut cardinality `(G.interedges A B).card` equals `(1/4) xᵀ L x`,
`(1/2) ∑_{i < j} (G.adjMatrix ℝ)_{ij} (1 - x_i x_j)`, and `(1/4) Tr(L (x xᵀ))`. -/
theorem card_interedges_eq_quadForm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hAB : SimpleGraph.IsBisection A B) :
    let x := bisectionToRademacher A
    ((G.interedges A B).card : ℝ) = (1 / 4 : ℝ) * dotProduct x (graphLaplacian G *ᵥ x) ∧
      (1 / 4 : ℝ) * dotProduct x (graphLaplacian G *ᵥ x) =
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
          if i < j then (G.adjMatrix ℝ) i j * (1 - x i * x j) else 0) ∧
      (1 / 4 : ℝ) * dotProduct x (graphLaplacian G *ᵥ x) =
        (1 / 4 : ℝ) * (graphLaplacian G * Matrix.vecMulVec x x).trace := by
  intro x
  have hx : IsRademacherVec x := isRademacherVec_bisectionToRademacher A
  have hcut := cut_minimization_local G.isSymm_adjMatrix hx
  have hB_eq : Finset.univ.filter (fun j : Fin n ↦ x j ≠ 1) = B := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, bisectionToRademacher_apply]
    constructor
    · intro hj
      have hjA : j ∉ A := fun hmem ↦ hj (by simp [hmem])
      exact ((SimpleGraph.isBisection_iff.mp hAB).2.1 j).resolve_left hjA
    · intro hjB
      have hjA : j ∉ A := Finset.disjoint_right.mp hAB.1 hjB
      simp [hjA]
      norm_num
  have hA_eq : Finset.univ.filter (fun i : Fin n ↦ x i = 1) = A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, bisectionToRademacher_apply]
    by_cases hi : i ∈ A
    · simp [hi]
    · simp [hi, (by norm_num : (-1 : ℝ) ≠ 1)]
  have hcard : ((G.interedges A B).card : ℝ) =
      ∑ i with x i = 1, ∑ j with x j ≠ 1, (G.adjMatrix ℝ) i j := by
    rw [hA_eq, hB_eq]
    have hfilt : G.interedges A B = (A ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2) := by
      ext p
      simp [SimpleGraph.mem_interedges_iff, Finset.mem_product, and_assoc]
    rw [hfilt, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [G.adjMatrix_apply i j]
    split_ifs <;> simp
  have hW := isWeightedGraph_adjMatrix G
  rw [graphLaplacian_def]
  refine ⟨hcard.trans hcut.symm, ?_, quadForm_weightedLaplacian_eq_trace_vecMulVec _ x⟩
  exact quadForm_weightedLaplacian_rademacher_eq_sum_lt hW.1 hW.2.2 hx

/-- Lifting any bisection `(A, B)` to `X := x xᵀ` gives `(L X).trace = 4 * #(G.interedges A B)`,
and any SDP minimizer `X_opt` over `{X ⪰ 0 | diag(X) = 1, 1ᵀ X 1 = n mod 2}` satisfies
`Tr(L X_opt) ≤ 4 * #(G.interedges A B)`. -/
theorem sdp_min_bisection_le_cut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hAB : SimpleGraph.IsBisection A B) :
    let x := bisectionToRademacher A
    let X := Matrix.vecMulVec x x
    X.PosSemidef ∧ (∀ i, X i i = 1) ∧
      dotProduct (onesVec (Fin n)) (X *ᵥ onesVec (Fin n)) = ((n % 2 : ℕ) : ℝ) ∧
      (graphLaplacian G * X).trace = 4 * ((G.interedges A B).card : ℝ) ∧
      ∀ X_opt : Matrix (Fin n) (Fin n) ℝ,
        (∀ Y : Matrix (Fin n) (Fin n) ℝ, Y.PosSemidef → (∀ i, Y i i = 1) →
          dotProduct (onesVec (Fin n)) (Y *ᵥ onesVec (Fin n)) = ((n % 2 : ℕ) : ℝ) →
          (graphLaplacian G * X_opt).trace ≤ (graphLaplacian G * Y).trace) →
        (graphLaplacian G * X_opt).trace ≤ 4 * ((G.interedges A B).card : ℝ) := by
  intro x X
  have hx := isRademacherVec_bisectionToRademacher A
  have hX_psd : X.PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  have hX_diag : ∀ i, X i i = 1 := fun i ↦ by
    change bisectionToRademacher A i * bisectionToRademacher A i = 1
    rcases hx i with h | h <;> rw [h] <;> norm_num
  have hbal := (dotProduct_bisectionToRademacher_onesVec hAB).2.2
  have hquad_bal : dotProduct (onesVec (Fin n)) (X *ᵥ onesVec (Fin n)) = ((n % 2 : ℕ) : ℝ) := by
    calc dotProduct (onesVec (Fin n)) (X *ᵥ onesVec (Fin n))
        = dotProduct (onesVec (Fin n)) ((dotProduct x (onesVec (Fin n))) • x) := by
            congr 1; ext i
            simp only [X, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
              smul_eq_mul, onesVec_apply, mul_one]
            rw [← Finset.mul_sum, mul_comm]
      _ = (dotProduct x (onesVec (Fin n))) ^ 2 := by
            rw [dotProduct_smul, dotProduct_comm (onesVec (Fin n)) x, smul_eq_mul, sq]
      _ = ((n % 2 : ℕ) : ℝ) := hbal
  obtain ⟨h1, _, h3⟩ := card_interedges_eq_quadForm G hAB
  have htr : (graphLaplacian G * X).trace = 4 * ((G.interedges A B).card : ℝ) := by
    linarith
  exact ⟨hX_psd, hX_diag, hquad_bal, htr,
    fun X_opt hopt ↦ (hopt X hX_psd hX_diag hquad_bal).trans_eq htr⟩

end MinBisectionEquiv

/-! ### 2. Raghavendra--Tan Theorem 1.2 Bridge (Theorem 15, Appendix I.1) -/

section RaghavendraTanBridge

/-- **Raghavendra--Tan Theorem 1.2 cut-form guarantee** (Theorem 15, Appendix I.1):
applying `PaperLib.Computability.raghavendra_tan_minBisection_edge_fraction`, for `δ > 0` there is
randomized polynomial-time algorithm decoding to balanced bisections `x_out ∈ {-1, 1}ⁿ` whose
Laplacian cut `(1/4) x_outᵀ L x_out` is at most `(C √ε + δ) |E(G)|` with probability `≥ 2 / 3`
whenever `G` admits a bisection of cut value at most `ε |E(G)|`. -/
theorem raghavendra_tan_minBisection_cut_guarantee :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ (r : Polynomial ℕ) (alg : Computability.ZeroOneMat × List Bool → List Bool),
        Computability.ComputableInPolyTime
          (Computability.encodeProdList Computability.encodeZeroOneMatrix
            (id : List Bool → List Bool))
          (id : List Bool → List Bool) alg ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] ⦃ε : ℝ⦄,
          0 < G.edgeFinset.card →
          0 ≤ ε →
          (∃ A B : Finset (Fin n), SimpleGraph.IsBisection A B ∧
            (1 / 4 : ℝ) * dotProduct (bisectionToRademacher A)
              (weightedLaplacian (G.adjMatrix ℝ) *ᵥ bisectionToRademacher A) ≤
              ε * (G.edgeFinset.card : ℝ)) →
          let m := r.eval (PaperLib.Computability.encodeSimpleGraphFin n G).length
          (∀ coins : Fin m → Bool,
            let out := alg (PaperLib.Computability.simpleGraphToZeroOneMat n G, List.ofFn coins)
            SimpleGraph.IsBisection (PaperLib.Computability.decodeBisectionLeft n out)
              (PaperLib.Computability.decodeBisectionRight n out)) ∧
          (2 : ℝ) / 3 ≤
            ((Finset.univ.filter fun coins : Fin m → Bool ↦
              let out := alg (PaperLib.Computability.simpleGraphToZeroOneMat n G, List.ofFn coins)
              let x_out := bisectionToRademacher (PaperLib.Computability.decodeBisectionLeft n out)
              (1 / 4 : ℝ) * dotProduct x_out (weightedLaplacian (G.adjMatrix ℝ) *ᵥ x_out) ≤
                (C * Real.sqrt ε + δ) * (G.edgeFinset.card : ℝ)).card : ℝ) / (2 : ℝ) ^ m := by
  obtain ⟨C, hC, hRT⟩ := PaperLib.Computability.raghavendra_tan_minBisection_edge_fraction
  refine ⟨C, hC, fun {δ} hδ ↦ ?_⟩
  obtain ⟨r, alg, hpoly, halg⟩ := hRT hδ
  refine ⟨r, alg, hpoly, fun n G _ {ε} hedge hε hex ↦ ?_⟩
  have hedge_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge
  obtain ⟨A, B, hAB, hquad⟩ := hex
  obtain ⟨hcut_eq, _, _⟩ := card_interedges_eq_quadForm G hAB
  rw [graphLaplacian_def] at hcut_eq
  have hex_frac : ∃ A B : Finset (Fin n), SimpleGraph.IsBisection A B ∧
      ((G.interedges A B).card : ℝ) / (G.edgeFinset.card : ℝ) ≤ ε :=
    ⟨A, B, hAB, (div_le_iff₀ hedge_pos).mpr (hcut_eq.trans_le hquad)⟩
  obtain ⟨hbis_all, hprob⟩ := halg n G hedge hε hex_frac
  refine ⟨hbis_all, hprob.trans_eq ?_⟩
  congr 3
  ext coins
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  set out := alg (PaperLib.Computability.simpleGraphToZeroOneMat n G, List.ofFn coins)
  obtain ⟨hcut_out, _, _⟩ := card_interedges_eq_quadForm G (hbis_all coins)
  rw [graphLaplacian_def] at hcut_out
  rw [← hcut_out]
  exact div_le_iff₀ hedge_pos

end RaghavendraTanBridge

/-! ### 3. Goemans--Williamson `0.878` MAXCUT Bound (Appendix K.1) -/

section GoemansWilliamson

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : Continuous f)
    (hf0 : f 0 = 0) (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuousOn
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    exact hnonneg x hx.le
  simpa [hf0] using hmono (Set.mem_Ici.mpr le_rfl) ht ht

private lemma cos_le_one_sub_sq_add_fourth {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hnn := nonneg_of_hasDerivAt_nonneg (f := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (f' := fun x ↦ -x + x ^ 3 / 6 + Real.sin x) (by fun_prop) (by simp)
    (fun x ↦ by
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; simp
      have hp4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 24) (x ^ 3 / 6) x := by
        convert (hasDerivAt_pow 4 x).div_const 24 using 1; simp; ring
      convert (((hasDerivAt_const x (1 : ℝ)).fun_sub hp2).fun_add hp4).fun_sub
        (Real.hasDerivAt_cos x) using 1
      ring)
    (fun x hx ↦ by linarith [Real.sin_ge_sub_cube hx]) ht
  linarith

private lemma sin_le_sub_cube_add_five {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have hnn := nonneg_of_hasDerivAt_nonneg (f := fun x ↦ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (f' := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) (by fun_prop) (by simp)
    (fun x ↦ by
      have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (x ^ 2 / 2) x := by
        convert (hasDerivAt_pow 3 x).div_const 6 using 1; simp; ring
      have hp5 : HasDerivAt (fun x : ℝ ↦ x ^ 5 / 120) (x ^ 4 / 24) x := by
        convert (hasDerivAt_pow 5 x).div_const 120 using 1; simp; ring
      exact (((hasDerivAt_id x).fun_sub hp3).fun_add hp5).fun_sub (Real.hasDerivAt_sin x))
    (fun x hx ↦ by linarith [cos_le_one_sub_sq_add_fourth hx]) ht
  linarith

private lemma cos_ge_one_sub_sq_add_fourth_sub_sixth {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have hnn := nonneg_of_hasDerivAt_nonneg
    (f := fun x ↦ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (f' := fun x ↦ -Real.sin x + (x - x ^ 3 / 6 + x ^ 5 / 120)) (by fun_prop) (by simp)
    (fun x ↦ by
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; simp
      have hp4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 24) (x ^ 3 / 6) x := by
        convert (hasDerivAt_pow 4 x).div_const 24 using 1; simp; ring
      have hp6 : HasDerivAt (fun x : ℝ ↦ x ^ 6 / 720) (x ^ 5 / 120) x := by
        convert (hasDerivAt_pow 6 x).div_const 720 using 1; simp; ring
      have h1 := (((hasDerivAt_const x (1 : ℝ)).fun_sub hp2).fun_add hp4).fun_sub hp6
      convert (Real.hasDerivAt_cos x).fun_sub h1 using 1
      ring)
    (fun x hx ↦ by linarith [sin_le_sub_cube_add_five hx]) ht
  linarith

private lemma sin_ge_sub_cube_add_five_sub_seven {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  have hnn := nonneg_of_hasDerivAt_nonneg
    (f := fun x ↦ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (f' := fun x ↦ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (by fun_prop) (by simp)
    (fun x ↦ by
      have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (x ^ 2 / 2) x := by
        convert (hasDerivAt_pow 3 x).div_const 6 using 1; simp; ring
      have hp5 : HasDerivAt (fun x : ℝ ↦ x ^ 5 / 120) (x ^ 4 / 24) x := by
        convert (hasDerivAt_pow 5 x).div_const 120 using 1; simp; ring
      have hp7 : HasDerivAt (fun x : ℝ ↦ x ^ 7 / 5040) (x ^ 6 / 720) x := by
        convert (hasDerivAt_pow 7 x).div_const 5040 using 1; simp; ring
      exact (Real.hasDerivAt_sin x).fun_sub
        ((((hasDerivAt_id x).fun_sub hp3).fun_add hp5).fun_sub hp7))
    (fun x hx ↦ by linarith [cos_ge_one_sub_sq_add_fourth_sub_sixth hx]) ht
  linarith

private lemma goemans_williamson_angle {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    (0.878 : ℝ) * (1 - Real.cos θ) ≤ (2 / Real.pi) * θ := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let s : ℝ := 2 / (0.878 * Real.pi)
  have hs_pos : 0 < s := by positivity
  have hs_lo : (0.725079 : ℝ) < s := by
    dsimp only [s]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hs_hi : s < (0.7251 : ℝ) := by
    dsimp only [s]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hs_lt_one : s < 1 := hs_hi.trans (by norm_num)
  let θ₁ : ℝ := Real.arcsin s
  let θ₂ : ℝ := Real.pi - θ₁
  have hθ₁_sin : Real.sin θ₁ = s := Real.sin_arcsin (by linarith) hs_lt_one.le
  have hθ₁_nonneg : 0 ≤ θ₁ := Real.arcsin_nonneg.mpr hs_pos.le
  have hθ₁_pos : 0 < θ₁ := by
    refine lt_of_le_of_ne hθ₁_nonneg (Ne.symm fun h0 ↦ ?_)
    have : Real.sin θ₁ = 0 := by rw [h0, Real.sin_zero]
    linarith
  have hθ₁_lt_half : θ₁ < Real.pi / 2 :=
    (Real.arcsin_lt_pi_div_two).mpr hs_lt_one
  have hθ₁_le_hi : θ₁ ≤ (0.812 : ℝ) := by
    have hsin_hi : s ≤ Real.sin (0.812 : ℝ) := by
      have hpoly := sin_ge_sub_cube_add_five_sub_seven (by norm_num : (0 : ℝ) ≤ 0.812)
      have hnum : (0.7251 : ℝ) ≤ 0.812 - 0.812 ^ 3 / 6 + 0.812 ^ 5 / 120 - 0.812 ^ 7 / 5040 := by
        norm_num
      linarith
    have hle_pi2 : (0.812 : ℝ) ≤ Real.pi / 2 := by linarith
    by_contra hlt
    push Not at hlt
    have hsin_lt : Real.sin (0.812 : ℝ) < Real.sin θ₁ :=
      Real.strictMonoOn_sin ⟨by linarith [hpi_pos], hle_pi2⟩
        ⟨by linarith [hpi_pos, hθ₁_nonneg], hθ₁_lt_half.le⟩ hlt
    linarith
  have hθ₂_gt_half : Real.pi / 2 < θ₂ := by dsimp only [θ₂]; linarith
  have hθ₂_lt_pi : θ₂ < Real.pi := by dsimp only [θ₂]; linarith
  let f : ℝ → ℝ := fun x ↦ (2 / Real.pi) * x - 0.878 * (1 - Real.cos x)
  have hf_cont : Continuous f := by fun_prop
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (2 / Real.pi - 0.878 * Real.sin x) x := fun x ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (2 / Real.pi) * x) (2 / Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 / Real.pi)
    have h2 : HasDerivAt (fun x : ℝ ↦ 0.878 * (1 - Real.cos x)) (0.878 * Real.sin x) x := by
      have hcos := (hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x)
      simpa using hcos.const_mul (0.878 : ℝ)
    exact h1.fun_sub h2
  have hderiv_nonneg_of_sin_le : ∀ x : ℝ, Real.sin x ≤ s → 0 ≤ 2 / Real.pi - 0.878 * Real.sin x :=
    fun x hx ↦ by
      have hmul : 0.878 * Real.sin x ≤ 0.878 * s := mul_le_mul_of_nonneg_left hx (by norm_num)
      have hEq : 0.878 * s = 2 / Real.pi := by
        dsimp only [s]; field_simp [hpi_pos.ne']
      linarith
  have hderiv_nonpos_of_le_sin : ∀ x : ℝ, s ≤ Real.sin x → 2 / Real.pi - 0.878 * Real.sin x ≤ 0 :=
    fun x hx ↦ by
      have hmul : 0.878 * s ≤ 0.878 * Real.sin x := mul_le_mul_of_nonneg_left hx (by norm_num)
      have hEq : 0.878 * s = 2 / Real.pi := by
        dsimp only [s]; field_simp [hpi_pos.ne']
      linarith
  have hf_theta2 : 0 ≤ f θ₂ := by
    have hcos_theta2 : Real.cos θ₂ = -Real.sqrt (1 - s ^ 2) := by
      rw [show θ₂ = Real.pi - θ₁ from rfl, Real.cos_pi_sub, Real.cos_arcsin]
    have hsqrt_le : Real.sqrt (1 - s ^ 2) ≤ (0.6887 : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      nlinarith
    have h2pi_mul : (2 / Real.pi) * θ₁ ≤ (2 / 3.141592 : ℝ) * 0.812 := by
      have hinv : 2 / Real.pi ≤ 2 / (3.141592 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
      exact mul_le_mul hinv hθ₁_le_hi hθ₁_nonneg (by positivity)
    have hf_eq : f θ₂ = 2 - (2 / Real.pi) * θ₁ - 0.878 * (1 + Real.sqrt (1 - s ^ 2)) := by
      simp only [f, θ₂, hcos_theta2]
      field_simp [hpi_pos.ne']
      ring
    linarith
  have hf_nonneg : 0 ≤ f θ := by
    rcases le_total θ θ₁ with hle1 | hge1
    · have hmono1 : MonotoneOn f (Set.Icc 0 θ₁) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ₁) hf_cont.continuousOn
          (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
        rw [interior_Icc] at hx
        rw [(hf_deriv x).deriv]
        refine hderiv_nonneg_of_sin_le x ?_
        rw [← hθ₁_sin]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hx.1, hpi_pos]) hθ₁_lt_half.le hx.2.le
      have h0 := hmono1 ⟨le_rfl, hθ₁_nonneg⟩ ⟨hθ0, hle1⟩ hθ0
      simpa [f] using h0
    · rcases le_total θ θ₂ with hle2 | hge2
      · have hanti : AntitoneOn f (Set.Icc θ₁ θ₂) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc θ₁ θ₂) hf_cont.continuousOn
            (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
          rw [interior_Icc] at hx
          rw [(hf_deriv x).deriv]
          refine hderiv_nonpos_of_le_sin x ?_
          rw [← hθ₁_sin]
          rcases le_total x (Real.pi / 2) with hx_lo | hx_hi
          · exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [hθ₁_nonneg, hpi_pos]) hx_lo hx.1.le
          · rw [← Real.sin_pi_sub x]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [hθ₁_nonneg, hpi_pos]) (by linarith)
              (by dsimp only [θ₂] at hx; linarith [hx.2])
        exact hf_theta2.trans
          (hanti ⟨hge1, hle2⟩ ⟨hθ₁_lt_half.le.trans hθ₂_gt_half.le, le_rfl⟩ hle2)
      · have hmono2 : MonotoneOn f (Set.Icc θ₂ Real.pi) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc θ₂ Real.pi) hf_cont.continuousOn
            (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
          rw [interior_Icc] at hx
          rw [(hf_deriv x).deriv]
          refine hderiv_nonneg_of_sin_le x ?_
          rw [← hθ₁_sin, ← Real.sin_pi_sub x]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [hx.2, hpi_pos]) hθ₁_lt_half.le
            (by dsimp only [θ₂] at hx; linarith [hx.1])
        exact hf_theta2.trans (hmono2 ⟨le_rfl, hθ₂_lt_pi.le⟩ ⟨hge2, hθpi⟩ hge2)
  simpa [f, sub_nonneg] using hf_nonneg

/-- Pointwise Goemans--Williamson inequality (Appendix K.1): for all `t ∈ [-1, 1]`,
`0.878 * (1 - t) ≤ 1 - (2 / π) * arcsin t`. -/
theorem goemans_williamson_pointwise :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, (0.878 : ℝ) * (1 - t) ≤ 1 - (2 / Real.pi) * Real.arcsin t := by
  intro t ht
  let θ : ℝ := Real.arccos t
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg t
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi t
  have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
  have hrhs : 1 - (2 / Real.pi) * Real.arcsin t = (2 / Real.pi) * θ := by
    rw [show θ = Real.arccos t from rfl, Real.arccos_eq_pi_div_two_sub_arcsin, mul_sub]
    field_simp [Real.pi_ne_zero]
  rw [hrhs, ← hcos]
  exact goemans_williamson_angle hθ0 hθpi

/-- **Goemans--Williamson `0.878` MAXCUT approximation bound** (Appendix K.1):
for any weighted graph `W` (`IsWeightedGraph W`) and any PSD `X` with unit diagonal, rounding
`X` with Algorithm 1 (`GaussianRounding`) at `p = 1 / 2` yields expected cut at least `0.878`
times the SDP objective `(1/4) Tr(L X)`. -/
theorem goemans_williamson_maxcut_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W X : Matrix ι ι ℝ} (hW : IsWeightedGraph W) (hX : X.PosSemidef) (hdiag : ∀ i, X i i = 1) :
    let hp : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 := ⟨by norm_num, le_rfl⟩
    let μ := gaussianRoundingMeasure ι (1 / 2) hp
    let ζ := gaussianRoundedVec X
    (0.878 : ℝ) * ((1 / 4 : ℝ) * (weightedLaplacian W * X).trace) ≤
      ∫ ω, (1 / 4 : ℝ) * dotProduct (ζ ω) (weightedLaplacian W *ᵥ ζ ω) ∂μ := by
  intro hp μ ζ
  have hcoord : ∀ i, MemLp (fun ω ↦ ζ ω i) 2 μ := fun i ↦ by
    have hproj :=
      (memLp_gaussianRoundedVec X (1 / 2) hp).continuousLinearMap_comp (𝕜 := ℝ)
        (EuclideanSpace.proj i)
    simpa only [EuclideanSpace.coe_proj] using hproj
  have hmean0 : ∀ i, ∫ ω, ζ ω i ∂μ = 0 := fun i ↦ by
    rw [gaussianRoundedVec_mean hX (hdiag i) hp]
    norm_num
  have hcov : secondMomentMatrix μ ζ = designCovMatrix μ ζ :=
    (designCovMatrix_eq_secondMomentMatrix_of_mean_zero
      (memLp_gaussianRoundedVec X (1 / 2) hp) hmean0).symm
  have hint_eq : ∫ ω, (1 / 4 : ℝ) * dotProduct (ζ ω) (weightedLaplacian W *ᵥ ζ ω) ∂μ =
      (1 / 4 : ℝ) * (weightedLaplacian W * designCovMatrix μ ζ).trace := by
    rw [integral_const_mul, integral_quadForm_eq_trace_secondMomentMatrix hcoord, hcov]
  rw [hint_eq]
  have htr_formula : ∀ M : Matrix ι ι ℝ, M.IsHermitian → (∀ i, M i i = 1) →
      (weightedLaplacian W * M).trace = ∑ i, ∑ j, W i j * (1 - M i j) := by
    intro M hM hMdiag
    have hMsymm : ∀ i j, M j i = M i j := fun i j ↦ by simpa using hM.apply i j
    rw [trace_weightedLaplacian_mul W M]
    simp only [hMdiag, mul_one, mul_sub, Finset.sum_sub_distrib, hMsymm]
  have hΞ_herm : (designCovMatrix μ ζ).IsHermitian :=
    (posSemidef_designCovMatrix (memLp_gaussianRoundedVec X (1 / 2) hp)).isHermitian
  have hΞ_diag : ∀ i, designCovMatrix μ ζ i i = 1 := fun i ↦ by
    rw [symmetric_rounding_cov hX hdiag hp i i, hdiag i, Real.arcsin_one]
    field_simp [Real.pi_ne_zero]
  rw [htr_formula X hX.isHermitian hdiag, htr_formula (designCovMatrix μ ζ) hΞ_herm hΞ_diag]
  have hsum_le : (0.878 : ℝ) * ∑ i, ∑ j, W i j * (1 - X i j) ≤
      ∑ i, ∑ j, W i j * (1 - designCovMatrix μ ζ i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [symmetric_rounding_cov hX hdiag hp i j]
    have hX_entry : X i j ∈ Set.Icc (-1 : ℝ) 1 := by
      have habs : |X i j| ≤ 1 := by
        rw [← inner_sdpGramVec hX]
        simpa [norm_sdpGramVec hX (hdiag i), norm_sdpGramVec hX (hdiag j)] using
          abs_real_inner_le_norm (sdpGramVec X i) (sdpGramVec X j)
      exact abs_le.mp habs
    have hpt := mul_le_mul_of_nonneg_left (goemans_williamson_pointwise (X i j) hX_entry)
      (hW.2.1 i j)
    linarith
  linarith

/-- Optimality corollary of `goemans_williamson_maxcut_bound` (Appendix K.1):
if `X` maximizes `Tr(L ·)` over `{Y ⪰ 0 | diag(Y) = 1}`, then the `p = 1 / 2` Gaussian rounding
expected cut is at least `0.878 * ((1/4) xᵀ L x)` (and `𝔼[ζᵀ L ζ] ≥ 0.878 * xᵀ L x`) for every
Rademacher vector `x ∈ {-1, 1}ⁿ`. -/
theorem goemans_williamson_maxcut_opt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W X : Matrix ι ι ℝ} (hW : IsWeightedGraph W) (hX : X.PosSemidef) (hdiag : ∀ i, X i i = 1)
    (hopt : ∀ Y : Matrix ι ι ℝ, Y.PosSemidef → (∀ i, Y i i = 1) →
      (weightedLaplacian W * Y).trace ≤ (weightedLaplacian W * X).trace)
    {x : ι → ℝ} (hx : IsRademacherVec x) :
    let hp : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 := ⟨by norm_num, le_rfl⟩
    let μ := gaussianRoundingMeasure ι (1 / 2) hp
    let ζ := gaussianRoundedVec X
    (0.878 : ℝ) * ((1 / 4 : ℝ) * dotProduct x (weightedLaplacian W *ᵥ x)) ≤
        ∫ ω, (1 / 4 : ℝ) * dotProduct (ζ ω) (weightedLaplacian W *ᵥ ζ ω) ∂μ ∧
      (0.878 : ℝ) * dotProduct x (weightedLaplacian W *ᵥ x) ≤
        ∫ ω, dotProduct (ζ ω) (weightedLaplacian W *ᵥ ζ ω) ∂μ := by
  intro hp μ ζ
  have hY_psd : (Matrix.vecMulVec x x).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  have hY_diag : ∀ i, Matrix.vecMulVec x x i i = 1 := fun i ↦ by
    rcases hx i with h | h <;> simp [Matrix.vecMulVec_apply, h]
  have hle_tr : dotProduct x (weightedLaplacian W *ᵥ x) ≤ (weightedLaplacian W * X).trace := by
    have hq := quadForm_weightedLaplacian_eq_trace_vecMulVec W x
    have htr_eq : dotProduct x (weightedLaplacian W *ᵥ x) =
        (weightedLaplacian W * Matrix.vecMulVec x x).trace := by linarith
    rw [htr_eq]
    exact hopt _ hY_psd hY_diag
  have hgw := goemans_williamson_maxcut_bound hW hX hdiag
  dsimp only at hgw
  have h1 : (0.878 : ℝ) * ((1 / 4 : ℝ) * dotProduct x (weightedLaplacian W *ᵥ x)) ≤
      ∫ ω, (1 / 4 : ℝ) * dotProduct (ζ ω) (weightedLaplacian W *ᵥ ζ ω) ∂μ := by
    have hmul : (0.878 : ℝ) * ((1 / 4 : ℝ) * dotProduct x (weightedLaplacian W *ᵥ x)) ≤
        (0.878 : ℝ) * ((1 / 4 : ℝ) * (weightedLaplacian W * X).trace) := by gcongr
    exact hmul.trans hgw
  refine ⟨h1, ?_⟩
  rw [integral_const_mul] at h1
  linarith

end GoemansWilliamson

end Papers.arxiv_2601_17145
