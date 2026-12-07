module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. N. Mooij, M. Baudena, A. S. von der
   Heydt, L. Miele, I. Kryven, "A dynamic mechanism for prevalence of triangles in competitive
   networks", arXiv:2603.17584 (v2), https://arxiv.org/abs/2603.17584. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2603_17584.LotkaVolterra

import Mathlib.Data.Fin.VecNotation

/-!
# Universal Bounds and Extremal Graphs for Critical Coupling

This module formalizes the universal lower and upper bounds on the critical coupling `τ_c(G)` and
their extremal graph characterizations from Section 2.1 of `arXiv:2603.17584v2`.

## Main declarations

- **Equilibrium branch coordinate bounds**: `lvEquilibrium_le_one_of_nonneg`,
  `one_sub_mul_degree_le_lvEquilibrium_of_nonneg`, `lvEquilibrium_mem_Icc_of_lt_inv_maxDegree`.
- **Universal lower and spectral upper bounds (Lemma 1)**: `criticalCoupling_ge_inv_maxDegree`,
  `criticalCoupling_le_neg_inv_minEigenvalue`, `criticalCoupling_mem_Icc_maxDegree_minEigenvalue`,
  `criticalCouplingENN_ge_inv_maxDegree`.
- **Star graph evaluation and uniqueness (Lemma 2)**: `lvEquilibrium_starGraph_center`,
  `lvEquilibrium_starGraph_leaf`, `criticalCoupling_starGraph`, `criticalCouplingENN_starGraph`,
  `criticalCoupling_ge_inv_card_sub_one_of_connected`,
  `criticalCoupling_eq_inv_card_sub_one_iff_starGraph`.
- **Maximum-degree attainment and double-star remark (Corollary 1 & Remark 1)**:
  `criticalCoupling_eq_inv_maxDegree_of_starGraph_component`, `doubleStarGraph`,
  `doubleStarGraph_def`, `doubleStarGraph_adj`, `connected_doubleStarGraph`,
  `maxDegree_doubleStarGraph`, `lvEquilibrium_doubleStarGraph_hub`,
  `lvEquilibrium_doubleStarGraph_shared`, `lvEquilibrium_doubleStarGraph_leaf`,
  `criticalCoupling_doubleStarGraph`, `not_exists_component_iso_starGraph_doubleStarGraph`.
- **Universal upper bound and complete-graph characterization (Lemma 3)**: `minEigenvalue_top`,
  `criticalCoupling_top`, `criticalCouplingENN_top`, `criticalCoupling_le_one`,
  `criticalCouplingENN_le_one`, `criticalCoupling_eq_one_iff_of_connected`,
  `criticalCoupling_eq_one_iff`, `criticalCouplingENN_eq_one_iff`.
- **Main extremal theorems (Theorem 1)**: `theorem1_connected_bounds_and_extremals`,
  `theorem1_maxDegree_bounds_and_extremals`.

## Source correspondence

Formalizes Section 2.1 (`\label{sec:analytic}`), including Theorem 1 (`\label{th:general}`),
Lemma 1 (`\label{lem:critical_coupling_lower}`), Lemma 2 (`\label{lem:dmax}`), Corollary 1,
Remark 1 (`\label{fig:double_star}`), and Lemma 3 (`\label{lem:critical_coupling_upper}`) of
M. N. Mooij, M. Baudena, A. S. von der Heydt, L. Miele, and I. Kryven, "A dynamic mechanism for
prevalence of triangles in competitive networks", `arXiv:2603.17584v2`.
-/

@[expose] public section

open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2603_17584

open scoped Papers.arxiv_2603_17584

/-! ### 1. Coordinate Bounds and Universal Lower/Spectral Bounds (Lemma 1) -/

section LowerBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma criticalCoupling_congr (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @criticalCoupling V _ _ G d₁ = @criticalCoupling V _ _ G d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

omit [DecidableEq V] in
private lemma adjMatrix_mulVec_eq_sum_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) (i : V) :
    (G.adjMatrix ℝ *ᵥ x) i = ∑ j ∈ G.neighborFinset i, x j := by
  rw [Matrix.mulVec, dotProduct]
  have hfilt : Finset.univ.filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
    ext j
    simp
  rw [← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

private lemma lvEquilibrium_eq_one_sub_sum_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {τ : ℝ} (hU : IsUnit (1 + τ • G.adjMatrix ℝ)) (i : V) :
    lvEquilibrium G τ i = 1 - τ * ∑ j ∈ G.neighborFinset i, lvEquilibrium G τ j := by
  have hmul := congrFun (mulVec_lvEquilibrium_of_isUnit G hU) i
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, adjMatrix_mulVec_eq_sum_neighborFinset] at hmul
  linarith

/-- Whenever `1 + τ • G.adjMatrix ℝ` is invertible, `τ ≥ 0`, and `lvEquilibrium G τ` is
entrywise nonnegative, every coordinate satisfies `lvEquilibrium G τ i ≤ 1`. -/
theorem lvEquilibrium_le_one_of_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ}
    (hU : IsUnit (1 + τ • G.adjMatrix ℝ)) (hτ : 0 ≤ τ)
    (hnn : ∀ j : V, 0 ≤ lvEquilibrium G τ j) (i : V) :
    lvEquilibrium G τ i ≤ 1 := by
  rw [lvEquilibrium_eq_one_sub_sum_neighborFinset G hU i]
  have hsum_nn : 0 ≤ ∑ j ∈ G.neighborFinset i, lvEquilibrium G τ j :=
    Finset.sum_nonneg fun j _ ↦ hnn j
  nlinarith

/-- Whenever `1 + τ • G.adjMatrix ℝ` is invertible, `τ ≥ 0`, and `lvEquilibrium G τ` is
entrywise nonnegative, every coordinate satisfies `1 - τ * G.degree i ≤ lvEquilibrium G τ i`. -/
theorem one_sub_mul_degree_le_lvEquilibrium_of_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {τ : ℝ} (hU : IsUnit (1 + τ • G.adjMatrix ℝ)) (hτ : 0 ≤ τ)
    (hnn : ∀ j : V, 0 ≤ lvEquilibrium G τ j) (i : V) :
    1 - τ * (G.degree i : ℝ) ≤ lvEquilibrium G τ i := by
  rw [lvEquilibrium_eq_one_sub_sum_neighborFinset G hU i]
  have hle1 : ∀ j : V, lvEquilibrium G τ j ≤ 1 :=
    lvEquilibrium_le_one_of_nonneg G hU hτ hnn
  have hsum_le : (∑ j ∈ G.neighborFinset i, lvEquilibrium G τ j) ≤ (G.degree i : ℝ) := by
    calc (∑ j ∈ G.neighborFinset i, lvEquilibrium G τ j)
        ≤ ∑ _j ∈ G.neighborFinset i, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hle1 j
      _ = (G.degree i : ℝ) := by simp
  nlinarith

private lemma posDef_one_add_smul_adjMatrix_of_lt_inv_maxDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 0 < G.maxDegree) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ < (G.maxDegree : ℝ)⁻¹) :
    (1 + τ • G.adjMatrix ℝ).PosDef := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_one_add_smul_adjMatrix G τ))
      fun v hv ↦ absurd (Subsingleton.elim v 0) hv
  · rw [posDef_one_add_smul_adjMatrix_iff G hτ0]
    have hspec := (G.isSymm_adjMatrix (α := ℝ)).neg_realSpectralRadius_le_minEigenvalue
    have hdeg := G.adjSpectralRadius_le_maxDegree
    rw [SimpleGraph.adjSpectralRadius_def] at hdeg
    have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hΔ
    have hprod : τ * (G.maxDegree : ℝ) < 1 :=
      (lt_div_iff₀ hΔ_pos).mp (by simpa [one_div] using hτ)
    have hmin_ge : -(G.maxDegree : ℝ) ≤ (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue := by linarith
    nlinarith

/-- For `0 ≤ τ < (G.maxDegree : ℝ)⁻¹` (with `0 < G.maxDegree`), every coordinate of
`lvEquilibrium G τ` lies in `[1 - τ * G.maxDegree, 1]`. -/
theorem lvEquilibrium_mem_Icc_of_lt_inv_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 0 < G.maxDegree) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < (G.maxDegree : ℝ)⁻¹) (i : V) :
    1 - τ * (G.maxDegree : ℝ) ≤ lvEquilibrium G τ i ∧ lvEquilibrium G τ i ≤ 1 := by
  have hpd := posDef_one_add_smul_adjMatrix_of_lt_inv_maxDegree G hΔ hτ0 hτ
  have hU := hpd.isUnit
  have hne : Nonempty V := ⟨i⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (lvEquilibrium G τ)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (lvEquilibrium G τ)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (lvEquilibrium G τ)
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (lvEquilibrium G τ)
  have hm_le : ∀ j : V, m ≤ lvEquilibrium G τ j := fun j ↦
    Finset.inf'_le (lvEquilibrium G τ) (Finset.mem_univ j)
  have hle_M : ∀ j : V, lvEquilibrium G τ j ≤ M := fun j ↦
    Finset.le_sup' (lvEquilibrium G τ) (Finset.mem_univ j)
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hΔ
  have hτΔ_lt : τ * (G.maxDegree : ℝ) < 1 :=
    (lt_div_iff₀ hΔ_pos).mp (by simpa [one_div] using hτ)
  have hM_nonneg : 0 ≤ M := by
    by_contra! hM_neg
    have hsum_neg : ∑ j ∈ G.neighborFinset i₁, lvEquilibrium G τ j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ (hle_M j).trans hM_neg.le
    have hx_ge : 1 ≤ lvEquilibrium G τ i₁ := by
      rw [lvEquilibrium_eq_one_sub_sum_neighborFinset G hU i₁]
      nlinarith
    linarith [hi₁]
  have hM_bound : M ≤ 1 - τ * (G.degree i₁ : ℝ) * m := by
    have hsum_ge : (G.degree i₁ : ℝ) * m ≤ ∑ j ∈ G.neighborFinset i₁, lvEquilibrium G τ j := by
      calc (G.degree i₁ : ℝ) * m
          = ∑ _j ∈ G.neighborFinset i₁, m := by simp
        _ ≤ ∑ j ∈ G.neighborFinset i₁, lvEquilibrium G τ j :=
          Finset.sum_le_sum fun j _ ↦ hm_le j
    have hτsum : τ * ((G.degree i₁ : ℝ) * m) ≤
        τ * ∑ j ∈ G.neighborFinset i₁, lvEquilibrium G τ j :=
      mul_le_mul_of_nonneg_left hsum_ge hτ0
    calc M = lvEquilibrium G τ i₁ := hi₁
      _ = 1 - τ * ∑ j ∈ G.neighborFinset i₁, lvEquilibrium G τ j :=
        lvEquilibrium_eq_one_sub_sum_neighborFinset G hU i₁
      _ ≤ 1 - τ * ((G.degree i₁ : ℝ) * m) := by linarith
      _ = 1 - τ * (G.degree i₁ : ℝ) * m := by ring
  have hm_nonneg : 0 ≤ m := by
    by_contra! hm_neg
    have hdeg1 : (G.degree i₁ : ℝ) ≤ (G.maxDegree : ℝ) :=
      Nat.cast_le.mpr (G.degree_le_maxDegree i₁)
    have hM_le : M ≤ 1 - τ * (G.maxDegree : ℝ) * m := by
      have h1 : τ * (G.degree i₁ : ℝ) * (-m) ≤ τ * (G.maxDegree : ℝ) * (-m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg1 hτ0) (neg_pos.mpr hm_neg).le
      linarith
    have hsum_le : (∑ j ∈ G.neighborFinset i₀, lvEquilibrium G τ j) ≤ (G.degree i₀ : ℝ) * M := by
      calc (∑ j ∈ G.neighborFinset i₀, lvEquilibrium G τ j)
          ≤ ∑ _j ∈ G.neighborFinset i₀, M := Finset.sum_le_sum fun j _ ↦ hle_M j
        _ = (G.degree i₀ : ℝ) * M := by simp
    have hdeg0 : (G.degree i₀ : ℝ) ≤ (G.maxDegree : ℝ) :=
      Nat.cast_le.mpr (G.degree_le_maxDegree i₀)
    have hm_ge1 : 1 - τ * (G.maxDegree : ℝ) * M ≤ m := by
      have h1 : τ * (G.degree i₀ : ℝ) * M ≤ τ * (G.maxDegree : ℝ) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg0 hτ0) hM_nonneg
      have h2 : τ * ∑ j ∈ G.neighborFinset i₀, lvEquilibrium G τ j ≤ τ * ((G.degree i₀ : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsum_le hτ0
      have hi₀_eq : m = 1 - τ * ∑ j ∈ G.neighborFinset i₀, lvEquilibrium G τ j :=
        hi₀.trans (lvEquilibrium_eq_one_sub_sum_neighborFinset G hU i₀)
      linarith
    have hm_ge2 : 1 - τ * (G.maxDegree : ℝ) * (1 - τ * (G.maxDegree : ℝ) * m) ≤ m := by
      have h1 : τ * (G.maxDegree : ℝ) * M ≤
          τ * (G.maxDegree : ℝ) * (1 - τ * (G.maxDegree : ℝ) * m) :=
        mul_le_mul_of_nonneg_left hM_le (mul_nonneg hτ0 hΔ_pos.le)
      linarith
    have hsq_lt : (τ * (G.maxDegree : ℝ)) ^ 2 < 1 := by
      have hnn : 0 ≤ τ * (G.maxDegree : ℝ) := mul_nonneg hτ0 hΔ_pos.le
      nlinarith
    have hprod_pos : 0 < (1 - (τ * (G.maxDegree : ℝ)) ^ 2) * m := by linarith
    have hfac_pos : 0 < 1 - (τ * (G.maxDegree : ℝ)) ^ 2 := sub_pos.mpr hsq_lt
    linarith [pos_of_mul_pos_right hprod_pos hfac_pos.le]
  have hnn : ∀ j : V, 0 ≤ lvEquilibrium G τ j := fun j ↦ hm_nonneg.trans (hm_le j)
  refine ⟨?_, lvEquilibrium_le_one_of_nonneg G hU hτ0 hnn i⟩
  have h1 := one_sub_mul_degree_le_lvEquilibrium_of_nonneg G hU hτ0 hnn i
  have hdeg : (G.degree i : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree i)
  have hmul : τ * (G.degree i : ℝ) ≤ τ * (G.maxDegree : ℝ) := mul_le_mul_of_nonneg_left hdeg hτ0
  linarith

omit [DecidableEq V] in
private lemma edgeFinset_nonempty_of_maxDegree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : 0 < G.maxDegree) : G.edgeFinset.Nonempty := by
  have : Nonempty V := by
    by_contra! hemp
    have hemp' : IsEmpty V := hemp
    simp at hΔ
  obtain ⟨u, _⟩ := G.exists_maximal_degree_vertex
  have hpos : 0 < G.degree u := by omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hle : G.degree u ≤ ∑ v : V, G.degree v :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le (G.degree x)) (Finset.mem_univ u)
  exact Finset.card_pos.mp (by omega)

/-- Universal lower bound on critical coupling in terms of maximum degree: for every finite simple
graph `G`, `(G.maxDegree : ℝ)⁻¹ ≤ criticalCoupling G`. -/
theorem criticalCoupling_ge_inv_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℝ)⁻¹ ≤ criticalCoupling G := by
  by_cases hΔ : G.maxDegree = 0
  · simp [hΔ, criticalCoupling_nonneg G]
  · have hΔ_pos : 0 < G.maxDegree := Nat.pos_of_ne_zero hΔ
    have hΔR_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hΔ_pos
    have hE : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_maxDegree_pos hΔ_pos
    have hmin := minEigenvalue_adjMatrix_le_neg_one hE
    let τ₁ : ℝ := -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹
    have hτ₁_pos : 0 < τ₁ := neg_pos.mpr (inv_neg''.mpr (by linarith))
    have hτ₁_not : ¬ IsCoexistenceCoupling G τ₁ := fun hcoex ↦
      lt_irrefl _ ((posDef_one_add_smul_adjMatrix_iff_lt hE hτ₁_pos.le).mp hcoex.1)
    have hS : {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ}.Nonempty := ⟨τ₁, hτ₁_pos, hτ₁_not⟩
    have hcoex : ∀ τ : ℝ, 0 ≤ τ → τ < (G.maxDegree : ℝ)⁻¹ → IsCoexistenceCoupling G τ := by
      intro τ hτ0 hτ
      refine ⟨posDef_one_add_smul_adjMatrix_of_lt_inv_maxDegree G hΔ_pos hτ0 hτ, fun i ↦ ?_⟩
      have hmem := lvEquilibrium_mem_Icc_of_lt_inv_maxDegree G hΔ_pos hτ0 hτ i
      have hprod : τ * (G.maxDegree : ℝ) < 1 :=
        (lt_div_iff₀ hΔR_pos).mp (by simpa [one_div] using hτ)
      linarith
    rw [criticalCoupling_def]
    refine le_csInf hS fun τ ⟨hτ0, hnot⟩ ↦ ?_
    exact not_lt.mp fun hlt ↦ hnot (hcoex τ hτ0.le hlt)

/-- Spectral upper bound on critical coupling: for every finite simple graph `G` with at least one
edge, `criticalCoupling G ≤ -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹`. -/
theorem criticalCoupling_le_neg_inv_minEigenvalue {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    criticalCoupling G ≤ -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹ := by
  have hmin : (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue ≤ -1 :=
    minEigenvalue_adjMatrix_le_neg_one hE
  let τ₁ : ℝ := -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹
  have hτ₁_pos : 0 < τ₁ := neg_pos.mpr (inv_neg''.mpr (by linarith))
  have hnot : ¬ IsCoexistenceCoupling G τ₁ := fun hcoex ↦
    lt_irrefl _ ((posDef_one_add_smul_adjMatrix_iff_lt hE hτ₁_pos.le).mp hcoex.1)
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hτ₁_pos, hnot⟩

/-- Combined maximum-degree and minimum-eigenvalue interval for critical coupling: for every finite
simple graph `G` with at least one edge,
`criticalCoupling G ∈ [(G.maxDegree : ℝ)⁻¹, -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹]`. -/
theorem criticalCoupling_mem_Icc_maxDegree_minEigenvalue {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    criticalCoupling G ∈
      Set.Icc ((G.maxDegree : ℝ)⁻¹) (-((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹) :=
  ⟨criticalCoupling_ge_inv_maxDegree G, criticalCoupling_le_neg_inv_minEigenvalue hE⟩

private lemma criticalCouplingENN_eq_ofReal_of_edges {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    criticalCouplingENN G = ENNReal.ofReal (criticalCoupling G) := by
  obtain ⟨e, he⟩ := hE
  have hΔ_pos : 0 < G.maxDegree := by
    induction e using Sym2.ind with
    | _ u _ =>
      have hadj : G.Adj u _ := G.mem_edgeFinset.mp he
      have hpos : 0 < G.degree u := Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset u _).mpr hadj⟩
      exact lt_of_lt_of_le hpos (G.degree_le_maxDegree u)
  have hpos : 0 < criticalCoupling G :=
    lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hΔ_pos)) (criticalCoupling_ge_inv_maxDegree G)
  have hnot : ¬ IsCoexistenceCoupling G (criticalCoupling G) := by
    by_cases hlt : criticalCoupling G < -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹
    · obtain ⟨_, _, i, hi0⟩ := exists_zero_of_criticalCoupling_lt ⟨e, he⟩ hlt
      exact fun hc ↦ (hc.2 i).ne' hi0
    · exact fun hc ↦ hlt ((posDef_one_add_smul_adjMatrix_iff_lt
        ⟨e, he⟩ (criticalCoupling_nonneg G)).mp hc.1)
  rw [criticalCouplingENN_def]
  exact le_antisymm
    (sInf_le ⟨criticalCoupling G, ⟨hpos, hnot⟩, rfl⟩)
    (le_sInf fun x ⟨τ, hτ, hx⟩ ↦ hx ▸ ENNReal.ofReal_le_ofReal (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ hτ))

/-- Extended real lower bound: `(G.maxDegree : ℝ≥0∞)⁻¹ ≤ criticalCouplingENN G` for every finite
simple graph `G`. -/
theorem criticalCouplingENN_ge_inv_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℝ≥0∞)⁻¹ ≤ criticalCouplingENN G := by
  by_cases hΔ : G.maxDegree = 0
  · have hE : G.edgeFinset = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeFinset.mp he
        have hpos : 0 < G.degree u := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
        have hle : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
        omega
    have hcoex : ∀ τ : ℝ, IsCoexistenceCoupling G τ :=
      isCoexistenceCoupling_of_edgeFinset_eq_empty hE
    have hS : {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun τ ⟨_, hnot⟩ ↦ hnot (hcoex τ)
    rw [criticalCouplingENN_def, hS, Set.image_empty, sInf_empty, hΔ, Nat.cast_zero,
      ENNReal.inv_zero]
  · have hΔ_pos : 0 < G.maxDegree := Nat.pos_of_ne_zero hΔ
    have hΔR_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hΔ_pos
    rw [criticalCouplingENN_def]
    refine le_sInf ?_
    rintro _ ⟨τ, ⟨hτ0, hnot⟩, rfl⟩
    have hle : (G.maxDegree : ℝ)⁻¹ ≤ τ :=
      (criticalCoupling_ge_inv_maxDegree G).trans (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hτ0, hnot⟩)
    have hof : ENNReal.ofReal ((G.maxDegree : ℝ)⁻¹) ≤ ENNReal.ofReal τ :=
      ENNReal.ofReal_le_ofReal hle
    have hinv_eq : (G.maxDegree : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((G.maxDegree : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hΔR_pos, ENNReal.ofReal_natCast]
    rwa [hinv_eq]

end LowerBounds

/-! ### 2. Star Graphs and Uniqueness of the Connected Minimizer (Lemma 2 & Corollary 1) -/

section StarGraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma starGraph_mulVec_formula (r : V) (τ a b : ℝ) :
    (1 + τ • (SimpleGraph.starGraph r).adjMatrix ℝ) *ᵥ
      (fun v : V ↦ if v = r then a else b) =
      fun v : V ↦ if v = r then a + τ * ((Fintype.card V : ℝ) - 1) * b else b + τ * a := by
  ext v
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, adjMatrix_mulVec_eq_sum_neighborFinset]
  by_cases hv : v = r
  · subst hv
    have : Nonempty V := ⟨v⟩
    simp only [↓reduceIte]
    have hsum : (∑ j ∈ (SimpleGraph.starGraph v).neighborFinset v,
        (if j = v then a else b)) = ((Fintype.card V : ℝ) - 1) * b := by
      have hcongr : (∑ j ∈ (SimpleGraph.starGraph v).neighborFinset v,
          (if j = v then a else b)) =
          ∑ _j ∈ (SimpleGraph.starGraph v).neighborFinset v, b := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ v := ((SimpleGraph.starGraph v).mem_neighborFinset v j).mp hj |>.symm.ne
        simp [hne]
      rw [hcongr, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.degree_starGraph_center, nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [hsum]
    ring
  · simp only [hv, ↓reduceIte]
    have hnb : (SimpleGraph.starGraph r).neighborFinset v = {r} := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ False.elim (hv h1)) id,
        by rintro rfl; exact ⟨hv, Or.inr rfl⟩⟩
    rw [hnb, Finset.sum_singleton]
    simp

private lemma posDef_one_add_smul_starGraph (r : V) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ ((Fintype.card V : ℝ) - 1)⁻¹) (hcard : 3 ≤ Fintype.card V) :
    (1 + τ • (SimpleGraph.starGraph r).adjMatrix ℝ).PosDef := by
  have : Nonempty V := ⟨r⟩
  let d : ℝ := (Fintype.card V : ℝ) - 1
  have hd_ge : (2 : ℝ) ≤ d := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hcard
    linarith
  have hd_pos : 0 < d := by linarith
  have hH : (1 + τ • (SimpleGraph.starGraph r).adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_one_add_smul_adjMatrix (SimpleGraph.starGraph r) τ)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  have hquad : v ⬝ᵥ ((1 + τ • (SimpleGraph.starGraph r).adjMatrix ℝ) *ᵥ v) =
      (1 - d * τ ^ 2) * (v r) ^ 2 +
        ∑ u ∈ Finset.univ.erase r, (v u + τ * v r) ^ 2 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hvv : v ⬝ᵥ v = (v r) ^ 2 + ∑ u ∈ Finset.univ.erase r, (v u) ^ 2 := by
      simp only [dotProduct, ← sq]
      rw [← Finset.add_sum_erase Finset.univ (fun u ↦ (v u) ^ 2) (Finset.mem_univ r)]
    have hvAv : v ⬝ᵥ ((SimpleGraph.starGraph r).adjMatrix ℝ *ᵥ v) =
        2 * v r * ∑ u ∈ Finset.univ.erase r, v u := by
      simp only [dotProduct, adjMatrix_mulVec_eq_sum_neighborFinset]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      have hr_nb : (SimpleGraph.starGraph r).neighborFinset r = Finset.univ.erase r := by
        ext u
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, eq_comm]
      have hu_nb : ∀ u ∈ Finset.univ.erase r,
          (SimpleGraph.starGraph r).neighborFinset u = {r} := fun u hu ↦ by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ False.elim ((Finset.mem_erase.mp hu).1 h1)) id,
          by rintro rfl; exact ⟨(Finset.mem_erase.mp hu).1, Or.inr rfl⟩⟩
      rw [hr_nb]
      have h2 : (∑ u ∈ Finset.univ.erase r,
          v u * ∑ w ∈ (SimpleGraph.starGraph r).neighborFinset u, v w) =
          ∑ u ∈ Finset.univ.erase r, v u * v r := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [hu_nb u hu, Finset.sum_singleton]
      rw [h2, ← Finset.sum_mul]
      ring
    have hsum_sq : (∑ u ∈ Finset.univ.erase r, (v u + τ * v r) ^ 2) =
        (∑ u ∈ Finset.univ.erase r, (v u) ^ 2) +
          2 * τ * v r * (∑ u ∈ Finset.univ.erase r, v u) +
          d * τ ^ 2 * (v r) ^ 2 := by
      have hexp : ∀ u ∈ Finset.univ.erase r,
          (v u + τ * v r) ^ 2 = (v u) ^ 2 + (2 * τ * v r) * v u + τ ^ 2 * (v r) ^ 2 :=
        fun u _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      ring
    rw [hvv, hvAv, hsum_sq]
    ring
  rw [star_trivial, hquad]
  have hτd_le : τ * d ≤ 1 := (le_div_iff₀ hd_pos).mp (by simpa [one_div] using hτ)
  have hcoeff_pos : 0 < 1 - d * τ ^ 2 := by
    have h1 : d * τ ^ 2 = τ * (τ * d) := by ring
    have h2 : τ * (τ * d) ≤ τ * 1 := mul_le_mul_of_nonneg_left hτd_le hτ0
    have h3 : τ < 1 := lt_of_le_of_lt hτ (inv_lt_one_of_one_lt₀ (by linarith))
    linarith
  have hsum_nn : 0 ≤ ∑ u ∈ Finset.univ.erase r, (v u + τ * v r) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ sq_nonneg _
  by_cases hvr : v r = 0
  · obtain ⟨u, hu⟩ := Function.ne_iff.mp hv
    have hur : u ≠ r := fun h ↦ hu (h ▸ hvr)
    have hu_mem : u ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hur, Finset.mem_univ u⟩
    have hu_pos : 0 < (v u + τ * v r) ^ 2 := by
      rw [hvr, mul_zero, add_zero]
      exact sq_pos_of_ne_zero hu
    have hsum_pos : 0 < ∑ w ∈ Finset.univ.erase r, (v w + τ * v r) ^ 2 :=
      Finset.sum_pos' (fun w _ ↦ sq_nonneg _) ⟨u, hu_mem, hu_pos⟩
    linarith [mul_nonneg hcoeff_pos.le (sq_nonneg (v r))]
  · have h1_pos : 0 < (1 - d * τ ^ 2) * (v r) ^ 2 := mul_pos hcoeff_pos (sq_pos_of_ne_zero hvr)
    linarith

private lemma starGraph_maxDegree (r : V) :
    (SimpleGraph.starGraph r).maxDegree = Fintype.card V - 1 := by
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_) ?_
  · by_cases hv : v = r
    · subst hv
      rw [SimpleGraph.degree_starGraph_center]
    · rw [SimpleGraph.degree_starGraph_of_ne_center hv]
      have hlt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, r, hv⟩
      omega
  · simpa [SimpleGraph.degree_starGraph_center] using
      (SimpleGraph.starGraph r).degree_le_maxDegree r

private lemma starGraph_mulVec_eq_one_of_lt (r : V) (hcard : 2 ≤ Fintype.card V) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ < ((Fintype.card V : ℝ) - 1)⁻¹) :
    let d : ℝ := (Fintype.card V : ℝ) - 1
    let a : ℝ := (1 - d * τ) / (1 - d * τ ^ 2)
    let b : ℝ := (1 - τ) / (1 - d * τ ^ 2)
    (1 + τ • (SimpleGraph.starGraph r).adjMatrix ℝ) *ᵥ
      (fun v : V ↦ if v = r then a else b) = (fun _ ↦ 1) := by
  intro d a b
  have hd_ge : (1 : ℝ) ≤ d := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hcard
    linarith
  have hd_pos : 0 < d := by linarith
  have hτd_lt : τ * d < 1 := (lt_div_iff₀ hd_pos).mp (by simpa [one_div] using hτ)
  have hden_ne : 1 - d * τ ^ 2 ≠ 0 := by
    have h1 : d * τ ^ 2 = τ * (τ * d) := by ring
    have h2 : τ * (τ * d) ≤ τ * 1 := mul_le_mul_of_nonneg_left hτd_lt.le hτ0
    have h3 : τ < 1 := lt_of_lt_of_le hτ (inv_le_one_of_one_le₀ hd_ge)
    linarith
  rw [starGraph_mulVec_formula]
  ext v
  split_ifs
  · calc a + τ * ((Fintype.card V : ℝ) - 1) * b
        = (1 - d * τ ^ 2) * (1 - d * τ ^ 2)⁻¹ := by dsimp only [a, b, d]; ring
      _ = 1 := mul_inv_cancel₀ hden_ne
  · calc b + τ * a
        = (1 - d * τ ^ 2) * (1 - d * τ ^ 2)⁻¹ := by dsimp only [a, b, d]; ring
      _ = 1 := mul_inv_cancel₀ hden_ne

/-- Explicit center equilibrium value on `SimpleGraph.starGraph r` for
`0 ≤ τ < ((Fintype.card V : ℝ) - 1)⁻¹`. -/
theorem lvEquilibrium_starGraph_center (r : V) (hcard : 2 ≤ Fintype.card V) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ < ((Fintype.card V : ℝ) - 1)⁻¹) :
    lvEquilibrium (SimpleGraph.starGraph r) τ r =
      (1 - ((Fintype.card V : ℝ) - 1) * τ) / (1 - ((Fintype.card V : ℝ) - 1) * τ ^ 2) := by
  have hmul := starGraph_mulVec_eq_one_of_lt r hcard hτ0 hτ
  have hΔ : (SimpleGraph.starGraph r).maxDegree = Fintype.card V - 1 := starGraph_maxDegree r
  have hΔ_pos : 0 < (SimpleGraph.starGraph r).maxDegree := by omega
  have hτ' : τ < ((SimpleGraph.starGraph r).maxDegree : ℝ)⁻¹ := by
    rwa [hΔ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨r⟩), Nat.cast_one]
  have hU := (posDef_one_add_smul_adjMatrix_of_lt_inv_maxDegree
    (SimpleGraph.starGraph r) hΔ_pos hτ0 hτ').isUnit
  have heq := congrFun (eq_lvEquilibrium_of_mulVec_eq_one (SimpleGraph.starGraph r) hU hmul) r
  simpa using heq.symm

/-- Explicit leaf equilibrium value on `SimpleGraph.starGraph r` for `v ≠ r` and
`0 ≤ τ < ((Fintype.card V : ℝ) - 1)⁻¹`. -/
theorem lvEquilibrium_starGraph_leaf (r : V) (hcard : 2 ≤ Fintype.card V) {v : V} (hv : v ≠ r)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < ((Fintype.card V : ℝ) - 1)⁻¹) :
    lvEquilibrium (SimpleGraph.starGraph r) τ v =
      (1 - τ) / (1 - ((Fintype.card V : ℝ) - 1) * τ ^ 2) := by
  have hmul := starGraph_mulVec_eq_one_of_lt r hcard hτ0 hτ
  have hΔ : (SimpleGraph.starGraph r).maxDegree = Fintype.card V - 1 := starGraph_maxDegree r
  have hΔ_pos : 0 < (SimpleGraph.starGraph r).maxDegree := by omega
  have hτ' : τ < ((SimpleGraph.starGraph r).maxDegree : ℝ)⁻¹ := by
    rwa [hΔ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨r⟩), Nat.cast_one]
  have hU := (posDef_one_add_smul_adjMatrix_of_lt_inv_maxDegree
    (SimpleGraph.starGraph r) hΔ_pos hτ0 hτ').isUnit
  have heq := congrFun (eq_lvEquilibrium_of_mulVec_eq_one (SimpleGraph.starGraph r) hU hmul) v
  simpa [hv] using heq.symm

/-- Critical coupling of the star graph: on any finite vertex type `V` with `2 ≤ Fintype.card V`,
`criticalCoupling (SimpleGraph.starGraph r) = ((Fintype.card V : ℝ) - 1)⁻¹`. -/
theorem criticalCoupling_starGraph (r : V) (hcard : 2 ≤ Fintype.card V) :
    criticalCoupling (SimpleGraph.starGraph r) = ((Fintype.card V : ℝ) - 1)⁻¹ := by
  have : Nonempty V := ⟨r⟩
  have hΔ : (SimpleGraph.starGraph r).maxDegree = Fintype.card V - 1 := starGraph_maxDegree r
  have hge : ((Fintype.card V : ℝ) - 1)⁻¹ ≤ criticalCoupling (SimpleGraph.starGraph r) := by
    have h1 := criticalCoupling_ge_inv_maxDegree (SimpleGraph.starGraph r)
    rwa [hΔ, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h1
  let d : ℝ := (Fintype.card V : ℝ) - 1
  have hd_ge : (1 : ℝ) ≤ d := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hcard
    linarith
  have hd_pos : 0 < d := by linarith
  have hτ_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
  have hnot : ¬ IsCoexistenceCoupling (SimpleGraph.starGraph r) d⁻¹ := by
    rcases eq_or_lt_of_le hcard with h2 | h3
    · have hd1 : d = 1 := by
        have : (2 : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h2
        linarith
      rw [hd1, inv_one]
      have hE : (SimpleGraph.starGraph r).edgeFinset.Nonempty := by
        have hsum := (SimpleGraph.starGraph r).sum_degrees_eq_twice_card_edges
        have hr : (SimpleGraph.starGraph r).degree r = 1 := by
          rw [SimpleGraph.degree_starGraph_center, ← h2]
        have hle : (SimpleGraph.starGraph r).degree r ≤
            ∑ v : V, (SimpleGraph.starGraph r).degree v :=
          Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((SimpleGraph.starGraph r).degree x))
            (Finset.mem_univ r)
        exact Finset.card_pos.mp (by omega)
      have hmin := minEigenvalue_adjMatrix_le_neg_one hE
      have hneg_ge : (1 : ℝ) ≤
          -((SimpleGraph.starGraph r).isSymm_adjMatrix (α := ℝ)).minEigenvalue := by linarith
      have hinv_le :
          -((SimpleGraph.starGraph r).isSymm_adjMatrix (α := ℝ)).minEigenvalue⁻¹ ≤ 1 := by
        rw [← inv_neg]
        exact inv_le_one_of_one_le₀ hneg_ge
      intro hcoex
      have hlt := (posDef_one_add_smul_adjMatrix_iff_lt hE zero_le_one).mp hcoex.1
      linarith
    · have hpd := posDef_one_add_smul_starGraph r hτ_pos.le le_rfl h3
      have hmul : (1 + d⁻¹ • (SimpleGraph.starGraph r).adjMatrix ℝ) *ᵥ
          (fun v : V ↦ if v = r then 0 else 1) = (fun _ ↦ 1) := by
        rw [starGraph_mulVec_formula]
        ext v
        split_ifs
        · dsimp only [d]
          have hd' : (Fintype.card V : ℝ) - 1 ≠ 0 := hd_pos.ne'
          field_simp
          ring
        · simp
      have heq := congrFun (eq_lvEquilibrium_of_mulVec_eq_one
        (SimpleGraph.starGraph r) hpd.isUnit hmul) r
      simp only [↓reduceIte] at heq
      intro hcoex
      exact (hcoex.2 r).ne' heq.symm
  have hle : criticalCoupling (SimpleGraph.starGraph r) ≤ d⁻¹ :=
    csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hτ_pos, hnot⟩
  exact le_antisymm hle hge

/-- Extended real critical coupling of `SimpleGraph.starGraph r` when `2 ≤ Fintype.card V`. -/
theorem criticalCouplingENN_starGraph (r : V) (hcard : 2 ≤ Fintype.card V) :
    criticalCouplingENN (SimpleGraph.starGraph r) =
      ENNReal.ofReal (((Fintype.card V : ℝ) - 1)⁻¹) := by
  have hE : (SimpleGraph.starGraph r).edgeFinset.Nonempty := by
    have hsum := (SimpleGraph.starGraph r).sum_degrees_eq_twice_card_edges
    have hr : (SimpleGraph.starGraph r).degree r = Fintype.card V - 1 :=
      SimpleGraph.degree_starGraph_center
    have hle : (SimpleGraph.starGraph r).degree r ≤
        ∑ v : V, (SimpleGraph.starGraph r).degree v :=
      Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((SimpleGraph.starGraph r).degree x))
        (Finset.mem_univ r)
    exact Finset.card_pos.mp (by omega)
  rw [criticalCouplingENN_eq_ofReal_of_edges hE, criticalCoupling_starGraph r hcard]

omit [DecidableEq V] in
private lemma maxDegree_le_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ Fintype.card V - 1 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦
    Nat.le_pred_of_lt (G.degree_lt_card_verts v)

/-- Connected vertex-count lower bound on critical coupling: for every connected finite simple
graph `G` on `V` with `2 ≤ Fintype.card V`, `((Fintype.card V : ℝ) - 1)⁻¹ ≤ criticalCoupling G`. -/
theorem criticalCoupling_ge_inv_card_sub_one_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) - 1)⁻¹ ≤ criticalCoupling G := by
  have : Nonempty V := hG.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hΔ_pos : 0 < G.maxDegree := by
    obtain ⟨r⟩ := hG.nonempty
    obtain ⟨w, hwr⟩ := exists_ne r
    obtain ⟨p⟩ := hG r w
    rcases p with _ | ⟨hadj, _⟩
    · exact absurd rfl hwr.symm
    · have hpos : 0 < G.degree r := Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset r _).mpr hadj⟩
      exact lt_of_lt_of_le hpos (G.degree_le_maxDegree r)
  have hΔR_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hΔ_pos
  have hle : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have h1 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
    have h2 : (G.maxDegree : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h2
  exact (inv_anti₀ hΔR_pos hle).trans (criticalCoupling_ge_inv_maxDegree G)

private lemma minEigenvalue_top_eq_neg_one [Nonempty V] (hcard : 2 ≤ Fintype.card V) :
    ((⊤ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).minEigenvalue = -1 := by
  have hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty := by
    have hcardE : (⊤ : SimpleGraph V).edgeFinset.card =
        Fintype.card V * (Fintype.card V - 1) / 2 := by
      have hsum := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
      have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := fun v ↦
        ((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr fun _ h ↦ h
      simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
      omega
    have hpos : 0 < Fintype.card V * (Fintype.card V - 1) / 2 := by
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
      have hmul : 2 ≤ (m + 2) * (m + 1) := by nlinarith
      rw [hm]
      exact Nat.div_pos hmul (by decide)
    exact Finset.card_pos.mp (hcardE ▸ hpos)
  have hle : ((⊤ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).minEigenvalue ≤ -1 :=
    minEigenvalue_adjMatrix_le_neg_one hE
  have hge : -1 ≤ ((⊤ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).minEigenvalue := by
    refine ((⊤ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).le_minEigenvalue_of_forall_dotProduct_le
      fun x ↦ ?_
    have hquad : x ⬝ᵥ ((⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ x) =
        (∑ i : V, x i) ^ 2 - x ⬝ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj]
      have hsplit : ∀ i j : V,
          x i * ((if i ≠ j then (1 : ℝ) else 0) * x j) =
            x i * x j - (if i = j then x i * x j else 0) := fun i j ↦ by
        by_cases hij : i = j <;> simp [hij]
      have hrow : ∀ i : V, x i * (∑ j : V, (if i ≠ j then (1 : ℝ) else 0) * x j) =
          x i * (∑ j : V, x j) - (x i) ^ 2 := fun i ↦ by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hsplit i j, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_ite_eq Finset.univ i (fun j ↦ x i * x j)]
        simp only [Finset.mem_univ, ↓reduceIte, sq]
      rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp only [sq]
    rw [hquad]
    linarith [sq_nonneg (∑ i : V, x i)]
  exact le_antisymm hle hge

/-- Uniqueness of the star graph among connected graphs achieving the vertex-count lower bound:
for a connected graph `G` on `V` with `2 ≤ Fintype.card V`,
`criticalCoupling G = ((Fintype.card V : ℝ) - 1)⁻¹` if and only if `G = SimpleGraph.starGraph r`
for some center vertex `r : V`. -/
theorem criticalCoupling_eq_inv_card_sub_one_iff_starGraph (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    criticalCoupling G = ((Fintype.card V : ℝ) - 1)⁻¹ ↔ ∃ r : V, G = SimpleGraph.starGraph r := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hcard with h2 | h3
    · obtain ⟨r⟩ := hG.nonempty
      refine ⟨r, ?_⟩
      have hcard_erase : (Finset.univ.erase r).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, ← h2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_erase
      have hwr : w ≠ r := (Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)).1
      have hadj_rw : G.Adj r w := by
        obtain ⟨p⟩ := hG r w
        rcases p with _ | ⟨h, rest⟩
        · exact absurd rfl hwr.symm
        · rename_i mid
          have hmid : mid ∈ Finset.univ.erase r :=
            Finset.mem_erase.mpr ⟨h.symm.ne, Finset.mem_univ mid⟩
          rw [hw, Finset.mem_singleton] at hmid
          rwa [← hmid]
      ext u v
      have hu : u = r ∨ u = w := by
        by_cases hur : u = r
        · exact Or.inl hur
        · have hm : u ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hur, Finset.mem_univ u⟩
          rw [hw, Finset.mem_singleton] at hm
          exact Or.inr hm
      have hv : v = r ∨ v = w := by
        by_cases hvr : v = r
        · exact Or.inl hvr
        · have hm : v ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩
          rw [hw, Finset.mem_singleton] at hm
          exact Or.inr hm
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp [SimpleGraph.starGraph_adj, hadj_rw, hadj_rw.symm, hwr, hwr.symm]
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hE : G.edgeFinset.Nonempty := by
        obtain ⟨r⟩ := hG.nonempty
        obtain ⟨w, hwr⟩ := exists_ne r
        obtain ⟨p⟩ := hG r w
        rcases p with _ | ⟨h, _⟩
        · exact absurd rfl hwr.symm
        · exact ⟨s(r, _), G.mem_edgeFinset.mpr h⟩
      have hmin_gt : -((Fintype.card V : ℝ) - 1) <
          (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue := by
        by_cases htop : G = ⊤
        · have : Nonempty V := hG.nonempty
          have htop_min := minEigenvalue_top_eq_neg_one hcard
          have hmin_congr : (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue =
              ((⊤ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).minEigenvalue := by
            congr 1
            ext a b
            simp [SimpleGraph.adjMatrix_apply, htop]
          rw [hmin_congr, htop_min]
          have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr h3
          linarith
        · have hlt_top : G < (⊤ : SimpleGraph V) := lt_top_iff_ne_top.mpr htop
          have : Nonempty V := hG.nonempty
          have hρ_lt : G.adjSpectralRadius < (⊤ : SimpleGraph V).adjSpectralRadius :=
            (SimpleGraph.connected_top (V := V)).adjSpectralRadius_lt_of_lt_right hlt_top
          rw [SimpleGraph.adjSpectralRadius_top, SimpleGraph.adjSpectralRadius_def] at hρ_lt
          have hspec := (G.isSymm_adjMatrix (α := ℝ)).neg_realSpectralRadius_le_minEigenvalue
          linarith
      let τ : ℝ := ((Fintype.card V : ℝ) - 1)⁻¹
      have hτ_pos : 0 < τ := by
        have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr h3
        exact inv_pos.mpr (by linarith)
      have hτ_lt_min : τ < -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹ := by
        have hmin_neg : (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue < 0 := by
          linarith [minEigenvalue_adjMatrix_le_neg_one hE]
        have hpos1 : 0 < -(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue := neg_pos.mpr hmin_neg
        have hpos2 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr h3
          linarith
        rw [← inv_neg]
        exact inv_strictAnti₀ hpos1 (by linarith)
      have hcrit_lt : criticalCoupling G <
          -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹ := by
        rwa [heq]
      obtain ⟨hpd, hnn, r, hr0⟩ := exists_zero_of_criticalCoupling_lt hE hcrit_lt
      have hnn' : ∀ k : V, 0 ≤ lvEquilibrium G τ k := by
        simpa [τ, ← heq] using hnn
      have hr0' : lvEquilibrium G τ r = 0 := by
        simpa [τ, ← heq] using hr0
      have hU := (by simpa [τ, ← heq] using hpd : (1 + τ • G.adjMatrix ℝ).PosDef).isUnit
      have hle1 : ∀ k : V, lvEquilibrium G τ k ≤ 1 :=
        lvEquilibrium_le_one_of_nonneg G hU hτ_pos.le hnn'
      have hsum_r : ∑ j ∈ G.neighborFinset r, lvEquilibrium G τ j = (Fintype.card V : ℝ) - 1 := by
        have h1 := lvEquilibrium_eq_one_sub_sum_neighborFinset G hU r
        rw [hr0'] at h1
        have hτ_ne : τ ≠ 0 := hτ_pos.ne'
        have hinv_eq : τ⁻¹ = (Fintype.card V : ℝ) - 1 := inv_inv _
        calc (∑ j ∈ G.neighborFinset r, lvEquilibrium G τ j)
            = τ⁻¹ * (τ * ∑ j ∈ G.neighborFinset r, lvEquilibrium G τ j) := by
              rw [← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]
          _ = τ⁻¹ * 1 := by congr 1; linarith
          _ = (Fintype.card V : ℝ) - 1 := by rw [mul_one, hinv_eq]
      have hdeg_r : G.degree r = Fintype.card V - 1 := by
        have hle_deg : (Fintype.card V : ℝ) - 1 ≤ (G.degree r : ℝ) := by
          calc (Fintype.card V : ℝ) - 1
              = ∑ j ∈ G.neighborFinset r, lvEquilibrium G τ j := hsum_r.symm
            _ ≤ ∑ _j ∈ G.neighborFinset r, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hle1 j
            _ = (G.degree r : ℝ) := by simp
        have hdeg_nat : Fintype.card V - 1 ≤ G.degree r := by
          have : Nonempty V := hG.nonempty
          have h2 : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (G.degree r : ℝ) := by
            rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
          exact Nat.cast_le.mp h2
        exact le_antisymm (Nat.le_pred_of_lt (G.degree_lt_card_verts r)) hdeg_nat
      have huniv : G.IsUniversal r := by
        intro j hj
        by_contra hnot_adj
        have hsub : G.neighborFinset r ⊆ Finset.univ.erase r := fun w hw ↦
          Finset.mem_erase.mpr ⟨((G.mem_neighborFinset r w).mp hw).symm.ne, Finset.mem_univ w⟩
        have hnot_mem : j ∉ G.neighborFinset r := fun hm ↦
          hnot_adj ((G.mem_neighborFinset r j).mp hm)
        have hssub : G.neighborFinset r ⊂ Finset.univ.erase r :=
          Finset.ssubset_iff_of_subset hsub |>.mpr
            ⟨j, Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j⟩, hnot_mem⟩
        have hcard_lt := Finset.card_lt_card hssub
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_r,
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at hcard_lt
        omega
      have hj_eq_one : ∀ j : V, j ≠ r → lvEquilibrium G τ j = 1 := by
        intro j hj
        have hj_mem : j ∈ G.neighborFinset r := (G.mem_neighborFinset r j).mpr (huniv hj.symm)
        by_contra hne1
        have hj_lt : lvEquilibrium G τ j < 1 := lt_of_le_of_ne (hle1 j) hne1
        have hsum_lt : (∑ k ∈ G.neighborFinset r, lvEquilibrium G τ k) <
            ∑ _k ∈ G.neighborFinset r, (1 : ℝ) :=
          Finset.sum_lt_sum (fun k _ ↦ hle1 k) ⟨j, hj_mem, hj_lt⟩
        simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hdeg_r,
          nsmul_eq_mul, mul_one] at hsum_lt
        have : Nonempty V := hG.nonempty
        have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
          rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        rw [hcast] at hsum_lt
        linarith
      refine ⟨r, ?_⟩
      ext u v
      rw [SimpleGraph.starGraph_adj]
      constructor
      · intro huv
        refine ⟨huv.ne, ?_⟩
        by_contra! hboth
        have hu1 : lvEquilibrium G τ u = 1 := hj_eq_one u hboth.1
        have hv1 : lvEquilibrium G τ v = 1 := hj_eq_one v hboth.2
        have h1 := lvEquilibrium_eq_one_sub_sum_neighborFinset G hU u
        rw [hu1] at h1
        have hsum_pos : 0 < ∑ w ∈ G.neighborFinset u, lvEquilibrium G τ w := by
          refine Finset.sum_pos' (fun w _ ↦ hnn' w) ⟨v, (G.mem_neighborFinset u v).mpr huv, ?_⟩
          rw [hv1]
          exact zero_lt_one
        nlinarith
      · rintro ⟨huv, rfl | rfl⟩
        · exact huniv huv
        · exact (huniv huv.symm).symm
  · rintro ⟨r, rfl⟩
    exact (criticalCoupling_congr (SimpleGraph.starGraph r) _ _).trans
      (criticalCoupling_starGraph r hcard)

/-- Sufficient condition for equality in the maximum-degree lower bound: if `G` has
`0 < G.maxDegree` and admits a connected component isomorphic to
`SimpleGraph.starGraph (0 : Fin (G.maxDegree + 1))`, then
`criticalCoupling G = (G.maxDegree : ℝ)⁻¹`. -/
theorem criticalCoupling_eq_inv_maxDegree_of_starGraph_component (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 0 < G.maxDegree)
    (hc : ∃ c : G.ConnectedComponent,
      Nonempty (G.induce c.supp ≃g SimpleGraph.starGraph (0 : Fin (G.maxDegree + 1)))) :
    criticalCoupling G = (G.maxDegree : ℝ)⁻¹ := by
  obtain ⟨c, ⟨iso⟩⟩ := hc
  have hEc : (G.induce c.supp).edgeFinset.Nonempty := by
    have hdeg0 : (G.induce c.supp).degree (iso.symm 0) = G.maxDegree := by
      rw [iso.symm.degree_eq 0, SimpleGraph.degree_starGraph_center, Fintype.card_fin]
      omega
    have hsum := (G.induce c.supp).sum_degrees_eq_twice_card_edges
    have hle : (G.induce c.supp).degree (iso.symm 0) ≤
        ∑ v : c.supp, (G.induce c.supp).degree v :=
      Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((G.induce c.supp).degree x)) (Finset.mem_univ _)
    exact Finset.card_pos.mp (by omega)
  have hle_c := criticalCoupling_le_induce_component c hEc
  have heq_c : criticalCoupling (G.induce c.supp) = (G.maxDegree : ℝ)⁻¹ := by
    rw [iso_criticalCoupling_eq iso, criticalCoupling_starGraph 0 (by simp; omega),
      Fintype.card_fin]
    simp
  exact le_antisymm (hle_c.trans_eq heq_c) (criticalCoupling_ge_inv_maxDegree G)

end StarGraphs

/-! ### 3. Remark 1: The Double Star on 7 Vertices -/

section DoubleStar

/-- Adjacency relation of the 7-vertex double star graph. -/
@[reducible]
def doubleStarAdj (u v : Fin 7) : Prop :=
  (u = 0 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
  ((u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 0) ∨
  (u = 1 ∧ (v = 2 ∨ v = 5 ∨ v = 6)) ∨
  ((u = 2 ∨ u = 5 ∨ u = 6) ∧ v = 1)

/-- The double star graph on `Fin 7`, in which hubs `0` and `1` share common neighbor `2`, hub `0`
has private leaves `3` and `4`, and hub `1` has private leaves `5` and `6`. -/
def doubleStarGraph : SimpleGraph (Fin 7) where
  Adj := doubleStarAdj
  symm := ⟨fun {u v} h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩
    · exact Or.inr (Or.inl ⟨h, rfl⟩)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  loopless := ⟨fun {u} h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩ <;>
      rcases h with h | h | h <;> cases h⟩

instance : DecidableRel doubleStarGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (doubleStarAdj u v))

/-- Definitional expansion of `doubleStarGraph`. -/
theorem doubleStarGraph_def :
    doubleStarGraph =
      { Adj := doubleStarAdj
        symm := doubleStarGraph.symm
        loopless := doubleStarGraph.loopless } :=
  rfl

/-- Adjacency characterization for `doubleStarGraph`. -/
@[simp, grind =]
theorem doubleStarGraph_adj (u v : Fin 7) :
    doubleStarGraph.Adj u v ↔
      (u = 0 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
      ((u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 0) ∨
      (u = 1 ∧ (v = 2 ∨ v = 5 ∨ v = 6)) ∨
      ((u = 2 ∨ u = 5 ∨ u = 6) ∧ v = 1) :=
  Iff.rfl

private lemma doubleStarGraph_reachable_zero (u : Fin 7) : doubleStarGraph.Reachable u 0 := by
  fin_cases u
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Walk.reachable
      (SimpleGraph.Walk.cons (by decide : doubleStarGraph.Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : doubleStarGraph.Adj 2 0) SimpleGraph.Walk.nil))
  · exact SimpleGraph.Adj.reachable (by decide : doubleStarGraph.Adj 2 0)
  · exact SimpleGraph.Adj.reachable (by decide : doubleStarGraph.Adj 3 0)
  · exact SimpleGraph.Adj.reachable (by decide : doubleStarGraph.Adj 4 0)
  · exact SimpleGraph.Walk.reachable
      (SimpleGraph.Walk.cons (by decide : doubleStarGraph.Adj 5 1)
        (SimpleGraph.Walk.cons (by decide : doubleStarGraph.Adj 1 2)
          (SimpleGraph.Walk.cons (by decide : doubleStarGraph.Adj 2 0) SimpleGraph.Walk.nil)))
  · exact SimpleGraph.Walk.reachable
      (SimpleGraph.Walk.cons (by decide : doubleStarGraph.Adj 6 1)
        (SimpleGraph.Walk.cons (by decide : doubleStarGraph.Adj 1 2)
          (SimpleGraph.Walk.cons (by decide : doubleStarGraph.Adj 2 0) SimpleGraph.Walk.nil)))

/-- `doubleStarGraph` is connected. -/
theorem connected_doubleStarGraph : doubleStarGraph.Connected :=
  ⟨fun u v ↦ (doubleStarGraph_reachable_zero u).trans (doubleStarGraph_reachable_zero v).symm⟩

private lemma doubleStarGraph_neighborFinset_zero :
    doubleStarGraph.neighborFinset 0 = ({2, 3, 4} : Finset (Fin 7)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, doubleStarGraph_adj]

private lemma doubleStarGraph_neighborFinset_one :
    doubleStarGraph.neighborFinset 1 = ({2, 5, 6} : Finset (Fin 7)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, doubleStarGraph_adj]

private lemma doubleStarGraph_neighborFinset_two :
    doubleStarGraph.neighborFinset 2 = ({0, 1} : Finset (Fin 7)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, doubleStarGraph_adj]

private lemma doubleStarGraph_neighborFinset_leaf0 {u : Fin 7} (hu : u = 3 ∨ u = 4) :
    doubleStarGraph.neighborFinset u = ({0} : Finset (Fin 7)) := by
  ext v
  rcases hu with rfl | rfl <;>
    · fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, doubleStarGraph_adj]

private lemma doubleStarGraph_neighborFinset_leaf1 {u : Fin 7} (hu : u = 5 ∨ u = 6) :
    doubleStarGraph.neighborFinset u = ({1} : Finset (Fin 7)) := by
  ext v
  rcases hu with rfl | rfl <;>
    · fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, doubleStarGraph_adj]

/-- The maximum degree of `doubleStarGraph` is `3`. -/
theorem maxDegree_doubleStarGraph : doubleStarGraph.maxDegree = 3 := by
  have hdeg0 : doubleStarGraph.degree 0 = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, doubleStarGraph_neighborFinset_zero]
    decide
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_) ?_
  · fin_cases u <;> dsimp
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, doubleStarGraph_neighborFinset_zero]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, doubleStarGraph_neighborFinset_one]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, doubleStarGraph_neighborFinset_two]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree,
        doubleStarGraph_neighborFinset_leaf0 (Or.inl rfl)]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree,
        doubleStarGraph_neighborFinset_leaf0 (Or.inr rfl)]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree,
        doubleStarGraph_neighborFinset_leaf1 (Or.inl rfl)]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree,
        doubleStarGraph_neighborFinset_leaf1 (Or.inr rfl)]
      decide
  · simpa [hdeg0] using doubleStarGraph.degree_le_maxDegree 0

private lemma doubleStarGraph_mulVec_eq_one {τ : ℝ} (hden : 1 - 4 * τ ^ 2 ≠ 0) :
    let x : Fin 7 → ℝ := ![
      (1 - 3 * τ) / (1 - 4 * τ ^ 2),
      (1 - 3 * τ) / (1 - 4 * τ ^ 2),
      (1 - 2 * τ + 2 * τ ^ 2) / (1 - 4 * τ ^ 2),
      (1 - τ - τ ^ 2) / (1 - 4 * τ ^ 2),
      (1 - τ - τ ^ 2) / (1 - 4 * τ ^ 2),
      (1 - τ - τ ^ 2) / (1 - 4 * τ ^ 2),
      (1 - τ - τ ^ 2) / (1 - 4 * τ ^ 2)]
    (1 + τ • doubleStarGraph.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1) := by
  intro x
  have hden' : 1 - τ ^ 2 * 4 ≠ 0 := fun h ↦ hden (by linear_combination h)
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  fin_cases i <;>
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_seven, SimpleGraph.adjMatrix_apply, doubleStarGraph_adj, x]
      norm_num
      field_simp
      ring

private lemma lvEquilibrium_doubleStarGraph_eq {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1 / 3) :
    lvEquilibrium doubleStarGraph τ = ![
      (1 - 3 * τ) / (1 - 4 * τ ^ 2),
      (1 - 3 * τ) / (1 - 4 * τ ^ 2),
      (1 - 2 * τ + 2 * τ ^ 2) / (1 - 4 * τ ^ 2),
      (1 - τ - τ ^ 2) / (1 - 4 * τ ^ 2),
      (1 - τ - τ ^ 2) / (1 - 4 * τ ^ 2),
      (1 - τ - τ ^ 2) / (1 - 4 * τ ^ 2),
      (1 - τ - τ ^ 2) / (1 - 4 * τ ^ 2)] := by
  have hden : 1 - 4 * τ ^ 2 ≠ 0 := by nlinarith
  have hτ' : τ < (doubleStarGraph.maxDegree : ℝ)⁻¹ := by
    rw [maxDegree_doubleStarGraph]
    norm_num
    exact hτ
  have hU := (posDef_one_add_smul_adjMatrix_of_lt_inv_maxDegree
    doubleStarGraph (by rw [maxDegree_doubleStarGraph]; decide) hτ0 hτ').isUnit
  exact (eq_lvEquilibrium_of_mulVec_eq_one doubleStarGraph hU
    (doubleStarGraph_mulVec_eq_one hden)).symm

/-- Exact hub abundance `(1 - 3τ) / (1 - 4τ^2)` on `doubleStarGraph` for `0 ≤ τ < 1 / 3`. -/
theorem lvEquilibrium_doubleStarGraph_hub {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1 / 3)
    {u : Fin 7} (hu : u = 0 ∨ u = 1) :
    lvEquilibrium doubleStarGraph τ u = (1 - 3 * τ) / (1 - 4 * τ ^ 2) := by
  rw [lvEquilibrium_doubleStarGraph_eq hτ0 hτ]
  rcases hu with rfl | rfl <;> rfl

/-- Exact shared-neighbor abundance `(1 - 2τ + 2τ^2) / (1 - 4τ^2)` on `doubleStarGraph` for
`0 ≤ τ < 1 / 3`. -/
theorem lvEquilibrium_doubleStarGraph_shared {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1 / 3) :
    lvEquilibrium doubleStarGraph τ 2 = (1 - 2 * τ + 2 * τ ^ 2) / (1 - 4 * τ ^ 2) := by
  rw [lvEquilibrium_doubleStarGraph_eq hτ0 hτ]
  rfl

/-- Exact private-leaf abundance `(1 - τ - τ^2) / (1 - 4τ^2)` on `doubleStarGraph` for
`0 ≤ τ < 1 / 3`. -/
theorem lvEquilibrium_doubleStarGraph_leaf {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1 / 3)
    {u : Fin 7} (hu : u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) :
    lvEquilibrium doubleStarGraph τ u = (1 - τ - τ ^ 2) / (1 - 4 * τ ^ 2) := by
  rw [lvEquilibrium_doubleStarGraph_eq hτ0 hτ]
  rcases hu with rfl | rfl | rfl | rfl <;> rfl

/-- The double star graph on 7 vertices attains `criticalCoupling doubleStarGraph = 1 / 3`, matching
the reciprocal of its maximum degree `3`. -/
theorem criticalCoupling_doubleStarGraph :
    criticalCoupling doubleStarGraph = 1 / 3 := by
  have hge : 1 / 3 ≤ criticalCoupling doubleStarGraph := by
    have h1 := criticalCoupling_ge_inv_maxDegree doubleStarGraph
    rw [maxDegree_doubleStarGraph] at h1
    norm_num at h1
    exact h1
  have hnot : ¬ IsCoexistenceCoupling doubleStarGraph (1 / 3) := by
    intro hcoex
    have hden : 1 - 4 * ((1 : ℝ) / 3) ^ 2 ≠ 0 := by norm_num
    have heq := congrFun (eq_lvEquilibrium_of_mulVec_eq_one doubleStarGraph hcoex.1.isUnit
      (doubleStarGraph_mulVec_eq_one hden)) 0
    have h0 : lvEquilibrium doubleStarGraph (1 / 3) 0 = 0 := by
      rw [← heq]
      norm_num
    exact (hcoex.2 0).ne' h0
  have hle : criticalCoupling doubleStarGraph ≤ 1 / 3 :=
    csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨by norm_num, hnot⟩
  exact le_antisymm hle hge

/-- Counterexample showing that attaining critical coupling `(doubleStarGraph.maxDegree : ℝ)⁻¹`
does not imply having a connected component isomorphic to `SimpleGraph.starGraph r` on `Fin 4`.
-/
theorem not_exists_component_iso_starGraph_doubleStarGraph :
    ¬ ∃ (c : doubleStarGraph.ConnectedComponent) (r : Fin 4),
      Nonempty (doubleStarGraph.induce c.supp ≃g SimpleGraph.starGraph r) := by
  rintro ⟨c, r, ⟨iso⟩⟩
  have hcard : Fintype.card c.supp = 4 := by
    simpa using Fintype.card_congr iso.toEquiv
  obtain ⟨u, hu⟩ := c.nonempty_supp
  have hfull : ∀ v : Fin 7, v ∈ c.supp := fun v ↦ by
    have hmk : doubleStarGraph.connectedComponentMk v =
        doubleStarGraph.connectedComponentMk u :=
      SimpleGraph.ConnectedComponent.eq.mpr (connected_doubleStarGraph v u)
    exact hmk.trans hu
  have hcard7 : Fintype.card c.supp = 7 := by
    rw [Fintype.card_of_subtype Finset.univ fun v ↦ by simp [hfull v],
      Finset.card_univ, Fintype.card_fin]
  omega

end DoubleStar

/-! ### 4. Universal Upper Bound and Complete-Graph Characterization (Lemma 3 & Theorem 1) -/

section UpperBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a nonempty finite vertex type with `2 ≤ Fintype.card V`, the minimum adjacency eigenvalue
of the complete graph `⊤` is `-1`. -/
theorem minEigenvalue_top [Nonempty V] (hcard : 2 ≤ Fintype.card V) :
    ((⊤ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).minEigenvalue = -1 :=
  minEigenvalue_top_eq_neg_one hcard

/-- Critical coupling of the complete graph: for `2 ≤ Fintype.card V`,
`criticalCoupling (⊤ : SimpleGraph V) = 1`. -/
theorem criticalCoupling_top (hcard : 2 ≤ Fintype.card V) :
    criticalCoupling (⊤ : SimpleGraph V) = 1 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmin : ((⊤ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).minEigenvalue = -1 :=
    minEigenvalue_top hcard
  have hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty := by
    obtain ⟨u⟩ := hne
    obtain ⟨v, huv⟩ := exists_ne u
    exact ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeFinset.mpr huv.symm⟩
  have hle : criticalCoupling (⊤ : SimpleGraph V) ≤ 1 := by
    have h1 := criticalCoupling_le_neg_inv_minEigenvalue hE
    rw [hmin] at h1
    norm_num at h1
    exact h1
  have hcoex : ∀ τ : ℝ, 0 ≤ τ → τ < 1 → IsCoexistenceCoupling (⊤ : SimpleGraph V) τ := by
    intro τ hτ0 hτ1
    have hpd : (1 + τ • (⊤ : SimpleGraph V).adjMatrix ℝ).PosDef := by
      rw [posDef_one_add_smul_adjMatrix_iff _ hτ0, hmin]
      linarith
    refine ⟨hpd, fun i ↦ ?_⟩
    let c : ℝ := (1 + τ * ((Fintype.card V : ℝ) - 1))⁻¹
    have hcard_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hcard
      linarith
    have hc_pos : 0 < c := by positivity
    have hmul : (1 + τ • (⊤ : SimpleGraph V).adjMatrix ℝ) *ᵥ (fun _ ↦ c) = (fun _ ↦ 1) := by
      ext v
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, adjMatrix_mulVec_eq_sum_neighborFinset]
      have hsum : (∑ _j ∈ (⊤ : SimpleGraph V).neighborFinset v, c) =
          ((Fintype.card V : ℝ) - 1) * c := by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
          ((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr fun _ h ↦ h,
          nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      rw [hsum]
      have hne0 : 1 + τ * ((Fintype.card V : ℝ) - 1) ≠ 0 := by positivity
      calc c + τ * (((Fintype.card V : ℝ) - 1) * c)
          = (1 + τ * ((Fintype.card V : ℝ) - 1)) * c := by ring
        _ = 1 := mul_inv_cancel₀ hne0
    have heq := congrFun (eq_lvEquilibrium_of_mulVec_eq_one (⊤ : SimpleGraph V) hpd.isUnit hmul) i
    rwa [← heq]
  have hge : 1 ≤ criticalCoupling (⊤ : SimpleGraph V) := by
    rw [criticalCoupling_def]
    have hnot1 : ¬ IsCoexistenceCoupling (⊤ : SimpleGraph V) 1 := fun hc ↦ by
      have hlt := (posDef_one_add_smul_adjMatrix_iff_lt hE zero_le_one).mp hc.1
      rw [hmin] at hlt
      norm_num at hlt
    refine le_csInf ⟨1, zero_lt_one, hnot1⟩ fun τ ⟨hτ0, hnot⟩ ↦ ?_
    exact not_lt.mp fun hlt ↦ hnot (hcoex τ hτ0.le hlt)
  exact le_antisymm hle hge

/-- Extended real critical coupling of `⊤ : SimpleGraph V` when `2 ≤ Fintype.card V`. -/
theorem criticalCouplingENN_top (hcard : 2 ≤ Fintype.card V) :
    criticalCouplingENN (⊤ : SimpleGraph V) = 1 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty := by
    obtain ⟨u⟩ := hne
    obtain ⟨v, huv⟩ := exists_ne u
    exact ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeFinset.mpr huv.symm⟩
  rw [criticalCouplingENN_eq_ofReal_of_edges hE, criticalCoupling_top hcard, ENNReal.ofReal_one]

omit [Fintype V] [DecidableEq V] in
private lemma exists_induced_p3_of_walk_aux {G : SimpleGraph V} :
    ∀ (n : ℕ) {a b : V} (w : G.Walk a b), w.length ≤ n → a ≠ b → ¬ G.Adj a b →
      ∃ u v w' : V, u ≠ w' ∧ G.Adj u v ∧ G.Adj v w' ∧ ¬ G.Adj u w'
  | n, a, _, w, hlen, hab, hna => by
    rcases w with _ | ⟨hadj, rest⟩
    · exact absurd rfl hab
    · rcases rest with _ | ⟨hbc, rest'⟩
      · exact absurd hadj hna
      · rename_i v c
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
          ⟨n - 1, by simp only [SimpleGraph.Walk.length_cons] at hlen; omega⟩
        by_cases hac : a = c
        · subst hac
          exact exists_induced_p3_of_walk_aux k rest'
            (by simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega) hab hna
        · by_cases hadj_ac : G.Adj a c
          · exact exists_induced_p3_of_walk_aux k (SimpleGraph.Walk.cons hadj_ac rest')
              (by simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega) hab hna
          · exact ⟨a, v, c, hac, hadj, hbc, hadj_ac⟩

omit [Fintype V] [DecidableEq V] in
private lemma exists_induced_p3_of_walk {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (hab : a ≠ b) (hna : ¬ G.Adj a b) :
    ∃ u v w' : V, u ≠ w' ∧ G.Adj u v ∧ G.Adj v w' ∧ ¬ G.Adj u w' :=
  exists_induced_p3_of_walk_aux w.length w le_rfl hab hna

omit [DecidableEq V] in
private lemma minEigenvalue_lt_neg_one_of_connected_ne_top {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hne : G ≠ ⊤) :
    (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue < -1 := by
  classical
  have hex : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! hall
    apply hne
    ext a b
    exact ⟨fun hab ↦ hab.ne, fun hab ↦ hall a b hab⟩
  obtain ⟨a, b, hab, hna⟩ := hex
  obtain ⟨w⟩ := hG a b
  obtain ⟨u, v, w', huw, huv, hvw, hnuw⟩ := exists_induced_p3_of_walk w hab hna
  have hnwu : ¬ G.Adj w' u := fun h ↦ absurd h.symm hnuw
  have hne_uv : u ≠ v := huv.ne
  have hne_vw : v ≠ w' := hvw.ne
  let z : V → ℝ := fun x ↦
    (if x = u then 1 else 0) - Real.sqrt 2 * (if x = v then 1 else 0) + (if x = w' then 1 else 0)
  have hz_u : z u = 1 := by
    dsimp only [z]
    split_ifs <;> simp_all
  have hz_v : z v = -Real.sqrt 2 := by
    dsimp only [z]
    split_ifs <;> simp_all
  have hz_w : z w' = 1 := by
    dsimp only [z]
    split_ifs <;> simp_all
  have hz_other : ∀ x : V, x ≠ u → x ≠ v → x ≠ w' → z x = 0 := fun x hx1 hx2 hx3 ↦ by
    dsimp only [z]
    split_ifs <;> simp_all
  have hsum3 : ∀ f : V → ℝ, (∀ x : V, x ≠ u → x ≠ v → x ≠ w' → f x = 0) →
      (∑ x : V, f x) = f u + (f v + f w') := by
    intro f hf
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)]
    congr 1
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne_uv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase u) f hv_mem]
    congr 1
    have hw_mem : w' ∈ (Finset.univ.erase u).erase v :=
      Finset.mem_erase.mpr ⟨hne_vw.symm, Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w'⟩⟩
    rw [Finset.sum_eq_single w']
    · intro x hx hxw
      exact hf x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        (Finset.mem_erase.mp hx).1 hxw
    · exact fun h ↦ absurd hw_mem h
  have hzz : z ⬝ᵥ z = 4 := by
    simp only [dotProduct]
    rw [hsum3 _ fun x hx1 hx2 hx3 ↦ by simp [hz_other x hx1 hx2 hx3], hz_u, hz_v, hz_w]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hAz_u : (G.adjMatrix ℝ *ᵥ z) u = -Real.sqrt 2 := by
    rw [Matrix.mulVec, dotProduct,
      hsum3 _ fun x hx1 hx2 hx3 ↦ by rw [hz_other x hx1 hx2 hx3, mul_zero]]
    simp [SimpleGraph.adjMatrix_apply, huv, hnuw, hz_v]
  have hAz_v : (G.adjMatrix ℝ *ᵥ z) v = 2 := by
    rw [Matrix.mulVec, dotProduct,
      hsum3 _ fun x hx1 hx2 hx3 ↦ by rw [hz_other x hx1 hx2 hx3, mul_zero]]
    simp [SimpleGraph.adjMatrix_apply, huv.symm, hvw, hz_u, hz_w]
    norm_num
  have hAz_w : (G.adjMatrix ℝ *ᵥ z) w' = -Real.sqrt 2 := by
    rw [Matrix.mulVec, dotProduct,
      hsum3 _ fun x hx1 hx2 hx3 ↦ by rw [hz_other x hx1 hx2 hx3, mul_zero]]
    simp [SimpleGraph.adjMatrix_apply, hnwu, hvw.symm, hz_v]
  have hzAz : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = -4 * Real.sqrt 2 := by
    simp only [dotProduct]
    rw [hsum3 _ fun x hx1 hx2 hx3 ↦ by rw [hz_other x hx1 hx2 hx3, zero_mul],
      hz_u, hz_v, hz_w, hAz_u, hAz_v, hAz_w]
    ring
  have hray := (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_mul_dotProduct_le z
  rw [hzz, hzAz] at hray
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

/-- Connected equality characterization for the universal upper bound: for any connected finite
simple graph `G` on `V` with `G.edgeFinset.Nonempty`, `criticalCoupling G = 1` if and only if
`G = ⊤`. -/
theorem criticalCoupling_eq_one_iff_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hE : G.edgeFinset.Nonempty) :
    criticalCoupling G = 1 ↔ G = ⊤ := by
  have hcard : 2 ≤ Fintype.card V := by
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have h2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
      simpa [h2] using Finset.card_le_card hsub
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne
    have hmin := minEigenvalue_lt_neg_one_of_connected_ne_top hG hne
    have hle := criticalCoupling_le_neg_inv_minEigenvalue hE
    have hneg_pos : (1 : ℝ) < -(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue := by linarith
    have hinv_lt : -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹ < 1 := by
      rw [← inv_neg]
      exact inv_lt_one_of_one_lt₀ hneg_pos
    linarith
  · rintro rfl
    exact (criticalCoupling_congr (⊤ : SimpleGraph V) _ _).trans (criticalCoupling_top hcard)

omit [DecidableEq V] in
private lemma exists_component_edgeFinset_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    ∃ c : G.ConnectedComponent, (G.induce c.supp).edgeFinset.Nonempty := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    let c := G.connectedComponentMk u
    have hu : u ∈ c.supp := rfl
    have hv : v ∈ c.supp :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv).symm
    refine ⟨c, s(⟨u, hu⟩, ⟨v, hv⟩), ?_⟩
    simp [huv]

/-- Universal upper bound on critical coupling: for every finite simple graph `G` with at least one
edge, `criticalCoupling G ≤ 1`. -/
theorem criticalCoupling_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    criticalCoupling G ≤ 1 := by
  obtain ⟨c, hEc⟩ := exists_component_edgeFinset_nonempty hE
  have hle_c := criticalCoupling_le_induce_component c hEc
  have hle_1 : criticalCoupling (G.induce c.supp) ≤ 1 := by
    have hmin := minEigenvalue_adjMatrix_le_neg_one hEc
    have h1 := criticalCoupling_le_neg_inv_minEigenvalue hEc
    have hneg_ge : (1 : ℝ) ≤ -((G.induce c.supp).isSymm_adjMatrix (α := ℝ)).minEigenvalue := by
      linarith
    have hinv_le : -((G.induce c.supp).isSymm_adjMatrix (α := ℝ)).minEigenvalue⁻¹ ≤ 1 := by
      rw [← inv_neg]
      exact inv_le_one_of_one_le₀ hneg_ge
    exact h1.trans hinv_le
  exact hle_c.trans hle_1

/-- Sharp general equality characterization for the universal upper bound: for any finite simple
graph `G` with `G.edgeFinset.Nonempty`, `criticalCoupling G = 1` if and only if every connected
component `G.induce c.supp` is a complete graph (including singleton components on one vertex). -/
theorem criticalCoupling_eq_one_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    criticalCoupling G = 1 ↔ ∀ c : G.ConnectedComponent, G.induce c.supp = ⊤ := by
  refine ⟨fun heq c ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hEc : (G.induce c.supp).edgeFinset.Nonempty
    · have hle_c := criticalCoupling_le_induce_component c hEc
      have hle_1 := criticalCoupling_le_one hEc
      have heq_c : criticalCoupling (G.induce c.supp) = 1 := le_antisymm hle_1 (heq ▸ hle_c)
      exact (criticalCoupling_eq_one_iff_of_connected
        c.maximal_connected_induce_supp.1 hEc).mp heq_c
    · rw [Finset.not_nonempty_iff_eq_empty] at hEc
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
      refine ⟨fun huv ↦ huv.ne, fun huv ↦ ?_⟩
      exfalso
      obtain ⟨p⟩ := c.maximal_connected_induce_supp.1 ⟨u, hu⟩ ⟨v, hv⟩
      rcases p with _ | ⟨hadj, _⟩
      · exact huv rfl
      · have hm : s((⟨u, hu⟩ : c.supp), _) ∈ (G.induce c.supp).edgeFinset :=
          (G.induce c.supp).mem_edgeFinset.mpr hadj
        rw [hEc] at hm
        exact Finset.notMem_empty _ hm
  · have hcoex : ∀ τ : ℝ, 0 ≤ τ → τ < 1 → IsCoexistenceCoupling G τ := by
      intro τ hτ0 hτ1
      rw [isCoexistenceCoupling_iff_forall_connectedComponent]
      intro c
      have htop : G.induce c.supp = ⊤ := hall c
      let iso : G.induce c.supp ≃g (⊤ : SimpleGraph c.supp) :=
        ⟨Equiv.refl _, fun {a b} ↦ by simp [htop]⟩
      by_cases hcard : 2 ≤ Fintype.card c.supp
      · have hcrit : criticalCoupling (G.induce c.supp) = 1 :=
          (iso_criticalCoupling_eq iso).trans (criticalCoupling_top hcard)
        have hEc : (G.induce c.supp).edgeFinset.Nonempty := by
          have hsum := (G.induce c.supp).sum_degrees_eq_twice_card_edges
          obtain ⟨u, hu⟩ := c.nonempty_supp
          have hdeg : (G.induce c.supp).degree ⟨u, hu⟩ = Fintype.card c.supp - 1 := by
            rw [← iso.degree_eq ⟨u, hu⟩]
            exact ((⊤ : SimpleGraph c.supp).degree_eq_card_sub_one _).mpr fun _ h ↦ h
          have hle : (G.induce c.supp).degree ⟨u, hu⟩ ≤
              ∑ w : c.supp, (G.induce c.supp).degree w :=
            Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((G.induce c.supp).degree x))
              (Finset.mem_univ _)
          exact Finset.card_pos.mp (by omega)
        exact isCoexistenceCoupling_of_lt hEc hτ0 (hcrit ▸ hτ1)
      · have hsub : Subsingleton c.supp := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hE_empty : (G.induce c.supp).edgeFinset = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with
          | _ a b => exact ((G.induce c.supp).ne_of_adj
              ((G.induce c.supp).mem_edgeFinset.mp he)) (Subsingleton.elim a b)
        exact isCoexistenceCoupling_of_edgeFinset_eq_empty hE_empty τ
    have hnot1 : ¬ IsCoexistenceCoupling G 1 := fun hc ↦ by
      have hlt := (posDef_one_add_smul_adjMatrix_iff_lt hE zero_le_one).mp hc.1
      have hmin := minEigenvalue_adjMatrix_le_neg_one hE
      have hneg_ge : (1 : ℝ) ≤ -(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue := by linarith
      have hinv_le : -(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue⁻¹ ≤ 1 := by
        rw [← inv_neg]
        exact inv_le_one_of_one_le₀ hneg_ge
      linarith
    have hge : 1 ≤ criticalCoupling G := by
      rw [criticalCoupling_def]
      refine le_csInf ⟨1, zero_lt_one, hnot1⟩ fun τ ⟨hτ0, hnot⟩ ↦ ?_
      exact not_lt.mp fun hlt ↦ hnot (hcoex τ hτ0.le hlt)
    exact le_antisymm (criticalCoupling_le_one hE) hge

/-- Extended real upper bound: `criticalCouplingENN G ≤ 1` for every finite simple graph `G` with
`G.edgeFinset.Nonempty`. -/
theorem criticalCouplingENN_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    criticalCouplingENN G ≤ 1 := by
  rw [criticalCouplingENN_eq_ofReal_of_edges hE, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (criticalCoupling_le_one hE)

/-- Extended real sharp equality characterization (no `edgeFinset.Nonempty` hypothesis needed):
`criticalCouplingENN G = 1` iff `G.edgeFinset.Nonempty` and every connected component of `G` is
a complete graph. -/
theorem criticalCouplingENN_eq_one_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    criticalCouplingENN G = 1 ↔
      G.edgeFinset.Nonempty ∧ ∀ c : G.ConnectedComponent, G.induce c.supp = ⊤ := by
  by_cases hE : G.edgeFinset.Nonempty
  · rw [criticalCouplingENN_eq_ofReal_of_edges hE, ← ENNReal.ofReal_one,
      ENNReal.ofReal_eq_ofReal_iff (criticalCoupling_nonneg G) zero_le_one,
      criticalCoupling_eq_one_iff hE]
    simp [hE]
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hcoex : ∀ τ : ℝ, IsCoexistenceCoupling G τ :=
      isCoexistenceCoupling_of_edgeFinset_eq_empty hE
    have hS : {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun τ ⟨_, hnot⟩ ↦ hnot (hcoex τ)
    have htop_eq : criticalCouplingENN G = ⊤ := by
      rw [criticalCouplingENN_def, hS, Set.image_empty, sInf_empty]
    simp [htop_eq, hE]

/-- Universal bounds and extremal characterizations for fixed vertex count: for every connected
graph `G` on `V` with `G.edgeFinset.Nonempty`,
`criticalCoupling G ∈ [((Fintype.card V : ℝ) - 1)⁻¹, 1]`, with lower equality iff
`∃ r : V, G = SimpleGraph.starGraph r` and upper equality iff `G = ⊤`. -/
theorem theorem1_connected_bounds_and_extremals {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hE : G.edgeFinset.Nonempty) :
    (criticalCoupling G ∈ Set.Icc (((Fintype.card V : ℝ) - 1)⁻¹) 1) ∧
      (criticalCoupling G = ((Fintype.card V : ℝ) - 1)⁻¹ ↔
        ∃ r : V, G = SimpleGraph.starGraph r) ∧
      (criticalCoupling G = 1 ↔ G = ⊤) := by
  have hcard : 2 ≤ Fintype.card V := by
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      have h2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
      simpa [h2] using Finset.card_le_card (Finset.subset_univ ({u, v} : Finset V))
  exact ⟨⟨criticalCoupling_ge_inv_card_sub_one_of_connected G hG hcard, criticalCoupling_le_one hE⟩,
    criticalCoupling_eq_inv_card_sub_one_iff_starGraph G hG hcard,
    criticalCoupling_eq_one_iff_of_connected hG hE⟩

/-- Universal bounds and extremal characterizations for fixed maximum degree: for every finite
simple graph `G` with `0 < G.maxDegree`, `criticalCoupling G ∈ [(G.maxDegree : ℝ)⁻¹, 1]`, with lower
equality whenever `G` has a connected component isomorphic to
`SimpleGraph.starGraph (0 : Fin (G.maxDegree + 1))`, and upper equality iff every connected
component of `G` is a complete graph. -/
theorem theorem1_maxDegree_bounds_and_extremals (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 0 < G.maxDegree) :
    (criticalCoupling G ∈ Set.Icc ((G.maxDegree : ℝ)⁻¹) 1) ∧
      ((∃ c : G.ConnectedComponent,
          Nonempty (G.induce c.supp ≃g SimpleGraph.starGraph (0 : Fin (G.maxDegree + 1)))) →
        criticalCoupling G = (G.maxDegree : ℝ)⁻¹) ∧
      (criticalCoupling G = 1 ↔ ∀ c : G.ConnectedComponent, G.induce c.supp = ⊤) := by
  have hE : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_maxDegree_pos hΔ
  exact ⟨⟨criticalCoupling_ge_inv_maxDegree G, criticalCoupling_le_one hE⟩,
    criticalCoupling_eq_inv_maxDegree_of_starGraph_component G hΔ,
    criticalCoupling_eq_one_iff hE⟩

end UpperBounds

end Papers.arxiv_2603_17584
