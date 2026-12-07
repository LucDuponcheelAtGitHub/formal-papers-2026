module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Bergermann, Francesco Gravili, Valeria
   Simoncini, Martin Stoll, "Edge-based Katz centralities for spatio-temporal multiplex
   networks", arXiv:2609.24638 (v2), https://arxiv.org/abs/2609.24638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Edge-Based Temporal Multiplex Katz Centrality

This module formalizes the mathematical objects introduced in Sections 2 and 3 (together with the
matrix-free edge masking representation of Section 6.3) of Bergermann, Gravili, Simoncini, and
Stoll (*Edge-based Katz centralities for spatio-temporal multiplex networks*,
`arXiv:2609.24638v2`).

## Main declarations

* `incidenceMatrix`, `edgeAdjMatrix`, `edgeAdjMatrix_eq_incidence_mul_self_sub_two_one`:
  unweighted node-edge incidence matrix `B ∈ {0, 1}^{n × N}`, line-graph edge adjacency matrix
  `Ã`, and the identity `Ã = Bᵀ B - 2 I`.
* `dampingParam`, `scaledLayerMatrix`, `maskedLayerMatrix`, `layerDiffMatrix`, `basisVec`,
  `adjCol`, `singleEdgeRankTwoUpdate`, `maskedLayerMatrix_downdate_eq`,
  `maskedLayerMatrix_update_eq`: damping scaling `A_ℓ = α Ã_ℓ`, matrix-free edge masking
  `A_ℓ = α D_ℓ Ã D_ℓ`, inter-layer modification matrices `W_ℓ = A_{ℓ+1} - A_ℓ`, and rank-2
  single-edge up- and downdate identities `W_ℓ = ±(e_j a_jᵀ + a_j e_jᵀ)`.
* `ofBlocks`, `blockEntry`, `ofBlockVec`, `blockVecEntry`, `failureAwareSupraMatrix`,
  `standardSupraMatrix`: block-matrix infrastructure and the failure-aware (`M_L`) and standard
  (`M̃_L`) temporal supra-adjacency matrices.
* `resolvent`, `katzCentrality`, `katzCentrality_eq_mulVec_add_one`,
  `katzCentrality_iff_eq_mulVec_add_one`, `multiplexKatzVec`, `multiplexKatzVec_spec`,
  `multiplexKatzMatrix`, `kme`, `kme_eq_dotProduct`, `kml`, `kml_eq_dotProduct`: matrix resolvent
  `K(A) = (I - A)⁻¹`, single-layer and multiplex Katz centralities, and marginal edge/layer
  indices `KME(i)` and `KML(ℓ)`.

## Source correspondence

* **Section 2.1** (`sec:edge_networks`): `incidenceMatrix`, `edgeAdjMatrix`,
  `edgeAdjMatrix_eq_incidence_mul_self_sub_two_one`.
* **Section 2.2** (`sec:standard_model`, `eq:def_alpha`, `eq:block_matrix_standard`):
  `dampingParam`, `scaledLayerMatrix`, `standardSupraMatrix`.
* **Section 2.3 & Section 6.3** (`sec:FATE`, `eq:block_matrix`, `sec:scaling-experiments`):
  `maskedLayerMatrix`, `layerDiffMatrix`, `singleEdgeRankTwoUpdate`,
  `maskedLayerMatrix_downdate_eq`, `maskedLayerMatrix_update_eq`, `failureAwareSupraMatrix`.
* **Section 3.1 & Section 4** (`eqn:resolvent`): `resolvent`, `katzCentrality`,
  `katzCentrality_eq_mulVec_add_one`, `katzCentrality_iff_eq_mulVec_add_one`.
* **Section 3.2** (`sec:def_FATE`, `centrality`, `eq:def_kmn`, `eq:def_kml`):
  `multiplexKatzVec`, `multiplexKatzVec_spec`, `multiplexKatzMatrix`, `kme`, `kme_eq_dotProduct`,
  `kml`, `kml_eq_dotProduct`.

## Formalization Notes

* None in Sections 2 and 3.
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section LineGraphDefs

/-- Unweighted node-edge incidence matrix `B ∈ {0, 1}^{n × N}` of a simple graph `G`, where
`B v e = 1` if node `v` is incident to edge `e` and `0` otherwise. -/
noncomputable def incidenceMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Matrix V G.edgeSet ℝ :=
  Matrix.of fun v e ↦ by
    classical
    exact if v ∈ (e : Sym2 V) then 1 else 0

lemma incidenceMatrix_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    incidenceMatrix G = Matrix.of fun v e ↦ by
      classical
      exact if v ∈ (e : Sym2 V) then 1 else 0 := by
  unfold incidenceMatrix
  rfl

@[simp]
lemma incidenceMatrix_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) (e : G.edgeSet) :
    incidenceMatrix G v e = by
      classical
      exact if v ∈ (e : Sym2 V) then 1 else 0 := by
  unfold incidenceMatrix
  rfl

/-- Edge-based (line-graph) adjacency matrix `Ã ∈ ℝ^{N × N}` of a simple graph `G`. -/
noncomputable def edgeAdjMatrix {V : Type*} (G : SimpleGraph V) :
    Matrix G.edgeSet G.edgeSet ℝ := by
  classical
  exact (G.lineGraph).adjMatrix ℝ

lemma edgeAdjMatrix_def {V : Type*} (G : SimpleGraph V) :
    edgeAdjMatrix G = by
      classical
      exact (G.lineGraph).adjMatrix ℝ := by
  unfold edgeAdjMatrix
  rfl

@[simp]
lemma edgeAdjMatrix_apply {V : Type*} (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    edgeAdjMatrix G e₁ e₂ = by
      classical
      exact if (G.lineGraph).Adj e₁ e₂ then 1 else 0 := by
  classical
  unfold edgeAdjMatrix
  simp only [SimpleGraph.adjMatrix_apply]

end LineGraphDefs

section LineGraphModel

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma edge_vertex_sum_eq_two (G : SimpleGraph V) (e : G.edgeSet) :
    ∑ v : V, incidenceMatrix G v e * incidenceMatrix G v e = 2 := by
  classical
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj hs
    have hterm : ∀ w : V,
        incidenceMatrix G w ⟨s(u, v), hs⟩ * incidenceMatrix G w ⟨s(u, v), hs⟩ =
          if w = u ∨ w = v then (1 : ℝ) else 0 := by
      intro w
      simp only [incidenceMatrix_apply, Sym2.mem_iff]
      split_ifs <;> norm_num
    simp_rw [hterm]
    have hsplit : ∀ w : V,
        (if w = u ∨ w = v then (1 : ℝ) else 0) =
          (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
      intro w
      by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [hwu, hwv, huv, Ne.symm huv]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

private lemma edge_distinct_vertex_sum_eq_one_of_adj (G : SimpleGraph V)
    {e₁ e₂ : G.edgeSet} (hadj : (G.lineGraph).Adj e₁ e₂) :
    ∑ v : V, incidenceMatrix G v e₁ * incidenceMatrix G v e₂ = 1 := by
  classical
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  rcases hadj with ⟨hne, w, hw1, hw2⟩
  have huniq : ∀ v : V, (v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) ↔ v = w := by
    intro v
    constructor
    · rintro ⟨hv1, hv2⟩
      by_contra hvw
      have he1 : (e₁ : Sym2 V) = s(v, w) := by
        rcases e₁ with ⟨s₁, _⟩
        induction s₁ using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hv1 hw1
          rcases hv1 with rfl | rfl <;> rcases hw1 with rfl | rfl
          · exact absurd rfl hvw
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hvw
      have he2 : (e₂ : Sym2 V) = s(v, w) := by
        rcases e₂ with ⟨s₂, _⟩
        induction s₂ using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hv2 hw2
          rcases hv2 with rfl | rfl <;> rcases hw2 with rfl | rfl
          · exact absurd rfl hvw
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hvw
      exact hne (Subtype.ext (he1.trans he2.symm))
    · rintro rfl
      exact ⟨hw1, hw2⟩
  have hterm : ∀ v : V,
      incidenceMatrix G v e₁ * incidenceMatrix G v e₂ = if v = w then 1 else 0 := by
    intro v
    have hv := huniq v
    simp only [incidenceMatrix_apply]
    by_cases h1 : v ∈ (e₁ : Sym2 V) <;> by_cases h2 : v ∈ (e₂ : Sym2 V) <;>
      by_cases hvw : v = w <;> simp_all
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma edge_distinct_vertex_sum_eq_zero_of_not_adj (G : SimpleGraph V)
    {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) (hnadj : ¬(G.lineGraph).Adj e₁ e₂) :
    ∑ v : V, incidenceMatrix G v e₁ * incidenceMatrix G v e₂ = 0 := by
  classical
  rw [SimpleGraph.lineGraph_adj_iff_exists, not_and, not_exists] at hnadj
  have hdisj : ∀ v : V, ¬(v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) := fun v ⟨h1, h2⟩ ↦
    hnadj hne v ⟨h1, h2⟩
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hv := hdisj v
  simp only [incidenceMatrix_apply]
  by_cases h1 : v ∈ (e₁ : Sym2 V) <;> by_cases h2 : v ∈ (e₂ : Sym2 V) <;> simp_all

/-- **Incidence formula for the edge adjacency matrix**:
`Ã = Bᵀ B - 2 I` on `G.edgeSet`. -/
theorem edgeAdjMatrix_eq_incidence_mul_self_sub_two_one (G : SimpleGraph V) :
    edgeAdjMatrix G = (incidenceMatrix G)ᵀ * incidenceMatrix G - (2 : ℝ) • (1 : Matrix _ _ ℝ) := by
  classical
  ext e₁ e₂
  simp only [edgeAdjMatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases heq : e₁ = e₂
  · subst heq
    rw [edge_vertex_sum_eq_two]
    simp
  · by_cases hadj : (G.lineGraph).Adj e₁ e₂
    · rw [edge_distinct_vertex_sum_eq_one_of_adj G hadj]
      simp [heq, hadj]
    · rw [edge_distinct_vertex_sum_eq_zero_of_not_adj G heq hadj]
      simp [heq, hadj]

end LineGraphModel

section LayerAndUpdateDefs

/-- Damping parameter `α = c_α / ρ_max`. -/
noncomputable def dampingParam (cα ρmax : ℝ) : ℝ :=
  cα / ρmax

lemma dampingParam_def (cα ρmax : ℝ) : dampingParam cα ρmax = cα / ρmax := by
  unfold dampingParam
  rfl

/-- Scaled single-layer edge adjacency matrix `A_ℓ = α Ã_ℓ`. -/
def scaledLayerMatrix {ι : Type*} (α : ℝ) (Atilde : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  α • Atilde

lemma scaledLayerMatrix_def {ι : Type*} (α : ℝ) (Atilde : Matrix ι ι ℝ) :
    scaledLayerMatrix α Atilde = α • Atilde := by
  unfold scaledLayerMatrix
  rfl

@[simp]
lemma scaledLayerMatrix_apply {ι : Type*} (α : ℝ) (Atilde : Matrix ι ι ℝ) (i j : ι) :
    scaledLayerMatrix α Atilde i j = α * Atilde i j := by
  unfold scaledLayerMatrix
  rfl

/-- Matrix-free masked layer adjacency matrix `A_ℓ = α D_ℓ Ã D_ℓ`, where `d : ι → ℝ` encodes
active (`1`) versus inactive (`0`) edges. -/
def maskedLayerMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (d : ι → ℝ) (Atilde : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  α • (Matrix.diagonal d * Atilde * Matrix.diagonal d)

lemma maskedLayerMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (d : ι → ℝ) (Atilde : Matrix ι ι ℝ) :
    maskedLayerMatrix α d Atilde = α • (Matrix.diagonal d * Atilde * Matrix.diagonal d) := by
  unfold maskedLayerMatrix
  rfl

@[simp]
lemma maskedLayerMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (d : ι → ℝ) (Atilde : Matrix ι ι ℝ) (i j : ι) :
    maskedLayerMatrix α d Atilde i j = α * (d i * Atilde i j * d j) := by
  simp [maskedLayerMatrix, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Temporal modification (up- and downdate) matrix `W_ℓ = A_{ℓ+1} - A_ℓ`. -/
def layerDiffMatrix {ι : Type*} (A : ℕ → Matrix ι ι ℝ) (ℓ : ℕ) : Matrix ι ι ℝ :=
  A (ℓ + 1) - A ℓ

lemma layerDiffMatrix_def {ι : Type*} (A : ℕ → Matrix ι ι ℝ) (ℓ : ℕ) :
    layerDiffMatrix A ℓ = A (ℓ + 1) - A ℓ := by
  unfold layerDiffMatrix
  rfl

@[simp]
lemma layerDiffMatrix_apply {ι : Type*} (A : ℕ → Matrix ι ι ℝ) (ℓ : ℕ) (i j : ι) :
    layerDiffMatrix A ℓ i j = A (ℓ + 1) i j - A ℓ i j := by
  unfold layerDiffMatrix
  rfl

/-- Canonical `j`-th standard basis vector `e_j ∈ ℝ^ι`. -/
def basisVec {ι : Type*} [DecidableEq ι] (j : ι) : ι → ℝ :=
  Pi.single j 1

lemma basisVec_def {ι : Type*} [DecidableEq ι] (j : ι) :
    basisVec j = Pi.single j 1 := by
  unfold basisVec
  rfl

@[simp]
lemma basisVec_apply {ι : Type*} [DecidableEq ι] (j i : ι) :
    basisVec j i = if i = j then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

/-- `j`-th column `a_j = A e_j` of a matrix `A`. -/
def adjCol {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (j : ι) : ι → ℝ :=
  A *ᵥ basisVec j

lemma adjCol_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (j : ι) :
    adjCol A j = A *ᵥ basisVec j := by
  unfold adjCol
  rfl

@[simp]
lemma adjCol_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (j i : ι) :
    adjCol A j i = A i j := by
  simp [adjCol, Matrix.mulVec, dotProduct, basisVec_apply]

/-- Single-edge rank-2 up- and downdate matrix `s (e_j a_jᵀ + a_j e_jᵀ)` (with `s = +1` for
edge insertion/repair and `s = -1` for edge removal/breakage). -/
def singleEdgeRankTwoUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) (A : Matrix ι ι ℝ) (j : ι) : Matrix ι ι ℝ :=
  s • (Matrix.vecMulVec (basisVec j) (adjCol A j) + Matrix.vecMulVec (adjCol A j) (basisVec j))

lemma singleEdgeRankTwoUpdate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) (A : Matrix ι ι ℝ) (j : ι) :
    singleEdgeRankTwoUpdate s A j =
      s • (Matrix.vecMulVec (basisVec j) (adjCol A j) +
        Matrix.vecMulVec (adjCol A j) (basisVec j)) := by
  unfold singleEdgeRankTwoUpdate
  rfl

@[simp]
lemma singleEdgeRankTwoUpdate_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) (A : Matrix ι ι ℝ) (j u v : ι) :
    singleEdgeRankTwoUpdate s A j u v =
      s * ((if u = j then A v j else 0) + (if v = j then A u j else 0)) := by
  simp [singleEdgeRankTwoUpdate, Matrix.vecMulVec_apply]

/-- **Single-edge downdate rank-2 identity**: removing an active edge `j` (`d j = 1 ↦ d' j = 0`,
all other entries unchanged) from a symmetric zero-diagonal adjacency matrix `Ã` yields
`W = -(e_j a_jᵀ + a_j e_jᵀ)` with `a_j = A e_j`. -/
theorem maskedLayerMatrix_downdate_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) {Atilde : Matrix ι ι ℝ} (hsym : Atilde.IsSymm) (hdiag : ∀ u : ι, Atilde u u = 0)
    {d d' : ι → ℝ} (j : ι) (hdj : d j = 1) (hd'j : d' j = 0)
    (hother : ∀ u : ι, u ≠ j → d' u = d u) :
    maskedLayerMatrix α d' Atilde - maskedLayerMatrix α d Atilde =
      singleEdgeRankTwoUpdate (-1) (maskedLayerMatrix α d Atilde) j := by
  ext u v
  simp only [Matrix.sub_apply, maskedLayerMatrix_apply, singleEdgeRankTwoUpdate_apply]
  by_cases huj : u = j <;> by_cases hvj : v = j
  · subst huj hvj
    simp [hdiag v]
  · subst huj
    have hdv : d' v = d v := hother v hvj
    have hsym_uv : Atilde v u = Atilde u v := congrFun (congrFun hsym u) v
    simp only [hdj, hd'j, hvj, hdv, hsym_uv, ite_true, ite_false]
    ring
  · subst hvj
    have hdu : d' u = d u := hother u huj
    simp only [hdj, hd'j, huj, hdu, ite_true, ite_false]
    ring
  · have hdu : d' u = d u := hother u huj
    have hdv : d' v = d v := hother v hvj
    simp [huj, hvj, hdu, hdv]

/-- **Single-edge update rank-2 identity**: restoring an inactive edge `j` (`d j = 0 ↦ d' j = 1`,
all other entries unchanged) in a symmetric zero-diagonal adjacency matrix `Ã` yields
`W = +(e_j a'_jᵀ + a'_j e_jᵀ)` with `a'_j = A' e_j`. -/
theorem maskedLayerMatrix_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) {Atilde : Matrix ι ι ℝ} (hsym : Atilde.IsSymm) (hdiag : ∀ u : ι, Atilde u u = 0)
    {d d' : ι → ℝ} (j : ι) (hdj : d j = 0) (hd'j : d' j = 1)
    (hother : ∀ u : ι, u ≠ j → d' u = d u) :
    maskedLayerMatrix α d' Atilde - maskedLayerMatrix α d Atilde =
      singleEdgeRankTwoUpdate 1 (maskedLayerMatrix α d' Atilde) j := by
  have hdown :=
    maskedLayerMatrix_downdate_eq α hsym hdiag j hd'j hdj (fun u hu ↦ (hother u hu).symm)
  ext u v
  have h := congrFun (congrFun hdown u) v
  simp only [Matrix.sub_apply, singleEdgeRankTwoUpdate_apply] at h ⊢
  linarith

end LayerAndUpdateDefs

section BlockAndSupraMatrices

/-- Construct an `L × L` block matrix with `ι × ι` blocks on `Fin L × ι`. -/
def ofBlocks {L : ℕ} {ι : Type*} (B : Fin L → Fin L → Matrix ι ι ℝ) :
    Matrix (Fin L × ι) (Fin L × ι) ℝ :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

lemma ofBlocks_def {L : ℕ} {ι : Type*} (B : Fin L → Fin L → Matrix ι ι ℝ) :
    ofBlocks B = Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2 := by
  unfold ofBlocks
  rfl

@[simp]
lemma ofBlocks_apply {L : ℕ} {ι : Type*} (B : Fin L → Fin L → Matrix ι ι ℝ)
    (k ℓ : Fin L) (i j : ι) :
    ofBlocks B (k, i) (ℓ, j) = B k ℓ i j := by
  unfold ofBlocks
  rfl

/-- Extract the `(k, ℓ)` block of size `ι × ι` from a block matrix on `Fin L × ι`. -/
def blockEntry {L : ℕ} {ι : Type*} (M : Matrix (Fin L × ι) (Fin L × ι) ℝ)
    (k ℓ : Fin L) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ M (k, i) (ℓ, j)

lemma blockEntry_def {L : ℕ} {ι : Type*} (M : Matrix (Fin L × ι) (Fin L × ι) ℝ)
    (k ℓ : Fin L) :
    blockEntry M k ℓ = Matrix.of fun i j ↦ M (k, i) (ℓ, j) := by
  unfold blockEntry
  rfl

@[simp]
lemma blockEntry_apply {L : ℕ} {ι : Type*} (M : Matrix (Fin L × ι) (Fin L × ι) ℝ)
    (k ℓ : Fin L) (i j : ι) :
    blockEntry M k ℓ i j = M (k, i) (ℓ, j) := by
  unfold blockEntry
  rfl

@[simp]
lemma blockEntry_ofBlocks {L : ℕ} {ι : Type*} (B : Fin L → Fin L → Matrix ι ι ℝ)
    (k ℓ : Fin L) :
    blockEntry (ofBlocks B) k ℓ = B k ℓ := by
  ext i j
  simp

@[simp]
lemma ofBlocks_blockEntry {L : ℕ} {ι : Type*} (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) :
    ofBlocks (blockEntry M) = M := by
  ext ⟨k, i⟩ ⟨ℓ, j⟩
  simp

lemma ext_block {L : ℕ} {ι : Type*} {M N : Matrix (Fin L × ι) (Fin L × ι) ℝ}
    (h : ∀ k ℓ : Fin L, blockEntry M k ℓ = blockEntry N k ℓ) : M = N := by
  ext ⟨k, i⟩ ⟨ℓ, j⟩
  exact congrFun (congrFun (h k ℓ) i) j

@[simp]
lemma blockEntry_zero {L : ℕ} {ι : Type*} (k ℓ : Fin L) :
    blockEntry (0 : Matrix (Fin L × ι) (Fin L × ι) ℝ) k ℓ = 0 := by
  ext i j
  simp

@[simp]
lemma blockEntry_one {L : ℕ} {ι : Type*} [DecidableEq ι] (k ℓ : Fin L) :
    blockEntry (1 : Matrix (Fin L × ι) (Fin L × ι) ℝ) k ℓ = if k = ℓ then 1 else 0 := by
  ext i j
  by_cases hkl : k = ℓ <;> simp [Matrix.one_apply, hkl]

@[simp]
lemma blockEntry_add {L : ℕ} {ι : Type*} (M N : Matrix (Fin L × ι) (Fin L × ι) ℝ)
    (k ℓ : Fin L) :
    blockEntry (M + N) k ℓ = blockEntry M k ℓ + blockEntry N k ℓ := by
  ext i j
  simp

@[simp]
lemma blockEntry_sub {L : ℕ} {ι : Type*} (M N : Matrix (Fin L × ι) (Fin L × ι) ℝ)
    (k ℓ : Fin L) :
    blockEntry (M - N) k ℓ = blockEntry M k ℓ - blockEntry N k ℓ := by
  ext i j
  simp

@[simp]
lemma blockEntry_neg {L : ℕ} {ι : Type*} (M : Matrix (Fin L × ι) (Fin L × ι) ℝ)
    (k ℓ : Fin L) :
    blockEntry (-M) k ℓ = -blockEntry M k ℓ := by
  ext i j
  simp

@[simp]
lemma blockEntry_smul {L : ℕ} {ι : Type*} (c : ℝ) (M : Matrix (Fin L × ι) (Fin L × ι) ℝ)
    (k ℓ : Fin L) :
    blockEntry (c • M) k ℓ = c • blockEntry M k ℓ := by
  ext i j
  simp

@[simp]
lemma blockEntry_mul {L : ℕ} {ι : Type*} [Fintype ι]
    (M N : Matrix (Fin L × ι) (Fin L × ι) ℝ) (k ℓ : Fin L) :
    blockEntry (M * N) k ℓ = ∑ m : Fin L, blockEntry M k m * blockEntry N m ℓ := by
  ext i j
  simp [blockEntry_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Stack `L` block vectors of length `ι` into a single vector on `Fin L × ι`. -/
def ofBlockVec {L : ℕ} {ι : Type*} (v : Fin L → ι → ℝ) : (Fin L × ι) → ℝ :=
  fun p ↦ v p.1 p.2

lemma ofBlockVec_def {L : ℕ} {ι : Type*} (v : Fin L → ι → ℝ) :
    ofBlockVec v = fun p ↦ v p.1 p.2 := by
  unfold ofBlockVec
  rfl

@[simp]
lemma ofBlockVec_apply {L : ℕ} {ι : Type*} (v : Fin L → ι → ℝ) (k : Fin L) (i : ι) :
    ofBlockVec v (k, i) = v k i := by
  unfold ofBlockVec
  rfl

/-- Extract the `k`-th block vector of length `ι` from a vector on `Fin L × ι`. -/
def blockVecEntry {L : ℕ} {ι : Type*} (v : (Fin L × ι) → ℝ) (k : Fin L) : ι → ℝ :=
  fun i ↦ v (k, i)

lemma blockVecEntry_def {L : ℕ} {ι : Type*} (v : (Fin L × ι) → ℝ) (k : Fin L) :
    blockVecEntry v k = fun i ↦ v (k, i) := by
  unfold blockVecEntry
  rfl

@[simp]
lemma blockVecEntry_apply {L : ℕ} {ι : Type*} (v : (Fin L × ι) → ℝ) (k : Fin L) (i : ι) :
    blockVecEntry v k i = v (k, i) := by
  unfold blockVecEntry
  rfl

@[simp]
lemma blockVecEntry_ofBlockVec {L : ℕ} {ι : Type*} (v : Fin L → ι → ℝ) (k : Fin L) :
    blockVecEntry (ofBlockVec v) k = v k := by
  ext i
  simp

@[simp]
lemma ofBlockVec_blockVecEntry {L : ℕ} {ι : Type*} (v : (Fin L × ι) → ℝ) :
    ofBlockVec (blockVecEntry v) = v := by
  ext ⟨k, i⟩
  simp

lemma ext_blockVec {L : ℕ} {ι : Type*} {u v : (Fin L × ι) → ℝ}
    (h : ∀ k : Fin L, blockVecEntry u k = blockVecEntry v k) : u = v := by
  ext ⟨k, i⟩
  exact congrFun (h k) i

@[simp]
lemma blockVecEntry_zero {L : ℕ} {ι : Type*} (k : Fin L) :
    blockVecEntry (0 : (Fin L × ι) → ℝ) k = 0 := by
  ext i
  simp

@[simp]
lemma blockVecEntry_one {L : ℕ} {ι : Type*} (k : Fin L) :
    blockVecEntry (1 : (Fin L × ι) → ℝ) k = 1 := by
  ext i
  simp

@[simp]
lemma blockVecEntry_add {L : ℕ} {ι : Type*} (u v : (Fin L × ι) → ℝ) (k : Fin L) :
    blockVecEntry (u + v) k = blockVecEntry u k + blockVecEntry v k := by
  ext i
  simp

@[simp]
lemma blockVecEntry_sub {L : ℕ} {ι : Type*} (u v : (Fin L × ι) → ℝ) (k : Fin L) :
    blockVecEntry (u - v) k = blockVecEntry u k - blockVecEntry v k := by
  ext i
  simp

@[simp]
lemma blockVecEntry_smul {L : ℕ} {ι : Type*} (c : ℝ) (u : (Fin L × ι) → ℝ) (k : Fin L) :
    blockVecEntry (c • u) k = c • blockVecEntry u k := by
  ext i
  simp

@[simp]
lemma blockVecEntry_mulVec {L : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) (v : (Fin L × ι) → ℝ) (k : Fin L) :
    blockVecEntry (M *ᵥ v) k = ∑ m : Fin L, blockEntry M k m *ᵥ blockVecEntry v m := by
  ext i
  simp [blockVecEntry_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Failure-aware temporal multiplex supra-adjacency matrix `M_L ∈ ℝ^{NL × NL}` with layer
adjacency matrices `A_ℓ` on the block diagonal and modification matrices `W_ℓ` on the first
block super-diagonal. -/
def failureAwareSupraMatrix {L : ℕ} {ι : Type*}
    (A : Fin L → Matrix ι ι ℝ) (W : Fin L → Matrix ι ι ℝ) :
    Matrix (Fin L × ι) (Fin L × ι) ℝ :=
  ofBlocks fun k ℓ ↦ if k = ℓ then A k else if k.1 + 1 = ℓ.1 then W k else 0

lemma failureAwareSupraMatrix_def {L : ℕ} {ι : Type*}
    (A : Fin L → Matrix ι ι ℝ) (W : Fin L → Matrix ι ι ℝ) :
    failureAwareSupraMatrix A W =
      ofBlocks fun k ℓ ↦ if k = ℓ then A k else if k.1 + 1 = ℓ.1 then W k else 0 := by
  unfold failureAwareSupraMatrix
  rfl

@[simp]
lemma blockEntry_failureAwareSupraMatrix {L : ℕ} {ι : Type*}
    (A : Fin L → Matrix ι ι ℝ) (W : Fin L → Matrix ι ι ℝ) (k ℓ : Fin L) :
    blockEntry (failureAwareSupraMatrix A W) k ℓ =
      if k = ℓ then A k else if k.1 + 1 = ℓ.1 then W k else 0 := by
  simp [failureAwareSupraMatrix]

/-- Standard temporal multiplex supra-adjacency matrix `M̃_L ∈ ℝ^{NL × NL}` with layer
adjacency matrices `A_ℓ` on the block diagonal and identity matrices `I` on the first
block super-diagonal. -/
def standardSupraMatrix {L : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin L → Matrix ι ι ℝ) : Matrix (Fin L × ι) (Fin L × ι) ℝ :=
  failureAwareSupraMatrix A (fun _ ↦ 1)

lemma standardSupraMatrix_def {L : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin L → Matrix ι ι ℝ) :
    standardSupraMatrix A = failureAwareSupraMatrix A (fun _ ↦ 1) := by
  unfold standardSupraMatrix
  rfl

@[simp]
lemma blockEntry_standardSupraMatrix {L : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin L → Matrix ι ι ℝ) (k ℓ : Fin L) :
    blockEntry (standardSupraMatrix A) k ℓ =
      if k = ℓ then A k else if k.1 + 1 = ℓ.1 then 1 else 0 := by
  simp [standardSupraMatrix]

end BlockAndSupraMatrices

section KatzCentralities

/-- Matrix resolvent `K(A) := (I - A)⁻¹`. -/
noncomputable def resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - A)⁻¹

lemma resolvent_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    resolvent A = (1 - A)⁻¹ := by
  unfold resolvent
  rfl

/-- Single-layer Katz centrality vector `x = (I - A)⁻¹ 1 = K(A) 1`. -/
noncomputable def katzCentrality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ι → ℝ :=
  resolvent A *ᵥ 1

lemma katzCentrality_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    katzCentrality A = resolvent A *ᵥ 1 := by
  unfold katzCentrality
  rfl

/-- Single-layer Katz centrality satisfies the fixed-point equation `x = A x + 1` whenever
`I - A` is nonsingular. -/
theorem katzCentrality_eq_mulVec_add_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hunit : IsUnit (1 - A)) :
    katzCentrality A = A *ᵥ katzCentrality A + 1 := by
  have hdet : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (1 - A) * resolvent A = 1 := Matrix.mul_nonsing_inv _ hdet
  have hlin : (1 - A) *ᵥ katzCentrality A = 1 := by
    rw [katzCentrality_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm] at hlin
  exact hlin

/-- When `I - A` is nonsingular, `x = A x + 1` holds if and only if `x = K(A) 1`. -/
theorem katzCentrality_iff_eq_mulVec_add_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hunit : IsUnit (1 - A)) (x : ι → ℝ) :
    x = A *ᵥ x + 1 ↔ x = katzCentrality A := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ katzCentrality_eq_mulVec_add_one hunit⟩
  have hdet : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv : resolvent A * (1 - A) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hsub : (1 - A) *ᵥ x = 1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm]
    exact hx
  calc
    x = (resolvent A * (1 - A)) *ᵥ x := by rw [hinv, Matrix.one_mulVec]
    _ = resolvent A *ᵥ ((1 - A) *ᵥ x) := by rw [← Matrix.mulVec_mulVec]
    _ = katzCentrality A := by rw [hsub, katzCentrality_def]

/-- Multiplex Katz centrality vector `c̲ = (I - M)⁻¹ 1_{NL}`. -/
noncomputable def multiplexKatzVec {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) : (Fin L × ι) → ℝ :=
  resolvent M *ᵥ 1

lemma multiplexKatzVec_def {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) :
    multiplexKatzVec M = resolvent M *ᵥ 1 := by
  unfold multiplexKatzVec
  rfl

/-- Multiplex Katz centrality vector satisfies `(I - M) c̲ = 1_{NL}` whenever `I - M` is
nonsingular. -/
theorem multiplexKatzVec_spec {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix (Fin L × ι) (Fin L × ι) ℝ} (hunit : IsUnit (1 - M)) :
    (1 - M) *ᵥ multiplexKatzVec M = 1 := by
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (1 - M) * resolvent M = 1 := Matrix.mul_nonsing_inv _ hdet
  rw [multiplexKatzVec_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Multiplex Katz centrality matrix `C = [c_1, …, c_L] ∈ ℝ^{N × L}`. -/
noncomputable def multiplexKatzMatrix {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) : Matrix ι (Fin L) ℝ :=
  Matrix.of fun i ℓ ↦ blockVecEntry (multiplexKatzVec M) ℓ i

lemma multiplexKatzMatrix_def {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) :
    multiplexKatzMatrix M = Matrix.of fun i ℓ ↦ blockVecEntry (multiplexKatzVec M) ℓ i := by
  unfold multiplexKatzMatrix
  rfl

@[simp]
lemma multiplexKatzMatrix_apply {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) (i : ι) (ℓ : Fin L) :
    multiplexKatzMatrix M i ℓ = blockVecEntry (multiplexKatzVec M) ℓ i := by
  unfold multiplexKatzMatrix
  rfl

/-- Marginal edge Katz centrality `KME(i) = (1 / L) e_iᵀ C 1_L`. -/
noncomputable def kme {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) (i : ι) : ℝ :=
  (1 / (L : ℝ)) * ∑ ℓ : Fin L, multiplexKatzMatrix M i ℓ

lemma kme_def {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) (i : ι) :
    kme M i = (1 / (L : ℝ)) * ∑ ℓ : Fin L, multiplexKatzMatrix M i ℓ := by
  unfold kme
  rfl

/-- Bilinear-form expression `KME(i) = (1 / L) (e_i ⬝ᵥ C 1_L)` for marginal edge centrality. -/
lemma kme_eq_dotProduct {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) (i : ι) :
    kme M i = (1 / (L : ℝ)) * (basisVec i ⬝ᵥ (multiplexKatzMatrix M *ᵥ 1)) := by
  simp [kme, Matrix.mulVec, dotProduct, basisVec_apply]

/-- Marginal layer Katz centrality `KML(ℓ) = 1_Nᵀ C e_ℓ`. -/
noncomputable def kml {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) (ℓ : Fin L) : ℝ :=
  ∑ i : ι, multiplexKatzMatrix M i ℓ

lemma kml_def {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) (ℓ : Fin L) :
    kml M ℓ = ∑ i : ι, multiplexKatzMatrix M i ℓ := by
  unfold kml
  rfl

/-- Bilinear-form expression `KML(ℓ) = 1_N ⬝ᵥ C e_ℓ` for marginal layer centrality. -/
lemma kml_eq_dotProduct {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin L × ι) (Fin L × ι) ℝ) (ℓ : Fin L) :
    kml M ℓ = (1 : ι → ℝ) ⬝ᵥ (multiplexKatzMatrix M *ᵥ basisVec ℓ) := by
  simp [kml, Matrix.mulVec, dotProduct, basisVec_apply]

end KatzCentralities

end Papers.arxiv_2609_24638
