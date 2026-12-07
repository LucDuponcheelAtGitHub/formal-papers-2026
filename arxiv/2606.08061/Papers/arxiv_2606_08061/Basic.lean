/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lies Beers, Raffaella Mulas, Jan Petr,
   "Cheeger-type inequalities for the second largest spectral gap from $1$ of the normalized
   Laplacian", arXiv:2606.08061v1, https://arxiv.org/abs/2606.08061. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Analysis.Matrix.Interlacing

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Foundations for Two-Step Random Walks and Spectral Gaps from $1$

This module establishes the foundational definitions and basic spectral/combinatorial properties
used throughout the formalization of Beers–Mulas–Petr (`arXiv:2606.08061v2`):

1. **Ascending normalized Laplacian eigenvalues (`normLapEigenvalue`)**: nondecreasing enumeration
   `0 = λ₁ ≤ λ₂ ≤ … ≤ λₙ ≤ 2`, trace identity `∑ᵢ λᵢ = n`, and `λₙ > 1` on graphs without
   isolated vertices.
2. **Two-step random-walk matrix and Rayleigh quotient (`twoStepWalkMatrix`, `twoStepRayleigh`)**:
   `M = (D⁻¹ A)²`, entry formula `M_{vu} = ∑_{w ∈ N(v) ∩ N(u)} (deg v · deg w)⁻¹`, self-adjointness
   with respect to `SimpleGraph.degInner`, and the Rayleigh quotient `RQ(f) = ⟨Mf, f⟩ / ⟨f, f⟩`.
3. **Second largest spectral distance from $1$ (`secondLargestSpectralGap`)**:
   `τ = max_{i ≠ 1} |1 - λᵢ|`, its Courant–Fischer variational characterization
   `τ² = max_{⟨f, 1⟩ = 0} RQ(f)`, and the bounds `(n - 1)⁻¹ ≤ τ ≤ 1`.
4. **Cut, dual Cheeger, and two-step Cheeger quantities**: `edgeFinsetBetween` (`E(U, S)`),
   `edgeCountBetween` (`e(U, S)`), open set neighborhood `SimpleGraph.finsetNeighborFinset`
   (`N(S)`), `dualCheegerConstant` (`h̄`), `combinedCheegerConstant` (`ĥ`), `twoStepExpansion`
   (`h̃(S)`), and `twoStepCheegerConstant` (`h̃`).

## Main declarations

- `Papers.arxiv_2606_08061.normLapEigenvalue`,
  `Papers.arxiv_2606_08061.normLapEigenvalue_eq_one_sub_normAdjEigenvalue`,
  `Papers.arxiv_2606_08061.sum_normLapEigenvalue_eq_card`,
  `Papers.arxiv_2606_08061.one_lt_normLapEigenvalue_last`.
- `Papers.arxiv_2606_08061.twoStepWalkMatrix`,
  `Papers.arxiv_2606_08061.twoStepWalkMatrix_apply_eq_sum_inter`,
  `Papers.arxiv_2606_08061.twoStepRayleigh`,
  `Papers.arxiv_2606_08061.twoStepRayleigh_eq_sum`.
- `Papers.arxiv_2606_08061.secondLargestSpectralGap`,
  `Papers.arxiv_2606_08061.smallestSpectralGap`,
  `Papers.arxiv_2606_08061.twoStepRayleigh_le_sq_secondLargestSpectralGap`,
  `Papers.arxiv_2606_08061.exists_degInner_one_eq_zero_twoStepRayleigh_eq`,
  `Papers.arxiv_2606_08061.sq_smallestSpectralGap_le_twoStepRayleigh`,
  `Papers.arxiv_2606_08061.exists_ne_zero_twoStepRayleigh_eq_sq_smallestSpectralGap`,
  `Papers.arxiv_2606_08061.inv_card_sub_one_le_secondLargestSpectralGap`,
  `Papers.arxiv_2606_08061.secondLargestSpectralGap_le_one`.
- `Papers.arxiv_2606_08061.edgeFinsetBetween`, `Papers.arxiv_2606_08061.edgeCountBetween`,
  `Papers.arxiv_2606_08061.mem_finsetNeighborFinset_iff_degreeIn_pos`,
  `Papers.arxiv_2606_08061.dualCheegerConstant`,
  `Papers.arxiv_2606_08061.combinedCheegerConstant`,
  `Papers.arxiv_2606_08061.twoStepExpansion`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant`,
  `Papers.arxiv_2606_08061.twoStepCheegerConstant_eq_of_iso`.

## Source correspondence

Corresponds to Sections 1–3 of `Cheeger.tex` (`arXiv:2606.08061v2`):
- `\label{eq:<>}`, `\label{rmk:M}`.
- `\label{def:h}`, `\label{rmk:geom0}`.

## Formalization Notes

None.
-/

public section

open Finset Matrix SimpleGraph
open scoped InnerProductSpace

namespace Papers.arxiv_2606_08061

section GraphOrderAndSpectrum

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A nonempty finite simple graph without isolated vertices has at least two vertices. -/
theorem two_le_card_of_forall_degree_pos [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    2 ≤ Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg v₀
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hne : w ≠ v₀ := (G.mem_neighborFinset v₀ w).mp hw |>.ne'
  have hsub : ({v₀, w} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({v₀, w} : Finset V).card = 2 := Finset.card_pair hne.symm
  exact hcard ▸ (Finset.card_le_card hsub).trans (by simp)

/-- Nondecreasingly sorted eigenvalues `λ₁ ≤ λ₂ ≤ … ≤ λₙ` (0-indexed as `0 … n - 1`) of the
normalized Laplacian `G.normLapMatrix`. -/
noncomputable def normLapEigenvalue [DecidableEq V] (i : Fin (Fintype.card V)) : ℝ :=
  G.isHermitian_normLapMatrix.eigenvaluesInc i

/-- Definitional expansion of `normLapEigenvalue`. -/
theorem normLapEigenvalue_def [DecidableEq V] (i : Fin (Fintype.card V)) :
    normLapEigenvalue G i = G.isHermitian_normLapMatrix.eigenvaluesInc i := by rfl

/-- Exact duality `λᵢ = 1 - μᵢ` with `SimpleGraph.normAdjEigenvalue`. -/
theorem normLapEigenvalue_eq_one_sub_normAdjEigenvalue [DecidableEq V]
    (i : Fin (Fintype.card V)) :
    normLapEigenvalue G i = 1 - G.normAdjEigenvalue i := by
  rw [normLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
    G.normAdjEigenvalue_eq_one_sub_normLapMatrix, sub_sub_cancel]

/-- `normLapEigenvalue G` is monotone (nondecreasing). -/
theorem normLapEigenvalue_mono [DecidableEq V] : Monotone (normLapEigenvalue G) := by
  exact G.isHermitian_normLapMatrix.eigenvaluesInc_mono

/-- Every normalized Laplacian eigenvalue is nonnegative. -/
theorem normLapEigenvalue_nonneg [DecidableEq V] (i : Fin (Fintype.card V)) :
    0 ≤ normLapEigenvalue G i := by
  exact G.eigenvalues₀_normLapMatrix_nonneg i.rev

/-- Every normalized Laplacian eigenvalue is at most `2`. -/
theorem normLapEigenvalue_le_two [DecidableEq V] (i : Fin (Fintype.card V)) :
    normLapEigenvalue G i ≤ 2 := by
  exact G.eigenvalues₀_normLapMatrix_le_two i.rev

/-- On any nonempty finite graph, the smallest normalized Laplacian eigenvalue is `0`. -/
theorem normLapEigenvalue_zero_eq_zero [DecidableEq V] [Nonempty V] :
    normLapEigenvalue G ⟨0, Fintype.card_pos⟩ = 0 := by
  rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue, G.normAdjEigenvalue_zero_eq_one, sub_self]

/-- On a graph without isolated vertices, the normalized Laplacian eigenvalues sum to `|V|`. -/
theorem sum_normLapEigenvalue_eq_card [DecidableEq V] (hdeg : ∀ v : V, 0 < G.degree v) :
    ∑ i : Fin (Fintype.card V), normLapEigenvalue G i = Fintype.card V := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hsum : ∑ i : Fin (Fintype.card V), normLapEigenvalue G i =
      ∑ v : V, G.isHermitian_normLapMatrix.eigenvalues v := by
    calc ∑ i : Fin (Fintype.card V), normLapEigenvalue G i
        = ∑ i : Fin (Fintype.card V), G.isHermitian_normLapMatrix.eigenvalues₀ i := by
          refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
          simp [normLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
      _ = ∑ v : V, G.isHermitian_normLapMatrix.eigenvalues v :=
          Fintype.sum_equiv e _ _ fun i ↦
            (G.isHermitian_normLapMatrix.eigenvalues_apply_equivOfCardEq i).symm
  have htr := G.isHermitian_normLapMatrix.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [hsum, ← htr, G.trace_normLapMatrix]
  simp [fun v ↦ (hdeg v).ne']

/-- On any nonempty graph without isolated vertices, the largest normalized Laplacian eigenvalue
satisfies `1 < λₙ`. -/
theorem one_lt_normLapEigenvalue_last [DecidableEq V] [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    1 < normLapEigenvalue G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  by_contra hle
  push Not at hle
  have hall : ∀ i : Fin (Fintype.card V), normLapEigenvalue G i ≤ 1 := fun i ↦
    (normLapEigenvalue_mono G (Nat.le_sub_one_of_lt i.is_lt)).trans hle
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  have hsum_le : ∑ i : Fin (Fintype.card V), normLapEigenvalue G i ≤ (Fintype.card V : ℝ) - 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      normLapEigenvalue_zero_eq_zero G, zero_add]
    calc ∑ i ∈ Finset.univ.erase i₀, normLapEigenvalue G i
        ≤ ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hall i
      _ = (Finset.univ.erase i₀).card := by simp
      _ = (Fintype.card V : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  linarith [sum_normLapEigenvalue_eq_card G hdeg]

end GraphOrderAndSpectrum

section TwoStepWalk

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma normSymmAdjMatrix_basis_eig [DecidableEq V] (j : Fin (Fintype.card V)) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
    (⇑(b j) : V → ℝ) ⬝ᵥ ⇑(b j) = 1 ∧
      (∀ i ≠ j, (⇑(b i) : V → ℝ) ⬝ᵥ ⇑(b j) = 0) ∧
      G.normSymmAdjMatrix *ᵥ ⇑(b j) = G.normAdjEigenvalue j • ⇑(b j) := by
  intro e b
  have hinner : ∀ x y : Fin (Fintype.card V),
      inner ℝ (b x) (b y) = (⇑(b x) : V → ℝ) ⬝ᵥ ⇑(b y) := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  refine ⟨?_, fun i hij ↦ ?_, ?_⟩
  · rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  · rw [← hinner, b.orthonormal.2 hij]
  · simpa [b, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, SimpleGraph.normAdjEigenvalue_def,
      e] using G.isHermitian_normSymmAdjMatrix.mulVec_eigenvectorBasis (e j)

private lemma normSymmAdjMatrix_spectral_quad [DecidableEq V] (y : V → ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
    let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (y ⬝ᵥ y = ∑ j : Fin (Fintype.card V), (b.repr yL j) ^ 2) ∧
      ((G.normSymmAdjMatrix *ᵥ y) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) =
        ∑ j : Fin (Fintype.card V), G.normAdjEigenvalue j ^ 2 * (b.repr yL j) ^ 2) := by
  intro e b yL
  have hnorm_y : y ⬝ᵥ y = ∑ j : Fin (Fintype.card V), (b.repr yL j) ^ 2 := by
    calc y ⬝ᵥ y = ‖yL‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [yL, dotProduct, sq]
      _ = ‖b.repr yL‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ j, (b.repr yL j) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  have hrepr : ∀ j : Fin (Fintype.card V),
      b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL) j =
        G.normAdjEigenvalue j * b.repr yL j := fun j ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, yL]
    rw [dotProduct_comm, ← G.isSymm_normSymmAdjMatrix.dotProduct_mulVec_comm,
      (normSymmAdjMatrix_basis_eig G j).2.2, dotProduct_smul, smul_eq_mul]
  have hnorm2 : (G.normSymmAdjMatrix *ᵥ y) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) =
      ∑ j : Fin (Fintype.card V), G.normAdjEigenvalue j ^ 2 * (b.repr yL j) ^ 2 := by
    have hT : (Matrix.toEuclideanLin G.normSymmAdjMatrix yL).ofLp = G.normSymmAdjMatrix *ᵥ y := rfl
    calc (G.normSymmAdjMatrix *ᵥ y) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y)
        = ‖Matrix.toEuclideanLin G.normSymmAdjMatrix yL‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [hT, dotProduct, sq]
      _ = ‖b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL)‖ ^ 2 := by
          rw [LinearIsometryEquiv.norm_map]
      _ = ∑ j, G.normAdjEigenvalue j ^ 2 * (b.repr yL j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hrepr j, Real.norm_eq_abs, sq_abs, mul_pow]
  exact ⟨hnorm_y, hnorm2⟩

/-- The two-step random-walk transition matrix `M = (D⁻¹ A)²`. -/
noncomputable def twoStepWalkMatrix : Matrix V V ℝ :=
  G.normWalkMatrix * G.normWalkMatrix

/-- Definitional expansion of `twoStepWalkMatrix`. -/
theorem twoStepWalkMatrix_def :
    twoStepWalkMatrix G = G.normWalkMatrix * G.normWalkMatrix := by rfl

/-- Entry formula `M_{vu} = ∑_{w ∈ N(v) ∩ N(u)} (deg v · deg w)⁻¹` for `twoStepWalkMatrix`. -/
theorem twoStepWalkMatrix_apply_eq_sum_inter [DecidableEq V] (v u : V) :
    twoStepWalkMatrix G v u =
      ∑ w ∈ G.neighborFinset v ∩ G.neighborFinset u,
        ((G.degree v : ℝ) * (G.degree w : ℝ))⁻¹ := by
  rw [twoStepWalkMatrix_def, Matrix.mul_apply]
  have hfilter : ∑ w : V, G.normWalkMatrix v w * G.normWalkMatrix w u =
      ∑ w ∈ Finset.univ.filter (fun w ↦ G.Adj v w ∧ G.Adj w u),
        G.normWalkMatrix v w * G.normWalkMatrix w u := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hw
    by_cases hvw : G.Adj v w
    · simp [hvw, hw hvw]
    · simp [hvw]
  rw [hfilter]
  have hset : (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ G.Adj w u) =
      G.neighborFinset v ∩ G.neighborFinset u := by
    ext w
    simp [G.mem_neighborFinset, G.adj_comm]
  rw [hset]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
  have hwu : G.Adj w u := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).2 |>.symm
  simp only [G.normWalkMatrix_apply, hvw, hwu, ↓reduceIte, mul_inv]

/-- Every entry of `twoStepWalkMatrix G` is nonnegative. -/
theorem twoStepWalkMatrix_nonneg (v u : V) : 0 ≤ twoStepWalkMatrix G v u := by
  rw [twoStepWalkMatrix_def, Matrix.mul_apply]
  refine Finset.sum_nonneg fun w _ ↦ mul_nonneg ?_ ?_ <;>
    · rw [G.normWalkMatrix_apply]; split_ifs <;> positivity

/-- Self-adjointness of `twoStepWalkMatrix G` with respect to `SimpleGraph.degInner`. -/
theorem degInner_twoStepWalkMatrix_comm (f g : V → ℝ) :
    G.degInner (twoStepWalkMatrix G *ᵥ f) g = G.degInner f (twoStepWalkMatrix G *ᵥ g) := by
  rw [twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec f, ← Matrix.mulVec_mulVec g,
    ← G.degInner_normWalkMatrix_comm (G.normWalkMatrix *ᵥ f) g,
    ← G.degInner_normWalkMatrix_comm f (G.normWalkMatrix *ᵥ g)]

/-- Quadratic form `⟨f, Mf⟩ = ∑ w, (deg w)⁻¹ * (∑ v ∈ N(w), f v)²` when `∀ v, deg v > 0`. -/
theorem degInner_twoStepWalkMatrix_self_eq_sum (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    G.degInner f (twoStepWalkMatrix G *ᵥ f) =
      ∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2 := by
  rw [twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec f,
    G.degInner_normWalkMatrix_comm f (G.normWalkMatrix *ᵥ f), G.degInner_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [G.normWalkMatrix_mulVec_apply]
  have hdw : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
  field_simp [hdw]

/-- Nonnegativity of `⟨f, Mf⟩`. -/
theorem degInner_twoStepWalkMatrix_self_nonneg (f : V → ℝ) :
    0 ≤ G.degInner f (twoStepWalkMatrix G *ᵥ f) := by
  rw [twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec f,
    G.degInner_normWalkMatrix_comm f (G.normWalkMatrix *ᵥ f)]
  exact G.degInner_self_nonneg _

/-- Upper bound `⟨f, Mf⟩ ≤ ⟨f, f⟩`. -/
theorem degInner_twoStepWalkMatrix_self_le_degInner (f : V → ℝ) :
    G.degInner f (twoStepWalkMatrix G *ᵥ f) ≤ G.degInner f f := by
  classical
  rw [twoStepWalkMatrix_def,
    ← Matrix.mulVec_mulVec f G.normWalkMatrix G.normWalkMatrix,
    G.degInner_normWalkMatrix_comm f (G.normWalkMatrix *ᵥ f)]
  let y := G.sqrtDegMatrix *ᵥ f
  have h1 : G.degInner (G.normWalkMatrix *ᵥ f) (G.normWalkMatrix *ᵥ f) =
      (G.normSymmAdjMatrix *ᵥ y) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) := by
    rw [G.degInner_eq_dotProduct_sqrtDeg, G.sqrtDegMatrix_mulVec_normWalkMatrix]
  rw [h1, G.degInner_eq_dotProduct_sqrtDeg f f]
  obtain ⟨hnorm, hnorm2⟩ := normSymmAdjMatrix_spectral_quad G y
  rw [hnorm2, hnorm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : G.normAdjEigenvalue j ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (G.abs_normAdjEigenvalue_le_one j)
  exact mul_le_of_le_one_left (sq_nonneg _) hsq

/-- The Rayleigh quotient `RQ(f) := ⟨Mf, f⟩ / ⟨f, f⟩` of `twoStepWalkMatrix G`. -/
noncomputable def twoStepRayleigh (f : V → ℝ) : ℝ :=
  G.degInner (twoStepWalkMatrix G *ᵥ f) f / G.degInner f f

/-- Definitional expansion of `twoStepRayleigh`. -/
theorem twoStepRayleigh_def (f : V → ℝ) :
    twoStepRayleigh G f = G.degInner (twoStepWalkMatrix G *ᵥ f) f / G.degInner f f := by rfl

/-- Explicit vertex-sum formula for `twoStepRayleigh G f` when `∀ v, deg v > 0`. -/
theorem twoStepRayleigh_eq_sum (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    twoStepRayleigh G f =
      (∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2) /
        (∑ w : V, (G.degree w : ℝ) * f w ^ 2) := by
  rw [twoStepRayleigh_def, degInner_twoStepWalkMatrix_comm,
    degInner_twoStepWalkMatrix_self_eq_sum G hdeg, G.degInner_def]
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ by ring

/-- Nonnegativity of `twoStepRayleigh G f`. -/
theorem twoStepRayleigh_nonneg (f : V → ℝ) : 0 ≤ twoStepRayleigh G f := by
  rw [twoStepRayleigh_def, degInner_twoStepWalkMatrix_comm]
  exact div_nonneg (degInner_twoStepWalkMatrix_self_nonneg G f) (G.degInner_self_nonneg f)

/-- Universal upper bound `twoStepRayleigh G f ≤ 1`. -/
theorem twoStepRayleigh_le_one (f : V → ℝ) : twoStepRayleigh G f ≤ 1 := by
  rw [twoStepRayleigh_def, degInner_twoStepWalkMatrix_comm]
  by_cases h0 : G.degInner f f = 0
  · rw [h0, div_zero]; exact zero_le_one
  · exact (div_le_one ((G.degInner_self_nonneg f).lt_of_ne' h0)).mpr
      (degInner_twoStepWalkMatrix_self_le_degInner G f)

/-- Scale invariance of `twoStepRayleigh G` under nonzero scalar multiplication. -/
theorem twoStepRayleigh_smul {c : ℝ} (hc : c ≠ 0) (f : V → ℝ) :
    twoStepRayleigh G (c • f) = twoStepRayleigh G f := by
  rw [twoStepRayleigh_def, twoStepRayleigh_def, Matrix.mulVec_smul,
    G.degInner_smul_left, G.degInner_smul_right, G.degInner_smul_left, G.degInner_smul_right]
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  field_simp [hc2]

/-- On a nonempty graph without isolated vertices, `twoStepRayleigh G 1 = 1`. -/
theorem twoStepRayleigh_one_eq_one [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    twoStepRayleigh G 1 = 1 := by
  rw [twoStepRayleigh_def, twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec (1 : V → ℝ),
    G.normWalkMatrix_mulVec_one hdeg, G.normWalkMatrix_mulVec_one hdeg]
  exact div_self (G.degInner_self_pos_of_ne_zero hdeg one_ne_zero).ne'

end TwoStepWalk

section SecondLargestGap

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The second largest spectral distance from `1` of the normalized Laplacian eigenvalues:
`τ(G) := max_{i ≠ 1} |1 - λᵢ|` (0-indexed over `0 < i.val`). -/
noncomputable def secondLargestSpectralGap : ℝ :=
  if h : 2 ≤ Fintype.card V then
    (((Finset.univ : Finset (Fin (Fintype.card V))).filter fun i ↦ 0 < i.val).image
      fun i ↦ |1 - normLapEigenvalue G i|).max' (by
        refine ⟨|1 - normLapEigenvalue G ⟨1, h⟩|, Finset.mem_image.mpr ⟨⟨1, h⟩, ?_, rfl⟩⟩
        simp)
  else 0

/-- Definitional expansion of `secondLargestSpectralGap`. -/
theorem secondLargestSpectralGap_def :
    secondLargestSpectralGap G =
      if h : 2 ≤ Fintype.card V then
        (((Finset.univ : Finset (Fin (Fintype.card V))).filter fun i ↦ 0 < i.val).image
          fun i ↦ |1 - normLapEigenvalue G i|).max' (by
            refine ⟨|1 - normLapEigenvalue G ⟨1, h⟩|, Finset.mem_image.mpr ⟨⟨1, h⟩, ?_, rfl⟩⟩
            simp)
      else 0 := by rfl

/-- Nonnegativity of `secondLargestSpectralGap`. -/
theorem secondLargestSpectralGap_nonneg : 0 ≤ secondLargestSpectralGap G := by
  rw [secondLargestSpectralGap_def]
  split_ifs with h
  · let s : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ 0 < i.val
    obtain ⟨i, _, hi⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (s.image fun i ↦ |1 - normLapEigenvalue G i|) _)
    rw [← hi]; exact abs_nonneg _
  · exact le_rfl

/-- Every non-trivial eigenvalue `λᵢ` (`0 < i.val`) satisfies `|1 - λᵢ| ≤ τ(G)`. -/
theorem abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap
    {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    |1 - normLapEigenvalue G i| ≤ secondLargestSpectralGap G := by
  have hcard : 2 ≤ Fintype.card V := by have := i.2; omega
  simp only [secondLargestSpectralGap_def, hcard, ↓reduceDIte]
  let s : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun j ↦ 0 < j.val
  have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  exact Finset.le_max' (s.image fun j ↦ |1 - normLapEigenvalue G j|) _
    (Finset.mem_image_of_mem _ hmem)

/-- When `2 ≤ Fintype.card V`, some `i` with `0 < i.val` attains `|1 - λᵢ| = τ(G)`. -/
theorem exists_abs_one_sub_normLapEigenvalue_eq_secondLargestSpectralGap
    (hcard : 2 ≤ Fintype.card V) :
    ∃ i : Fin (Fintype.card V), 0 < i.val ∧
      |1 - normLapEigenvalue G i| = secondLargestSpectralGap G := by
  simp only [secondLargestSpectralGap_def, hcard, ↓reduceDIte]
  let s : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ 0 < i.val
  obtain ⟨i, hi, heq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (s.image fun i ↦ |1 - normLapEigenvalue G i|) _)
  exact ⟨i, (Finset.mem_filter.mp hi).2, heq⟩

/-- Universal upper bound `secondLargestSpectralGap G ≤ 1`. -/
theorem secondLargestSpectralGap_le_one : secondLargestSpectralGap G ≤ 1 := by
  rw [secondLargestSpectralGap_def]
  split_ifs with h
  · let s : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ 0 < i.val
    obtain ⟨i, _, hi⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (s.image fun i ↦ |1 - normLapEigenvalue G i|) _)
    rw [← hi, normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel]
    exact G.abs_normAdjEigenvalue_le_one i
  · exact zero_le_one

/-- Lower bound `1 / (n - 1) ≤ τ(G)` on any nonempty graph without isolated vertices. -/
theorem inv_card_sub_one_le_secondLargestSpectralGap [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (1 : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ secondLargestSpectralGap G := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.erase i₀, (normLapEigenvalue G i - 1) = 1 := by
    have h1 := sum_normLapEigenvalue_eq_card G hdeg
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      normLapEigenvalue_zero_eq_zero G, zero_add] at h1
    have hcard_er : (Finset.univ.erase i₀).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hsub : ∑ i ∈ Finset.univ.erase i₀, (normLapEigenvalue G i - 1) =
        (∑ i ∈ Finset.univ.erase i₀, normLapEigenvalue G i) -
          ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) :=
      Finset.sum_sub_distrib (f := fun i ↦ normLapEigenvalue G i) (g := fun _ ↦ (1 : ℝ))
    rw [hsub, h1]
    simp only [Finset.sum_const, hcard_er, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    ring
  have hle : (1 : ℝ) ≤ ((Fintype.card V : ℝ) - 1) * secondLargestSpectralGap G := by
    calc (1 : ℝ) = |∑ i ∈ Finset.univ.erase i₀, (normLapEigenvalue G i - 1)| := by
          rw [hsum, abs_one]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, |normLapEigenvalue G i - 1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.univ.erase i₀, secondLargestSpectralGap G := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦
            (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          rw [abs_sub_comm]
          exact abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap G hpos
      _ = ((Fintype.card V : ℝ) - 1) * secondLargestSpectralGap G := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hcard
    linarith
  exact (div_le_iff₀ hden).mpr (by linarith)

/-- Courant–Fischer upper bound: for every `f` with `⟨f, 1⟩ = 0`, `RQ(f) ≤ τ(G)²`. -/
theorem twoStepRayleigh_le_sq_secondLargestSpectralGap [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) {f : V → ℝ} (hf1 : G.degInner f 1 = 0) :
    twoStepRayleigh G f ≤ secondLargestSpectralGap G ^ 2 := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  by_cases hf0 : f = 0
  · subst hf0; simp [twoStepRayleigh_def, sq_nonneg]
  have hff_pos : 0 < G.degInner f f := G.degInner_self_pos_of_ne_zero hdeg hf0
  by_cases hconn : G.Connected
  · rw [twoStepRayleigh_def, degInner_twoStepWalkMatrix_comm]
    refine (div_le_iff₀ hff_pos).mpr ?_
    let y := G.sqrtDegMatrix *ᵥ f
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
    let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
    let j₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    have hb0 : ∃ c : ℝ, c ≠ 0 ∧ (⇑(b j₀) : V → ℝ) = fun u ↦ c * Real.sqrt (G.degree u) := by
      have hb0_eig : G.normLapMatrix *ᵥ ⇑(b j₀) = 0 := by
        have hev := (normSymmAdjMatrix_basis_eig G j₀).2.2
        rw [G.normAdjEigenvalue_zero_eq_one, one_smul] at hev
        rw [G.normLapMatrix_eq_one_sub_normSymmAdjMatrix, Matrix.sub_mulVec, Matrix.one_mulVec,
          hev, sub_self]
      have hedge := (G.normLapMatrix_mulVec_eq_zero_iff _).mp hb0_eig
      have hb0_const : ∀ u v : V,
          (⇑(b j₀)) u / Real.sqrt (G.degree u) = (⇑(b j₀)) v / Real.sqrt (G.degree v) := by
        intro u v; obtain ⟨p⟩ := hconn u v
        induction p with
        | nil => rfl
        | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
      obtain ⟨v₀⟩ := ‹Nonempty V›
      refine ⟨(⇑(b j₀)) v₀ / Real.sqrt (G.degree v₀), fun hc0 ↦ ?_, funext fun u ↦ ?_⟩
      · have hzero : b j₀ = 0 := by
          ext u
          exact (div_eq_zero_iff.mp ((hb0_const u v₀).trans hc0)).resolve_right
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))).ne'
        exact b.orthonormal.ne_zero j₀ hzero
      · exact (div_eq_iff (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))).ne').mp
          (hb0_const u v₀)
    obtain ⟨c, _, hb0_eq⟩ := hb0
    have hrepr0 : b.repr yL j₀ = 0 := by
      rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change y ⬝ᵥ ⇑(b j₀) = 0
      have hdot : y ⬝ᵥ ⇑(b j₀) = c * G.degInner f 1 := by
        rw [G.degInner_def, Finset.mul_sum]
        simp only [dotProduct, y, G.sqrtDegMatrix_mulVec_apply, hb0_eq]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Pi.one_apply, mul_one]
        conv_rhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg (G.degree u))]
        ring
      rw [hdot, hf1, mul_zero]
    have h1 : G.degInner (G.normWalkMatrix *ᵥ f) (G.normWalkMatrix *ᵥ f) =
        (G.normSymmAdjMatrix *ᵥ y) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) := by
      rw [G.degInner_eq_dotProduct_sqrtDeg, G.sqrtDegMatrix_mulVec_normWalkMatrix]
    have hnorm2 : (G.normSymmAdjMatrix *ᵥ y) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) =
        ∑ j : Fin (Fintype.card V), G.normAdjEigenvalue j ^ 2 * (b.repr yL j) ^ 2 := by
      have hT : (Matrix.toEuclideanLin G.normSymmAdjMatrix yL).ofLp =
          G.normSymmAdjMatrix *ᵥ y := rfl
      calc (G.normSymmAdjMatrix *ᵥ y) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y)
          = ‖Matrix.toEuclideanLin G.normSymmAdjMatrix yL‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [hT, dotProduct, sq]
        _ = ‖b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL)‖ ^ 2 := by
            rw [LinearIsometryEquiv.norm_map]
        _ = ∑ j, G.normAdjEigenvalue j ^ 2 * (b.repr yL j) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hrepr : b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL) j =
                G.normAdjEigenvalue j * b.repr yL j := by
              rw [b.repr_apply_apply, b.repr_apply_apply]
              simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
                Matrix.toLpLin_apply, yL]
              rw [dotProduct_comm, ← G.isSymm_normSymmAdjMatrix.dotProduct_mulVec_comm,
                (normSymmAdjMatrix_basis_eig G j).2.2, dotProduct_smul, smul_eq_mul]
            rw [hrepr, Real.norm_eq_abs, sq_abs, mul_pow]
    obtain ⟨hnorm, _⟩ := normSymmAdjMatrix_spectral_quad G y
    rw [twoStepWalkMatrix_def,
      ← Matrix.mulVec_mulVec f G.normWalkMatrix G.normWalkMatrix,
      G.degInner_normWalkMatrix_comm f (G.normWalkMatrix *ᵥ f),
      h1, hnorm2, G.degInner_eq_dotProduct_sqrtDeg f f, hnorm,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hrepr0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    have hle := abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap G hj_pos
    rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel] at hle
    have hsq : G.normAdjEigenvalue j ^ 2 ≤ secondLargestSpectralGap G ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · have hμ1 : G.normAdjEigenvalue ⟨1, hcard⟩ = 1 :=
      (G.normAdjEigenvalue_one_eq_one_iff hcard).mpr hconn
    have htau1 : secondLargestSpectralGap G = 1 := by
      refine le_antisymm (secondLargestSpectralGap_le_one G) ?_
      have hge := abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap G
        (i := ⟨1, hcard⟩) (by simp)
      rwa [normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel, hμ1, abs_one] at hge
    rw [htau1, one_pow]
    exact twoStepRayleigh_le_one G f

/-- Courant–Fischer attainment: some nonzero `f` with `⟨f, 1⟩ = 0` achieves `RQ(f) = τ(G)²`. -/
theorem exists_degInner_one_eq_zero_twoStepRayleigh_eq [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    ∃ f : V → ℝ, f ≠ 0 ∧ G.degInner f 1 = 0 ∧
      twoStepRayleigh G f = secondLargestSpectralGap G ^ 2 := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  by_cases hconn : G.Connected
  · obtain ⟨i, hi_pos, hi_eq⟩ :=
      exists_abs_one_sub_normLapEigenvalue_eq_secondLargestSpectralGap G hcard
    obtain ⟨f, hnorm, hf1, heig⟩ :=
      G.exists_normWalkMatrix_eigenvector_of_connected hconn hcard hi_pos
    have hf0 : f ≠ 0 := fun h0 ↦ by
      rw [h0, G.degNorm_zero] at hnorm; exact zero_ne_one hnorm
    have hff : G.degInner f f = 1 := by
      rw [← G.degNorm_sq, hnorm, one_pow]
    refine ⟨f, hf0, hf1, ?_⟩
    rw [twoStepRayleigh_def, twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec f, heig,
      Matrix.mulVec_smul, heig, smul_smul, G.degInner_smul_left, hff, mul_one, div_one,
      ← sq, ← sq_abs, ← hi_eq, normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel]
  · obtain ⟨S, hSne, hSn, hcut⟩ := G.exists_edgeCutCount_eq_zero_of_not_connected hconn
    have hSc_ne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hSn (by
      ext x
      have hx := Finset.notMem_empty x
      rw [← h0, Finset.mem_compl] at hx
      exact iff_of_true (not_not.mp hx) (Finset.mem_univ x))
    let a : ℝ := G.vol S
    let b : ℝ := G.vol Sᶜ
    have ha_pos : 0 < a := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSne)
    have hb_pos : 0 < b := Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hSc_ne)
    let f : V → ℝ := fun v ↦ if v ∈ S then b else -a
    have hf0 : f ≠ 0 := by
      obtain ⟨u, hu⟩ := hSne
      exact fun h0 ↦ hb_pos.ne' (by simpa [f, hu] using congrFun h0 u)
    have hf1 : G.degInner f 1 = 0 := by
      rw [G.degInner_def, ← Finset.sum_add_sum_compl S]
      have h1 : ∑ v ∈ S, f v * (1 : V → ℝ) v * (G.degree v : ℝ) = b * a := by
        rw [show (∑ v ∈ S, f v * (1 : V → ℝ) v * (G.degree v : ℝ)) =
            ∑ v ∈ S, b * (G.degree v : ℝ) from
          Finset.sum_congr rfl fun v hv ↦ by simp [f, hv], ← Finset.mul_sum, ← Nat.cast_sum,
          ← G.vol_def]
      have h2 : ∑ v ∈ Sᶜ, f v * (1 : V → ℝ) v * (G.degree v : ℝ) = -a * b := by
        rw [show (∑ v ∈ Sᶜ, f v * (1 : V → ℝ) v * (G.degree v : ℝ)) =
            ∑ v ∈ Sᶜ, (-a) * (G.degree v : ℝ) from
          Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv],
          ← Finset.mul_sum, ← Nat.cast_sum, ← G.vol_def]
      rw [h1, h2]; ring
    have heig : G.normWalkMatrix *ᵥ f = f := by
      ext u
      rw [G.normWalkMatrix_mulVec_apply]
      have hdu : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg u).ne'
      by_cases hu : u ∈ S
      · have hnbr : ∀ v ∈ G.neighborFinset u, f v = b := fun v hv ↦ by
          have hvS : v ∈ S := by
            by_contra hvS
            rw [G.edgeCutCount_eq_card_filter, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff] at hcut
            exact hcut (Finset.mem_univ (u, v)) ⟨hu, hvS, (G.mem_neighborFinset u v).mp hv⟩
          simp [f, hvS]
        rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree,
          nsmul_eq_mul, inv_mul_cancel_left₀ hdu]
        simp [f, hu]
      · have hnbr : ∀ v ∈ G.neighborFinset u, f v = -a := fun v hv ↦ by
          have hvS : v ∉ S := fun hvS ↦ by
            rw [G.edgeCutCount_eq_card_filter, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff] at hcut
            exact hcut (Finset.mem_univ (v, u))
              ⟨hvS, hu, ((G.mem_neighborFinset u v).mp hv).symm⟩
          simp [f, hvS]
        rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree,
          nsmul_eq_mul, inv_mul_cancel_left₀ hdu]
        simp [f, hu]
    have hμ1 : G.normAdjEigenvalue ⟨1, hcard⟩ = 1 :=
      (G.normAdjEigenvalue_one_eq_one_iff hcard).mpr hconn
    have htau1 : secondLargestSpectralGap G = 1 := by
      refine le_antisymm (secondLargestSpectralGap_le_one G) ?_
      have hge := abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap G
        (i := ⟨1, hcard⟩) (by simp)
      rwa [normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel, hμ1, abs_one] at hge
    refine ⟨f, hf0, hf1, ?_⟩
    rw [twoStepRayleigh_def, twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec f, heig, heig,
      div_self (G.degInner_self_pos_of_ne_zero hdeg hf0).ne', htau1, one_pow]

end SecondLargestGap

section CutAndTwoStepDefinitions

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The set `E(U, S)` of edges with one endpoint in `U` and one endpoint in `S`. -/
def edgeFinsetBetween [DecidableEq V] (U S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ U, ∃ s ∈ S, s(u, s) = e

/-- Definitional expansion of `edgeFinsetBetween`. -/
theorem edgeFinsetBetween_def [DecidableEq V] (U S : Finset V) :
    edgeFinsetBetween G U S = G.edgeFinset.filter fun e ↦ ∃ u ∈ U, ∃ s ∈ S, s(u, s) = e := by rfl

/-- The cardinality `e(U, S) := |E(U, S)|`. -/
def edgeCountBetween [DecidableEq V] (U S : Finset V) : ℕ :=
  (edgeFinsetBetween G U S).card

/-- Definitional expansion of `edgeCountBetween`. -/
theorem edgeCountBetween_def [DecidableEq V] (U S : Finset V) :
    edgeCountBetween G U S = (edgeFinsetBetween G U S).card := by rfl

/-- Symmetry `edgeFinsetBetween G U S = edgeFinsetBetween G S U`. -/
theorem edgeFinsetBetween_comm [DecidableEq V] (U S : Finset V) :
    edgeFinsetBetween G U S = edgeFinsetBetween G S U := by
  ext e
  simp only [edgeFinsetBetween_def, Finset.mem_filter]
  exact and_congr_right' ⟨fun ⟨u, hu, s, hs, h⟩ ↦ ⟨s, hs, u, hu, (Sym2.eq_swap.trans h)⟩,
    fun ⟨s, hs, u, hu, h⟩ ↦ ⟨u, hu, s, hs, (Sym2.eq_swap.trans h)⟩⟩

/-- Symmetry `edgeCountBetween G U S = edgeCountBetween G S U`. -/
theorem edgeCountBetween_comm [DecidableEq V] (U S : Finset V) :
    edgeCountBetween G U S = edgeCountBetween G S U := by
  rw [edgeCountBetween_def, edgeFinsetBetween_comm, ← edgeCountBetween_def]

@[simp, grind =]
theorem edgeCountBetween_empty_left [DecidableEq V] (S : Finset V) :
    edgeCountBetween G ∅ S = 0 := by
  simp [edgeCountBetween_def, edgeFinsetBetween_def]

@[simp, grind =]
theorem edgeCountBetween_empty_right [DecidableEq V] (U : Finset V) :
    edgeCountBetween G U ∅ = 0 := by
  rw [edgeCountBetween_comm, edgeCountBetween_empty_left]

/-- For a singleton `{w}`, `e({w}, S) = e(w, S) = G.degreeIn S w`. -/
@[simp, grind =]
theorem edgeCountBetween_singleton_left [DecidableEq V] (w : V) (S : Finset V) :
    edgeCountBetween G {w} S = G.degreeIn S w := by
  rw [edgeCountBetween_def, edgeFinsetBetween_def, G.degreeIn_def, G.neighborFinsetIn_def]
  refine (Finset.card_bij (fun s _ ↦ s(w, s)) ?_ ?_ ?_).symm
  · intro s hs
    obtain ⟨hsS, hadj⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj,
      w, Finset.mem_singleton_self w, s, hsS, rfl⟩
  · intro s₁ hs₁ s₂ hs₂ h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (G.ne_of_adj (Finset.mem_filter.mp hs₂).2)
  · intro e he
    obtain ⟨heG, u, hu, s, hsS, rfl⟩ := Finset.mem_filter.mp he
    have hu' : u = w := Finset.mem_singleton.mp hu
    subst hu'
    exact ⟨s, Finset.mem_filter.mpr ⟨hsS, G.mem_edgeFinset.mp heG⟩, rfl⟩

/-- `edgeCountBetween G S Sᶜ` coincides with `G.edgeCutCount S`. -/
@[simp, grind =]
theorem edgeCountBetween_compl [DecidableEq V] (S : Finset V) :
    edgeCountBetween G S Sᶜ = G.edgeCutCount S := by
  rw [edgeCountBetween_def, edgeFinsetBetween_def, G.edgeCutCount_eq_card_filter]
  refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
  · intro p hp
    obtain ⟨hpS, hpSc, hadj⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr
      ⟨G.mem_edgeFinset.mpr hadj, p.1, hpS, p.2, Finset.mem_compl.mpr hpSc, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ h
    obtain ⟨hp₁S, hp₁Sc, _⟩ := (Finset.mem_filter.mp hp₁).2
    obtain ⟨hp₂S, hp₂Sc, _⟩ := (Finset.mem_filter.mp hp₂).2
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact False.elim (hp₂Sc (h1 ▸ hp₁S))
  · intro e he
    obtain ⟨heG, u, hu, s, hs, rfl⟩ := Finset.mem_filter.mp he
    exact ⟨(u, s), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hu, Finset.mem_compl.mp hs, G.mem_edgeFinset.mp heG⟩, rfl⟩

/-- For disjoint subsets `S₁, S₂`, `e(S₁, S₂) = ∑ u ∈ S₁, G.degreeIn S₂ u`. -/
theorem edgeCountBetween_eq_sum_degreeIn_of_disjoint [DecidableEq V]
    {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    edgeCountBetween G S₁ S₂ = ∑ u ∈ S₁, G.degreeIn S₂ u := by
  rw [edgeCountBetween_def, edgeFinsetBetween_def]
  have hbi : (G.edgeFinset.filter fun e ↦ ∃ u ∈ S₁, ∃ s ∈ S₂, s(u, s) = e) =
      S₁.biUnion fun u ↦ (G.neighborFinsetIn S₂ u).map
        ⟨fun s ↦ s(u, s), fun _ _ h ↦ (Sym2.eq_iff.mp h).elim
          (fun h' ↦ h'.2) (fun h' ↦ h'.2.trans h'.1)⟩ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map, G.mem_neighborFinsetIn]
    constructor
    · rintro ⟨heG, u, hu, s, hs, rfl⟩
      exact ⟨u, hu, s, ⟨hs, G.mem_edgeFinset.mp heG⟩, rfl⟩
    · rintro ⟨u, hu, s, ⟨hs, hadj⟩, rfl⟩
      exact ⟨G.mem_edgeFinset.mpr hadj, u, hu, s, hs, rfl⟩
  rw [hbi, Finset.card_biUnion]
  · simp_rw [G.degreeIn_def]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.card_map _
  · intro u₁ hu₁ u₂ hu₂ hne
    simp only [Function.onFun, Finset.disjoint_left]
    rintro e he₁ he₂
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_map.mp he₁
    obtain ⟨s₂, hs₂, h⟩ := Finset.mem_map.mp he₂
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne h1.symm
    · exact Finset.disjoint_left.mp hdisj hu₁ (h2 ▸ (G.mem_neighborFinsetIn.mp hs₂).1)

/-- For disjoint `S₁, S₂`, `2 * e(S₁, S₂) = ∑ u ∈ S₁, e(u, S₂) + ∑ v ∈ S₂, e(v, S₁)`. -/
theorem two_mul_edgeCountBetween_of_disjoint [DecidableEq V]
    {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    2 * edgeCountBetween G S₁ S₂ = (∑ u ∈ S₁, G.degreeIn S₂ u) + ∑ v ∈ S₂, G.degreeIn S₁ v := by
  have h1 := edgeCountBetween_eq_sum_degreeIn_of_disjoint G hdisj
  have h2 := (edgeCountBetween_comm G S₁ S₂).trans
    (edgeCountBetween_eq_sum_degreeIn_of_disjoint G hdisj.symm)
  omega

/-- Upper bound `edgeCountBetween G S₁ S₂ ≤ G.vol S₁` for disjoint `S₁, S₂`. -/
theorem edgeCountBetween_le_vol_left [DecidableEq V]
    {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    edgeCountBetween G S₁ S₂ ≤ G.vol S₁ := by
  rw [edgeCountBetween_eq_sum_degreeIn_of_disjoint G hdisj, G.vol_def]
  exact Finset.sum_le_sum fun u _ ↦
    (G.degreeIn_mono_set (Finset.subset_univ S₂) u).trans_eq (G.degreeIn_univ u)

/-- Sum of `G.degreeIn S w` over all `w : V` equals `G.vol S`. -/
theorem sum_degreeIn_eq_vol (S : Finset V) : ∑ w : V, G.degreeIn S w = G.vol S := by
  classical
  rw [G.vol_def]
  simp_rw [G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_filter,
    ← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hsum1 : (∑ x : V, if G.Adj x u then (1 : ℕ) else 0) =
      ∑ x ∈ G.neighborFinset u, 1 := by
    rw [← Finset.sum_filter]
    congr 1; ext x; simp [G.mem_neighborFinset, G.adj_comm]
  rw [hsum1, Finset.sum_const, smul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]

/-- Complement identity `G.degreeIn Sᶜ w = G.degree w - G.degreeIn S w`. -/
theorem degreeIn_compl [DecidableEq V] (S : Finset V) (w : V) :
    G.degreeIn Sᶜ w = G.degree w - G.degreeIn S w := by
  have hsum : G.degreeIn S w + G.degreeIn Sᶜ w = G.degree w := by
    rw [G.degreeIn_def, G.degreeIn_def, G.neighborFinsetIn_def, G.neighborFinsetIn_def,
      Finset.card_filter, Finset.card_filter, Finset.sum_add_sum_compl,
      ← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext i; simp [G.mem_neighborFinset]
  omega

/-- Open neighborhood characterization `w ∈ G.finsetNeighborFinset S ↔ 0 < G.degreeIn S w`. -/
theorem mem_finsetNeighborFinset_iff_degreeIn_pos [DecidableEq V] {S : Finset V} {w : V} :
    w ∈ G.finsetNeighborFinset S ↔ 0 < G.degreeIn S w := by
  rw [G.mem_finsetNeighborFinset, G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, G.adj_comm]

/-- Sum of `G.degreeIn S w` over `w ∈ G.finsetNeighborFinset S` equals `G.vol S`. -/
theorem sum_finsetNeighborFinset_degreeIn_eq_vol [DecidableEq V] (S : Finset V) :
    ∑ w ∈ G.finsetNeighborFinset S, G.degreeIn S w = G.vol S := by
  rw [← sum_degreeIn_eq_vol G S]
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
  exact Nat.eq_zero_of_not_pos ((mem_finsetNeighborFinset_iff_degreeIn_pos G).not.mp hw)

end CutAndTwoStepDefinitions

section DualCheegerPairs

/-- Disjoint nonempty pairs `(S₁, S₂)` defining partitions `V = S₁ ⊔ S₂ ⊔ S₃` in `h̄(G)`. -/
def dualCheegerPairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V × Finset V) :=
  (Finset.univ : Finset (Finset V × Finset V)).filter fun p ↦
    p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2

/-- Definitional expansion of `dualCheegerPairs`. -/
theorem dualCheegerPairs_def (V : Type*) [Fintype V] [DecidableEq V] :
    dualCheegerPairs V =
      (Finset.univ : Finset (Finset V × Finset V)).filter fun p ↦
        p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 := by rfl

@[simp, grind =]
theorem mem_dualCheegerPairs {V : Type*} [Fintype V] [DecidableEq V] {p : Finset V × Finset V} :
    p ∈ dualCheegerPairs V ↔ p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 := by
  simp [dualCheegerPairs_def]

/-- On a graph with `2 ≤ Fintype.card V`, `dualCheegerPairs V` is nonempty. -/
theorem dualCheegerPairs_nonempty (V : Type*) [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) :
    (dualCheegerPairs V).Nonempty := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  exact ⟨({u}, {v}), (mem_dualCheegerPairs).mpr
    ⟨Finset.singleton_nonempty u, Finset.singleton_nonempty v, Finset.disjoint_singleton.mpr huv⟩⟩

end DualCheegerPairs

section DualAndTwoStepCheeger

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Dual Cheeger constant `h̄(G) := max_{S₁, S₂ ≠ ∅, disjoint} 2 e(S₁, S₂) / (vol S₁ + vol S₂)`. -/
noncomputable def dualCheegerConstant [DecidableEq V] : ℝ :=
  have : Decidable (dualCheegerPairs V).Nonempty := Classical.propDecidable _
  if h : (dualCheegerPairs V).Nonempty then
    ((dualCheegerPairs V).image fun p ↦
      (2 * (edgeCountBetween G p.1 p.2 : ℝ)) / ((G.vol p.1 : ℝ) + (G.vol p.2 : ℝ))).max'
      (h.image _)
  else 0

/-- Definitional expansion of `dualCheegerConstant`. -/
theorem dualCheegerConstant_def [DecidableEq V] :
    dualCheegerConstant G =
      if h : (dualCheegerPairs V).Nonempty then
        ((dualCheegerPairs V).image fun p ↦
          (2 * (edgeCountBetween G p.1 p.2 : ℝ)) / ((G.vol p.1 : ℝ) + (G.vol p.2 : ℝ))).max'
          (h.image _)
      else 0 := by
  unfold dualCheegerConstant
  split_ifs <;> rfl

/-- Nonnegativity of `dualCheegerConstant`. -/
theorem dualCheegerConstant_nonneg [DecidableEq V] : 0 ≤ dualCheegerConstant G := by
  rw [dualCheegerConstant_def]
  split_ifs with h
  · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.max'_mem
      ((dualCheegerPairs V).image fun p ↦
        (2 * (edgeCountBetween G p.1 p.2 : ℝ)) / ((G.vol p.1 : ℝ) + (G.vol p.2 : ℝ))) _)
    rw [← hp]; positivity
  · exact le_rfl

/-- Upper bound `dualCheegerConstant G ≤ 1`. -/
theorem dualCheegerConstant_le_one [DecidableEq V] : dualCheegerConstant G ≤ 1 := by
  rw [dualCheegerConstant_def]
  split_ifs with h
  · obtain ⟨p, hp_mem, hp⟩ := Finset.mem_image.mp (Finset.max'_mem
      ((dualCheegerPairs V).image fun p ↦
        (2 * (edgeCountBetween G p.1 p.2 : ℝ)) / ((G.vol p.1 : ℝ) + (G.vol p.2 : ℝ))) _)
    rw [← hp]
    obtain ⟨_, _, hdisj⟩ := (mem_dualCheegerPairs).mp hp_mem
    have hle1 : edgeCountBetween G p.1 p.2 ≤ G.vol p.1 := edgeCountBetween_le_vol_left G hdisj
    have hle2 : edgeCountBetween G p.1 p.2 ≤ G.vol p.2 :=
      edgeCountBetween_comm G p.1 p.2 ▸ edgeCountBetween_le_vol_left G hdisj.symm
    by_cases hden : (G.vol p.1 : ℝ) + (G.vol p.2 : ℝ) = 0
    · rw [hden, div_zero]; exact zero_le_one
    · have hpos : 0 < (G.vol p.1 : ℝ) + (G.vol p.2 : ℝ) :=
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).lt_of_ne' hden
      rw [div_le_one hpos]
      exact_mod_cast (by omega : 2 * edgeCountBetween G p.1 p.2 ≤ G.vol p.1 + G.vol p.2)
  · exact zero_le_one

/-- Positivity `0 < dualCheegerConstant G` on any nonempty graph without isolated vertices. -/
theorem dualCheegerConstant_pos [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    0 < dualCheegerConstant G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg v₀
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hadj : G.Adj v₀ w := (G.mem_neighborFinset v₀ w).mp hw
  have hmem : ({v₀}, {w}) ∈ dualCheegerPairs V := (mem_dualCheegerPairs).mpr
    ⟨Finset.singleton_nonempty v₀, Finset.singleton_nonempty w,
      Finset.disjoint_singleton.mpr hadj.ne⟩
  have hne : (dualCheegerPairs V).Nonempty := ⟨({v₀}, {w}), hmem⟩
  simp only [dualCheegerConstant_def, hne, ↓reduceDIte]
  refine lt_of_lt_of_le ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hmem))
  have he : edgeCountBetween G {v₀} {w} = 1 := by
    rw [edgeCountBetween_singleton_left, G.degreeIn_def, G.neighborFinsetIn_def]
    have hfilt : ({w} : Finset V).filter (G.Adj v₀) = {w} :=
      Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ hadj
    rw [hfilt, Finset.card_singleton]
  rw [he]
  have hd1 : (0 : ℝ) < G.vol {v₀} := Nat.cast_pos.mpr (by simpa using hdeg v₀)
  have hd2 : (0 : ℝ) < G.vol {w} := Nat.cast_pos.mpr (by simpa using hdeg w)
  positivity

/-- Every disjoint nonempty pair `(S₁, S₂)` bounds `2 e(S₁, S₂) / (vol S₁ + vol S₂) ≤ h̄(G)`. -/
theorem two_mul_edgeCountBetween_div_le_dualCheegerConstant [DecidableEq V] {S₁ S₂ : Finset V}
    (h1 : S₁.Nonempty) (h2 : S₂.Nonempty) (hdisj : Disjoint S₁ S₂) :
    (2 * (edgeCountBetween G S₁ S₂ : ℝ)) / ((G.vol S₁ : ℝ) + (G.vol S₂ : ℝ)) ≤
      dualCheegerConstant G := by
  have hmem : (S₁, S₂) ∈ dualCheegerPairs V := (mem_dualCheegerPairs).mpr ⟨h1, h2, hdisj⟩
  have hne : (dualCheegerPairs V).Nonempty := ⟨(S₁, S₂), hmem⟩
  simp only [dualCheegerConstant_def, hne, ↓reduceDIte]
  let img := (dualCheegerPairs V).image fun p ↦
    (2 * (edgeCountBetween G p.1 p.2 : ℝ)) / ((G.vol p.1 : ℝ) + (G.vol p.2 : ℝ))
  exact Finset.le_max' img _ (Finset.mem_image_of_mem _ hmem)

/-- Attainment of `dualCheegerConstant G` whenever `2 ≤ Fintype.card V`. -/
theorem exists_dualCheegerPairs_eq [DecidableEq V] (hcard : 2 ≤ Fintype.card V) :
    ∃ p ∈ dualCheegerPairs V,
      (2 * (edgeCountBetween G p.1 p.2 : ℝ)) / ((G.vol p.1 : ℝ) + (G.vol p.2 : ℝ)) =
        dualCheegerConstant G := by
  have hne := dualCheegerPairs_nonempty V hcard
  simp only [dualCheegerConstant_def, hne, ↓reduceDIte]
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (Finset.max'_mem
    ((dualCheegerPairs V).image fun p ↦
      (2 * (edgeCountBetween G p.1 p.2 : ℝ)) / ((G.vol p.1 : ℝ) + (G.vol p.2 : ℝ))) _)
  exact ⟨p, hp, heq⟩

/-- Combined Cheeger constant `ĥ(G) := min {h(G), 1 - h̄(G)}`. -/
noncomputable def combinedCheegerConstant [DecidableEq V] : ℝ :=
  min G.cheegerConstant (1 - dualCheegerConstant G)

/-- Definitional expansion of `combinedCheegerConstant`. -/
theorem combinedCheegerConstant_def [DecidableEq V] :
    combinedCheegerConstant G = min G.cheegerConstant (1 - dualCheegerConstant G) := by rfl

/-- Nonnegativity of `combinedCheegerConstant`. -/
theorem combinedCheegerConstant_nonneg [DecidableEq V] : 0 ≤ combinedCheegerConstant G := by
  exact le_min G.cheegerConstant_nonneg (sub_nonneg.mpr (dualCheegerConstant_le_one G))

/-- Upper bound `combinedCheegerConstant G ≤ 1`. -/
theorem combinedCheegerConstant_le_one [DecidableEq V] : combinedCheegerConstant G ≤ 1 := by
  exact (min_le_left _ _).trans G.cheegerConstant_le_one

/-- The two-step expansion `h̃(S) := (vol S)⁻¹ * ∑_{w ∈ V} e(w, S)² / deg w`. -/
noncomputable def twoStepExpansion (S : Finset V) : ℝ :=
  (1 / (G.vol S : ℝ)) * ∑ w : V, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ))

/-- Definitional expansion of `twoStepExpansion`. -/
theorem twoStepExpansion_def (S : Finset V) :
    twoStepExpansion G S =
      (1 / (G.vol S : ℝ)) * ∑ w : V, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) := by rfl

/-- Equivalent sum over `w ∈ G.finsetNeighborFinset S` for `twoStepExpansion G S`. -/
theorem twoStepExpansion_eq_sum_finsetNeighborFinset [DecidableEq V] (S : Finset V) :
    twoStepExpansion G S =
      (1 / (G.vol S : ℝ)) *
        ∑ w ∈ G.finsetNeighborFinset S, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) := by
  rw [twoStepExpansion_def]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
  have h0 : G.degreeIn S w = 0 :=
    Nat.eq_zero_of_not_pos ((mem_finsetNeighborFinset_iff_degreeIn_pos G).not.mp hw)
  simp [h0]

/-- Nonnegativity of `twoStepExpansion G S`. -/
theorem twoStepExpansion_nonneg (S : Finset V) : 0 ≤ twoStepExpansion G S := by
  rw [twoStepExpansion_def]
  positivity

/-- For any nonempty `S`, `h̃(S) = RQ(𝟙_S)`. -/
theorem twoStepExpansion_eq_twoStepRayleigh_indicator (hdeg : ∀ v : V, 0 < G.degree v)
    (S : Finset V) :
    twoStepExpansion G S = twoStepRayleigh G (Set.indicator (↑S : Set V) (1 : V → ℝ)) := by
  classical
  rw [twoStepExpansion_def, twoStepRayleigh_eq_sum G hdeg]
  have hnum : (∑ w : V, (G.degree w : ℝ)⁻¹ *
      (∑ v ∈ G.neighborFinset w, Set.indicator (↑S : Set V) (1 : V → ℝ) v) ^ 2) =
      ∑ w : V, ((G.degreeIn S w : ℝ) ^ 2 / (G.degree w : ℝ)) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hsum : (∑ v ∈ G.neighborFinset w, Set.indicator (↑S : Set V) (1 : V → ℝ) v) =
        (G.degreeIn S w : ℝ) := by
      rw [G.degreeIn_def, G.neighborFinsetIn_eq_inter, Finset.card_eq_sum_ones, Nat.cast_sum]
      have hfilt : (G.neighborFinset w).filter (· ∈ S) = G.neighborFinset w ∩ S := by
        ext v; simp [Finset.mem_inter]
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ S <;> simp [hv]
    rw [hsum, div_eq_inv_mul]
  have hden : (∑ w : V, (G.degree w : ℝ) *
      (Set.indicator (↑S : Set V) (1 : V → ℝ) w) ^ 2) = (G.vol S : ℝ) := by
    rw [G.vol_def, Nat.cast_sum]
    have hfilt : Finset.univ.filter (· ∈ S) = S := by ext v; simp
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w ∈ S <;> simp [hw]
  rw [hnum, hden, one_div, inv_mul_eq_div]

/-- The family of nonempty subsets `S ⊆ V` with `2 * vol(S) ≤ vol(V)` (i.e. `vol(S) ≤ vol(V)/2`). -/
def halfVolumeSubsets : Finset (Finset V) :=
  (Finset.univ : Finset (Finset V)).filter fun S ↦ S.Nonempty ∧ 2 * G.vol S ≤ G.vol Finset.univ

/-- Definitional expansion of `halfVolumeSubsets`. -/
theorem halfVolumeSubsets_def :
    halfVolumeSubsets G =
      (Finset.univ : Finset (Finset V)).filter fun S ↦
        S.Nonempty ∧ 2 * G.vol S ≤ G.vol Finset.univ := by rfl

@[simp, grind =]
theorem mem_halfVolumeSubsets {S : Finset V} :
    S ∈ halfVolumeSubsets G ↔ S.Nonempty ∧ 2 * G.vol S ≤ G.vol Finset.univ := by
  simp [halfVolumeSubsets_def]

/-- Equivalent real-division form `vol(S) ≤ vol(V) / 2`. -/
theorem two_mul_vol_le_iff_div_two (S : Finset V) :
    2 * G.vol S ≤ G.vol Finset.univ ↔ (G.vol S : ℝ) ≤ (G.vol Finset.univ : ℝ) / 2 := by
  constructor
  · intro h; have : (2 : ℝ) * G.vol S ≤ G.vol Finset.univ := by exact_mod_cast h
    linarith
  · intro h
    exact_mod_cast (by linarith : (2 : ℝ) * G.vol S ≤ G.vol Finset.univ)

/-- Whenever `2 ≤ Fintype.card V`, `halfVolumeSubsets G` is nonempty. -/
theorem halfVolumeSubsets_nonempty (hcard : 2 ≤ Fintype.card V) :
    (halfVolumeSubsets G).Nonempty := by
  classical
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hsum : G.vol {u} + G.vol {v} ≤ G.vol Finset.univ := by
    rw [G.vol_def, G.vol_def, ← Finset.sum_union (Finset.disjoint_singleton.mpr huv)]
    exact G.vol_mono (Finset.subset_univ _)
  rcases le_total (G.vol {u}) (G.vol {v}) with hle | hge
  · exact ⟨{u}, (mem_halfVolumeSubsets G).mpr ⟨Finset.singleton_nonempty u, by omega⟩⟩
  · exact ⟨{v}, (mem_halfVolumeSubsets G).mpr ⟨Finset.singleton_nonempty v, by omega⟩⟩

/-- The two-step Cheeger-type constant `h̃(G) := max_{∅ ≠ S ⊆ V, vol(S) ≤ vol(V)/2} h̃(S)`. -/
noncomputable def twoStepCheegerConstant : ℝ :=
  have : Decidable (halfVolumeSubsets G).Nonempty := Classical.propDecidable _
  if h : (halfVolumeSubsets G).Nonempty then
    ((halfVolumeSubsets G).image (twoStepExpansion G)).max' (h.image _)
  else 0

/-- Definitional expansion of `twoStepCheegerConstant`. -/
theorem twoStepCheegerConstant_def :
    twoStepCheegerConstant G =
      if h : (halfVolumeSubsets G).Nonempty then
        ((halfVolumeSubsets G).image (twoStepExpansion G)).max' (h.image _)
      else 0 := by
  unfold twoStepCheegerConstant
  split_ifs <;> rfl

/-- Nonnegativity of `twoStepCheegerConstant`. -/
theorem twoStepCheegerConstant_nonneg : 0 ≤ twoStepCheegerConstant G := by
  rw [twoStepCheegerConstant_def]
  split_ifs with h
  · obtain ⟨S, _, hS⟩ :=
      Finset.mem_image.mp (Finset.max'_mem ((halfVolumeSubsets G).image (twoStepExpansion G)) _)
    rw [← hS]; exact twoStepExpansion_nonneg G S
  · exact le_rfl

/-- Every `S ∈ halfVolumeSubsets G` satisfies `twoStepExpansion G S ≤ twoStepCheegerConstant G`. -/
theorem twoStepExpansion_le_twoStepCheegerConstant {S : Finset V}
    (hS : S.Nonempty) (hvol : 2 * G.vol S ≤ G.vol Finset.univ) :
    twoStepExpansion G S ≤ twoStepCheegerConstant G := by
  have hmem : S ∈ halfVolumeSubsets G := (mem_halfVolumeSubsets G).mpr ⟨hS, hvol⟩
  have hne : (halfVolumeSubsets G).Nonempty := ⟨S, hmem⟩
  simp only [twoStepCheegerConstant_def, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hmem)

/-- Attainment of `twoStepCheegerConstant G` whenever `2 ≤ Fintype.card V`. -/
theorem exists_halfVolumeSubsets_eq_twoStepCheegerConstant (hcard : 2 ≤ Fintype.card V) :
    ∃ S ∈ halfVolumeSubsets G, twoStepExpansion G S = twoStepCheegerConstant G := by
  have hne := halfVolumeSubsets_nonempty G hcard
  simp only [twoStepCheegerConstant_def, hne, ↓reduceDIte]
  obtain ⟨S, hS, heq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem ((halfVolumeSubsets G).image (twoStepExpansion G)) _)
  exact ⟨S, hS, heq⟩

/-- Equivalent half-volume minimum characterization of `G.cheegerConstant`:
`h(G) = min_{∅ ≠ S ⊆ V, 2 * vol(S) ≤ vol(V)} e(S, Sᶜ) / vol(S)`. -/
theorem cheegerConstant_eq_min_halfVolume [DecidableEq V] [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    let hne : (halfVolumeSubsets G).Nonempty :=
      halfVolumeSubsets_nonempty G (two_le_card_of_forall_degree_pos G hdeg)
    G.cheegerConstant =
      ((halfVolumeSubsets G).image fun S ↦
        (edgeCountBetween G S Sᶜ : ℝ) / (G.vol S : ℝ)).min' (hne.image _) := by
  intro hne
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  have hcuts_ne := G.cheegerCuts_nonempty_of_degree_pos hcard hdeg
  obtain ⟨S₀, hS₀_cut, hS₀_vol, hS₀_eq⟩ := G.exists_edgeExpansion_eq_cheegerConstant hcuts_ne
  obtain ⟨hS₀_ne, _⟩ := (G.mem_cheegerCuts_iff_of_degree_pos hdeg S₀).mp hS₀_cut
  have hS₀_half : S₀ ∈ halfVolumeSubsets G := (mem_halfVolumeSubsets G).mpr
    ⟨hS₀_ne, by have := G.vol_add_vol_compl S₀; omega⟩
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hSne, hvol⟩ := (mem_halfVolumeSubsets G).mp hS
    have hvol_le : G.vol S ≤ G.vol Sᶜ := by have := G.vol_add_vol_compl S; omega
    have hSn : S ≠ Finset.univ := fun hu ↦ by
      have hv : 0 < G.vol Finset.univ :=
        G.vol_pos_of_nonempty hdeg ⟨‹Nonempty V›.some, Finset.mem_univ _⟩
      rw [hu] at hvol; omega
    have hScut : S ∈ G.cheegerCuts := (G.mem_cheegerCuts_iff_of_degree_pos hdeg S).mpr ⟨hSne, hSn⟩
    calc G.cheegerConstant ≤ G.edgeExpansion S := G.cheegerConstant_le_edgeExpansion hScut
      _ = (edgeCountBetween G S Sᶜ : ℝ) / (G.vol S : ℝ) := by
          rw [G.edgeExpansion_def, edgeCountBetween_compl, min_eq_left (Nat.cast_le.mpr hvol_le)]
  · calc ((halfVolumeSubsets G).image fun S ↦
            (edgeCountBetween G S Sᶜ : ℝ) / (G.vol S : ℝ)).min' (hne.image _)
        ≤ (edgeCountBetween G S₀ S₀ᶜ : ℝ) / (G.vol S₀ : ℝ) :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS₀_half)
      _ = G.edgeExpansion S₀ := by
          rw [G.edgeExpansion_def, edgeCountBetween_compl, min_eq_left (Nat.cast_le.mpr hS₀_vol)]
      _ = G.cheegerConstant := hS₀_eq

/-- Graph-isomorphism invariance of `twoStepExpansion`. -/
theorem twoStepExpansion_map_iso {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (S : Finset V) :
    twoStepExpansion H (S.map e.toEquiv.toEmbedding) = twoStepExpansion G S := by
  have hdeg_eq : ∀ u : V, H.degree (e u) = G.degree u := fun u ↦ by
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun v hv ↦ ⟨e v, ?_, e.symm_apply_apply v⟩)
    · exact (G.mem_neighborFinset _ _).mpr
        ((e.map_rel_iff).mp (by simpa using (H.mem_neighborFinset _ _).mp hx))
    · exact (H.mem_neighborFinset _ _).mpr ((e.map_rel_iff).mpr ((G.mem_neighborFinset _ _).mp hv))
  have hdegIn_eq : ∀ u : V, H.degreeIn (S.map e.toEquiv.toEmbedding) (e u) = G.degreeIn S u := by
    intro u
    rw [G.degreeIn_def, H.degreeIn_def, G.neighborFinsetIn_def, H.neighborFinsetIn_def]
    refine Finset.card_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun v hv ↦ ⟨e v, ?_, e.symm_apply_apply v⟩)
    · obtain ⟨hxS, hadj⟩ := Finset.mem_filter.mp hx
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hxS
      simpa using Finset.mem_filter.mpr ⟨hvS, (e.map_rel_iff).mp hadj⟩
    · obtain ⟨hvS, hadj⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_map.mpr ⟨v, hvS, rfl⟩, (e.map_rel_iff).mpr hadj⟩
  have hvol_eq : H.vol (S.map e.toEquiv.toEmbedding) = G.vol S := by
    rw [H.vol_def, G.vol_def, Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ ↦ hdeg_eq u
  rw [twoStepExpansion_def, twoStepExpansion_def, hvol_eq]
  congr 1
  exact (Fintype.sum_equiv e.toEquiv
    (fun u ↦ (G.degreeIn S u : ℝ) ^ 2 / (G.degree u : ℝ))
    (fun w ↦ (H.degreeIn (S.map e.toEquiv.toEmbedding) w : ℝ) ^ 2 / (H.degree w : ℝ))
    fun u ↦ by rw [← hdegIn_eq u, ← hdeg_eq u]; rfl).symm

/-- Graph-isomorphism invariance of `twoStepCheegerConstant`. -/
theorem twoStepCheegerConstant_eq_of_iso {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) :
    twoStepCheegerConstant H = twoStepCheegerConstant G := by
  have hdeg_eq : ∀ u : V, H.degree (e u) = G.degree u := fun u ↦ by
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun v hv ↦ ⟨e v, ?_, e.symm_apply_apply v⟩)
    · exact (G.mem_neighborFinset _ _).mpr
        ((e.map_rel_iff).mp (by simpa using (H.mem_neighborFinset _ _).mp hx))
    · exact (H.mem_neighborFinset _ _).mpr ((e.map_rel_iff).mpr ((G.mem_neighborFinset _ _).mp hv))
  have hvol_map : ∀ S : Finset V, H.vol (S.map e.toEquiv.toEmbedding) = G.vol S := fun S ↦ by
    rw [H.vol_def, G.vol_def, Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ ↦ hdeg_eq u
  have hvol_univ : H.vol Finset.univ = G.vol Finset.univ := by
    have hu : (Finset.univ : Finset V).map e.toEquiv.toEmbedding = Finset.univ := by
      ext w; simp
    rw [← hu, hvol_map]
  have himg : (halfVolumeSubsets H).image (twoStepExpansion H) =
      (halfVolumeSubsets G).image (twoStepExpansion G) := by
    ext x
    simp only [Finset.mem_image, mem_halfVolumeSubsets]
    constructor
    · rintro ⟨T, ⟨hTne, hTvol⟩, rfl⟩
      let S : Finset V := T.map e.symm.toEquiv.toEmbedding
      have hmap : S.map e.toEquiv.toEmbedding = T := by
        ext w
        simp only [S, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨u, ⟨w', hw', hu⟩, hw⟩ ↦ by subst hu hw; simpa using hw',
          fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
      have hv : G.vol S = H.vol T := by rw [← hmap, hvol_map]
      exact ⟨S, ⟨hTne.map, by omega⟩, (hmap ▸ twoStepExpansion_map_iso G e S).symm⟩
    · rintro ⟨S, ⟨hSne, hSvol⟩, rfl⟩
      exact ⟨S.map e.toEquiv.toEmbedding,
        ⟨hSne.map, by rw [hvol_map, hvol_univ]; exact hSvol⟩,
        twoStepExpansion_map_iso G e S⟩
  have hne_iff : (halfVolumeSubsets H).Nonempty ↔ (halfVolumeSubsets G).Nonempty := by
    rw [← Finset.image_nonempty (f := twoStepExpansion H), himg, Finset.image_nonempty]
  rw [twoStepCheegerConstant_def, twoStepCheegerConstant_def]
  by_cases hG : (halfVolumeSubsets G).Nonempty
  · have hH : (halfVolumeSubsets H).Nonempty := hne_iff.mpr hG
    simp [hG, hH, himg]
  · have hH : ¬ (halfVolumeSubsets H).Nonempty := mt hne_iff.mp hG
    simp [hG, hH]

end DualAndTwoStepCheeger

section SmallestSpectralGap

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The smallest spectral distance from `1` of the normalized Laplacian eigenvalues:
`ε(G) := min_{i ≠ 1} |1 - λᵢ|` (0-indexed over `0 < i.val`). -/
noncomputable def smallestSpectralGap : ℝ :=
  if h : 2 ≤ Fintype.card V then
    (((Finset.univ : Finset (Fin (Fintype.card V))).filter fun i ↦ 0 < i.val).image
      fun i ↦ |1 - normLapEigenvalue G i|).min' (by
        refine ⟨|1 - normLapEigenvalue G ⟨1, h⟩|, Finset.mem_image.mpr ⟨⟨1, h⟩, ?_, rfl⟩⟩
        simp)
  else 0

/-- Definitional expansion of `smallestSpectralGap`. -/
theorem smallestSpectralGap_def :
    smallestSpectralGap G =
      if h : 2 ≤ Fintype.card V then
        (((Finset.univ : Finset (Fin (Fintype.card V))).filter fun i ↦ 0 < i.val).image
          fun i ↦ |1 - normLapEigenvalue G i|).min' (by
            refine ⟨|1 - normLapEigenvalue G ⟨1, h⟩|, Finset.mem_image.mpr ⟨⟨1, h⟩, ?_, rfl⟩⟩
            simp)
      else 0 := by rfl

/-- Nonnegativity of `smallestSpectralGap`. -/
theorem smallestSpectralGap_nonneg : 0 ≤ smallestSpectralGap G := by
  rw [smallestSpectralGap_def]
  split_ifs with h
  · let s : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ 0 < i.val
    obtain ⟨i, _, hi⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (s.image fun i ↦ |1 - normLapEigenvalue G i|) _)
    rw [← hi]; exact abs_nonneg _
  · exact le_rfl

/-- Every non-trivial eigenvalue `λᵢ` (`0 < i.val`) satisfies `ε(G) ≤ |1 - λᵢ|`. -/
theorem smallestSpectralGap_le_abs_one_sub_normLapEigenvalue
    {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    smallestSpectralGap G ≤ |1 - normLapEigenvalue G i| := by
  have hcard : 2 ≤ Fintype.card V := by have := i.2; omega
  simp only [smallestSpectralGap_def, hcard, ↓reduceDIte]
  let s : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun j ↦ 0 < j.val
  have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  exact Finset.min'_le (s.image fun j ↦ |1 - normLapEigenvalue G j|) _
    (Finset.mem_image_of_mem _ hmem)

/-- Upper bound `smallestSpectralGap G ≤ 1`. -/
theorem smallestSpectralGap_le_one : smallestSpectralGap G ≤ 1 := by
  rw [smallestSpectralGap_def]
  split_ifs with h
  · have hle := smallestSpectralGap_le_abs_one_sub_normLapEigenvalue G (i := ⟨1, h⟩) Nat.zero_lt_one
    rw [smallestSpectralGap_def] at hle
    simp only [h, ↓reduceDIte] at hle
    refine hle.trans ?_
    rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel]
    exact G.abs_normAdjEigenvalue_le_one ⟨1, h⟩
  · exact zero_le_one

/-- Courant–Fischer lower bound: for every nonzero `f : V → ℝ`, `ε(G)² ≤ RQ(f)`. -/
theorem sq_smallestSpectralGap_le_twoStepRayleigh [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) {f : V → ℝ} (hf0 : f ≠ 0) :
    smallestSpectralGap G ^ 2 ≤ twoStepRayleigh G f := by
  have hff_pos : 0 < G.degInner f f := G.degInner_self_pos_of_ne_zero hdeg hf0
  rw [twoStepRayleigh_def, degInner_twoStepWalkMatrix_comm, le_div_iff₀ hff_pos]
  let y := G.sqrtDegMatrix *ᵥ f
  have h1 : G.degInner (G.normWalkMatrix *ᵥ f) (G.normWalkMatrix *ᵥ f) =
      (G.normSymmAdjMatrix *ᵥ y) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) := by
    rw [G.degInner_eq_dotProduct_sqrtDeg, G.sqrtDegMatrix_mulVec_normWalkMatrix]
  obtain ⟨hnorm, hnorm2⟩ := normSymmAdjMatrix_spectral_quad G y
  rw [twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec f G.normWalkMatrix G.normWalkMatrix,
    G.degInner_normWalkMatrix_comm f (G.normWalkMatrix *ᵥ f), h1, hnorm2,
    G.degInner_eq_dotProduct_sqrtDeg f f, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : smallestSpectralGap G ^ 2 ≤ G.normAdjEigenvalue j ^ 2 := by
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, Fintype.card_pos⟩ := Fin.ext hj
      rw [hj0, G.normAdjEigenvalue_zero_eq_one, one_pow]
      exact pow_le_one₀ (smallestSpectralGap_nonneg G) (smallestSpectralGap_le_one G)
    · have hle := smallestSpectralGap_le_abs_one_sub_normLapEigenvalue G (Nat.pos_of_ne_zero hj)
      rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel] at hle
      rw [← sq_abs (G.normAdjEigenvalue j)]
      exact pow_le_pow_left₀ (smallestSpectralGap_nonneg G) hle 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Courant–Fischer attainment for `ε(G)²`: some nonzero `f : V → ℝ` achieves `RQ(f) = ε(G)²`. -/
theorem exists_ne_zero_twoStepRayleigh_eq_sq_smallestSpectralGap [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    ∃ f : V → ℝ, f ≠ 0 ∧ twoStepRayleigh G f = smallestSpectralGap G ^ 2 := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  let s : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ 0 < i.val
  have hmin : smallestSpectralGap G ∈ s.image (fun i ↦ |1 - normLapEigenvalue G i|) := by
    simp only [smallestSpectralGap_def, hcard, ↓reduceDIte]
    exact Finset.min'_mem _ _
  obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hmin
  obtain ⟨f, hnorm, heig⟩ := G.exists_normWalkMatrix_eigenvector hdeg i
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, G.degNorm_zero] at hnorm; exact zero_ne_one hnorm
  have hff : G.degInner f f = 1 := by rw [← G.degNorm_sq, hnorm, one_pow]
  refine ⟨f, hf0, ?_⟩
  rw [twoStepRayleigh_def, twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec f, heig,
    Matrix.mulVec_smul, heig, smul_smul, G.degInner_smul_left, hff, mul_one, div_one,
    ← sq, ← sq_abs, ← hi_eq, normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel]

end SmallestSpectralGap

end Papers.arxiv_2606_08061

