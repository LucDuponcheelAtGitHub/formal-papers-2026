/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garreth Kemp, Sanjaye Ramgoolam,
   "Gauge-string duality, monomial bases and graph determinants", arXiv:2603.05259 (v2),
   https://arxiv.org/abs/2603.05259v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05259.DegeneracyGraph
public import Papers.arxiv_2603_05259.CassTower
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.Pi

/-!
# Determinant Conjectures 1 & 2, General-`L` Monomial Basis Theorem, and Appendix A Examples

Proves Determinant Conjectures 1 and 2 and the
general-`L` Monomial Basis Conjecture of Garreth Kemp and Sanjaye Ramgoolam,
*Gauge-string duality, monomial bases and graph determinants* (`arXiv:2603.05259v2`), and
formalizes Appendix A Examples 1--3 together with a 3-layer
`CassGeneratorTower` witness realizing `D = [2, 4, 7]` over `AlgebraicClosure ℚ`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2603_05259

/-! ### Section 6: Truncated Subgraphs and Determinant Exponents (`DetConj2`) -/

namespace DegeneracyGraphData

variable {n : ℕ} (G : DegeneracyGraphData n)

private def twoLeafLastTree (n : ℕ) : Matrix.LayeredTree (n - (Fin.last n).val) where
  width _ := 2
  width_pos _ := by omega
  parent r := absurd r.isLt (by simp)
  parent_surjective r := absurd r.isLt (by simp)

/-- The truncated two-root graph `G_trunc(i, p, q)` (Section 6, line 1012), dropping layers `< i`,
keeping only `{p, q}` at layer `i`, and retaining all their descendants in layers `i + 1 .. L`. -/
noncomputable def truncatedSubgraph (i : Fin (n + 1)) (p q : Fin (G.dim i)) (hpq : p < q) :
    Matrix.LayeredTree (n - i.val) :=
  Fin.lastCases (motive := fun k ↦ (p q : Fin (G.dim k)) → p < q → Matrix.LayeredTree (n - k.val))
    (fun _ _ _ ↦ twoLeafLastTree n)
    (fun j p q hpq ↦ G.toLayeredTree.truncatedTree j p q (ne_of_lt hpq)) i p q hpq

/-- At a non-final layer `j.castSucc`, `G.truncatedSubgraph` agrees with `truncatedTree`. -/
@[simp] theorem truncatedSubgraph_castSucc (j : Fin n) (p q : Fin (G.dim j.castSucc))
    (hpq : p < q) :
    G.truncatedSubgraph j.castSucc p q hpq =
      G.toLayeredTree.truncatedTree j p q (ne_of_lt hpq) := by simp [truncatedSubgraph]

/-- The root layer of `G.truncatedSubgraph i p q hpq` has width `2`. -/
@[simp] theorem truncatedSubgraph_width_zero (i : Fin (n + 1)) (p q : Fin (G.dim i)) (hpq : p < q) :
    (G.truncatedSubgraph i p q hpq).width 0 = 2 := by
  induction i using Fin.lastCases with
  | last => simp [truncatedSubgraph, twoLeafLastTree]
  | cast j => rw [truncatedSubgraph_castSucc]; exact G.toLayeredTree.truncatedTree_width_zero j _

/-- The determinant exponent `Exponent(i, p, q)` (`FactoredDet`, `DetConj2`, lines 991 & 1009),
defined as the number of monomials containing `C₁` in `G_trunc(i, p, q)`. -/
noncomputable def detExponent (i : Fin (n + 1)) (p q : Fin (G.dim i)) (hpq : p < q) : ℕ :=
  ((G.truncatedSubgraph i p q hpq).monomialExponents.filter fun m ↦ m 0 = 1).card

/-- `G.detExponent i p q hpq` agrees with `G.toLayeredTree.siblingExponent i p q`. -/
theorem detExponent_eq_siblingExponent (i : Fin (n + 1)) (p q : Fin (G.dim i))
    (hpq : p < q) : G.detExponent i p q hpq = G.toLayeredTree.siblingExponent i p q := by
  induction i using Fin.lastCases with
  | last =>
    rw [G.toLayeredTree.siblingExponent_last p q]
    simp only [detExponent, truncatedSubgraph, Fin.lastCases_last]
    have hsub : Subsingleton (Fin (n - (Fin.last n).val + 1)) := ⟨fun a b ↦ Fin.ext (by
      have ha := a.isLt; have hb := b.isLt; simp only [Fin.val_last, Nat.sub_self] at ha hb; omega)⟩
    have h0last : (0 : Fin (n - (Fin.last n).val + 1)) = Fin.last _ := Subsingleton.elim _ _
    have hfilt : ((twoLeafLastTree n).monomialExponents.filter fun m ↦ m 0 = 1) = {fun _ ↦ 1} := by
      ext m
      simp only [Finset.mem_filter, Matrix.LayeredTree.mem_monomialExponents, Finset.mem_singleton]
      rw [show ((twoLeafLastTree n).thresholdSet 0 (fun r ↦ m r.succ + 1)).card = 2 by
        rw [h0last, Matrix.LayeredTree.thresholdSet_last, Finset.card_univ, Fintype.card_fin]; rfl]
      exact ⟨fun ⟨_, h1⟩ ↦ funext fun k ↦ by rw [Subsingleton.elim k 0, h1],
        fun h ↦ h ▸ ⟨by simp, rfl⟩⟩
    rw [hfilt, Finset.card_singleton]
  | cast j =>
    rw [detExponent, truncatedSubgraph_castSucc]
    exact (G.toLayeredTree.siblingExponent_eq_card_filter_eq_one j (ne_of_lt hpq)).symm

/-- Determinant Conjecture 2 at the final layer (`DetConj2`, line 1007): `Exponent(L, p, q) = 1`. -/
@[simp] theorem detExponent_last (p q : Fin (G.dim (Fin.last n))) (hpq : p < q) :
    G.detExponent (Fin.last n) p q hpq = 1 :=
  (G.detExponent_eq_siblingExponent (Fin.last n) p q hpq).trans
    (G.toLayeredTree.siblingExponent_last p q)

/-- Determinant Conjecture 2 monomial-count formula (`DetConj2`, line 1009):
`Exponent(i, p, q)` equals the number of monomials with `m 0 = 1` in `G_trunc(i, p, q)`. -/
theorem detExponent_eq_card_containing_C1 (i : Fin (n + 1)) (p q : Fin (G.dim i)) (hpq : p < q) :
    G.detExponent i p q hpq =
      ((G.truncatedSubgraph i p q hpq).monomialExponents.filter fun m ↦ m 0 = 1).card := by
  rw [detExponent]

/-- Equivalent monomial-count formula (`DetConj2`, line 2277): since `G_trunc(i, p, q)` has root
width `2`, the condition `m 0 = 1` is equivalent to `0 < m 0` on its monomial exponents. -/
theorem detExponent_eq_card_pos_C1 (i : Fin (n + 1)) (p q : Fin (G.dim i)) (hpq : p < q) :
    G.detExponent i p q hpq =
      ((G.truncatedSubgraph i p q hpq).monomialExponents.filter fun m ↦ 0 < m 0).card := by
  rw [detExponent_eq_card_containing_C1]; congr 1; ext m
  simp only [Finset.mem_filter, Matrix.LayeredTree.mem_monomialExponents]
  have hle : ((G.truncatedSubgraph i p q hpq).thresholdSet 0 (fun r ↦ m r.succ + 1)).card ≤ 2 :=
    (Finset.card_le_univ _).trans
      (by rw [Fintype.card_fin, G.truncatedSubgraph_width_zero i p q hpq])
  exact ⟨fun ⟨hm, h1⟩ ↦ ⟨hm, by omega⟩, fun ⟨hm, h0⟩ ↦ ⟨hm, by omega⟩⟩

/-- Determinant Conjecture 2 threshold reformulation (Section 6, line 1019): `Exponent(i, p, q)`
equals the number of threshold vectors `d` for which `|S^{(i)}_{[d]}(G_trunc(i, p, q))| = 2`. -/
theorem detExponent_eq_card_threshold_eq_two (i : Fin (n + 1)) (p q : Fin (G.dim i))
    (hpq : p < q) :
    G.detExponent i p q hpq =
      ((Fintype.piFinset fun r : Fin (n - i.val) ↦
          Finset.Icc 1 ((G.truncatedSubgraph i p q hpq).maxBranching r)).filter
        fun d ↦ ((G.truncatedSubgraph i p q hpq).thresholdSet 0 d).card = 2).card := by
  induction i using Fin.lastCases with
  | last =>
    rw [detExponent_last]
    have hempty : IsEmpty (Fin (n - (Fin.last n).val)) := ⟨fun r ↦ by have := r.isLt; simp at this⟩
    have h0last : (0 : Fin (n - (Fin.last n).val + 1)) = Fin.last _ := Fin.ext (by simp)
    have hfilt : ((Fintype.piFinset fun r : Fin (n - (Fin.last n).val) ↦
        Finset.Icc 1 ((G.truncatedSubgraph (Fin.last n) p q hpq).maxBranching r)).filter
      fun d ↦ ((G.truncatedSubgraph (Fin.last n) p q hpq).thresholdSet 0 d).card = 2) =
        Finset.univ := by
      ext d; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, iff_true]
      refine ⟨fun r ↦ hempty.elim r, ?_⟩
      rw [h0last, Matrix.LayeredTree.thresholdSet_last, Finset.card_univ, Fintype.card_fin]
      simp [truncatedSubgraph, twoLeafLastTree]
    rw [hfilt, Finset.card_univ, Fintype.card_unique]
  | cast j =>
    rw [detExponent_eq_siblingExponent, truncatedSubgraph_castSucc]
    exact G.toLayeredTree.siblingExponent_eq_card_thresholdSet_eq_two j (ne_of_lt hpq)

/-- Every determinant exponent is at least `1` (Section 6, line 1021). -/
theorem one_le_detExponent (i : Fin (n + 1)) (p q : Fin (G.dim i)) (hpq : p < q) :
    1 ≤ G.detExponent i p q hpq :=
  G.detExponent_eq_siblingExponent i p q hpq ▸ G.toLayeredTree.one_le_siblingExponent i p q

/-- Every determinant exponent is strictly positive (`FactoredDet`, line 993). -/
theorem detExponent_pos (i : Fin (n + 1)) (p q : Fin (G.dim i)) (hpq : p < q) :
    0 < G.detExponent i p q hpq :=
  lt_of_lt_of_le Nat.zero_lt_one (G.one_le_detExponent i p q hpq)

end DegeneracyGraphData

/-! ### Section 6: Proof of Determinant Conjectures 1 & 2 (`FactoredDet`, `DetConj2`) -/

/-- **Determinant Conjectures 1 and 2 (`FactoredDet`, `DetConj2`, lines 988--1021)**: over any
commutative ring `R`, for any degeneracy graph `G`, eigenvalue labels `x`, and column ordering `e`,
the determinant of `changeOfBasisMatrix G x` equals (up to `s : ℤˣ`) the product over all layer-1
pairs `p < q` and all sibling pairs `p < q` in each block `G.block i a` of
`(x i p - x i q) ^ G.detExponent i p q`. -/
theorem determinant_conjecture_1_and_2 {n : ℕ} (G : DegeneracyGraphData n) {R : Type*}
    [CommRing R] (x : (i : Fin (n + 1)) → Fin (G.dim i) → R)
    (e : Fin (G.dim (Fin.last n)) ≃ G.monomialExponents) :
    ∃ s : ℤˣ,
      (Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix G x)).det =
        (s : R) *
          (∏ p : Fin (G.dim 0), ∏ q : Fin (G.dim 0),
            if h : p < q then (x 0 p - x 0 q) ^ G.detExponent 0 p q h else 1) *
          ∏ i : Fin n, ∏ a : Fin (G.dim i.castSucc),
            ∏ p ∈ G.block i a, ∏ q ∈ G.block i a,
              if h : p < q then (x i.succ p - x i.succ q) ^ G.detExponent i.succ p q h else 1 := by
  classical
  let x' : (i : Fin (n + 1)) → Fin (G.toLayeredTree.width i) → R := x
  let e' : Fin (G.toLayeredTree.width (Fin.last n)) ≃ G.toLayeredTree.monomialExponents := e
  obtain ⟨s, hs⟩ := Matrix.det_monomialMatrix G.toLayeredTree x' e'
  refine ⟨s, hs.trans ?_⟩
  rw [Fin.prod_univ_succ, mul_assoc]; congr 1; congr 1
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun q _ ↦ ?_
    split_ifs with h1 h2 h2
    · exact congrArg ((x 0 p - x 0 q) ^ ·) (G.detExponent_eq_siblingExponent 0 p q h2).symm
    · exact absurd h1.1 h2
    · exact absurd ⟨h2, (G.toLayeredTree.sameParent_zero p q).mpr trivial⟩ h1
    · rfl
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    let B : Fin (G.dim i.castSucc) → Finset (Fin (G.toLayeredTree.width i.succ)) := G.block i
    let g : Fin (G.toLayeredTree.width i.succ) → R := fun p ↦
      ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ G.toLayeredTree.SameParent i.succ p q),
        (x' i.succ p - x' i.succ q) ^ G.toLayeredTree.siblingExponent i.succ p q
    have hinner : ∀ a (p : Fin (G.toLayeredTree.width i.succ)), p ∈ B a → g p =
        ∏ q ∈ B a, if h : (p : Fin (G.dim i.succ)) < (q : Fin (G.dim i.succ)) then
          (x i.succ p - x i.succ q) ^ G.detExponent i.succ p q h else 1 := fun a p hp ↦ by
      have hpa : G.parentOf i p = a := (G.mem_block_iff_parentOf_eq i a p).mp hp
      dsimp only [g]; rw [Finset.prod_filter, ← Finset.prod_subset (Finset.subset_univ (B a))]
      · refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hsp := (G.toLayeredTree.sameParent_succ i p q).mpr
          (hpa.trans ((G.mem_block_iff_parentOf_eq i a q).mp hq).symm)
        split_ifs with h1 h2 h2
        · exact congrArg ((x i.succ p - x i.succ q) ^ ·)
            (G.detExponent_eq_siblingExponent i.succ p q h2).symm
        · exact absurd h1.1 h2
        · exact absurd ⟨h2, hsp⟩ h1
        · rfl
      · exact fun q _ hq ↦ ite_eq_right fun hc ↦ hq ((G.mem_block_iff_parentOf_eq i a q).mpr
          (((G.toLayeredTree.sameParent_succ i p q).mp hc.2).symm.trans hpa))
    calc (∏ p : Fin (G.toLayeredTree.width i.succ), g p)
        = ∏ p ∈ Finset.univ.biUnion B, g p := by rw [show Finset.univ.biUnion B = Finset.univ from
            G.biUnion_block i]
      _ = ∏ a : Fin (G.dim i.castSucc), ∏ p ∈ B a, g p :=
            Finset.prod_biUnion fun _ _ _ _ hne ↦ G.disjoint_block i hne
      _ = _ := Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun p hp ↦ hinner a p hp

/-- Nonsingularity criterion over any field `K` (Section 6, lines 912 & 944): `changeOfBasisMatrix`
has unit (nonzero) determinant iff layer-1 and sibling eigenvalues are pairwise distinct. -/
theorem isUnit_det_changeOfBasisMatrix_field {n : ℕ} (G : DegeneracyGraphData n) {K : Type*}
    [Field K] (x : (i : Fin (n + 1)) → Fin (G.dim i) → K)
    (e : Fin (G.dim (Fin.last n)) ≃ G.monomialExponents) :
    IsUnit (Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix G x)).det ↔
      (∀ p q : Fin (G.dim 0), p ≠ q → x 0 p ≠ x 0 q) ∧
      (∀ (i : Fin n) (a : Fin (G.dim i.castSucc)),
        ∀ p ∈ G.block i a, ∀ q ∈ G.block i a, p ≠ q → x i.succ p ≠ x i.succ q) := by
  let x' : (i : Fin (n + 1)) → Fin (G.toLayeredTree.width i) → K := x
  let e' : Fin (G.toLayeredTree.width (Fin.last n)) ≃ G.toLayeredTree.monomialExponents := e
  rw [isUnit_iff_ne_zero]
  refine (Matrix.det_monomialMatrix_ne_zero_iff G.toLayeredTree x' e').trans ?_
  rw [Fin.forall_fin_succ]
  refine and_congr
    ⟨fun h p q hpq ↦ h p q ((G.toLayeredTree.sameParent_zero p q).mpr trivial) hpq,
      fun h p q _ hpq ↦ h p q hpq⟩
    ⟨fun h i a p hp q hq hpq ↦ ?_, fun h i p q hsp hpq ↦ ?_⟩
  · let p' : Fin (G.toLayeredTree.width i.succ) := p
    let q' : Fin (G.toLayeredTree.width i.succ) := q
    exact h i p' q' ((G.toLayeredTree.sameParent_succ i p' q').mpr
      (((G.mem_block_iff_parentOf_eq i a p).mp hp).trans
        ((G.mem_block_iff_parentOf_eq i a q).mp hq).symm)) hpq
  · let a := G.parentOf i p
    exact h i a p ((G.mem_block_iff_parentOf_eq i a p).mpr rfl)
      q ((G.mem_block_iff_parentOf_eq i a q).mpr
        ((G.toLayeredTree.sameParent_succ i p q).mp hsp).symm) hpq

/-! ### Section 3.2 & 6: General-`L` Monomial Basis Theorem (`mainconj`) -/

section SplitBasis

variable {n : ℕ} {K A : Type*} [Field K] [CommRing A] [Algebra K A] (G : DegeneracyGraphData n)
  {P : Fin (G.dim (Fin.last n)) → A} (hP : CompleteOrthogonalIdempotents P)
  (bP : Module.Basis (Fin (G.dim (Fin.last n))) K A) (hbP : ∀ leaf, bP leaf = P leaf)
  (x : (i : Fin (n + 1)) → Fin (G.dim i) → K)
  (hx0 : ∀ p q : Fin (G.dim 0), p ≠ q → x 0 p ≠ x 0 q)
  (hxSib : ∀ (i : Fin n) (a : Fin (G.dim i.castSucc)),
    ∀ p ∈ G.block i a, ∀ q ∈ G.block i a, p ≠ q → x i.succ p ≠ x i.succ q)

/-- **General-`L` Monomial Basis Theorem for split commutative algebras (`mainconj`, lines
591--594)**: given `G`, a complete orthogonal idempotent basis `P` of `A`, and eigenvalues `x`
distinct on layer 1 and every sibling block `G.block i a`, the monomials indexed by
`G.monomialExponents` form a `K`-basis of `A`. -/
noncomputable def monomialBasisOfSplit : Module.Basis G.monomialExponents K A :=
  let e : Fin (G.dim (Fin.last n)) ≃ G.monomialExponents := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, Fintype.card_coe]; exact G.toLayeredTree.card_monomialExponents.symm)
  have hdet : IsUnit (Algebra.monomialEvalMatrix
      (fun k leaf ↦ x k (G.toLayeredTree.ancestor leaf k))
      (fun m : G.monomialExponents ↦ (m : Fin (n + 1) → ℕ)) e).det := by
    rw [← reindex_changeOfBasisMatrix_eq_monomialEvalMatrix G x e]
    exact (isUnit_det_changeOfBasisMatrix_field G x e).mpr ⟨hx0, hxSib⟩
  hP.basisMonomialsOfIsUnitDet bP hbP (fun k leaf ↦ x k (G.toLayeredTree.ancestor leaf k))
    (fun m : G.monomialExponents ↦ (m : Fin (n + 1) → ℕ)) e hdet

/-- Evaluation of `monomialBasisOfSplit` on an exponent tuple `m ∈ G.monomialExponents`. -/
@[simp]
theorem monomialBasisOfSplit_apply (m : G.monomialExponents) :
    monomialBasisOfSplit G hP bP hbP x hx0 hxSib m =
      genMonomial (fun k ↦ ∑ leaf, x k (G.toLayeredTree.ancestor leaf k) • P leaf) m.1 := by
  unfold monomialBasisOfSplit; exact hP.basisMonomialsOfIsUnitDet_apply bP hbP _ _ _ _ m

/-- Evaluation of `monomialBasisOfSplit` for an explicit generator tuple `gen` with
`gen k = ∑ leaf, x k (G.toLayeredTree.ancestor leaf k) • P leaf`. -/
theorem monomialBasisOfSplit_apply_of_eq (gen : Fin (n + 1) → A)
    (hgen : ∀ k, gen k = ∑ leaf, x k (G.toLayeredTree.ancestor leaf k) • P leaf)
    (m : G.monomialExponents) :
    monomialBasisOfSplit G hP bP hbP x hx0 hxSib m = genMonomial gen m.1 := by
  rw [monomialBasisOfSplit_apply]
  exact congrArg (fun g ↦ genMonomial g m.1) (funext fun k ↦ (hgen k).symm)

end SplitBasis

namespace CassGeneratorTower

variable {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [FiniteDimensional K A] [IsSemisimpleRing A] [Nontrivial A] {n : ℕ}

/-- For any `CassGeneratorTower K A n`, the change-of-basis matrix from `monomialExponents` to the
final-layer projectors has unit determinant. -/
theorem isUnit_det_changeOfBasisMatrix (T : CassGeneratorTower K A n)
    (e : Fin (T.dim (Fin.last n)) ≃ T.degeneracyGraph.monomialExponents) :
    IsUnit (Matrix.reindex (Equiv.refl _) e.symm
      (changeOfBasisMatrix T.degeneracyGraph T.eigenvalue)).det :=
  (isUnit_det_changeOfBasisMatrix_field T.degeneracyGraph T.eigenvalue e).mpr
    ⟨fun _ _ hne ↦ T.eigenvalue_zero_ne hne,
      fun i a _ hp _ hq hne ↦ T.eigenvalue_sibling_ne i a hp hq hne⟩

/-- **Main Theorem (`mainconj`, lines 591--594)**: for any `L = n + 1` and any CASS generator tower
`T : CassGeneratorTower K A n` over an algebraically closed field `K`, the monomials indexed by
`T.degeneracyGraph.monomialExponents` form a `K`-basis of `A`. -/
noncomputable def monomialBasis (T : CassGeneratorTower K A n) :
    Module.Basis T.degeneracyGraph.monomialExponents K A :=
  monomialBasisOfSplit T.degeneracyGraph (T.proj_complete (Fin.last n)) T.finalProjBasis
    T.finalProjBasis_apply T.eigenvalue (fun _ _ hne ↦ T.eigenvalue_zero_ne hne)
    (fun i a _ hp _ hq hne ↦ T.eigenvalue_sibling_ne i a hp hq hne)

/-- The basis vector `T.monomialBasis m` equals the generator monomial `∏ k, T.gen k ^ m.1 k`. -/
@[simp]
theorem monomialBasis_apply (T : CassGeneratorTower K A n)
    (m : T.degeneracyGraph.monomialExponents) :
    T.monomialBasis m = genMonomial T.gen m.1 :=
  monomialBasisOfSplit_apply_of_eq T.degeneracyGraph (T.proj_complete (Fin.last n))
    T.finalProjBasis T.finalProjBasis_apply T.eigenvalue (fun _ _ hne ↦ T.eigenvalue_zero_ne hne)
    (fun i a _ hp _ hq hne ↦ T.eigenvalue_sibling_ne i a hp hq hne)
    T.gen T.gen_eq_sum_finalProj m

end CassGeneratorTower

/-! ### Appendix A: Symbolic Examples 1, 2, 3 and Joint Intended-Domain Witness -/

private lemma detExponent_castSucc_eq_card_threshold {n : ℕ} (G : DegeneracyGraphData n)
    (j : Fin n) (p q : Fin (G.dim j.castSucc)) (hpq : p < q) (B : Fin (n - j.val) → ℕ)
    (hB : ∀ r : Fin (n - j.val), G.maxDaughters ⟨j.val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩ ≤
      B r) :
    G.detExponent j.castSucc p q hpq =
      ((Fintype.piFinset fun r : Fin (n - j.val) ↦ Finset.Icc 1 (B r)).filter fun d' ↦
        let d : Fin n → ℕ := fun s ↦
          if h : j.val ≤ s.val then d' ⟨s.val - j.val, by have := s.isLt; omega⟩ else 1
        p ∈ G.thresholdSet j.castSucc d ∧ q ∈ G.thresholdSet j.castSucc d).card := by
  rw [DegeneracyGraphData.detExponent_eq_siblingExponent]
  refine (G.toLayeredTree.siblingExponent_eq_card_thresholdSet_eq_two_of_le j (ne_of_lt hpq)
    (B := B) (fun r ↦ le_trans (G.toLayeredTree.maxBranching_truncatedTree_le j (ne_of_lt hpq) r)
      (hB r))).trans ?_
  congr 1; ext d'; simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦
    G.toLayeredTree.card_truncatedTree_thresholdSet_zero_eq_two_iff j (ne_of_lt hpq) d'

/-! #### Example 1: `L = 2`, `D = [2, 4]`, `p₁ = [2, 2]` (lines 2072--2137) -/

/-- Degeneracy graph for Appendix A Example 1 (`L = 2`, `D = [2, 4]`, `p₁ = [2, 2]`). -/
abbrev appEx1Graph : DegeneracyGraphData 1 where
  dim i := match i.val with | 0 => 2 | _ => 4
  dim_pos i := by fin_cases i <;> decide
  dim_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; decide
  partSize _ _ := 2
  partSize_pos _ _ := by decide
  sum_partSize i := by fin_cases i; decide
  partSize_zero_mono _ := monotone_const

/-- Monomial basis exponents of Appendix A Example 1 (`monomExamp1`, line 2084):
`{1, C₁, C₂, C₁ C₂}`. -/
theorem appEx1_monomialExponents :
    appEx1Graph.monomialExponents = {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
  symm; refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
  · rw [DegeneracyGraphData.mem_monomialExponents]
    have hth : ∀ d : Fin 1 → ℕ, d 0 ≤ 2 → appEx1Graph.thresholdSet 0 d = Finset.univ := fun d hd ↦
      Finset.eq_univ_iff_forall.mpr fun a ↦ (appEx1Graph.mem_thresholdSet_penultimate d a).mpr hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> · rw [hth _ (by decide), Finset.card_univ]; decide
  · rw [show appEx1Graph.monomialExponents.card = 4 from
      appEx1Graph.toLayeredTree.card_monomialExponents]; decide

/-- Explicit 4×4 change-of-basis matrix of Appendix A Example 1 (lines 2089--2095) with columns
`(1, C₁, C₂, C₁ C₂)`. -/
@[expose] def appEx1Matrix {R : Type*} [CommRing R] (x₁ : Fin 2 → R) (x₂ : Fin 4 → R) :
    Matrix (Fin 4) (Fin 4) R :=
  ![![1, x₁ 0, x₂ 0, x₁ 0 * x₂ 0], ![1, x₁ 0, x₂ 1, x₁ 0 * x₂ 1],
    ![1, x₁ 1, x₂ 2, x₁ 1 * x₂ 2], ![1, x₁ 1, x₂ 3, x₁ 1 * x₂ 3]]

private def appEx1Cols : Fin 4 → Fin 2 → ℕ := ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]

/-- Column ordering `(1, C₁, C₂, C₁ C₂)` matching `appEx1Matrix` to `appEx1Graph.monomialExponents`.
-/
noncomputable def appEx1ColEquiv : Fin 4 ≃ appEx1Graph.monomialExponents :=
  Equiv.ofBijective
    (fun k ↦ ⟨appEx1Cols k, by rw [appEx1_monomialExponents]; fin_cases k <;> simp [appEx1Cols]⟩)
    ⟨fun i j h ↦ by
      have h' := congrArg Subtype.val h; fin_cases i <;> fin_cases j <;> simp [appEx1Cols] at h' ⊢,
     fun ⟨m, hm⟩ ↦ by
      rw [appEx1_monomialExponents] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]⟩

/-- `appEx1Matrix` equals the reindexed `changeOfBasisMatrix` of `appEx1Graph`. -/
theorem appEx1_changeOfBasisMatrix_eq {R : Type*} [CommRing R]
    (x : (i : Fin 2) → Fin (appEx1Graph.dim i) → R) :
    Matrix.reindex (Equiv.refl _) appEx1ColEquiv.symm (changeOfBasisMatrix appEx1Graph x) =
      appEx1Matrix (x 0) (x 1) := by
  ext leaf k
  change ∏ i : Fin 2, x i (appEx1Graph.toLayeredTree.ancestor leaf i) ^ appEx1Cols k i =
    appEx1Matrix (x 0) (x 1) leaf k
  rw [Fin.prod_univ_two]
  have h1 : appEx1Graph.toLayeredTree.ancestor leaf 1 = leaf :=
    Matrix.LayeredTree.ancestor_last appEx1Graph.toLayeredTree leaf
  let a0 : Fin 2 := if leaf.val < 2 then 0 else 1
  have h0 : appEx1Graph.toLayeredTree.ancestor leaf 0 = a0 := by
    have hp := Matrix.LayeredTree.parent_ancestor appEx1Graph.toLayeredTree leaf 0
    change appEx1Graph.parentOf 0 (appEx1Graph.toLayeredTree.ancestor leaf 1) = _ at hp
    rw [h1] at hp
    exact hp.symm.trans ((appEx1Graph.mem_block_iff_parentOf_eq 0 a0 leaf).mp
      (by fin_cases leaf <;> decide))
  rw [h0, h1]; fin_cases leaf <;> fin_cases k <;> simp [a0, appEx1Cols, appEx1Matrix] <;> rfl

/-- Exact symbolic determinant of Appendix A Example 1 (`DetExamp1`, line 2098) over any
commutative ring `R`. -/
theorem appEx1_det {R : Type*} [CommRing R] (x₁ : Fin 2 → R) (x₂ : Fin 4 → R) :
    (appEx1Matrix x₁ x₂).det = -(x₁ 0 - x₁ 1) ^ 2 * (x₂ 0 - x₂ 1) * (x₂ 2 - x₂ 3) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, appEx1Matrix]
  ring

/-! #### Example 2: `L = 3`, `D = [2, 4, 7]`, `p₁ = [2, 2]`, `c₂ = [2, 1, 2, 2]` (L2142--2278) -/

/-- Degeneracy graph for Appendix A Example 2 (`L = 3`, `D = [2, 4, 7]`, `p₁ = [2, 2]`,
`c₂ = [2, 1, 2, 2]`). -/
abbrev appEx2Graph : DegeneracyGraphData 2 where
  dim i := match i.val with | 0 => 2 | 1 => 4 | _ => 7
  dim_pos i := by fin_cases i <;> decide
  dim_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> decide
  partSize i a := if i.val = 0 then 2 else if a.val = 1 then 1 else 2
  partSize_pos i a := by fin_cases i <;> fin_cases a <;> decide
  sum_partSize i := by fin_cases i <;> decide
  partSize_zero_mono _ := monotone_const

/-- Monomial basis exponents of Appendix A Example 2 (line 2223):
`{1, C₁, C₃, C₁ C₃, C₂, C₁ C₂, C₂ C₃}`. -/
theorem appEx2_monomialExponents :
    appEx2Graph.monomialExponents =
      {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 0], ![1, 1, 0], ![0, 1, 1]} := by
  symm; refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
  · rw [DegeneracyGraphData.mem_monomialExponents]
    have hcard : ∀ d : Fin 2 → ℕ, (appEx2Graph.thresholdSet 0 d).card =
        (Finset.univ.filter fun a : Fin 2 ↦ d 0 ≤ (appEx2Graph.block 0 a ∩
          Finset.univ.filter (fun b : Fin 4 ↦ d 1 ≤ if b.val = 1 then 1 else 2)).card).card := by
      intro d; congr 1; ext a; refine (appEx2Graph.mem_thresholdSet_castSucc 0 d a).trans ?_
      have h1 : appEx2Graph.thresholdSet (0 : Fin 2).succ d =
          Finset.univ.filter fun b : Fin 4 ↦ d 1 ≤ if b.val = 1 then 1 else 2 := by
        ext b; exact (appEx2Graph.mem_thresholdSet_penultimate d b).trans (by simp)
      rw [h1]; simp
    rw [hcard]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [show appEx2Graph.monomialExponents.card = 7 from
      appEx2Graph.toLayeredTree.card_monomialExponents]; decide

/-- Explicit 7×7 change-of-basis matrix of Appendix A Example 2 (lines 2227--2235) with columns
`(1, C₁, C₃, C₁ C₃, C₂, C₁ C₂, C₂ C₃)`. -/
@[expose] def appEx2Matrix {R : Type*} [CommRing R]
    (x₁ : Fin 2 → R) (x₂ : Fin 4 → R) (x₃ : Fin 7 → R) : Matrix (Fin 7) (Fin 7) R :=
  ![![1, x₁ 0, x₃ 0, x₁ 0 * x₃ 0, x₂ 0, x₁ 0 * x₂ 0, x₂ 0 * x₃ 0],
    ![1, x₁ 0, x₃ 1, x₁ 0 * x₃ 1, x₂ 0, x₁ 0 * x₂ 0, x₂ 0 * x₃ 1],
    ![1, x₁ 0, x₃ 2, x₁ 0 * x₃ 2, x₂ 1, x₁ 0 * x₂ 1, x₂ 1 * x₃ 2],
    ![1, x₁ 1, x₃ 3, x₁ 1 * x₃ 3, x₂ 2, x₁ 1 * x₂ 2, x₂ 2 * x₃ 3],
    ![1, x₁ 1, x₃ 4, x₁ 1 * x₃ 4, x₂ 2, x₁ 1 * x₂ 2, x₂ 2 * x₃ 4],
    ![1, x₁ 1, x₃ 5, x₁ 1 * x₃ 5, x₂ 3, x₁ 1 * x₂ 3, x₂ 3 * x₃ 5],
    ![1, x₁ 1, x₃ 6, x₁ 1 * x₃ 6, x₂ 3, x₁ 1 * x₂ 3, x₂ 3 * x₃ 6]]

private def appEx2Cols : Fin 7 → Fin 3 → ℕ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 0], ![1, 1, 0], ![0, 1, 1]]

/-- Column ordering `(1, C₁, C₃, C₁ C₃, C₂, C₁ C₂, C₂ C₃)` matching `appEx2Matrix` to
`appEx2Graph.monomialExponents`. -/
noncomputable def appEx2ColEquiv : Fin 7 ≃ appEx2Graph.monomialExponents :=
  Equiv.ofBijective
    (fun k ↦ ⟨appEx2Cols k, by rw [appEx2_monomialExponents]; fin_cases k <;> simp [appEx2Cols]⟩)
    ⟨fun i j h ↦ by
      have h' := congrArg Subtype.val h; fin_cases i <;> fin_cases j <;> simp [appEx2Cols] at h' ⊢,
     fun ⟨m, hm⟩ ↦ by
      rw [appEx2_monomialExponents] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]⟩

/-- `appEx2Matrix` equals the reindexed `changeOfBasisMatrix` of `appEx2Graph`. -/
theorem appEx2_changeOfBasisMatrix_eq {R : Type*} [CommRing R]
    (x : (i : Fin 3) → Fin (appEx2Graph.dim i) → R) :
    Matrix.reindex (Equiv.refl _) appEx2ColEquiv.symm (changeOfBasisMatrix appEx2Graph x) =
      appEx2Matrix (x 0) (x 1) (x 2) := by
  ext leaf k
  change ∏ i : Fin 3, x i (appEx2Graph.toLayeredTree.ancestor leaf i) ^ appEx2Cols k i =
    appEx2Matrix (x 0) (x 1) (x 2) leaf k
  rw [Fin.prod_univ_three]
  let p1 : Fin 7 → Fin 4 := ![0, 0, 1, 2, 2, 3, 3]; let p0 : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  have h2 : appEx2Graph.toLayeredTree.ancestor leaf 2 = leaf :=
    Matrix.LayeredTree.ancestor_last appEx2Graph.toLayeredTree leaf
  have h1 : appEx2Graph.toLayeredTree.ancestor leaf 1 = p1 leaf := by
    have hp := Matrix.LayeredTree.parent_ancestor appEx2Graph.toLayeredTree leaf 1
    change appEx2Graph.parentOf 1 (appEx2Graph.toLayeredTree.ancestor leaf 2) =
      appEx2Graph.toLayeredTree.ancestor leaf 1 at hp
    rw [h2] at hp
    exact hp.symm.trans ((appEx2Graph.mem_block_iff_parentOf_eq 1 (p1 leaf) leaf).mp
      (by fin_cases leaf <;> decide))
  have h0 : appEx2Graph.toLayeredTree.ancestor leaf 0 = p0 (p1 leaf) := by
    have hp := Matrix.LayeredTree.parent_ancestor appEx2Graph.toLayeredTree leaf 0
    change appEx2Graph.parentOf 0 (appEx2Graph.toLayeredTree.ancestor leaf 1) =
      appEx2Graph.toLayeredTree.ancestor leaf 0 at hp
    rw [← hp, h1]
    exact (appEx2Graph.mem_block_iff_parentOf_eq 0 (p0 (p1 leaf)) (p1 leaf)).mp
      (by fin_cases leaf <;> decide)
  rw [h0, h1, h2]
  fin_cases leaf <;> fin_cases k <;> simp [p0, p1, appEx2Cols, appEx2Matrix] <;> rfl

private def appEx2RowPerm : Fin 4 ⊕ Fin 3 ≃ Fin 7 where
  toFun := Sum.elim ![0, 2, 3, 5] ![1, 4, 6]
  invFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inl 3, Sum.inr 2]
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def appEx2ColPerm : Fin 4 ⊕ Fin 3 ≃ Fin 7 where
  toFun := Sum.elim ![0, 1, 4, 5] ![2, 3, 6]
  invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2, Sum.inl 3, Sum.inr 2]
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Exact symbolic 7×7 determinant of Appendix A Example 2 (`DetMexamp2`, lines 2239--2245) over
any commutative ring `R`, proved via row elimination and 4×4 / 3×3 block triangularization. -/
theorem appEx2_det {R : Type*} [CommRing R]
    (x₁ : Fin 2 → R) (x₂ : Fin 4 → R) (x₃ : Fin 7 → R) :
    (appEx2Matrix x₁ x₂ x₃).det =
      (x₁ 0 - x₁ 1) ^ 3 * (x₂ 0 - x₂ 1) * (x₂ 2 - x₂ 3) ^ 2 *
        (x₃ 0 - x₃ 1) * (x₃ 3 - x₃ 4) * (x₃ 5 - x₃ 6) := by
  let M0 := appEx2Matrix x₁ x₂ x₃
  let M1 := M0.updateRow 1 (M0 1 + (-1 : R) • M0 0)
  let M2 := M1.updateRow 4 (M1 4 + (-1 : R) • M1 3)
  let M3 := M2.updateRow 6 (M2 6 + (-1 : R) • M2 5)
  have hM3det : M3.det = M0.det :=
    (Matrix.det_updateRow_add_smul_self M2 (by decide : (6 : Fin 7) ≠ 5) _).trans
      ((Matrix.det_updateRow_add_smul_self M1 (by decide : (4 : Fin 7) ≠ 3) _).trans
        (Matrix.det_updateRow_add_smul_self M0 (by decide : (1 : Fin 7) ≠ 0) _))
  have hM3 : ∀ r c : Fin 7, M3 r c =
      if r = 1 then M0 1 c - M0 0 c else if r = 4 then M0 4 c - M0 3 c
      else if r = 6 then M0 6 c - M0 5 c else M0 r c := fun r c ↦ by
    fin_cases r <;> simp [M3, M2, M1, Matrix.updateRow_apply, sub_eq_add_neg]
  let B := Matrix.reindex appEx2RowPerm.symm appEx2ColPerm.symm M3
  have hBdet : B.det = M3.det := by
    have hsign : Equiv.Perm.sign (appEx2ColPerm.symm.trans appEx2RowPerm) = 1 := by decide
    rw [Matrix.det_reindex, Equiv.symm_symm, hsign, Units.val_one, Int.cast_one, one_mul]
  let D : Matrix (Fin 3) (Fin 3) R :=
    ![![x₃ 1 - x₃ 0, x₁ 0 * (x₃ 1 - x₃ 0), x₂ 0 * (x₃ 1 - x₃ 0)],
      ![x₃ 4 - x₃ 3, x₁ 1 * (x₃ 4 - x₃ 3), x₂ 2 * (x₃ 4 - x₃ 3)],
      ![x₃ 6 - x₃ 5, x₁ 1 * (x₃ 6 - x₃ 5), x₂ 3 * (x₃ 6 - x₃ 5)]]
  have hblock : B = Matrix.fromBlocks (appEx1Matrix x₁ x₂)
      (Matrix.of fun i j ↦ B (Sum.inl i) (Sum.inr j)) 0 D := by
    ext r c; rcases r with i | i <;> rcases c with j | j
    · simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, hM3]
      fin_cases i <;> fin_cases j <;>
        simp [appEx2RowPerm, appEx2ColPerm, M0, appEx1Matrix, appEx2Matrix]
    · simp [Matrix.fromBlocks_apply₁₂]
    · simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hM3]
      fin_cases i <;> fin_cases j <;> simp [appEx2RowPerm, appEx2ColPerm, M0, appEx2Matrix]
    · simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂, hM3]
      fin_cases i <;> fin_cases j <;>
        simp [appEx2RowPerm, appEx2ColPerm, M0, appEx2Matrix, D] <;> ring
  have hD : D.det =
      -(x₁ 0 - x₁ 1) * (x₂ 2 - x₂ 3) * (x₃ 0 - x₃ 1) * (x₃ 3 - x₃ 4) * (x₃ 5 - x₃ 6) := by
    rw [Matrix.det_fin_three]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  calc M0.det = B.det := (hBdet.trans hM3det).symm
    _ = (appEx1Matrix x₁ x₂).det * D.det := by rw [hblock, Matrix.det_fromBlocks_zero₂₁]
    _ = (x₁ 0 - x₁ 1) ^ 3 * (x₂ 0 - x₂ 1) * (x₂ 2 - x₂ 3) ^ 2 *
          (x₃ 0 - x₃ 1) * (x₃ 3 - x₃ 4) * (x₃ 5 - x₃ 6) := by rw [appEx1_det, hD]; ring

private lemma detExponent_penultimate_two {m : ℕ} (G : DegeneracyGraphData (m + 1))
    (p q : Fin (G.dim (Fin.last m).castSucc)) (hpq : p < q)
    (hmax : ∀ a, G.partSize (Fin.last m) a ≤ 2)
    (hp : 2 ≤ G.partSize (Fin.last m) p) (hq : 2 ≤ G.partSize (Fin.last m) q) :
    G.detExponent (Fin.last m).castSucc p q hpq = 2 := by
  have hB : ∀ r : Fin (m + 1 - (Fin.last m).val),
      G.maxDaughters ⟨(Fin.last m).val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩ ≤ 2 := fun r ↦ by
    have hr : ⟨(Fin.last m).val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩ = Fin.last m :=
      Fin.ext (by have := r.isLt; simp at this ⊢; omega)
    rw [hr, G.maxDaughters_eq_sup, Finset.sup_le_iff]; exact fun a _ ↦ hmax a
  refine (detExponent_castSucc_eq_card_threshold G (Fin.last m) p q hpq (fun _ ↦ 2) hB).trans ?_
  rw [Finset.filter_true_of_mem fun d' hd' ↦ ?_, Fintype.card_piFinset]
  · simp [Fin.val_last]
  · have h := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd' ⟨0, by simp⟩)).2
    have hd : (if hle : (Fin.last m).val ≤ (Fin.last m).val then
        d' ⟨(Fin.last m).val - (Fin.last m).val, by simp⟩ else 1) ≤ 2 := by simpa using h
    exact ⟨(G.mem_thresholdSet_penultimate _ p).mpr (hd.trans hp),
      (G.mem_thresholdSet_penultimate _ q).mpr (hd.trans hq)⟩

/-- Truncation invariance of determinant exponents (Appendix A, lines 2276--2278): truncating
`appEx2Graph` at the layer-2 pair `(x^{(2)}_3, x^{(2)}_4)` (0-indexed `(2, 3)`) gives the same
exponent `2` as the layer-1 pair `(x^{(1)}_1, x^{(1)}_2)` in `appEx1Graph`. -/
theorem appEx2_truncation_invariance :
    appEx2Graph.detExponent 1 2 3 (by decide) = 2 ∧
      appEx1Graph.detExponent 0 0 1 (by decide) = 2 :=
  ⟨detExponent_penultimate_two appEx2Graph (2 : Fin 4) (3 : Fin 4) (by decide)
      (fun a ↦ by fin_cases a <;> decide) (by decide) (by decide),
   detExponent_penultimate_two appEx1Graph (0 : Fin 2) (1 : Fin 2) (by decide)
      (fun a ↦ by fin_cases a <;> decide) (by decide) (by decide)⟩

/-! #### Joint Intended-Domain Witness for `CassGeneratorTower` (`L = 3`, `D = [2, 4, 7]`) -/

/-- Generators `(C₁, C₂, C₃)` in `Fin 7 → K` realizing the `D = [2, 4, 7]` subalgebra tower
(Appendix A Example 2) over any commutative ring `K`. -/
@[expose] def appEx2WitnessGen (K : Type*) [CommRing K] : Fin 3 → (Fin 7 → K) :=
  ![![0, 0, 0, 1, 1, 1, 1], ![0, 0, 1, 0, 0, 1, 1], ![0, 1, 0, 0, 1, 0, 1]]

private lemma appEx2Witness_adjoin_eq_top (K : Type*) [Field K] :
    Algebra.adjoin K (Set.range (appEx2WitnessGen K)) = ⊤ := by
  rw [eq_top_iff]; intro v _
  let S := Algebra.adjoin K (Set.range (appEx2WitnessGen K))
  let c1 := appEx2WitnessGen K 0; let c2 := appEx2WitnessGen K 1; let c3 := appEx2WitnessGen K 2
  have hc : ∀ i, appEx2WitnessGen K i ∈ S := fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩
  have h1c : ∀ i, 1 - appEx2WitnessGen K i ∈ S := fun i ↦
    Subalgebra.sub_mem _ (Subalgebra.one_mem _) (hc i)
  let f1 : Fin 7 → Fin 7 → K := fun k ↦ match k.val with | 0 | 1 | 2 => 1 - c1 | _ => c1
  let f2 : Fin 7 → Fin 7 → K := fun k ↦ match k.val with | 2 | 5 | 6 => c2 | _ => 1 - c2
  let f3 : Fin 7 → Fin 7 → K := fun k ↦ match k.val with
    | 2 => 1 | 1 | 4 | 6 => c3 | _ => 1 - c3
  have hsingle : ∀ k : Fin 7, Pi.single k (1 : K) ∈ S := fun k ↦ by
    have hmem : f1 k * f2 k * f3 k ∈ S := Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (by fin_cases k <;> first | exact hc _ | exact h1c _)
        (by fin_cases k <;> first | exact hc _ | exact h1c _))
      (by fin_cases k <;> first | exact hc _ | exact h1c _ | exact Subalgebra.one_mem _)
    convert hmem using 1
    ext i; simp only [Pi.mul_apply, Pi.single_apply]
    fin_cases k <;> dsimp only [f1, f2, f3] <;> simp only [Pi.sub_apply, Pi.one_apply] <;>
      fin_cases i <;> simp [c1, c2, c3, appEx2WitnessGen]
  rw [show v = ∑ k : Fin 7, v k • Pi.single k (1 : K) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  exact Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.smul_mem _ (hsingle k) _

private lemma appEx2Witness_finranks (K : Type*) [Field K] :
    Module.finrank K (genSubalgebra K (appEx2WitnessGen K) 0) = 2 ∧
      Module.finrank K (genSubalgebra K (appEx2WitnessGen K) 1) = 4 ∧
      Module.finrank K (genSubalgebra K (appEx2WitnessGen K) 2) = 7 := by
  let φ0 : (Fin 2 → K) →ₐ[K] (Fin 7 → K) :=
    AlgHom.pi fun i : Fin 7 ↦ Pi.evalAlgHom K (fun _ : Fin 2 ↦ K) (![0, 0, 0, 1, 1, 1, 1] i)
  let φ1 : (Fin 4 → K) →ₐ[K] (Fin 7 → K) :=
    AlgHom.pi fun i : Fin 7 ↦ Pi.evalAlgHom K (fun _ : Fin 4 ↦ K) (![0, 0, 1, 2, 2, 3, 3] i)
  have hfr : ∀ {m} (φ : (Fin m → K) →ₐ[K] (Fin 7 → K)), Function.Injective φ →
      Module.finrank K φ.range = m := fun φ hinj ↦ by
    change Module.finrank K (LinearMap.range φ.toLinearMap) = _
    rw [← (LinearEquiv.ofInjective φ.toLinearMap hinj).finrank_eq, Module.finrank_pi_fintype]; simp
  have hsub0 : genSubalgebra K (appEx2WitnessGen K) 0 = φ0.range := le_antisymm
    (by rw [genSubalgebra_zero, Algebra.adjoin_le_iff]; rintro _ rfl
        exact ⟨![0, 1], by ext i; fin_cases i <;> rfl⟩)
    (by rintro _ ⟨u, rfl⟩
        let c1 := appEx2WitnessGen K 0
        have hc1 : c1 ∈ genSubalgebra K (appEx2WitnessGen K) 0 := gen_mem_genSubalgebra K _ le_rfl
        change φ0 u ∈ _; rw [show φ0 u = u 0 • (1 - c1) + u 1 • c1 by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
          fin_cases i <;> simp [φ0, c1, appEx2WitnessGen]]
        exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.sub_mem _
          (Subalgebra.one_mem _) hc1) _) (Subalgebra.smul_mem _ hc1 _))
  have hsub1 : genSubalgebra K (appEx2WitnessGen K) 1 = φ1.range := le_antisymm
    (by rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, genSubalgebra_succ, Algebra.adjoin_le_iff]
        rintro _ (rfl | hx)
        · exact ⟨![0, 1, 0, 1], by ext i; fin_cases i <;> rfl⟩
        · rw [show (0 : Fin 2).castSucc = 0 from rfl, hsub0] at hx; rcases hx with ⟨u, rfl⟩
          exact ⟨![u 0, u 0, u 1, u 1], by ext i; fin_cases i <;> rfl⟩)
    (by rintro _ ⟨u, rfl⟩
        let c1 := appEx2WitnessGen K 0; let c2 := appEx2WitnessGen K 1
        have hc1 : c1 ∈ genSubalgebra K (appEx2WitnessGen K) 1 :=
          gen_mem_genSubalgebra K _ (by decide)
        have hc2 : c2 ∈ genSubalgebra K (appEx2WitnessGen K) 1 := gen_mem_genSubalgebra K _ le_rfl
        have h1c1 : 1 - c1 ∈ _ := Subalgebra.sub_mem _ (Subalgebra.one_mem _) hc1
        have h1c2 : 1 - c2 ∈ _ := Subalgebra.sub_mem _ (Subalgebra.one_mem _) hc2
        change φ1 u ∈ _
        rw [show φ1 u = u 0 • ((1 - c1) * (1 - c2)) + u 1 • ((1 - c1) * c2) +
            u 2 • (c1 * (1 - c2)) + u 3 • (c1 * c2) by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
            smul_eq_mul]; fin_cases i <;> simp [φ1, c1, c2, appEx2WitnessGen]]
        exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _
          (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ h1c1 h1c2) _)
          (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ h1c1 hc2) _))
          (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hc1 h1c2) _))
          (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hc1 hc2) _))
  refine ⟨hsub0 ▸ hfr φ0 fun u v h ↦ funext fun i ↦ by
      fin_cases i; exacts [congrFun h 0, congrFun h 3],
    hsub1 ▸ hfr φ1 fun u v h ↦ funext fun i ↦ by
      fin_cases i; exacts [congrFun h 0, congrFun h 2, congrFun h 3, congrFun h 5], ?_⟩
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, genSubalgebra_last, appEx2Witness_adjoin_eq_top,
    Subalgebra.topEquiv.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]; simp

/-- Joint intended-domain witness: an actual 3-layer `CassGeneratorTower` on
`Fin 7 → AlgebraicClosure ℚ` realizing layer dimensions `D = [2, 4, 7]` (Appendix A Example 2). -/
noncomputable def appEx2WitnessTower :
    CassGeneratorTower (AlgebraicClosure ℚ) (Fin 7 → AlgebraicClosure ℚ) 2 where
  gen := appEx2WitnessGen (AlgebraicClosure ℚ)
  adjoin_range_eq_top := appEx2Witness_adjoin_eq_top (AlgebraicClosure ℚ)
  finrank_strictMono := by
    have ⟨h0, h1, h2⟩ := appEx2Witness_finranks (AlgebraicClosure ℚ)
    exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      · change Module.finrank _ (genSubalgebra _ _ 0) < Module.finrank _ (genSubalgebra _ _ 1)
        omega
      · change Module.finrank _ (genSubalgebra _ _ 1) < Module.finrank _ (genSubalgebra _ _ 2)
        omega

/-- The witness tower `appEx2WitnessTower` has exact layer dimensions `D₁ = 2, D₂ = 4, D₃ = 7`. -/
theorem appEx2WitnessTower_dims :
    appEx2WitnessTower.dim 0 = 2 ∧ appEx2WitnessTower.dim 1 = 4 ∧ appEx2WitnessTower.dim 2 = 7 :=
  appEx2Witness_finranks (AlgebraicClosure ℚ)

/-- Instantiation of `CassGeneratorTower.monomialBasis` on `appEx2WitnessTower`. -/
noncomputable def appEx2WitnessMonomialBasis :
    Module.Basis appEx2WitnessTower.degeneracyGraph.monomialExponents
      (AlgebraicClosure ℚ) (Fin 7 → AlgebraicClosure ℚ) := appEx2WitnessTower.monomialBasis

/-- Each basis element of `appEx2WitnessMonomialBasis` is the corresponding generator monomial. -/
theorem appEx2WitnessMonomialBasis_apply
    (m : appEx2WitnessTower.degeneracyGraph.monomialExponents) :
    appEx2WitnessMonomialBasis m = genMonomial appEx2WitnessTower.gen m.1 :=
  appEx2WitnessTower.monomialBasis_apply m

/-! #### Example 3: `L = 4`, `D = [2, 4, 7, 12]`, `p₁ = [2, 2]`, `c₂ = [2, 1, 2, 2]`,
`c₃ = [2, 3, 1, 2, 2, 1, 1]` (lines 2254--2256 & 2287--2297) -/

/-- Degeneracy graph for Appendix A Example 3 (`L = 4`, `D = [2, 4, 7, 12]`, `p₁ = [2, 2]`,
`c₂ = [2, 1, 2, 2]`, `c₃ = [2, 3, 1, 2, 2, 1, 1]`). -/
abbrev appEx3Graph : DegeneracyGraphData 3 where
  dim i := match i.val with | 0 => 2 | 1 => 4 | 2 => 7 | _ => 12
  dim_pos i := by fin_cases i <;> decide
  dim_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> decide
  partSize i a := if i.val = 0 then 2 else if i.val = 1 then (if a.val = 1 then 1 else 2)
    else match a.val with | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 2 | _ => 1
  partSize_pos i a := by fin_cases i <;> fin_cases a <;> decide
  sum_partSize i := by fin_cases i <;> decide
  partSize_zero_mono _ := monotone_const

/-- The monomial basis of Appendix A Example 3 has cardinality `12 = D_4`. -/
theorem appEx3_card_monomialExponents : appEx3Graph.monomialExponents.card = 12 :=
  appEx3Graph.toLayeredTree.card_monomialExponents

/-- Determinant Conjectures 1 and 2 instantiated on the 4-layer graph `appEx3Graph`. -/
theorem appEx3_det_factorization {R : Type*} [CommRing R]
    (x : (i : Fin 4) → Fin (appEx3Graph.dim i) → R)
    (e : Fin (appEx3Graph.dim (Fin.last 3)) ≃ appEx3Graph.monomialExponents) :
    ∃ s : ℤˣ,
      (Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix appEx3Graph x)).det =
        (s : R) * (∏ p : Fin (appEx3Graph.dim 0), ∏ q : Fin (appEx3Graph.dim 0),
            if h : p < q then (x 0 p - x 0 q) ^ appEx3Graph.detExponent 0 p q h else 1) *
          ∏ i : Fin 3, ∏ a : Fin (appEx3Graph.dim i.castSucc),
            ∏ p ∈ appEx3Graph.block i a, ∏ q ∈ appEx3Graph.block i a,
              if h : p < q then
                (x i.succ p - x i.succ q) ^ appEx3Graph.detExponent i.succ p q h else 1 :=
  determinant_conjecture_1_and_2 appEx3Graph x e

private abbrev appEx3Survives (d : Fin 3 → ℕ) (a : Fin 2) : Prop :=
  let s2 : Finset (Fin 7) := Finset.univ.filter fun c ↦ d 2 ≤ appEx3Graph.partSize 2 c
  let s1 : Finset (Fin 4) := Finset.univ.filter fun b ↦ d 1 ≤ (appEx3Graph.block 1 b ∩ s2).card
  d 0 ≤ (appEx3Graph.block 0 a ∩ s1).card

private lemma mem_appEx3Graph_thresholdSet_zero (d : Fin 3 → ℕ) (a : Fin 2) :
    a ∈ appEx3Graph.thresholdSet 0 d ↔ appEx3Survives d a := by
  refine (appEx3Graph.mem_thresholdSet_castSucc 0 d a).trans ?_
  have hs2 : appEx3Graph.thresholdSet (1 : Fin 3).succ d =
      Finset.univ.filter fun c : Fin 7 ↦ d 2 ≤ appEx3Graph.partSize 2 c := by
    ext c; exact (appEx3Graph.mem_thresholdSet_penultimate d c).trans (by simp)
  have hs1 : appEx3Graph.thresholdSet (0 : Fin 3).succ d =
      Finset.univ.filter fun b : Fin (appEx3Graph.dim (0 : Fin 3).succ) ↦
        d 1 ≤ (appEx3Graph.block 1 b ∩
          Finset.univ.filter (fun c : Fin 7 ↦ d 2 ≤ appEx3Graph.partSize 2 c)).card := by
    ext b; refine (appEx3Graph.mem_thresholdSet_castSucc 1 d b).trans ?_
    rw [hs2]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [hs1]; exact Iff.rfl

/-- Explicit `detExponent` values for Appendix A Example 3: layer-1 exponent for `(0, 1)` is `5`,
and every final-layer (layer-3) exponent equals `1`. -/
theorem appEx3_detExponent_values :
    appEx3Graph.detExponent 0 0 1 (by decide) = 5 ∧
      ∀ (p q : Fin (appEx3Graph.dim 3)) (hpq : p < q), appEx3Graph.detExponent 3 p q hpq = 1 := by
  refine ⟨?_, fun p q hpq ↦ appEx3Graph.detExponent_last p q hpq⟩
  let B : Fin (3 - (0 : Fin 3).val) → ℕ := ![2, 2, 3]
  have hmax : ∀ r : Fin (3 - (0 : Fin 3).val),
      appEx3Graph.maxDaughters ⟨(0 : Fin 3).val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩ ≤ B r := by
    intro r; fin_cases r <;>
      · rw [appEx3Graph.maxDaughters_eq_sup, Finset.sup_le_iff]; intro a _; fin_cases a <;> decide
  refine (detExponent_castSucc_eq_card_threshold appEx3Graph 0 (0 : Fin 2) (1 : Fin 2) (by decide) B
    hmax).trans ?_
  trans ((Fintype.piFinset fun r : Fin 3 ↦ Finset.Icc 1 (B r)).filter fun d ↦
      appEx3Survives d 0 ∧ appEx3Survives d 1).card
  · congr 1; ext d; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
    rw [show (fun s : Fin 3 ↦ if h : (0 : Fin 3).val ≤ s.val then
      d ⟨s.val - (0 : Fin 3).val, by omega⟩ else 1) = d by ext s; simp]
    exact and_congr (mem_appEx3Graph_thresholdSet_zero d 0) (mem_appEx3Graph_thresholdSet_zero d 1)
  · decide

/-! ### Section 2.3 Errata Counterexamples on a Genuine 3-Layer `CassGeneratorTower` -/

private lemma thresholdSet_ones_eq_univ {n : ℕ} (G : DegeneracyGraphData n) (i : Fin (n + 1)) :
    G.thresholdSet i (fun _ ↦ 1) = Finset.univ := by
  induction i using Fin.reverseInduction with
  | last => exact G.thresholdSet_last _
  | cast j ih =>
    ext a; simp only [Finset.mem_univ, iff_true]
    rw [G.mem_thresholdSet_castSucc, ih, Finset.inter_univ, G.card_block]
    exact G.partSize_pos j a

/-- Source erratum counterexample (`PaperV6.tex`, `arXiv:2603.05259v2`, Section 2.3, lines
526--527): on the genuine 3-layer `CassGeneratorTower` `appEx2WitnessTower` with
`D₁ = 2 < D₂ = 4 < D₃ = 7` over `AlgebraicClosure ℚ`, the canonical trace pairing
`⟨C^{0}, C^{0}⟩ = ⟨1, 1⟩ = D₃ = 7` does not equal the printed `D₂`-term sum
`∑_{I = 0}^{D₂ - 1} M_{I, 0} * M_{I, 0} = 4` (for any injection `ι : Fin D₂ ↪ Fin D₃`). -/
theorem trace_pairing_printed_D2_counterexample :
    let K := AlgebraicClosure ℚ
    let A := Fin 7 → K
    let T := appEx2WitnessTower
    let G := T.degeneracyGraph
    let m0 : G.monomialExponents := ⟨fun _ ↦ 0, by
      rw [DegeneracyGraphData.mem_monomialExponents]
      have hones : (fun _ : Fin 2 ↦ (0 : ℕ) + 1) = fun _ ↦ 1 := rfl
      rw [hones, thresholdSet_ones_eq_univ G 0, Finset.card_univ, Fintype.card_fin]
      exact G.dim_pos 0⟩
    let B := canonicalTracePairing K A
    (2 ≤ T.dim 0 ∧ T.dim 0 = 2 ∧ T.dim 1 = 4 ∧ T.dim 2 = 7) ∧
      (∀ I J : Fin (T.dim (Fin.last 2)),
        B (T.proj (Fin.last 2) I) (T.proj (Fin.last 2) J) = if I = J then 1 else 0) ∧
      (B (genMonomial T.gen m0.1) (genMonomial T.gen m0.1) =
        ∑ I : Fin (T.dim (Fin.last 2)),
          changeOfBasisMatrix G T.eigenvalue I m0 * changeOfBasisMatrix G T.eigenvalue I m0) ∧
      (∀ ι : Fin (T.dim 1) ↪ Fin (T.dim (Fin.last 2)),
        B (genMonomial T.gen m0.1) (genMonomial T.gen m0.1) ≠
          ∑ I : Fin (T.dim 1),
            changeOfBasisMatrix G T.eigenvalue (ι I) m0 *
              changeOfBasisMatrix G T.eigenvalue (ι I) m0) := by
  classical
  intro K A T G m0 B
  have ⟨hd0, hd1, hd2⟩ := appEx2WitnessTower_dims
  have hB : ∀ I J : Fin (T.dim (Fin.last 2)),
      B (T.proj (Fin.last 2) I) (T.proj (Fin.last 2) J) = if I = J then 1 else 0 := by
    intro I J
    have hfin : Finite (A →ₐ[K] K) := Finite.algHom K A K
    let : Fintype (A →ₐ[K] K) := Fintype.ofFinite (A →ₐ[K] K)
    have hsub := canonicalTracePairing_subalgebra_primitiveIdempotent (K := K) (A := A)
      (T.subalgebra (Fin.last 2)) (T.primEquiv (Fin.last 2) I).2 (T.primEquiv (Fin.last 2) J).2
    have hproj : ∀ k : Fin (T.dim (Fin.last 2)),
        T.proj (Fin.last 2) k = ((T.primEquiv (Fin.last 2) k).1 : A) :=
      fun k ↦ T.proj_def (Fin.last 2) k
    change canonicalTracePairing K A (T.proj (Fin.last 2) I) (T.proj (Fin.last 2) J) = _
    rw [hproj I, hproj J, hsub]
    by_cases hIJ : I = J
    · subst hIJ; simp only [↓reduceIte]
      have hcard1 : (Finset.univ.filter fun χ : A →ₐ[K] K ↦
          χ ((T.primEquiv (Fin.last 2) I).1 : A) = 1).card = 1 := by
        have htop : T.subalgebra (Fin.last 2) = ⊤ := T.subalgebra_last
        have : IsSemisimpleRing (T.subalgebra (Fin.last 2)) :=
          T.isSemisimpleRing_subalgebra (Fin.last 2)
        obtain ⟨ψ, hψ, _⟩ := Algebra.exists_character_of_isPrimitiveIdempotent K
          (T.subalgebra (Fin.last 2)) (T.primEquiv (Fin.last 2) I).2
        let eTop : A ≃ₐ[K] T.subalgebra (Fin.last 2) :=
          ((Subalgebra.equivOfEq _ _ htop).trans Subalgebra.topEquiv).symm
        let χ₀ : A →ₐ[K] K := ψ.comp eTop.toAlgHom
        have hval_eTop : ∀ a : A, ((eTop a : T.subalgebra (Fin.last 2)) : A) = a := fun _ ↦ rfl
        have hfilt : (Finset.univ.filter fun χ : A →ₐ[K] K ↦
            χ ((T.primEquiv (Fin.last 2) I).1 : A) = 1) = {χ₀} := by
          ext χ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hχ
            have hcomp : χ.comp (T.subalgebra (Fin.last 2)).val = ψ :=
              Algebra.eq_character_of_apply_primitiveIdempotent_eq_one K
                (T.subalgebra (Fin.last 2)) (by change χ ((_ : T.subalgebra (Fin.last 2)) : A) = 1
                                                rw [hψ]; exact hχ)
            ext a
            have ha := DFunLike.congr_fun hcomp (eTop a)
            simpa [χ₀, hval_eTop] using ha
          · rintro rfl
            have hval : eTop ((T.primEquiv (Fin.last 2) I).1 : A) =
                (T.primEquiv (Fin.last 2) I).1 := Subtype.ext rfl
            change ψ (eTop ((T.primEquiv (Fin.last 2) I).1 : A)) = 1
            rw [hval, ← hψ, Algebra.apply_primitiveIdempotentOfCharacter_self]
        rw [hfilt, Finset.card_singleton]
      rw [hcard1]; simp
    · have hne : (T.primEquiv (Fin.last 2) I).1 ≠ (T.primEquiv (Fin.last 2) J).1 := fun h ↦
        hIJ ((T.primEquiv (Fin.last 2)).injective (Subtype.ext h))
      rw [ite_eq_right hne, ite_eq_right hIJ]
  have hrepaired : B (genMonomial T.gen m0.1) (genMonomial T.gen m0.1) =
      ∑ I : Fin (T.dim (Fin.last 2)),
        changeOfBasisMatrix G T.eigenvalue I m0 * changeOfBasisMatrix G T.eigenvalue I m0 := by
    have h := bilin_genMonomial_eq_sum G (T.proj_complete (Fin.last 2)) T.eigenvalue B hB m0 m0
    have hgen : (fun k ↦ ∑ l : Fin (G.dim (Fin.last 2)),
        T.eigenvalue k (G.toLayeredTree.ancestor l k) • T.proj (Fin.last 2) l) = T.gen :=
      funext fun k ↦ (T.gen_eq_sum_finalProj k).symm
    dsimp only at h
    rwa [hgen] at h
  refine ⟨⟨by change 2 ≤ appEx2WitnessTower.dim 0; omega, hd0, hd1, hd2⟩, hB, hrepaired,
    fun ι hEq ↦ ?_⟩
  have hM : ∀ I : Fin (T.dim (Fin.last 2)), changeOfBasisMatrix G T.eigenvalue I m0 = 1 :=
    fun I ↦ by change ∏ k : Fin 3, T.eigenvalue k (G.toLayeredTree.ancestor I k) ^ (0 : ℕ) = 1; simp
  rw [hrepaired] at hEq
  simp only [hM, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hEq
  have hdimL : T.dim (Fin.last 2) = 7 := hd2
  have hdim1 : T.dim 1 = 4 := hd1
  rw [hdimL, hdim1] at hEq
  norm_num at hEq

/-- Source erratum counterexample (`PaperV6.tex`, `arXiv:2603.05259v2`, Section 2.3, line 531):
on the genuine 3-layer `CassGeneratorTower` `appEx2WitnessTower` (with `D₁ = 2 < D₂ = 4 < D₃ = 7`
over `AlgebraicClosure ℚ`), for any column bijection `e : Fin D₃ ≃ G.monomialExponents`, the
printed single-monomial formula `1 = (∑_I M⁻¹_{m, I}) • C^m` (missing the outer `∑_m`) fails:
there exists `m ∈ G.monomialExponents` for which `(∑_I M⁻¹_{m, I}) • C^m ≠ 1`. -/
theorem unit_expansion_printed_missing_sum_counterexample
    (e : Fin (appEx2WitnessTower.degeneracyGraph.dim (Fin.last 2)) ≃
      appEx2WitnessTower.degeneracyGraph.monomialExponents) :
    let T := appEx2WitnessTower
    let G := T.degeneracyGraph
    let M : Matrix (Fin (G.dim (Fin.last 2))) (Fin (G.dim (Fin.last 2))) (AlgebraicClosure ℚ) :=
      Matrix.reindex (Equiv.refl _) e.symm (changeOfBasisMatrix G T.eigenvalue)
    ∃ m : G.monomialExponents,
      (∑ leaf : Fin (G.dim (Fin.last 2)), M⁻¹ (e.symm m) leaf) • genMonomial T.gen m.1 ≠
        (1 : Fin 7 → AlgebraicClosure ℚ) := by
  intro T G M
  have ⟨hd0, _, _⟩ := appEx2WitnessTower_dims
  have h1mem : (![1, 0, 0] : Fin 3 → ℕ) ∈ G.monomialExponents := by
    rw [DegeneracyGraphData.mem_monomialExponents]
    have hones : (fun r : Fin 2 ↦ (![1, 0, 0] : Fin 3 → ℕ) r.succ + 1) = fun _ ↦ 1 := by
      ext r; fin_cases r <;> rfl
    rw [hones, thresholdSet_ones_eq_univ G 0, Finset.card_univ, Fintype.card_fin]
    change 1 < appEx2WitnessTower.dim 0; omega
  let m₁ : G.monomialExponents := ⟨![1, 0, 0], h1mem⟩
  refine ⟨m₁, fun hEq ↦ ?_⟩
  have hgen : genMonomial T.gen m₁.1 = T.gen 0 := by
    simp [genMonomial_def, Fin.prod_univ_three, m₁]
  rw [hgen] at hEq
  have h0 : ((∑ leaf : Fin (G.dim (Fin.last 2)), M⁻¹ (e.symm m₁) leaf) • T.gen 0) (0 : Fin 7) =
      (1 : Fin 7 → AlgebraicClosure ℚ) (0 : Fin 7) := congrFun hEq 0
  have h0_zero : T.gen 0 (0 : Fin 7) = 0 := rfl
  change (∑ leaf : Fin (G.dim (Fin.last 2)), M⁻¹ (e.symm m₁) leaf) * T.gen 0 0 = 1 at h0
  rw [h0_zero, mul_zero] at h0
  exact zero_ne_one h0

end Papers.arxiv_2603_05259
