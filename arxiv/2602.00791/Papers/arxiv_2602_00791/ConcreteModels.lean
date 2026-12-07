module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.Constants
public import Papers.arxiv_2602_00791.ProcessBuilder

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Concrete Directed Mixing Graphs, Routing, and Quadratic Loss Models for `Spod-GT`

Reusable `completeDirectedRouting`, asymmetric and symmetric `Fin 2` mixing graphs
(`finTwoAsymmMixingGraph`, `finTwoSymmMixingGraph`), exact stationary vectors, contraction rate
evaluators, and shifted quadratic `DecentralizedLoss` builders (`mkQuadLoss`) for `Witness` and
`ErrataCounterexamples` in `arXiv:2602.00791v1`.

## Main declarations

* `completeDirectedRouting`, `completeDirectedRouting_maxLength`,
  `completeDirectedRouting_maxEdgeUtility`: 1-edge direct routing on complete graphs.
* `finTwoAsymmMixingGraph`, `finTwoSymmMixingGraph`: 2-client directed mixing graphs.
* `finTwoAsymmMixingGraph_statVecs`, `finTwoSymmMixingGraph_statVecs`: exact `φ̂` and `π̂`.
* `finTwoAsymm_rates`, `finTwoSymm_rates_one`: exact contraction and variance rates under constant
  or unit link probabilities.
* `mkQuadLoss`, `quadPairLoss`, `quadPairDiv`: shifted scaled quadratic loss family and concrete
  heterogeneous 2-client benchmark (`F_0 ≠ F_1`, `globalGrad = id`, `L̄ = 1`, `F^* = 1 / 2`).
* `prodMeasure_real_pi`, `integral_ge_const_mul_real_of_nonneg`: finite-cylinder measure and
  lower-bound expectation helpers on `ProdOmega m`.

## Source correspondence

Concrete testbeds realizing `Assumptions 4.1–4.5` for `Witness` and `ErrataCounterexamples`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section ConcreteRoutingAndGraphs

/-- Direct 1-edge `DirectedRouting` whenever every off-diagonal entry of `A` is strictly positive.
-/
@[expose]
def completeDirectedRouting {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hpos : ∀ i j : Fin m, i ≠ j → 0 < A i j) : Matrix.DirectedRouting A where
  path u v :=
    if h : u = v then h ▸ TauCeti.ArrowWalk.nil u
    else (TauCeti.ArrowWalk.nil u).cons ⟨hpos u v h⟩
  path_isPath u v := by
    by_cases h : u = v
    · subst h; simp only [↓reduceDIte]; rw [TauCeti.ArrowWalk.isPath_def]; simp
    · simp only [h, ↓reduceDIte]
      rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons]
      simp [h]

lemma completeDirectedRouting_maxLength {m : ℕ} (hm : 2 ≤ m) {A : Matrix (Fin m) (Fin m) ℝ}
    (hpos : ∀ i j : Fin m, i ≠ j → 0 < A i j) :
    (completeDirectedRouting hpos).maxLength = 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [Matrix.DirectedRouting.maxLength_def]
  refine le_antisymm (Finset.sup_le fun ⟨u, v⟩ _ ↦ ?_) ?_
  · by_cases h : u = v
    · subst h; simp [completeDirectedRouting]
    · simp [completeDirectedRouting, h]
  · have hne : (0 : Fin m) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; norm_num at this
    have h1 : ((completeDirectedRouting hpos).path 0 ⟨1, by omega⟩).length = 1 := by
      simp [completeDirectedRouting, hne]
    exact h1 ▸ Finset.le_sup (f := fun p : Fin m × Fin m ↦
      ((completeDirectedRouting hpos).path p.1 p.2).length) (Finset.mem_univ (0, ⟨1, by omega⟩))

lemma completeDirectedRouting_maxEdgeUtility {m : ℕ} (hm : 2 ≤ m) {A : Matrix (Fin m) (Fin m) ℝ}
    (hpos : ∀ i j : Fin m, i ≠ j → 0 < A i j) :
    Matrix.maxEdgeUtility (completeDirectedRouting hpos) = 1 := by
  have : NeZero m := ⟨by omega⟩
  have hedge : ∀ i j : Fin m,
      Matrix.edgeUtility (completeDirectedRouting hpos) i j = if i = j then 0 else 1 := by
    intro i j
    rw [Matrix.edgeUtility_def]
    have hsub : (Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p ↦ (i, j) ∈ Matrix.walkEdgePairs ((completeDirectedRouting hpos).path p.1 p.2)) =
        if i = j then ∅ else {(i, j)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, apply_ite ((u, v) ∈ ·),
        Finset.notMem_empty, Finset.mem_singleton]
      by_cases hp : u = v
      · have hwp : Matrix.walkEdgePairs ((completeDirectedRouting hpos).path u v) = [] := by
          cases hp; simp [completeDirectedRouting]
        rw [hwp]; split_ifs with hij
        · simp
        · refine ⟨fun hmem ↦ by simp at hmem, fun heq ↦ ?_⟩
          rw [Prod.ext_iff] at heq
          exact absurd (heq.1.symm.trans (hp.trans heq.2)) hij
      · have hwp : Matrix.walkEdgePairs ((completeDirectedRouting hpos).path u v) =
            [(u, v)] := by
          simp [completeDirectedRouting, hp]
        rw [hwp, List.mem_singleton, Prod.ext_iff, Prod.ext_iff]
        split_ifs with hij
        · exact ⟨fun ⟨h1, h2⟩ ↦ hp (h1.symm.trans (hij.trans h2)), fun h ↦ by cases h⟩
        · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    rw [hsub]
    split_ifs <;> simp
  rw [Matrix.maxEdgeUtility_def]
  refine le_antisymm (Finset.sup_le fun e _ ↦ ?_) ?_
  · rw [hedge]; split_ifs <;> omega
  · have hne : (0 : Fin m) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; norm_num at this
    have h1 := hedge 0 ⟨1, by omega⟩
    simp only [hne, ↓reduceIte] at h1
    exact h1 ▸ Finset.le_sup (f := fun e : Fin m × Fin m ↦
      Matrix.edgeUtility (completeDirectedRouting hpos) e.1 e.2)
      (Finset.mem_univ (0, ⟨1, by omega⟩))

/-- Concrete asymmetric 2-client `MixingGraph` with `A = ![![2/3, 1/3], ![1/2, 1/2]]` and
`B = ![![1/2, 1/3], ![1/2, 2/3]]` so left and right Perron vectors differ (`φ̂ ≠ π̂`). -/
@[expose]
def finTwoAsymmMixingGraph : MixingGraph 2 where
  hm := le_rfl
  A := Matrix.finTwoAsymmRowStochastic
  B := Matrix.of ![![(1 / 2 : ℝ), 1 / 3], ![1 / 2, 2 / 3]]
  A_rowStoch := Matrix.finTwoDirectedContraction_witness.1
  B_colStoch := Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num, fun j ↦ by
    fin_cases j <;> norm_num [Fin.sum_univ_two]⟩
  A_diag_pos i := by
    have hA : Matrix.finTwoAsymmRowStochastic =
        Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 2, 1 / 2]] := rfl
    fin_cases i <;> norm_num [hA]
  B_diag_pos i := by fin_cases i <;> norm_num
  A_irred := Matrix.finTwoDirectedContraction_witness.2.1
  B_irred := (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num).mpr fun i j ↦
    ⟨1, le_rfl, by fin_cases i <;> fin_cases j <;> norm_num⟩

/-- Concrete symmetric uniform 2-client `MixingGraph` (`A = B = ![![1/2, 1/2], ![1/2, 1/2]]`). -/
@[expose]
def finTwoSymmMixingGraph : MixingGraph 2 where
  hm := le_rfl
  A := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]]
  B := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]]
  A_rowStoch := Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num, fun i ↦ by
    fin_cases i <;> norm_num [Fin.sum_univ_two]⟩
  B_colStoch := Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num, fun j ↦ by
    fin_cases j <;> norm_num [Fin.sum_univ_two]⟩
  A_diag_pos i := by fin_cases i <;> norm_num
  B_diag_pos i := by fin_cases i <;> norm_num
  A_irred := (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num).mpr fun i j ↦
    ⟨1, le_rfl, by fin_cases i <;> fin_cases j <;> norm_num⟩
  B_irred := (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num).mpr fun i j ↦
    ⟨1, le_rfl, by fin_cases i <;> fin_cases j <;> norm_num⟩

lemma finTwoAsymmMixingGraph_A_pos :
    ∀ i j : Fin 2, i ≠ j → 0 < finTwoAsymmMixingGraph.A i j := by
  have hA : finTwoAsymmMixingGraph.A = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 2, 1 / 2]] := rfl
  intro i j hij
  rw [hA]
  fin_cases i <;> fin_cases j <;> simp_all

lemma finTwoAsymmMixingGraph_B_pos :
    ∀ i j : Fin 2, i ≠ j → 0 < finTwoAsymmMixingGraph.B i j := by
  have hB : finTwoAsymmMixingGraph.B =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 3], ![1 / 2, 2 / 3]] := rfl
  intro i j hij
  rw [hB]
  fin_cases i <;> fin_cases j <;> simp_all

lemma finTwoSymmMixingGraph_A_pos :
    ∀ i j : Fin 2, i ≠ j → 0 < finTwoSymmMixingGraph.A i j := by
  have hA : finTwoSymmMixingGraph.A = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
  intro i j hij
  rw [hA]
  fin_cases i <;> fin_cases j <;> simp_all

lemma finTwoSymmMixingGraph_B_pos :
    ∀ i j : Fin 2, i ≠ j → 0 < finTwoSymmMixingGraph.B i j := by
  have hB : finTwoSymmMixingGraph.B = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
  intro i j hij
  rw [hB]
  fin_cases i <;> fin_cases j <;> simp_all

lemma finTwoAsymmMixingGraph_statVecs {n : ℕ} {P : DecentralizedLoss 2 n}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P finTwoAsymmMixingGraph μ) {q : ℝ} (hq : ∀ i j, S.pHat i j = q) :
    phiHat S = ![(3 / 5 : ℝ), 2 / 5] ∧ piHat S = ![(2 / 5 : ℝ), 3 / 5] := by
  let vA : Fin 2 → ℝ := ![(3 / 5 : ℝ), 2 / 5]
  let vB : Fin 2 → ℝ := ![(2 / 5 : ℝ), 3 / 5]
  have hvA_pos : ∀ i, 0 < vA i := fun i ↦ by fin_cases i <;> norm_num [vA]
  have hvA_sum : ∑ i, vA i = 1 := by norm_num [vA, Fin.sum_univ_two]
  have hvB_pos : ∀ i, 0 < vB i := fun i ↦ by fin_cases i <;> norm_num [vB]
  have hvB_sum : ∑ i, vB i = 1 := by norm_num [vB, Fin.sum_univ_two]
  have hA : finTwoAsymmMixingGraph.A = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 2, 1 / 2]] := rfl
  have hB : finTwoAsymmMixingGraph.B =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 3], ![1 / 2, 2 / 3]] := rfl
  have huniqA := Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    (expectedRowMatrix_mem_rowStochastic finTwoAsymmMixingGraph
      (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one)
    (expectedRowMatrix_isIrreducible finTwoAsymmMixingGraph S.pHat_pos S.pHat_le_one)
  have huniqB := Matrix.existsUnique_rightStationaryVec_of_isIrreducible_colStochastic
    (expectedColMatrix_mem_colStochastic finTwoAsymmMixingGraph
      (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one)
    (expectedColMatrix_isIrreducible finTwoAsymmMixingGraph S.pHat_pos S.pHat_le_one)
  have hvA0 : (vA ᵥ* expectedRowMatrix finTwoAsymmMixingGraph S.pHat) 0 = vA 0 := by
    rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.col_apply, Matrix.col_apply,
      expectedRowMatrix_apply_self, expectedRowMatrix_apply_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
    simp only [hq, hA, vA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
    rw [hf, Finset.sum_singleton]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hvA1 : (vA ᵥ* expectedRowMatrix finTwoAsymmMixingGraph S.pHat) 1 = vA 1 := by
    rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.col_apply, Matrix.col_apply,
      expectedRowMatrix_apply_ne _ _ (by decide : (0 : Fin 2) ≠ 1), expectedRowMatrix_apply_self]
    simp only [hq, hA, vA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
    rw [hf, Finset.sum_singleton]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hvB0 : (expectedColMatrix finTwoAsymmMixingGraph S.pHat *ᵥ vB) 0 = vB 0 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Matrix.row_apply,
      expectedColMatrix_apply_self, expectedColMatrix_apply_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
    simp only [hq, hB, vB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
    rw [hf, Finset.sum_singleton]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hvB1 : (expectedColMatrix finTwoAsymmMixingGraph S.pHat *ᵥ vB) 1 = vB 1 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Matrix.row_apply,
      expectedColMatrix_apply_ne _ _ (by decide : (1 : Fin 2) ≠ 0), expectedColMatrix_apply_self]
    simp only [hq, hB, vB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
    rw [hf, Finset.sum_singleton]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hvA_eq : vA ᵥ* expectedRowMatrix finTwoAsymmMixingGraph S.pHat = vA := by
    ext j; fin_cases j <;> [exact hvA0; exact hvA1]
  have hvB_eq : expectedColMatrix finTwoAsymmMixingGraph S.pHat *ᵥ vB = vB := by
    ext i; fin_cases i <;> [exact hvB0; exact hvB1]
  exact ⟨huniqA.unique ⟨phiHat_pos S, phiHat_sum S, phiHat_vecMul S⟩ ⟨hvA_pos, hvA_sum, hvA_eq⟩,
    huniqB.unique ⟨piHat_pos S, piHat_sum S, piHat_mulVec S⟩ ⟨hvB_pos, hvB_sum, hvB_eq⟩⟩

lemma finTwoAsymmMixingGraph_phiHat_ne_piHat {n : ℕ} {P : DecentralizedLoss 2 n}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P finTwoAsymmMixingGraph μ) {q : ℝ} (hq : ∀ i j, S.pHat i j = q) :
    phiHat S ≠ piHat S := by
  obtain ⟨hphi, hpi⟩ := finTwoAsymmMixingGraph_statVecs S hq
  intro heq
  have h0 := congrFun (hphi.symm.trans (heq.trans hpi)) 0
  norm_num at h0

lemma finTwoSymmMixingGraph_statVecs {n : ℕ} {P : DecentralizedLoss 2 n}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P finTwoSymmMixingGraph μ) (hsym : S.pHat 0 1 = S.pHat 1 0) :
    phiHat S = ![(1 / 2 : ℝ), 1 / 2] ∧ piHat S = ![(1 / 2 : ℝ), 1 / 2] := by
  let v : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hv_sum : ∑ i, v i = 1 := by norm_num [v, Fin.sum_univ_two]
  have hA : finTwoSymmMixingGraph.A = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
  have hB : finTwoSymmMixingGraph.B = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
  have huniqA := Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    (expectedRowMatrix_mem_rowStochastic finTwoSymmMixingGraph
      (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one)
    (expectedRowMatrix_isIrreducible finTwoSymmMixingGraph S.pHat_pos S.pHat_le_one)
  have huniqB := Matrix.existsUnique_rightStationaryVec_of_isIrreducible_colStochastic
    (expectedColMatrix_mem_colStochastic finTwoSymmMixingGraph
      (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one)
    (expectedColMatrix_isIrreducible finTwoSymmMixingGraph S.pHat_pos S.pHat_le_one)
  have hvA0 : (v ᵥ* expectedRowMatrix finTwoSymmMixingGraph S.pHat) 0 = v 0 := by
    rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.col_apply, Matrix.col_apply,
      expectedRowMatrix_apply_self, expectedRowMatrix_apply_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
    simp only [hA, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
    rw [hf, Finset.sum_singleton, hsym]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hvA1 : (v ᵥ* expectedRowMatrix finTwoSymmMixingGraph S.pHat) 1 = v 1 := by
    rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.col_apply, Matrix.col_apply,
      expectedRowMatrix_apply_ne _ _ (by decide : (0 : Fin 2) ≠ 1), expectedRowMatrix_apply_self]
    simp only [hA, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
    rw [hf, Finset.sum_singleton, hsym]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hvB0 : (expectedColMatrix finTwoSymmMixingGraph S.pHat *ᵥ v) 0 = v 0 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Matrix.row_apply,
      expectedColMatrix_apply_self, expectedColMatrix_apply_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
    simp only [hB, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
    rw [hf, Finset.sum_singleton, hsym]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hvB1 : (expectedColMatrix finTwoSymmMixingGraph S.pHat *ᵥ v) 1 = v 1 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Matrix.row_apply,
      expectedColMatrix_apply_ne _ _ (by decide : (1 : Fin 2) ≠ 0), expectedColMatrix_apply_self]
    simp only [hB, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
    rw [hf, Finset.sum_singleton, hsym]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hvA : v ᵥ* expectedRowMatrix finTwoSymmMixingGraph S.pHat = v := by
    ext j; fin_cases j <;> [exact hvA0; exact hvA1]
  have hvB : expectedColMatrix finTwoSymmMixingGraph S.pHat *ᵥ v = v := by
    ext i; fin_cases i <;> [exact hvB0; exact hvB1]
  exact ⟨huniqA.unique ⟨phiHat_pos S, phiHat_sum S, phiHat_vecMul S⟩ ⟨hv_pos, hv_sum, hvA⟩,
    huniqB.unique ⟨piHat_pos S, piHat_sum S, piHat_mulVec S⟩ ⟨hv_pos, hv_sum, hvB⟩⟩

/-- Construct a `DecentralizedLoss` of shifted scaled quadratics `F_i(x) = (w_i / 2) ‖x - c_i‖²`
with `L_i = w_i > 0` and exact gradient `∇F_i(x) = w_i • (x - c_i)`. -/
@[expose]
def mkQuadLoss {m n : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : DecentralizedLoss m n where
  F i x := (w i / 2) * ‖x - c i‖ ^ 2
  gradF i x := w i • (x - c i)
  L := w
  L_pos := hw
  smooth i := by
    refine ⟨(hw i).le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hbase := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c i)
      have hshift : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - c i)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
        (hasFDerivAt_id x).sub_const (c i)
      have hcomp := (hbase.comp x hshift).const_smul (w i)
      have hcongr : (w i • (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 / 2) ∘ fun y ↦ y - c i) =
          fun y ↦ (w i / 2) * ‖y - c i‖ ^ 2 := by
        ext y; simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]; ring
      rw [hcongr] at hcomp
      refine hcomp.congr_fderiv ?_
      ext v
      simp [smul_apply]
    · have hsub : w i • (x - c i) - w i • (y - c i) = w i • (x - y) := by
        rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [hsub, norm_smul, Real.norm_of_nonneg (hw i).le]

lemma mkQuadLoss_F {m n : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    (mkQuadLoss w hw c).F i x = (w i / 2) * ‖x - c i‖ ^ 2 := rfl

lemma mkQuadLoss_gradF {m n : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    (mkQuadLoss w hw c).gradF i x = w i • (x - c i) := rfl

lemma mkQuadLoss_L {m n : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (mkQuadLoss w hw c).L i = w i := rfl

/-- Standard unit basis vector `e₀ ∈ ℝ^1`. -/
@[expose]
def e0Vec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

lemma norm_e0Vec : ‖e0Vec‖ = 1 := by
  simp [e0Vec]

lemma norm_sq_e0Vec : ‖e0Vec‖ ^ 2 = 1 := by
  simp [e0Vec]

lemma e0Vec_apply_zero : e0Vec 0 = 1 := by
  simp [e0Vec]

/-- Concrete heterogeneous 2-client 1D loss `F₀(x) = ‖x - e₀‖² / 2`, `F₁(x) = ‖x + e₀‖² / 2`,
satisfying `globalF x = (‖x‖² + 1) / 2`, `globalGrad x = x`, `globalLip = 1`, `F^* = 1 / 2`. -/
@[expose]
def quadPairLoss : DecentralizedLoss 2 1 :=
  mkQuadLoss (m := 2) (n := 1) ![1, 1] (fun i ↦ by fin_cases i <;> norm_num) ![e0Vec, -e0Vec]

lemma quadPairLoss_gradF_zero (x : EuclideanSpace ℝ (Fin 1)) :
    quadPairLoss.gradF 0 x = x - e0Vec := by
  simp [quadPairLoss, mkQuadLoss_gradF]

lemma quadPairLoss_gradF_one (x : EuclideanSpace ℝ (Fin 1)) :
    quadPairLoss.gradF 1 x = x + e0Vec := by
  simp [quadPairLoss, mkQuadLoss_gradF, sub_neg_eq_add]

lemma quadPairLoss_L (i : Fin 2) : quadPairLoss.L i = 1 := by
  fin_cases i <;> rfl

lemma quadPairLoss_globalGrad (x : EuclideanSpace ℝ (Fin 1)) :
    globalGrad quadPairLoss x = x := by
  rw [globalGrad_def, Fin.sum_univ_two, quadPairLoss_gradF_zero, quadPairLoss_gradF_one]
  ext j
  fin_cases j
  norm_num [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply]
  ring

lemma quadPairLoss_globalF (x : EuclideanSpace ℝ (Fin 1)) :
    globalF quadPairLoss x = (‖x‖ ^ 2 + 1) / 2 := by
  rw [globalF_def, Fin.sum_univ_two]
  change ((2 : ℕ) : ℝ)⁻¹ * (((![1, 1] : Fin 2 → ℝ) 0 / 2) * ‖x - e0Vec‖ ^ 2 +
    ((![1, 1] : Fin 2 → ℝ) 1 / 2) * ‖x - (-e0Vec)‖ ^ 2) = (‖x‖ ^ 2 + 1) / 2
  have h1 : ‖x - e0Vec‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, e0Vec⟫ + ‖e0Vec‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have h2 : ‖x - (-e0Vec)‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, e0Vec⟫ + ‖e0Vec‖ ^ 2 := by
    rw [sub_neg_eq_add, norm_add_sq_real]
  rw [h1, h2, norm_sq_e0Vec]
  norm_num; ring

lemma quadPairLoss_globalLip : globalLip quadPairLoss = 1 := by
  rw [globalLip_def, Fin.sum_univ_two, quadPairLoss_L 0, quadPairLoss_L 1]
  norm_num

lemma quadPairLoss_bddBelow : BddBelow (Set.range (globalF quadPairLoss)) := by
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [quadPairLoss_globalF]
  linarith [sq_nonneg ‖x‖]

lemma quadPairLoss_FStar : FStar quadPairLoss = 1 / 2 := by
  rw [FStar_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le quadPairLoss_bddBelow ⟨0, ?_⟩
    simp [quadPairLoss_globalF]
  · refine le_csInf ⟨globalF quadPairLoss 0, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    rw [quadPairLoss_globalF]
    linarith [sq_nonneg ‖x‖]

/-- Explicit `GradDiversity` witness `δ₀ = δ₁ = ![2, 2]` for `quadPairLoss`. -/
@[expose]
def quadPairDiv : GradDiversity quadPairLoss where
  δ₀ := ![2, 2]
  δ₁ := ![2, 2]
  δ₀_pos i := by fin_cases i <;> norm_num
  δ₁_pos i := by fin_cases i <;> norm_num
  grad_sq_le i x := by
    rw [quadPairLoss_globalGrad]
    have hδ : (![2, 2] : Fin 2 → ℝ) i = 2 := by fin_cases i <;> norm_num
    rw [hδ]
    have htri : ∀ s : ℝ, ‖x + s • e0Vec‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖s • e0Vec‖ ^ 2 := fun s ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x (s • e0Vec)) 2).trans
        (by nlinarith [sq_nonneg (‖x‖ - ‖s • e0Vec‖)])
    fin_cases i
    · change ‖quadPairLoss.gradF 0 x‖ ^ 2 ≤ 2 ^ 2 + 2 ^ 2 * ‖x‖ ^ 2
      rw [quadPairLoss_gradF_zero, sub_eq_add_neg, ← neg_one_smul ℝ e0Vec]
      have h := htri (-1)
      rw [norm_smul, norm_neg, norm_one, one_mul, norm_sq_e0Vec] at h
      linarith [sq_nonneg ‖x‖]
    · change ‖quadPairLoss.gradF 1 x‖ ^ 2 ≤ 2 ^ 2 + 2 ^ 2 * ‖x‖ ^ 2
      rw [quadPairLoss_gradF_one, ← one_smul ℝ e0Vec]
      have h := htri 1
      rw [norm_smul, norm_one, one_mul, norm_sq_e0Vec] at h
      linarith [sq_nonneg ‖x‖]

lemma quadPairDiv_δ₀ (i : Fin 2) : quadPairDiv.δ₀ i = 2 := by fin_cases i <;> rfl
lemma quadPairDiv_δ₁ (i : Fin 2) : quadPairDiv.δ₁ i = 2 := by fin_cases i <;> rfl

lemma finTwoAsymm_leastPosEntry_row {n : ℕ} {P : DecentralizedLoss 2 n}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P finTwoAsymmMixingGraph μ) {q : ℝ} (hq : ∀ i j, S.pHat i j = q) :
    Matrix.leastPosEntry (expectedRowMatrix finTwoAsymmMixingGraph S.pHat) = q / 3 := by
  have hq0 : 0 < q := by simpa [hq] using S.pHat_pos 0 0
  have hq1 : q ≤ 1 := by simpa [hq] using S.pHat_le_one 0 0
  have hA : finTwoAsymmMixingGraph.A = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 2, 1 / 2]] := rfl
  have hhf0 : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
  have hhf1 : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
  have h01 : expectedRowMatrix finTwoAsymmMixingGraph S.pHat 0 1 = q / 3 := by
    rw [expectedRowMatrix_apply_ne _ _ (by decide : (0 : Fin 2) ≠ 1), hq, hA]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h00 : expectedRowMatrix finTwoAsymmMixingGraph S.pHat 0 0 = 1 - q / 3 := by
    rw [expectedRowMatrix_apply_self, hhf0, Finset.sum_singleton, hq, hA]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h10 : expectedRowMatrix finTwoAsymmMixingGraph S.pHat 1 0 = q / 2 := by
    rw [expectedRowMatrix_apply_ne _ _ (by decide : (1 : Fin 2) ≠ 0), hq, hA]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h11 : expectedRowMatrix finTwoAsymmMixingGraph S.pHat 1 1 = 1 - q / 2 := by
    rw [expectedRowMatrix_apply_self, hhf1, Finset.sum_singleton, hq, hA]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine le_antisymm (h01 ▸ Matrix.leastPosEntry_le (h01.symm ▸ by positivity)) ?_
  refine Matrix.le_leastPosEntry_of_pos ⟨0, 1, h01.symm ▸ by positivity⟩ fun i j _ ↦ ?_
  have hij : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) := by
    fin_cases i <;> fin_cases j <;> simp
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linarith [h00]
  · exact h01.symm.le
  · linarith [h10]
  · linarith [h11]

lemma finTwoAsymm_leastPosEntry_col {n : ℕ} {P : DecentralizedLoss 2 n}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P finTwoAsymmMixingGraph μ) {q : ℝ} (hq : ∀ i j, S.pHat i j = q) :
    Matrix.leastPosEntry (expectedColMatrix finTwoAsymmMixingGraph S.pHat) = q / 3 := by
  have hq0 : 0 < q := by simpa [hq] using S.pHat_pos 0 0
  have hq1 : q ≤ 1 := by simpa [hq] using S.pHat_le_one 0 0
  have hB : finTwoAsymmMixingGraph.B = Matrix.of ![![(1 / 2 : ℝ), 1 / 3], ![1 / 2, 2 / 3]] := rfl
  have hhf0 : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
  have hhf1 : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
  have h01 : expectedColMatrix finTwoAsymmMixingGraph S.pHat 0 1 = q / 3 := by
    rw [expectedColMatrix_apply_ne _ _ (by decide : (0 : Fin 2) ≠ 1), hq, hB]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h00 : expectedColMatrix finTwoAsymmMixingGraph S.pHat 0 0 = 1 - q / 2 := by
    rw [expectedColMatrix_apply_self, hhf0, Finset.sum_singleton, hq, hB]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h10 : expectedColMatrix finTwoAsymmMixingGraph S.pHat 1 0 = q / 2 := by
    rw [expectedColMatrix_apply_ne _ _ (by decide : (1 : Fin 2) ≠ 0), hq, hB]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h11 : expectedColMatrix finTwoAsymmMixingGraph S.pHat 1 1 = 1 - q / 3 := by
    rw [expectedColMatrix_apply_self, hhf1, Finset.sum_singleton, hq, hB]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine le_antisymm (h01 ▸ Matrix.leastPosEntry_le (h01.symm ▸ by positivity)) ?_
  refine Matrix.le_leastPosEntry_of_pos ⟨0, 1, h01.symm ▸ by positivity⟩ fun i j _ ↦ ?_
  have hij : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) := by
    fin_cases i <;> fin_cases j <;> simp
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linarith [h00]
  · exact h01.symm.le
  · linarith [h10]
  · linarith [h11]

lemma finTwoAsymm_rates {n : ℕ} {P : DecentralizedLoss 2 n}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P finTwoAsymmMixingGraph μ) {q : ℝ} (hq : ∀ i j, S.pHat i j = q)
    (R_A : Matrix.DirectedRouting finTwoAsymmMixingGraph.A)
    (R_B : Matrix.DirectedRouting finTwoAsymmMixingGraph.B)
    (hRA : R_A = completeDirectedRouting finTwoAsymmMixingGraph_A_pos)
    (hRB : R_B = completeDirectedRouting finTwoAsymmMixingGraph_B_pos) :
    rhoHatA S R_A = 1 - (10 / 81 : ℝ) * q ^ 2 ∧
      rhoHatB S R_B = 1 - (20 / 243 : ℝ) * q ^ 2 ∧
      rho0A S = (8 / 3 : ℝ) * q * (1 - q) ∧
      rho0B S = (4 / 3 : ℝ) * q * (1 - q) ∧
      rhoTildeA S R_A = 1 - (10 / 81 : ℝ) * q ^ 2 + (16 / 3 : ℝ) * q * (1 - q) ∧
      rhoTildeB S R_B = 1 - (20 / 243 : ℝ) * q ^ 2 + (4 / 3 : ℝ) * q * (1 - q) := by
  subst hRA hRB
  obtain ⟨hphi, hpi⟩ := finTwoAsymmMixingGraph_statVecs S hq
  have hminA : Matrix.minVecEntry (![(3 / 5 : ℝ), 2 / 5]) = 2 / 5 := by
    rw [Matrix.minVecEntry_def]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 1) |>.trans_eq (by norm_num))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num)
  have hmaxA : Matrix.maxVecEntry (![(3 / 5 : ℝ), 2 / 5]) = 3 / 5 := by
    rw [Matrix.maxVecEntry_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      (Finset.le_sup' _ (Finset.mem_univ 0) |>.trans_eq' (by norm_num))
  have hminB : Matrix.minVecEntry (![(2 / 5 : ℝ), 3 / 5]) = 2 / 5 := by
    rw [Matrix.minVecEntry_def]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0) |>.trans_eq (by norm_num))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num)
  have hmaxB : Matrix.maxVecEntry (![(2 / 5 : ℝ), 3 / 5]) = 3 / 5 := by
    rw [Matrix.maxVecEntry_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      (Finset.le_sup' _ (Finset.mem_univ 1) |>.trans_eq' (by norm_num))
  have hD_A : (completeDirectedRouting finTwoAsymmMixingGraph_A_pos).maxLength = 1 :=
    completeDirectedRouting_maxLength le_rfl finTwoAsymmMixingGraph_A_pos
  have hK_A : Matrix.maxEdgeUtility (completeDirectedRouting finTwoAsymmMixingGraph_A_pos) = 1 :=
    completeDirectedRouting_maxEdgeUtility le_rfl finTwoAsymmMixingGraph_A_pos
  have hD_B : (completeDirectedRouting finTwoAsymmMixingGraph_B_pos).maxLength = 1 :=
    completeDirectedRouting_maxLength le_rfl finTwoAsymmMixingGraph_B_pos
  have hK_B : Matrix.maxEdgeUtility (completeDirectedRouting finTwoAsymmMixingGraph_B_pos) = 1 :=
    completeDirectedRouting_maxEdgeUtility le_rfl finTwoAsymmMixingGraph_B_pos
  have hrA : rhoHatA S (completeDirectedRouting finTwoAsymmMixingGraph_A_pos) =
      1 - (10 / 81 : ℝ) * q ^ 2 := by
    have hdef : rhoHatA S (completeDirectedRouting finTwoAsymmMixingGraph_A_pos) =
        1 - Matrix.minVecEntry (phiHat S) *
          (Matrix.leastPosEntry (expectedRowMatrix finTwoAsymmMixingGraph S.pHat)) ^ 2 /
          ((Matrix.maxVecEntry (phiHat S)) ^ 2 *
            (completeDirectedRouting finTwoAsymmMixingGraph_A_pos).maxLength *
            Matrix.maxEdgeUtility (completeDirectedRouting finTwoAsymmMixingGraph_A_pos)) := rfl
    rw [hdef, hphi, hminA, hmaxA, finTwoAsymm_leastPosEntry_row S hq, hD_A, hK_A]
    norm_num; ring
  have hrB : rhoHatB S (completeDirectedRouting finTwoAsymmMixingGraph_B_pos) =
      1 - (20 / 243 : ℝ) * q ^ 2 := by
    have hdef : rhoHatB S (completeDirectedRouting finTwoAsymmMixingGraph_B_pos) =
        1 - (Matrix.minVecEntry (piHat S)) ^ 2 *
          (Matrix.leastPosEntry (expectedColMatrix finTwoAsymmMixingGraph S.pHat)) ^ 2 /
          ((Matrix.maxVecEntry (piHat S)) ^ 3 *
            (completeDirectedRouting finTwoAsymmMixingGraph_B_pos).maxLength *
            Matrix.maxEdgeUtility (completeDirectedRouting finTwoAsymmMixingGraph_B_pos)) := rfl
    rw [hdef, hpi, hminB, hmaxB, finTwoAsymm_leastPosEntry_col S hq, hD_B, hK_B]
    norm_num; ring
  have hq0 : 0 ≤ q * (1 - q) :=
    mul_nonneg (by simpa [hq] using (S.pHat_pos 0 0).le)
      (sub_nonneg.mpr (by simpa [hq] using S.pHat_le_one 0 0))
  have hsupA : (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
      finTwoAsymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) =
      (4 / 9 : ℝ) * q * (1 - q) := by
    have hA : finTwoAsymmMixingGraph.A = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 2, 1 / 2]] := rfl
    refine le_antisymm (Finset.sup'_le _ _ fun e _ ↦ ?_) ?_
    · rw [hq e.1 e.2, mul_assoc, hA]
      rcases e with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;>
        exact (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (4 / 9 : ℝ)) hq0).trans_eq (by ring)
    · have h00 : (4 / 9 : ℝ) * q * (1 - q) =
          finTwoAsymmMixingGraph.A 0 0 ^ 2 * S.pHat 0 0 * (1 - S.pHat 0 0) := by
        rw [hq 0 0, hA]; norm_num [Matrix.cons_val_zero]
      exact h00.trans_le (Finset.le_sup' (f := fun e : Fin 2 × Fin 2 ↦
        finTwoAsymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2))
        (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2)))
  have hsupB : (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
      finTwoAsymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) =
      (4 / 9 : ℝ) * q * (1 - q) := by
    have hB : finTwoAsymmMixingGraph.B =
        Matrix.of ![![(1 / 2 : ℝ), 1 / 3], ![1 / 2, 2 / 3]] := rfl
    refine le_antisymm (Finset.sup'_le _ _ fun e _ ↦ ?_) ?_
    · rw [hq e.1 e.2, mul_assoc, hB]
      rcases e with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;>
        exact (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (4 / 9 : ℝ)) hq0).trans_eq (by ring)
    · have h11 : (4 / 9 : ℝ) * q * (1 - q) =
          finTwoAsymmMixingGraph.B 1 1 ^ 2 * S.pHat 1 1 * (1 - S.pHat 1 1) := by
        rw [hq 1 1, hB]; norm_num [Matrix.cons_val_one]
      exact h11.trans_le (Finset.le_sup' (f := fun e : Fin 2 × Fin 2 ↦
        finTwoAsymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2))
        (Finset.mem_univ ((1, 1) : Fin 2 × Fin 2)))
  have hr0A : rho0A S = (8 / 3 : ℝ) * q * (1 - q) := by
    change 4 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          finTwoAsymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) =
        (8 / 3 : ℝ) * q * (1 - q)
    rw [hphi, hminA, hmaxA, hsupA]; norm_num; ring
  have hr0B : rho0B S = (4 / 3 : ℝ) * q * (1 - q) := by
    change 2 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          finTwoAsymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) =
        (4 / 3 : ℝ) * q * (1 - q)
    rw [hpi, hminB, hmaxB, hsupB]; norm_num; ring
  have hrtA : rhoTildeA S (completeDirectedRouting finTwoAsymmMixingGraph_A_pos) =
      1 - (10 / 81 : ℝ) * q ^ 2 + (16 / 3 : ℝ) * q * (1 - q) := by
    rw [rhoTildeA_def, hrA, hr0A]; ring
  have hrtB : rhoTildeB S (completeDirectedRouting finTwoAsymmMixingGraph_B_pos) =
      1 - (20 / 243 : ℝ) * q ^ 2 + (4 / 3 : ℝ) * q * (1 - q) := by
    rw [rhoTildeB_def, hrB, hr0B]
  exact ⟨hrA, hrB, hr0A, hr0B, hrtA, hrtB⟩

lemma finTwoSymm_rates_one {n : ℕ} {P : DecentralizedLoss 2 n}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P finTwoSymmMixingGraph μ) (hq : ∀ i j, S.pHat i j = 1)
    (R_A : Matrix.DirectedRouting finTwoSymmMixingGraph.A)
    (R_B : Matrix.DirectedRouting finTwoSymmMixingGraph.B)
    (hRA : R_A = completeDirectedRouting finTwoSymmMixingGraph_A_pos)
    (hRB : R_B = completeDirectedRouting finTwoSymmMixingGraph_B_pos) :
    rhoHatA S R_A = 1 / 2 ∧ rhoHatB S R_B = 1 / 2 ∧ rho0A S = 0 ∧ rho0B S = 0 ∧
      rhoTildeA S R_A = 1 / 2 ∧ rhoTildeB S R_B = 1 / 2 ∧
      kappa3 S = 1 / 4 ∧ kappa6 S R_A = 3 ∧ kappa7 S R_B = 18 := by
  subst hRA hRB
  obtain ⟨hphi, hpi⟩ := finTwoSymmMixingGraph_statVecs S (by rw [hq 0 1, hq 1 0])
  have hhalf_eq : (![(1 / 2 : ℝ), 1 / 2]) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    ext i; fin_cases i <;> rfl
  have hmin : Matrix.minVecEntry (![(1 / 2 : ℝ), 1 / 2]) = 1 / 2 := by
    rw [hhalf_eq, Matrix.minVecEntry_const]
  have hmax : Matrix.maxVecEntry (![(1 / 2 : ℝ), 1 / 2]) = 1 / 2 := by
    rw [hhalf_eq, Matrix.maxVecEntry_const]
  have hrow_eq : expectedRowMatrix finTwoSymmMixingGraph S.pHat =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := by
    have hA : finTwoSymmMixingGraph.A = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
    ext i j; by_cases hij : i = j
    · subst hij; rw [expectedRowMatrix_apply_self]
      have hf : Finset.univ.filter (· ≠ i) = {1 - i} := by
        fin_cases i <;> decide
      rw [hf, Finset.sum_singleton, hq, hA]; fin_cases i <;> norm_num
    · rw [expectedRowMatrix_apply_ne _ _ hij, hq, hA]; fin_cases i <;> fin_cases j <;> simp_all
  have hcol_eq : expectedColMatrix finTwoSymmMixingGraph S.pHat =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := by
    have hB : finTwoSymmMixingGraph.B = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
    ext i j; by_cases hij : i = j
    · subst hij; rw [expectedColMatrix_apply_self]
      have hf : Finset.univ.filter (· ≠ i) = {1 - i} := by
        fin_cases i <;> decide
      rw [hf, Finset.sum_singleton, hq, hB]; fin_cases i <;> norm_num
    · rw [expectedColMatrix_apply_ne _ _ hij, hq, hB]; fin_cases i <;> fin_cases j <;> simp_all
  have hlpe : Matrix.leastPosEntry (Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]]) =
      1 / 2 := by
    refine le_antisymm (Matrix.leastPosEntry_le (i := 0) (j := 0) (by norm_num))
      (Matrix.le_leastPosEntry_of_pos ⟨0, 0, by norm_num⟩ fun i j _ ↦ by
        fin_cases i <;> fin_cases j <;> norm_num)
  have hD_A := completeDirectedRouting_maxLength le_rfl finTwoSymmMixingGraph_A_pos
  have hK_A := completeDirectedRouting_maxEdgeUtility le_rfl finTwoSymmMixingGraph_A_pos
  have hD_B := completeDirectedRouting_maxLength le_rfl finTwoSymmMixingGraph_B_pos
  have hK_B := completeDirectedRouting_maxEdgeUtility le_rfl finTwoSymmMixingGraph_B_pos
  have hrA : rhoHatA S (completeDirectedRouting finTwoSymmMixingGraph_A_pos) = 1 / 2 := by
    change 1 - Matrix.minVecEntry (phiHat S) *
        (Matrix.leastPosEntry (expectedRowMatrix finTwoSymmMixingGraph S.pHat)) ^ 2 /
        ((Matrix.maxVecEntry (phiHat S)) ^ 2 *
          (completeDirectedRouting finTwoSymmMixingGraph_A_pos).maxLength *
          Matrix.maxEdgeUtility (completeDirectedRouting finTwoSymmMixingGraph_A_pos)) = 1 / 2
    rw [hphi, hmin, hmax, hrow_eq, hlpe, hD_A, hK_A]; norm_num
  have hrB : rhoHatB S (completeDirectedRouting finTwoSymmMixingGraph_B_pos) = 1 / 2 := by
    change 1 - (Matrix.minVecEntry (piHat S)) ^ 2 *
        (Matrix.leastPosEntry (expectedColMatrix finTwoSymmMixingGraph S.pHat)) ^ 2 /
        ((Matrix.maxVecEntry (piHat S)) ^ 3 *
          (completeDirectedRouting finTwoSymmMixingGraph_B_pos).maxLength *
          Matrix.maxEdgeUtility (completeDirectedRouting finTwoSymmMixingGraph_B_pos)) = 1 / 2
    rw [hpi, hmin, hmax, hcol_eq, hlpe, hD_B, hK_B]; norm_num
  have hr0A : rho0A S = 0 := by
    change 4 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          finTwoSymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = 0
    have hs0 : Finset.univ.sup' Finset.univ_nonempty (fun e : Fin 2 × Fin 2 ↦
        finTwoSymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = 0 := by
      simp [hq]
    rw [hs0]; ring
  have hr0B : rho0B S = 0 := by
    change 2 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          finTwoSymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = 0
    have hs0 : Finset.univ.sup' Finset.univ_nonempty (fun e : Fin 2 × Fin 2 ↦
        finTwoSymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = 0 := by
      simp [hq]
    rw [hs0]; ring
  have hrtA : rhoTildeA S (completeDirectedRouting finTwoSymmMixingGraph_A_pos) = 1 / 2 := by
    rw [rhoTildeA_def, hrA, hr0A]; ring
  have hrtB : rhoTildeB S (completeDirectedRouting finTwoSymmMixingGraph_B_pos) = 1 / 2 := by
    rw [rhoTildeB_def, hrB, hr0B]; ring
  have hk3 : kappa3 S = 1 / 4 := by
    change Matrix.maxVecEntry (phiHat S) *
        (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S) +
          2 * (2 : ℝ) * Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j) = 1 / 4
    rw [hphi, hpi, hmin, hmax]
    have hclv : ∀ j, colLinkVar S j = 0 := fun j ↦ by simp [colLinkVar_def, avgFin_def, hq]
    have hm0 : Matrix.maxVecEntry (fun j ↦ ![(1 / 2 : ℝ), 1 / 2] j * colLinkVar S j) = 0 := by
      simp [hclv]
    rw [hm0]; norm_num
  have hk6 : kappa6 S (completeDirectedRouting finTwoSymmMixingGraph_A_pos) = 3 := by
    rw [kappa6_def, hrA, hrtA]; norm_num
  have hk7 : kappa7 S (completeDirectedRouting finTwoSymmMixingGraph_B_pos) = 18 := by
    rw [kappa7_def, hrtB]; norm_num
  exact ⟨hrA, hrB, hr0A, hr0B, hrtA, hrtB, hk3, hk6, hk7⟩

lemma bernoulliMeasure_real_singleton (u : unitInterval) (b : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false u).real {b} =
      if b then (u : ℝ) else 1 - (u : ℝ) := by
  cases b
  · simp [measureReal_def, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem,
      unitInterval.symm]
  · simp [measureReal_def, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem]

lemma prodMeasure_real_pi {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j) (hpHat1 : ∀ i j, pHat i j ≤ 1)
    (s : Finset (ProdIndex m)) (val : ProdIndex m → Bool) :
    (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1).real (Set.pi s fun idx ↦ {val idx}) =
      ∏ idx ∈ s, (coordMeas p hp0 hp1 pHat hpHat0 hpHat1 idx).real {val idx} := by
  have : ∀ idx, IsProbabilityMeasure (coordMeas p hp0 hp1 pHat hpHat0 hpHat1 idx) :=
    coordMeas_isProbabilityMeasure p hp0 hp1 pHat hpHat0 hpHat1
  have hpi : Measure.infinitePi (coordMeas p hp0 hp1 pHat hpHat0 hpHat1)
      (Set.pi (s : Set (ProdIndex m)) fun idx ↦ {val idx}) =
      ∏ idx ∈ s, coordMeas p hp0 hp1 pHat hpHat0 hpHat1 idx {val idx} :=
    Measure.infinitePi_pi (μ := coordMeas p hp0 hp1 pHat hpHat0 hpHat1)
      (s := s) (t := fun idx ↦ {val idx}) fun _ _ ↦ measurableSet_singleton _
  rw [prodMeasure_def, measureReal_def, hpi, ENNReal.toReal_prod]
  rfl

lemma integral_ge_const_mul_real_of_nonneg {m : ℕ} {μ : Measure (ProdOmega m)}
    [IsProbabilityMeasure μ] {f : ProdOmega m → ℝ} (hf_int : Integrable f μ)
    (hf_nn : ∀ ω, 0 ≤ f ω) {A : Set (ProdOmega m)} (hA : MeasurableSet A) {c : ℝ}
    (hc : ∀ ω ∈ A, c ≤ f ω) :
    c * μ.real A ≤ ∫ ω, f ω ∂μ := by
  calc c * μ.real A = ∫ _ in A, c ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in A, f ω ∂μ := setIntegral_mono_on (integrableOn_const) hf_int.integrableOn hA hc
    _ ≤ ∫ ω, f ω ∂μ := setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)

end ConcreteRoutingAndGraphs

end

end Papers.arxiv_2602_00791
