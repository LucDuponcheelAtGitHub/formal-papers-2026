module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v1), https://arxiv.org/abs/2610.02681v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PositiveDiscrepancy
public import Papers.arxiv_2610_02681.GraphDefs
public import Papers.arxiv_2610_02681.MatrixDefs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Spectral Properties and Discrepancy of Regular Graphs

This module formalizes Lemma 2.4 of Leyou Xu and Bo Zhou, *Positive discrepancy of graphs far
from Turán graphs* (`arXiv:2610.02681v1`), proved entirely under standard Lean axioms:

* **`regular_secondEigenvalue_nonneg`**: for any noncomplete finite simple graph `G`,
  `0 ≤ graphSecondEigenvalue G`.
* **`regular_compl_leastEigenvalue_eq`**: for any `d`-regular graph `G` of order `n ≥ 2`,
  `graphLeastEigenvalue Gᶜ = -1 - graphSecondEigenvalue G`.
* **`regular_positiveDiscrepancy_le`**: for any `d`-regular graph `G` of order `n ≥ 2`,
  `G.positiveDiscrepancy ≤ (n / 8) * (graphSecondEigenvalue G + d / (n - 1))`.
* **`regular_secondEigenvalue_ge_sqrt_two_sub_one_of_not_isUnionOfCliques_compl`**: if `G` is
  `d`-regular and `Gᶜ` is not a union of cliques, then
  `√2 - 1 ≤ graphSecondEigenvalue G` (Petrović's bound via 4-vertex Cauchy interlacing).
* **`regular_positiveDiscrepancy_le_of_not_isUnionOfCliques_compl`**: if `G` is `d`-regular of
  order `n ≥ 2` and `Gᶜ` is not a union of cliques, then
  `G.positiveDiscrepancy ≤ ((2 + √2) / 8) * n * graphSecondEigenvalue G`.
-/

public section

namespace Papers.arxiv_2610_02681

open Finset
open scoped Matrix Real RealInnerProductSpace

private theorem card_induce_edgeFinset_mul_two {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (2 : ℝ) * (#(G.induce (S : Set V)).edgeFinset : ℝ) =
      ∑ u ∈ S, ∑ v ∈ S, (G.adjMatrix ℝ) u v := by
  have hdeg : 2 * #(G.induce (S : Set V)).edgeFinset =
      ∑ x : (S : Set V), (G.induce (S : Set V)).degree x :=
    (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges.symm
  have hcast : (2 : ℝ) * (#(G.induce (S : Set V)).edgeFinset : ℝ) =
      ∑ x : (S : Set V), ((G.induce (S : Set V)).degree x : ℝ) := by
    exact_mod_cast hdeg
  rw [hcast, ← Finset.sum_coe_sort S (fun u ↦ ∑ v ∈ S, (G.adjMatrix ℝ) u v)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : (#((G.induce (S : Set V)).neighborFinset x) : ℝ) =
      ∑ y : (S : Set V), (G.adjMatrix ℝ) x.1 y.1 := by
    have hfilt : (G.induce (S : Set V)).neighborFinset x =
        Finset.univ.filter fun y : (S : Set V) ↦ G.Adj x.1 y.1 := by
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  have hsum_v : (∑ y : (S : Set V), (G.adjMatrix ℝ) x.1 y.1) =
      ∑ v ∈ S, (G.adjMatrix ℝ) x.1 v :=
    Finset.sum_coe_sort S fun v ↦ (G.adjMatrix ℝ) x.1 v
  exact hcard.trans hsum_v

private theorem cauchy_interlace_secondEigenvalue {V : Type*} [Fintype V]
    {m : ℕ} (hm2 : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin m ↪ V) {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    (hB_apply : ∀ i j : Fin m, B i j = (G.adjMatrix ℝ) (f i) (f j)) :
    secondEigenvalue B ≤ graphSecondEigenvalue G := by
  classical
  have hm2' : 2 ≤ Fintype.card (Fin m) := by simpa [Fintype.card_fin] using hm2
  have hcard : m ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  have hcard2 : 2 ≤ Fintype.card V := hm2.trans hcard
  have hHB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have hHG : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  rw [graphSecondEigenvalue_def, secondEigenvalue_eq_eigenvalues₀ hHB hm2',
    secondEigenvalue_eq_eigenvalues₀ hHG hcard2]
  let E := EuclideanSpace ℝ V
  let F := EuclideanSpace ℝ (Fin m)
  have hE : Module.finrank ℝ E = Fintype.card V := finrank_euclideanSpace
  have hF : Module.finrank ℝ F = m := by simp [F, finrank_euclideanSpace]
  let hT := (Matrix.isSymmetric_toEuclideanLin_iff (A := G.adjMatrix ℝ)).mpr hHG
  let hS := (Matrix.isSymmetric_toEuclideanLin_iff (A := B)).mpr hHB
  let ιLin : F →ₗ[ℝ] E :=
    { toFun := fun x ↦ WithLp.toLp 2 fun v ↦
        ∑ i : Fin m, if f i = v then x.ofLp i else 0
      map_add' := fun x y ↦ by
        ext v
        change (∑ i : Fin m, if f i = v then x.ofLp i + y.ofLp i else 0) =
          (∑ i : Fin m, if f i = v then x.ofLp i else 0) +
          (∑ i : Fin m, if f i = v then y.ofLp i else 0)
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext v
        change (∑ i : Fin m, if f i = v then c * x.ofLp i else 0) =
          c * ∑ i : Fin m, if f i = v then x.ofLp i else 0
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp }
  have hι_apply : ∀ (x : F) (i : Fin m), (ιLin x).ofLp (f i) = x.ofLp i := by
    intro x i
    change (∑ j : Fin m, if f j = f i then x.ofLp j else 0) = x.ofLp i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hji (f.injective h))
    · simp
  have hι_zero : ∀ (x : F) (v : V), v ∉ Finset.univ.map f → (ιLin x).ofLp v = 0 := by
    intro x v hv
    change (∑ j : Fin m, if f j = v then x.ofLp j else 0) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hfv ↦ False.elim (hv ?_)
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hfv⟩
  let ι : F →ₗᵢ[ℝ] E :=
    { ιLin with
      norm_map' := fun x ↦ by
        have hsq : ‖ιLin x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ Finset.univ.map f →
              ‖(ιLin x).ofLp v‖ ^ 2 = 0 := fun v _ hv ↦ by
            rw [hι_zero x v hv, norm_zero, sq, mul_zero]
          have hsplit :=
            (Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) hzero).symm
          rw [hsplit, Finset.sum_map _ f]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ‖(ιLin x).ofLp (f i)‖ ^ 2 = ‖x.ofLp i‖ ^ 2
          rw [hι_apply x i]
        have h1 := Real.sqrt_sq (norm_nonneg (ιLin x))
        have h2 := Real.sqrt_sq (norm_nonneg x)
        rw [← h1, ← h2, hsq] }
  have hST : ∀ x : F,
      inner ℝ (Matrix.toEuclideanLin B x) x =
        inner ℝ (Matrix.toEuclideanLin (G.adjMatrix ℝ) (ι x)) (ι x) := by
    intro x
    rw [real_inner_comm]
    change inner ℝ x (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B x) =
      inner ℝ (Matrix.toEuclideanLin (G.adjMatrix ℝ) (ι x)) (ι x)
    rw [Matrix.inner_toEuclideanCLM, real_inner_comm]
    change x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) =
      inner ℝ (ι x) (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (G.adjMatrix ℝ) (ι x))
    rw [Matrix.inner_toEuclideanCLM]
    have hι_mem : ∀ v : V, v ∉ Finset.univ.map f → (ι x).ofLp v = 0 := hι_zero x
    have hι_f : ∀ i : Fin m, (ι x).ofLp (f i) = x.ofLp i := hι_apply x
    calc x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)
        = ∑ i : Fin m, ∑ j : Fin m, x.ofLp i * (B i j * x.ofLp j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ = ∑ i : Fin m, ∑ j : Fin m,
            (ι x).ofLp (f i) * ((G.adjMatrix ℝ) (f i) (f j) * (ι x).ofLp (f j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hι_f i, hι_f j, hB_apply i j]
      _ = ∑ i : Fin m, ∑ v ∈ Finset.univ.map f,
            (ι x).ofLp (f i) * ((G.adjMatrix ℝ) (f i) v * (ι x).ofLp v) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (Finset.sum_map Finset.univ f
            (fun v ↦ (ι x).ofLp (f i) * ((G.adjMatrix ℝ) (f i) v * (ι x).ofLp v))).symm
      _ = ∑ i : Fin m, ∑ v : V,
            (ι x).ofLp (f i) * ((G.adjMatrix ℝ) (f i) v * (ι x).ofLp v) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
            simp [hι_mem v hv]
      _ = ∑ u ∈ Finset.univ.map f, ∑ v : V,
            (ι x).ofLp u * ((G.adjMatrix ℝ) u v * (ι x).ofLp v) := by
          exact (Finset.sum_map Finset.univ f
            (fun u ↦ ∑ v : V, (ι x).ofLp u * ((G.adjMatrix ℝ) u v * (ι x).ofLp v))).symm
      _ = ∑ u : V, ∑ v : V,
            (ι x).ofLp u * ((G.adjMatrix ℝ) u v * (ι x).ofLp v) := by
          exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ by
            refine Finset.sum_eq_zero fun v _ ↦ by simp [hι_mem u hu]
      _ = (ι x).ofLp ⬝ᵥ (G.adjMatrix ℝ *ᵥ (ι x).ofLp) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hinter :=
    hT.eigenvalues_le_eigenvalues_of_isometry hS hE hF ι hST hcard ⟨1, hm2⟩
  have hSeig : hS.eigenvalues hF ⟨1, hm2⟩ = hHB.eigenvalues₀ ⟨1, hm2'⟩ := by
    have hfin :
        (Fin.cast (Fintype.card_fin m).symm ⟨1, hm2⟩ : Fin (Fintype.card (Fin m))) = ⟨1, hm2'⟩ :=
      Fin.ext rfl
    exact (hS.eigenvalues_cast hF finrank_euclideanSpace (Fintype.card_fin m).symm ⟨1, hm2⟩).trans
      (congrArg hHB.eigenvalues₀ hfin)
  have hTeig : hT.eigenvalues hE (Fin.castLE hcard ⟨1, hm2⟩) =
      hHG.eigenvalues₀ ⟨1, hcard2⟩ := by
    have hfin :
        (Fin.cast rfl (Fin.castLE hcard ⟨1, hm2⟩) : Fin (Fintype.card V)) = ⟨1, hcard2⟩ :=
      Fin.ext rfl
    exact (hT.eigenvalues_cast hE finrank_euclideanSpace rfl (Fin.castLE hcard ⟨1, hm2⟩)).trans
      (congrArg hHG.eigenvalues₀ hfin)
  linarith

/-- For any noncomplete finite simple graph `G` (in particular any noncomplete `d`-regular graph of
order `n ≥ 2`), `0 ≤ graphSecondEigenvalue G`. -/
theorem regular_secondEigenvalue_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hnot_top : G ≠ ⊤) :
    0 ≤ graphSecondEigenvalue G := by
  classical
  have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    apply hnot_top
    ext u v
    constructor
    · intro h
      exact h.ne
    · intro huv
      exact hall u v huv
  rcases hex with ⟨u, v, huv, hnadj⟩
  let f : Fin 2 ↪ V :=
    ⟨![u, v], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm huv]⟩
  have hB_apply : ∀ i j : Fin 2, (0 : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (G.adjMatrix ℝ) (f i) (f j) := by
    intro i j
    rw [Matrix.zero_apply, SimpleGraph.adjMatrix_apply]
    have h00 : (0 : ℝ) = if G.Adj (f 0) (f 0) then 1 else 0 :=
      (ite_eq_right_iff.mpr fun h ↦ False.elim (G.loopless.irrefl _ h)).symm
    have h11 : (0 : ℝ) = if G.Adj (f 1) (f 1) then 1 else 0 :=
      (ite_eq_right_iff.mpr fun h ↦ False.elim (G.loopless.irrefl _ h)).symm
    have h01 : (0 : ℝ) = if G.Adj (f 0) (f 1) then 1 else 0 :=
      (ite_eq_right_iff.mpr fun h ↦ False.elim (hnadj h)).symm
    have h10 : (0 : ℝ) = if G.Adj (f 1) (f 0) then 1 else 0 :=
      (ite_eq_right_iff.mpr fun h ↦ False.elim (hnadj h.symm)).symm
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hle := cauchy_interlace_secondEigenvalue (le_refl 2) G f Matrix.isSymm_zero hB_apply
  have h0 : secondEigenvalue (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    have hH0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_zero
    rw [secondEigenvalue_eq_eigenvalues₀ hH0 (by decide)]
    have htr : ∑ i : Fin (Fintype.card (Fin 2)), (hH0.eigenvalues₀ i) ^ 2 = 0 := by
      rw [← frobNorm_sq_eq_sum_eigenvalues₀_sq hH0, PaperLib.Matrix.frobNorm_zero]
      ring
    have hsq0 : (hH0.eigenvalues₀ ⟨1, by decide⟩) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp htr
        ⟨1, by decide⟩ (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hsq0
  linarith

/-- Joint spectral facts for a `d`-regular graph of order `n ≥ 2`:
`graphLeastEigenvalue Gᶜ = -1 - graphSecondEigenvalue G` and, for every vector `z` orthogonal
to the all-ones vector, `z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ graphSecondEigenvalue G * (z ⬝ᵥ z)`. -/
private theorem regular_compl_leastEigenvalue_and_orth_rayleigh
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hcard : 2 ≤ Fintype.card V) :
    graphLeastEigenvalue Gᶜ = -1 - graphSecondEigenvalue G ∧
      ∀ z : V → ℝ, ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ z = 0) →
        z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ graphSecondEigenvalue G * (z ⬝ᵥ z) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_le : d ≤ n - 1 := by
    obtain ⟨v₀⟩ := hne
    have hlt := G.degree_lt_card_verts v₀
    rw [hreg v₀] at hlt
    omega
  let E := EuclideanSpace ℝ V
  have hE : Module.finrank ℝ E = n := finrank_euclideanSpace
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let Ac : Matrix V V ℝ := Gᶜ.adjMatrix ℝ
  have hHA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have hHAc : Ac.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr Gᶜ.isSymm_adjMatrix
  let TA : E →ₗ[ℝ] E := Matrix.toEuclideanLin A
  let TAc : E →ₗ[ℝ] E := Matrix.toEuclideanLin Ac
  have hSA : TA.IsSymmetric := (Matrix.isSymmetric_toEuclideanLin_iff (A := A)).mpr hHA
  have hSAc : TAc.IsSymmetric := (Matrix.isSymmetric_toEuclideanLin_iff (A := Ac)).mpr hHAc
  have hAc_eq : Ac = SimpleGraph.allOnesMatrix V ℝ - 1 - A := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [Ac, A, SimpleGraph.adjMatrix_apply]
    · by_cases hadj : G.Adj u v <;>
        simp [Ac, A, Matrix.one_apply_ne huv, SimpleGraph.adjMatrix_apply,
          SimpleGraph.compl_adj, huv, hadj]
  have hA_ones : A *ᵥ (fun _ : V ↦ (1 : ℝ)) = fun _ : V ↦ (d : ℝ) := by
    ext v
    have h1 := SimpleGraph.adjMatrix_mulVec_const_apply (α := ℝ) (G := G) (v := v) (a := (1 : ℝ))
    simp [A, hreg v]
  have hA_le_d : ∀ x : E, RCLike.re (inner ℝ (TA x) x) ≤ (d : ℝ) * ‖x‖ ^ 2 := by
    intro x
    rw [RCLike.re_to_real, real_inner_comm]
    change inner ℝ x (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A x) ≤ (d : ℝ) * ‖x‖ ^ 2
    rw [Matrix.inner_toEuclideanCLM, EuclideanSpace.norm_sq_eq]
    have hdiff : (d : ℝ) * (∑ v : V, ‖x.ofLp v‖ ^ 2) - x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          (A u v) * (x.ofLp u - x.ofLp v) ^ 2 := by
      have hdeg_sum : (d : ℝ) * (∑ v : V, ‖x.ofLp v‖ ^ 2) =
          ∑ u : V, ∑ v : V, A u v * (x.ofLp u) ^ 2 := by
        have hrow : ∀ u : V, ∑ v : V, A u v = (d : ℝ) := fun u ↦ by
          have hu := congrFun hA_ones u
          simpa [Matrix.mulVec, dotProduct] using hu
        calc (d : ℝ) * (∑ u : V, ‖x.ofLp u‖ ^ 2)
            = ∑ u : V, (d : ℝ) * (x.ofLp u) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ by simp [Real.norm_eq_abs]
          _ = ∑ u : V, (∑ v : V, A u v) * (x.ofLp u) ^ 2 := by
              refine Finset.sum_congr rfl fun u _ ↦ by rw [hrow u]
          _ = ∑ u : V, ∑ v : V, A u v * (x.ofLp u) ^ 2 := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_mul _ _ _
      have hdeg_sum2 : (d : ℝ) * (∑ v : V, ‖x.ofLp v‖ ^ 2) =
          ∑ u : V, ∑ v : V, A u v * (x.ofLp v) ^ 2 := by
        rw [hdeg_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        have hsymm : A v u = A u v := by
          change (G.adjMatrix ℝ) v u = (G.adjMatrix ℝ) u v
          exact G.isSymm_adjMatrix.apply u v
        rw [hsymm]
      have hquad : x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) =
          ∑ u : V, ∑ v : V, A u v * (x.ofLp u * x.ofLp v) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
      have hexpand : ∑ u : V, ∑ v : V, A u v * (x.ofLp u - x.ofLp v) ^ 2 =
          (∑ u : V, ∑ v : V, A u v * (x.ofLp u) ^ 2) +
          (∑ u : V, ∑ v : V, A u v * (x.ofLp v) ^ 2) -
          2 * (∑ u : V, ∑ v : V, A u v * (x.ofLp u * x.ofLp v)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      linarith
    have hnn : 0 ≤ ∑ u : V, ∑ v : V, A u v * (x.ofLp u - x.ofLp v) ^ 2 := by
      refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
      refine mul_nonneg ?_ (sq_nonneg _)
      by_cases h : G.Adj u v <;> simp [A, SimpleGraph.adjMatrix_apply, h]
    linarith
  let u₀ : E := WithLp.toLp 2 fun _ : V ↦ 1 / √(n : ℝ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [u₀, Real.norm_eq_abs, sq_abs, one_div, inv_pow, Real.sq_sqrt hn_pos.le,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn_pos.ne'
    nlinarith [norm_nonneg u₀]
  have hTA_u₀ : TA u₀ = (d : ℝ) • u₀ := by
    ext v
    change (A *ᵥ u₀.ofLp) v = (d : ℝ) * u₀.ofLp v
    have hsmul : u₀.ofLp = (1 / √(n : ℝ)) • fun _ : V ↦ (1 : ℝ) := by
      ext w
      simp [u₀]
    rw [hsmul, Matrix.mulVec_smul, hA_ones]
    simp [mul_comm]
  let K : Submodule ℝ E := (ℝ ∙ u₀)ᗮ
  have hK_inv : ∀ x ∈ K, TA x ∈ K := by
    intro x hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
    rw [hSA x u₀, hTA_u₀, inner_smul_right, hx, mul_zero]
  have hfin_span : Module.finrank ℝ (ℝ ∙ u₀) = 1 :=
    finrank_span_singleton (by intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm)
  have hfin_K : Module.finrank ℝ K = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀)
    change Module.finrank ℝ (ℝ ∙ u₀) + Module.finrank ℝ K = Module.finrank ℝ E at hsum
    rw [hE, hfin_span] at hsum
    omega
  let TAK : K →ₗ[ℝ] K := TA.restrict hK_inv
  have hSAK : TAK.IsSymmetric := fun x y ↦ hSA x.1 y.1
  let bK : OrthonormalBasis (Fin (n - 1)) ℝ K := hSAK.eigenvectorBasis hfin_K
  let μK : Fin (n - 1) → ℝ := hSAK.eigenvalues hfin_K
  have hμK_anti : Antitone μK := fun i j hij ↦ hSAK.eigenvalues_antitone hfin_K hij
  have hμK_le_d : ∀ j : Fin (n - 1), μK j ≤ (d : ℝ) := by
    intro j
    have heig : TA (bK j).1 = μK j • (bK j).1 :=
      congrArg Subtype.val (hSAK.apply_eigenvectorBasis hfin_K j)
    have hnorm1 : ‖(bK j).1‖ = 1 := by
      rw [Submodule.norm_coe]
      exact bK.orthonormal.1 j
    have h1 := hA_le_d (bK j).1
    rw [heig, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hnorm1] at h1
    simpa using h1
  let μ : Fin n → ℝ := fun i ↦
    if hi : i.1 = 0 then (d : ℝ) else μK ⟨i.1 - 1, by omega⟩
  have hμ_anti : Antitone μ := by
    intro i j hij
    by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · simp only [μ, hi0, hj0, ↓reduceDIte, le_refl]
      · simp only [μ, hi0, hj0, ↓reduceDIte]
        exact hμK_le_d _
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [μ, hi0, hj0, ↓reduceDIte]
      exact hμK_anti (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (Fin.le_def.mp hij) 1))
  let vVec : Fin n → E := fun i ↦
    if hi : i.1 = 0 then u₀ else (bK ⟨i.1 - 1, by omega⟩).1
  have hv_ortho : Orthonormal ℝ vVec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · have hij : i = j := Fin.ext (by omega)
        subst hij
        simp only [vVec, hi0, ↓reduceDIte, ↓reduceIte, real_inner_self_eq_norm_sq, hu₀_norm,
          one_pow]
      · have hij : i ≠ j := fun h ↦ hj0 (h ▸ hi0)
        simp only [vVec, hi0, hj0, ↓reduceDIte, hij, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bK _).2
    · by_cases hj0 : j.1 = 0
      · have hij : i ≠ j := fun h ↦ hi0 (h.symm ▸ hj0)
        simp only [vVec, hi0, hj0, ↓reduceDIte, hij, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bK _).2
      · simp only [vVec, hi0, hj0, ↓reduceDIte]
        have horth := orthonormal_iff_ite.mp bK.orthonormal
          ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        change inner ℝ (bK ⟨i.1 - 1, _⟩) (bK ⟨j.1 - 1, _⟩) = _ at horth
        rw [Submodule.coe_inner] at horth
        rw [horth]
        by_cases hij : i = j
        · subst hij; simp
        · have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
          have hij' : (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨j.1 - 1, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            omega
          simp [hij, hij']
  let wA : OrthonormalBasis (Fin n) ℝ E :=
    OrthonormalBasis.mk hv_ortho
      (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by
        rw [Fintype.card_fin, hE])).ge
  have hwA_apply : ∀ i : Fin n, wA i = vVec i := fun i ↦ by
    rw [OrthonormalBasis.coe_mk]
  have hwA_eig : ∀ i : Fin n, TA (wA i) = μ i • wA i := by
    intro i
    rw [hwA_apply]
    by_cases hi0 : i.1 = 0
    · simp only [vVec, μ, hi0, ↓reduceDIte]
      exact hTA_u₀
    · simp only [vVec, μ, hi0, ↓reduceDIte]
      have hi_lt : i.1 < n := i.isLt
      have hbd : i.1 - 1 < n - 1 := Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hi0) hi_lt
      exact congrArg Subtype.val (hSAK.apply_eigenvectorBasis hfin_K ⟨i.1 - 1, hbd⟩)
  have heigA := hSA.eigenvalues_eq_of_eigenbasis hE wA hμ_anti hwA_eig
  have hlam2_eq : graphSecondEigenvalue G = μK ⟨0, by omega⟩ := by
    rw [graphSecondEigenvalue_def, secondEigenvalue_eq_eigenvalues₀ hHA hcard]
    have h1 : hSA.eigenvalues hE ⟨1, hcard⟩ = hHA.eigenvalues₀ ⟨1, hcard⟩ := rfl
    rw [← h1, heigA]
    simp [μ]
  have hTAc_u₀ : TAc u₀ = ((n : ℝ) - 1 - (d : ℝ)) • u₀ := by
    ext v
    change (Ac *ᵥ u₀.ofLp) v = ((n : ℝ) - 1 - (d : ℝ)) * u₀.ofLp v
    rw [hAc_eq]
    have hsmul : u₀.ofLp = (1 / √(n : ℝ)) • (fun _ : V ↦ (1 : ℝ)) := by
      ext w; simp [u₀]
    have hJ : SimpleGraph.allOnesMatrix V ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) = fun _ : V ↦ (n : ℝ) := by
      ext w
      simp [Matrix.mulVec, dotProduct, n]
    rw [hsmul, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hJ, Matrix.one_mulVec, hA_ones]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hTAc_K : ∀ x ∈ K, TAc x = (-1 : ℝ) • x - TA x := by
    intro x hx
    have horth : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x.ofLp = 0 := by
      have h0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hx
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      have hdot : u₀.ofLp ⬝ᵥ star x.ofLp =
          (1 / √(n : ℝ)) * ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x.ofLp) := by
        simp only [u₀, dotProduct, star_trivial, Finset.mul_sum, one_mul]
      rw [hdot] at h0
      rcases mul_eq_zero.mp h0 with hbad | hok
      · exfalso; exact (one_div_ne_zero (Real.sqrt_ne_zero'.mpr hn_pos)) hbad
      · exact hok
    ext v
    have hlhs : (TAc x).ofLp v = (Ac *ᵥ x.ofLp) v := rfl
    have hrhs : ((-1 : ℝ) • x - TA x).ofLp v = -x.ofLp v - (A *ᵥ x.ofLp) v := by
      change -1 * x.ofLp v - (A *ᵥ x.ofLp) v = -x.ofLp v - (A *ᵥ x.ofLp) v
      ring
    rw [hlhs, hrhs]
    have hJ0 : (SimpleGraph.allOnesMatrix V ℝ *ᵥ x.ofLp) v = 0 := by
      simpa [Matrix.mulVec, dotProduct] using horth
    rw [hAc_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Pi.sub_apply, Pi.sub_apply,
      hJ0, Matrix.one_mulVec]
    ring
  have hTAc_bK : ∀ j : Fin (n - 1), TAc (bK j).1 = (-1 - μK j) • (bK j).1 := by
    intro j
    rw [hTAc_K (bK j).1 (bK j).2]
    have heig : TA (bK j).1 = μK j • (bK j).1 :=
      congrArg Subtype.val (hSAK.apply_eigenvectorBasis hfin_K j)
    rw [heig]
    ext v
    change (-1 * (bK j).1.ofLp v - (μK j * (bK j).1.ofLp v)) =
      (-1 - μK j) * (bK j).1.ofLp v
    ring
  have hlamn_le : graphLeastEigenvalue Gᶜ ≤ -1 - μK ⟨0, by omega⟩ := by
    let x0 : V → ℝ := (bK ⟨0, by omega⟩).1.ofLp
    have hnorm1 : ‖(bK ⟨0, by omega⟩).1‖ = 1 := by
      rw [Submodule.norm_coe]
      exact bK.orthonormal.1 ⟨0, by omega⟩
    have hdot1 : x0 ⬝ᵥ x0 = 1 := by
      have hsq : ‖(bK ⟨0, by omega⟩).1‖ ^ 2 = 1 := by rw [hnorm1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [x0, dotProduct, sq] using hsq
    have hx0_ne : x0 ≠ 0 := by
      intro h0
      rw [h0, dotProduct_zero] at hdot1
      norm_num at hdot1
    rw [graphLeastEigenvalue_def]
    have hray := leastEigenvalue_le_rayleigh Gᶜ.isSymm_adjMatrix hx0_ne
    have hquad : x0 ⬝ᵥ (Ac *ᵥ x0) = -1 - μK ⟨0, by omega⟩ := by
      have hv := hTAc_bK ⟨0, by omega⟩
      have hmul : Ac *ᵥ x0 = (-1 - μK ⟨0, by omega⟩) • x0 :=
        congrArg WithLp.ofLp hv
      rw [hmul, dotProduct_smul, smul_eq_mul, hdot1, mul_one]
    rw [hquad, hdot1, div_one] at hray
    exact hray
  have hlamn_ge : -1 - μK ⟨0, by omega⟩ ≤ graphLeastEigenvalue Gᶜ := by
    rw [graphLeastEigenvalue_def,
      le_leastEigenvalue_iff_forall_quadForm Gᶜ.isSymm_adjMatrix]
    intro x
    let ux : E := WithLp.toLp 2 x
    have hparseval : ∑ i : Fin n, ‖wA.repr ux i‖ ^ 2 = x ⬝ᵥ x := by
      rw [← EuclideanSpace.norm_sq_eq (wA.repr ux), wA.repr.norm_map,
        EuclideanSpace.norm_sq_eq]
      simp [ux, dotProduct, sq]
    let ν : Fin n → ℝ := fun i ↦
      if hi : i.1 = 0 then (n : ℝ) - 1 - (d : ℝ) else -1 - μK ⟨i.1 - 1, by omega⟩
    have hwAc_eig : ∀ i : Fin n, TAc (wA i) = ν i • wA i := by
      intro i
      rw [hwA_apply]
      by_cases hi0 : i.1 = 0
      · have hi_fin : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_fin]
        simp only [vVec, ν, ↓reduceDIte]
        exact hTAc_u₀
      · simp only [vVec, ν, hi0, ↓reduceDIte]
        exact hTAc_bK ⟨i.1 - 1, by omega⟩
    have hinner : RCLike.re (inner ℝ (TAc ux) ux) = x ⬝ᵥ (Ac *ᵥ x) := by
      rw [RCLike.re_to_real, real_inner_comm]
      exact Matrix.inner_toEuclideanCLM Ac ux ux
    have hsum := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis TAc wA hwAc_eig ux
    rw [hinner] at hsum
    have hν_ge : ∀ i : Fin n, -1 - μK ⟨0, by omega⟩ ≤ ν i := by
      intro i
      by_cases hi0 : i.1 = 0
      · simp only [ν, hi0, ↓reduceDIte]
        have hd_cast : (d : ℝ) ≤ (n : ℝ) - 1 := by
          have : (d : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hd_le
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
        by_cases htop : G = ⊤
        · subst htop
          have hd_eq : d = n - 1 := by
            obtain ⟨v₀⟩ := hne
            have hdeg := hreg v₀
            have htop_deg : (⊤ : SimpleGraph V).degree v₀ = n - 1 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have hfin : (⊤ : SimpleGraph V).neighborFinset v₀ = Finset.univ.erase v₀ := by
                ext w
                simp [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, ne_comm]
              rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
            rw [htop_deg] at hdeg
            exact hdeg.symm
          have htop_eig : μK ⟨0, by omega⟩ = -1 := by
            have h0_K := hTAc_bK ⟨0, by omega⟩
            have hAc_zero : Ac = 0 := by
              ext a b
              simp [Ac]
            have hTAc_zero : TAc (bK ⟨0, by omega⟩).1 = 0 := by
              ext a
              change (Ac *ᵥ _) a = 0
              simp [hAc_zero]
            rw [hTAc_zero] at h0_K
            have hbnorm : (bK ⟨0, by omega⟩).1 ≠ 0 := by
              intro h0
              have hn1 : ‖(bK ⟨0, by omega⟩).1‖ = 1 := by
                rw [Submodule.norm_coe]
                exact bK.orthonormal.1 ⟨0, by omega⟩
              rw [h0, norm_zero] at hn1
              norm_num at hn1
            have hsc : -1 - μK ⟨0, by omega⟩ = 0 :=
              (smul_eq_zero.mp h0_K.symm).resolve_right hbnorm
            linarith
          have hd_cast' : (d : ℝ) = (n : ℝ) - 1 := by
            rw [hd_eq, Nat.cast_sub (by omega)]
            simp
          linarith
        · have hnn : 0 ≤ μK ⟨0, by omega⟩ := by
            rw [← hlam2_eq]
            exact regular_secondEigenvalue_nonneg G htop
          linarith
      · simp only [ν, hi0, ↓reduceDIte]
        have hle0 : μK ⟨i.1 - 1, by omega⟩ ≤ μK ⟨0, by omega⟩ :=
          hμK_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))
        linarith
    rw [hsum, ← hparseval, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hν_ge i) (sq_nonneg _)
  refine ⟨by linarith, fun z hz ↦ ?_⟩
  let uz : E := WithLp.toLp 2 z
  have huz_K : uz ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    change z ⬝ᵥ (fun _ : V ↦ 1 / √(n : ℝ)) = 0
    have hdot : z ⬝ᵥ (fun _ : V ↦ 1 / √(n : ℝ)) =
        (1 / √(n : ℝ)) * ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ z) := by
      simp only [dotProduct, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hdot, hz, mul_zero]
  let kz : K := ⟨uz, huz_K⟩
  have hsumK := hSAK.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hfin_K kz
  have hinnerK : RCLike.re (inner ℝ (TAK kz) kz) = z ⬝ᵥ (A *ᵥ z) := by
    rw [Submodule.coe_inner, RCLike.re_to_real, real_inner_comm]
    exact Matrix.inner_toEuclideanCLM A uz uz
  have hparsevalK : ∑ j : Fin (n - 1), ‖bK.repr kz j‖ ^ 2 = z ⬝ᵥ z := by
    have hnorm_kz : ‖kz‖ = ‖uz‖ := Submodule.norm_coe kz
    rw [← EuclideanSpace.norm_sq_eq (bK.repr kz), bK.repr.norm_map, hnorm_kz,
      EuclideanSpace.norm_sq_eq]
    simp [uz, dotProduct, sq]
  rw [hinnerK] at hsumK
  rw [hsumK, hlam2_eq, ← hparsevalK, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hμK_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))) (sq_nonneg _)

/-- For a `d`-regular graph `G` of order `n ≥ 2`,
`graphLeastEigenvalue Gᶜ = -1 - graphSecondEigenvalue G`. -/
theorem regular_compl_leastEigenvalue_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hcard : 2 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree d) :
    graphLeastEigenvalue Gᶜ = -1 - graphSecondEigenvalue G := by
  classical
  exact (regular_compl_leastEigenvalue_and_orth_rayleigh hreg hcard).1

/-- Expander-mixing positive-discrepancy bound for a `d`-regular graph `G` of order `n ≥ 2`:
`G.positiveDiscrepancy ≤ (n / 8) * (graphSecondEigenvalue G + d / (n - 1))`. -/
theorem regular_positiveDiscrepancy_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hcard : 2 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree d) :
    G.positiveDiscrepancy ≤
      ((Fintype.card V : ℝ) / 8) *
        (graphSecondEigenvalue G + (d : ℝ) / ((Fintype.card V : ℝ) - 1)) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let n : ℝ := (Fintype.card V : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast hcard
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hp_eq : G.globalEdgeDensity = (d : ℝ) / (n - 1) := by
    have havg : G.averageDegree = (d : ℝ) := by
      have hmul := G.averageDegree_mul_card_eq_sum_degrees
      have hsum : (∑ v : V, (G.degree v : ℝ)) = (d : ℝ) * n := by
        simp [hreg _, n, mul_comm]
      rw [hsum] at hmul
      exact mul_right_cancel₀ hn_pos.ne' hmul
    have hrel := G.averageDegree_eq_globalEdgeDensity_mul_sub_one hcard
    change G.averageDegree = G.globalEdgeDensity * (n - 1) at hrel
    rw [havg] at hrel
    exact (eq_div_iff hn1_pos.ne').mpr hrel.symm
  have horth_rayleigh := (regular_compl_leastEigenvalue_and_orth_rayleigh hreg hcard).2
  rw [SimpleGraph.positiveDiscrepancy_le_iff]
  intro S
  let indS : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  let ones : V → ℝ := fun _ ↦ 1
  let c : ℝ := (#S : ℝ) / n
  let z : V → ℝ := fun v ↦ indS v - c
  have hz_orth : ones ⬝ᵥ z = 0 := by
    simp only [ones, z, dotProduct, one_mul, Finset.sum_sub_distrib, indS, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, c]
    have : (Fintype.card V : ℝ) * ((#S : ℝ) / n) = (#S : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    linarith
  have hzz : z ⬝ᵥ z = (#S : ℝ) * (1 - (#S : ℝ) / n) := by
    have h1 : indS ⬝ᵥ indS = (#S : ℝ) := by
      simp [indS, dotProduct, mul_ite]
    have h2 : indS ⬝ᵥ ones = (#S : ℝ) := by
      simp [indS, ones, dotProduct]
    have h3 : ones ⬝ᵥ ones = n := by
      simp [ones, dotProduct, n]
    have hexp : z ⬝ᵥ z = indS ⬝ᵥ indS - 2 * c * (indS ⬝ᵥ ones) + c ^ 2 * (ones ⬝ᵥ ones) := by
      simp only [z, dotProduct, Finset.mul_sum]
      calc ∑ v : V, (indS v - c) * (indS v - c)
          = ∑ v : V, (indS v * indS v - 2 * c * (indS v * ones v) +
              c ^ 2 * (ones v * ones v)) := by
            refine Finset.sum_congr rfl fun v _ ↦ by simp [ones]; ring
        _ = (∑ v : V, indS v * indS v) - (∑ v : V, 2 * c * (indS v * ones v)) +
              (∑ v : V, c ^ 2 * (ones v * ones v)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hexp, h1, h2, h3]
    dsimp [c]
    field_simp
    ring
  have hzz_le : z ⬝ᵥ z ≤ n / 4 := by
    rw [hzz]
    have hsq : 0 ≤ ((#S : ℝ) - n / 2) ^ 2 := sq_nonneg _
    have : (#S : ℝ) * (1 - (#S : ℝ) / n) = n / 4 - ((#S : ℝ) - n / 2) ^ 2 / n := by
      field_simp
      ring
    have hdiv_nn : 0 ≤ ((#S : ℝ) - n / 2) ^ 2 / n := div_nonneg hsq hn_pos.le
    linarith
  have hdisc2 : 2 * G.setDiscrepancy S =
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) + G.globalEdgeDensity * (z ⬝ᵥ z) := by
    rw [SimpleGraph.setDiscrepancy_def]
    have hA_ind : indS ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS) =
        2 * (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
      rw [card_induce_edgeFinset_mul_two]
      have hmul : ∀ u : V, (G.adjMatrix ℝ *ᵥ indS) u =
          ∑ v ∈ S, (G.adjMatrix ℝ) u v := fun u ↦ by
        simp only [Matrix.mulVec, dotProduct, indS, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        simp
      simp only [dotProduct, hmul, indS, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      simp
    have hAz : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) =
        indS ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS) - (d : ℝ) * (#S : ℝ) ^ 2 / n := by
      have hA_ones : G.adjMatrix ℝ *ᵥ ones = fun _ ↦ (d : ℝ) := by
        ext v
        simp [ones, hreg v]
      have hsub : z = indS - c • ones := by
        ext v; simp [z, ones]
      have hdot_mul : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) =
          (indS - c • ones) ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS - c • fun _ : V ↦ (d : ℝ)) := by
        rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_smul, hA_ones]
      rw [hdot_mul, dotProduct_sub, sub_dotProduct, sub_dotProduct]
      have hsymm_term : (c • ones) ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS) =
          indS ⬝ᵥ (c • fun _ : V ↦ (d : ℝ)) := by
        calc (c • ones) ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS)
            = c * (ones ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS)) := by rw [smul_dotProduct, smul_eq_mul]
          _ = c * ((G.adjMatrix ℝ *ᵥ ones) ⬝ᵥ indS) := by
              congr 1
              simp only [Matrix.mulVec, dotProduct]
              calc ∑ u : V, ones u * ∑ v : V, (G.adjMatrix ℝ) u v * indS v
                  = ∑ u : V, ∑ v : V, ones u * ((G.adjMatrix ℝ) u v * indS v) := by
                    refine Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
                _ = ∑ v : V, ∑ u : V, ones u * ((G.adjMatrix ℝ) u v * indS v) := Finset.sum_comm
                _ = ∑ v : V, (∑ u : V, (G.adjMatrix ℝ) v u * ones u) * indS v := by
                    refine Finset.sum_congr rfl fun v _ ↦ ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun u _ ↦ ?_
                    have hsymm : (G.adjMatrix ℝ) u v = (G.adjMatrix ℝ) v u :=
                      ((G.isSymm_adjMatrix (α := ℝ)).apply u v).symm
                    rw [hsymm]
                    ring
          _ = c * ((fun _ : V ↦ (d : ℝ)) ⬝ᵥ indS) := by rw [hA_ones]
          _ = indS ⬝ᵥ (c • fun _ : V ↦ (d : ℝ)) := by
              rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      have hind_d : indS ⬝ᵥ (c • fun _ : V ↦ (d : ℝ)) = c * (d : ℝ) * (#S : ℝ) := by
        simp [indS, dotProduct]
        ring
      have hones_d : (c • ones) ⬝ᵥ (c • fun _ : V ↦ (d : ℝ)) = c ^ 2 * (d : ℝ) * n := by
        simp [ones, dotProduct, n]
        ring
      rw [hsymm_term, hind_d, hones_d]
      dsimp [c]
      field_simp
      ring
    have hoff_eq : 2 * ((#S).choose 2 : ℝ) = (#S : ℝ) ^ 2 - (#S : ℝ) := by
      rw [Nat.cast_choose_two]
      ring
    rw [mul_sub, ← hA_ind]
    have hp_id : G.globalEdgeDensity * (2 * ((#S).choose 2 : ℝ)) =
        (d : ℝ) * (#S : ℝ) ^ 2 / n - G.globalEdgeDensity * (z ⬝ᵥ z) := by
      rw [hoff_eq, hzz, hp_eq]
      field_simp
      ring
    linarith
  have hboundA := horth_rayleigh z hz_orth
  have hcoeff_nn : 0 ≤ graphSecondEigenvalue G + G.globalEdgeDensity := by
    by_cases htop : G = ⊤
    · subst htop
      have hp1 : (⊤ : SimpleGraph V).globalEdgeDensity = 1 := by
        rw [SimpleGraph.globalEdgeDensity_congr_decidable]
        exact SimpleGraph.globalEdgeDensity_top hcard
      have hlam_compl : graphLeastEigenvalue (⊤ : SimpleGraph V)ᶜ = 0 := by
        rw [compl_top, graphLeastEigenvalue_def]
        have hbot : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by simp
        rw [hbot, leastEigenvalue_eq_eigenvalues₀ Matrix.isHermitian_zero]
        have htr : ∑ i : Fin (Fintype.card V),
            ((Matrix.isHermitian_zero (n := V) (α := ℝ)).eigenvalues₀ i) ^ 2 = 0 := by
          rw [← frobNorm_sq_eq_sum_eigenvalues₀_sq (Matrix.isHermitian_zero (n := V) (α := ℝ)),
            PaperLib.Matrix.frobNorm_zero]
          ring
        have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp htr
          ⟨Fintype.card V - 1, by omega⟩ (Finset.mem_univ _)
        exact sq_eq_zero_iff.mp hsq0
      have hrel := (regular_compl_leastEigenvalue_and_orth_rayleigh hreg hcard).1
      linarith
    · have h1 := regular_secondEigenvalue_nonneg G htop
      have h2 := G.globalEdgeDensity_nonneg
      linarith
  have hstep : 2 * G.setDiscrepancy S ≤
      (graphSecondEigenvalue G + G.globalEdgeDensity) * (n / 4) := by
    calc 2 * G.setDiscrepancy S
        = z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) + G.globalEdgeDensity * (z ⬝ᵥ z) := hdisc2
      _ ≤ graphSecondEigenvalue G * (z ⬝ᵥ z) + G.globalEdgeDensity * (z ⬝ᵥ z) := by
          linarith
      _ = (graphSecondEigenvalue G + G.globalEdgeDensity) * (z ⬝ᵥ z) := by ring
      _ ≤ (graphSecondEigenvalue G + G.globalEdgeDensity) * (n / 4) :=
          mul_le_mul_of_nonneg_left hzz_le hcoeff_nn
  rw [hp_eq] at hstep
  linarith

private def mat2K2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]

private def matP4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨
        (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

private theorem secondEigenvalue_mat2K2_ge :
    √2 - 1 ≤ secondEigenvalue mat2K2 := by
  have hsymm : mat2K2.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2K2]
  have hH : mat2K2.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsymm
  rw [secondEigenvalue_eq_eigenvalues₀ hH (by decide)]
  let E4 := EuclideanSpace ℝ (Fin 4)
  have hE4 : Module.finrank ℝ E4 = 4 := by simp [E4, finrank_euclideanSpace]
  let hS := (Matrix.isSymmetric_toEuclideanLin_iff (A := mat2K2)).mpr hH
  let u1 : E4 := WithLp.toLp 2 ![1 / √2, 0, 1 / √2, 0]
  let u2 : E4 := WithLp.toLp 2 ![0, 1 / √2, 0, 1 / √2]
  let u3 : E4 := WithLp.toLp 2 ![1 / √2, 0, -(1 / √2), 0]
  let u4 : E4 := WithLp.toLp 2 ![0, 1 / √2, 0, -(1 / √2)]
  let vVec : Fin 4 → E4 := ![u1, u2, u3, u4]
  have hinv2 : (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hv_ortho : Orthonormal ℝ vVec := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;>
      simp [vVec, u1, u2, u3, u4, dotProduct, Fin.sum_univ_four] <;>
      norm_num [hinv2]
  let w : OrthonormalBasis (Fin 4) ℝ E4 :=
    OrthonormalBasis.mk hv_ortho
      (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by
        rw [Fintype.card_fin, hE4])).ge
  let μ : Fin 4 → ℝ := ![1, 1, -1, -1]
  have hμ_anti : Antitone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ]
  have hw_eig : ∀ i : Fin 4, Matrix.toEuclideanLin mat2K2 (w i) = μ i • w i := by
    intro i
    have hw_eq : w i = vVec i := by rw [OrthonormalBasis.coe_mk]
    rw [hw_eq]
    ext k
    change (mat2K2 *ᵥ (vVec i).ofLp) k = μ i * (vVec i).ofLp k
    fin_cases i <;> fin_cases k <;>
      simp [mat2K2, vVec, u1, u2, u3, u4, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have heig := hS.eigenvalues_eq_of_eigenbasis hE4 w hμ_anti hw_eig
  have h1 : hH.eigenvalues₀ ⟨1, by decide⟩ = 1 := by
    have h1' : hS.eigenvalues hE4 ⟨1, by decide⟩ = μ ⟨1, by decide⟩ :=
      congrFun heig ⟨1, by decide⟩
    have h0 : hS.eigenvalues hE4 ⟨1, by decide⟩ = hH.eigenvalues₀ ⟨1, by decide⟩ := rfl
    rw [h0] at h1'
    simpa [μ] using h1'
  rw [h1]
  have hrt2_le : √2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith

private theorem secondEigenvalue_matP4_ge :
    √2 - 1 ≤ secondEigenvalue matP4 := by
  have hsymm : matP4.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matP4]
  have hH : matP4.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsymm
  rw [secondEigenvalue_eq_eigenvalues₀ hH (by decide)]
  let E4 := EuclideanSpace ℝ (Fin 4)
  have hE4 : Module.finrank ℝ E4 = 4 := by simp [E4, finrank_euclideanSpace]
  let hS := (Matrix.isSymmetric_toEuclideanLin_iff (A := matP4)).mpr hH
  have hrt5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let φ : ℝ := (√5 + 1) / 2
  let ψ : ℝ := (√5 - 1) / 2
  have hφψ : φ * ψ = 1 := by dsimp [φ, ψ]; nlinarith [hsq5]
  have hφ_sq : φ ^ 2 = φ + 1 := by dsimp [φ]; nlinarith [hsq5]
  have hφ_sub_ψ : φ - ψ = 1 := by dsimp [φ, ψ]; ring
  let c1 : ℝ := 1 / √(2 * (1 + φ ^ 2))
  have hc1_sq : c1 ^ 2 * (2 * (1 + φ ^ 2)) = 1 := by
    have hpos : 0 < 2 * (1 + φ ^ 2) := by positivity
    dsimp [c1]
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']
  have hc1_sum : c1 ^ 2 * 2 + c1 ^ 2 * φ ^ 2 * 2 = 1 := by
    linarith [hc1_sq]
  let v1 : E4 := WithLp.toLp 2 fun k : Fin 4 ↦
    if k = 0 ∨ k = 1 then c1 else c1 * φ
  let v2 : E4 := WithLp.toLp 2 fun k : Fin 4 ↦
    if k = 0 then c1 * φ else if k = 1 then -(c1 * φ) else if k = 2 then c1 else -c1
  let v3 : E4 := WithLp.toLp 2 fun k : Fin 4 ↦
    if k = 0 ∨ k = 1 then c1 * φ else -c1
  let v4 : E4 := WithLp.toLp 2 fun k : Fin 4 ↦
    if k = 0 then c1 else if k = 1 then -c1 else if k = 2 then -(c1 * φ) else c1 * φ
  let vVec : Fin 4 → E4 := fun i ↦
    if i = 0 then v1 else if i = 1 then v2 else if i = 2 then v3 else v4
  have hv_ortho : Orthonormal ℝ vVec := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp_rw [Pi.star_apply, star_trivial]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [vVec, v1, v2, v3, v4, PiLp.toLp_apply];
       norm_num;
       first
       | done
       | (ring; done)
       | exact (by linarith [hc1_sum]))
  let w : OrthonormalBasis (Fin 4) ℝ E4 :=
    OrthonormalBasis.mk hv_ortho
      (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by
        rw [Fintype.card_fin, hE4])).ge
  let μ : Fin 4 → ℝ := fun i ↦
    if i = 0 then φ else if i = 1 then ψ else if i = 2 then -ψ else -φ
  have hrt5_gt1 : (1 : ℝ) < √5 := by nlinarith [hsq5, hrt5_pos]
  have hμ_anti : Antitone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ, φ, ψ] <;> linarith
  have hw_eig : ∀ i : Fin 4, Matrix.toEuclideanLin matP4 (w i) = μ i • w i := by
    intro i
    have hw_eq : w i = vVec i := by rw [OrthonormalBasis.coe_mk]
    rw [hw_eq]
    ext k
    change (matP4 *ᵥ (vVec i).ofLp) k = μ i * (vVec i).ofLp k
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> fin_cases k <;>
      (dsimp only [matP4, Matrix.of_apply, vVec, v1, v2, v3, v4, μ, PiLp.toLp_apply];
       norm_num;
       first
       | linear_combination c1 * hφψ
       | linear_combination -c1 * hφψ
       | linear_combination c1 * hφ_sq
       | linear_combination -c1 * hφ_sq
       | linear_combination c1 * hφ_sub_ψ)
  have heig := hS.eigenvalues_eq_of_eigenbasis hE4 w hμ_anti hw_eig
  have h1 : hH.eigenvalues₀ ⟨1, by decide⟩ = ψ := by
    have h1' : hS.eigenvalues hE4 ⟨1, by decide⟩ = μ ⟨1, by decide⟩ :=
      congrFun heig ⟨1, by decide⟩
    have h0 : hS.eigenvalues hE4 ⟨1, by decide⟩ = hH.eigenvalues₀ ⟨1, by decide⟩ := rfl
    rw [h0] at h1'
    simpa [μ] using h1'
  rw [h1]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcmp : 2 * √2 ≤ √5 + 1 := by
    have hsq_lhs : (2 * √2) ^ 2 = 8 := by nlinarith [hsq2]
    have hsq_rhs : (√5 + 1) ^ 2 = 6 + 2 * √5 := by nlinarith [hsq5]
    nlinarith [Real.sqrt_nonneg 2, hrt5_gt1]
  dsimp [ψ]
  linarith

/-- Petrović's spectral bound: if `G` is `d`-regular (automatically of order `n ≥ 4` when `Gᶜ` is
not a union of cliques) and `Gᶜ` is not a union of cliques, then
`√2 - 1 ≤ graphSecondEigenvalue G`. -/
theorem regular_secondEigenvalue_ge_sqrt_two_sub_one_of_not_isUnionOfCliques_compl
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hnot : ¬ IsUnionOfCliques Gᶜ) :
    √2 - 1 ≤ graphSecondEigenvalue G := by
  classical
  rw [isUnionOfCliques_def] at hnot
  push Not at hnot
  rcases hnot with ⟨u, v, w, huv_c, hvw_c, huw_ne, hnadj_uw_c⟩
  have huv_ne : u ≠ v := huv_c.ne
  have hvw_ne : v ≠ w := hvw_c.ne
  have hnadj_uv : ¬ G.Adj u v := (SimpleGraph.compl_adj G u v).mp huv_c |>.2
  have hnadj_vw : ¬ G.Adj v w := (SimpleGraph.compl_adj G v w).mp hvw_c |>.2
  have hadj_uw : G.Adj u w := by
    by_contra h
    exact hnadj_uw_c ((SimpleGraph.compl_adj G u w).mpr ⟨huw_ne, h⟩)
  have hex_y : ∃ y : V, G.Adj v y ∧ ¬ G.Adj u y := by
    by_contra! hsub
    have hsub_fin : G.neighborFinset v ⊆ G.neighborFinset u := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hsub y hy
    have hlt : #(G.neighborFinset v) < #(G.neighborFinset u) := by
      refine Finset.card_lt_card ⟨hsub_fin, fun hrev ↦ ?_⟩
      have hw_u : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).2 hadj_uw
      have hw_v : w ∈ G.neighborFinset v := hrev hw_u
      exact hnadj_vw ((SimpleGraph.mem_neighborFinset G v w).1 hw_v)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hreg v, hreg u] at hlt
    exact lt_irrefl d hlt
  rcases hex_y with ⟨y, hadj_vy, hnadj_uy⟩
  have huy_ne : u ≠ y := fun h ↦ by subst h; exact hnadj_uv hadj_vy.symm
  have hvy_ne : v ≠ y := hadj_vy.ne
  have hwy_ne : w ≠ y := fun h ↦ by subst h; exact hnadj_uy hadj_uw
  let f : Fin 4 ↪ V :=
    ⟨![u, v, w, y], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [Ne.symm huv_ne, Ne.symm huw_ne, Ne.symm huy_ne,
          Ne.symm hvw_ne, Ne.symm hvy_ne, Ne.symm hwy_ne]⟩
  have hnot_vu : ¬ G.Adj v u := fun h ↦ hnadj_uv h.symm
  have hnot_wv : ¬ G.Adj w v := fun h ↦ hnadj_vw h.symm
  have hnot_yu : ¬ G.Adj y u := fun h ↦ hnadj_uy h.symm
  have hadj_wu : G.Adj w u := hadj_uw.symm
  have hadj_yv : G.Adj y v := hadj_vy.symm
  have h00 : ¬ G.Adj u u := G.loopless.irrefl u
  have h11 : ¬ G.Adj v v := G.loopless.irrefl v
  have h22 : ¬ G.Adj w w := G.loopless.irrefl w
  have h33 : ¬ G.Adj y y := G.loopless.irrefl y
  by_cases hadj_wy : G.Adj w y
  · have hadj_yw : G.Adj y w := hadj_wy.symm
    have hB_symm : matP4.IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matP4]
    have hB_apply : ∀ i j : Fin 4, matP4 i j = (G.adjMatrix ℝ) (f i) (f j) := by
      intro i j
      rw [SimpleGraph.adjMatrix_apply]
      have hpos : ∀ {a b : V}, G.Adj a b → (1 : ℝ) = if G.Adj a b then 1 else 0 :=
        fun h ↦ (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)).symm
      have hneg : ∀ {a b : V}, ¬ G.Adj a b → (0 : ℝ) = if G.Adj a b then 1 else 0 :=
        fun h ↦ (ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)).symm
      fin_cases i <;> fin_cases j
      · exact hneg h00
      · exact hneg hnadj_uv
      · exact hpos hadj_uw
      · exact hneg hnadj_uy
      · exact hneg hnot_vu
      · exact hneg h11
      · exact hneg hnadj_vw
      · exact hpos hadj_vy
      · exact hpos hadj_wu
      · exact hneg hnot_wv
      · exact hneg h22
      · exact hpos hadj_wy
      · exact hneg hnot_yu
      · exact hpos hadj_yv
      · exact hpos hadj_yw
      · exact hneg h33
    exact secondEigenvalue_matP4_ge.trans
      (cauchy_interlace_secondEigenvalue (by decide) G f hB_symm hB_apply)
  · have hnot_yw : ¬ G.Adj y w := fun h ↦ hadj_wy h.symm
    have hB_symm : mat2K2.IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mat2K2]
    have hB_apply : ∀ i j : Fin 4, mat2K2 i j = (G.adjMatrix ℝ) (f i) (f j) := by
      intro i j
      rw [SimpleGraph.adjMatrix_apply]
      have hpos : ∀ {a b : V}, G.Adj a b → (1 : ℝ) = if G.Adj a b then 1 else 0 :=
        fun h ↦ (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)).symm
      have hneg : ∀ {a b : V}, ¬ G.Adj a b → (0 : ℝ) = if G.Adj a b then 1 else 0 :=
        fun h ↦ (ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)).symm
      fin_cases i <;> fin_cases j
      · exact hneg h00
      · exact hneg hnadj_uv
      · exact hpos hadj_uw
      · exact hneg hnadj_uy
      · exact hneg hnot_vu
      · exact hneg h11
      · exact hneg hnadj_vw
      · exact hpos hadj_vy
      · exact hpos hadj_wu
      · exact hneg hnot_wv
      · exact hneg h22
      · exact hneg hadj_wy
      · exact hneg hnot_yu
      · exact hpos hadj_yv
      · exact hneg hnot_yw
      · exact hneg h33
    exact secondEigenvalue_mat2K2_ge.trans
      (cauchy_interlace_secondEigenvalue (by decide) G f hB_symm hB_apply)

/-- If `G` is `d`-regular of order `n ≥ 2` and `Gᶜ` is not a union of cliques, then
`G.positiveDiscrepancy ≤ ((2 + √2) / 8) * n * graphSecondEigenvalue G`. -/
theorem regular_positiveDiscrepancy_le_of_not_isUnionOfCliques_compl
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hcard : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d)
    (hnot : ¬ IsUnionOfCliques Gᶜ) :
    G.positiveDiscrepancy ≤
      ((2 + √2) / 8) * (Fintype.card V : ℝ) * graphSecondEigenvalue G := by
  have h1 := regular_positiveDiscrepancy_le G hcard hreg
  have hlam := regular_secondEigenvalue_ge_sqrt_two_sub_one_of_not_isUnionOfCliques_compl
    G hreg hnot
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  have hd_le_nat : d ≤ Fintype.card V - 1 := by
    have hlt := G.degree_lt_card_verts v₀
    rw [hreg v₀] at hlt
    omega
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hd_div_le : (d : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hn1_pos]
    have : (d : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hd_le_nat
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul_ge_one : 1 ≤ (√2 + 1) * graphSecondEigenvalue G := by
    have hpos : 0 ≤ √2 + 1 := by positivity
    calc (1 : ℝ) = (√2 + 1) * (√2 - 1) := by nlinarith [hsq2]
      _ ≤ (√2 + 1) * graphSecondEigenvalue G := mul_le_mul_of_nonneg_left hlam hpos
  calc G.positiveDiscrepancy
      ≤ ((Fintype.card V : ℝ) / 8) *
          (graphSecondEigenvalue G + (d : ℝ) / ((Fintype.card V : ℝ) - 1)) := h1
    _ ≤ ((Fintype.card V : ℝ) / 8) *
          (graphSecondEigenvalue G + (√2 + 1) * graphSecondEigenvalue G) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = ((2 + √2) / 8) * (Fintype.card V : ℝ) * graphSecondEigenvalue G := by ring

end Papers.arxiv_2610_02681
