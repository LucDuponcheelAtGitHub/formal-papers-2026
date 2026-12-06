module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v2), https://arxiv.org/abs/2610.02681v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PositiveDiscrepancy
public import Papers.arxiv_2610_02681.GraphDefs
public import Papers.arxiv_2610_02681.MatrixDefs
public import Papers.arxiv_2610_02681.MatrixPreliminaries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Discrepancy Matrix, Degree Deviation, and Positive Semidefinite Certificate

This module formalizes Section 4.1 (Lemmas 4.1 and 4.2) of Leyou Xu and Bo Zhou, *Positive
discrepancy of graphs far from Turán graphs* (`arXiv:2610.02681v2`), proved under standard Lean
axioms:

* **Discrepancy matrix** (`discrepancyMatrix`): `M(G) = A(G) - p(G)(J - I)`, together with
  symmetry, vanishing diagonal, entrywise bound `|M(G)_{u,v}| ≤ 1`, row-sum formula
  `M(G) *ᵥ 1 = d_G - d(G)`, orthogonality `1 ⬝ᵥ (M(G) *ᵥ 1) = 0`, and subset quadratic-form
  identity `1_U ⬝ᵥ (M(G) *ᵥ 1_U) = 2 * disc_G(U)`.
* **Lemma 4.1 (`sum_abs_degree_sub_averageDegree_le`)**: degree deviation
  bound `∑ v, |d_G(v) - d(G)| ≤ 2 n √(2 disc^+(G))` via independent Bernoulli subset sampling.
* **Lemma 4.2 (`exists_diag_posSemidef_certificate`)**: existence of
  `y ≥ 0` and `R ≽ 0` with `diag(y) - M(G) + R ≽ 0`, `R_{v,v} ≤ 2`, and
  `∑ v, y_v + (1 / 4) ‖R‖_F^2 ≤ 4 π disc^+(G)` via variational minimization of
  `Φ(y) = ∑ v, y_v + g(M(G) - diag(y))` and Goemans–Williamson hyperplane rounding.
-/

public section

namespace Papers.arxiv_2610_02681

open Finset
open scoped BigOperators Matrix Real Topology

/-! ### 1. Discrepancy Matrix and Quadratic-Form Identities -/

/-- The discrepancy matrix `M(G) = A(G) - p(G) (J - I)` of a finite simple graph `G`, where
`p(G) = G.globalEdgeDensity`. -/
noncomputable def discrepancyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.adjMatrix ℝ - G.globalEdgeDensity • (SimpleGraph.allOnesMatrix V ℝ - (1 : Matrix V V ℝ))

/-- Definitional expansion of `discrepancyMatrix`. -/
theorem discrepancyMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    discrepancyMatrix G =
      G.adjMatrix ℝ -
        G.globalEdgeDensity • (SimpleGraph.allOnesMatrix V ℝ - (1 : Matrix V V ℝ)) := by
  unfold discrepancyMatrix
  rfl

/-- Symmetry of the discrepancy matrix `discrepancyMatrix G`. -/
theorem isSymm_discrepancyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (discrepancyMatrix G).IsSymm := by
  rw [discrepancyMatrix_def]
  exact G.isSymm_adjMatrix.sub
    (((SimpleGraph.isSymm_allOnesMatrix V ℝ).sub Matrix.isSymm_one).smul _)

/-- Diagonal entries of `discrepancyMatrix G` vanish identically. -/
@[simp]
theorem discrepancyMatrix_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    discrepancyMatrix G v v = 0 := by
  simp [discrepancyMatrix_def]

/-- Entrywise bound `|discrepancyMatrix G u v| ≤ 1` for all vertices `u, v`. -/
theorem abs_discrepancyMatrix_apply_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    |discrepancyMatrix G u v| ≤ 1 := by
  by_cases huv : u = v
  · subst huv
    simp
  · have hp0 : 0 ≤ G.globalEdgeDensity := G.globalEdgeDensity_nonneg
    have hp1 : G.globalEdgeDensity ≤ 1 := G.globalEdgeDensity_le_one
    rw [discrepancyMatrix_def]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, SimpleGraph.allOnesMatrix_apply,
      Matrix.one_apply_ne huv, sub_zero, mul_one, SimpleGraph.adjMatrix_apply]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Row sums of `discrepancyMatrix G` equal `degree v - averageDegree`. -/
theorem discrepancyMatrix_mulVec_ones {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (discrepancyMatrix G *ᵥ 1) v = (G.degree v : ℝ) - G.averageDegree := by
  have hne : Nonempty V := ⟨v⟩
  have h1 : (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) v = (G.degree v : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, SimpleGraph.adjMatrix_apply]
    rw [← G.card_neighborFinset_eq_degree]
    have hfilt : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> simp
  have h2 : (SimpleGraph.allOnesMatrix V ℝ *ᵥ (1 : V → ℝ)) v = (Fintype.card V : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  have h3 : ((1 : Matrix V V ℝ) *ᵥ (1 : V → ℝ)) v = 1 := by
    simp
  have hmul : (discrepancyMatrix G *ᵥ (1 : V → ℝ)) v =
      (G.degree v : ℝ) - G.globalEdgeDensity * ((Fintype.card V : ℝ) - 1) := by
    rw [discrepancyMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3]
  rw [hmul]
  rcases lt_or_ge (Fintype.card V) 2 with hlt | hge
  · have hcard1 : Fintype.card V = 1 := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      omega
    have hed0 : #G.edgeFinset = 0 := by
      have hle := G.card_edgeFinset_le_card_choose_two
      rw [hcard1] at hle
      simpa using hle
    have havg0 : G.averageDegree = 0 := by
      rw [G.averageDegree_def, hed0]
      simp
    rw [G.globalEdgeDensity_eq_zero_of_card_lt_two hlt, zero_mul, havg0]
  · rw [G.averageDegree_eq_globalEdgeDensity_mul_sub_one hge]

/-- The all-ones vector lies in the kernel of `discrepancyMatrix G`, so
`1 ⬝ᵥ (M(G) *ᵥ 1) = 0`. -/
theorem ones_dotProduct_discrepancyMatrix_mulVec_ones {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 : V → ℝ) ⬝ᵥ (discrepancyMatrix G *ᵥ 1) = 0 := by
  by_cases hne : Nonempty V
  · simp only [dotProduct, Pi.one_apply, one_mul, discrepancyMatrix_mulVec_ones,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← G.averageDegree_mul_card_eq_sum_degrees]
    ring
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [dotProduct]

private def indVec {V : Type*} [DecidableEq V] (U : Finset V) : V → ℝ :=
  fun u ↦ if u ∈ U then 1 else 0

private lemma two_mul_choose_two_real (n : ℕ) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    have hnat : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right]
      simpa using Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
    have hcast : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = ((k + 1) * k : ℕ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith

private lemma indVec_dotProduct_adjMatrix_mulVec_indVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    indVec U ⬝ᵥ (G.adjMatrix ℝ *ᵥ indVec U) =
      2 * (#(G.induce (U : Set V)).edgeFinset : ℝ) := by
  have hmul (u : V) : (G.adjMatrix ℝ *ᵥ indVec U) u =
      ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0 := by
    simp only [Matrix.mulVec, dotProduct, indVec, SimpleGraph.adjMatrix_apply, mul_ite, mul_one,
      mul_zero]
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  have hquad : indVec U ⬝ᵥ (G.adjMatrix ℝ *ᵥ indVec U) =
      ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0 := by
    simp only [dotProduct, hmul, indVec, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  have hsum_ind : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℝ) else 0) =
      ∑ u : (U : Set V), ((G.induce (U : Set V)).degree u : ℝ) := by
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← (G.induce (U : Set V)).card_neighborFinset_eq_degree]
    have hfilt : (G.induce (U : Set V)).neighborFinset u =
        Finset.univ.filter fun v : (U : Set V) ↦ G.Adj u.1 v.1 := by
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  have hdeg : (∑ u : (U : Set V), ((G.induce (U : Set V)).degree u : ℝ)) =
      2 * (#(G.induce (U : Set V)).edgeFinset : ℝ) := by
    have hnat := (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges
    exact_mod_cast hnat
  exact hquad.trans (hsum_ind.trans hdeg)

/-- Quadratic form of `discrepancyMatrix G` on a subset indicator equals
`2 * G.setDiscrepancy U`. -/
theorem finsetInd_dotProduct_discrepancyMatrix_mulVec_finsetInd {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (fun u : V ↦ if u ∈ U then (1 : ℝ) else 0) ⬝ᵥ
        (discrepancyMatrix G *ᵥ fun u : V ↦ if u ∈ U then (1 : ℝ) else 0) =
      2 * G.setDiscrepancy U := by
  change indVec U ⬝ᵥ (discrepancyMatrix G *ᵥ indVec U) = 2 * G.setDiscrepancy U
  have hJ : indVec U ⬝ᵥ (SimpleGraph.allOnesMatrix V ℝ *ᵥ indVec U) = (#U : ℝ) * (#U : ℝ) := by
    have hsum : ∑ v : V, indVec U v = (#U : ℝ) := by
      simp [indVec]
    have hmul : ∀ u : V, (SimpleGraph.allOnesMatrix V ℝ *ᵥ indVec U) u = (#U : ℝ) := by
      intro u
      simp [Matrix.mulVec, dotProduct, hsum]
    simp only [dotProduct, hmul, ← Finset.sum_mul, hsum]
  have hI : indVec U ⬝ᵥ ((1 : Matrix V V ℝ) *ᵥ indVec U) = (#U : ℝ) := by
    rw [Matrix.one_mulVec]
    simp only [dotProduct, indVec, mul_ite, mul_one, mul_zero]
    simp
  rw [discrepancyMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_sub,
    indVec_dotProduct_adjMatrix_mulVec_indVec, hJ, hI, G.setDiscrepancy_def]
  have hchoose := congrArg (G.globalEdgeDensity * ·) (two_mul_choose_two_real (#U))
  linarith

/-! ### 2. Total Degree Deviation Bound -/

private noncomputable def bernoulliWeight {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) (U : Finset V) : ℝ :=
  (∏ v ∈ U, x v) * (∏ v ∈ Uᶜ, (1 - x v))

private lemma bernoulliWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → ℝ} (hx : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1) (U : Finset V) :
    0 ≤ bernoulliWeight x U := by
  refine mul_nonneg (Finset.prod_nonneg fun v _ ↦ (hx v).1) ?_
  exact Finset.prod_nonneg fun v _ ↦ sub_nonneg.mpr (hx v).2

private lemma sum_bernoulliWeight {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℝ) :
    ∑ U : Finset V, bernoulliWeight x U = 1 := by
  have h := Fintype.prod_add x (fun v ↦ 1 - x v)
  have h1 : ∏ v : V, (x v + (1 - x v)) = 1 := by
    refine Finset.prod_eq_one fun v _ ↦ ?_
    ring
  rw [h1] at h
  simpa [bernoulliWeight] using h.symm

private lemma sum_bernoulliWeight_mul_ind_pair {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) {u v : V} (huv : u ≠ v) :
    ∑ U : Finset V, bernoulliWeight x U * (indVec U u * indVec U v) = x u * x v := by
  let g : V → ℝ := fun w ↦ if w = u ∨ w = v then 0 else 1 - x w
  have hprod := Fintype.prod_add x g
  have hlhs : ∏ w : V, (x w + g w) = x u * x v := by
    have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
    have hv : v ∈ (Finset.univ : Finset V).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.mul_prod_erase Finset.univ _ hu,
      ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv]
    have hgu : x u + g u = x u := by simp [g]
    have hgv : x v + g v = x v := by simp [g]
    have hrest : ∏ w ∈ ((Finset.univ : Finset V).erase u).erase v, (x w + g w) = 1 := by
      refine Finset.prod_eq_one fun w hw ↦ ?_
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp [g, hwu, hwv]
    rw [hgu, hgv, hrest, mul_one]
  have hrhs : ∑ U : Finset V, (∏ w ∈ U, x w) * (∏ w ∈ Uᶜ, g w) =
      ∑ U : Finset V, bernoulliWeight x U * (indVec U u * indVec U v) := by
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    by_cases hmem : u ∈ U ∧ v ∈ U
    · have hprod_eq : ∏ w ∈ Uᶜ, g w = ∏ w ∈ Uᶜ, (1 - x w) := by
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hnw : w ∉ U := Finset.mem_compl.mp hw
        have hwu : w ≠ u := fun h ↦ hnw (h ▸ hmem.1)
        have hwv : w ≠ v := fun h ↦ hnw (h ▸ hmem.2)
        simp [g, hwu, hwv]
      rw [hprod_eq]
      simp [bernoulliWeight, indVec, hmem.1, hmem.2]
    · have hzero : ∏ w ∈ Uᶜ, g w = 0 := by
        rw [not_and_or] at hmem
        rcases hmem with hu | hv
        · exact Finset.prod_eq_zero (Finset.mem_compl.mpr hu) (by simp [g])
        · exact Finset.prod_eq_zero (Finset.mem_compl.mpr hv) (by simp [g])
      rw [not_and_or] at hmem
      rcases hmem with hu | hv
      · simp [hzero, indVec, hu]
      · simp [hzero, indVec, hv]
  linarith

private lemma dotProduct_discrepancyMatrix_mulVec_le_of_unit_box {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1) :
    x ⬝ᵥ (discrepancyMatrix G *ᵥ x) ≤ 2 * G.positiveDiscrepancy := by
  let M : Matrix V V ℝ := discrepancyMatrix G
  have hexp : ∑ U : Finset V, bernoulliWeight x U * G.setDiscrepancy U =
      (1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x)) := by
    have hset : ∀ U : Finset V, G.setDiscrepancy U =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, M u v * (indVec U u * indVec U v) := by
      intro U
      have hquad := finsetInd_dotProduct_discrepancyMatrix_mulVec_finsetInd G U
      have hre : (fun u : V ↦ if u ∈ U then (1 : ℝ) else 0) ⬝ᵥ
            (M *ᵥ fun u : V ↦ if u ∈ U then (1 : ℝ) else 0) =
          ∑ u : V, ∑ v : V, M u v * (indVec U u * indVec U v) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          dsimp [indVec]
          ring
      linarith
    have hquad_x : x ⬝ᵥ (M *ᵥ x) = ∑ u : V, ∑ v : V, M u v * (x u * x v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    simp_rw [hset, ← mul_assoc, mul_comm (bernoulliWeight x _) (1 / 2 : ℝ), mul_assoc,
      ← Finset.mul_sum]
    rw [hquad_x]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hterm :
        ∑ U : Finset V, bernoulliWeight x U * (M u v * (indVec U u * indVec U v)) =
          M u v * ∑ U : Finset V, bernoulliWeight x U * (indVec U u * indVec U v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ ↦ by ring
    rw [hterm]
    by_cases huv : u = v
    · subst huv
      simp [M]
    · rw [sum_bernoulliWeight_mul_ind_pair x huv]
  have hsum_le :
      ∑ U : Finset V, bernoulliWeight x U * G.setDiscrepancy U ≤ G.positiveDiscrepancy := by
    calc ∑ U : Finset V, bernoulliWeight x U * G.setDiscrepancy U
        ≤ ∑ U : Finset V, bernoulliWeight x U * G.positiveDiscrepancy :=
          Finset.sum_le_sum fun U _ ↦
            mul_le_mul_of_nonneg_left (G.setDiscrepancy_le_positiveDiscrepancy U)
              (bernoulliWeight_nonneg hx U)
      _ = (∑ U : Finset V, bernoulliWeight x U) * G.positiveDiscrepancy := by
          rw [← Finset.sum_mul]
      _ = G.positiveDiscrepancy := by rw [sum_bernoulliWeight x, one_mul]
  linarith

/-- Total degree deviation bound:
`∑ v, |(G.degree v : ℝ) - G.averageDegree| ≤ 2 * |V| * √(2 * G.positiveDiscrepancy)`. -/
theorem sum_abs_degree_sub_averageDegree_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) :
    ∑ v : V, |(G.degree v : ℝ) - G.averageDegree| ≤
      2 * (Fintype.card V : ℝ) * √(2 * G.positiveDiscrepancy) := by
  classical
  let M : Matrix V V ℝ := discrepancyMatrix G
  let z : V → ℝ := fun v ↦ (G.degree v : ℝ) - G.averageDegree
  have hz_eq : z = M *ᵥ 1 := by
    ext v
    exact (discrepancyMatrix_mulVec_ones G v).symm
  let Z : Finset V := Finset.univ.filter fun v ↦ z v < 0
  let s : ℝ := -∑ v ∈ Z, z v
  have hs_nn : 0 ≤ s := by
    rw [neg_nonneg]
    exact Finset.sum_nonpos fun v hv ↦ (Finset.mem_filter.mp hv).2.le
  have hz_sum : ∑ v : V, z v = 0 := by
    have h1 := ones_dotProduct_discrepancyMatrix_mulVec_ones G
    simpa [dotProduct, hz_eq] using h1
  have hz_split :
      (∑ v ∈ Z, z v) + ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ z v < 0), z v = 0 := by
    simpa [Z] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ z v < 0) z).trans hz_sum
  have hZc_sum : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ z v < 0), z v = s := by
    dsimp [s]
    linarith
  have habs_sum : ∑ v : V, |z v| = 2 * s := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ z v < 0)
      (fun v ↦ |z v|)
    have hZ_abs : ∑ v ∈ Z, |z v| = s := by
      calc ∑ v ∈ Z, |z v| = ∑ v ∈ Z, (-z v) :=
            Finset.sum_congr rfl fun v hv ↦ abs_of_neg (Finset.mem_filter.mp hv).2
        _ = s := by simp [s, Finset.sum_neg_distrib]
    have hZc_abs : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ z v < 0), |z v| = s := by
      calc ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ z v < 0), |z v|
          = ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ z v < 0), z v :=
            Finset.sum_congr rfl fun v hv ↦ abs_of_nonneg (not_lt.mp (Finset.mem_filter.mp hv).2)
        _ = s := hZc_sum
    change (∑ v : V, |z v|) = 2 * s
    rw [← hsplit]
    change (∑ v ∈ Z, |z v|) + (∑ v ∈ Finset.univ.filter (fun v ↦ ¬ z v < 0), |z v|) = 2 * s
    rw [hZ_abs, hZc_abs]
    ring
  rw [habs_sum]
  by_cases hs0 : s = 0
  · rw [hs0, mul_zero]
    positivity
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    let n : ℝ := (Fintype.card V : ℝ)
    have hn_pos : 0 < n := by
      have h2 : (2 : ℝ) ≤ n := by
        dsimp [n]
        exact_mod_cast hcard
      linarith
    have havg_le : G.averageDegree ≤ n := by
      rw [G.averageDegree_eq_sum_degrees_div]
      have hdeg_le : ∑ v : V, (G.degree v : ℝ) ≤ ∑ _v : V, n := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        dsimp [n]
        exact_mod_cast (G.degree_lt_card_verts v).le
      have hsum_le : ∑ v : V, (G.degree v : ℝ) ≤ n * n := by
        simpa [n] using hdeg_le
      exact (div_le_iff₀ hn_pos).mpr hsum_le
    have hz_neg_le : ∀ v ∈ Z, -z v ≤ n := by
      intro v _
      have hd0 : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
      dsimp [z]
      linarith
    have hs_le : s ≤ n ^ 2 := by
      calc s = ∑ v ∈ Z, (-z v) := by simp [s, Finset.sum_neg_distrib]
        _ ≤ ∑ _v ∈ Z, n := Finset.sum_le_sum hz_neg_le
        _ = (#Z : ℝ) * n := by simp
        _ ≤ n * n := by
            refine mul_le_mul_of_nonneg_right ?_ hn_pos.le
            dsimp [n]
            exact_mod_cast (Finset.card_le_univ Z)
        _ = n ^ 2 := by ring
    let t : ℝ := s / n ^ 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one (sq_pos_of_pos hn_pos)).mpr hs_le
    let x : V → ℝ := fun v ↦ 1 - t * indVec Z v
    have hx_box : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 := by
      intro v
      by_cases hv : v ∈ Z
      · simp only [x, indVec, hv, ↓reduceIte, mul_one]
        constructor <;> linarith
      · simp [x, indVec, hv]
    have hupper := dotProduct_discrepancyMatrix_mulVec_le_of_unit_box G hx_box
    have hx_decomp : x = (1 : V → ℝ) - t • indVec Z := by
      ext v
      simp [x, smul_eq_mul]
    have hsymm : M.IsSymm := isSymm_discrepancyMatrix G
    have hcross : (1 : V → ℝ) ⬝ᵥ (M *ᵥ indVec Z) = indVec Z ⬝ᵥ (M *ᵥ 1) := by
      calc (1 : V → ℝ) ⬝ᵥ (M *ᵥ indVec Z)
          = ((1 : V → ℝ) ᵥ* M) ⬝ᵥ indVec Z := Matrix.dotProduct_mulVec _ _ _
        _ = (Mᵀ *ᵥ (1 : V → ℝ)) ⬝ᵥ indVec Z := by rw [Matrix.mulVec_transpose]
        _ = (M *ᵥ (1 : V → ℝ)) ⬝ᵥ indVec Z := by rw [hsymm.eq]
        _ = indVec Z ⬝ᵥ (M *ᵥ 1) := dotProduct_comm _ _
    have hZ_mul_one : indVec Z ⬝ᵥ (M *ᵥ 1) = -s := by
      rw [← hz_eq]
      simp only [dotProduct, indVec, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
        Finset.filter_univ_mem]
      dsimp [s]
      ring
    have h1_mul_1 : (1 : V → ℝ) ⬝ᵥ (M *ᵥ 1) = 0 :=
      ones_dotProduct_discrepancyMatrix_mulVec_ones G
    have hZ_quad_abs : |indVec Z ⬝ᵥ (M *ᵥ indVec Z)| ≤ n ^ 2 := by
      have hsum : indVec Z ⬝ᵥ (M *ᵥ indVec Z) = ∑ u ∈ Z, ∑ v ∈ Z, M u v := by
        simp only [dotProduct, Matrix.mulVec, indVec, mul_ite, mul_one, mul_zero,
          ← Finset.sum_filter, Finset.filter_univ_mem, ite_mul, one_mul, zero_mul]
      rw [hsum]
      calc |∑ u ∈ Z, ∑ v ∈ Z, M u v|
          ≤ ∑ u ∈ Z, |∑ v ∈ Z, M u v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ Z, ∑ v ∈ Z, |M u v| :=
            Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ Z, ∑ _v ∈ Z, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
              abs_discrepancyMatrix_apply_le_one G u v
        _ = (#Z : ℝ) * (#Z : ℝ) := by simp
        _ ≤ n * n := by
            have hZ_le : (#Z : ℝ) ≤ n := by
              dsimp [n]
              exact_mod_cast (Finset.card_le_univ Z)
            exact mul_le_mul hZ_le hZ_le (Nat.cast_nonneg _) hn_pos.le
        _ = n ^ 2 := by ring
    have hZ_quad_lb : -n ^ 2 ≤ indVec Z ⬝ᵥ (M *ᵥ indVec Z) := by
      linarith [(abs_le.mp hZ_quad_abs).1]
    have hlower : s ^ 2 / n ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) := by
      have hquad_exp : x ⬝ᵥ (M *ᵥ x) =
          (1 : V → ℝ) ⬝ᵥ (M *ᵥ 1) - 2 * t * (indVec Z ⬝ᵥ (M *ᵥ 1)) +
            t ^ 2 * (indVec Z ⬝ᵥ (M *ᵥ indVec Z)) := by
        rw [hx_decomp, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
          dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hcross]
        ring
      have hge : 2 * t * s - t ^ 2 * n ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) := by
        rw [hquad_exp, h1_mul_1, hZ_mul_one]
        nlinarith [sq_nonneg t]
      have hid : s ^ 2 / n ^ 2 = 2 * t * s - t ^ 2 * n ^ 2 := by
        dsimp [t]
        field_simp [hn_pos.ne']
        ring
      linarith
    have hsq_le : s ^ 2 ≤ (n * √(2 * G.positiveDiscrepancy)) ^ 2 := by
      have hcomb : s ^ 2 / n ^ 2 ≤ 2 * G.positiveDiscrepancy := hlower.trans hupper
      have hD_nn : 0 ≤ 2 * G.positiveDiscrepancy :=
        mul_nonneg (by norm_num) G.positiveDiscrepancy_nonneg
      calc s ^ 2 = (s ^ 2 / n ^ 2) * n ^ 2 := by field_simp [hn_pos.ne']
        _ ≤ (2 * G.positiveDiscrepancy) * n ^ 2 :=
            mul_le_mul_of_nonneg_right hcomb (sq_nonneg n)
        _ = (n * √(2 * G.positiveDiscrepancy)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hD_nn]
            ring
    have hs_bound : s ≤ n * √(2 * G.positiveDiscrepancy) := by
      have hrhs_nn : 0 ≤ n * √(2 * G.positiveDiscrepancy) :=
        mul_nonneg hn_pos.le (Real.sqrt_nonneg _)
      calc s = √(s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
        _ ≤ √((n * √(2 * G.positiveDiscrepancy)) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = n * √(2 * G.positiveDiscrepancy) := Real.sqrt_sq hrhs_nn
    linarith

/-! ### 3. Positive Semidefinite Discrepancy Certificate -/

private lemma sign_dotProduct_discrepancyMatrix_mulVec_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ({-1, 1} : Finset ℝ)) :
    (fun v ↦ (σ v : ℝ)) ⬝ᵥ (discrepancyMatrix G *ᵥ fun v ↦ (σ v : ℝ)) ≤
      8 * G.positiveDiscrepancy := by
  let M : Matrix V V ℝ := discrepancyMatrix G
  let U : Finset V := Finset.univ.filter fun v ↦ (σ v : ℝ) = 1
  let x : V → ℝ := indVec U
  let z : V → ℝ := indVec Uᶜ
  have hsum_xz : x + z = (1 : V → ℝ) := by
    ext v
    by_cases hv : v ∈ U <;> simp [x, z, indVec, hv]
  have hdiff_xz : x - z = fun v ↦ (σ v : ℝ) := by
    ext v
    rcases Finset.mem_insert.mp (σ v).2 with hm1 | h1
    · have hp1 : (σ v : ℝ) = -1 := hm1
      have hvU : v ∉ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hp1]
        norm_num
      simp [x, z, indVec, hvU, hp1]
    · have hp1 : (σ v : ℝ) = 1 := Finset.mem_singleton.mp h1
      have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp1⟩
      simp [x, z, indVec, hvU, hp1]
  have hsymm : M.IsSymm := isSymm_discrepancyMatrix G
  have hcross : z ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ z) := by
    calc z ⬝ᵥ (M *ᵥ x)
        = (z ᵥ* M) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
      _ = (Mᵀ *ᵥ z) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ z) ⬝ᵥ x := by rw [hsymm.eq]
      _ = x ⬝ᵥ (M *ᵥ z) := dotProduct_comm _ _
  have hzero : x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ z)) + z ⬝ᵥ (M *ᵥ z) = 0 := by
    have h1 := ones_dotProduct_discrepancyMatrix_mulVec_ones G
    rw [← hsum_xz, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hcross] at h1
    linarith
  have hquad : (fun v ↦ (σ v : ℝ)) ⬝ᵥ (M *ᵥ fun v ↦ (σ v : ℝ)) =
      2 * (x ⬝ᵥ (M *ᵥ x)) + 2 * (z ⬝ᵥ (M *ᵥ z)) := by
    rw [← hdiff_xz, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross]
    linarith
  have hx_disc : x ⬝ᵥ (M *ᵥ x) = 2 * G.setDiscrepancy U :=
    finsetInd_dotProduct_discrepancyMatrix_mulVec_finsetInd G U
  have hz_disc : z ⬝ᵥ (M *ᵥ z) = 2 * G.setDiscrepancy Uᶜ :=
    finsetInd_dotProduct_discrepancyMatrix_mulVec_finsetInd G Uᶜ
  rw [hquad, hx_disc, hz_disc]
  have hU_le := G.setDiscrepancy_le_positiveDiscrepancy U
  have hUc_le := G.setDiscrepancy_le_positiveDiscrepancy Uᶜ
  linarith

/-- Variational positive semidefinite certificate for the discrepancy matrix: there exist a
nonnegative diagonal `y : V → ℝ` and `R ≽ 0` such that `diag(y) - M(G) + R ≽ 0`,
`R v v ≤ 2` for all `v`, and `∑ v, y v + (1 / 4) ‖R‖_F^2 ≤ 4 π G.positiveDiscrepancy`
(generalizing the paper's standing `n ≥ 2` assumption). -/
theorem exists_diag_posSemidef_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (y : V → ℝ) (R : Matrix V V ℝ),
      (∀ v : V, 0 ≤ y v) ∧
      R.PosSemidef ∧
      (Matrix.diagonal y - discrepancyMatrix G + R).PosSemidef ∧
      (∀ v : V, R v v ≤ 2) ∧
      (∑ v : V, y v) + (1 / 4 : ℝ) * PaperLib.Matrix.frobNorm R ^ 2 ≤
        4 * Real.pi * G.positiveDiscrepancy := by
  let M : Matrix V V ℝ := discrepancyMatrix G
  have hM : M.IsSymm := isSymm_discrepancyMatrix G
  let Φ : (V → ℝ) → ℝ := fun y ↦ (∑ v : V, y v) + posPartEnergy (M - Matrix.diagonal y)
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous fun y : V → ℝ ↦ ∑ v : V, y v := by fun_prop
    exact h1.add (continuous_posPartEnergy_sub_diagonal hM)
  let B : ℝ := Φ 0
  have hB_nn : 0 ≤ B := by
    dsimp [B, Φ]
    simp only [Finset.sum_const_zero, zero_add]
    exact posPartEnergy_nonneg _
  let S : Set (V → ℝ) := Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) B
  have hS_ne : S.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, hB_nn⟩⟩
  have hS_cpt : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hΦ_cont.continuousOn
  have hy₀_nn : ∀ v : V, 0 ≤ y₀ v := fun v ↦ (hy₀_mem v (Set.mem_univ v)).1
  have hy₀_global : ∀ y : V → ℝ, (∀ v : V, 0 ≤ y v) → Φ y₀ ≤ Φ y := by
    intro y hy
    by_cases hyB : ∀ v : V, y v ≤ B
    · exact hy₀_min fun v _ ↦ ⟨hy v, hyB v⟩
    · push Not at hyB
      obtain ⟨v₀, hv₀⟩ := hyB
      have hy₀_le_B : Φ y₀ ≤ B := hy₀_min (fun _ _ ↦ ⟨le_rfl, hB_nn⟩)
      have hv₀_le_sum : y v₀ ≤ ∑ v : V, y v :=
        Finset.single_le_sum (fun v _ ↦ hy v) (Finset.mem_univ v₀)
      have hB_lt_Φ : B < Φ y := by
        have hpos := posPartEnergy_nonneg (M - Matrix.diagonal y)
        dsimp [Φ]
        linarith
      exact hy₀_le_B.trans hB_lt_Φ.le
  let Y : Matrix V V ℝ := Matrix.diagonal y₀
  have hMY : (M - Y).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (hM.sub (Matrix.isSymm_diagonal y₀))
  let R : Matrix V V ℝ := hMY.posPart
  have hR_psd : R.PosSemidef := hMY.posPart_posSemidef
  have hgap_psd : (Y - M + R).PosSemidef := by
    have hsub := hMY.posPart_sub_negPart
    have heq : Y - M + R = hMY.negPart := by
      ext i j
      have hij := congrArg (fun X : Matrix V V ℝ ↦ X i j) hsub
      simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
      change Y i j - M i j + R i j = hMY.negPart i j
      dsimp [R] at hij ⊢
      linarith
    rw [heq]
    exact hMY.negPart_posSemidef
  have hcoord : ∀ v : V, R v v ≤ 2 ∧ y₀ v * (2 - R v v) = 0 := by
    intro v
    let ψ : ℝ → ℝ := fun s ↦ Φ (Function.update y₀ v s)
    have hsum_upd : ∀ s : ℝ,
        ∑ w : V, Function.update y₀ v s w = s + ∑ w ∈ Finset.univ.erase v, y₀ w := by
      intro s
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase hw) _ _
    have hderiv_sum : HasDerivAt (fun s : ℝ ↦ ∑ w : V, Function.update y₀ v s w) 1 (y₀ v) := by
      have hfn : (fun s : ℝ ↦ ∑ w : V, Function.update y₀ v s w) =
          fun s : ℝ ↦ s + ∑ w ∈ Finset.univ.erase v, y₀ w := funext hsum_upd
      rw [hfn]
      exact (hasDerivAt_id (y₀ v)).add_const _
    have hMY_upd : (M - Matrix.diagonal y₀).IsHermitian := hMY
    have hderiv_energy :
        HasDerivAt
          (fun s : ℝ ↦ posPartEnergy (M - Matrix.diagonal (Function.update y₀ v s)))
          (-(1 / 2 : ℝ) * R v v) (y₀ v) :=
      hasDerivAt_posPartEnergy_sub_diagonal_update hM y₀ v hMY_upd
    have hderiv_ψ : HasDerivAt ψ (1 - (1 / 2 : ℝ) * R v v) (y₀ v) :=
      (hderiv_sum.add hderiv_energy).congr_deriv (by ring)
    have hψ_min : IsMinOn ψ (Set.Ici (0 : ℝ)) (y₀ v) := by
      intro s hs
      dsimp [ψ]
      rw [Function.update_eq_self]
      refine hy₀_global _ fun w ↦ ?_
      by_cases hw : w = v
      · subst hw
        simpa using hs
      · simp [hw, hy₀_nn w]
    rcases eq_or_lt_of_le (hy₀_nn v) with hv0 | hvpos
    · have hderiv0 : HasDerivAt ψ (1 - (1 / 2 : ℝ) * R v v) 0 := by
        simpa [← hv0] using hderiv_ψ
      have hslope_nn : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) ≤ t⁻¹ • (ψ (0 + t) - ψ 0) := by
        refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
        have hpos_t : 0 < t := ht
        have hmem : 0 + t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
        have hle_ψ : ψ (y₀ v) ≤ ψ (0 + t) := hψ_min hmem
        rw [← hv0] at hle_ψ
        rw [smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hpos_t.le) (sub_nonneg.mpr hle_ψ)
      have hnn : 0 ≤ 1 - (1 / 2 : ℝ) * R v v :=
        ge_of_tendsto hderiv0.tendsto_slope_zero_right hslope_nn
      have hle : R v v ≤ 2 := by linarith
      exact ⟨hle, by rw [← hv0, zero_mul]⟩
    · have hloc : IsLocalMin ψ (y₀ v) :=
        Filter.eventually_of_mem (Ici_mem_nhds hvpos) hψ_min
      have hzero : 1 - (1 / 2 : ℝ) * R v v = 0 := hloc.hasDerivAt_eq_zero hderiv_ψ
      have heq : R v v = 2 := by linarith
      exact ⟨heq.le, by rw [heq, sub_self, mul_zero]⟩
  have hR_diag : ∀ v : V, R v v ≤ 2 := fun v ↦ (hcoord v).1
  have hYR : Matrix.frobInner Y R = 2 * ∑ v : V, y₀ v := by
    rw [Matrix.frobInner_def]
    have hrow : ∀ u : V, ∑ v : V, Y u v * R u v = 2 * y₀ u := by
      intro u
      rw [Finset.sum_eq_single u]
      · simp only [Y, Matrix.diagonal_apply_eq]
        have hcomp := (hcoord u).2
        linarith
      · intro v _ hvu
        simp [Y, Matrix.diagonal_apply_ne _ hvu.symm]
      · simp
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hrow' : ∀ u : V, ∑ v : V, Y u v * R u v = 2 * y₀ u := hrow
    calc ∑ u : V, ∑ v : V, Y u v * R u v
        = ∑ u : V, 2 * y₀ u := Finset.sum_congr rfl fun u _ ↦ hrow' u
      _ = 2 * ∑ u : V, y₀ u := (Finset.mul_sum _ _ _).symm
  have hMR : Matrix.frobInner M R = 2 * ∑ v : V, y₀ v + PaperLib.Matrix.frobNorm R ^ 2 := by
    have hMY_inner : Matrix.frobInner (M - Y) R = PaperLib.Matrix.frobNorm R ^ 2 :=
      frobInner_posPart_self hMY
    rw [Matrix.frobInner_sub_left] at hMY_inner
    linarith
  have hround := frobInner_sub_frobNorm_sq_le_of_rounding (discrepancyMatrix_diag G)
    (abs_discrepancyMatrix_apply_le_one G)
    (hR_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (fun v ↦ by
      change (1 / 2 : ℝ) * R v v ≤ 1
      linarith [hR_diag v])
  have hlhs_round :
      Matrix.frobInner M ((1 / 2 : ℝ) • R) - PaperLib.Matrix.frobNorm ((1 / 2 : ℝ) • R) ^ 2 =
        (∑ v : V, y₀ v) + (1 / 4 : ℝ) * PaperLib.Matrix.frobNorm R ^ 2 := by
    rw [Matrix.frobInner_smul_right, PaperLib.Matrix.frobNorm_smul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hMR]
    ring
  let _ : Nonempty (V → ({-1, 1} : Finset ℝ)) := ⟨fun _ ↦ ⟨1, by simp⟩⟩
  have hsup_le :
      (⨆ σ : V → ({-1, 1} : Finset ℝ),
          (fun i ↦ (σ i : ℝ)) ⬝ᵥ (M *ᵥ fun i ↦ (σ i : ℝ))) ≤
        8 * G.positiveDiscrepancy :=
    ciSup_le fun σ ↦ sign_dotProduct_discrepancyMatrix_mulVec_le G σ
  have hrhs_round :
      (Real.pi / 2) *
          ⨆ σ : V → ({-1, 1} : Finset ℝ),
            (fun i ↦ (σ i : ℝ)) ⬝ᵥ (M *ᵥ fun i ↦ (σ i : ℝ)) ≤
        4 * Real.pi * G.positiveDiscrepancy := by
    calc (Real.pi / 2) *
          ⨆ σ : V → ({-1, 1} : Finset ℝ),
            (fun i ↦ (σ i : ℝ)) ⬝ᵥ (M *ᵥ fun i ↦ (σ i : ℝ))
        ≤ (Real.pi / 2) * (8 * G.positiveDiscrepancy) :=
          mul_le_mul_of_nonneg_left hsup_le (by positivity)
      _ = 4 * Real.pi * G.positiveDiscrepancy := by ring
  refine ⟨y₀, R, hy₀_nn, hR_psd, hgap_psd, hR_diag, ?_⟩
  linarith

end Papers.arxiv_2610_02681
