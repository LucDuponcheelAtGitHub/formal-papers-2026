module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Duong Khanh Ly, "Minimizing
   cumulative infections in SIS epidemic models over networks via an edge deletion algorithm",
   arXiv:2606.30142 (v1), https://arxiv.org/abs/2606.30142. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.Constrained
public import Papers.arxiv_2606_30142.UpperBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supermodularity and the Greedy Edge Deletion Algorithm for D-SIS Networks

Formalizes **Proposition 1** and **Algorithm 1** of
Hoang Phi Dung and Duong Khanh Ly, *"Minimizing cumulative infections in SIS epidemic models over
networks via an edge deletion algorithm"* (`arXiv:2606.30142v2`):

1. **Proposition 1 (`\label{supermodularity}`, Section 3 & Appendix)**:
   - Entrywise antitonicity and supermodularity of the resolvent
     $(\mathbf{I} - \mathbf{M}_{-P})^{-1}$ (`deletedResolvent_anti`,
     `deletedResolvent_sub_insert_ge`) and of the matrix product
     $(h \mathbf{B}_{-P})(\mathbf{I} - \mathbf{M}_{-P})^{-1}$ (`deletedProduct_anti`,
     `deletedProduct_sub_insert_ge`).
   - Antitonicity (`sigmaHat_antitone`), diminishing marginal reductions
     (`sigmaHat_sub_insert_ge`), and lattice supermodularity (`sigmaHat_supermodular`,
     `isSubmodular_neg_sigmaHat`, `isPolymatroidFn_sigmaHatReduction`) of $\hat{\sigma}(P)$.
2. **Algorithm 1 (`\label{GA}`, Section 3)**:
   - Greedy Edge Deletion Algorithm (`greedyEdgeDeletionStep`, `greedyEdgeDeletionSeq`,
     `greedyEdgeDeletion`, `IsGreedyEdgeDeletionRun`), exact match with the $k$-step loop when
     $k \le |Q|$ (`greedyEdgeDeletion_eq_seq_k`), output inclusion and cardinality
     (`greedyEdgeDeletion_subset`, `card_greedyEdgeDeletion`), and the
     $(1 - (1 - 1/k)^k) \ge 1 - e^{-1}$ approximation guarantees
     (`IsGreedyEdgeDeletionRun.approx`, `greedyEdgeDeletion_approx`).

## Main declarations

* `Papers.arxiv_2606_30142.deletedResolvent`, `Papers.arxiv_2606_30142.deletedResolvent_anti`,
  `Papers.arxiv_2606_30142.deletedResolvent_sub_insert_ge`,
  `Papers.arxiv_2606_30142.deletedProduct`, `Papers.arxiv_2606_30142.deletedProduct_anti`,
  `Papers.arxiv_2606_30142.deletedProduct_sub_insert_ge`
* `Papers.arxiv_2606_30142.sigmaHat_antitone`, `Papers.arxiv_2606_30142.sigmaHat_sub_insert_ge`,
  `Papers.arxiv_2606_30142.isSubmodular_neg_sigmaHat`,
  `Papers.arxiv_2606_30142.sigmaHat_supermodular`,
  `Papers.arxiv_2606_30142.sigmaHatReduction`,
  `Papers.arxiv_2606_30142.isPolymatroidFn_sigmaHatReduction`
* `Papers.arxiv_2606_30142.greedyEdgeDeletion`,
  `Papers.arxiv_2606_30142.IsGreedyEdgeDeletionRun`,
  `Papers.arxiv_2606_30142.greedyEdgeDeletion_eq_seq_k`,
  `Papers.arxiv_2606_30142.IsGreedyEdgeDeletionRun.approx`,
  `Papers.arxiv_2606_30142.greedyEdgeDeletion_approx`

## Source correspondence

* `ICMEET2026_Eng.tex`, Section 3 and Appendix:
  - Proposition 1 (`\label{supermodularity}`, lines 191–193; Appendix lines 348–370).
  - Algorithm 1 (`\label{GA}`, lines 205–221).
-/

public section

namespace Papers.arxiv_2606_30142

open scoped Matrix BigOperators

/-! ### 1. Proposition 1 -/

section Supermodularity

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem inv_sub_inv_eq {A B : Matrix V V ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  calc
    A⁻¹ - B⁻¹ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
      rw [Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB),
        Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
        Matrix.mul_one, Matrix.one_mul]
    _ = A⁻¹ * (B - A) * B⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]

omit [DecidableEq V] in
private theorem mul_le_mul_matrix_of_nonneg {A₁ A₂ B₁ B₂ : Matrix V V ℝ}
    (hA₂ : ∀ i j, 0 ≤ A₂ i j) (hB₂ : ∀ i j, 0 ≤ B₂ i j)
    (hA : ∀ i j, A₂ i j ≤ A₁ i j) (hB : ∀ i j, B₂ i j ≤ B₁ i j) (i j : V) :
    (A₂ * B₂) i j ≤ (A₁ * B₁) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun r _ ↦
    mul_le_mul (hA i r) (hB r j) (hB₂ r j) ((hA₂ i r).trans (hA i r))

/-- Resolvent matrix $R(P) := (\mathbf{I} - \mathbf{M}_{-P})^{-1}$ of the edge-deleted transition
matrix. -/
noncomputable def deletedResolvent (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) : Matrix V V ℝ :=
  (1 - deletedTransitionMatrix h D B P)⁻¹

/-- Definitional expansion of `deletedResolvent`. -/
theorem deletedResolvent_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) :
    deletedResolvent h D B P = (1 - deletedTransitionMatrix h D B P)⁻¹ := by rfl

/-- Entrywise nonnegativity of $(\mathbf{I} - \mathbf{M}_{-P})^{-1}$ when
$\rho(\mathbf{M}_{-P}) < 1$. -/
theorem deletedResolvent_nonneg {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) (i j : V) :
    0 ≤ deletedResolvent h D B P i j := by
  rw [deletedResolvent_def]
  exact Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
    (deletedTransitionMatrix_nonneg hassp P) hρ i j

/-- Resolvent difference identity:
$$(\mathbf{I} - \mathbf{M}_{-P_1})^{-1} - (\mathbf{I} - \mathbf{M}_{-P_2})^{-1}
  = (\mathbf{I} - \mathbf{M}_{-P_1})^{-1} (\mathbf{M}_{-P_1} - \mathbf{M}_{-P_2})
    (\mathbf{I} - \mathbf{M}_{-P_2})^{-1}.$$ -/
theorem deletedResolvent_sub_eq {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    {P₁ P₂ : Finset (Sym2 V)}
    (hρ₁ : Matrix.perronRoot (deletedTransitionMatrix h D B P₁) < 1)
    (hρ₂ : Matrix.perronRoot (deletedTransitionMatrix h D B P₂) < 1) :
    deletedResolvent h D B P₁ - deletedResolvent h D B P₂ =
      deletedResolvent h D B P₁ *
        (deletedTransitionMatrix h D B P₁ - deletedTransitionMatrix h D B P₂) *
        deletedResolvent h D B P₂ := by
  rw [deletedResolvent_def, deletedResolvent_def,
    inv_sub_inv_eq (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ₁)
      (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ₂)]
  have hsub : (1 - deletedTransitionMatrix h D B P₂) -
      (1 - deletedTransitionMatrix h D B P₁) =
      deletedTransitionMatrix h D B P₁ - deletedTransitionMatrix h D B P₂ := by
    ext i j; simp [Matrix.sub_apply]
  rw [hsub]

/-- **Entrywise antitonicity of the resolvent $(\mathbf{I} - \mathbf{M}_{-P})^{-1}$**: for
$P_1 \subseteq P_2$ with $\rho(\mathbf{M}_{-P_1}) < 1$,
$$0 \le (\mathbf{I} - \mathbf{M}_{-P_2})^{-1} \le (\mathbf{I} - \mathbf{M}_{-P_1})^{-1}.$$ -/
theorem deletedResolvent_anti {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) {P₁ P₂ : Finset (Sym2 V)} (hP : P₁ ⊆ P₂)
    (hρ₁ : Matrix.perronRoot (deletedTransitionMatrix h D B P₁) < 1) (i j : V) :
    deletedResolvent h D B P₂ i j ≤ deletedResolvent h D B P₁ i j := by
  have hρ₂ : Matrix.perronRoot (deletedTransitionMatrix h D B P₂) < 1 :=
    (perronRoot_deletedTransitionMatrix_anti hassp hP).trans_lt hρ₁
  rw [← sub_nonneg, ← Matrix.sub_apply, deletedResolvent_sub_eq hρ₁ hρ₂]
  simp only [Matrix.mul_apply]
  refine Finset.sum_nonneg fun r _ ↦ mul_nonneg (Finset.sum_nonneg fun s _ ↦
    mul_nonneg (deletedResolvent_nonneg hassp P₁ hρ₁ i s) ?_)
    (deletedResolvent_nonneg hassp P₂ hρ₂ r j)
  rw [Matrix.sub_apply, sub_nonneg]
  exact deletedTransitionMatrix_anti hassp hP s r

/-- For any $e \notin P$ with $\rho(\mathbf{M}_{-P}) < 1$,
$$(\mathbf{I} - \mathbf{M}_{-P})^{-1} - (\mathbf{I} - \mathbf{M}_{-(P \cup \{e\})})^{-1}
  = (\mathbf{I} - \mathbf{M}_{-P})^{-1} (h \cdot \mathrm{singleEdgeB}(B, e))
    (\mathbf{I} - \mathbf{M}_{-(P \cup \{e\})})^{-1}.$$ -/
theorem deletedResolvent_sub_insert_eq {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) {P : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∉ P)
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) :
    deletedResolvent h D B P - deletedResolvent h D B (insert e P) =
      deletedResolvent h D B P * (h • singleEdgeB B e) *
        deletedResolvent h D B (insert e P) := by
  have hρ_ins : Matrix.perronRoot (deletedTransitionMatrix h D B (insert e P)) < 1 :=
    (perronRoot_deletedTransitionMatrix_anti hassp (Finset.subset_insert e P)).trans_lt hρ
  rw [deletedResolvent_sub_eq hρ hρ_ins, deletedTransitionMatrix_sub_insert h D B he]

/-- **Entrywise supermodularity of the resolvent $(\mathbf{I} - \mathbf{M}_{-P})^{-1}$**
(Appendix lines 350 and 366): for $P_1 \subseteq P_2$ and $e \notin P_2$ with
$\rho(\mathbf{M}_{-P_1}) < 1$,
$$(\mathbf{I} - \mathbf{M}_{-P_1})^{-1} - (\mathbf{I} - \mathbf{M}_{-(P_1 \cup \{e\})})^{-1}
  \ge (\mathbf{I} - \mathbf{M}_{-P_2})^{-1} - (\mathbf{I} - \mathbf{M}_{-(P_2 \cup \{e\})})^{-1}
  \ge 0.$$ -/
theorem deletedResolvent_sub_insert_ge {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) {P₁ P₂ : Finset (Sym2 V)}
    (hP : P₁ ⊆ P₂) {e : Sym2 V} (he : e ∉ P₂)
    (hρ₁ : Matrix.perronRoot (deletedTransitionMatrix h D B P₁) < 1) (i j : V) :
    0 ≤ (deletedResolvent h D B P₂ - deletedResolvent h D B (insert e P₂)) i j ∧
      (deletedResolvent h D B P₂ - deletedResolvent h D B (insert e P₂)) i j ≤
        (deletedResolvent h D B P₁ - deletedResolvent h D B (insert e P₁)) i j := by
  have he₁ : e ∉ P₁ := fun hmem ↦ he (hP hmem)
  have hρ₂ : Matrix.perronRoot (deletedTransitionMatrix h D B P₂) < 1 :=
    (perronRoot_deletedTransitionMatrix_anti hassp hP).trans_lt hρ₁
  have hρ₁_ins : Matrix.perronRoot (deletedTransitionMatrix h D B (insert e P₁)) < 1 :=
    (perronRoot_deletedTransitionMatrix_anti hassp (Finset.subset_insert e P₁)).trans_lt hρ₁
  have hρ₂_ins : Matrix.perronRoot (deletedTransitionMatrix h D B (insert e P₂)) < 1 :=
    (perronRoot_deletedTransitionMatrix_anti hassp (Finset.subset_insert e P₂)).trans_lt hρ₂
  refine ⟨sub_nonneg.mpr (deletedResolvent_anti hassp (Finset.subset_insert e P₂) hρ₂ i j), ?_⟩
  rw [deletedResolvent_sub_insert_eq hassp he₁ hρ₁,
    deletedResolvent_sub_insert_eq hassp he hρ₂]
  have hΔ_nn : ∀ a b, 0 ≤ (h • singleEdgeB B e) a b := fun a b ↦ by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hassp.h_pos.le (singleEdgeB_nonneg hassp.B_nonneg e a b)
  have hR₂Δ_nn : ∀ a b, 0 ≤ (deletedResolvent h D B P₂ * (h • singleEdgeB B e)) a b :=
    fun a b ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun r _ ↦
        mul_nonneg (deletedResolvent_nonneg hassp P₂ hρ₂ a r) (hΔ_nn r b)
  have hRΔ_le : ∀ a b,
      (deletedResolvent h D B P₂ * (h • singleEdgeB B e)) a b ≤
        (deletedResolvent h D B P₁ * (h • singleEdgeB B e)) a b :=
    fun a b ↦ mul_le_mul_matrix_of_nonneg (deletedResolvent_nonneg hassp P₂ hρ₂) hΔ_nn
      (deletedResolvent_anti hassp hP hρ₁) (fun _ _ ↦ le_rfl) a b
  exact mul_le_mul_matrix_of_nonneg hR₂Δ_nn (deletedResolvent_nonneg hassp (insert e P₂) hρ₂_ins)
    hRΔ_le (deletedResolvent_anti hassp (Finset.insert_subset_insert e hP) hρ₁_ins) i j

/-- Matrix product $F(P) := (\mathbf{M}_{-P} + h \mathbf{D} - \mathbf{I})
(\mathbf{I} - \mathbf{M}_{-P})^{-1} = (h \mathbf{B}_{-P})(\mathbf{I} - \mathbf{M}_{-P})^{-1}$
(Appendix line 369). -/
noncomputable def deletedProduct (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) : Matrix V V ℝ :=
  (h • deleteEdgesB B P) * deletedResolvent h D B P

/-- Definitional expansion of `deletedProduct`. -/
theorem deletedProduct_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) :
    deletedProduct h D B P = (h • deleteEdgesB B P) * deletedResolvent h D B P := by rfl

/-- Entrywise nonnegativity of `deletedProduct`. -/
theorem deletedProduct_nonneg {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) (i j : V) :
    0 ≤ deletedProduct h D B P i j := by
  rw [deletedProduct_def, Matrix.mul_apply]
  refine Finset.sum_nonneg fun r _ ↦ mul_nonneg ?_ (deletedResolvent_nonneg hassp P hρ r j)
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg hassp.h_pos.le (deleteEdgesB_nonneg hassp.B_nonneg P i r)

/-- Entrywise antitonicity of `deletedProduct` (Appendix line 369): for $P_1 \subseteq P_2$,
$F(P_2) \le F(P_1)$ entrywise. -/
theorem deletedProduct_anti {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) {P₁ P₂ : Finset (Sym2 V)} (hP : P₁ ⊆ P₂)
    (hρ₁ : Matrix.perronRoot (deletedTransitionMatrix h D B P₁) < 1) (i j : V) :
    deletedProduct h D B P₂ i j ≤ deletedProduct h D B P₁ i j := by
  have hρ₂ : Matrix.perronRoot (deletedTransitionMatrix h D B P₂) < 1 :=
    (perronRoot_deletedTransitionMatrix_anti hassp hP).trans_lt hρ₁
  rw [deletedProduct_def, deletedProduct_def]
  refine mul_le_mul_matrix_of_nonneg
    (fun a b ↦ by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hassp.h_pos.le (deleteEdgesB_nonneg hassp.B_nonneg P₂ a b))
    (deletedResolvent_nonneg hassp P₂ hρ₂)
    (fun a b ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (deleteEdgesB_anti hassp.B_nonneg hP a b) hassp.h_pos.le)
    (deletedResolvent_anti hassp hP hρ₁) i j

/-- **Entrywise supermodularity of `deletedProduct`** (Appendix line 369): for
$P_1 \subseteq P_2$ and $e \notin P_2$ with $\rho(\mathbf{M}_{-P_1}) < 1$,
$$F(P_1) - F(P_1 \cup \{e\}) \ge F(P_2) - F(P_2 \cup \{e\}) \ge 0.$$ -/
theorem deletedProduct_sub_insert_ge {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) {P₁ P₂ : Finset (Sym2 V)}
    (hP : P₁ ⊆ P₂) {e : Sym2 V} (he : e ∉ P₂)
    (hρ₁ : Matrix.perronRoot (deletedTransitionMatrix h D B P₁) < 1) (i j : V) :
    0 ≤ (deletedProduct h D B P₂ - deletedProduct h D B (insert e P₂)) i j ∧
      (deletedProduct h D B P₂ - deletedProduct h D B (insert e P₂)) i j ≤
        (deletedProduct h D B P₁ - deletedProduct h D B (insert e P₁)) i j := by
  have he₁ : e ∉ P₁ := fun hmem ↦ he (hP hmem)
  have hρ₂ : Matrix.perronRoot (deletedTransitionMatrix h D B P₂) < 1 :=
    (perronRoot_deletedTransitionMatrix_anti hassp hP).trans_lt hρ₁
  refine ⟨sub_nonneg.mpr (deletedProduct_anti hassp (Finset.subset_insert e P₂) hρ₂ i j), ?_⟩
  have hdecomp (P : Finset (Sym2 V)) (heP : e ∉ P) :
      deletedProduct h D B P - deletedProduct h D B (insert e P) =
        (h • singleEdgeB B e) * deletedResolvent h D B P +
          (h • deleteEdgesB B (insert e P)) *
            (deletedResolvent h D B P - deletedResolvent h D B (insert e P)) := by
    calc
      deletedProduct h D B P - deletedProduct h D B (insert e P) =
          (h • (deleteEdgesB B P - deleteEdgesB B (insert e P))) * deletedResolvent h D B P +
            (h • deleteEdgesB B (insert e P)) *
              (deletedResolvent h D B P - deletedResolvent h D B (insert e P)) := by
        ext a b
        simp only [deletedProduct_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = (h • singleEdgeB B e) * deletedResolvent h D B P +
            (h • deleteEdgesB B (insert e P)) *
              (deletedResolvent h D B P - deletedResolvent h D B (insert e P)) := by
        rw [deleteEdgesB_sub_insert heP]
  rw [hdecomp P₁ he₁, hdecomp P₂ he, Matrix.add_apply, Matrix.add_apply]
  have hΔ_nn : ∀ a b, 0 ≤ (h • singleEdgeB B e) a b := fun a b ↦ by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hassp.h_pos.le (singleEdgeB_nonneg hassp.B_nonneg e a b)
  have hterm1 : ((h • singleEdgeB B e) * deletedResolvent h D B P₂) i j ≤
      ((h • singleEdgeB B e) * deletedResolvent h D B P₁) i j :=
    mul_le_mul_matrix_of_nonneg hΔ_nn (deletedResolvent_nonneg hassp P₂ hρ₂)
      (fun _ _ ↦ le_rfl) (deletedResolvent_anti hassp hP hρ₁) i j
  have hterm2 : ((h • deleteEdgesB B (insert e P₂)) *
        (deletedResolvent h D B P₂ - deletedResolvent h D B (insert e P₂))) i j ≤
      ((h • deleteEdgesB B (insert e P₁)) *
        (deletedResolvent h D B P₁ - deletedResolvent h D B (insert e P₁))) i j :=
    mul_le_mul_matrix_of_nonneg
      (fun a b ↦ by
        rw [Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg hassp.h_pos.le (deleteEdgesB_nonneg hassp.B_nonneg (insert e P₂) a b))
      (fun a b ↦ (deletedResolvent_sub_insert_ge hassp hP he hρ₁ a b).1)
      (fun a b ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (deleteEdgesB_anti hassp.B_nonneg (Finset.insert_subset_insert e hP) a b)
          hassp.h_pos.le)
      (fun a b ↦ (deletedResolvent_sub_insert_ge hassp hP he hρ₁ a b).2) i j
  exact add_le_add hterm1 hterm2

/-- **Proposition 1, Part 1 (`\label{supermodularity}`, Section 3, lines 191–193)**:
Under `IsAdmissibleDSIS` (Assumptions 1–2) and $\rho(\mathbf{M}) < 1$, for any initial state
$\mathbf{x}(0) \ge 0$, the surrogate objective $\hat{\sigma}(P)$ is non-increasing (`Antitone`)
with respect to the removed edge set $P$. -/
theorem sigmaHat_antitone {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) :
    Antitone (sigmaHat h D B x₀) := by
  intro P₁ P₂ hP
  have hρ₁ := perronRoot_deletedTransitionMatrix_lt_one hassp hρ P₁
  rw [sigmaHat_eq_sum_mulVec, sigmaHat_eq_sum_mulVec]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hx₀ j)
  simpa only [deletedProduct_def, deletedResolvent_def] using deletedProduct_anti hassp hP hρ₁ i j

/-- **Proposition 1, Part 2 (`\label{supermodularity}`, Appendix lines 348–370)**:
Under `IsAdmissibleDSIS` (Assumptions 1–2) and $\rho(\mathbf{M}_{-P_1}) < 1$, for any
$\mathbf{x}(0) \ge 0$, $P_1 \subseteq P_2$, and $e \notin P_2$, $\hat{\sigma}$ exhibits
diminishing marginal reductions:
$$\hat{\sigma}(P_1) - \hat{\sigma}(P_1 \cup \{e\})
  \ge \hat{\sigma}(P_2) - \hat{\sigma}(P_2 \cup \{e\}) \ge 0.$$ -/
theorem sigmaHat_sub_insert_ge {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) {x₀ : V → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) {P₁ P₂ : Finset (Sym2 V)} (hP : P₁ ⊆ P₂)
    {e : Sym2 V} (he : e ∉ P₂)
    (hρ₁ : Matrix.perronRoot (deletedTransitionMatrix h D B P₁) < 1) :
    0 ≤ sigmaHat h D B x₀ P₂ - sigmaHat h D B x₀ (insert e P₂) ∧
      sigmaHat h D B x₀ P₂ - sigmaHat h D B x₀ (insert e P₂) ≤
        sigmaHat h D B x₀ P₁ - sigmaHat h D B x₀ (insert e P₁) := by
  refine ⟨?_, ?_⟩
  · simp only [sigmaHat_eq_sum_mulVec, ← Finset.sum_sub_distrib, Matrix.mulVec, dotProduct,
      ← sub_mul]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg ?_ (hx₀ j)
    simpa only [Matrix.sub_apply, deletedProduct_def, deletedResolvent_def] using
      (deletedProduct_sub_insert_ge hassp hP he hρ₁ i j).1
  · simp only [sigmaHat_eq_sum_mulVec, ← Finset.sum_sub_distrib, Matrix.mulVec, dotProduct,
      ← sub_mul]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right ?_ (hx₀ j)
    simpa only [Matrix.sub_apply, deletedProduct_def, deletedResolvent_def] using
      (deletedProduct_sub_insert_ge hassp hP he hρ₁ i j).2

/-- The negated objective $-\hat{\sigma}$ is submodular (`TauCeti.IsSubmodular`). -/
theorem isSubmodular_neg_sigmaHat {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) :
    TauCeti.IsSubmodular (fun P : Finset (Sym2 V) ↦ -sigmaHat h D B x₀ P) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro P₁ P₂ hP e he
  simp only [marginalReturn_def]
  have hge := (sigmaHat_sub_insert_ge hassp hx₀ hP he
    (perronRoot_deletedTransitionMatrix_lt_one hassp hρ P₁)).2
  linarith

/-- **Proposition 1, Part 3 (`\label{supermodularity}`, Section 3, lines 191–193)**:
The function $\hat{\sigma}(P)$ is supermodular on the lattice of edge subsets:
$$\hat{\sigma}(P_1 \cup P_2) + \hat{\sigma}(P_1 \cap P_2) \ge
  \hat{\sigma}(P_1) + \hat{\sigma}(P_2).$$ -/
theorem sigmaHat_supermodular {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (P₁ P₂ : Finset (Sym2 V)) :
    sigmaHat h D B x₀ P₁ + sigmaHat h D B x₀ P₂ ≤
      sigmaHat h D B x₀ (P₁ ∪ P₂) + sigmaHat h D B x₀ (P₁ ∩ P₂) := by
  have hsub := (isSubmodular_neg_sigmaHat hassp hρ hx₀).apply P₁ P₂
  change -sigmaHat h D B x₀ (P₁ ∪ P₂) + -sigmaHat h D B x₀ (P₁ ∩ P₂) ≤
    -sigmaHat h D B x₀ P₁ + -sigmaHat h D B x₀ P₂ at hsub
  linarith

/-- Surrogate reduction objective $g(P) := \hat{\sigma}(\emptyset) - \hat{\sigma}(P)$ maximized by
the greedy choice
$e^* \in \arg\max_{e \in Q \setminus P} (\hat{\sigma}(P) - \hat{\sigma}(P \cup \{e\}))$
in Algorithm 1 (`\label{GA}`, line 216). -/
noncomputable def sigmaHatReduction (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) : ℝ :=
  sigmaHat h D B x₀ ∅ - sigmaHat h D B x₀ P

/-- Definitional expansion of `sigmaHatReduction`. -/
theorem sigmaHatReduction_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) :
    sigmaHatReduction h D B x₀ P = sigmaHat h D B x₀ ∅ - sigmaHat h D B x₀ P := by rfl

/-- At $P = \emptyset$, the reduction objective vanishes: $g(\emptyset) = 0$. -/
@[simp, grind =]
theorem sigmaHatReduction_empty (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ) :
    sigmaHatReduction h D B x₀ ∅ = 0 := by
  rw [sigmaHatReduction_def, sub_self]

/-- The marginal return of `sigmaHatReduction` at edge $e$ and set $P$ equals the marginal reduction
$\hat{\sigma}(P) - \hat{\sigma}(P \cup \{e\})$ computed on line 216 of Algorithm 1. -/
@[simp, grind =]
theorem marginalReturn_sigmaHatReduction (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (e : Sym2 V) (P : Finset (Sym2 V)) :
    marginalReturn (sigmaHatReduction h D B x₀) e P =
      sigmaHat h D B x₀ P - sigmaHat h D B x₀ (insert e P) := by
  simp only [marginalReturn_def, sigmaHatReduction_def]
  ring

/-- By Proposition 1, `sigmaHatReduction` is a polymatroid rank function (`IsPolymatroidFn`:
vanishes at $\emptyset$, monotone non-decreasing, and submodular). -/
theorem isPolymatroidFn_sigmaHatReduction {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) :
    IsPolymatroidFn (sigmaHatReduction h D B x₀) := by
  refine ⟨sigmaHatReduction_empty h D B x₀, fun P₁ P₂ hP ↦ ?_, ?_⟩
  · rw [sigmaHatReduction_def, sigmaHatReduction_def]
    exact sub_le_sub_left (sigmaHat_antitone hassp hρ hx₀ hP) _
  · rw [isSubmodular_iff_marginalReturn_antitone]
    intro P₁ P₂ hP e he
    rw [marginalReturn_sigmaHatReduction, marginalReturn_sigmaHatReduction]
    exact (sigmaHat_sub_insert_ge hassp hx₀ hP he
      (perronRoot_deletedTransitionMatrix_lt_one hassp hρ P₁)).2

end Supermodularity

/-! ### 2. Algorithm 1: Greedy Edge Deletion Algorithm -/

section GreedyAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasible family $\{P \subseteq Q \mid |P| \le k\}$ for the $k$-edge deletion problem on
candidate set $Q$. -/
def edgeDeletionFamily (Q : Finset (Sym2 V)) (k : ℕ) : Set (Finset (Sym2 V)) :=
  {P : Finset (Sym2 V) | P ⊆ Q ∧ P.card ≤ k}

omit [Fintype V] [DecidableEq V] in
/-- Definitional expansion of `edgeDeletionFamily`. -/
theorem edgeDeletionFamily_def (Q : Finset (Sym2 V)) (k : ℕ) :
    edgeDeletionFamily Q k = {P : Finset (Sym2 V) | P ⊆ Q ∧ P.card ≤ k} := by rfl

/-- **Algorithm 1 (`\label{GA}`, lines 214–218): One Greedy Edge Deletion Step**:
selects $e^* \in Q \setminus P$ maximizing $\hat{\sigma}(P) - \hat{\sigma}(P \cup \{e\})$ and
returns $P \cup \{e^*\}$ while $|P| < k$. -/
noncomputable def greedyEdgeDeletionStep (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) (P : Finset (Sym2 V)) : Finset (Sym2 V) :=
  greedyFamilyStep (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k) P

/-- Definitional expansion of `greedyEdgeDeletionStep`. -/
theorem greedyEdgeDeletionStep_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) (P : Finset (Sym2 V)) :
    greedyEdgeDeletionStep h D B x₀ Q k P =
      greedyFamilyStep (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k) P := by rfl

/-- **Algorithm 1 (`\label{GA}`, lines 212–219): Iterated Greedy Edge Deletion Sequence** starting
from $P_0 = \emptyset$. -/
noncomputable def greedyEdgeDeletionSeq (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) (i : ℕ) : Finset (Sym2 V) :=
  greedyFamilySeq (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k) i

/-- Definitional expansion of `greedyEdgeDeletionSeq`. -/
theorem greedyEdgeDeletionSeq_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) (i : ℕ) :
    greedyEdgeDeletionSeq h D B x₀ Q k i =
      greedyFamilySeq (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k) i := by rfl

/-- Base case of `greedyEdgeDeletionSeq`: step `0` is the empty edge set $\emptyset$. -/
@[simp, grind =]
theorem greedyEdgeDeletionSeq_zero (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) :
    greedyEdgeDeletionSeq h D B x₀ Q k 0 = ∅ := by
  rw [greedyEdgeDeletionSeq_def, greedyFamilySeq_zero]

/-- Inductive step of `greedyEdgeDeletionSeq`: step `i + 1` applies `greedyEdgeDeletionStep` to
step `i`. -/
@[simp, grind =]
theorem greedyEdgeDeletionSeq_succ (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) (i : ℕ) :
    greedyEdgeDeletionSeq h D B x₀ Q k (i + 1) =
      greedyEdgeDeletionStep h D B x₀ Q k (greedyEdgeDeletionSeq h D B x₀ Q k i) := by
  rw [greedyEdgeDeletionSeq_def, greedyFamilySeq_succ, ← greedyEdgeDeletionSeq_def,
    ← greedyEdgeDeletionStep_def]

/-- **Algorithm 1 (`\label{GA}`, lines 205–221): Greedy Edge Deletion Algorithm Output**:
returns the edge set $P \subseteq Q$ after $k$ greedy edge selections. -/
noncomputable def greedyEdgeDeletion (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) : Finset (Sym2 V) :=
  greedyFamilyOut (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k)

/-- Definitional expansion of `greedyEdgeDeletion`. -/
theorem greedyEdgeDeletion_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) :
    greedyEdgeDeletion h D B x₀ Q k =
      greedyFamilyOut (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k) := by rfl

/-- Relational specification for any-tie-breaking runs `(seq, out)` of Algorithm 1. -/
def IsGreedyEdgeDeletionRun (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) (seq : ℕ → Finset (Sym2 V))
    (out : Finset (Sym2 V)) : Prop :=
  IsGreedyFamilyRun (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k) seq out

/-- Definitional equivalence for `IsGreedyEdgeDeletionRun`. -/
theorem isGreedyEdgeDeletionRun_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) (seq : ℕ → Finset (Sym2 V))
    (out : Finset (Sym2 V)) :
    IsGreedyEdgeDeletionRun h D B x₀ Q k seq out ↔
      IsGreedyFamilyRun (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k) seq out := by
  rfl

/-- The functional trajectory `(greedyEdgeDeletionSeq, greedyEdgeDeletion)` is a valid run of
Algorithm 1. -/
theorem greedyEdgeDeletion_isGreedyEdgeDeletionRun (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (x₀ : V → ℝ) (Q : Finset (Sym2 V)) (k : ℕ) :
    IsGreedyEdgeDeletionRun h D B x₀ Q k
      (greedyEdgeDeletionSeq h D B x₀ Q k) (greedyEdgeDeletion h D B x₀ Q k) := by
  exact greedyFamilyOut_isGreedyFamilyRun (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k)

/-- Algorithm 1 outputs a subset $P \subseteq Q$. -/
theorem greedyEdgeDeletion_subset (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) :
    greedyEdgeDeletion h D B x₀ Q k ⊆ Q := by
  exact (greedyEdgeDeletion_isGreedyEdgeDeletionRun h D B x₀ Q k).subset

/-- Algorithm 1 selects exactly $\min(k, |Q|)$ edges (and hence exactly $k$ edges whenever
$k \le |Q|$, matching Problem 1). -/
theorem card_greedyEdgeDeletion (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) :
    (greedyEdgeDeletion h D B x₀ Q k).card = min k Q.card := by
  exact (greedyEdgeDeletion_isGreedyEdgeDeletionRun h D B x₀ Q k).card_eq_min

/-- When $k \le |Q|$, Algorithm 1 returns a set of exact cardinality $k$. -/
theorem card_greedyEdgeDeletion_of_le (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) {k : ℕ} (hk : k ≤ Q.card) :
    (greedyEdgeDeletion h D B x₀ Q k).card = k := by
  rw [card_greedyEdgeDeletion, min_eq_left hk]

/-- When $k \le |Q|$, `greedyEdgeDeletion` coincides with the $k$-th iterate
`greedyEdgeDeletionSeq ... k`, directly matching the `for i = 1 to k` loop of Algorithm 1
(`\label{GA}`, lines 213–220). -/
theorem greedyEdgeDeletion_eq_seq_k (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) {k : ℕ} (hk : k ≤ Q.card) :
    greedyEdgeDeletion h D B x₀ Q k = greedyEdgeDeletionSeq h D B x₀ Q k k := by
  have hcard_le : ∀ i ≤ k, (greedyEdgeDeletionSeq h D B x₀ Q k i).card = i := by
    intro i hi
    induction i with
    | zero => exact by simp [greedyEdgeDeletionSeq]
    | succ i ih =>
      have hi' : i < k := hi
      have hcard_i : (greedyEdgeDeletionSeq h D B x₀ Q k i).card = i := ih (Nat.le_of_lt hi')
      have hsub_i : greedyEdgeDeletionSeq h D B x₀ Q k i ⊆ Q :=
        greedyFamilySeq_subset _ _ _ i
      have hlt_Q : (greedyEdgeDeletionSeq h D B x₀ Q k i).card < Q.card := by omega
      have hne_sdiff : (Q \ greedyEdgeDeletionSeq h D B x₀ Q k i).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hQsub : Q ⊆ greedyEdgeDeletionSeq h D B x₀ Q k i :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hQsub
        omega
      obtain ⟨e, he⟩ := hne_sdiff
      rw [Finset.mem_sdiff] at he
      have hcand : (greedyCandidates Q (edgeDeletionFamily Q k)
          (greedyEdgeDeletionSeq h D B x₀ Q k i)).Nonempty := by
        refine ⟨e, mem_greedyCandidates_iff.mpr ⟨he.1, he.2, ?_⟩⟩
        refine ⟨Finset.insert_subset_iff.mpr ⟨he.1, hsub_i⟩, ?_⟩
        rw [Finset.card_insert_of_notMem he.2, hcard_i]
        exact hi
      have hstep : IsGreedyFamilyStep (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k)
          (greedyEdgeDeletionSeq h D B x₀ Q k i)
          (greedyEdgeDeletionSeq h D B x₀ Q k (i + 1)) := by
        simpa [greedyEdgeDeletionSeq, greedyFamilySeq_succ] using
          greedyFamilyStep_isGreedyFamilyStep (sigmaHatReduction h D B x₀) Q
            (edgeDeletionFamily Q k) (greedyEdgeDeletionSeq h D B x₀ Q k i)
      rw [hstep.card_eq_succ hcand, hcard_i]
  have hfreeze : ∀ m : ℕ,
      greedyEdgeDeletionSeq h D B x₀ Q k (k + m) = greedyEdgeDeletionSeq h D B x₀ Q k k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc]
      change greedyFamilyStep (sigmaHatReduction h D B x₀) Q (edgeDeletionFamily Q k)
        (greedyEdgeDeletionSeq h D B x₀ Q k (k + m)) = greedyEdgeDeletionSeq h D B x₀ Q k k
      rw [ih]
      refine greedyFamilyStep_of_candidates_empty _ _ _ ?_
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_greedyCandidates_iff] at he
      have hcard_ins : (insert e (greedyEdgeDeletionSeq h D B x₀ Q k k)).card ≤ k := he.2.2.2
      rw [Finset.card_insert_of_notMem he.2.1, hcard_le k le_rfl] at hcard_ins
      omega
  have hdiff : k + (Q.card - k) = Q.card := Nat.add_sub_of_le hk
  calc
    greedyEdgeDeletion h D B x₀ Q k = greedyEdgeDeletionSeq h D B x₀ Q k Q.card := rfl
    _ = greedyEdgeDeletionSeq h D B x₀ Q k (k + (Q.card - k)) := by rw [hdiff]
    _ = greedyEdgeDeletionSeq h D B x₀ Q k k := hfreeze (Q.card - k)

/-- **Polynomial-Time Greedy Approximation Guarantee for Algorithm 1 (`\label{GA}`, Section 3,
lines 181, 203–221)**: under `IsAdmissibleDSIS` (Assumptions 1–2) and $\rho(\mathbf{M}) < 1$, for
any initial state $\mathbf{x}(0) \ge 0$, budget $k \ge 1$, and any valid run `(seq, out)` of
Algorithm 1, `out` achieves at least $(1 - (1 - 1/k)^k) \ge 1 - e^{-1}$ of the reduction
$\hat{\sigma}(\emptyset) - \hat{\sigma}(P^*)$ of every candidate subset $P^* \subseteq Q$ with
$|P^*| \le k$. -/
theorem IsGreedyEdgeDeletionRun.approx {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) {Q : Finset (Sym2 V)} {k : ℕ} (hk : 1 ≤ k)
    {seq : ℕ → Finset (Sym2 V)} {out : Finset (Sym2 V)}
    (hrun : IsGreedyEdgeDeletionRun h D B x₀ Q k seq out)
    {Pstar : Finset (Sym2 V)} (hPstarQ : Pstar ⊆ Q) (hPstar_card : Pstar.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * (sigmaHat h D B x₀ ∅ - sigmaHat h D B x₀ Pstar) ≤
        sigmaHat h D B x₀ ∅ - sigmaHat h D B x₀ out ∧
      (1 - Real.exp (-1)) * (sigmaHat h D B x₀ ∅ - sigmaHat h D B x₀ Pstar) ≤
        sigmaHat h D B x₀ ∅ - sigmaHat h D B x₀ out := by
  have hpoly := isPolymatroidFn_sigmaHatReduction hassp hρ hx₀
  have hmono : IsMonotoneOver (sigmaHatReduction h D B x₀)
      {S : Finset (Sym2 V) | S ⊆ Q ∧ S.card ≤ 2 * k} :=
    hpoly.2.1.isMonotoneOver _
  have hsub : IsSubmodularOver (sigmaHatReduction h D B x₀)
      {S : Finset (Sym2 V) | S ⊆ Q ∧ S.card ≤ 2 * k} :=
    hpoly.2.2.isSubmodularOver _
  have happrox := hrun.approx_of_isSubmodularOver_of_nonneg hk
    (by simp [sigmaHatReduction_empty]) hmono hsub ⟨hPstarQ, hPstar_card⟩
  simpa only [sigmaHatReduction_def] using happrox

/-- Specialization of `IsGreedyEdgeDeletionRun.approx` to the canonical Algorithm 1 output
`greedyEdgeDeletion`. -/
theorem greedyEdgeDeletion_approx {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) {Q : Finset (Sym2 V)} {k : ℕ} (hk : 1 ≤ k)
    {Pstar : Finset (Sym2 V)} (hPstarQ : Pstar ⊆ Q) (hPstar_card : Pstar.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * (sigmaHat h D B x₀ ∅ - sigmaHat h D B x₀ Pstar) ≤
        sigmaHat h D B x₀ ∅ - sigmaHat h D B x₀ (greedyEdgeDeletion h D B x₀ Q k) ∧
      (1 - Real.exp (-1)) * (sigmaHat h D B x₀ ∅ - sigmaHat h D B x₀ Pstar) ≤
        sigmaHat h D B x₀ ∅ - sigmaHat h D B x₀ (greedyEdgeDeletion h D B x₀ Q k) :=
  (greedyEdgeDeletion_isGreedyEdgeDeletionRun h D B x₀ Q k).approx hassp hρ hx₀ hk
    hPstarQ hPstar_card

end GreedyAlgorithm

end Papers.arxiv_2606_30142
