module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.Defs
public import Papers.arxiv_2609_21523.AttentionMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Papers.arxiv_2609_21523.ApproxFrontier
import Papers.arxiv_2609_21523.ExactFrontier
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Long-Context Attention Memory Frontier Demonstration (Section 3.1)

Formalizes the continuation-block Kronecker attention frontier of Katende
(arXiv:2609.21523v2, Section 3.1):

- **Exact and threshold-stable frontier (`eq:attnfrontier`)**: For continuation-block tasks
  $\widetilde{T}_u = I_{d_v} \otimes (R_u A)$, every cell $C$ has
  $\mathrm{rank}(\widetilde{T}_C) = d_v g |C|$ with all nonzero singular values in $[1/2, 1]$,
  so $p^*(K) = d_v g \lceil m/K \rceil$, every row-selected Gram operator $R_C A^2 R_C^\top$ has
  all eigenvalues in $[1/4, 1]$, numerical rank matches exact rank for all $0 \le \tau < 1/2$,
  $p^*_{K,\varepsilon} = p^*(K)$ whenever $\sqrt{m}\,\varepsilon < 1/2$, and the
  $(m = 512, g = 8, d_v = 128)$ table holds for $b \in \{0, 1, 3, 6, 9\}$.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Section 3.1 (L351–375),
  eq. `eq:attnfrontier` (L356–360) and numerical table (L365–374).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module InnerProductSpace
open scoped Kronecker

section AttentionFrontier

/-- Row-block selection matrix $R_u \in \mathbb{R}^{g \times mg}$ extracting the $u$-th
contiguous $g$-row continuation block via `finProdFinEquiv`. -/
noncomputable def attnBlockSelMatrix (m g : ℕ) (u : Fin m) : Matrix (Fin g) (Fin (m * g)) ℝ :=
  Matrix.of fun i j ↦ if finProdFinEquiv.symm j = (u, i) then 1 else 0

/-- Single-width continuation-block operator $R_u A : \mathbb{R}^{mg} \to \mathbb{R}^g$. -/
noncomputable def attnBlockOp (m g : ℕ) (u : Fin m) :
    EuclideanSpace ℝ (Fin (m * g)) →ₗ[ℝ] EuclideanSpace ℝ (Fin g) :=
  (attnBlockSelMatrix m g u * attentionMatrix (m * g)).toEuclideanLin

/-- Kronecker-lifted task matrix $\widetilde{T}_u = I_{d_v} \otimes (R_u A)$. -/
noncomputable def attnTaskMatrix (m g dv : ℕ) (u : Fin m) :
    Matrix (Fin (dv * g)) (Fin (dv * (m * g))) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((1 : Matrix (Fin dv) (Fin dv) ℝ) ⊗ₖ (attnBlockSelMatrix m g u * attentionMatrix (m * g)))

/-- Kronecker-lifted attention task operator
$\widetilde{T}_u = I_{d_v} \otimes (R_u A) : \mathbb{R}^{d_v mg} \to \mathbb{R}^{d_v g}$. -/
noncomputable def attnTaskOp (m g dv : ℕ) (u : Fin m) :
    EuclideanSpace ℝ (Fin (dv * (m * g))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (dv * g)) :=
  (attnTaskMatrix m g dv u).toEuclideanLin

private noncomputable def attnBlockDiagOp (m g dv : ℕ) :
    EuclideanSpace ℝ (Fin (dv * (m * g))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (dv * (m * g))) :=
  (Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((1 : Matrix (Fin dv) (Fin dv) ℝ) ⊗ₖ attentionMatrix (m * g))).toEuclideanLin

private lemma attnBlockDiagOp_norm_bounds {m g dv : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g)
    (z : EuclideanSpace ℝ (Fin (dv * (m * g)))) :
    (1 / 2 : ℝ) * ‖z‖ ≤ ‖attnBlockDiagOp m g dv z‖ ∧ ‖attnBlockDiagOp m g dv z‖ ≤ ‖z‖ := by
  have hs : 1 ≤ m * g := Nat.mul_pos hm hg
  let slice : Fin dv → EuclideanSpace ℝ (Fin (m * g)) := fun a ↦
    WithLp.toLp 2 (fun j : Fin (m * g) ↦ z (finProdFinEquiv (a, j)))
  have hz_sq : ‖z‖ ^ 2 = ∑ a : Fin dv, ‖slice a‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [← Equiv.sum_comp finProdFinEquiv (fun k ↦ ‖z k‖ ^ 2), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
  have hdiag_coord : ∀ (a : Fin dv) (j : Fin (m * g)),
      attnBlockDiagOp m g dv z (finProdFinEquiv (a, j)) =
        (attentionMatrix (m * g)).toEuclideanLin (slice a) j := fun a j ↦ by
    dsimp only [attnBlockDiagOp, Matrix.toEuclideanLin]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.toLp_apply,
      Matrix.reindex_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [slice]
    · intro a' _ haa'; simp [haa'.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hdiag_sq : ‖attnBlockDiagOp m g dv z‖ ^ 2 =
      ∑ a : Fin dv, ‖(attentionMatrix (m * g)).toEuclideanLin (slice a)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [← Equiv.sum_comp finProdFinEquiv (fun k ↦ ‖attnBlockDiagOp m g dv z k‖ ^ 2),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdiag_coord a j]
  have hsq_bounds : (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ ‖attnBlockDiagOp m g dv z‖ ^ 2 ∧
      ‖attnBlockDiagOp m g dv z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hdiag_sq, hz_sq, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun a _ ↦ (attentionMatrix_norm_sq_bounds hs (slice a)).1,
      Finset.sum_le_sum fun a _ ↦ (attentionMatrix_norm_sq_bounds hs (slice a)).2⟩
  constructor
  · have h1 : ((1 / 2 : ℝ) * ‖z‖) ^ 2 ≤ ‖attnBlockDiagOp m g dv z‖ ^ 2 := by
      rw [mul_pow]; norm_num; exact hsq_bounds.1
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h1
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq_bounds.2

private noncomputable def attnPadEmb (m g dv : ℕ) (C : Finset (Fin m)) :
    StackedCodomain (fun _ : Fin m ↦ dv * g) C →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (dv * (m * g))) where
  toFun Y := WithLp.toLp 2 (fun k : Fin (dv * (m * g)) ↦
    let (a, j) := finProdFinEquiv.symm k
    let (u, i) := finProdFinEquiv.symm j
    if hu : u ∈ C then Y ⟨u, hu⟩ (finProdFinEquiv (a, i)) else 0)
  map_add' Y₁ Y₂ := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c Y := by
    ext k
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp

private lemma norm_attnPadEmb (m g dv : ℕ) (C : Finset (Fin m))
    (Y : StackedCodomain (fun _ : Fin m ↦ dv * g) C) :
    ‖attnPadEmb m g dv C Y‖ = ‖Y‖ := by
  classical
  have hsq : ‖attnPadEmb m g dv C Y‖ ^ 2 = ‖Y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hsplit : ∀ a : Fin dv,
        (∑ j : Fin (m * g), ‖attnPadEmb m g dv C Y (finProdFinEquiv (a, j))‖ ^ 2) =
          ∑ u : Fin m, ∑ i : Fin g,
            (if hu : u ∈ C then ‖Y ⟨u, hu⟩ (finProdFinEquiv (a, i))‖ ^ 2 else 0) := fun a ↦ by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [attnPadEmb, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Equiv.symm_apply_apply]
      split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hsum_m : (∑ u : Fin m, ∑ a : Fin dv, ∑ i : Fin g,
          if hu : u ∈ C then ‖Y ⟨u, hu⟩ (finProdFinEquiv (a, i))‖ ^ 2 else 0) =
        ∑ u ∈ C, ∑ a : Fin dv, ∑ i : Fin g,
          if hu : u ∈ C then ‖Y ⟨u, hu⟩ (finProdFinEquiv (a, i))‖ ^ 2 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ C)]
      intro u _ huC
      simp [huC]
    rw [hsum_m, ← Finset.sum_coe_sort C]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [u.2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma adjoint_stackedOp_attnTaskOp {m g dv : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g)
    (C : Finset (Fin m)) :
    LinearMap.adjoint (stackedOp (attnTaskOp m g dv) C) =
      attnBlockDiagOp m g dv ∘ₗ attnPadEmb m g dv C := by
  classical
  have hs : 1 ≤ m * g := Nat.mul_pos hm hg
  apply LinearMap.ext; intro Y; apply ext_inner_right ℝ; intro x
  rw [LinearMap.adjoint_inner_left, PiLp.inner_apply]
  have hlhs_u : ∀ u : Fin m, (hu : u ∈ C) →
      ⟪Y ⟨u, hu⟩, stackedOp (attnTaskOp m g dv) C x ⟨u, hu⟩⟫_ℝ =
        ∑ a : Fin dv, ∑ i : Fin g,
          Y ⟨u, hu⟩ (finProdFinEquiv (a, i)) *
            ∑ j : Fin (m * g),
              attentionMatrix (m * g) (finProdFinEquiv (u, i)) j *
                x (finProdFinEquiv (a, j)) := fun u hu ↦ by
    rw [PiLp.inner_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    congr 1
    rw [stackedOp_apply]
    dsimp only [attnTaskOp, Matrix.toEuclideanLin]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, attnTaskMatrix,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp only [Matrix.mul_apply, attnBlockSelMatrix, Matrix.of_apply]
      rw [Finset.sum_eq_single (finProdFinEquiv (u, i))]
      · simp
      · intro r _ hr
        have hne : finProdFinEquiv.symm r ≠ (u, i) :=
          fun h ↦ hr ((Equiv.symm_apply_eq finProdFinEquiv).mp h)
        simp only [hne, ↓reduceIte, zero_mul]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    · intro a' _ haa'; simp [haa'.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hlhs_fin :
      (∑ u : C, ⟪Y u, stackedOp (attnTaskOp m g dv) C x u⟫_ℝ) =
      ∑ a : Fin dv, ∑ j : Fin (m * g), x (finProdFinEquiv (a, j)) *
        ∑ j' : Fin (m * g),
          attentionMatrix (m * g) j j' *
            attnPadEmb m g dv C Y (finProdFinEquiv (a, j')) := by
    have hstep1 :
        (∑ u : C, ⟪Y u, stackedOp (attnTaskOp m g dv) C x u⟫_ℝ) =
          ∑ u : Fin m, ∑ a : Fin dv, ∑ i : Fin g,
            (if hu : u ∈ C then Y ⟨u, hu⟩ (finProdFinEquiv (a, i)) else 0) *
              ∑ j : Fin (m * g),
                attentionMatrix (m * g) (finProdFinEquiv (u, i)) j *
                  x (finProdFinEquiv (a, j)) := by
      have hc0 : (∑ u : C, ⟪Y u, stackedOp (attnTaskOp m g dv) C x u⟫_ℝ) =
          ∑ u : C, if hu : u.1 ∈ C then
            ⟪Y ⟨u.1, hu⟩, stackedOp (attnTaskOp m g dv) C x ⟨u.1, hu⟩⟫_ℝ else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp [u.2]
      rw [hc0, Finset.sum_coe_sort C (fun u ↦ if hu : u ∈ C then
          ⟪Y ⟨u, hu⟩, stackedOp (attnTaskOp m g dv) C x ⟨u, hu⟩⟫_ℝ else 0),
        ← Finset.sum_subset (Finset.subset_univ C)]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : u ∈ C
        · simp only [hu, ↓reduceDIte, hlhs_u u hu]
        · simp [hu]
      · intro u _ huC; simp [huC]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc ∑ u : Fin m, ∑ i : Fin g,
            (if hu : u ∈ C then Y ⟨u, hu⟩ (finProdFinEquiv (a, i)) else 0) *
              ∑ j : Fin (m * g),
                attentionMatrix (m * g) (finProdFinEquiv (u, i)) j *
                  x (finProdFinEquiv (a, j))
        = ∑ u : Fin m, ∑ i : Fin g, ∑ j : Fin (m * g),
            x (finProdFinEquiv (a, j)) *
              (attentionMatrix (m * g) j (finProdFinEquiv (u, i)) *
                (if hu : u ∈ C then Y ⟨u, hu⟩ (finProdFinEquiv (a, i)) else 0)) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsym := congrArg (fun M : Matrix (Fin (m * g)) (Fin (m * g)) ℝ ↦
            M j (finProdFinEquiv (u, i))) (attentionMatrix_transpose (m * g) hs)
          rw [Matrix.transpose_apply] at hsym
          rw [hsym]; ring
      _ = ∑ u : Fin m, ∑ j : Fin (m * g), ∑ i : Fin g,
            x (finProdFinEquiv (a, j)) *
              (attentionMatrix (m * g) j (finProdFinEquiv (u, i)) *
                (if hu : u ∈ C then Y ⟨u, hu⟩ (finProdFinEquiv (a, i)) else 0)) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ j : Fin (m * g), x (finProdFinEquiv (a, j)) *
            ∑ u : Fin m, ∑ i : Fin g,
              attentionMatrix (m * g) j (finProdFinEquiv (u, i)) *
                (if hu : u ∈ C then Y ⟨u, hu⟩ (finProdFinEquiv (a, i)) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ j : Fin (m * g), x (finProdFinEquiv (a, j)) *
            ∑ j' : Fin (m * g),
              attentionMatrix (m * g) j j' *
                attnPadEmb m g dv C Y (finProdFinEquiv (a, j')) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [attnPadEmb, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Equiv.symm_apply_apply]
  have hrhs :
      ⟪(attnBlockDiagOp m g dv ∘ₗ attnPadEmb m g dv C) Y, x⟫_ℝ =
        ∑ a : Fin dv, ∑ j : Fin (m * g), x (finProdFinEquiv (a, j)) *
          ∑ j' : Fin (m * g),
            attentionMatrix (m * g) j j' *
              attnPadEmb m g dv C Y (finProdFinEquiv (a, j')) := by
    rw [LinearMap.comp_apply, PiLp.inner_apply, ← Equiv.sum_comp finProdFinEquiv,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    congr 1
    dsimp only [attnBlockDiagOp, Matrix.toEuclideanLin]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp
    · intro a' _ haa'; simp [haa'.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  exact hlhs_fin.trans hrhs.symm

/-- Spectral bounds on every cell stacked operator $\widetilde{T}_C$: for $1 \le m, g$,
the adjoint satisfies $\frac{1}{2}\|Y\| \le \|(\widetilde{T}_C)^\dagger Y\| \le \|Y\|$, so
$\mathrm{rank}(\widetilde{T}_C) = d_v g |C|$ and every nonzero singular value of $\widetilde{T}_C$
lies in $[1/2, 1]$. -/
theorem attnTaskOp_stacked_spectrum {m g dv : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g)
    (C : Finset (Fin m)) :
    stackedRank (attnTaskOp m g dv) C = dv * g * C.card ∧
    (∀ k : ℕ, k < dv * g * C.card →
      (1 / 2 : ℝ) ≤ (stackedOp (attnTaskOp m g dv) C).singularValues k ∧
      (stackedOp (attnTaskOp m g dv) C).singularValues k ≤ 1) ∧
    (∀ k : ℕ, dv * g * C.card ≤ k →
      (stackedOp (attnTaskOp m g dv) C).singularValues k = 0) := by
  classical
  let L := stackedOp (attnTaskOp m g dv) C
  let Ladj := LinearMap.adjoint L
  have hnorm_adj : ∀ Y, (1 / 2 : ℝ) * ‖Y‖ ≤ ‖Ladj Y‖ ∧ ‖Ladj Y‖ ≤ ‖Y‖ := fun Y ↦ by
    change (1 / 2 : ℝ) * ‖Y‖ ≤ ‖LinearMap.adjoint (stackedOp (attnTaskOp m g dv) C) Y‖ ∧
      ‖LinearMap.adjoint (stackedOp (attnTaskOp m g dv) C) Y‖ ≤ ‖Y‖
    rw [adjoint_stackedOp_attnTaskOp hm hg C, LinearMap.comp_apply]
    have h1 := attnBlockDiagOp_norm_bounds (dv := dv) hm hg (attnPadEmb m g dv C Y)
    rwa [norm_attnPadEmb] at h1
  have hinj : Function.Injective Ladj := by
    rw [injective_iff_map_eq_zero]
    intro Y hY
    have h0 := (hnorm_adj Y).1
    rw [hY, norm_zero] at h0
    have hny : ‖Y‖ = 0 := le_antisymm (by linarith) (norm_nonneg Y)
    exact norm_eq_zero.mp hny
  have hker : LinearMap.ker Ladj = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hdim_dom : Module.finrank ℝ (StackedCodomain (fun _ : Fin m ↦ dv * g) C) =
      dv * g * C.card := by
    rw [(WithLp.linearEquiv 2 ℝ
        (∀ _ : C, EuclideanSpace ℝ (Fin (dv * g)))).finrank_eq,
      finrank_pi_fintype]
    simp only [finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul]
    ring
  have hrk_adj : Module.finrank ℝ (LinearMap.range Ladj) = dv * g * C.card := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Ladj
    rw [hker, finrank_bot, add_zero, hdim_dom] at h1
    exact h1
  have hrk : stackedRank (attnTaskOp m g dv) C = dv * g * C.card := by
    rw [stackedRank_def, taskRank_def, ← LinearMap.finrank_range_adjoint]
    exact hrk_adj
  have hsv_eq : L.singularValues = Ladj.singularValues := (L.singularValues_adjoint).symm
  have hsv_range : ∀ k : ℕ, k < dv * g * C.card →
      (1 / 2 : ℝ) ≤ L.singularValues k ∧ L.singularValues k ≤ 1 := fun k hk ↦ by
    rw [hsv_eq]
    have hk_dim : k < Module.finrank ℝ (StackedCodomain (fun _ : Fin m ↦ dv * g) C) :=
      hk.trans_eq hdim_dom.symm
    let v := Ladj.rightSingularBasis ⟨k, hk_dim⟩
    have hv_norm : ‖v‖ = 1 := Ladj.rightSingularBasis.orthonormal.1 ⟨k, hk_dim⟩
    have hv_sv : ‖Ladj v‖ = Ladj.singularValues k := Ladj.norm_apply_rightSingularBasis ⟨k, hk_dim⟩
    have hb := hnorm_adj v
    rw [hv_norm, mul_one, hv_sv] at hb
    exact hb
  have hsv_tail : ∀ k : ℕ, dv * g * C.card ≤ k → L.singularValues k = 0 := fun k hk ↦ by
    rw [← hrk, stackedRank_def, taskRank_def] at hk
    exact L.singularValues_eq_zero_iff_le_finrank_range.mpr hk
  exact ⟨hrk, hsv_range, hsv_tail⟩

/-- **Exact long-context attention frontier (`eq:attnfrontier`)**:
$p^*(K) = d_v g \lceil m/K \rceil$ for $1 \le m, g, K$. -/
theorem attnTaskOp_exactFrontier {m g dv K : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hK : 1 ≤ K) :
    exactFrontier (attnTaskOp m g dv) K = dv * g * Nat.ceil ((m : ℝ) / K) := by
  classical
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hmc := @makespan_const (Fin m) _ _ hne (dv * g) K hK
  rw [Fintype.card_fin] at hmc
  rw [exactFrontier_eq_sInf_sup_stackedRank _ hK, ← hmc, makespan_def _ hK]
  congr 1; ext d
  constructor
  · rintro ⟨P, hcard, hsup⟩
    refine ⟨P, hcard, ?_⟩
    rw [← hsup]
    refine Finset.sup_congr rfl fun C hC ↦ ?_
    rw [(attnTaskOp_stacked_spectrum hm hg C).1]
    simp [mul_comm]
  · rintro ⟨P, hcard, hsup⟩
    refine ⟨P, hcard, ?_⟩
    rw [← hsup]
    refine Finset.sup_congr rfl fun C hC ↦ ?_
    rw [(attnTaskOp_stacked_spectrum hm hg C).1]
    simp [mul_comm]

/-- Numerical rank of $\widetilde{T}_C$ equals its exact rank $d_v g |C|$ at every threshold
$0 \le \tau < 1/2$. -/
theorem attnTaskOp_numericalRank_stable {m g dv : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g)
    (C : Finset (Fin m)) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1 / 2) :
    numericalRank (stackedOp (attnTaskOp m g dv) C) τ = dv * g * C.card := by
  classical
  have hspec := attnTaskOp_stacked_spectrum (dv := dv) hm hg C
  let L := stackedOp (attnTaskOp m g dv) C
  rw [numericalRank_def]
  have hlt : dv * g * C.card ≤ finrank ℝ (EuclideanSpace ℝ (Fin (dv * (m * g)))) := by
    rw [finrank_euclideanSpace_fin]
    have hCm : C.card ≤ m := (Finset.card_le_univ C).trans_eq (Fintype.card_fin m)
    calc dv * g * C.card ≤ dv * g * m := Nat.mul_le_mul_left (dv * g) hCm
      _ = dv * (m * g) := by ring
  have hfilt : (Finset.univ.filter fun j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (dv * (m * g))))) ↦
      τ < L.singularValues j) =
      Finset.univ.filter fun j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (dv * (m * g))))) ↦
        j.1 < dv * g * C.card := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_contra! hge
      have hz := hspec.2.2 j.1 hge
      linarith
    · intro hj
      have hge := (hspec.2.1 j.1 hj).1
      linarith
  rw [hfilt]
  have himg : (Finset.univ.filter fun j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (dv * (m * g))))) ↦
      j.1 < dv * g * C.card).image Fin.val = Finset.range (dv * g * C.card) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ hj, fun hx ↦ ⟨⟨x, hx.trans_le hlt⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Stability of the approximate attention frontier: whenever $0 \le \varepsilon$ and
$\sqrt{m}\,\varepsilon < 1/2$, the approximate frontier coincides with the exact frontier
$d_v g \lceil m/K \rceil$. -/
theorem attnTaskOp_approxFrontier_eq_exact {m g dv K : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g)
    (hK : 1 ≤ K) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : Real.sqrt (m : ℝ) * ε < 1 / 2) :
    approxFrontier (attnTaskOp m g dv) K ε = dv * g * Nat.ceil ((m : ℝ) / K) := by
  classical
  have hbr := approxFrontier_bracket (attnTaskOp m g dv) hK hε0
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt_m : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm_real
  have hε_half : ε < 1 / 2 := by
    have h1 : ε ≤ Real.sqrt (m : ℝ) * ε := by nlinarith
    linarith
  have hlower_eq : sInf { n : ℕ | ∃ P : Finpartition (Finset.univ : Finset (Fin m)),
        P.parts.card ≤ K ∧
          P.parts.sup (fun C ↦ numericalRank (stackedOp (attnTaskOp m g dv) C)
            (Real.sqrt (C.card : ℝ) * ε)) = n } =
      exactFrontier (attnTaskOp m g dv) K := by
    rw [exactFrontier_eq_sInf_sup_stackedRank _ hK]
    congr 1; ext d
    have hcell : ∀ C : Finset (Fin m),
        numericalRank (stackedOp (attnTaskOp m g dv) C) (Real.sqrt (C.card : ℝ) * ε) =
          stackedRank (attnTaskOp m g dv) C := fun C ↦ by
      have hCm : (C.card : ℝ) ≤ m := by
        exact_mod_cast (Finset.card_le_univ C).trans_eq (Fintype.card_fin m)
      have hsq : Real.sqrt (C.card : ℝ) * ε < 1 / 2 := by
        have hle : Real.sqrt (C.card : ℝ) * ε ≤ Real.sqrt (m : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hCm) hε0
        linarith
      rw [attnTaskOp_numericalRank_stable hm hg C (mul_nonneg (Real.sqrt_nonneg _) hε0) hsq,
        (attnTaskOp_stacked_spectrum hm hg C).1]
    constructor <;> rintro ⟨P, hcard, rfl⟩ <;> exact ⟨P, hcard, Finset.sup_congr rfl fun C _ ↦ by
      simp [hcell C]⟩
  have hupper_eq : sInf { n : ℕ | ∃ P : Finpartition (Finset.univ : Finset (Fin m)),
        P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ numericalRank (stackedOp (attnTaskOp m g dv) C) ε) =
          n } = exactFrontier (attnTaskOp m g dv) K := by
    rw [exactFrontier_eq_sInf_sup_stackedRank _ hK]
    congr 1; ext d
    have hcell : ∀ C : Finset (Fin m),
        numericalRank (stackedOp (attnTaskOp m g dv) C) ε =
          stackedRank (attnTaskOp m g dv) C := fun C ↦ by
      rw [attnTaskOp_numericalRank_stable hm hg C hε0 hε_half,
        (attnTaskOp_stacked_spectrum hm hg C).1]
    constructor <;> rintro ⟨P, hcard, rfl⟩ <;> exact ⟨P, hcard, Finset.sup_congr rfl fun C _ ↦ by
      simp [hcell C]⟩
  rw [hlower_eq, hupper_eq] at hbr
  exact (le_antisymm hbr.2 hbr.1).trans (attnTaskOp_exactFrontier hm hg hK)

/-- Gram matrix $R_C A^2 R_C^\top$ of a cell selection $R_C A$: every eigenvalue lies in
$[1/4, 1]$ and every nonzero singular value of $R_C A$ lies in $[1/2, 1]$. -/
theorem attnBlockOp_gram_eigenvalues_mem_Icc {m g : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g)
    (C : Finset (Fin m)) :
    (∀ k : ℕ, k < g * C.card →
      (1 / 2 : ℝ) ≤ (stackedOp (attnBlockOp m g) C).singularValues k ∧
      (stackedOp (attnBlockOp m g) C).singularValues k ≤ 1) ∧
    (let L := stackedOp (attnBlockOp m g) C
     let G := L ∘ₗ LinearMap.adjoint L
     have hG : G.IsSymmetric := fun x y ↦ by
       dsimp only [G]
       rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.adjoint_inner_right L,
         LinearMap.adjoint_inner_left]
     ∀ (d : ℕ) (hd : finrank ℝ (StackedCodomain (fun _ : Fin m ↦ g) C) = d) (i : Fin d),
       (1 / 4 : ℝ) ≤ hG.eigenvalues hd i ∧ hG.eigenvalues hd i ≤ 1) := by
  classical
  have hspec1 := attnTaskOp_stacked_spectrum (m := m) (g := g) (dv := 1) hm hg C
  let eOut : ∀ _u : Fin m, EuclideanSpace ℝ (Fin g) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 * g)) :=
    fun _ ↦
      { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin (1 * g) ↦ y (Fin.cast (one_mul g) i))
        invFun := fun z ↦ WithLp.toLp 2 (fun i : Fin g ↦ z (Fin.cast (one_mul g).symm i))
        left_inv := fun _ ↦ by ext i; simp
        right_inv := fun _ ↦ by ext i; simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun y ↦ by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          exact Fintype.sum_equiv (finCongr (one_mul g)) _ _ fun _ ↦ rfl }
  let eIn : EuclideanSpace ℝ (Fin (m * g)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 * (m * g))) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin (1 * (m * g)) ↦
        x (Fin.cast (one_mul (m * g)) i))
      invFun := fun z ↦ WithLp.toLp 2 (fun i : Fin (m * g) ↦
        z (Fin.cast (one_mul (m * g)).symm i))
      left_inv := fun _ ↦ by ext i; simp
      right_inv := fun _ ↦ by ext i; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        exact Fintype.sum_equiv (finCongr (one_mul (m * g))) _ _ fun _ ↦ rfl }
  let eStack : StackedCodomain (fun _ : Fin m ↦ g) C ≃ₗᵢ[ℝ]
      StackedCodomain (fun _ : Fin m ↦ 1 * g) C :=
    { toFun := fun Y ↦ WithLp.toLp 2 (fun u : C ↦ eOut u.1 (Y u))
      invFun := fun Z ↦ WithLp.toLp 2 (fun u : C ↦ (eOut u.1).symm (Z u))
      left_inv := fun _ ↦ by ext u i; simp
      right_inv := fun _ ↦ by ext u i; simp
      map_add' := fun _ _ ↦ by ext u i; simp
      map_smul' := fun _ _ ↦ by ext u i; simp
      norm_map' := fun Y ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        change ‖eOut u.1 (Y u)‖ ^ 2 = ‖Y u‖ ^ 2
        rw [(eOut u.1).norm_map] }
  have hcomp : ∀ x : EuclideanSpace ℝ (Fin (m * g)),
      (eStack.toLinearEquiv.toLinearMap ∘ₗ stackedOp (attnBlockOp m g) C) x =
        (stackedOp (attnTaskOp m g 1) C ∘ₗ eIn.toLinearEquiv.toLinearMap) x := fun x ↦ by
    ext u i
    change eOut u.1 (stackedOp (attnBlockOp m g) C x u) i =
      stackedOp (attnTaskOp m g 1) C (eIn x) u i
    rw [stackedOp_apply, stackedOp_apply]
    change eOut u.1 ((attnBlockOp m g u.1) x) i = (attnTaskOp m g 1 u.1) (eIn x) i
    dsimp only [eOut, eIn, attnBlockOp, attnTaskOp, Matrix.toEuclideanLin]
    simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, PiLp.toLp_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, attnTaskMatrix, Matrix.reindex_apply]
    change ∑ j : Fin (m * g),
        (attnBlockSelMatrix m g u.1 * attentionMatrix (m * g)) (Fin.cast (one_mul g) i) j * x j =
      ∑ k : Fin (1 * (m * g)),
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k).1 *
          (attnBlockSelMatrix m g u.1 * attentionMatrix (m * g))
            (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm k).2) *
          x (Fin.cast (one_mul (m * g)) k)
    have heqv := Fintype.sum_equiv (finCongr (one_mul (m * g)).symm)
      (fun j : Fin (m * g) ↦
        (attnBlockSelMatrix m g u.1 * attentionMatrix (m * g)) (Fin.cast (one_mul g) i) j * x j)
      (fun k : Fin (1 * (m * g)) ↦
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k).1 *
          (attnBlockSelMatrix m g u.1 * attentionMatrix (m * g))
            (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm k).2) *
          x (Fin.cast (one_mul (m * g)) k))
      fun j ↦ by
        have hk0 : (finProdFinEquiv.symm (finCongr (one_mul (m * g)).symm j)).1 = 0 :=
          Fin.ext (by simp)
        have hi0 : (finProdFinEquiv.symm i).1 = 0 := Fin.ext (by simp)
        have hk2 : (finProdFinEquiv.symm (finCongr (one_mul (m * g)).symm j)).2 = j := by
          ext; simp only [finProdFinEquiv, Equiv.coe_fn_symm_mk, finCongr_apply]
          exact Nat.mod_eq_of_lt j.isLt
        have hi2 : (finProdFinEquiv.symm i).2 = Fin.cast (one_mul g) i := by
          ext; simp only [finProdFinEquiv, Equiv.coe_fn_symm_mk, Fin.val_cast]
          exact Nat.mod_eq_of_lt (by simpa [one_mul] using i.isLt)
        rw [hi0, hk0, hi2, hk2]
        simp
    exact heqv
  have hlin_eq : eStack.toLinearEquiv.toLinearMap ∘ₗ stackedOp (attnBlockOp m g) C =
      stackedOp (attnTaskOp m g 1) C ∘ₗ eIn.toLinearEquiv.toLinearMap := LinearMap.ext hcomp
  have hsv_eq : (stackedOp (attnBlockOp m g) C).singularValues =
      (stackedOp (attnTaskOp m g 1) C).singularValues := by
    have h1 := (stackedOp (attnBlockOp m g) C).singularValues_linearIsometryEquiv_comp eStack
    have h2 := (stackedOp (attnTaskOp m g 1) C).singularValues_comp_linearIsometryEquiv eIn
    rw [← h1, ← h2]
    exact congrArg LinearMap.singularValues hlin_eq
  have hsv_bounds : ∀ k : ℕ, k < g * C.card →
      (1 / 2 : ℝ) ≤ (stackedOp (attnBlockOp m g) C).singularValues k ∧
      (stackedOp (attnBlockOp m g) C).singularValues k ≤ 1 := fun k hk ↦ by
    rw [hsv_eq]
    exact hspec1.2.1 k (by simpa [one_mul] using hk)
  refine ⟨hsv_bounds, ?_⟩
  intro L G hG d hd i
  have hnorm_adj : ∀ Y : StackedCodomain (fun _ : Fin m ↦ g) C,
      (1 / 2 : ℝ) * ‖Y‖ ≤ ‖LinearMap.adjoint L Y‖ ∧ ‖LinearMap.adjoint L Y‖ ≤ ‖Y‖ := fun Y ↦ by
    have hadj_comp : eIn.toLinearEquiv.toLinearMap ∘ₗ LinearMap.adjoint L =
        LinearMap.adjoint (stackedOp (attnTaskOp m g 1) C) ∘ₗ eStack.toLinearEquiv.toLinearMap := by
      apply LinearMap.ext; intro v; apply ext_inner_right ℝ; intro x
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        show eIn.toLinearEquiv.toLinearMap (LinearMap.adjoint L v) = eIn (LinearMap.adjoint L v)
          from rfl,
        show eStack.toLinearEquiv.toLinearMap v = eStack v from rfl]
      have h1 : ⟪eIn (LinearMap.adjoint L v), x⟫_ℝ = ⟪LinearMap.adjoint L v, eIn.symm x⟫_ℝ := by
        simpa [eIn.apply_symm_apply] using eIn.inner_map_map (LinearMap.adjoint L v) (eIn.symm x)
      rw [h1, LinearMap.adjoint_inner_left, ← eStack.inner_map_map]
      have hcomp_x := hcomp (eIn.symm x)
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        show eStack.toLinearEquiv.toLinearMap (stackedOp (attnBlockOp m g) C (eIn.symm x)) =
          eStack (stackedOp (attnBlockOp m g) C (eIn.symm x)) from rfl,
        show eIn.toLinearEquiv.toLinearMap (eIn.symm x) = x from eIn.apply_symm_apply x] at hcomp_x
      change ⟪eStack v, eStack (L (eIn.symm x))⟫_ℝ = _
      rw [hcomp_x, LinearMap.adjoint_inner_left]
    have hpt := congrArg (fun f : StackedCodomain (fun _ : Fin m ↦ g) C →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (1 * (m * g))) ↦ f Y) hadj_comp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv] at hpt
    have hnorm_eq : ‖LinearMap.adjoint L Y‖ =
        ‖LinearMap.adjoint (stackedOp (attnTaskOp m g 1) C) (eStack Y)‖ := by
      rw [← eIn.norm_map, hpt]
    rw [hnorm_eq, adjoint_stackedOp_attnTaskOp hm hg C, LinearMap.comp_apply]
    have hbd := attnBlockDiagOp_norm_bounds (dv := 1) hm hg (attnPadEmb m g 1 C (eStack Y))
    rwa [norm_attnPadEmb, eStack.norm_map] at hbd
  let w := hG.eigenvectorBasis hd i
  have hw_norm : ‖w‖ = 1 := (hG.eigenvectorBasis hd).orthonormal.1 i
  have hGw : G w = (hG.eigenvalues hd i) • w := hG.apply_eigenvectorBasis hd i
  have heig_eq : hG.eigenvalues hd i = ‖LinearMap.adjoint L w‖ ^ 2 := by
    have h1 : ⟪w, G w⟫_ℝ = hG.eigenvalues hd i := by
      rw [hGw, inner_smul_right, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
    have h2 : ⟪w, G w⟫_ℝ = ‖LinearMap.adjoint L w‖ ^ 2 := by
      change ⟪w, L (LinearMap.adjoint L w)⟫_ℝ = _
      rw [← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact h1.symm.trans h2
  have hbd := hnorm_adj w
  rw [hw_norm, mul_one] at hbd
  rw [heig_eq]
  constructor
  · have hsq : ((1 / 2 : ℝ)) ^ 2 ≤ ‖LinearMap.adjoint L w‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hbd.1 2
    linarith
  · have hsq : ‖LinearMap.adjoint L w‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd.2 2
    linarith

/-- Numerical benchmark verification for Section 3.1 (`m = 512`, `g = 8`, `d_v = 128`):
`p_0^* = 524288`, `p_1^* = 262144`, `p_3^* = 65536`, `p_6^* = 8192`, `p_9^* = 1024`. -/
theorem attnTaskOp_benchmark_table :
    let T := attnTaskOp 512 8 128
    bitExactFrontier T 0 = 524288 ∧
    bitExactFrontier T 1 = 262144 ∧
    bitExactFrontier T 3 = 65536 ∧
    bitExactFrontier T 6 = 8192 ∧
    bitExactFrontier T 9 = 1024 := by
  dsimp only
  have hm : 1 ≤ 512 := by decide
  have hg : 1 ≤ 8 := by decide
  have hb0 := attnTaskOp_exactFrontier (dv := 128) hm hg (K := 1) (by decide)
  have hb1 := attnTaskOp_exactFrontier (dv := 128) hm hg (K := 2) (by decide)
  have hb3 := attnTaskOp_exactFrontier (dv := 128) hm hg (K := 8) (by decide)
  have hb6 := attnTaskOp_exactFrontier (dv := 128) hm hg (K := 64) (by decide)
  have hb9 := attnTaskOp_exactFrontier (dv := 128) hm hg (K := 512) (by decide)
  have hc0 : Nat.ceil (((512 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 512 := by norm_num
  have hc1 : Nat.ceil (((512 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 256 := by norm_num
  have hc3 : Nat.ceil (((512 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = 64 := by norm_num
  have hc6 : Nat.ceil (((512 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)) = 8 := by norm_num
  have hc9 : Nat.ceil (((512 : ℕ) : ℝ) / ((512 : ℕ) : ℝ)) = 1 := by norm_num
  simp only [bitExactFrontier_def, Fintype.card_fin]
  rw [show min (2 ^ 0) 512 = 1 by decide, hb0, hc0,
    show min (2 ^ 1) 512 = 2 by decide, hb1, hc1,
    show min (2 ^ 3) 512 = 8 by decide, hb3, hc3,
    show min (2 ^ 6) 512 = 64 by decide, hb6, hc6,
    show min (2 ^ 9) 512 = 512 by decide, hb9, hc9]
  decide

end AttentionFrontier

end Papers.arxiv_2609_21523
