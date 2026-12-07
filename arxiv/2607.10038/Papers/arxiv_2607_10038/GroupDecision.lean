module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kułakowski, Kamil Pustelnik, Jacek
   Szybowski, "Geometric mean-based pairwise comparison method with the reference values --
   statistical approach", arXiv:2607.10038 (v3), https://arxiv.org/abs/2607.10038v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10038.GeometricHRE
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Multi-Expert Group Decision HRE and Weighted Least Squares

Formalizes Section 6 (`sec:Towards-Group-Decision`) of Kułakowski, Pustelnik, and Szybowski
(`arXiv:2607.10038v3`): multi-expert incomplete geometric Heuristic Rating Estimation (HRE)
with $m$ experts supplying heterogeneous pairwise comparison matrices $C^{(1)}, \ldots, C^{(m)}$
over a common set of alternatives and shared reference set $I_K$, the aggregated normal matrix
$L_U = \sum_{s=1}^m (X_U^{(s)})^\top X_U^{(s)}$, the union comparison graph
$G^\star = \bigcup_{s=1}^m G(C^{(s)})$, graph-theoretic invertibility and positive definiteness
characterizations, global optimality of the multi-expert ordinary least-squares estimator, and
the heterogeneous-variance weighted least-squares (WLS) model with diagonal weight matrix
$W = \mathrm{diag}(\sigma_1^{-2} I_{n_1}, \ldots, \sigma_m^{-2} I_{n_m})$.

## Main declarations

- `Papers.arxiv_2607_10038.MultiExpertHRE`: multi-expert HRE model with `m` pairwise
  comparison matrices on `n` alternatives and shared positive reference weights on $I_K$.
- `Papers.arxiv_2607_10038.MultiExpertHRE.aggregatedLaplacian`,
  `Papers.arxiv_2607_10038.MultiExpertHRE.aggregatedRhs`,
  `Papers.arxiv_2607_10038.MultiExpertHRE.groupEstimator`: aggregated normal matrix $L_U$,
  right-hand side vector, and OLS group estimator $\hat{\theta}_U$.
- `Papers.arxiv_2607_10038.MultiExpertHRE.unionComparisonGraph`: union comparison graph
  $G^\star = \bigsqcup_{s=1}^m G(C^{(s)})$.
- `Papers.arxiv_2607_10038.MultiExpertHRE.aggregatedLaplacian_posDef_iff_union_reachable`:
  $L_U$ is positive definite iff every non-reference alternative is reachable in $G^\star$
  from at least one reference alternative.
- `Papers.arxiv_2607_10038.MultiExpertHRE.groupEstimator_minimizes_total_logQuadError`:
  unique global optimality of `groupEstimator` for the total logarithmic quadratic error.
- `Papers.arxiv_2607_10038.MultiExpertHRE.wlsLaplacian`,
  `Papers.arxiv_2607_10038.MultiExpertHRE.wlsRhs`,
  `Papers.arxiv_2607_10038.MultiExpertHRE.wlsEstimator`: heterogeneous-variance WLS normal
  matrix $L_{U,W} = X_U^\top W X_U$, right-hand side, and estimator $\hat{\theta}_{U,W}$.
- `Papers.arxiv_2607_10038.MultiExpertHRE.wlsLaplacian_posDef_iff_union_reachable`,
  `Papers.arxiv_2607_10038.MultiExpertHRE.wlsEstimator_minimizes_weighted_logQuadError`:
  graph-theoretic positive definiteness and unique global optimality for WLS.

## Source correspondence

- Section 6 (`sec:Towards-Group-Decision`, lines 1429–1530).
-/

@[expose] public section

namespace Papers.arxiv_2607_10038

open Finset BigOperators Matrix

/-- Multi-expert incomplete geometric HRE problem (`sec:Towards-Group-Decision`,
lines 1453–1459): `m` experts (`Fin m`) each supply a pairwise comparison matrix $C^{(s)}$
over `n` alternatives (`Fin n`) with shared reference set $I_K$ and positive reference weights.
-/
structure MultiExpertHRE (n m : ℕ) where
  /-- Pairwise comparison matrix $C^{(s)}$ supplied by expert $s$. -/
  pc : Fin m → PCMatrix n
  /-- Shared index set $I_K$ of reference alternatives with a priori known weights. -/
  isRef : Finset (Fin n)
  /-- Known weights $w_j \in \mathbb{R}_+$ for reference alternatives $j \in I_K$. -/
  refWeight : {i : Fin n // i ∈ isRef} → ℝ
  /-- All reference weights are strictly positive. -/
  refWeight_pos : ∀ i, 0 < refWeight i

namespace MultiExpertHRE

variable {n m : ℕ} (M : MultiExpertHRE n m)

/-- Index subtype of non-reference alternatives $I_U = \{i \mid i \notin I_K\}$. -/
abbrev NonRef := {i : Fin n // i ∉ M.isRef}

/-- Index subtype of reference alternatives $I_K$. -/
abbrev Ref := {i : Fin n // i ∈ M.isRef}

/-- Single-expert HRE instance induced by expert `s : Fin m`. -/
def expertHRE (s : Fin m) : HREInstance n where
  pc := M.pc s
  isRef := M.isRef
  refWeight := M.refWeight
  refWeight_pos := M.refWeight_pos

/-- Reduced Laplacian $(X_U^{(s)})^\top X_U^{(s)}$ of expert `s` on `M.NonRef`. -/
def expertReducedLaplacian (s : Fin m) : Matrix (NonRef M) (NonRef M) ℝ :=
  (M.expertHRE s).reducedLaplacian

/-- Adjusted regression right-hand side $(X_U^{(s)})^\top (y^{(s)} - X_K^{(s)} \theta_K)$ of
expert `s` on `M.NonRef`. -/
noncomputable def expertRhs (s : Fin m) : NonRef M → ℝ :=
  (M.expertHRE s).unknownDesignᵀ *ᵥ (M.expertHRE s).adjustedResponse

/-- Aggregated multi-expert normal matrix $L_U = \sum_{s=1}^m (X_U^{(s)})^\top X_U^{(s)}$
(line 1458). -/
def aggregatedLaplacian : Matrix (NonRef M) (NonRef M) ℝ :=
  ∑ s : Fin m, M.expertReducedLaplacian s

/-- Aggregated multi-expert right-hand side vector
$\sum_{s=1}^m (X_U^{(s)})^\top (y^{(s)} - X_K^{(s)} \theta_K)$ (lines 1496–1502). -/
noncomputable def aggregatedRhs : NonRef M → ℝ :=
  ∑ s : Fin m, M.expertRhs s

/-- Multi-expert OLS logarithmic weight estimator $\hat{\theta}_U = L_U^{-1} b_U$. -/
noncomputable def groupEstimator : NonRef M → ℝ :=
  M.aggregatedLaplacian⁻¹ *ᵥ M.aggregatedRhs

/-- Union comparison graph $G^\star = \bigsqcup_{s=1}^m G(C^{(s)})$ across all experts
(line 1471). -/
def unionComparisonGraph : SimpleGraph (Fin n) :=
  ⨆ s : Fin m, (M.pc s).comparisonGraph

theorem unionComparisonGraph_adj_iff (i j : Fin n) :
    M.unionComparisonGraph.Adj i j ↔ ∃ s : Fin m, ((M.pc s).comparisonGraph).Adj i j := by
  simp [unionComparisonGraph]

private def expertUnknownDesign (s : Fin m) : Matrix (M.expertHRE s).Obs (NonRef M) ℝ :=
  (M.expertHRE s).unknownDesign

private lemma expertReducedLaplacian_eq_submatrix (s : Fin m) (hC : (M.pc s).IsReciprocal) :
    M.expertReducedLaplacian s =
      ((M.pc s).lapMatrix).submatrix (Subtype.val : NonRef M → Fin n) Subtype.val :=
  (M.expertHRE s).reducedLaplacian_eq_submatrix_lapMatrix hC

private lemma sum_sq_expertDesign_mulVec (s : Fin m) (v : NonRef M → ℝ) :
    ∑ e : (M.expertHRE s).Obs, (M.expertUnknownDesign s *ᵥ v) e ^ 2 =
      dotProduct v (M.expertReducedLaplacian s *ᵥ v) := by
  have hL : M.expertReducedLaplacian s =
      (M.expertUnknownDesign s)ᵀ * M.expertUnknownDesign s := rfl
  rw [hL, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

private lemma expertReducedLaplacian_posSemidef (s : Fin m) :
    (M.expertReducedLaplacian s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · have hL : M.expertReducedLaplacian s =
        (M.expertUnknownDesign s)ᵀ * M.expertUnknownDesign s := rfl
    rw [Matrix.IsHermitian, hL, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
  · simpa [star_trivial, ← M.sum_sq_expertDesign_mulVec s u] using
      Finset.sum_nonneg fun e _ ↦ sq_nonneg ((M.expertUnknownDesign s *ᵥ u) e)

private lemma zero_matrix_posSemidef :
    (0 : Matrix (NonRef M) (NonRef M) ℝ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_zero (fun _ ↦ by simp)

/-! ### Entrywise Structure of the Aggregated Normal Matrix -/

/-- Diagonal entry $(L_U)_{ii}$ equals the total number of comparisons involving alternative
$i$ across all experts $s = 1, \ldots, m$ (lines 1460–1462). -/
theorem aggregatedLaplacian_diag_eq (hrec : ∀ s, (M.pc s).IsReciprocal) (i : NonRef M) :
    M.aggregatedLaplacian i i =
      ∑ s : Fin m, (((M.pc s).comparisonGraph).degree i.1 : ℝ) := by
  rw [aggregatedLaplacian, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [M.expertReducedLaplacian_eq_submatrix s (hrec s), submatrix_apply,
    (M.pc s).lapMatrix_diag i.1]

/-- Off-diagonal entry $(L_U)_{ij}$ ($i \neq j$) equals minus the number of experts $s$ whose
pairwise comparison matrix contains the pair $(i, j)$ (lines 1462–1464). -/
theorem aggregatedLaplacian_offDiag_eq (hrec : ∀ s, (M.pc s).IsReciprocal)
    {i j : NonRef M} (hij : i ≠ j) :
    M.aggregatedLaplacian i j =
      -((Finset.univ.filter fun s : Fin m ↦ (M.pc s).isDefined i.1 j.1).card : ℝ) := by
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
  rw [aggregatedLaplacian, Matrix.sum_apply]
  have hterm : ∀ s : Fin m,
      M.expertReducedLaplacian s i j =
        if (M.pc s).isDefined i.1 j.1 then -1 else 0 := by
    intro s
    rw [M.expertReducedLaplacian_eq_submatrix s (hrec s), submatrix_apply,
      (M.pc s).lapMatrix_offDiag hne]
    simp only [(M.pc s).comparisonGraph_adj_iff_of_isReciprocal (hrec s) i.1 j.1, hne, ne_eq,
      not_false_eq_true, true_and]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_neg_one]

/-! ### Positive Definiteness and Optimality for Conic Combinations of Experts -/

private lemma sum_nonRef_add_sum_ref (f : Fin n → ℝ) :
    (∑ k : NonRef M, f k.1) + (∑ k : Ref M, f k.1) = ∑ k : Fin n, f k := by
  have h1 : (∑ k ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ M.isRef), f k) =
      ∑ k : NonRef M, f k.1 :=
    Finset.sum_subtype (Finset.univ.filter fun i : Fin n ↦ i ∉ M.isRef)
      (p := fun i : Fin n ↦ i ∉ M.isRef) (fun _ ↦ by simp) f
  have h2 : (∑ k ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ M.isRef), f k) =
      ∑ k : Ref M, f k.1 :=
    Finset.sum_subtype (Finset.univ.filter fun i : Fin n ↦ i ∈ M.isRef)
      (p := fun i : Fin n ↦ i ∈ M.isRef) (fun _ ↦ by simp) f
  rw [← h1, ← h2]
  exact Finset.sum_filter_not_add_sum_filter Finset.univ (fun i : Fin n ↦ i ∈ M.isRef) f

private lemma dotProduct_weightedLaplacian_mulVec {w : Fin m → ℝ} (u : NonRef M → ℝ) :
    dotProduct u ((∑ s : Fin m, w s • M.expertReducedLaplacian s) *ᵥ u) =
      ∑ s : Fin m, w s * dotProduct u (M.expertReducedLaplacian s *ᵥ u) := by
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma weightedLaplacian_posSemidef {w : Fin m → ℝ} (hw : ∀ s, 0 ≤ w s) :
    (∑ s : Fin m, w s • M.expertReducedLaplacian s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.conjTranspose_smul, star_trivial,
      (M.expertReducedLaplacian_posSemidef s).isHermitian.eq]
  · rw [star_trivial, M.dotProduct_weightedLaplacian_mulVec]
    refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (hw s) ?_
    simpa [star_trivial] using
      (M.expertReducedLaplacian_posSemidef s).dotProduct_mulVec_nonneg u

private lemma weightedLaplacian_posDef_iff_union_reachable
    (hrec : ∀ s, (M.pc s).IsReciprocal) {w : Fin m → ℝ} (hw : ∀ s, 0 < w s) :
    (∑ s : Fin m, w s • M.expertReducedLaplacian s).PosDef ↔
      ∀ i : Fin n, i ∉ M.isRef → ∃ j ∈ M.isRef, M.unionComparisonGraph.Reachable i j := by
  classical
  set Lw : Matrix (NonRef M) (NonRef M) ℝ := ∑ s : Fin m, w s • M.expertReducedLaplacian s
  have hpsd : Lw.PosSemidef := M.weightedLaplacian_posSemidef (fun s ↦ (hw s).le)
  constructor
  · intro hpos i hi
    by_contra hno
    push Not at hno
    let u : NonRef M → ℝ := fun a ↦ if M.unionComparisonGraph.Reachable i a.1 then 1 else 0
    let x : Fin n → ℝ := fun a ↦ if M.unionComparisonGraph.Reachable i a then 1 else 0
    have hu_ne : u ≠ 0 := by
      intro h0
      have h1 := congr_fun h0 ⟨i, hi⟩
      simp [u] at h1
    have hker_s : ∀ s : Fin m, M.expertReducedLaplacian s *ᵥ u = 0 := by
      intro s
      have hx_ker : (M.pc s).lapMatrix *ᵥ x = 0 := by
        rw [PCMatrix.lapMatrix_def, SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
        intro a b hab
        have hab' : M.unionComparisonGraph.Reachable a b :=
          hab.mono (le_iSup (fun t : Fin m ↦ (M.pc t).comparisonGraph) s)
        simp only [x]
        split_ifs with ha hb hb
        · rfl
        · exact (hb (ha.trans hab')).elim
        · exact (ha (hb.trans hab'.symm)).elim
        · rfl
      rw [M.expertReducedLaplacian_eq_submatrix s (hrec s)]
      ext a
      simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
      have hsplit := M.sum_nonRef_add_sum_ref (fun k ↦ (M.pc s).lapMatrix a.1 k * x k)
      have href0 : ∑ k : Ref M, (M.pc s).lapMatrix a.1 k.1 * x k.1 = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hnr : ¬ M.unionComparisonGraph.Reachable i k.1 := hno k.1 k.2
        simp [x, hnr]
      have hnonref : ∑ k : NonRef M, (M.pc s).lapMatrix a.1 k.1 * x k.1 =
          ∑ k : NonRef M, (M.pc s).lapMatrix a.1 k.1 * u k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [u, x]
      have ha0 := congr_fun hx_ker a.1
      simp only [mulVec, dotProduct, Pi.zero_apply] at ha0
      linarith
    have hu_ker : Lw *ᵥ u = 0 := by
      simp only [Lw, sum_mulVec, smul_mulVec, hker_s, smul_zero, Finset.sum_const_zero]
    exact hu_ne (hpos.mulVec_injective (hu_ker.trans (mulVec_zero _).symm))
  · intro hreach
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun u hu ↦ ?_
    have hnonneg : 0 ≤ dotProduct u (Lw *ᵥ u) := by
      simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg u
    refine lt_of_le_of_ne hnonneg (Ne.symm fun hzero ↦ hu ?_)
    have hsum_zero :
        ∑ s : Fin m, w s * dotProduct u (M.expertReducedLaplacian s *ᵥ u) = 0 := by
      simpa [Lw, M.dotProduct_weightedLaplacian_mulVec] using hzero
    have hterm_nonneg : ∀ s ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ w s * dotProduct u (M.expertReducedLaplacian s *ᵥ u) := by
      intro s _
      have hd : 0 ≤ dotProduct u (M.expertReducedLaplacian s *ᵥ u) := by
        simpa [star_trivial] using
          (M.expertReducedLaplacian_posSemidef s).dotProduct_mulVec_nonneg u
      exact mul_nonneg (hw s).le hd
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    let x : Fin n → ℝ := fun a ↦ if ha : a ∈ M.isRef then 0 else u ⟨a, ha⟩
    have hadj_eq : ∀ a b : Fin n, M.unionComparisonGraph.Adj a b → x a = x b := by
      intro a b hab
      obtain ⟨s, hs_adj⟩ := (M.unionComparisonGraph_adj_iff a b).mp hab
      have hs_dot : dotProduct u (M.expertReducedLaplacian s *ᵥ u) = 0 :=
        (mul_eq_zero.mp (hall_zero s (Finset.mem_univ s))).resolve_left (hw s).ne'
      have hdot : (M.pc s).lapMatrix.toLinearMap₂' ℝ x x = 0 := by
        rw [Matrix.toLinearMap₂'_apply']
        have heq : dotProduct x ((M.pc s).lapMatrix *ᵥ x) =
            dotProduct u (M.expertReducedLaplacian s *ᵥ u) := by
          rw [M.expertReducedLaplacian_eq_submatrix s (hrec s)]
          simp only [dotProduct, mulVec, submatrix_apply]
          rw [← M.sum_nonRef_add_sum_ref
            (fun p ↦ x p * ∑ q : Fin n, (M.pc s).lapMatrix p q * x q)]
          have href_out :
              ∑ p : Ref M, x p.1 * ∑ q : Fin n, (M.pc s).lapMatrix p.1 q * x q = 0 := by
            apply Finset.sum_eq_zero
            intro p _
            simp [x, p.2]
          rw [href_out, add_zero]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← M.sum_nonRef_add_sum_ref (fun q ↦ (M.pc s).lapMatrix p.1 q * x q)]
          have href_in : ∑ q : Ref M, (M.pc s).lapMatrix p.1 q.1 * x q.1 = 0 := by
            apply Finset.sum_eq_zero
            intro q _
            simp [x, q.2]
          rw [href_in, add_zero]
          congr 1
          · simp [x, p.2]
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp [x, q.2]
        rw [heq, hs_dot]
      rw [PCMatrix.lapMatrix_def,
        SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable] at hdot
      exact hdot a b hs_adj.reachable
    have hreach_eq : ∀ a b : Fin n, M.unionComparisonGraph.Reachable a b → x a = x b := by
      intro a b hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
    ext a
    obtain ⟨j, hj, hr⟩ := hreach a.1 a.2
    have h1 := hreach_eq a.1 j hr
    simp only [x, a.2, hj, ↓reduceDIte] at h1
    exact h1

private lemma expertLogQuadError_exp_eq_residual_sq (s : Fin m) (θU : NonRef M → ℝ) :
    (M.expertHRE s).logQuadError (fun i ↦ Real.exp (θU i)) =
      ∑ e : (M.expertHRE s).Obs,
        ((M.expertHRE s).adjustedResponse e - (M.expertUnknownDesign s *ᵥ θU) e) ^ 2 :=
  (M.expertHRE s).logQuadError_exp_eq_residual_sq θU

private lemma weighted_logQuadError_exp_sub_opt {w : Fin m → ℝ} {θHat : NonRef M → ℝ}
    (hopt : (∑ s : Fin m, w s • M.expertReducedLaplacian s) *ᵥ θHat =
      ∑ s : Fin m, w s • M.expertRhs s)
    (θU : NonRef M → ℝ) :
    (∑ s : Fin m, w s * (M.expertHRE s).logQuadError (fun i ↦ Real.exp (θU i))) -
      (∑ s : Fin m, w s * (M.expertHRE s).logQuadError (fun i ↦ Real.exp (θHat i))) =
    ∑ s : Fin m, w s *
      ∑ e : (M.expertHRE s).Obs, (M.expertUnknownDesign s *ᵥ (θU - θHat)) e ^ 2 := by
  simp_rw [M.expertLogQuadError_exp_eq_residual_sq]
  rw [← Finset.sum_sub_distrib]
  have hexpand : ∀ s : Fin m,
      w s * (∑ e : (M.expertHRE s).Obs,
        ((M.expertHRE s).adjustedResponse e - (M.expertUnknownDesign s *ᵥ θU) e) ^ 2) -
      w s * (∑ e : (M.expertHRE s).Obs,
        ((M.expertHRE s).adjustedResponse e - (M.expertUnknownDesign s *ᵥ θHat) e) ^ 2) =
      w s * (∑ e : (M.expertHRE s).Obs,
        (M.expertUnknownDesign s *ᵥ (θU - θHat)) e ^ 2) -
      2 * (w s * dotProduct
        ((M.expertUnknownDesign s)ᵀ *ᵥ
          ((M.expertHRE s).adjustedResponse - M.expertUnknownDesign s *ᵥ θHat))
        (θU - θHat)) := by
    intro s
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ e : (M.expertHRE s).Obs,
        ((M.expertHRE s).adjustedResponse e - (M.expertUnknownDesign s *ᵥ θU) e) ^ 2 -
        ((M.expertHRE s).adjustedResponse e - (M.expertUnknownDesign s *ᵥ θHat) e) ^ 2 =
        (M.expertUnknownDesign s *ᵥ (θU - θHat)) e ^ 2 -
        2 * (((M.expertHRE s).adjustedResponse e -
          (M.expertUnknownDesign s *ᵥ θHat) e) *
          (M.expertUnknownDesign s *ᵥ (θU - θHat)) e) := by
      intro e
      have hdiff : (M.expertUnknownDesign s *ᵥ θU) e -
          (M.expertUnknownDesign s *ᵥ θHat) e =
          (M.expertUnknownDesign s *ᵥ (θU - θHat)) e := by
        rw [mulVec_sub, Pi.sub_apply]
      set a := (M.expertHRE s).adjustedResponse e - (M.expertUnknownDesign s *ᵥ θHat) e
      set b := (M.expertUnknownDesign s *ᵥ (θU - θHat)) e
      have hab : (M.expertHRE s).adjustedResponse e - (M.expertUnknownDesign s *ᵥ θU) e =
          a - b := by
        dsimp only [a, b]
        linarith
      rw [hab]
      ring
    have horth_s : ∑ e : (M.expertHRE s).Obs,
        ((M.expertHRE s).adjustedResponse e - (M.expertUnknownDesign s *ᵥ θHat) e) *
          (M.expertUnknownDesign s *ᵥ (θU - θHat)) e =
        dotProduct ((M.expertUnknownDesign s)ᵀ *ᵥ
          ((M.expertHRE s).adjustedResponse - M.expertUnknownDesign s *ᵥ θHat))
          (θU - θHat) := by
      simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Pi.sub_apply, mulVec, dotProduct]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, horth_s]
    ring
  simp_rw [hexpand, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have horth : ∑ s : Fin m,
      w s * dotProduct
        ((M.expertUnknownDesign s)ᵀ *ᵥ
          ((M.expertHRE s).adjustedResponse - M.expertUnknownDesign s *ᵥ θHat))
        (θU - θHat) = 0 := by
    have h1 : (∑ s : Fin m,
        w s • ((M.expertUnknownDesign s)ᵀ *ᵥ
          ((M.expertHRE s).adjustedResponse - M.expertUnknownDesign s *ᵥ θHat))) = 0 := by
      have hsub : ∀ s : Fin m,
          w s • ((M.expertUnknownDesign s)ᵀ *ᵥ
            ((M.expertHRE s).adjustedResponse - M.expertUnknownDesign s *ᵥ θHat)) =
          w s • M.expertRhs s - (w s • M.expertReducedLaplacian s) *ᵥ θHat := by
        intro s
        rw [mulVec_sub, mulVec_mulVec, smul_sub, smul_mulVec]
        rfl
      simp_rw [hsub, Finset.sum_sub_distrib, ← sum_mulVec, hopt, sub_self]
    simp_rw [← smul_eq_mul, ← smul_dotProduct, ← sum_dotProduct, h1, zero_dotProduct]
  rw [horth, mul_zero, sub_zero]

private lemma weighted_estimator_unique_minimizer {w : Fin m → ℝ} (hw : ∀ s, 0 < w s)
    (hpos : (∑ s : Fin m, w s • M.expertReducedLaplacian s).PosDef)
    {θHat θU : NonRef M → ℝ}
    (hopt : (∑ s : Fin m, w s • M.expertReducedLaplacian s) *ᵥ θHat =
      ∑ s : Fin m, w s • M.expertRhs s)
    (hle : (∑ s : Fin m, w s * (M.expertHRE s).logQuadError (fun i ↦ Real.exp (θU i))) ≤
      ∑ s : Fin m, w s * (M.expertHRE s).logQuadError (fun i ↦ Real.exp (θHat i))) :
    θU = θHat := by
  have hdiff := M.weighted_logQuadError_exp_sub_opt hopt θU
  have hnonneg : ∀ s ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ w s * ∑ e : (M.expertHRE s).Obs,
        (M.expertUnknownDesign s *ᵥ (θU - θHat)) e ^ 2 :=
    fun s _ ↦ mul_nonneg (hw s).le (Finset.sum_nonneg fun e _ ↦ sq_nonneg _)
  have hsum_zero : ∑ s : Fin m, w s * ∑ e : (M.expertHRE s).Obs,
      (M.expertUnknownDesign s *ᵥ (θU - θHat)) e ^ 2 = 0 := by
    have htotal_nonneg := Finset.sum_nonneg hnonneg
    linarith
  have hdot : dotProduct (θU - θHat)
      ((∑ s : Fin m, w s • M.expertReducedLaplacian s) *ᵥ (θU - θHat)) = 0 := by
    rw [M.dotProduct_weightedLaplacian_mulVec, ← hsum_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [M.sum_sq_expertDesign_mulVec]
  have hzero : θU - θHat = 0 := by
    by_contra hne
    have hgt := hpos.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hgt
    exact hgt.ne' hdot
  exact sub_eq_zero.mp hzero

/-! ### Multi-Expert OLS Theorems (`sec:Towards-Group-Decision`, lines 1453–1488) -/

/-- Graph-theoretic invertibility and positive definiteness criterion for the multi-expert
normal matrix (lines 1464–1476): $L_U = \sum_{s=1}^m (X_U^{(s)})^\top X_U^{(s)}$ is positive
definite (and invertible) **if and only if** every non-reference alternative $i \in I_U$ is
reachable in the union comparison graph $G^\star = \bigsqcup_{s=1}^m G(C^{(s)})$ from at least
one reference alternative $j \in I_K$. -/
theorem aggregatedLaplacian_posDef_iff_union_reachable (hrec : ∀ s, (M.pc s).IsReciprocal) :
    M.aggregatedLaplacian.PosDef ↔
      ∀ i : Fin n, i ∉ M.isRef → ∃ j ∈ M.isRef, M.unionComparisonGraph.Reachable i j := by
  have heq : M.aggregatedLaplacian =
      ∑ s : Fin m, (1 : ℝ) • M.expertReducedLaplacian s := by
    simp [aggregatedLaplacian]
  rw [heq]
  exact M.weightedLaplacian_posDef_iff_union_reachable hrec (fun _ ↦ zero_lt_one)

/-- Sufficiency of a single well-connected expert (lines 1480–1482): if at least one expert
$s_0$ supplies a comparison matrix whose reduced Laplacian $(X_U^{(s_0)})^\top X_U^{(s_0)}$ is
positive definite, then the aggregated multi-expert normal matrix $L_U$ is also positive
definite. -/
theorem aggregatedLaplacian_posDef_of_single_expert
    {s₀ : Fin m} (hs₀ : (M.expertHRE s₀).reducedLaplacian.PosDef) :
    M.aggregatedLaplacian.PosDef := by
  classical
  have hrem_psd :
      (∑ s ∈ Finset.univ.erase s₀, M.expertReducedLaplacian s).PosSemidef := by
    refine Finset.induction_on (Finset.univ.erase s₀) ?_ ?_
    · exact M.zero_matrix_posSemidef
    · intro s S _ ih
      rw [Finset.sum_insert ‹s ∉ S›]
      exact (M.expertReducedLaplacian_posSemidef s).add ih
  have hsplit : M.aggregatedLaplacian =
      M.expertReducedLaplacian s₀ +
        ∑ s ∈ Finset.univ.erase s₀, M.expertReducedLaplacian s := by
    rw [aggregatedLaplacian, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
  rw [hsplit]
  exact hs₀.add_posSemidef hrem_psd

/-- When $L_U$ is positive definite, `M.groupEstimator` satisfies the aggregated normal
equations $L_U \hat{\theta}_U = \sum_{s=1}^m (X_U^{(s)})^\top (y^{(s)} - X_K^{(s)} \theta_K)$.
-/
theorem aggregatedLaplacian_mulVec_groupEstimator (hpos : M.aggregatedLaplacian.PosDef) :
    M.aggregatedLaplacian *ᵥ M.groupEstimator = M.aggregatedRhs := by
  unfold groupEstimator
  rw [mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit),
    one_mulVec]

/-- Global optimality and uniqueness of the multi-expert OLS estimator `M.groupEstimator`: when
$L_U$ is positive definite, `M.groupEstimator` is the unique global minimizer of the total
logarithmic quadratic error $\sum_{s=1}^m \mathcal{E}^{(s)}(\exp \theta_U)$. -/
theorem groupEstimator_minimizes_total_logQuadError (hpos : M.aggregatedLaplacian.PosDef) :
    (∀ θU : NonRef M → ℝ,
      (∑ s : Fin m, (M.expertHRE s).logQuadError (fun i ↦ Real.exp (M.groupEstimator i))) ≤
        ∑ s : Fin m, (M.expertHRE s).logQuadError (fun i ↦ Real.exp (θU i))) ∧
    (∀ θU : NonRef M → ℝ,
      (∑ s : Fin m, (M.expertHRE s).logQuadError (fun i ↦ Real.exp (θU i))) ≤
        (∑ s : Fin m, (M.expertHRE s).logQuadError (fun i ↦ Real.exp (M.groupEstimator i))) →
      θU = M.groupEstimator) := by
  have heq_L : (∑ s : Fin m, (1 : ℝ) • M.expertReducedLaplacian s) =
      M.aggregatedLaplacian := by
    simp [aggregatedLaplacian]
  have heq_b : (∑ s : Fin m, (1 : ℝ) • M.expertRhs s) = M.aggregatedRhs := by
    simp [aggregatedRhs]
  have hopt : (∑ s : Fin m, (1 : ℝ) • M.expertReducedLaplacian s) *ᵥ M.groupEstimator =
      ∑ s : Fin m, (1 : ℝ) • M.expertRhs s := by
    rw [heq_L, heq_b]
    exact M.aggregatedLaplacian_mulVec_groupEstimator hpos
  constructor
  · intro θU
    have hdiff := M.weighted_logQuadError_exp_sub_opt hopt θU
    simp only [one_mul] at hdiff
    have hnonneg : 0 ≤ ∑ s : Fin m,
        ∑ e : (M.expertHRE s).Obs,
          (M.expertUnknownDesign s *ᵥ (θU - M.groupEstimator)) e ^ 2 :=
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun e _ ↦ sq_nonneg _
    linarith
  · intro θU hle
    have hle' :
        (∑ s : Fin m, (1 : ℝ) * (M.expertHRE s).logQuadError (fun i ↦ Real.exp (θU i))) ≤
        ∑ s : Fin m,
          (1 : ℝ) * (M.expertHRE s).logQuadError (fun i ↦ Real.exp (M.groupEstimator i)) := by
      simpa only [one_mul] using hle
    exact M.weighted_estimator_unique_minimizer (fun _ ↦ zero_lt_one) (heq_L.symm ▸ hpos)
      hopt hle'

/-! ### Heterogeneous-Variance Weighted Least Squares (`sec:Towards-Group-Decision`,
lines 1506–1529) -/

/-- Weighted normal matrix $L_{U,W} = X_U^\top W X_U = \sum_{s=1}^m \frac{1}{\sigma_s^2}
(X_U^{(s)})^\top X_U^{(s)}$ for expert error variances `sigmaSq` (lines 1520–1525). -/
noncomputable def wlsLaplacian (sigmaSq : Fin m → ℝ) : Matrix (NonRef M) (NonRef M) ℝ :=
  ∑ s : Fin m, (sigmaSq s)⁻¹ • M.expertReducedLaplacian s

/-- Weighted right-hand side vector $X_U^\top W (y - X_K \theta_K) =
\sum_{s=1}^m \frac{1}{\sigma_s^2} (X_U^{(s)})^\top (y^{(s)} - X_K^{(s)} \theta_K)$
(lines 1520–1525). -/
noncomputable def wlsRhs (sigmaSq : Fin m → ℝ) : NonRef M → ℝ :=
  ∑ s : Fin m, (sigmaSq s)⁻¹ • M.expertRhs s

/-- Heterogeneous-variance weighted least-squares estimator
$\hat{\theta}_{U,W} = (X_U^\top W X_U)^{-1} (X_U^\top W y - X_U^\top W X_K \theta_K)$
(eq. at line 1520). -/
noncomputable def wlsEstimator (sigmaSq : Fin m → ℝ) : NonRef M → ℝ :=
  (M.wlsLaplacian sigmaSq)⁻¹ *ᵥ M.wlsRhs sigmaSq

/-- More confident experts (smaller variance $\sigma_{s_1}^2 < \sigma_{s_2}^2$) receive strictly
greater inverse-variance weight $1/\sigma_{s_1}^2 > 1/\sigma_{s_2}^2$ in the WLS objective
and normal equations (lines 1526–1529). -/
theorem wls_weight_lt_of_variance_lt {sigmaSq : Fin m → ℝ} {s₁ s₂ : Fin m}
    (hs₁ : 0 < sigmaSq s₁) (hlt : sigmaSq s₁ < sigmaSq s₂) :
    (sigmaSq s₂)⁻¹ < (sigmaSq s₁)⁻¹ :=
  inv_strictAnti₀ hs₁ hlt

/-- When all experts share a common nonzero error variance $\sigma_s^2 = \sigma^2$, the WLS
estimator $\hat{\theta}_{U,W}$ reduces identically to the unweighted OLS estimator
$\hat{\theta}_U$ (lines 1510–1515). -/
theorem wlsEstimator_eq_groupEstimator_of_const_variance {sigmaSq : Fin m → ℝ} {σSq : ℝ}
    (hσ : σSq ≠ 0) (hconst : ∀ s, sigmaSq s = σSq) :
    M.wlsEstimator sigmaSq = M.groupEstimator := by
  have hL : M.wlsLaplacian sigmaSq = σSq⁻¹ • M.aggregatedLaplacian := by
    simp only [wlsLaplacian, aggregatedLaplacian, hconst, Finset.smul_sum]
  have hb : M.wlsRhs sigmaSq = σSq⁻¹ • M.aggregatedRhs := by
    simp only [wlsRhs, aggregatedRhs, hconst, Finset.smul_sum]
  have hinv : (σSq⁻¹ • M.aggregatedLaplacian)⁻¹ = σSq • M.aggregatedLaplacian⁻¹ := by
    by_cases hdet : IsUnit M.aggregatedLaplacian.det
    · let _ : Invertible σSq⁻¹ := invertibleOfNonzero (inv_ne_zero hσ)
      rw [Matrix.inv_smul]
      · rw [invOf_eq_inv, inv_inv]
      · exact hdet
    · have hdet_zero : M.aggregatedLaplacian.det = 0 := by
        by_contra hne
        exact hdet (isUnit_iff_ne_zero.mpr hne)
      rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, hdet_zero, mul_zero,
        Ring.inverse_zero, zero_smul, zero_smul, smul_zero]
  rw [wlsEstimator, hL, hb, hinv, smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hσ,
    one_smul, groupEstimator]

/-- Graph-theoretic positive definiteness criterion for the WLS normal matrix $L_{U,W}$:
for strictly positive expert variances $\sigma_s^2 > 0$, $L_{U,W}$ is positive definite
**if and only if** every non-reference alternative is reachable in $G^\star$ from at least one
reference alternative. -/
theorem wlsLaplacian_posDef_iff_union_reachable (hrec : ∀ s, (M.pc s).IsReciprocal)
    {sigmaSq : Fin m → ℝ} (hsigma : ∀ s, 0 < sigmaSq s) :
    (M.wlsLaplacian sigmaSq).PosDef ↔
      ∀ i : Fin n, i ∉ M.isRef → ∃ j ∈ M.isRef, M.unionComparisonGraph.Reachable i j :=
  M.weightedLaplacian_posDef_iff_union_reachable hrec (fun s ↦ inv_pos.mpr (hsigma s))

/-- When $L_{U,W}$ is positive definite, `M.wlsEstimator sigmaSq` satisfies the WLS normal
equations $(X_U^\top W X_U) \hat{\theta}_{U,W} = X_U^\top W (y - X_K \theta_K)$. -/
theorem wlsLaplacian_mulVec_wlsEstimator {sigmaSq : Fin m → ℝ}
    (hpos : (M.wlsLaplacian sigmaSq).PosDef) :
    M.wlsLaplacian sigmaSq *ᵥ M.wlsEstimator sigmaSq = M.wlsRhs sigmaSq := by
  unfold wlsEstimator
  rw [mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit),
    one_mulVec]

/-- Global optimality and uniqueness of the heterogeneous-variance WLS estimator
`M.wlsEstimator sigmaSq`: when $\sigma_s^2 > 0$ for all $s$ and $L_{U,W}$ is positive
definite, `M.wlsEstimator sigmaSq` is the unique global minimizer of the inverse-variance-weighted
logarithmic quadratic error $\sum_{s=1}^m \frac{1}{\sigma_s^2} \mathcal{E}^{(s)}(\exp \theta_U)$
(lines 1520–1529). -/
theorem wlsEstimator_minimizes_weighted_logQuadError {sigmaSq : Fin m → ℝ}
    (hsigma : ∀ s, 0 < sigmaSq s) (hpos : (M.wlsLaplacian sigmaSq).PosDef) :
    (∀ θU : NonRef M → ℝ,
      (∑ s : Fin m, (sigmaSq s)⁻¹ *
        (M.expertHRE s).logQuadError (fun i ↦ Real.exp (M.wlsEstimator sigmaSq i))) ≤
      ∑ s : Fin m, (sigmaSq s)⁻¹ *
        (M.expertHRE s).logQuadError (fun i ↦ Real.exp (θU i))) ∧
    (∀ θU : NonRef M → ℝ,
      (∑ s : Fin m, (sigmaSq s)⁻¹ *
        (M.expertHRE s).logQuadError (fun i ↦ Real.exp (θU i))) ≤
      (∑ s : Fin m, (sigmaSq s)⁻¹ *
        (M.expertHRE s).logQuadError (fun i ↦ Real.exp (M.wlsEstimator sigmaSq i))) →
      θU = M.wlsEstimator sigmaSq) := by
  have hopt := M.wlsLaplacian_mulVec_wlsEstimator hpos
  constructor
  · intro θU
    have hdiff := M.weighted_logQuadError_exp_sub_opt hopt θU
    have hnonneg : 0 ≤ ∑ s : Fin m, (sigmaSq s)⁻¹ *
        ∑ e : (M.expertHRE s).Obs,
          (M.expertUnknownDesign s *ᵥ (θU - M.wlsEstimator sigmaSq)) e ^ 2 :=
      Finset.sum_nonneg fun s _ ↦
        mul_nonneg (inv_nonneg.mpr (hsigma s).le) (Finset.sum_nonneg fun e _ ↦ sq_nonneg _)
    linarith
  · intro θU hle
    exact M.weighted_estimator_unique_minimizer (fun s ↦ inv_pos.mpr (hsigma s)) hpos hopt hle

end MultiExpertHRE

end Papers.arxiv_2607_10038
