module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youwei Yu, Jionghao Wang, Zhengming Yu,
   Wenping Wang, Lantao Liu, "Learning What Matters: Adaptive Information-Theoretic Objectives
   for Robot Exploration", arXiv:2605.12084 (v1), https://arxiv.org/abs/2605.12084v1, DOI:
   https://doi.org/10.15607/RSS.2026.XXII.137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2605_12084.FisherRegularity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Observable Eigen-Subspaces, Coordinate Selection, and Score Truncation Identities

This module formalizes the observable eigen-subspace partition, cosine-constrained log-determinant
coordinate selection, equivalent trace representations of the coordinate-restricted agnostic
objective, and exact vs. coordinate-truncated score projection identities for Youwei Yu, Jionghao
Wang, Zhengming Yu, Wenping Wang, and Lantao Liu, *Learning What Matters: Adaptive
Information-Theoretic Objectives for Robot Exploration*, `arXiv:2605.12084v1`
(DOI: `10.15607/RSS.2026.XXII.137`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_12084.wellObservedIndices`, `Papers.arxiv_2605_12084.adaptiveEigThreshold`
* `Papers.arxiv_2605_12084.submatrixOnSets`, `Papers.arxiv_2605_12084.eigenSubspaceProjector`,
  `Papers.arxiv_2605_12084.fim_split_eq_observable_add_weak`
* `Papers.arxiv_2605_12084.observableLoadingRow`, `Papers.arxiv_2605_12084.cosineSim`,
  `Papers.arxiv_2605_12084.logDetSubspaceObj`,
  `Papers.arxiv_2605_12084.IsFeasibleCoordSelection`,
  `Papers.arxiv_2605_12084.not_isFeasibleCoordSelection_empty`,
  `Papers.arxiv_2605_12084.IsOptimalCoordSelection`,
  `Papers.arxiv_2605_12084.exists_isOptimalCoordSelection`,
  `Papers.arxiv_2605_12084.exists_isOptimalCoordSelection_of_orthog`
* `Papers.arxiv_2605_12084.coordSelector`, `Papers.arxiv_2605_12084.coordProjector`,
  `Papers.arxiv_2605_12084.naive_trace_global_eig`,
  `Papers.arxiv_2605_12084.naive_trace_sub_eig`,
  `Papers.arxiv_2605_12084.naive_trace_ne_sum_eigenvalues_witness`
* `Papers.arxiv_2605_12084.eig_subspace_score_trunc`,
  `Papers.arxiv_2605_12084.HiddenParamMDP.eig_subspace_trajScore_trunc`
* `Papers.arxiv_2605_12084.coord_truncation_residual`,
  `Papers.arxiv_2605_12084.ky_fan_projector_trace_le`,
  `Papers.arxiv_2605_12084.coord_truncation_ge_tail_sum`

## Source correspondence

* `main.tex` (`arXiv:2605.12084v1`): Eq. (7)–(8), Lemma 2 (Appendix D), Proposition 3
  (Appendix F), and Remark 2 (Appendix F).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide formalization notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_12084

open Filter InnerProductSpace MeasureTheory
open scoped Matrix

/-! ### Observable Subspace Split and Identifiable Coordinate Selection -/

/-- Index set $\mathbf{o} = \{i \mid \lambda_i \ge \delta_{\mathrm{eig}}\}$ of well-observed
eigen-directions. -/
def wellObservedIndices {m : ℕ} (lam : Fin m → ℝ) (δ_eig : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ δ_eig ≤ lam i

theorem wellObservedIndices_def {m : ℕ} (lam : Fin m → ℝ) (δ_eig : ℝ) :
    wellObservedIndices lam δ_eig = Finset.univ.filter fun i ↦ δ_eig ≤ lam i := by rfl

@[simp] theorem mem_wellObservedIndices {m : ℕ} (lam : Fin m → ℝ) (δ_eig : ℝ) (i : Fin m) :
    i ∈ wellObservedIndices lam δ_eig ↔ δ_eig ≤ lam i := by simp [wellObservedIndices]

/-- Adaptive eigenvalue threshold
$\max(\delta_{\mathrm{eig}}, \alpha_{\mathrm{eig}} \max_i \lambda_i)$. -/
def adaptiveEigThreshold {m : ℕ} [NeZero m] (δ_eig α_eig : ℝ) (lam : Fin m → ℝ) : ℝ :=
  max δ_eig (α_eig * Finset.univ.sup' Finset.univ_nonempty lam)

theorem adaptiveEigThreshold_def {m : ℕ} [NeZero m] (δ_eig α_eig : ℝ) (lam : Fin m → ℝ) :
    adaptiveEigThreshold δ_eig α_eig lam =
      max δ_eig (α_eig * Finset.univ.sup' Finset.univ_nonempty lam) := by rfl

/-- The adaptive eigenvalue threshold is always at least the base floor $\delta_{\mathrm{eig}}$. -/
theorem le_adaptiveEigThreshold {m : ℕ} [NeZero m] (δ_eig α_eig : ℝ) (lam : Fin m → ℝ) :
    δ_eig ≤ adaptiveEigThreshold δ_eig α_eig lam := le_max_left _ _

/-- Nonnegative global rescaling of `(lam, δ_eig)` scales `adaptiveEigThreshold` covariantly. -/
theorem adaptiveEigThreshold_const_mul {m : ℕ} [NeZero m] {c : ℝ} (hc : 0 ≤ c) (δ_eig α_eig : ℝ)
    (lam : Fin m → ℝ) : adaptiveEigThreshold (c * δ_eig) α_eig (fun i ↦ c * lam i) =
      c * adaptiveEigThreshold δ_eig α_eig lam := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ c * lam i) =
      c * Finset.univ.sup' Finset.univ_nonempty lam := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' lam (Finset.mem_univ i)) hc) ?_
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
    exact hi ▸ Finset.le_sup' (fun j ↦ c * lam j) (Finset.mem_univ i)
  rw [adaptiveEigThreshold_def, adaptiveEigThreshold_def, hsup, mul_max_of_nonneg _ _ hc]
  congr 1; ring

/-- Strict positive rescaling of `(lam, δ_eig)` preserves the adaptive well-observed index set. -/
theorem wellObservedIndices_adaptiveEigThreshold_const_mul {m : ℕ} [NeZero m] {c : ℝ} (hc : 0 < c)
    (δ_eig α_eig : ℝ) (lam : Fin m → ℝ) :
    wellObservedIndices (fun i ↦ c * lam i)
        (adaptiveEigThreshold (c * δ_eig) α_eig (fun i ↦ c * lam i)) =
      wellObservedIndices lam (adaptiveEigThreshold δ_eig α_eig lam) := by
  ext i; rw [mem_wellObservedIndices, mem_wellObservedIndices,
    adaptiveEigThreshold_const_mul hc.le δ_eig α_eig lam, mul_le_mul_iff_right₀ hc]

/-- Submatrix $W_{\mathbf{k}\mathbf{o}} = W[\mathbf{k}, \mathbf{o}]$ on row set $\mathbf{k}$ and
column set $\mathbf{o}$. -/
def submatrixOnSets {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (k o : Finset (Fin m)) :
    Matrix k o ℝ := W.submatrix Subtype.val Subtype.val

theorem submatrixOnSets_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (k o : Finset (Fin m)) :
    submatrixOnSets W k o = W.submatrix Subtype.val Subtype.val := by rfl

@[simp] theorem submatrixOnSets_apply {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (k o : Finset (Fin m)) (i : k) (j : o) : submatrixOnSets W k o i j = W i.1 j.1 := by rfl

/-- Eigen-subspace projector $P_{\mathbf{o}} = W_{\mathbf{o}} W_{\mathbf{o}}^\top$ onto columns
indexed by $\mathbf{o}$. -/
def eigenSubspaceProjector {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (o : Finset (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  (W.submatrix id (Subtype.val : o → Fin m)) * (W.submatrix id (Subtype.val : o → Fin m))ᵀ

theorem eigenSubspaceProjector_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (o : Finset (Fin m)) :
    eigenSubspaceProjector W o = (W.submatrix id (Subtype.val : o → Fin m)) *
      (W.submatrix id (Subtype.val : o → Fin m))ᵀ := by rfl

@[simp] theorem eigenSubspaceProjector_apply {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (o : Finset (Fin m)) (i j : Fin m) :
    eigenSubspaceProjector W o i j = ∑ l : o, W i l.1 * W j l.1 := by
  simp [eigenSubspaceProjector, Matrix.mul_apply]

/-- Spectral split $F = W_{\mathbf{o}} \Lambda_{\mathbf{o}} W_{\mathbf{o}}^\top +
W_{\overline{\mathbf{o}}} \Lambda_{\overline{\mathbf{o}}} W_{\overline{\mathbf{o}}}^\top$ across
any index set $\mathbf{o}$ and its complement $\overline{\mathbf{o}}$. -/
theorem fim_split_eq_observable_add_weak {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hF : F = W * Matrix.diagonal lam * Wᵀ) (o : Finset (Fin m)) :
    F = (W.submatrix id (Subtype.val : o → Fin m)) *
          Matrix.diagonal (fun i : o ↦ lam i.1) * (W.submatrix id (Subtype.val : o → Fin m))ᵀ +
        (W.submatrix id (Subtype.val : ↥(oᶜ) → Fin m)) *
          Matrix.diagonal (fun i : ↥(oᶜ) ↦ lam i.1) *
          (W.submatrix id (Subtype.val : ↥(oᶜ) → Fin m))ᵀ := by
  rw [hF]; ext a b
  have hexp : ∀ s : Finset (Fin m),
      ((W.submatrix id (Subtype.val : s → Fin m)) * Matrix.diagonal (fun i : s ↦ lam i.1) *
        (W.submatrix id (Subtype.val : s → Fin m))ᵀ) a b = ∑ l ∈ s, W a l * lam l * W b l :=
    fun s ↦ by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply,
        Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_coe_sort s (fun l ↦ W a l * lam l * W b l)
  rw [Matrix.add_apply, hexp o, hexp (oᶜ), Finset.sum_add_sum_compl]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Observable loading vector $r_j \in \mathbb{R}^{|\mathbf{o}|}$ equal to the $j$-th row of
$W_{\mathbf{o}}$. -/
def observableLoadingRow {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (o : Finset (Fin m))
    (j : Fin m) : EuclideanSpace ℝ o := WithLp.toLp 2 fun i : o ↦ W j i.1

theorem observableLoadingRow_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (o : Finset (Fin m))
    (j : Fin m) : observableLoadingRow W o j = WithLp.toLp 2 fun i : o ↦ W j i.1 := by rfl

@[simp] theorem observableLoadingRow_apply {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (o : Finset (Fin m)) (j : Fin m) (i : o) : observableLoadingRow W o j i = W j i.1 := by rfl

/-- Cosine similarity $\langle u, v \rangle / (\|u\| \|v\|)$ in a real inner product space. -/
def cosineSim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) : ℝ :=
  inner ℝ u v / (‖u‖ * ‖v‖)

theorem cosineSim_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    cosineSim u v = inner ℝ u v / (‖u‖ * ‖v‖) := by rfl

/-- Magnitude of `cosineSim u v` is bounded by $1$ via Cauchy–Schwarz. -/
theorem abs_cosineSim_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : |cosineSim u v| ≤ 1 :=
  cosineSim_def u v ▸ abs_real_inner_div_norm_mul_norm_le_one u v

/-- Log-determinant subspace volume objective
$\log \det(W_{\mathbf{k}\mathbf{o}} W_{\mathbf{k}\mathbf{o}}^\top)$. -/
def logDetSubspaceObj {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (k o : Finset (Fin m)) : ℝ :=
  Real.log (submatrixOnSets W k o * (submatrixOnSets W k o)ᵀ).det

theorem logDetSubspaceObj_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (k o : Finset (Fin m)) :
    logDetSubspaceObj W k o =
      Real.log (submatrixOnSets W k o * (submatrixOnSets W k o)ᵀ).det := by rfl

/-- When $|\mathbf{k}| > |\mathbf{o}|$, $\det(W_{\mathbf{k}\mathbf{o}}
W_{\mathbf{k}\mathbf{o}}^\top) = 0$, justifying the cardinality budget $|\mathbf{k}| \le
|\mathbf{o}|$. -/
theorem det_mul_transpose_submatrixOnSets_eq_zero_of_card_lt {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ) {k o : Finset (Fin m)} (hcard : o.card < k.card) :
    (submatrixOnSets W k o * (submatrixOnSets W k o)ᵀ).det = 0 := by
  by_contra hdet
  have h1 : (submatrixOnSets W k o * (submatrixOnSets W k o)ᵀ).rank = k.card := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have h2 : (submatrixOnSets W k o * (submatrixOnSets W k o)ᵀ).rank ≤ o.card :=
    (Matrix.rank_mul_le_left _ _).trans
      (by simpa using Matrix.rank_le_card_width (submatrixOnSets W k o))
  omega

/-- Feasibility of nonempty coordinate subset $\mathbf{k}$ for observable subspace $\mathbf{o}$ and
cosine threshold $\delta_{\mathrm{cos}}$, guarding nonzero loading norms and strict Gram
positivity. -/
def IsFeasibleCoordSelection {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (o : Finset (Fin m))
    (δ_cos : ℝ) (k : Finset (Fin m)) : Prop :=
  k.Nonempty ∧ k.card ≤ o.card ∧ (∀ i ∈ k, observableLoadingRow W o i ≠ 0) ∧
    (∀ i ∈ k, ∀ j ∈ k, i ≠ j →
      |cosineSim (observableLoadingRow W o i) (observableLoadingRow W o j)| ≤ δ_cos) ∧
    0 < (submatrixOnSets W k o * (submatrixOnSets W k o)ᵀ).det

theorem isFeasibleCoordSelection_iff {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (o : Finset (Fin m)) (δ_cos : ℝ) (k : Finset (Fin m)) :
    IsFeasibleCoordSelection W o δ_cos k ↔
      k.Nonempty ∧ k.card ≤ o.card ∧ (∀ i ∈ k, observableLoadingRow W o i ≠ 0) ∧
        (∀ i ∈ k, ∀ j ∈ k, i ≠ j →
          |cosineSim (observableLoadingRow W o i) (observableLoadingRow W o j)| ≤ δ_cos) ∧
        0 < (submatrixOnSets W k o * (submatrixOnSets W k o)ᵀ).det := by rfl

/-- The empty coordinate set is never a feasible coordinate selection. -/
theorem not_isFeasibleCoordSelection_empty {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (o : Finset (Fin m)) (δ_cos : ℝ) : ¬ IsFeasibleCoordSelection W o δ_cos ∅ :=
  fun h ↦ Finset.not_nonempty_empty h.1

/-- Any parameter index $i_0$ with nonzero loading on nonempty $\mathbf{o}$ forms a feasible
singleton coordinate selection. -/
theorem isFeasibleCoordSelection_singleton {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    {o : Finset (Fin m)} (ho : o.Nonempty) (δ_cos : ℝ) {i₀ : Fin m}
    (hrow : observableLoadingRow W o i₀ ≠ 0) : IsFeasibleCoordSelection W o δ_cos {i₀} := by
  let u : ({i₀} : Finset (Fin m)) := ⟨i₀, Finset.mem_singleton_self i₀⟩
  let _ : Unique ({i₀} : Finset (Fin m)) :=
    ⟨⟨u⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx)⟩
  refine ⟨Finset.singleton_nonempty i₀, by simpa using Finset.card_pos.mpr ho,
    fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_, ?_⟩
  · rwa [Finset.mem_singleton.mp hi]
  · exact False.elim (hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm))
  · rw [Matrix.det_unique, Subsingleton.elim (default : ({i₀} : Finset (Fin m))) u]
    have hsq : (submatrixOnSets W {i₀} o * (submatrixOnSets W {i₀} o)ᵀ) u u =
        ‖observableLoadingRow W o i₀‖ ^ 2 := by
      rw [Matrix.mul_apply, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [u, Real.norm_eq_abs, sq]
    rw [hsq]; exact sq_pos_of_pos (norm_pos_iff.mpr hrow)

/-- Optimality of $\mathbf{k}^\star$ maximizing `logDetSubspaceObj W k o` over feasible coordinate
subsets. -/
def IsOptimalCoordSelection {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (o : Finset (Fin m))
    (δ_cos : ℝ) (k_star : Finset (Fin m)) : Prop :=
  IsFeasibleCoordSelection W o δ_cos k_star ∧ ∀ k, IsFeasibleCoordSelection W o δ_cos k →
    logDetSubspaceObj W k o ≤ logDetSubspaceObj W k_star o

theorem isOptimalCoordSelection_iff {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (o : Finset (Fin m)) (δ_cos : ℝ) (k_star : Finset (Fin m)) :
    IsOptimalCoordSelection W o δ_cos k_star ↔
      IsFeasibleCoordSelection W o δ_cos k_star ∧ ∀ k, IsFeasibleCoordSelection W o δ_cos k →
        logDetSubspaceObj W k o ≤ logDetSubspaceObj W k_star o := by rfl

/-- Existence of a nonempty optimal coordinate selection for `(W, o, δ_cos)` whenever $\mathbf{o}$
is nonempty and at least one parameter has nonzero observable loading. -/
theorem exists_isOptimalCoordSelection {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (o : Finset (Fin m)) (δ_cos : ℝ) (ho : o.Nonempty)
    (hrow : ∃ i₀ : Fin m, observableLoadingRow W o i₀ ≠ 0) :
    ∃ k_star : Finset (Fin m), IsOptimalCoordSelection W o δ_cos k_star := by
  classical
  obtain ⟨i₀, hi₀⟩ := hrow
  let feas := Finset.univ.filter fun k : Finset (Fin m) ↦ IsFeasibleCoordSelection W o δ_cos k
  have hne : feas.Nonempty := ⟨{i₀}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isFeasibleCoordSelection_singleton ho δ_cos hi₀⟩⟩
  obtain ⟨k_star, hk_mem, hk_max⟩ := feas.exists_max_image (fun k ↦ logDetSubspaceObj W k o) hne
  exact ⟨k_star, (Finset.mem_filter.mp hk_mem).2, fun k hk ↦
    hk_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩

/-- Existence of a nonempty optimal coordinate selection for any orthonormal matrix $W$
($W^\top W = I_m$) and nonempty observable subspace $\mathbf{o}$. -/
theorem exists_isOptimalCoordSelection_of_orthog {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : Wᵀ * W = 1) {o : Finset (Fin m)} (ho : o.Nonempty) (δ_cos : ℝ) :
    ∃ k_star : Finset (Fin m), IsOptimalCoordSelection W o δ_cos k_star := by
  obtain ⟨j₀, hj₀⟩ := ho
  have hcol : ∃ i₀ : Fin m, W i₀ j₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have h1 : (Wᵀ * W) j₀ j₀ = 1 := by rw [hW, Matrix.one_apply_eq]
    have h0 : (Wᵀ * W) j₀ j₀ = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hzero i]
    linarith
  obtain ⟨i₀, hi₀⟩ := hcol
  refine exists_isOptimalCoordSelection W o δ_cos ⟨j₀, hj₀⟩ ⟨i₀, fun h ↦ hi₀ ?_⟩
  have h0 := congr_arg (fun v : EuclideanSpace ℝ o ↦ v ⟨j₀, hj₀⟩) h
  simpa [observableLoadingRow] using h0

private example :
    let s : ℝ := (Real.sqrt 2)⁻¹
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![s, -s; s, s]
    let o : Finset (Fin 2) := {0}
    ∃ k_star : Finset (Fin 2), k_star.Nonempty ∧ IsOptimalCoordSelection W o (1 / 2) k_star ∧
      ¬ IsFeasibleCoordSelection W o (1 / 2) ∅ := by
  intro s W o
  have hs_sq : s * s = 2⁻¹ := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hW_orth : Wᵀ * W = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hs_sq]
  obtain ⟨k_star, hk_opt⟩ :=
    exists_isOptimalCoordSelection_of_orthog hW_orth (Finset.singleton_nonempty 0) (1 / 2)
  exact ⟨k_star, hk_opt.1.1, hk_opt, not_isFeasibleCoordSelection_empty W o (1 / 2)⟩

/-! ### Equivalent Trace Forms of the Agnostic Objective -/

/-- Binary row-selector matrix $S_{\mathbf{k}} \in \{0, 1\}^{|\mathbf{k}| \times m}$ extracting
coordinates indexed by $\mathbf{k}$. -/
def coordSelector {m : ℕ} (k : Finset (Fin m)) : Matrix k (Fin m) ℝ :=
  Matrix.of fun (i : k) (j : Fin m) ↦ if i.1 = j then 1 else 0

theorem coordSelector_def {m : ℕ} (k : Finset (Fin m)) :
    coordSelector k = Matrix.of fun (i : k) (j : Fin m) ↦ if i.1 = j then 1 else 0 := by rfl

@[simp] theorem coordSelector_apply {m : ℕ} (k : Finset (Fin m)) (i : k) (j : Fin m) :
    coordSelector k i j = if i.1 = j then 1 else 0 := by rfl

private lemma coordSelector_mul_matrix {m : ℕ} (k : Finset (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) :
    coordSelector k * W = W.submatrix Subtype.val id := by ext i j; simp [Matrix.mul_apply]

/-- Coordinate projector $P_{\mathbf{k}} = S_{\mathbf{k}}^\top S_{\mathbf{k}}$ onto coordinates
indexed by $\mathbf{k}$. -/
def coordProjector {m : ℕ} (k : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  (coordSelector k)ᵀ * coordSelector k

theorem coordProjector_def {m : ℕ} (k : Finset (Fin m)) :
    coordProjector k = (coordSelector k)ᵀ * coordSelector k := by rfl

@[simp] theorem coordProjector_apply {m : ℕ} (k : Finset (Fin m)) (i j : Fin m) :
    coordProjector k i j = if i = j ∧ i ∈ k then 1 else 0 := by
  rw [coordProjector_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, coordSelector_apply]
  rw [Finset.sum_coe_sort k (fun l ↦ (if l = i then (1 : ℝ) else 0) * if l = j then 1 else 0)]
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ k
    · rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [hli]) (fun h ↦ False.elim (h hi))]
      simp [hi]
    · rw [Finset.sum_eq_zero (fun l hl ↦ by have hne : l ≠ i := fun h ↦ hi (h ▸ hl); simp [hne])]
      simp [hi]
  · rw [Finset.sum_eq_zero (fun l _ ↦ by by_cases hli : l = i <;> simp [hli, hij])]; simp [hij]

private lemma coordProjector_eq_diagonal {m : ℕ} (k : Finset (Fin m)) :
    coordProjector k = Matrix.diagonal fun i : Fin m ↦ if i ∈ k then 1 else 0 := by
  ext i j; rw [coordProjector_apply, Matrix.diagonal_apply]
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]

/-- `coordProjector k` is symmetric. -/
theorem coordProjector_isSymm {m : ℕ} (k : Finset (Fin m)) : (coordProjector k).IsSymm := by
  rw [coordProjector_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- `coordProjector k` is idempotent. -/
theorem coordProjector_mul_self {m : ℕ} (k : Finset (Fin m)) :
    coordProjector k * coordProjector k = coordProjector k := by
  rw [coordProjector_eq_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> ring

/-- Trace of `coordProjector k` equals $|\mathbf{k}|$. -/
theorem trace_coordProjector {m : ℕ} (k : Finset (Fin m)) :
    (coordProjector k).trace = (k.card : ℝ) := by
  rw [coordProjector_eq_diagonal, Matrix.trace_diagonal]; simp

/-- Matrix rank of `coordProjector k` equals $|\mathbf{k}|$. -/
theorem rank_coordProjector {m : ℕ} (k : Finset (Fin m)) :
    (coordProjector k).rank = k.card := by
  rw [coordProjector_eq_diagonal, Matrix.rank_diagonal]
  have heq : {i : Fin m // (if i ∈ k then (1 : ℝ) else 0) ≠ 0} ≃ {i : Fin m // i ∈ k} :=
    Equiv.subtypeEquivRight fun i ↦ by simp
  rw [Fintype.card_congr heq, Fintype.card_coe]

/-- Sandwiching $F$ by `coordSelector k` recovers the principal submatrix `principalBlock F k`. -/
theorem coordSelector_mul_mul_transpose {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ)
    (k : Finset (Fin m)) : coordSelector k * F * (coordSelector k)ᵀ = principalBlock F k := by
  ext i j; simp [Matrix.mul_apply]

/-- Equivalent expressions for $\mathrm{tr}(F_{\mathbf{k}\mathbf{k}})$ in terms of a global
eigendecomposition $F = W \mathrm{diag}(\lambda) W^\top$ and squared column loadings of
$W_{\mathbf{k}} = S_{\mathbf{k}} W$. -/
theorem naive_trace_global_eig {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hF : F = W * Matrix.diagonal lam * Wᵀ) (k : Finset (Fin m)) :
    (principalBlock F k).trace =
        (coordSelector k * W * Matrix.diagonal lam * Wᵀ * (coordSelector k)ᵀ).trace ∧
      (coordSelector k * W * Matrix.diagonal lam * Wᵀ * (coordSelector k)ᵀ).trace =
        (Matrix.diagonal lam * (coordSelector k * W)ᵀ * (coordSelector k * W)).trace ∧
      (Matrix.diagonal lam * (coordSelector k * W)ᵀ * (coordSelector k * W)).trace =
        ∑ i : Fin m, lam i * ∑ j : k, (W j.1 i) ^ 2 := by
  have h1 : (principalBlock F k).trace =
      (coordSelector k * W * Matrix.diagonal lam * Wᵀ * (coordSelector k)ᵀ).trace := by
    rw [← coordSelector_mul_mul_transpose F k, hF]; simp only [Matrix.mul_assoc]
  have h2 : (coordSelector k * W * Matrix.diagonal lam * Wᵀ * (coordSelector k)ᵀ).trace =
      (Matrix.diagonal lam * (coordSelector k * W)ᵀ * (coordSelector k * W)).trace := by
    have hrew : coordSelector k * W * Matrix.diagonal lam * Wᵀ * (coordSelector k)ᵀ =
        (coordSelector k * W) * (Matrix.diagonal lam * (coordSelector k * W)ᵀ) := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hrew, Matrix.trace_mul_comm, Matrix.mul_assoc]
  refine ⟨h1, h2, ?_⟩
  rw [Matrix.mul_assoc, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, coordSelector_mul_matrix, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, sq, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Agnostic trace objective $\mathcal{B}_{\mathrm{Agnostic}}$ as eigenvalue-weighted loading
energy. -/
theorem agnosticObjective_eq_sum_eigenvalue_loading {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hF : F = W * Matrix.diagonal lam * Wᵀ) (k : Finset (Fin m)) :
    agnosticObjective F k = ∑ i : Fin m, lam i * ∑ j : k, (W j.1 i) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := naive_trace_global_eig hF k; rw [agnosticObjective_def, h1, h2, h3]

/-- Trace of $F_{\mathbf{k}\mathbf{k}}$ equals the sum of the eigenvalues of
$F_{\mathbf{k}\mathbf{k}}$. -/
theorem naive_trace_sub_eig {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ} {k : Finset (Fin m)}
    {U : Matrix k k ℝ} {lam_k : k → ℝ} (hU : Uᵀ * U = 1)
    (hFk : principalBlock F k = U * Matrix.diagonal lam_k * Uᵀ) :
    (principalBlock F k).trace = (Matrix.diagonal lam_k).trace ∧
      (Matrix.diagonal lam_k).trace = ∑ j : k, lam_k j :=
  ⟨by rw [hFk, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul],
    Matrix.trace_diagonal lam_k⟩

/-- For axis-aligned eigenvectors ($W = I_m$), $\mathrm{tr}(F_{\mathbf{k}\mathbf{k}}) =
\sum_{i \in \mathbf{k}} \lambda_i$. -/
theorem principalBlock_trace_eq_sum_of_eigenbasis_one {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ}
    (hF : F = (1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal lam *
      (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ)
    (k : Finset (Fin m)) : (principalBlock F k).trace = ∑ i ∈ k, lam i := by
  rw [hF, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.trace]
  simp only [Matrix.diag_apply, principalBlock_apply, Matrix.diagonal_apply, ↓reduceIte]
  exact Finset.sum_coe_sort k lam

/-- Explicit $2 \times 2$ symmetric PSD matrix ($45^\circ$ rotation of $\mathrm{diag}(2, 0)$)
witnessing $\mathrm{tr}(F_{\mathbf{k}\mathbf{k}}) \ne \sum_{i \in \mathbf{k}} \lambda_i$ when
eigenvectors are misaligned with coordinate axes. -/
theorem naive_trace_ne_sum_eigenvalues_witness :
    ∃ (F W : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (k : Finset (Fin 2)),
      F.IsSymm ∧ F.PosSemidef ∧ IsSortedEigenDecomp F W lam ∧
        (principalBlock F k).trace ≠ ∑ i ∈ k, lam i := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![s, -s; s, s]
  let lam : Fin 2 → ℝ := ![2, 0]
  let k : Finset (Fin 2) := {0}
  have hs_sq : s * s = 2⁻¹ := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hFs : F.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [F]
  have hFpsd : F.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hFs, fun v ↦ ?_⟩
    have hq : v ⬝ᵥ (F *ᵥ v) = (v 0 + v 1) ^ 2 := by
      simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [star_trivial, hq]; exact sq_nonneg _
  have hW_orth : Wᵀ * W = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hs_sq]
  have hanti : Antitone lam := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hF_eq : F = W * Matrix.diagonal lam * Wᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [F, W, lam, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      linarith [hs_sq]
  have htr : (principalBlock F k).trace = 1 := by
    have hcard : (Finset.univ : Finset k) = {⟨0, Finset.mem_singleton_self 0⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hx
    rw [Matrix.trace, hcard, Finset.sum_singleton]; simp [F]
  exact ⟨F, W, lam, k, hFs, hFpsd, (isSortedEigenDecomp_iff F W lam).mpr ⟨hW_orth, hanti, hF_eq⟩,
    by rw [htr]; simp [k, lam]⟩

/-! ### Eigen-Subspace Score Truncation and Coordinate Truncation Ky Fan Bound -/

/-- `eigenSubspaceProjector W o` is symmetric for any matrix $W$ and index set $\mathbf{o}$. -/
theorem eigenSubspaceProjector_isSymm {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (o : Finset (Fin m)) : (eigenSubspaceProjector W o).IsSymm := by
  rw [Matrix.IsSymm, eigenSubspaceProjector_def, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma transpose_submatrix_mul_self_of_orthog {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : Wᵀ * W = 1) (o : Finset (Fin m)) :
    (W.submatrix id (Subtype.val : o → Fin m))ᵀ *
      (W.submatrix id (Subtype.val : o → Fin m)) = 1 := by
  ext i j; have h := congr_fun (congr_fun hW i.1) j.1
  rw [Matrix.mul_apply, Matrix.one_apply] at h ⊢
  by_cases hij : i = j
  · subst hij; simpa [Matrix.submatrix_apply] using h
  · have hval : i.1 ≠ j.1 := fun hv ↦ hij (Subtype.ext hv)
    simpa [Matrix.submatrix_apply, hij, hval] using h

/-- `eigenSubspaceProjector W o` is idempotent whenever $W^\top W = I_m$. -/
theorem eigenSubspaceProjector_mul_self {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : Wᵀ * W = 1) (o : Finset (Fin m)) :
    eigenSubspaceProjector W o * eigenSubspaceProjector W o = eigenSubspaceProjector W o := by
  let Wo := W.submatrix id (Subtype.val : o → Fin m)
  change (Wo * Woᵀ) * (Wo * Woᵀ) = Wo * Woᵀ
  calc (Wo * Woᵀ) * (Wo * Woᵀ)
      = Wo * (Woᵀ * Wo) * Woᵀ := by simp only [Matrix.mul_assoc]
    _ = Wo * (1 : Matrix o o ℝ) * Woᵀ := by rw [transpose_submatrix_mul_self_of_orthog hW o]
    _ = Wo * Woᵀ := by rw [Matrix.mul_one]

/-- Complementary eigen-subspace projectors sum to the identity whenever $W^\top W = I_m$. -/
theorem eigenSubspaceProjector_add_compl {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : Wᵀ * W = 1) (o : Finset (Fin m)) :
    eigenSubspaceProjector W o + eigenSubspaceProjector W (oᶜ) = 1 := by
  have hWWt : W * Wᵀ = 1 := mul_eq_one_comm.mp hW
  ext i j
  rw [Matrix.add_apply, eigenSubspaceProjector_apply, eigenSubspaceProjector_apply,
    Finset.sum_coe_sort o (fun l ↦ W i l * W j l),
    Finset.sum_coe_sort (oᶜ) (fun l ↦ W i l * W j l), Finset.sum_add_sum_compl]
  simpa [Matrix.mul_apply] using congr_fun (congr_fun hWWt i) j

private lemma integral_norm_toEuclideanLin_sq_of_symm_idem {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ_symm : Q.IsSymm) (hQ_idem : Q * Q = Q) :
    ∫ ω, ‖Matrix.toEuclideanLin Q (g ω)‖ ^ 2 ∂μ = (Q * scoreOuterMatrix μ g).trace := by
  have hQg : MemLp (fun ω ↦ Matrix.toEuclideanLin Q (g ω)) 2 μ :=
    ((Matrix.toEuclideanLin Q).toContinuousLinearMap).comp_memLp' hg
  rw [← trace_scoreOuterMatrix hQg, Matrix.trace]
  have hdiag : ∀ i : Fin m, scoreOuterMatrix μ (fun ω ↦ Matrix.toEuclideanLin Q (g ω)) i i =
      (Q * scoreOuterMatrix μ g * Qᵀ) i i := fun i ↦ by
    rw [scoreOuterMatrix_apply]
    have hcongr : ∀ ω, Matrix.toEuclideanLin Q (g ω) i * Matrix.toEuclideanLin Q (g ω) i =
        inner ℝ (g ω) (WithLp.toLp 2 (Q i)) ^ 2 := fun ω ↦ by
      rw [PiLp.inner_apply, ← sq]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [integral_congr_ae (Eventually.of_forall hcongr), ← dotProduct_mulVec_scoreOuterMatrix hg]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, scoreOuterMatrix_apply,
      Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have htr_eq : (∑ i : Fin m, scoreOuterMatrix μ (fun ω ↦ Matrix.toEuclideanLin Q (g ω)) i i) =
      (Q * scoreOuterMatrix μ g * Qᵀ).trace := Finset.sum_congr rfl fun i _ ↦ hdiag i
  simp only [Matrix.diag_apply]
  rw [htr_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ_symm.eq, hQ_idem]

private lemma trace_eigenSubspaceProjector_mul {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hdecomp : IsSortedEigenDecomp F W lam) (o : Finset (Fin m)) :
    (eigenSubspaceProjector W o * F).trace = ∑ i ∈ o, lam i := by
  obtain ⟨hW, -, hF⟩ := (isSortedEigenDecomp_iff F W lam).mp hdecomp
  let Wo := W.submatrix id (Subtype.val : o → Fin m)
  have hWoW : Woᵀ * W = coordSelector o := by
    ext a b; simpa [Wo, Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hW a.1) b
  have hprod : Woᵀ * F * Wo = principalBlock (Matrix.diagonal lam) o := by
    have hW_Wo : Wᵀ * Wo = (coordSelector o)ᵀ := by
      rw [← hWoW, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Woᵀ * F * Wo
        = (Woᵀ * W) * Matrix.diagonal lam * (Wᵀ * Wo) := by rw [hF]; simp only [Matrix.mul_assoc]
      _ = principalBlock (Matrix.diagonal lam) o := by
          rw [hWoW, hW_Wo, coordSelector_mul_mul_transpose]
  calc (eigenSubspaceProjector W o * F).trace
      = (Wo * (Woᵀ * F)).trace := by rw [eigenSubspaceProjector_def, Matrix.mul_assoc]
    _ = (Woᵀ * F * Wo).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ i ∈ o, lam i := by
        rw [hprod, Matrix.trace]
        simp only [Matrix.diag_apply, principalBlock_apply, Matrix.diagonal_apply, ↓reduceIte]
        exact Finset.sum_coe_sort o lam

/-- Expected squared norm of the score residual $(I - P_{\mathbf{o}}) g$ equals both
$\mathrm{tr}((I - P_{\mathbf{o}}) F)$ and $\sum_{i \notin \mathbf{o}} \lambda_i$. -/
theorem eig_subspace_score_trunc {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
    {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) {W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hdecomp : IsSortedEigenDecomp (scoreOuterMatrix μ g) W lam) (o : Finset (Fin m)) :
    ∫ ω, ‖Matrix.toEuclideanLin (1 - eigenSubspaceProjector W o) (g ω)‖ ^ 2 ∂μ =
        ((1 - eigenSubspaceProjector W o) * scoreOuterMatrix μ g).trace ∧
      ((1 - eigenSubspaceProjector W o) * scoreOuterMatrix μ g).trace = ∑ i ∈ oᶜ, lam i := by
  have hW : Wᵀ * W = 1 := (isSortedEigenDecomp_iff _ W lam |>.mp hdecomp).1
  have hcompl : 1 - eigenSubspaceProjector W o = eigenSubspaceProjector W (oᶜ) :=
    sub_eq_of_eq_add' (eigenSubspaceProjector_add_compl hW o).symm
  exact ⟨hcompl ▸ integral_norm_toEuclideanLin_sq_of_symm_idem hg
    (eigenSubspaceProjector_isSymm W (oᶜ)) (eigenSubspaceProjector_mul_self hW (oᶜ)),
    by rw [hcompl, trace_eigenSubspaceProjector_mul hdecomp (oᶜ)]⟩

namespace HiddenParamMDP

/-- Trajectory score residual identity for a hidden-parameter MDP under eigenspace projection
onto $\mathbf{o}$. -/
theorem eig_subspace_trajScore_trunc {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m} {t : ℕ}
    {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    (hg : MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ))
    {W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hdecomp : IsSortedEigenDecomp (M.trajFIM t π φ) W lam) (o : Finset (Fin m)) :
    ∫ τ, ‖Matrix.toEuclideanLin (1 - eigenSubspaceProjector W o) (M.trajScore t π τ φ)‖ ^ 2
        ∂(M.trajMeasure t π φ) =
        ((1 - eigenSubspaceProjector W o) * M.trajFIM t π φ).trace ∧
      ((1 - eigenSubspaceProjector W o) * M.trajFIM t π φ).trace = ∑ i ∈ oᶜ, lam i := by
  rw [trajFIM_def] at hdecomp ⊢; exact eig_subspace_score_trunc hg hdecomp o

end HiddenParamMDP

private lemma isSymm_idem_one_sub {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hPsym : P.IsSymm) (hPidem : P * P = P) : (1 - P).IsSymm ∧ (1 - P) * (1 - P) = 1 - P :=
  ⟨Matrix.isSymm_one.sub hPsym, by
    rw [mul_sub, sub_mul, sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hPidem,
      sub_self, sub_zero]⟩

private lemma diag_nonneg_of_isSymm_idem {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQsym : Q.IsSymm) (hQidem : Q * Q = Q) (i : Fin m) : 0 ≤ Q i i := by
  rw [← hQidem, Matrix.mul_apply]; refine Finset.sum_nonneg fun j _ ↦ ?_
  have hji : Q j i = Q i j := by simpa using congr_fun (congr_fun hQsym.eq i) j
  rw [hji]; exact mul_self_nonneg _

private lemma trace_one_sub_coordProjector_mul {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ)
    (k : Finset (Fin m)) :
    ((1 - coordProjector k) * F).trace = F.trace - (principalBlock F k).trace := by
  have hpk : (coordProjector k * F).trace = (principalBlock F k).trace := by
    rw [coordProjector_def, Matrix.mul_assoc, Matrix.trace_mul_comm,
      coordSelector_mul_mul_transpose]
  rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, hpk]

/-- Expected squared norm of the coordinate-truncated score residual $(I - P_{\mathbf{k}}) g$
equals $\mathrm{tr}((I - P_{\mathbf{k}}) F) = \mathrm{tr}(F) -
\mathrm{tr}(F_{\mathbf{k}\mathbf{k}})$. -/
theorem coord_truncation_residual {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
    {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) (k : Finset (Fin m)) :
    ∫ ω, ‖Matrix.toEuclideanLin (1 - coordProjector k) (g ω)‖ ^ 2 ∂μ =
        ((1 - coordProjector k) * scoreOuterMatrix μ g).trace ∧
      ((1 - coordProjector k) * scoreOuterMatrix μ g).trace =
        (scoreOuterMatrix μ g).trace - (principalBlock (scoreOuterMatrix μ g) k).trace := by
  obtain ⟨hsymm, hidem⟩ := isSymm_idem_one_sub (coordProjector_isSymm k) (coordProjector_mul_self k)
  exact ⟨integral_norm_toEuclideanLin_sq_of_symm_idem hg hsymm hidem,
    trace_one_sub_coordProjector_mul (scoreOuterMatrix μ g) k⟩

/-- Every real symmetric idempotent matrix has trace equal to its matrix rank. -/
theorem trace_eq_rank_of_isSymm_idempotent {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hPsym : P.IsSymm) (hPidem : P * P = P) : P.trace = (P.rank : ℝ) := by
  obtain ⟨U, ev, hdecomp⟩ := exists_isSortedEigenDecomp_of_isSymm hPsym
  have hUUt : U * Uᵀ = 1 := hdecomp.mul_transpose_self
  obtain ⟨hUtU, -, hP⟩ := (isSortedEigenDecomp_iff P U ev).mp hdecomp
  have hdiag_P : Uᵀ * P * U = Matrix.diagonal ev := by
    calc Uᵀ * P * U
        = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by rw [hP]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ev := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hev_01 : ∀ i : Fin m, ev i = if ev i ≠ 0 then 1 else 0 := fun i ↦ by
    have hsq : Matrix.diagonal ev * Matrix.diagonal ev = Matrix.diagonal ev := by
      calc Matrix.diagonal ev * Matrix.diagonal ev
          = Uᵀ * (P * (U * Uᵀ) * P) * U := by rw [← hdiag_P]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ev := by rw [hUUt, Matrix.mul_one, hPidem, hdiag_P]
    have hidem : ev i * ev i = ev i := by simpa using congr_fun (congr_fun hsq i) i
    by_cases h0 : ev i = 0
    · simp [h0]
    · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
      exact mul_left_cancel₀ h0 (by linarith)
  have hU_det : U.det ≠ 0 := fun h0 ↦ by
    have h1 : (Uᵀ * U).det = 0 := by rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero]
    rw [hUtU, Matrix.det_one] at h1; exact zero_ne_one h1.symm
  have hrank : P.rank = Fintype.card {i : Fin m // ev i ≠ 0} := by
    rw [hP, Matrix.rank_mul_eq_left_of_det_ne_zero Uᵀ _ (by rwa [Matrix.det_transpose]),
      Matrix.rank_mul_eq_right_of_det_ne_zero U _ hU_det, Matrix.rank_diagonal]
  rw [hdecomp.trace_eq_sum, hrank, Finset.sum_congr rfl fun i _ ↦ hev_01 i, Finset.sum_boole,
    Fintype.card_subtype]

private lemma card_filter_val_lt {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.1 < r).card = r := by
  conv_rhs => rw [← Finset.card_fin r]
  exact (Finset.card_bij (fun (j : Fin r) _ ↦ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hr⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)).symm

/-- Ky Fan projector trace bound (trace-budget form): for any sorted eigendecomposition
$F = W \mathrm{diag}(\lambda) W^\top$ and symmetric idempotent $P$ with $\mathrm{tr}(P) = r \le m$,
$\mathrm{tr}(P F) \le \sum_{i < r} \lambda_i$. -/
theorem ky_fan_projector_trace_le_of_trace {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hdecomp : IsSortedEigenDecomp F W lam) {P : Matrix (Fin m) (Fin m) ℝ}
    (hPsym : P.IsSymm) (hPidem : P * P = P) {r : ℕ} (hr : r ≤ m) (htr : P.trace = (r : ℝ)) :
    (P * F).trace ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r), lam i := by
  have hWWt : W * Wᵀ = 1 := hdecomp.mul_transpose_self
  obtain ⟨-, hanti, hF⟩ := (isSortedEigenDecomp_iff F W lam).mp hdecomp
  let Q : Matrix (Fin m) (Fin m) ℝ := Wᵀ * P * W
  have hQsym : Q.IsSymm := by
    rw [Matrix.IsSymm]; dsimp [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPsym.eq,
      Matrix.mul_assoc]
  have hQidem : Q * Q = Q := by
    calc (Wᵀ * P * W) * (Wᵀ * P * W)
        = Wᵀ * (P * (W * Wᵀ) * P) * W := by simp only [Matrix.mul_assoc]
      _ = Wᵀ * P * W := by rw [hWWt, Matrix.mul_one, hPidem]
  have hQ_nonneg : ∀ i : Fin m, 0 ≤ Q i i := diag_nonneg_of_isSymm_idem hQsym hQidem
  have hQ_le_one : ∀ i : Fin m, Q i i ≤ 1 := fun i ↦ by
    obtain ⟨hRsym, hRidem⟩ := isSymm_idem_one_sub hQsym hQidem
    have hRnn := diag_nonneg_of_isSymm_idem hRsym hRidem i
    have hR_eq : (1 - Q) i i = 1 - Q i i := by simp
    linarith
  have hQ_sum : (∑ i : Fin m, Q i i) = (r : ℝ) := by
    change Q.trace = (r : ℝ)
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWWt, Matrix.one_mul, htr]
  have hPF_trace : (P * F).trace = ∑ i : Fin m, Q i i * lam i := by
    have hcyc : (P * F).trace = (Q * Matrix.diagonal lam).trace := by
      calc (P * F).trace
          = ((P * W * Matrix.diagonal lam) * Wᵀ).trace := by rw [hF]; simp only [Matrix.mul_assoc]
        _ = (Q * Matrix.diagonal lam).trace := by
            rw [Matrix.trace_mul_comm]; dsimp [Q]; simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]; simp [Matrix.diag_apply]
  rw [hPF_trace]
  rcases eq_or_lt_of_le hr with hr_eq | hr_lt
  · rw [hr_eq] at hQ_sum ⊢
    have hfilter : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by ext i; simp
    have hsum_compl : (∑ i : Fin m, (1 - Q i i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hQ_sum, sub_self]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hQ_le_one i)).mp
      hsum_compl
    rw [hfilter]; refine le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hQi : Q i i = 1 := by linarith [hall_zero i hi]
    rw [hQi, one_mul]
  · let S := Finset.univ.filter fun i : Fin m ↦ i.1 < r
    let μ_val := lam ⟨r, hr_lt⟩
    have hsum_le : (∑ i : Fin m, Q i i * (lam i - μ_val)) ≤
        ∑ i : Fin m, (if i ∈ S then (1 : ℝ) else 0) * (lam i - μ_val) :=
      Finset.sum_le_sum fun i _ ↦ by
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, one_mul]
          exact mul_le_of_le_one_left
            (sub_nonneg.mpr (hanti (Fin.le_def.mpr (Nat.le_of_lt (Finset.mem_filter.mp hi).2))))
            (hQ_le_one i)
        · simp only [hi, ↓reduceIte, zero_mul]
          have hnot : ¬ i.1 < r := fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
          exact mul_nonpos_of_nonneg_of_nonpos (hQ_nonneg i)
            (sub_nonpos.mpr (hanti (Fin.le_def.mpr (Nat.not_lt.mp hnot))))
    have hlhs : (∑ i : Fin m, Q i i * (lam i - μ_val)) =
        (∑ i : Fin m, Q i i * lam i) - (r : ℝ) * μ_val := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hQ_sum]
    have hrhs : (∑ i : Fin m, (if i ∈ S then (1 : ℝ) else 0) * (lam i - μ_val)) =
        (∑ i ∈ S, lam i) - (r : ℝ) * μ_val := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp [S]; rw [card_filter_val_lt hr]
    linarith

/-- Ky Fan projector trace bound: for any sorted eigendecomposition
$F = W \mathrm{diag}(\lambda) W^\top$ and any rank-$r$ orthogonal projector $P$,
$\mathrm{tr}(P F) \le \sum_{i < r} \lambda_i$. -/
theorem ky_fan_projector_trace_le {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hdecomp : IsSortedEigenDecomp F W lam) {P : Matrix (Fin m) (Fin m) ℝ}
    (hPsym : P.IsSymm) (hPidem : P * P = P) {r : ℕ} (hrank : P.rank = r) :
    (P * F).trace ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r), lam i :=
  ky_fan_projector_trace_le_of_trace hdecomp hPsym hPidem (hrank ▸ Matrix.rank_le_width P)
    (by rw [trace_eq_rank_of_isSymm_idempotent hPsym hPidem, hrank])

/-- Coordinate-truncated residual trace dominates the tail sum of the smallest $m - |\mathbf{k}|$
eigenvalues: $\sum_{i \ge |\mathbf{k}|} \lambda_i \le \mathrm{tr}((I - P_{\mathbf{k}}) F)$. -/
theorem coord_truncation_ge_tail_sum {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hdecomp : IsSortedEigenDecomp F W lam) (k : Finset (Fin m)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.card ≤ i.1), lam i ≤
      ((1 - coordProjector k) * F).trace := by
  have hky := ky_fan_projector_trace_le hdecomp (coordProjector_isSymm k)
    (coordProjector_mul_self k) (rank_coordProjector k)
  have hpk : (coordProjector k * F).trace = (principalBlock F k).trace := by
    rw [coordProjector_def, Matrix.mul_assoc, Matrix.trace_mul_comm,
      coordSelector_mul_mul_transpose]
  have hpart : (∑ i : Fin m, lam i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k.card), lam i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k.card ≤ i.1), lam i := by
    have hcompl : (Finset.univ.filter fun i : Fin m ↦ i.1 < k.card)ᶜ =
        Finset.univ.filter fun i : Fin m ↦ k.card ≤ i.1 := by ext i; simp
    rw [← hcompl, Finset.sum_add_sum_compl]
  rw [trace_one_sub_coordProjector_mul, hdecomp.trace_eq_sum, hpart, ← hpk]; linarith

end Papers.arxiv_2605_12084

end
