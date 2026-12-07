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

public import Papers.arxiv_2609_24638.ResolventDecay

/-!
# Spectral Eigenbasis, Walk Vanishing, and Resolvent Column Estimates

This module collects graph-walk power vanishing lemmas, eigenbasis representation identities for
real Hermitian matrices and their resolvents, diagonal resolvent estimates, and Hermitian
column-norm bounds supporting Proposition 4.7 (`prop:block_decay`) of Bergermann, Gravili,
Simoncini, and Stoll (*Edge-based Katz centralities for spatio-temporal multiplex networks*,
`arXiv:2609.24638v2`), verified under standard Lean axioms.

## Main declarations

* `isHermitian_symm`: entrywise symmetry `M u w = M w u` for real Hermitian matrices.
* `pow_entry_eq_zero_of_not_reachable`, `pow_entry_eq_zero_of_lt_dist`: matrix-power entry
  vanishing below graph distance or between unreachable vertices.
* `repr_mulVec_of_isHermitian`, `repr_pow_mulVec_of_isHermitian`, `repr_resolvent_mulVec`:
  orthonormal eigenbasis coordinates for `H *ᵥ v`, `(H ^ m) *ᵥ v`, and `resolvent A *ᵥ v`.
* `dotProduct_eq_sum_repr`, `euclidNorm_sq_eq_sum_repr_sq`, `resolvent_diag_eq_sum`: Parseval
  identities and the spectral expansion of diagonal resolvent entries `K(A)_{j,j}`.
* `resUnitVec`, `resUnitVec_def`, `resUnitVec_apply`: normalized resolvent column vector
  `v_j = K(A) e_j / √(K(A)_{j,j})` and its entrywise formula.
* `one_half_le_resolvent_diag`, `resolvent_diag_le`, `euclidNorm_resUnitVec_sq_le`,
  `euclidNorm_resUnitVec_le`: diagonal resolvent bounds `1 / 2 ≤ K(A)_{j,j} ≤ 1 / (1 - c_α)` and
  Euclidean norm bounds `‖v_j‖₂ ≤ 1 / √(1 - c_α)`.
* `euclidNorm_adjCol_le_cα_of_hermitian`, `abs_entry_le_cα_of_hermitian`,
  `sq_euclidNorm_adjCol_le`: spectral and degree-based column-norm estimates.

## Source correspondence

* **Section 4, Lemma 4.5 & Proposition 4.7** (`lem:lemma2`, `prop:block_decay`,
  `main.tex:476-535`): walk vanishing, eigenbasis coordinates, diagonal bounds, normalized
  resolvent columns `resUnitVec`, and Hermitian/degree column-norm estimates.
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section SpectralWalkLemmas

/-- A real Hermitian matrix is symmetric entrywise: `M u w = M w u`. -/
lemma isHermitian_symm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u w : ι) :
    M u w = M w u := by
  have hh := congrFun (congrFun hM w) u
  simpa only [Matrix.conjTranspose_apply, star_trivial] using hh

/-- Matrix-power entries `(H ^ k) i j` vanish when `i` and `j` are not graph-reachable,
provided off-diagonal entries of `H` are supported on edges of `G`. -/
lemma pow_entry_eq_zero_of_not_reachable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {H : Matrix ι ι ℝ} (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → H u v = 0)
    (k : ℕ) {i j : ι} (hreach : ¬G.Reachable i j) : (H ^ k) i j = 0 := by
  induction k generalizing i with
  | zero =>
    have hij : i ≠ j := fun h ↦ hreach (h ▸ SimpleGraph.Reachable.refl i)
    simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hiu : i = u
    · subst hiu; rw [ih hreach, mul_zero]
    · by_cases hadj : G.Adj i u
      · rw [ih (fun hu ↦ hreach ((SimpleGraph.Adj.reachable hadj).trans hu)), mul_zero]
      · rw [hsupp i u hiu hadj, zero_mul]

/-- Matrix-power entries `(H ^ k) i j` vanish for `k < G.dist i j` when `i` and `j` are
reachable and off-diagonal entries of `H` are supported on edges of `G`. -/
lemma pow_entry_eq_zero_of_lt_dist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {H : Matrix ι ι ℝ} (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → H u v = 0)
    (k : ℕ) {i j : ι} (hreach : G.Reachable i j) (hk : k < G.dist i j) : (H ^ k) i j = 0 := by
  induction k generalizing i with
  | zero =>
    have hij : i ≠ j := fun h ↦ by subst h; simp at hk
    simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hiu : i = u
    · subst hiu; rw [ih hreach (Nat.lt_of_succ_lt hk), mul_zero]
    · by_cases hadj : G.Adj i u
      · have hureach : G.Reachable u j := (SimpleGraph.Adj.reachable hadj).symm.trans hreach
        have htri : G.dist i j ≤ 1 + G.dist u j := by
          have hle := (SimpleGraph.Adj.reachable hadj).dist_triangle_left j
          have hd1 : G.dist i u ≤ 1 := by simpa using G.dist_le (SimpleGraph.Adj.toWalk hadj)
          omega
        rw [ih hureach (by omega), mul_zero]
      · rw [hsupp i u hiu hadj, zero_mul]

/-- Eigenbasis coordinates of `H *ᵥ v` multiply those of `v` by the eigenvalue `hH.eigenvalues k`.
-/
lemma repr_mulVec_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (v : ι → ℝ) (k : ι) :
    hH.eigenvectorBasis.repr (WithLp.toLp 2 (H *ᵥ v)) k =
      hH.eigenvalues k * hH.eigenvectorBasis.repr (WithLp.toLp 2 v) k := by
  set b := hH.eigenvectorBasis
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  calc ∑ u : ι, (H *ᵥ v) u * (b k).ofLp u
      = ∑ w : ι, v w * (H *ᵥ (b k).ofLp) w := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        rw [isHermitian_symm hH u w]; ring
    _ = hH.eigenvalues k * ∑ w : ι, v w * (b k).ofLp w := by
        rw [hH.mulVec_eigenvectorBasis k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Eigenbasis coordinates of `(H ^ m) *ᵥ v` scale those of `v` by `hH.eigenvalues k ^ m`. -/
lemma repr_pow_mulVec_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (m : ℕ) (v : ι → ℝ) (k : ι) :
    hH.eigenvectorBasis.repr (WithLp.toLp 2 ((H ^ m) *ᵥ v)) k =
      hH.eigenvalues k ^ m * hH.eigenvectorBasis.repr (WithLp.toLp 2 v) k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, repr_mulVec_of_isHermitian hH, ih, pow_succ', mul_assoc]

/-- Eigenbasis coordinates of `resolvent A *ᵥ v` in the eigenbasis of `1 - A`. -/
lemma repr_resolvent_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (v : ι → ℝ) (k : ι) :
    (Matrix.isHermitian_one.sub hA).eigenvectorBasis.repr (WithLp.toLp 2 (resolvent A *ᵥ v)) k =
      ((Matrix.isHermitian_one.sub hA).eigenvalues k)⁻¹ *
        (Matrix.isHermitian_one.sub hA).eigenvectorBasis.repr (WithLp.toLp 2 v) k := by
  let hH := Matrix.isHermitian_one.sub hA
  have hunit := resolvent_isUnit_of_eigenvalues_Icc hA hc1 hspec
  have hdet : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (1 - A) *ᵥ (resolvent A *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, resolvent_def, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hrep := repr_mulVec_of_isHermitian hH (resolvent A *ᵥ v) k
  rw [hmul] at hrep
  have hk_pos : 0 < hH.eigenvalues k :=
    lt_of_lt_of_le (sub_pos.mpr hc1) (eigenvalues_one_sub_mem_Icc hA hspec k).1
  rw [hrep, inv_mul_cancel_left₀ (ne_of_gt hk_pos)]

/-- Parseval identity for dot products in an orthonormal basis of `EuclideanSpace ℝ ι`. -/
lemma dotProduct_eq_sum_repr {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (u v : ι → ℝ) :
    u ⬝ᵥ v = ∑ k : ι, b.repr (WithLp.toLp 2 u) k * b.repr (WithLp.toLp 2 v) k := by
  have hmap : inner ℝ (b.repr (WithLp.toLp 2 u)) (b.repr (WithLp.toLp 2 v)) =
      inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := b.repr.inner_map_map _ _
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hmap
  simpa only [star_trivial, dotProduct, mul_comm] using hmap.symm

/-- Parseval identity for squared Euclidean norms in an orthonormal basis. -/
lemma euclidNorm_sq_eq_sum_repr_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (v : ι → ℝ) :
    euclidNorm v ^ 2 = ∑ k : ι, b.repr (WithLp.toLp 2 v) k ^ 2 := by
  have h := b.repr.norm_map (WithLp.toLp 2 v)
  have hv : euclidNorm v = ‖WithLp.toLp 2 v‖ := by
    rw [euclidNorm_def, EuclideanSpace.norm_eq]; simp
  rw [← hv] at h
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm

/-- Spectral expansion of a diagonal resolvent entry `K(A)_{j,j}`. -/
lemma resolvent_diag_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (j : ι) :
    resolvent A j j =
      ∑ k : ι, ((Matrix.isHermitian_one.sub hA).eigenvalues k)⁻¹ *
        ((Matrix.isHermitian_one.sub hA).eigenvectorBasis.repr
          (WithLp.toLp 2 (basisVec j)) k) ^ 2 := by
  have hdot : basisVec j ⬝ᵥ (resolvent A *ᵥ basisVec j) = resolvent A j j := by
    simp [Matrix.mulVec, dotProduct, basisVec_apply]
  rw [← hdot, dotProduct_eq_sum_repr (Matrix.isHermitian_one.sub hA).eigenvectorBasis]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [repr_resolvent_mulVec hA hc1 hspec]; ring

/-- Normalized resolvent column vector `v_j = K(A) e_j / √(K(A)_{j,j})`. -/
noncomputable def resUnitVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j : ι) : ι → ℝ :=
  (1 / Real.sqrt (resolvent A j j)) • (resolvent A *ᵥ basisVec j)

/-- Unapplied representation `resUnitVec A j = (1 / √(K(A)_{j,j})) • (K(A) *ᵥ e_j)`. -/
lemma resUnitVec_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j : ι) :
    resUnitVec A j = (1 / Real.sqrt (resolvent A j j)) • (resolvent A *ᵥ basisVec j) := by
  unfold resUnitVec
  rfl

/-- Entrywise formula `resUnitVec A j u = (1 / √(K(A)_{j,j})) * K(A)_{u,j}`. -/
@[simp] lemma resUnitVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j u : ι) :
    resUnitVec A j u = (1 / Real.sqrt (resolvent A j j)) * resolvent A u j := by
  simp [resUnitVec, Matrix.mulVec, dotProduct, basisVec_apply]

/-- Lower bound `1 / 2 ≤ K(A)_{j,j}` on diagonal entries of the resolvent `K(A) = (I - A)⁻¹`
when `A` is Hermitian with eigenvalues in `[-c_α, c_α]` (`c_α < 1`). -/
lemma one_half_le_resolvent_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (j : ι) :
    1 / 2 ≤ resolvent A j j := by
  have h := abs_resolvent_sub_one_entry_le hA hc1 hspec j j
  rw [Matrix.sub_apply, Matrix.one_apply_eq] at h
  have hsq := sq_le_sq.mpr h
  linarith

/-- Upper bound `K(A)_{j,j} ≤ 1 / (1 - c_α)` on diagonal entries of the resolvent
`K(A) = (I - A)⁻¹` when `A` is Hermitian with eigenvalues in `[-c_α, c_α]` (`c_α < 1`). -/
lemma resolvent_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (j : ι) :
    resolvent A j j ≤ 1 / (1 - cα) := by
  have ha : 0 < 1 - cα := sub_pos.mpr hc1
  let hH := Matrix.isHermitian_one.sub hA
  rw [resolvent_diag_eq_sum hA hc1 hspec j]
  have hsum : ∑ k : ι, (hH.eigenvalues k)⁻¹ *
      (hH.eigenvectorBasis.repr (WithLp.toLp 2 (basisVec j)) k) ^ 2 ≤
      ∑ k : ι, (1 / (1 - cα)) *
        (hH.eigenvectorBasis.repr (WithLp.toLp 2 (basisVec j)) k) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := (eigenvalues_one_sub_mem_Icc hA hspec k).1
    exact mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ ha hk) (sq_nonneg _)
  refine le_trans hsum ?_
  rw [← Finset.mul_sum, ← euclidNorm_sq_eq_sum_repr_sq hH.eigenvectorBasis]
  have hb : euclidNorm (basisVec j) = 1 := by rw [euclidNorm_def]; simp [basisVec_apply]
  rw [hb, one_pow, mul_one]

/-- Squared Euclidean norm bound `‖v_j‖₂² ≤ 1 / (1 - c_α)` for the normalized resolvent vector
`v_j = resUnitVec A j`. -/
lemma euclidNorm_resUnitVec_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (j : ι) :
    euclidNorm (resUnitVec A j) ^ 2 ≤ 1 / (1 - cα) := by
  have ha : 0 < 1 - cα := sub_pos.mpr hc1
  have hdiag_pos : 0 < resolvent A j j := lt_of_lt_of_le (by norm_num)
    (one_half_le_resolvent_diag hA hc1 hspec j)
  let hH := Matrix.isHermitian_one.sub hA
  let b := hH.eigenvectorBasis
  have hnorm_sq : euclidNorm (resolvent A *ᵥ basisVec j) ^ 2 ≤
      (1 / (1 - cα)) * resolvent A j j := by
    rw [euclidNorm_sq_eq_sum_repr_sq b, resolvent_diag_eq_sum hA hc1 hspec j, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [repr_resolvent_mulVec hA hc1 hspec]
    have hk_ge : 1 - cα ≤ hH.eigenvalues k := (eigenvalues_one_sub_mem_Icc hA hspec k).1
    have hk_pos : 0 < hH.eigenvalues k := lt_of_lt_of_le ha hk_ge
    have hk_inv : (hH.eigenvalues k)⁻¹ ≤ 1 / (1 - cα) := by rw [one_div]; exact inv_anti₀ ha hk_ge
    calc ((hH.eigenvalues k)⁻¹ * b.repr (WithLp.toLp 2 (basisVec j)) k) ^ 2
        = (hH.eigenvalues k)⁻¹ * ((hH.eigenvalues k)⁻¹ *
            b.repr (WithLp.toLp 2 (basisVec j)) k ^ 2) := by ring
      _ ≤ (1 / (1 - cα)) * ((hH.eigenvalues k)⁻¹ *
            b.repr (WithLp.toLp 2 (basisVec j)) k ^ 2) :=
          mul_le_mul_of_nonneg_right hk_inv (mul_nonneg (inv_nonneg.mpr (le_of_lt hk_pos))
            (sq_nonneg _))
  rw [resUnitVec, euclidNorm_smul, mul_pow, abs_of_nonneg (by positivity), one_div, inv_pow,
    Real.sq_sqrt (le_of_lt hdiag_pos)]
  calc (resolvent A j j)⁻¹ * euclidNorm (resolvent A *ᵥ basisVec j) ^ 2
      ≤ (resolvent A j j)⁻¹ * ((1 / (1 - cα)) * resolvent A j j) :=
        mul_le_mul_of_nonneg_left hnorm_sq (inv_nonneg.mpr (le_of_lt hdiag_pos))
    _ = 1 / (1 - cα) := by field_simp [ne_of_gt hdiag_pos]

/-- Euclidean norm bound `‖v_j‖₂ ≤ 1 / √(1 - c_α)` for the normalized resolvent vector
`v_j = resUnitVec A j`. -/
lemma euclidNorm_resUnitVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (j : ι) :
    euclidNorm (resUnitVec A j) ≤ 1 / Real.sqrt (1 - cα) := by
  have h := Real.le_sqrt_of_sq_le (euclidNorm_resUnitVec_sq_le hA hc1 hspec j)
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at h

/-- Euclidean column-norm bound `‖B e_i‖₂ ≤ c_α` for a Hermitian matrix `B` with eigenvalues in
`[-c_α, c_α]`. -/
lemma euclidNorm_adjCol_le_cα_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {cα : ℝ} (hc0 : 0 ≤ cα)
    (hspec : ∀ k : ι, hB.eigenvalues k ∈ Set.Icc (-cα) cα) (i : ι) :
    euclidNorm (adjCol B i) ≤ cα := by
  let b := hB.eigenvectorBasis
  have hsq : euclidNorm (adjCol B i) ^ 2 ≤ cα ^ 2 := by
    rw [euclidNorm_sq_eq_sum_repr_sq b, adjCol_def]
    have hle : ∑ k : ι, b.repr (WithLp.toLp 2 (B *ᵥ basisVec i)) k ^ 2 ≤
        ∑ k : ι, cα ^ 2 * b.repr (WithLp.toLp 2 (basisVec i)) k ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [repr_mulVec_of_isHermitian hB, mul_pow]
      have hk := hspec k; rw [Set.mem_Icc] at hk
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    refine le_trans hle ?_
    rw [← Finset.mul_sum, ← euclidNorm_sq_eq_sum_repr_sq b]
    have hb : euclidNorm (basisVec i) = 1 := by rw [euclidNorm_def]; simp [basisVec_apply]
    rw [hb, one_pow, mul_one]
  nlinarith [euclidNorm_nonneg (adjCol B i)]

/-- Entrywise bound `|B u i| ≤ c_α` for a Hermitian matrix `B` with eigenvalues in
`[-c_α, c_α]`. -/
lemma abs_entry_le_cα_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {cα : ℝ} (hc0 : 0 ≤ cα)
    (hspec : ∀ k : ι, hB.eigenvalues k ∈ Set.Icc (-cα) cα) (u i : ι) :
    |B u i| ≤ cα := by
  have hle := abs_apply_le_euclidNorm (adjCol B i) u
  rw [adjCol_apply] at hle
  exact le_trans hle (euclidNorm_adjCol_le_cα_of_hermitian hB hc0 hspec i)

/-- Degree-based squared Euclidean column-norm bound `‖B e_i‖₂² ≤ α g_max` for a zero-diagonal
graph-supported matrix `B` with `|B u v| ≤ min α 1`. -/
lemma sq_euclidNorm_adjCol_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {B : Matrix ι ι ℝ} {α : ℝ}
    (hB_diag : ∀ u : ι, B u u = 0)
    (hB_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → B u v = 0)
    (hB_entry : ∀ u v : ι, |B u v| ≤ α) (hB_le1 : ∀ u v : ι, |B u v| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) (i : ι) :
    euclidNorm (adjCol B i) ^ 2 ≤ α * (gmax : ℝ) := by
  rw [euclidNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsub : ∑ u : ι, adjCol B i u ^ 2 = ∑ u ∈ G.neighborFinset i, B u i ^ 2 := by
    simp_rw [adjCol_apply]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] at hu
    by_cases hui : u = i
    · subst hui; simp [hB_diag u]
    · simp [hB_supp u i hui hu]
  rw [hsub]
  calc ∑ u ∈ G.neighborFinset i, B u i ^ 2
      ≤ ∑ _u ∈ G.neighborFinset i, α := Finset.sum_le_sum fun u _ ↦ by
        rw [← sq_abs]
        calc |B u i| ^ 2 = |B u i| * |B u i| := sq _
          _ ≤ α * 1 := mul_le_mul (hB_entry u i) (hB_le1 u i) (abs_nonneg _)
              (le_trans (abs_nonneg _) (hB_entry u i))
          _ = α := mul_one α
    _ = ((G.neighborFinset i).card : ℝ) * α := by simp
    _ ≤ (gmax : ℝ) * α := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg i))
        (le_trans (abs_nonneg (B i i)) (hB_entry i i))
    _ = α * (gmax : ℝ) := mul_comm _ _

end SpectralWalkLemmas

end Papers.arxiv_2609_24638
