module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Ryan O'Loughlin,
   "Sharp spectral constants for scaled $q$-numerical ranges", arXiv:2608.09866 (v1),
   https://arxiv.org/abs/2608.09866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ScaledQRange
public import Papers.arxiv_2608_09866.Basic

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Scaled $q$-Numerical Ranges and the Similarity Envelope Theorem

This module formalizes Section 2 of `arXiv:2608.09866v1` (*Sharp spectral constants for
scaled $q$-numerical ranges*, by Mohamed Amine Aouichaoui and Ryan O'Loughlin):

1. **Phase invariance and strict interior nesting**:
   `prop_nesting_part1`, `prop_nesting_part2_subset`, `prop_nesting_part2_interior`, and
   `prop_nesting_part3` establish $\Omega_q(A) = \Omega_{|q|}(A)$, non-strict and non-scalar
   strict interior inclusion $\Omega_t(A) \subseteq \mathrm{int}(\Omega_r(A))$ for
   $0 < r < t \le 1$, and $\sigma(A) \subseteq \mathrm{int}(\Omega_r(A)) \iff A \notin
   \mathbb{C} I$.
2. **Kantorovich inequality (Eq. (2.5))**: `kantorovich_posDef` and
   `mul_norm_toEuclideanLin_inv_conjTranspose_le` prove
   $\|S u\| \, \|S^{-*} u\| \le \frac{1}{2}(\kappa(S) + \kappa(S)^{-1})$ for unit vectors $u$.
3. **Similarity envelope theorem**: `thm_similarity_envelope`
   proves the exact identity
   $\Omega_{\eta(\gamma)}(A) = \bigcup_{\kappa(S) \le \gamma} W(S^{-1} A S)$ for $\gamma \ge 1$.
4. **Inverse threshold and compact interior containment**:
   `cor_similarity_interior_part1` and `cor_similarity_interior_part2` characterize
   $\Omega_r(A)$ via $\kappa(S) \le \chi(r)$ and prove $W(S^{-1} A S) \Subset
   \mathrm{int}(\Omega_r(A))$ whenever $\kappa(S) < \chi(r)$ and $A$ is not scalar.

## Main declarations

- `prop_nesting_part1`, `prop_nesting_part2_subset`, `prop_nesting_part2_interior`,
  `prop_nesting_part3`.
- `kantorovich_posDef`, `one_le_mul_norm_toEuclideanLin_inv_conjTranspose`,
  `mul_norm_toEuclideanLin_inv_conjTranspose_le`.
- `exists_unit_basis_two_vectors`, `exists_posDef_with_eigenbasis`,
  `exists_posDef_condNumber_eq_and_inner_eq`, `thm_similarity_envelope`.
- `cor_similarity_interior_part1`, `cor_similarity_interior_part2`.

## Source correspondence

- `sharp_similarity_transfer_scaled_q_numerical_ranges.tex` (`arXiv:2608.09866v1`), Section 2:
  - Proposition 2.1 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:195-213`):
    `prop_nesting_part1`, `prop_nesting_part2_subset`, `prop_nesting_part2_interior`,
    `prop_nesting_part3`.
  - Eq. (2.5) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:325-329`):
    `kantorovich_posDef`, `mul_norm_toEuclideanLin_inv_conjTranspose_le`.
  - Theorem 2.2 / Eq. (2.2) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:283-295`):
    `thm_similarity_envelope`.
  - Corollary 2.3 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:398-417`):
    `cor_similarity_interior_part1`, `cor_similarity_interior_part2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2608_09866

/-! ### 1. Phase Reduction and Nesting -/

section Nesting

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Phase-rotation invariance of the scaled $q$-numerical range: for $0 < \|q\| \le 1$,
$\Omega_q(A) = \Omega_{\|q\|}(A)$. -/
theorem prop_nesting_part1 {q : ℂ} (hq0 : 0 < ‖q‖) (_hq1 : ‖q‖ ≤ 1) (A : Matrix n n ℂ) :
    A.scaledQNumericalRange q = A.scaledQNumericalRange (‖q‖ : ℂ) :=
  Matrix.scaledQNumericalRange_eq_norm (norm_ne_zero_iff.mp hq0.ne') A

/-- Non-strict nesting of scaled $q$-numerical ranges: for $2 \le \mathrm{card}(n)$ and
$0 < r < t \le 1$, $\Omega_t(A) \subseteq \Omega_r(A)$. -/
theorem prop_nesting_part2_subset (hn : 2 ≤ Fintype.card n) {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (ht : t ≤ 1) (A : Matrix n n ℂ) :
    A.scaledQNumericalRange (t : ℂ) ⊆ A.scaledQNumericalRange (r : ℂ) :=
  Matrix.scaledQNumericalRange_subset_of_le hn hr hrt.le ht A

/-- Strict interior nesting for non-scalar matrices: if $2 \le \mathrm{card}(n)$,
$0 < r < t \le 1$, and $A \notin \mathbb{C} I$, then
$\Omega_t(A) \subseteq \mathrm{int}(\Omega_r(A))$. -/
theorem prop_nesting_part2_interior (hn : 2 ≤ Fintype.card n) {r t : ℝ} (hr : 0 < r)
    (hrt : r < t) (ht : t ≤ 1) {A : Matrix n n ℂ}
    (hns : ¬ ∃ c : ℂ, A = c • (1 : Matrix n n ℂ)) :
    A.scaledQNumericalRange (t : ℂ) ⊆ interior (A.scaledQNumericalRange (r : ℂ)) :=
  Matrix.scaledQNumericalRange_subset_interior_of_lt hn hr hrt ht hns

/-- Spectral interior characterization: for $2 \le \mathrm{card}(n)$ and $0 < r < 1$,
$\sigma(A) \subseteq \mathrm{int}(\Omega_r(A)) \iff A \notin \mathbb{C} I$. -/
theorem prop_nesting_part3 (hn : 2 ≤ Fintype.card n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (A : Matrix n n ℂ) :
    spectrum ℂ A ⊆ interior (A.scaledQNumericalRange (r : ℂ)) ↔
      ¬ ∃ c : ℂ, A = c • (1 : Matrix n n ℂ) :=
  Matrix.spectrum_subset_interior_scaledQNumericalRange_iff hn hr0 hr1 A

end Nesting

/-! ### 2. Kantorovich Inequality and Upper Inclusion in `Theorem 2.2` -/

section Kantorovich

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_conjTranspose_mul_self_re (M : Matrix n n ℂ) (u : EuclideanSpace ℂ n) :
    (⟪u, (Mᴴ * M).toEuclideanLin u⟫_ℂ).re = ‖M.toEuclideanLin u‖ ^ 2 := by
  have h1 : ⟪u, (Mᴴ * M).toEuclideanLin u⟫_ℂ = ⟪M.toEuclideanLin u, M.toEuclideanLin u⟫_ℂ := by
    change ⟪u, (Matrix.toLpLin 2 2 (Mᴴ * M)) u⟫_ℂ =
      ⟪(Matrix.toLpLin 2 2 M) u, (Matrix.toLpLin 2 2 M) u⟫_ℂ
    rw [Matrix.toLpLin_mul, LinearMap.comp_apply]
    change ⟪u, Mᴴ.toEuclideanLin (M.toEuclideanLin u)⟫_ℂ = _
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [h1, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma posDef_conjTranspose_mul_self_of_isUnit {S : Matrix n n ℂ} (hS : IsUnit S.det) :
    (Sᴴ * S).PosDef := by
  have hpsd : (Sᴴ * S).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self S
  have hdet : IsUnit (Sᴴ * S).det := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    exact (IsUnit.map (starRingEnd ℂ) hS).mul hS
  rw [hpsd.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  have hnonneg : 0 ≤ hpsd.isHermitian.eigenvalues i := hpsd.eigenvalues_nonneg i
  have hprod : (Sᴴ * S).det = ∏ j, (hpsd.isHermitian.eigenvalues j : ℂ) :=
    hpsd.isHermitian.det_eq_prod_eigenvalues
  have hne : hpsd.isHermitian.eigenvalues i ≠ 0 := by
    intro h0
    have hdet0 : (Sᴴ * S).det = 0 := by
      rw [hprod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
    exact hdet.ne_zero hdet0
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma conjTranspose_mul_self_inv {S : Matrix n n ℂ} (hS : IsUnit S.det) :
    (Sᴴ * S)⁻¹ = S⁻¹ * (S⁻¹)ᴴ := by
  have hSstar : IsUnit (Sᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact IsUnit.map (starRingEnd ℂ) hS
  refine Matrix.inv_eq_right_inv ?_
  calc (Sᴴ * S) * (S⁻¹ * (S⁻¹)ᴴ) = Sᴴ * (S * S⁻¹) * (S⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
    _ = Sᴴ * (Sᴴ)⁻¹ := by
        rw [Matrix.mul_nonsing_inv S hS, Matrix.mul_one, Matrix.conjTranspose_nonsing_inv]
    _ = 1 := Matrix.mul_nonsing_inv Sᴴ hSstar

private lemma posDef_inner_toEuclideanLin_eq_sum {P : Matrix n n ℂ} (hP : P.PosDef)
    (u : EuclideanSpace ℂ n) :
    (⟪u, P.toEuclideanLin u⟫_ℂ).re =
      ∑ j : n, hP.isHermitian.eigenvalues j *
        ‖hP.isHermitian.eigenvectorBasis.repr u j‖ ^ 2 := by
  let b := hP.isHermitian.eigenvectorBasis
  have hu : ∑ j, b.repr u j • b j = u := b.sum_repr u
  have hinner := hP.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ b.repr u j)
  rw [hu] at hinner
  have hre := congrArg Complex.re hinner
  simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow] using hre

private lemma posDef_inv_inner_toEuclideanLin_eq_sum {P : Matrix n n ℂ} (hP : P.PosDef)
    (u : EuclideanSpace ℂ n) :
    (⟪u, P⁻¹.toEuclideanLin u⟫_ℂ).re =
      ∑ j : n, (hP.isHermitian.eigenvalues j)⁻¹ *
        ‖hP.isHermitian.eigenvectorBasis.repr u j‖ ^ 2 := by
  let b := hP.isHermitian.eigenvectorBasis
  have hu : ∑ j, b.repr u j • b j = u := b.sum_repr u
  have hPinv_eig : ∀ j : n,
      P⁻¹.toEuclideanLin (b j) = (((hP.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ) • b j := by
    intro j
    have heig := hP.isHermitian.toEuclideanLin_eigenvectorBasis j
    have hmul : (P⁻¹ * P).toEuclideanLin (b j) = b j := by
      rw [Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)]
      change (Matrix.toLpLin 2 2 1) (b j) = b j
      rw [Matrix.toLpLin_one, LinearMap.id_apply]
    change (Matrix.toLpLin 2 2 (P⁻¹ * P)) (b j) = b j at hmul
    rw [Matrix.toLpLin_mul, LinearMap.comp_apply] at hmul
    change P⁻¹.toEuclideanLin (P.toEuclideanLin (b j)) = b j at hmul
    rw [heig, map_smul] at hmul
    change (((hP.isHermitian.eigenvalues j : ℝ) : ℂ) • P⁻¹.toEuclideanLin (b j)) = b j at hmul
    calc P⁻¹.toEuclideanLin (b j)
        = (((hP.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ) •
            (((hP.isHermitian.eigenvalues j : ℝ) : ℂ) • P⁻¹.toEuclideanLin (b j)) := by
          rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (hP.eigenvalues_pos j).ne',
            Complex.ofReal_one, one_smul]
      _ = (((hP.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ) • b j := by rw [hmul]
  have hPu : P⁻¹.toEuclideanLin u =
      ∑ j, (b.repr u j * (((hP.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ)) • b j := by
    conv_lhs => rw [← hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hPinv_eig j, smul_smul]
  have hinner : ⟪u, P⁻¹.toEuclideanLin u⟫_ℂ =
      ∑ j, (((hP.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ) *
        ((‖b.repr u j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hPu]
    nth_rw 1 [← hu]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · have hbjj : ⟪b j, b j⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]; norm_num
      rw [inner_smul_left, inner_smul_right, hbjj, mul_one,
        ← mul_assoc, mul_comm (starRingEnd ℂ (b.repr u j)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, mul_comm]
    · intro k _ hkj
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hkj.symm, mul_zero, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hre := congrArg Complex.re hinner
  simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow] using hre

private lemma sum_sq_norm_repr_eq_one {P : Matrix n n ℂ} (hP : P.PosDef)
    {u : EuclideanSpace ℂ n} (hu1 : ‖u‖ = 1) :
    ∑ j : n, ‖hP.isHermitian.eigenvectorBasis.repr u j‖ ^ 2 = 1 := by
  let b := hP.isHermitian.eigenvectorBasis
  have hu : ∑ j, b.repr u j • b j = u := b.sum_repr u
  have hinner : ⟪u, u⟫_ℂ = ∑ j, ((‖b.repr u j‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← hu]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · have hbjj : ⟪b j, b j⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]; norm_num
      rw [inner_smul_left, inner_smul_right, hbjj, mul_one,
        mul_comm (starRingEnd ℂ (b.repr u j)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    · intro k _ hkj
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hkj.symm, mul_zero, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hre := congrArg Complex.re hinner
  rw [inner_self_eq_norm_sq_to_K, hu1] at hre
  simpa [← Complex.ofReal_pow] using hre.symm

/-- **Kantorovich inequality** (Eq. (2.5)): if `P` is positive definite with
eigenvalues in `[m^2, M^2]` (`0 < m ≤ M`) and `‖u‖ = 1`, then
$\langle u, P u \rangle \langle u, P^{-1} u \rangle \le \frac{(M^2 + m^2)^2}{4 M^2 m^2}$. -/
theorem kantorovich_posDef {P : Matrix n n ℂ} (hP : P.PosDef) {m M : ℝ} (hm : 0 < m)
    (hmM : m ≤ M) (hP_ge : ∀ j, m ^ 2 ≤ hP.isHermitian.eigenvalues j)
    (hP_le : ∀ j, hP.isHermitian.eigenvalues j ≤ M ^ 2)
    {u : EuclideanSpace ℂ n} (hu1 : ‖u‖ = 1) :
    (⟪u, P.toEuclideanLin u⟫_ℂ).re * (⟪u, P⁻¹.toEuclideanLin u⟫_ℂ).re ≤
      (M ^ 2 + m ^ 2) ^ 2 / (4 * M ^ 2 * m ^ 2) := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  let b := hP.isHermitian.eigenvectorBasis
  have ha2 : 0 ≤ (⟪u, P.toEuclideanLin u⟫_ℂ).re := by
    rw [posDef_inner_toEuclideanLin_eq_sum hP]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP.eigenvalues_pos j).le (sq_nonneg _)
  have hb2 : 0 ≤ (⟪u, P⁻¹.toEuclideanLin u⟫_ℂ).re := by
    rw [posDef_inv_inner_toEuclideanLin_eq_sum hP]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (inv_nonneg.mpr (hP.eigenvalues_pos j).le) (sq_nonneg _)
  have hpoint : ∀ j : n,
      (hP.isHermitian.eigenvalues j + m ^ 2 * M ^ 2 * (hP.isHermitian.eigenvalues j)⁻¹) *
        ‖b.repr u j‖ ^ 2 ≤ (m ^ 2 + M ^ 2) * ‖b.repr u j‖ ^ 2 := by
    intro j
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    set lam := hP.isHermitian.eigenvalues j
    have hlam_pos : 0 < lam := hP.eigenvalues_pos j
    have hquad : (lam - m ^ 2) * (lam - M ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hP_ge j)) (sub_nonpos.mpr (hP_le j))
    refine (mul_le_mul_iff_of_pos_left hlam_pos).mp ?_
    calc lam * (lam + m ^ 2 * M ^ 2 * lam⁻¹)
        = lam ^ 2 + m ^ 2 * M ^ 2 * (lam * lam⁻¹) := by ring
      _ = lam ^ 2 + m ^ 2 * M ^ 2 := by rw [mul_inv_cancel₀ hlam_pos.ne', mul_one]
      _ ≤ lam * (m ^ 2 + M ^ 2) := by linarith
  have hsum_ineq :
      (⟪u, P.toEuclideanLin u⟫_ℂ).re + m ^ 2 * M ^ 2 * (⟪u, P⁻¹.toEuclideanLin u⟫_ℂ).re ≤
        m ^ 2 + M ^ 2 := by
    rw [posDef_inner_toEuclideanLin_eq_sum hP, posDef_inv_inner_toEuclideanLin_eq_sum hP,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    calc ∑ j : n, (hP.isHermitian.eigenvalues j * ‖b.repr u j‖ ^ 2 +
            m ^ 2 * M ^ 2 * ((hP.isHermitian.eigenvalues j)⁻¹ * ‖b.repr u j‖ ^ 2))
        = ∑ j : n, (hP.isHermitian.eigenvalues j +
            m ^ 2 * M ^ 2 * (hP.isHermitian.eigenvalues j)⁻¹) * ‖b.repr u j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j : n, (m ^ 2 + M ^ 2) * ‖b.repr u j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hpoint j
      _ = (m ^ 2 + M ^ 2) * ∑ j : n, ‖b.repr u j‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = m ^ 2 + M ^ 2 := by rw [sum_sq_norm_repr_eq_one hP hu1, mul_one]
  set A2 := (⟪u, P.toEuclideanLin u⟫_ℂ).re
  set B2 := (⟪u, P⁻¹.toEuclideanLin u⟫_ℂ).re
  rw [le_div_iff₀ (by positivity)]
  have hamgm : 4 * (A2 * (m ^ 2 * M ^ 2 * B2)) ≤ (A2 + m ^ 2 * M ^ 2 * B2) ^ 2 := by
    nlinarith [sq_nonneg (A2 - m ^ 2 * M ^ 2 * B2)]
  have hsq : (A2 + m ^ 2 * M ^ 2 * B2) ^ 2 ≤ (m ^ 2 + M ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_ineq 2
  nlinarith

/-- Lower bound $1 \le \|S u\| \, \|S^{-*} u\|$ for any invertible $S$ and unit vector $u$. -/
theorem one_le_mul_norm_toEuclideanLin_inv_conjTranspose {S : Matrix n n ℂ} (hS : IsUnit S.det)
    {u : EuclideanSpace ℂ n} (hu1 : ‖u‖ = 1) :
    1 ≤ ‖S.toEuclideanLin u‖ * ‖(S⁻¹)ᴴ.toEuclideanLin u‖ := by
  have hinner : ⟪(S⁻¹)ᴴ.toEuclideanLin u, S.toEuclideanLin u⟫_ℂ = 1 := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    change ⟪u, (Matrix.toLpLin 2 2 S⁻¹) ((Matrix.toLpLin 2 2 S) u)⟫_ℂ = 1
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
      Matrix.nonsing_inv_mul S hS, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_self_eq_norm_sq_to_K, hu1]
    simp
  calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    _ = ‖⟪(S⁻¹)ᴴ.toEuclideanLin u, S.toEuclideanLin u⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖(S⁻¹)ᴴ.toEuclideanLin u‖ * ‖S.toEuclideanLin u‖ := norm_inner_le_norm _ _
    _ = ‖S.toEuclideanLin u‖ * ‖(S⁻¹)ᴴ.toEuclideanLin u‖ := mul_comm _ _

/-- Kantorovich upper bound $\|S u\| \, \|S^{-*} u\| \le \frac{1}{2}(\kappa(S) + \kappa(S)^{-1})$
for any invertible $S$ on a nonempty index type and unit vector $u$. -/
theorem mul_norm_toEuclideanLin_inv_conjTranspose_le [Nonempty n] {S : Matrix n n ℂ}
    (hS : IsUnit S.det) {u : EuclideanSpace ℂ n} (hu1 : ‖u‖ = 1) :
    ‖S.toEuclideanLin u‖ * ‖(S⁻¹)ᴴ.toEuclideanLin u‖ ≤
      (condNumber S + (condNumber S)⁻¹) / 2 := by
  let P : Matrix n n ℂ := Sᴴ * S
  have hP : P.PosDef := posDef_conjTranspose_mul_self_of_isUnit hS
  have hP_one : P ^ (1 : ℝ) = P := CFC.rpow_one P hP.posSemidef.nonneg
  have hP_neg_one : P ^ (-(1 : ℝ)) = P⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse,
      ← CFC.inverse_rpow P (1 : ℝ) hP.isStrictlyPositive, hP_one]
  let M : ℝ := ‖S‖
  let m : ℝ := ‖S⁻¹‖⁻¹
  have hM_pos : 0 < M := l2_opNorm_pos_of_isUnit hS
  have hSinv_pos : 0 < ‖S⁻¹‖ := l2_opNorm_inv_pos_of_isUnit hS
  have hm_pos : 0 < m := inv_pos.mpr hSinv_pos
  have hmM : m ≤ M := by
    have h1 := one_le_condNumber hS
    rw [condNumber_def] at h1
    dsimp only [m, M]
    exact (inv_le_iff_one_le_mul₀' hSinv_pos).mpr (by linarith)
  have hP_norm_eq : ‖P‖ = M ^ 2 := by
    dsimp only [P, M]
    rw [← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self, sq]
  have hPinv_norm_eq : ‖P⁻¹‖ = (m ^ 2)⁻¹ := by
    rw [conjTranspose_mul_self_inv hS]
    have hconj : S⁻¹ * (S⁻¹)ᴴ = ((S⁻¹)ᴴ)ᴴ * (S⁻¹)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [hconj, ← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self,
      ← Matrix.star_eq_conjTranspose, norm_star]
    dsimp only [m]
    rw [inv_pow, inv_inv, sq]
  have hP_le : ∀ j : n, hP.isHermitian.eigenvalues j ≤ M ^ 2 := by
    intro j
    have h1 : ‖hP.isHermitian.eigenvalues j ^ (1 : ℝ)‖ ≤ ‖P ^ (1 : ℝ)‖ := by
      rw [posDef_l2_opNorm_rpow_eq_norm_eigs hP 1]
      exact norm_le_pi_norm (fun i : n ↦ hP.isHermitian.eigenvalues i ^ (1 : ℝ)) j
    rw [hP_one, hP_norm_eq, Real.rpow_one,
      Real.norm_of_nonneg (hP.eigenvalues_pos j).le] at h1
    exact h1
  have hP_ge : ∀ j : n, m ^ 2 ≤ hP.isHermitian.eigenvalues j := by
    intro j
    have h1 : ‖hP.isHermitian.eigenvalues j ^ (-(1 : ℝ))‖ ≤ ‖P ^ (-(1 : ℝ))‖ := by
      rw [posDef_l2_opNorm_rpow_eq_norm_eigs hP (-(1 : ℝ))]
      exact norm_le_pi_norm (fun i : n ↦ hP.isHermitian.eigenvalues i ^ (-(1 : ℝ))) j
    rw [hP_neg_one, hPinv_norm_eq, Real.rpow_neg_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (hP.eigenvalues_pos j).le)] at h1
    exact (inv_le_inv₀ (hP.eigenvalues_pos j) (sq_pos_of_pos hm_pos)).mp h1
  have ha2 : ‖S.toEuclideanLin u‖ ^ 2 = (⟪u, P.toEuclideanLin u⟫_ℂ).re :=
    (inner_conjTranspose_mul_self_re S u).symm
  have hb2 : ‖(S⁻¹)ᴴ.toEuclideanLin u‖ ^ 2 = (⟪u, P⁻¹.toEuclideanLin u⟫_ℂ).re := by
    rw [← inner_conjTranspose_mul_self_re (S⁻¹)ᴴ u, Matrix.conjTranspose_conjTranspose,
      conjTranspose_mul_self_inv hS]
  have hkant := kantorovich_posDef hP hm_pos hmM hP_ge hP_le hu1
  rw [← ha2, ← hb2] at hkant
  have hkap : condNumber S = M / m := by
    rw [condNumber_def]
    dsimp only [M, m]
    rw [div_inv_eq_mul]
  have hsq_bound :
      (‖S.toEuclideanLin u‖ * ‖(S⁻¹)ᴴ.toEuclideanLin u‖) ^ 2 ≤
        ((condNumber S + (condNumber S)⁻¹) / 2) ^ 2 := by
    rw [mul_pow, hkap]
    have hid : ((M / m + (M / m)⁻¹) / 2) ^ 2 = (M ^ 2 + m ^ 2) ^ 2 / (4 * M ^ 2 * m ^ 2) := by
      field_simp [hM_pos.ne', hm_pos.ne']
      ring
    rw [hid]
    exact hkant
  have hnonneg : 0 ≤ (condNumber S + (condNumber S)⁻¹) / 2 := by
    have := condNumber_nonneg S
    positivity
  exact le_of_pow_le_pow_left₀ two_ne_zero hnonneg hsq_bound

end Kantorovich

/-! ### 3. Similarity Envelope Theorem -/

section SimilarityEnvelope

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_eq_one_of_sq_eq_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

omit [DecidableEq n] in
private lemma inner_self_eq_one_of_norm_eq_one
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) : ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx]
  norm_num

omit [DecidableEq n] in
/-- Extends an orthonormal pair `(w₀, w₁)` in `EuclideanSpace ℂ n` (`2 ≤ Fintype.card n`) to a
full orthonormal basis `b` with `b i₀ = w₀` and `b i₁ = w₁` (`i₀ ≠ i₁`). -/
theorem exists_unit_basis_two_vectors (hn : 2 ≤ Fintype.card n)
    {w₀ w₁ : EuclideanSpace ℂ n} (hw₀ : ‖w₀‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw01 : ⟪w₀, w₁⟫_ℂ = 0) :
    ∃ (i₀ i₁ : n) (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)),
      i₀ ≠ i₁ ∧ b i₀ = w₀ ∧ b i₁ = w₁ := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp hn
  let v : n → EuclideanSpace ℂ n := fun k ↦ if k = i₀ then w₀ else w₁
  have hw10 : ⟪w₁, w₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hw01, map_zero]
  have horth : Orthonormal ℂ (({i₀, i₁} : Set n).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.domRestrict_apply]
    dsimp only [v]
    by_cases ha0 : a = i₀ <;> by_cases hb0 : b = i₀
    · have heq : a = b := ha0.trans hb0.symm
      simp only [Subtype.mk.injEq, eq_true heq, eq_true ha0, eq_true hb0, ite_true]
      exact inner_self_eq_one_of_norm_eq_one hw₀
    · have hne_ab : a ≠ b := fun h ↦ hb0 (h.symm.trans ha0)
      simp only [Subtype.mk.injEq, eq_false hne_ab, eq_true ha0, eq_false hb0, ite_true, ite_false]
      exact hw01
    · have hne_ab : a ≠ b := fun h ↦ ha0 (h.trans hb0)
      simp only [Subtype.mk.injEq, eq_false hne_ab, eq_false ha0, eq_true hb0, ite_true, ite_false]
      exact hw10
    · have ha1 := (Set.mem_insert_iff.mp ha).resolve_left ha0
      have hb1 := (Set.mem_insert_iff.mp hb).resolve_left hb0
      have heq : a = b := ha1.trans hb1.symm
      simp only [Subtype.mk.injEq, eq_true heq, eq_false ha0, eq_false hb0, ite_false, ite_true]
      exact inner_self_eq_one_of_norm_eq_one hw₁
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  refine ⟨i₀, i₁, b, hne, ?_, ?_⟩
  · simpa [v] using hb i₀ (by simp)
  · simpa [v, hne.symm] using hb i₁ (by simp)

/-- Given an orthonormal basis `b` and positive weights `d : n → ℝ`, constructs the positive
definite matrix `H` with eigenbasis `b` and eigenvalues `d`. -/
theorem exists_posDef_with_eigenbasis (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    ∃ (H : Matrix n n ℂ) (hH : H.PosDef),
      (∀ j, H.toEuclideanLin (b j) = (d j : ℂ) • b j) ∧
      (∀ i, ∃ j, hH.isHermitian.eigenvalues i = d j) ∧
      (∀ j, ∃ i, hH.isHermitian.eigenvalues i = d j) := by
  let U : Matrix n n ℂ := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis
  have hU : U ∈ Matrix.unitaryGroup n ℂ :=
    (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  let H : Matrix n n ℂ := U * D * Uᴴ
  have hD_posDef : D.PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by simpa [Complex.lt_def] using hd i
  have hU_star : IsUnit Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact IsUnit.of_mul_eq_one _ (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hH_posDef : H.PosDef := by
    have heq : H = (Uᴴ)ᴴ * D * Uᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [heq]
    exact hD_posDef.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU_star)
  have hH_act : ∀ j, H.toEuclideanLin (b j) = (d j : ℂ) • b j := by
    intro j
    have hUb : U.toEuclideanLin (EuclideanSpace.single j 1) = b j := by
      ext i
      rw [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one]
      simp [U, Module.Basis.toMatrix_apply]
    have hUstar_b : Uᴴ.toEuclideanLin (b j) = EuclideanSpace.single j 1 := by
      have h1 : Uᴴ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
      rw [← hUb]
      change (Matrix.toLpLin 2 2 Uᴴ) ((Matrix.toLpLin 2 2 U) (EuclideanSpace.single j 1)) = _
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, h1, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hD_e : D.toEuclideanLin (EuclideanSpace.single j 1) =
        (d j : ℂ) • EuclideanSpace.single j 1 := by
      ext i
      rw [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
      by_cases hji : j = i
      · subst hji; simp [D, Matrix.mulVec_diagonal]
      · simp [D, Matrix.mulVec_diagonal, hji]
    dsimp only [H]
    change (Matrix.toLpLin 2 2 (U * D * Uᴴ)) (b j) = _
    rw [Matrix.toLpLin_mul, Matrix.toLpLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    change U.toEuclideanLin (D.toEuclideanLin (Uᴴ.toEuclideanLin (b j))) = _
    rw [hUstar_b, hD_e, map_smul, hUb]
  refine ⟨H, hH_posDef, hH_act, fun i ↦ ?_, fun j ↦ ?_⟩
  · let e : EuclideanSpace ℂ n := hH_posDef.isHermitian.eigenvectorBasis i
    have he_ne : e ≠ 0 := by
      intro h0
      have hn1 := hH_posDef.isHermitian.eigenvectorBasis.orthonormal.1 i
      change ‖e‖ = 1 at hn1
      rw [h0, norm_zero] at hn1
      norm_num at hn1
    have he_sum : ∑ j, b.repr e j • b j = e := b.sum_repr e
    obtain ⟨j₀, hj₀⟩ : ∃ j, b.repr e j ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply he_ne
      rw [← he_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hnot j]
    have hHe : H.toEuclideanLin e = ((hH_posDef.isHermitian.eigenvalues i : ℝ) : ℂ) • e :=
      hH_posDef.isHermitian.toEuclideanLin_eigenvectorBasis i
    have hcoeff : b.repr (H.toEuclideanLin e) j₀ =
        b.repr (((hH_posDef.isHermitian.eigenvalues i : ℝ) : ℂ) • e) j₀ :=
      congrArg (fun v ↦ b.repr v j₀) hHe
    have hL : b.repr (H.toEuclideanLin e) j₀ = (d j₀ : ℂ) * b.repr e j₀ := by
      have hsum_apply : (b.repr (H.toEuclideanLin e)).ofLp j₀ =
          ∑ j, (b.repr ((b.repr e).ofLp j • H.toEuclideanLin (b j))).ofLp j₀ := by
        conv_lhs => rw [← he_sum]
        rw [map_sum, map_sum]
        induction (Finset.univ : Finset n) using Finset.induction_on with
        | empty => simp
        | @insert a s ha _ => simp [Finset.sum_insert ha]
      rw [hsum_apply, Finset.sum_eq_single j₀]
      · rw [map_smul, hH_act j₀, map_smul, b.repr_self, PiLp.smul_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same,
          smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
      · intro k _ hkj
        rw [map_smul, hH_act k, map_smul, b.repr_self, PiLp.smul_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_of_ne hkj.symm,
          smul_zero, smul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j₀) hj
    rw [hL, map_smul, PiLp.smul_apply, smul_eq_mul] at hcoeff
    have hcast : (d j₀ : ℂ) = ((hH_posDef.isHermitian.eigenvalues i : ℝ) : ℂ) :=
      mul_right_cancel₀ hj₀ hcoeff
    exact ⟨j₀, (Complex.ofReal_injective hcast).symm⟩
  · have hbj_ne : b j ≠ 0 := by
      intro h0
      have hn1 := b.orthonormal.1 j
      rw [h0, norm_zero] at hn1
      norm_num at hn1
    have hmem_spec : ((d j : ℝ) : ℂ) ∈ spectrum ℂ H := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
      intro hunit
      have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hunit)
      have hv0 : (((d j : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H) *ᵥ (b j).ofLp = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        have hact := congrArg WithLp.ofLp (hH_act j)
        change H *ᵥ (b j).ofLp = ((d j : ℂ) • b j).ofLp at hact
        rw [hact]
        exact sub_self _
      have h0 : (b j).ofLp = 0 := hinj (hv0.trans (Matrix.mulVec_zero _).symm)
      exact hbj_ne (WithLp.ofLp_injective 2 h0)
    rw [hH_posDef.isHermitian.spectrum_eq_image_range] at hmem_spec
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hmem_spec
    exact ⟨i, Complex.ofReal_injective hi⟩

/-- Rank-two positive definite similarity construction for the reverse inclusion in
`Theorem 2.2`: given `1 ≤ γ`, `2 ≤ Fintype.card n`, and unit vectors `x, y` with
`⟪y, x⟫_ℂ = (eta γ : ℂ)`, constructs `S.PosDef` with `condNumber S = γ` and a unit vector `u`
such that `⟪u, (S⁻¹ * A * S).toEuclideanLin u⟫_ℂ = ((eta γ)⁻¹ : ℂ) * ⟪y, A.toEuclideanLin x⟫_ℂ`. -/
theorem exists_posDef_condNumber_eq_and_inner_eq (hn : 2 ≤ Fintype.card n) {γ : ℝ} (hγ : 1 ≤ γ)
    {x y : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hyx : ⟪y, x⟫_ℂ = (eta γ : ℂ)) (A : Matrix n n ℂ) :
    ∃ (S : Matrix n n ℂ) (u : EuclideanSpace ℂ n),
      S.PosDef ∧ condNumber S = γ ∧ ‖u‖ = 1 ∧
      ⟪u, (S⁻¹ * A * S).toEuclideanLin u⟫_ℂ = ((eta γ)⁻¹ : ℂ) * ⟪y, A.toEuclideanLin x⟫_ℂ := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  rcases eq_or_lt_of_le hγ with rfl | hγ_gt
  · have hyx1 : ⟪y, x⟫_ℂ = 1 := by simpa using hyx
    have hxy1 : ⟪x, y⟫_ℂ = 1 := by rw [← inner_conj_symm, hyx1, map_one]
    have hsq : ‖x - y‖ ^ 2 = 0 := by
      rw [@norm_sub_sq ℂ _ _ _ _ x y, hx, hy, hxy1]
      norm_num
    have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hpos1 : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
    have hinv1 : (1 : Matrix n n ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix n n ℂ))
    refine ⟨1, x, hpos1, condNumber_one, hx, ?_⟩
    rw [hinv1, Matrix.one_mul, Matrix.mul_one, eta_one, Complex.ofReal_one, inv_one, one_mul, hxy]
  · set r : ℝ := eta γ
    have hr_pos : 0 < r := eta_pos hγ_pos
    have hr_lt1 : r < 1 := eta_lt_one hγ_gt
    set s : ℝ := Real.sqrt (1 - r ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
    have hs_sq : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
    have hr_eq : r = 2 * γ / (γ ^ 2 + 1) := eta_eq_two_mul_div_sq_add_one hγ_pos.ne'
    have hs_eq : s = (γ ^ 2 - 1) / (γ ^ 2 + 1) := by
      have h1 : 1 - r ^ 2 = ((γ ^ 2 - 1) / (γ ^ 2 + 1)) ^ 2 := by
        rw [hr_eq]
        field_simp [show γ ^ 2 + 1 ≠ 0 by positivity]
        ring
      have hnn_g : 0 ≤ (γ ^ 2 - 1) / (γ ^ 2 + 1) :=
        div_nonneg (by nlinarith) (by positivity)
      dsimp only [s]
      rw [h1, Real.sqrt_sq hnn_g]
    let v : EuclideanSpace ℂ n := ((s⁻¹ : ℝ) : ℂ) • (x - (r : ℂ) • y)
    have hyy : ⟪y, y⟫_ℂ = 1 := inner_self_eq_one_of_norm_eq_one hy
    have hxx : ⟪x, x⟫_ℂ = 1 := inner_self_eq_one_of_norm_eq_one hx
    have hxy : ⟪x, y⟫_ℂ = (r : ℂ) := by
      rw [← inner_conj_symm, hyx, Complex.conj_ofReal]
    have hyv : ⟪y, v⟫_ℂ = 0 := by
      dsimp only [v]
      rw [inner_smul_right, inner_sub_right, inner_smul_right, hyx, hyy, mul_one, sub_self,
        mul_zero]
    have hvy : ⟪v, y⟫_ℂ = 0 := by rw [← inner_conj_symm, hyv, map_zero]
    have hv_norm : ‖v‖ = 1 := by
      refine norm_eq_one_of_sq_eq_one ?_
      have hdiff_sq : ‖x - (r : ℂ) • y‖ ^ 2 = s ^ 2 := by
        rw [@norm_sub_sq ℂ _ _ _ _ x ((r : ℂ) • y), hx, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, hy, mul_one, inner_smul_right, hxy,
          ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, hs_sq]
        ring
      dsimp only [v]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        mul_pow, inv_pow, hdiff_sq, inv_mul_cancel₀ (sq_pos_of_pos hs_pos).ne']
    have hvv : ⟪v, v⟫_ℂ = 1 := inner_self_eq_one_of_norm_eq_one hv_norm
    have hx_decomp : (r : ℂ) • y + (s : ℂ) • v = x := by
      dsimp only [v]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one,
        one_smul, add_sub_cancel]
    set c : ℝ := (Real.sqrt (γ ^ 2 + 1))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hc_sq : c ^ 2 = (γ ^ 2 + 1)⁻¹ := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    let w₀ : EuclideanSpace ℂ n := (c : ℂ) • (y + (γ : ℂ) • v)
    let w₁ : EuclideanSpace ℂ n := (c : ℂ) • (-(γ : ℂ) • y + v)
    have hw₀ : ‖w₀‖ = 1 := by
      refine norm_eq_one_of_sq_eq_one ?_
      have h1 : ‖y + (γ : ℂ) • v‖ ^ 2 = γ ^ 2 + 1 := by
        rw [@norm_add_sq ℂ _ _ _ _ y ((γ : ℂ) • v), hy, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hγ_pos.le, hv_norm, mul_one, inner_smul_right, hyv, mul_zero,
          map_zero]
        ring
      dsimp only [w₀]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow, hc_sq, h1,
        inv_mul_cancel₀ (by positivity)]
    have hw₁ : ‖w₁‖ = 1 := by
      refine norm_eq_one_of_sq_eq_one ?_
      have h1 : ‖-(γ : ℂ) • y + v‖ ^ 2 = γ ^ 2 + 1 := by
        have hneg_inner : ⟪-(γ : ℂ) • y, v⟫_ℂ = 0 := by
          rw [inner_smul_left, hyv, mul_zero]
        rw [@norm_add_sq ℂ _ _ _ _ (-(γ : ℂ) • y) v, norm_smul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hγ_pos.le, hy, hv_norm, mul_one, hneg_inner, map_zero]
        ring
      dsimp only [w₁]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow, hc_sq, h1,
        inv_mul_cancel₀ (by positivity)]
    have hw01 : ⟪w₀, w₁⟫_ℂ = 0 := by
      dsimp only [w₀, w₁]
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        hyy, hyv, hvy, hvv, Complex.conj_ofReal]
      ring
    obtain ⟨i₀, i₁, b, hne, hb₀, hb₁⟩ := exists_unit_basis_two_vectors hn hw₀ hw₁ hw01
    let d : n → ℝ := fun i ↦ if i = i₀ then γ else if i = i₁ then γ⁻¹ else 1
    have hd_pos : ∀ i, 0 < d i := by
      intro i
      dsimp only [d]
      split_ifs <;> positivity
    obtain ⟨H, hH, hH_act, hH_eig_mem, hH_eig_att⟩ := exists_posDef_with_eigenbasis b hd_pos
    let S : Matrix n n ℂ := H ^ ((1 : ℝ) / 2)
    have hS_posDef : S.PosDef := hH.rpow_posDef ((1 : ℝ) / 2)
    have hS_cond : condNumber S = γ := by
      refine posDef_condNumber_rpow_half_of_eigs_bounds hH hγ ?_ ?_ ?_ ?_
      · intro i
        obtain ⟨j, hj⟩ := hH_eig_mem i
        rw [hj]
        dsimp only [d]
        split_ifs
        · exact le_rfl
        · exact (inv_le_one_of_one_le₀ hγ).trans hγ
        · exact hγ
      · intro i
        obtain ⟨j, hj⟩ := hH_eig_mem i
        rw [hj]
        dsimp only [d]
        split_ifs
        · exact (inv_le_one_of_one_le₀ hγ).trans hγ
        · exact le_rfl
        · exact inv_le_one_of_one_le₀ hγ
      · obtain ⟨i, hi⟩ := hH_eig_att i₀
        exact ⟨i, by simpa [d] using hi⟩
      · obtain ⟨i, hi⟩ := hH_eig_att i₁
        exact ⟨i, by simpa [d, hne.symm] using hi⟩
    let α : ℂ := ((γ : ℂ) ^ 2 + 1)⁻¹
    have hden_c : (γ : ℂ) ^ 2 + 1 ≠ 0 := by
      have hne_r : ((γ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      simpa using hne_r
    have hα_mul : α * ((γ : ℂ) ^ 2 + 1) = 1 := inv_mul_cancel₀ hden_c
    have hc_mul_c : (c : ℂ) * (c : ℂ) = α := by
      rw [← Complex.ofReal_mul, ← sq, hc_sq, Complex.ofReal_inv]
      simp [α]
    have hc_mul_c_right : (c : ℂ) * ((c : ℂ) * (γ : ℂ)) = α * (γ : ℂ) := by
      linear_combination (γ : ℂ) * hc_mul_c
    have hc_mul_c2 : (c : ℂ) * (γ : ℂ) * (c : ℂ) = α * (γ : ℂ) := by
      linear_combination (γ : ℂ) * hc_mul_c
    have hc_mul_c3 : (c : ℂ) * (γ : ℂ) * ((c : ℂ) * (γ : ℂ)) = α * (γ : ℂ) ^ 2 := by
      linear_combination (γ : ℂ) ^ 2 * hc_mul_c
    have hc_mul_c4 : (c : ℂ) * ((c : ℂ) * -(γ : ℂ)) = -(α * (γ : ℂ)) := by
      linear_combination -(γ : ℂ) * hc_mul_c
    have hc_mul_c5 : (c : ℂ) * (γ : ℂ) * ((c : ℂ) * -(γ : ℂ)) = -(α * (γ : ℂ) ^ 2) := by
      linear_combination -(γ : ℂ) ^ 2 * hc_mul_c
    have hy_comb : y = (c : ℂ) • w₀ - ((c : ℂ) * (γ : ℂ)) • w₁ := by
      have hexp :
          (c : ℂ) • w₀ - ((c : ℂ) * (γ : ℂ)) • w₁ = (α * ((γ : ℂ) ^ 2 + 1)) • y := by
        generalize hv_gen : v = v'
        dsimp only [w₀, w₁]
        rw [hv_gen]
        simp only [smul_add, smul_smul, hc_mul_c, hc_mul_c_right, hc_mul_c2, hc_mul_c5]
        module
      rw [hexp, hα_mul, one_smul]
    have hHy : H.toEuclideanLin y = x := by
      have hHw₀ : H.toEuclideanLin w₀ = (γ : ℂ) • w₀ := by
        rw [← hb₀, hH_act i₀]
        simp [d]
      have hHw₁ : H.toEuclideanLin w₁ = ((γ⁻¹ : ℝ) : ℂ) • w₁ := by
        rw [← hb₁, hH_act i₁]
        simp [d, hne.symm]
      have h1 : H.toEuclideanLin y = ((c : ℂ) * (γ : ℂ)) • w₀ - (c : ℂ) • w₁ := by
        have hlin : H.toEuclideanLin ((c : ℂ) • w₀ - ((c : ℂ) * (γ : ℂ)) • w₁) =
            (c : ℂ) • H.toEuclideanLin w₀ - ((c : ℂ) * (γ : ℂ)) • H.toEuclideanLin w₁ := by
          generalize hw₀_gen : w₀ = w₀'
          generalize hw₁_gen : w₁ = w₁'
          rw [map_sub, map_smul, map_smul]
        have hterm2 : ((c : ℂ) * (γ : ℂ)) • H.toEuclideanLin w₁ = (c : ℂ) • w₁ := by
          rw [hHw₁, smul_smul, Complex.ofReal_inv]
          congr 1
          field_simp [Complex.ofReal_ne_zero.mpr hγ_pos.ne']
          rw [one_div, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hγ_pos.ne')]
        rw [congrArg H.toEuclideanLin hy_comb, hlin, hHw₀, hterm2, smul_smul]
      have h2 : ((c : ℂ) * (γ : ℂ)) • w₀ - (c : ℂ) • w₁ = (r : ℂ) • y + (s : ℂ) • v := by
        have hexp :
            ((c : ℂ) * (γ : ℂ)) • w₀ - (c : ℂ) • w₁ =
              (2 * α * (γ : ℂ)) • y + (α * ((γ : ℂ) ^ 2 - 1)) • v := by
          generalize hv_gen : v = v'
          dsimp only [w₀, w₁]
          rw [hv_gen]
          simp only [smul_add, smul_smul, hc_mul_c, hc_mul_c2, hc_mul_c3, hc_mul_c4]
          module
        have hr_c : 2 * α * (γ : ℂ) = (r : ℂ) := by
          rw [hr_eq]
          dsimp only [α]
          push_cast
          field_simp [hden_c]
        have hs_c : α * ((γ : ℂ) ^ 2 - 1) = (s : ℂ) := by
          rw [hs_eq]
          dsimp only [α]
          push_cast
          field_simp [hden_c]
        rw [hexp, hr_c, hs_c]
      rw [h1, h2, hx_decomp]
    have hSS : S * S = H := by
      dsimp only [S]
      rw [← CFC.rpow_add hH.isUnit, add_halves, CFC.rpow_one H hH.posSemidef.nonneg]
    have hSy_sq : ‖S.toEuclideanLin y‖ ^ 2 = r := by
      have hre := inner_conjTranspose_mul_self_re S y
      rw [hS_posDef.isHermitian.eq, hSS, hHy, hyx, Complex.ofReal_re] at hre
      exact hre.symm
    have hSy_norm : ‖S.toEuclideanLin y‖ = Real.sqrt r := by
      rw [← Real.sqrt_sq (norm_nonneg _), hSy_sq]
    let u : EuclideanSpace ℂ n := ((Real.sqrt r)⁻¹ : ℂ) • S.toEuclideanLin y
    have hsqr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqr_pos.le,
        hSy_norm, inv_mul_cancel₀ hsqr_pos.ne']
    have hSu : S.toEuclideanLin u = ((Real.sqrt r)⁻¹ : ℂ) • x := by
      dsimp only [u]
      rw [map_smul]
      change ((Real.sqrt r)⁻¹ : ℂ) • ((Matrix.toLpLin 2 2 S) ((Matrix.toLpLin 2 2 S) y)) = _
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hSS, hHy]
    have hSinv_u : S⁻¹.toEuclideanLin u = ((Real.sqrt r)⁻¹ : ℂ) • y := by
      dsimp only [u]
      rw [map_smul]
      change ((Real.sqrt r)⁻¹ : ℂ) • ((Matrix.toLpLin 2 2 S⁻¹) ((Matrix.toLpLin 2 2 S) y)) = _
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
        Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det _).mp hS_posDef.isUnit),
        Matrix.toLpLin_one, LinearMap.id_apply]
    have hval : ⟪u, (S⁻¹ * A * S).toEuclideanLin u⟫_ℂ =
        ((r⁻¹ : ℝ) : ℂ) * ⟪y, A.toEuclideanLin x⟫_ℂ := by
      have hadj : ⟪u, (S⁻¹ * A * S).toEuclideanLin u⟫_ℂ =
          ⟪S⁻¹.toEuclideanLin u, A.toEuclideanLin (S.toEuclideanLin u)⟫_ℂ := by
        rw [Matrix.mul_assoc]
        change ⟪u, (Matrix.toLpLin 2 2 (S⁻¹ * (A * S))) u⟫_ℂ = _
        rw [Matrix.toLpLin_mul, Matrix.toLpLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
        change ⟪u, S⁻¹.toEuclideanLin (A.toEuclideanLin (S.toEuclideanLin u))⟫_ℂ = _
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          hS_posDef.inv.isHermitian.eq]
      rw [hadj, hSinv_u, hSu, map_smul, inner_smul_left, inner_smul_right,
        map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr_pos.le]
    have hval' : ⟪u, (S⁻¹ * A * S).toEuclideanLin u⟫_ℂ =
        ((eta γ)⁻¹ : ℂ) * ⟪y, A.toEuclideanLin x⟫_ℂ := by
      simpa [r, Complex.ofReal_inv] using hval
    exact ⟨S, u, hS_posDef, hS_cond, hu_norm, hval'⟩

/-- **Similarity envelope theorem** (Theorem 2.2, Eq. (2.2)):
for `2 ≤ Fintype.card n`, `A : Matrix n n ℂ`, and `1 ≤ γ`,
$$\Omega_{\eta(\gamma)}(A) = \bigcup_{\substack{S \in M_n(\mathbb{C})\text{ invertible}\\
\kappa(S) \le \gamma}} W(S^{-1} A S).$$ -/
theorem thm_similarity_envelope (hn : 2 ≤ Fintype.card n) {γ : ℝ} (hγ : 1 ≤ γ)
    (A : Matrix n n ℂ) :
    A.scaledQNumericalRange (eta γ : ℂ) =
      ⋃ (S : Matrix n n ℂ) (_ : IsUnit S.det ∧ condNumber S ≤ γ),
        (S⁻¹ * A * S).numericalRange := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have heta_pos : 0 < eta γ := eta_pos hγ_pos
  have heta_le : eta γ ≤ 1 := eta_le_one hγ_pos
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hz
    rw [Matrix.mem_scaledQNumericalRange_iff_mul_mem
      (Complex.ofReal_ne_zero.mpr heta_pos.ne')] at hz
    obtain ⟨x, y, hx, hy, hyx, hyAx⟩ := Matrix.mem_qNumericalRange_iff.mp hz
    obtain ⟨S, u, hS_posDef, hS_cond, hu_norm, hval⟩ :=
      exists_posDef_condNumber_eq_and_inner_eq hn hγ hx hy hyx A
    refine ⟨S, ⟨(Matrix.isUnit_iff_isUnit_det _).mp hS_posDef.isUnit, hS_cond.le⟩,
      Matrix.mem_numericalRange_iff.mpr ⟨u, hu_norm, ?_⟩⟩
    rw [hval, hyAx, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr heta_pos.ne')]
  · rintro ⟨S, ⟨hS_det, hS_cond⟩, hz⟩
    obtain ⟨u, hu_norm, rfl⟩ := Matrix.mem_numericalRange_iff.mp hz
    have hSinv_det : IsUnit (S⁻¹).det := by
      rw [Matrix.det_nonsing_inv]
      exact hS_det.ringInverse
    have hSinv_star_det : IsUnit (S⁻¹)ᴴ.det := by
      rw [Matrix.det_conjTranspose]
      exact IsUnit.map (starRingEnd ℂ) hSinv_det
    set a : ℝ := ‖S.toEuclideanLin u‖
    set b : ℝ := ‖(S⁻¹)ᴴ.toEuclideanLin u‖
    have ha_pos : 0 < a := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hu0 : u = 0 := by
        apply WithLp.ofLp_injective 2
        exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hS_det)
          (by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h0)
      rw [hu0, norm_zero] at hu_norm
      norm_num at hu_norm
    have hb_pos : 0 < b := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hu0 : u = 0 := by
        apply WithLp.ofLp_injective 2
        exact Matrix.mulVec_injective_of_isUnit
          ((Matrix.isUnit_iff_isUnit_det _).mpr hSinv_star_det)
          (by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h0)
      rw [hu0, norm_zero] at hu_norm
      norm_num at hu_norm
    let x : EuclideanSpace ℂ n := ((a⁻¹ : ℝ) : ℂ) • S.toEuclideanLin u
    let y : EuclideanSpace ℂ n := ((b⁻¹ : ℝ) : ℂ) • (S⁻¹)ᴴ.toEuclideanLin u
    have hx_norm : ‖x‖ = 1 := by
      dsimp only [x]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
        inv_mul_cancel₀ ha_pos.ne']
    have hy_norm : ‖y‖ = 1 := by
      dsimp only [y]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
        inv_mul_cancel₀ hb_pos.ne']
    set t : ℝ := (a * b)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (mul_pos ha_pos hb_pos)
    have hyx : ⟪y, x⟫_ℂ = (t : ℂ) := by
      dsimp only [x, y, t]
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      change ((b⁻¹ : ℝ) : ℂ) * (((a⁻¹ : ℝ) : ℂ) *
        ⟪u, (Matrix.toLpLin 2 2 S⁻¹) ((Matrix.toLpLin 2 2 S) u)⟫_ℂ) = _
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
        Matrix.nonsing_inv_mul S hS_det, Matrix.toLpLin_one, LinearMap.id_apply,
        inner_self_eq_norm_sq_to_K, hu_norm]
      push_cast
      ring
    have hmem_t : ⟪u, (S⁻¹ * A * S).toEuclideanLin u⟫_ℂ ∈ A.scaledQNumericalRange (t : ℂ) := by
      rw [Matrix.mem_scaledQNumericalRange_iff_mul_mem (Complex.ofReal_ne_zero.mpr ht_pos.ne')]
      refine Matrix.mem_qNumericalRange_iff.mpr ⟨x, y, hx_norm, hy_norm, hyx, ?_⟩
      dsimp only [x, y, t]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      have hmul_u :
          (Matrix.toLpLin 2 2 S⁻¹) ((Matrix.toLpLin 2 2 A) ((Matrix.toLpLin 2 2 S) u)) =
            (Matrix.toLpLin 2 2 (S⁻¹ * A * S)) u := by
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
          ← LinearMap.comp_apply, ← Matrix.toLpLin_mul, Matrix.mul_assoc]
      change ((b⁻¹ : ℝ) : ℂ) * (((a⁻¹ : ℝ) : ℂ) *
        ⟪u, (Matrix.toLpLin 2 2 S⁻¹) ((Matrix.toLpLin 2 2 A) ((Matrix.toLpLin 2 2 S) u))⟫_ℂ) =
        ((a * b)⁻¹ : ℝ) * ⟪u, (Matrix.toLpLin 2 2 (S⁻¹ * A * S)) u⟫_ℂ
      rw [hmul_u]
      have hab_ne : ((a * b : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos ha_pos hb_pos).ne'
      push_cast
      field_simp [hab_ne]
    have hab_ge1 : 1 ≤ a * b :=
      one_le_mul_norm_toEuclideanLin_inv_conjTranspose hS_det hu_norm
    have hab_le : a * b ≤ (condNumber S + (condNumber S)⁻¹) / 2 :=
      mul_norm_toEuclideanLin_inv_conjTranspose_le hS_det hu_norm
    have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ hab_ge1
    have hkap_ge1 : 1 ≤ condNumber S := one_le_condNumber hS_det
    have hkap_pos : 0 < condNumber S := lt_of_lt_of_le zero_lt_one hkap_ge1
    have ht_ge_eta_kap : eta (condNumber S) ≤ t := by
      dsimp only [t]
      rw [eta_def, ← one_div (a * b),
        div_le_div_iff₀ (by positivity) (mul_pos ha_pos hb_pos)]
      linarith
    have ht_ge_eta : eta γ ≤ t :=
      (eta_antiOn hkap_ge1 hγ hS_cond).trans ht_ge_eta_kap
    exact Matrix.scaledQNumericalRange_subset_of_le hn heta_pos ht_ge_eta ht_le1 A hmem_t

end SimilarityEnvelope

/-! ### 4. Inverse Threshold and Compact Interior Containment -/

section SimilarityInterior

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- First part of Corollary 2.3: for `2 ≤ Fintype.card n` and `0 < r ≤ 1`,
$$\Omega_r(A) = \bigcup_{\substack{S \in M_n(\mathbb{C})\text{ invertible}\\
\kappa(S) \le \chi(r)}} W(S^{-1} A S).$$ -/
theorem cor_similarity_interior_part1 (hn : 2 ≤ Fintype.card n) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (A : Matrix n n ℂ) :
    A.scaledQNumericalRange (r : ℂ) =
      ⋃ (S : Matrix n n ℂ) (_ : IsUnit S.det ∧ condNumber S ≤ chi r),
        (S⁻¹ * A * S).numericalRange := by
  have h := thm_similarity_envelope hn (one_le_chi hr0 hr1) A
  rwa [eta_chi hr0 hr1] at h

/-- Second part of Corollary 2.3: if `2 ≤ Fintype.card n`, `A` is not scalar,
`0 < r < 1`, and `S` is invertible with `κ(S) < χ(r)`, then
$W(S^{-1} A S) \Subset \mathrm{int}(\Omega_r(A))$. -/
theorem cor_similarity_interior_part2 (hn : 2 ≤ Fintype.card n) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {A : Matrix n n ℂ} (hns : ¬ ∃ c : ℂ, A = c • (1 : Matrix n n ℂ))
    {S : Matrix n n ℂ} (hS : IsUnit S.det) (hkap : condNumber S < chi r) :
    CompactSubsetOpen (S⁻¹ * A * S).numericalRange
      (interior (A.scaledQNumericalRange (r : ℂ))) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hkap_ge1 : 1 ≤ condNumber S := one_le_condNumber hS
  have heta_gt : r < eta (condNumber S) := (lt_chi_iff_lt_eta hr0 hr1 hkap_ge1).mp hkap
  have heta_le1 : eta (condNumber S) ≤ 1 := eta_le_one (lt_of_lt_of_le zero_lt_one hkap_ge1)
  have hW_sub : (S⁻¹ * A * S).numericalRange ⊆
      A.scaledQNumericalRange (eta (condNumber S) : ℂ) := by
    rw [thm_similarity_envelope hn hkap_ge1 A]
    exact Set.subset_iUnion₂_of_subset S ⟨hS, le_rfl⟩ Subset.rfl
  refine compactSubsetOpen_iff.mpr
    ⟨(S⁻¹ * A * S).isCompact_numericalRange, isOpen_interior,
      hW_sub.trans (prop_nesting_part2_interior hn hr0 heta_gt heta_le1 hns)⟩

end SimilarityInterior

end Papers.arxiv_2608_09866

end
