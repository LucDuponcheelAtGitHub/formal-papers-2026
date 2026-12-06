module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Ryan O'Loughlin,
   "Sharp spectral constants for scaled $q$-numerical ranges", arXiv:2608.09866 (v1),
   https://arxiv.org/abs/2608.09866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CrouzeixPalencia.ExtremalPair
public import Papers.arxiv_2608_09866.SimilarityEnvelope

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Extremal Pairs, Similarity Amplification, and Abstract Transfer

This module formalizes Section 3 of `arXiv:2608.09866v1` (*Sharp spectral constants for
scaled $q$-numerical ranges*, by Mohamed Amine Aouichaoui and Ryan O'Loughlin):

1. **Crouzeix--Bickel extremal pair lemma**: `lem_extremal_pair`
   constructs an extremal function $f \in \mathcal{A}(\overline{D})$ with $\|f\|_{\overline{D}} = 1$
   and orthogonal unit vectors $x, y \in \mathbb{C}^n$ satisfying
   $f(A) x = \mathcal{M}_D(A) y$ and $\langle x, y \rangle = 0$ whenever $\mathcal{M}_D(A) > 1$.
2. **Sharp similarity amplification**:
   `thm_similarity_amplification` (Eq. (3.2)) and
   `thm_similarity_amplification_sSup` (Eq. (3.3)) show that for every
   $\gamma \ge 1$ there exists a positive definite matrix $S$ with $\kappa(S) = \gamma$ such that
   $\mathcal{M}_D(S^{-1} A S) = \gamma \mathcal{M}_D(A) =
   \sup_{\kappa(R) \le \gamma} \mathcal{M}_D(R^{-1} A R)$.
3. **Abstract transfer theorem**: `thm_abstract_transfer` proves
   that if $\mathcal{K}(B)$ is a $C$-spectral set for every $B \in M_n(\mathbb{C})$ and
   $\mathcal{K}(S^{-1} A S) \Subset D$ whenever $\kappa(S) < \gamma$ ($\gamma > 1$), then
   $\mathcal{M}_D(A) \le \max\{1, C / \gamma\}$.

## Main declarations

- `lem_extremal_pair`.
- `thm_similarity_amplification`, `thm_similarity_amplification_sSup`.
- `thm_abstract_transfer`.

## Source correspondence

- `sharp_similarity_transfer_scaled_q_numerical_ranges.tex` (`arXiv:2608.09866v1`), Section 3:
  - Lemma 3.1 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:473-483`):
    `lem_extremal_pair`.
  - Theorem 3.2 / Eq. (3.2)–(3.3)
    (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:486-498`):
    `thm_similarity_amplification`, `thm_similarity_amplification_sSup`.
  - Theorem 3.3 / Eq. (3.4) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:531-545`):
    `thm_abstract_transfer`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix
export PaperLib.Matrix (holoCalc)
end Matrix

namespace Papers.arxiv_2608_09866

/-! ### 1. Extremal Pair Lemma -/

section ExtremalPairAndAmplification

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Extremal pair lemma**: if $D \subset \mathbb{C}$ is a
bounded convex open domain with $\sigma(A) \subset D$ and $\mathcal{M}_D(A) > 1$, then there exist
$f \in \mathcal{A}(\overline{D})$ and unit vectors $x, y \in \mathbb{C}^n$ such that
$\|f\|_{\overline{D}} = 1$, $f(A) x = \mathcal{M}_D(A) y$, and $\langle x, y \rangle = 0$. -/
theorem lem_extremal_pair {D : Set ℂ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ} (hAD : spectrum ℂ A ⊆ D)
    (hM : 1 < Matrix.optimalSpectralConst (closure D) A) :
    ∃ (f : ℂ → ℂ) (x y : EuclideanSpace ℂ n),
      DiffContOnCl ℂ f D ∧ Complex.uniformNormOn f (closure D) = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      (Matrix.holoCalc D f A).toEuclideanLin x =
        (Matrix.optimalSpectralConst (closure D) A : ℂ) • y ∧
      ⟪x, y⟫_ℂ = 0 := by
  obtain ⟨f, x, y, hf_dc, hf_unif, hx1, hy1, hfx, hyx⟩ :=
    Matrix.exists_extremal_pair_of_one_lt_optimalSpectralConst hD_open hD_conv hD_bdd hAD hM
  refine ⟨f, x, y, hf_dc, hf_unif, hx1, hy1, hfx, ?_⟩
  rw [← inner_conj_symm, hyx, map_zero]

private lemma spectrum_conj_eq_of_isUnit {P A : Matrix n n ℂ} (hP : IsUnit P.det) :
    spectrum ℂ (P * A * P⁻¹) = spectrum ℂ A := by
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  have hmul : μ • (1 : Matrix n n ℂ) - P * A * P⁻¹ = P * (μ • 1 - A) * P⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      Matrix.mul_nonsing_inv P hP]
  rw [hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_right_comm,
    Ring.mul_inverse_cancel _ hP, one_mul]

/-! ### 2. Sharp Similarity Amplification -/

/-- **Sharp similarity amplification** (Theorem 3.2, Eq. (3.2)):
if $\mathcal{M}_D(A) > 1$, then for every $\gamma \ge 1$ there
exists a positive definite matrix $S$ with $\kappa(S) = \gamma$ such that
$\mathcal{M}_D(S^{-1} A S) = \gamma \mathcal{M}_D(A)$. -/
theorem thm_similarity_amplification {D : Set ℂ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ} (hAD : spectrum ℂ A ⊆ D)
    (hM : 1 < Matrix.optimalSpectralConst (closure D) A) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ S : Matrix n n ℂ, S.PosDef ∧ condNumber S = γ ∧
      Matrix.optimalSpectralConst (closure D) (S⁻¹ * A * S) =
        γ * Matrix.optimalSpectralConst (closure D) A := by
  have hnt : Nontrivial n :=
    Matrix.nontrivial_of_one_lt_optimalSpectralConst hD_bdd.isCompact_closure
      (hAD.trans subset_closure) hM
  have hn2 : 2 ≤ Fintype.card n := Fintype.one_lt_card_iff_nontrivial.mpr hnt
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt γ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hγ
  obtain ⟨f, x, y, hf_dc, hf_unif, hx1, hy1, hfx_eq, hxy0⟩ :=
    lem_extremal_pair hD_open hD_conv hD_bdd hAD hM
  obtain ⟨i₀, i₁, b, hne, hb₀, hb₁⟩ := exists_unit_basis_two_vectors hn2 hx1 hy1 hxy0
  let d : n → ℝ := fun i ↦ if i = i₀ then Real.sqrt γ else if i = i₁ then (Real.sqrt γ)⁻¹ else 1
  have hd_pos : ∀ i, 0 < d i := by
    intro i
    dsimp only [d]
    split_ifs <;> positivity
  obtain ⟨S, hS_posDef, hS_act, hS_eig_mem, hS_eig_att⟩ := exists_posDef_with_eigenbasis b hd_pos
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_posDef.isUnit
  have hS_one : S ^ (1 : ℝ) = S := CFC.rpow_one S hS_posDef.posSemidef.nonneg
  have hS_neg_one : S ^ (-(1 : ℝ)) = S⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse,
      ← CFC.inverse_rpow S (1 : ℝ) hS_posDef.isStrictlyPositive, hS_one]
  have hS_norm : ‖S‖ = Real.sqrt γ := by
    rw [← hS_one, posDef_l2_opNorm_rpow_eq_norm_eigs hS_posDef 1]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hsqrt_pos.le]
      intro i
      rw [Real.rpow_one, Real.norm_of_nonneg (hS_posDef.eigenvalues_pos i).le]
      obtain ⟨j, hj⟩ := hS_eig_mem i
      rw [hj]
      dsimp only [d]
      split_ifs
      · exact le_rfl
      · exact (inv_le_one_of_one_le₀ hsqrt_ge1).trans hsqrt_ge1
      · exact hsqrt_ge1
    · obtain ⟨i, hi⟩ := hS_eig_att i₀
      have hi_eq : hS_posDef.isHermitian.eigenvalues i = Real.sqrt γ := by simpa [d] using hi
      calc Real.sqrt γ = ‖hS_posDef.isHermitian.eigenvalues i ^ (1 : ℝ)‖ := by
            rw [hi_eq, Real.rpow_one, Real.norm_of_nonneg hsqrt_pos.le]
        _ ≤ ‖fun k : n ↦ hS_posDef.isHermitian.eigenvalues k ^ (1 : ℝ)‖ :=
            norm_le_pi_norm (fun k : n ↦ hS_posDef.isHermitian.eigenvalues k ^ (1 : ℝ)) i
  have hSinv_norm : ‖S⁻¹‖ = Real.sqrt γ := by
    rw [← hS_neg_one, posDef_l2_opNorm_rpow_eq_norm_eigs hS_posDef (-(1 : ℝ))]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hsqrt_pos.le]
      intro i
      rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr (hS_posDef.eigenvalues_pos i).le)]
      obtain ⟨j, hj⟩ := hS_eig_mem i
      rw [hj]
      dsimp only [d]
      split_ifs
      · exact (inv_le_one_of_one_le₀ hsqrt_ge1).trans hsqrt_ge1
      · rw [inv_inv]
      · rw [inv_one]; exact hsqrt_ge1
    · obtain ⟨i, hi⟩ := hS_eig_att i₁
      have hi_eq : hS_posDef.isHermitian.eigenvalues i = (Real.sqrt γ)⁻¹ := by
        simpa [d, hne.symm] using hi
      calc Real.sqrt γ = ‖hS_posDef.isHermitian.eigenvalues i ^ (-(1 : ℝ))‖ := by
            rw [hi_eq, Real.rpow_neg_one, inv_inv, Real.norm_of_nonneg hsqrt_pos.le]
        _ ≤ ‖fun k : n ↦ hS_posDef.isHermitian.eigenvalues k ^ (-(1 : ℝ))‖ :=
            norm_le_pi_norm (fun k : n ↦ hS_posDef.isHermitian.eigenvalues k ^ (-(1 : ℝ))) i
  have hS_cond : condNumber S = γ := by
    rw [condNumber_def, hS_norm, hSinv_norm, Real.mul_self_sqrt hγ_pos.le]
  let B : Matrix n n ℂ := S⁻¹ * A * S
  set M : ℝ := Matrix.optimalSpectralConst (closure D) A
  have hM_pos : 0 < M := lt_trans zero_lt_one hM
  have hSinv_det : IsUnit (S⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hS_det.ringInverse
  have hSinv_inv : (S⁻¹)⁻¹ = S := Matrix.nonsing_inv_nonsing_inv S hS_det
  have hBD : spectrum ℂ B ⊆ D := by
    have hB_eq : B = S⁻¹ * A * (S⁻¹)⁻¹ := by rw [hSinv_inv]
    rw [hB_eq, spectrum_conj_eq_of_isUnit hSinv_det]
    exact hAD
  have hupper : Matrix.optimalSpectralConst (closure D) B ≤ γ * M := by
    have h1 := Matrix.optimalSpectralConst_conj_le hS_det
      (Matrix.exists_isCSpectralSet_closure hD_open hD_bdd hAD)
    rw [← condNumber_def, hS_cond] at h1
    exact h1
  have hSx : S.toEuclideanLin x = (Real.sqrt γ : ℂ) • x := by
    rw [← hb₀, hS_act i₀]
    simp [d]
  have hSy : S.toEuclideanLin y = ((Real.sqrt γ)⁻¹ : ℂ) • y := by
    rw [← hb₁, hS_act i₁]
    simp [d, hne.symm]
  have hSinv_y : S⁻¹.toEuclideanLin y = (Real.sqrt γ : ℂ) • y := by
    have hmul : (S⁻¹ * S).toEuclideanLin y = y := by
      rw [Matrix.nonsing_inv_mul S hS_det]
      change (Matrix.toLpLin 2 2 1) y = y
      rw [Matrix.toLpLin_one, LinearMap.id_apply]
    change (Matrix.toLpLin 2 2 (S⁻¹ * S)) y = y at hmul
    rw [Matrix.toLpLin_mul, LinearMap.comp_apply] at hmul
    change S⁻¹.toEuclideanLin (S.toEuclideanLin y) = y at hmul
    rw [hSy, map_smul] at hmul
    calc S⁻¹.toEuclideanLin y
        = (Real.sqrt γ : ℂ) • (((Real.sqrt γ)⁻¹ : ℂ) • S⁻¹.toEuclideanLin y) := by
          rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'), one_smul]
      _ = (Real.sqrt γ : ℂ) • y := by rw [hmul]
  have hholo_conj : Matrix.holoCalc D f B = S⁻¹ * Matrix.holoCalc D f A * S := by
    have hB_eq : B = S⁻¹ * A * (S⁻¹)⁻¹ := by rw [hSinv_inv]
    rw [hB_eq, PaperLib.Matrix.holoCalc_conj hSinv_det hD_open hAD hf_dc.differentiableOn,
      hSinv_inv]
  have hholo_Bx : (Matrix.holoCalc D f B).toEuclideanLin x = ((γ * M : ℝ) : ℂ) • y := by
    rw [hholo_conj, Matrix.mul_assoc]
    change (Matrix.toLpLin 2 2 (S⁻¹ * (Matrix.holoCalc D f A * S))) x = _
    rw [Matrix.toLpLin_mul, Matrix.toLpLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    change S⁻¹.toEuclideanLin ((Matrix.holoCalc D f A).toEuclideanLin (S.toEuclideanLin x)) = _
    rw [hSx, map_smul, hfx_eq, map_smul, map_smul, hSinv_y, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_right_comm, Real.mul_self_sqrt hγ_pos.le]
  have hnorm_ge : γ * M ≤ ‖Matrix.holoCalc D f B‖ := by
    let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.holoCalc D f B)
    have hle := T.le_opNorm x
    change ‖(Matrix.holoCalc D f B).toEuclideanLin x‖ ≤ ‖T‖ * ‖x‖ at hle
    rw [hholo_Bx, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hγ_pos.le hM_pos.le), hy1, mul_one,
      Matrix.l2_opNorm_toEuclideanCLM, hx1, mul_one] at hle
    exact hle
  have hlower : γ * M ≤ Matrix.optimalSpectralConst (closure D) B := by
    have hbound := Matrix.norm_holoCalc_le_optimalSpectralConst_closure hD_open hD_conv hD_bdd
      hBD hf_dc
    rw [hf_unif, mul_one] at hbound
    exact hnorm_ge.trans hbound
  exact ⟨S, hS_posDef, hS_cond, le_antisymm hupper hlower⟩

/-- **Maximum similarity amplification** (Theorem 3.2, Eq. (3.3)):
if $\mathcal{M}_D(A) > 1$ and $\gamma \ge 1$, then
$\sup_{\kappa(R) \le \gamma} \mathcal{M}_D(R^{-1} A R) = \gamma \mathcal{M}_D(A)$. -/
theorem thm_similarity_amplification_sSup {D : Set ℂ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ} (hAD : spectrum ℂ A ⊆ D)
    (hM : 1 < Matrix.optimalSpectralConst (closure D) A) {γ : ℝ} (hγ : 1 ≤ γ) :
    sSup {r : ℝ | ∃ R : Matrix n n ℂ,
      IsUnit R.det ∧ condNumber R ≤ γ ∧
        r = Matrix.optimalSpectralConst (closure D) (R⁻¹ * A * R)} =
      γ * Matrix.optimalSpectralConst (closure D) A := by
  have hnt : Nontrivial n :=
    Matrix.nontrivial_of_one_lt_optimalSpectralConst hD_bdd.isCompact_closure
      (hAD.trans subset_closure) hM
  have hM_nn : 0 ≤ Matrix.optimalSpectralConst (closure D) A :=
    zero_le_one.trans hM.le
  obtain ⟨S, hS_posDef, hS_cond, hS_eq⟩ :=
    thm_similarity_amplification hD_open hD_conv hD_bdd hAD hM hγ
  have hmem : γ * Matrix.optimalSpectralConst (closure D) A ∈
      {r : ℝ | ∃ R : Matrix n n ℂ,
        IsUnit R.det ∧ condNumber R ≤ γ ∧
          r = Matrix.optimalSpectralConst (closure D) (R⁻¹ * A * R)} :=
    ⟨S, (Matrix.isUnit_iff_isUnit_det _).mp hS_posDef.isUnit, hS_cond.le, hS_eq.symm⟩
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_)
      (le_csSup ⟨γ * Matrix.optimalSpectralConst (closure D) A, ?_⟩ hmem)
  · rintro r ⟨R, hR_det, hR_cond, rfl⟩
    have h1 := Matrix.optimalSpectralConst_conj_le hR_det
      (Matrix.exists_isCSpectralSet_closure hD_open hD_bdd hAD)
    rw [← condNumber_def] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hR_cond hM_nn)
  · rintro r ⟨R, hR_det, hR_cond, rfl⟩
    have h1 := Matrix.optimalSpectralConst_conj_le hR_det
      (Matrix.exists_isCSpectralSet_closure hD_open hD_bdd hAD)
    rw [← condNumber_def] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hR_cond hM_nn)

end ExtremalPairAndAmplification

/-! ### 3. Abstract Transfer Theorem -/

section AbstractTransfer

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Abstract similarity transfer theorem**: suppose
$\mathcal{K}(B)$ is a $C$-spectral set for every $B \in M_n(\mathbb{C})$, $D \subset \mathbb{C}$
is a bounded convex open domain containing $\sigma(A)$, and $\gamma > 1$ satisfies
$\mathcal{K}(S^{-1} A S) \Subset D$ whenever $S$ is invertible with $\kappa(S) < \gamma$. Then
$\overline{D}$ is a $\max\{1, C / \gamma\}$-spectral set for $A$, i.e.
$\mathcal{M}_D(A) \le \max\{1, C / \gamma\}$. -/
theorem thm_abstract_transfer {K : Matrix n n ℂ → Set ℂ} {C : ℝ}
    (hK_spec : ∀ B : Matrix n n ℂ, B.IsCSpectralSet (K B) C)
    {A : Matrix n n ℂ} {D : Set ℂ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) (hAD : spectrum ℂ A ⊆ D) {γ : ℝ} (hγ : 1 < γ)
    (hK_sub : ∀ S : Matrix n n ℂ,
      IsUnit S.det → condNumber S < γ → CompactSubsetOpen (K (S⁻¹ * A * S)) D) :
    Matrix.optimalSpectralConst (closure D) A ≤ max 1 (C / γ) := by
  set M : ℝ := Matrix.optimalSpectralConst (closure D) A
  have hM_ge1 : 1 ≤ M := Matrix.one_le_optimalSpectralConst_closure hD_open hD_bdd hAD
  rcases eq_or_lt_of_le hM_ge1 with hM1 | hM_gt1
  · exact hM1.symm.le.trans (le_max_left 1 _)
  · have hnt : Nontrivial n :=
      Matrix.nontrivial_of_one_lt_optimalSpectralConst hD_bdd.isCompact_closure
        (hAD.trans subset_closure) hM_gt1
    have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt1
    have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
    have hstep : ∀ lam : ℝ, 1 < lam → lam < γ → lam * M ≤ C := by
      intro lam hlam1 hlamγ
      obtain ⟨S, hS_posDef, hS_cond, hS_eq⟩ :=
        thm_similarity_amplification hD_open hD_conv hD_bdd hAD hM_gt1 hlam1.le
      let B : Matrix n n ℂ := S⁻¹ * A * S
      have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_posDef.isUnit
      have hSinv_det : IsUnit (S⁻¹).det := by
        rw [Matrix.det_nonsing_inv]
        exact hS_det.ringInverse
      have hBD : spectrum ℂ B ⊆ D := by
        have hB_eq : B = S⁻¹ * A * (S⁻¹)⁻¹ := by
          rw [Matrix.nonsing_inv_nonsing_inv S hS_det]
        rw [hB_eq, spectrum_conj_eq_of_isUnit hSinv_det]
        exact hAD
      have hKB_sub : CompactSubsetOpen (K B) D := hK_sub S hS_det (hS_cond.trans_lt hlamγ)
      obtain ⟨_, _, hKBD⟩ := compactSubsetOpen_iff.mp hKB_sub
      have hKB_spec := (Matrix.isCSpectralSet_iff_holoCalc (K B) C B).mp (hK_spec B)
      have hC_nn : 0 ≤ C := zero_le_one.trans hKB_spec.2.2.1
      rw [← hS_eq, Matrix.optimalSpectralConst_closure_eq_sSup hD_open hD_conv hD_bdd hBD]
      refine csSup_le ?_ ?_
      · refine ⟨1, fun _ ↦ 1, diffContOnCl_const, ?_, ?_⟩
        · rw [Complex.uniformNormOn_const (1 : ℂ)
            (Matrix.nonempty_of_spectrum_subset hBD).closure, norm_one]
        · rw [PaperLib.Matrix.holoCalc_one hD_open hBD, ← Matrix.diagonal_one,
            Matrix.l2_opNorm_diagonal]
          simp
      · rintro r ⟨f, hf_dc, hf_u, rfl⟩
        have h1 : ‖Matrix.holoCalc D f B‖ ≤ C * Complex.uniformNormOn f (K B) :=
          hKB_spec.2.2.2 D hD_open hKBD f hf_dc.differentiableOn
        have hbdd : BddAbove ((fun z ↦ ‖f z‖) '' closure D) :=
          hD_bdd.isCompact_closure.bddAbove_image
            (continuous_norm.comp_continuousOn hf_dc.continuousOn)
        have h2 : Complex.uniformNormOn f (K B) ≤ Complex.uniformNormOn f (closure D) :=
          Complex.uniformNormOn_mono (hKBD.trans subset_closure) hbdd
        exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans hf_u) hC_nn).trans_eq (mul_one C))
    have hγM_le : γ * M ≤ C := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      set δ : ℝ := min ((γ - 1) / 2) (ε / (2 * M))
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      set lam : ℝ := γ - δ
      have hlam1 : 1 < lam := by
        have hle1 : δ ≤ (γ - 1) / 2 := min_le_left _ _
        dsimp only [lam]
        linarith
      have hlamγ : lam < γ := by
        dsimp only [lam]
        linarith
      have hlam_step := hstep lam hlam1 hlamγ
      have hδM : δ * M ≤ ε / 2 := by
        calc δ * M ≤ (ε / (2 * M)) * M :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
          _ = ε / 2 := by field_simp [hM_pos.ne']
      have hcalc : γ * M = lam * M + δ * M := by
        dsimp only [lam]
        ring
      linarith
    exact ((le_div_iff₀ hγ_pos).mpr (by linarith)).trans (le_max_right 1 _)

end AbstractTransfer

end Papers.arxiv_2608_09866

end
