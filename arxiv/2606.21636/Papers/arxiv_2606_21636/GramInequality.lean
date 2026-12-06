module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Scarlatti, "Second order mixed
   moment inequalities based on Gram matrices", arXiv:2606.21636,
   https://arxiv.org/abs/2606.21636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_21636.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Gram-Matrix Mixed Moment Inequalities

This module formalizes Section 2 of Sergio Scarlatti, *"Second order mixed moment inequalities
based on Gram matrices"* (`arXiv:2606.21636`, June 2026), including Theorem 1 (general $N$-variable
Gram and $L^2$ mixed-moment bounds) and Remarks 1–3 (covariance and correlation matrices, $N=3$
Lupu–Tănase and Walker specializations, $N=4$ explicit determinant bound, and basis reduction when
the conditioning Gram block is only positive semidefinite).

## Main declarations

* `gram_proj_inner_eq`: $\langle P X_i, P X_j \rangle = \pi_{ij \mid S}$ when $G_S \succ 0$.
* `gram_residual_norm_sq_eq`: $\|X_i - P X_i\|^2 = \Delta_{i \mid S}$ when $G_S \succ 0$.
* `gram_residual_sq_le`: Theorem 1, Equation (5),
  $(g_{ij} - \pi_{ij \mid S})^2 \le \Delta_{i \mid S} \Delta_{j \mid S}$.
* `gram_entry_sq_le`: Theorem 1, Equation (6),
  $g_{ij}^2 \le (|\pi_{ij \mid S}| + \sqrt{\Delta_{i \mid S} \Delta_{j \mid S}})^2$.
* `lp_expectation_sq_le`: Theorem 1, Equation (7) for $X_1, \dots, X_N \in L^2(\Omega, \mu)$.
* `covariance_entry_sq_le`, `correlation_entry_sq_le`: Remark 1 off-diagonal bounds.
* `gramProjInner_singleton`, `gramResidualSq_singleton`, `gram_three_dim_ineq`,
  `lupu_tanase_three_dim_ineq`, `walker_three_dim_ineq`: Remark 2(a), Equation (9), Lupu–Tănase
  Theorem 3.1, and Walker's inequality.
* `gramProjInner_four_dim`, `gramResidualSq_four_dim`, `gram_four_dim_ineq`,
  `gram_four_dim_reduces_to_three_dim`: Remark 2(b), Equation (10) and its reduction to
  Equation (9).
* `gram_posSemidef_basis_reduction`: Remark 3 basis-subset reduction for singular $G_S$.

## Source correspondence

* Theorem 1, Equations (5)–(7) (`Sesca_Gram_CR.tex`, lines 54–87, proof lines 184–307).
* Remark 1 (`Sesca_Gram_CR.tex`, lines 88–90).
* Remark 2(a), Equation (9) (`Sesca_Gram_CR.tex`, lines 92–129).
* Remark 2(b), Equation (10) (`Sesca_Gram_CR.tex`, lines 130–179).
* Remark 3 (`Sesca_Gram_CR.tex`, lines 180–182).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2606_21636

section GeneralGramTheorem

variable {n E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq n]

omit [DecidableEq n] in
/-- Conditioning subspace $V = \mathrm{span}\{X_h : h \in S\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def conditioningSubspace (X : n → E) (S : Finset n) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun s : S ↦ X s.1))

omit [DecidableEq n] in
lemma conditioningSubspace_def (X : n → E) (S : Finset n) :
    conditioningSubspace X S = Submodule.span ℝ (Set.range (fun s : S ↦ X s.1)) := rfl

omit [DecidableEq n] in
lemma finiteDimensional_conditioningSubspace (X : n → E) (S : Finset n) :
    FiniteDimensional ℝ (conditioningSubspace X S) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

omit [DecidableEq n] in
/-- Orthogonal projection of $X_i$ onto $V = \mathrm{span}\{X_h : h \in S\}$. -/
@[nolint defsWithUnderscore]
noncomputable def gramProjVec (X : n → E) (S : Finset n) (i : n) : E :=
  have : (conditioningSubspace X S).HasOrthogonalProjection :=
    have := finiteDimensional_conditioningSubspace X S; inferInstance
  (conditioningSubspace X S).starProjection (X i)

omit [DecidableEq n] in
/-- Residual vector $R_i = X_i - P_V X_i$ orthogonal to $V = \mathrm{span}\{X_h : h \in S\}$. -/
@[nolint defsWithUnderscore]
noncomputable def gramResVec (X : n → E) (S : Finset n) (i : n) : E :=
  X i - gramProjVec X S i

omit [DecidableEq n] in
lemma gramProjVec_mem (X : n → E) (S : Finset n) (i : n) :
    gramProjVec X S i ∈ conditioningSubspace X S := by
  have : (conditioningSubspace X S).HasOrthogonalProjection :=
    have := finiteDimensional_conditioningSubspace X S; inferInstance
  exact (conditioningSubspace X S).starProjection_apply_mem (X i)

omit [DecidableEq n] in
lemma gramResVec_mem_orthogonal (X : n → E) (S : Finset n) (i : n) :
    gramResVec X S i ∈ (conditioningSubspace X S)ᗮ := by
  have : (conditioningSubspace X S).HasOrthogonalProjection :=
    have := finiteDimensional_conditioningSubspace X S; inferInstance
  exact (conditioningSubspace X S).sub_starProjection_mem_orthogonal (X i)

omit [DecidableEq n] in
lemma inner_gramProjVec_gramResVec (X : n → E) (S : Finset n) (i j : n) :
    ⟪gramProjVec X S i, gramResVec X S j⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (gramProjVec_mem X S i) (gramResVec_mem_orthogonal X S j)

omit [DecidableEq n] in
lemma inner_gramResVec_gramProjVec (X : n → E) (S : Finset n) (i j : n) :
    ⟪gramResVec X S i, gramProjVec X S j⟫_ℝ = 0 :=
  Submodule.inner_left_of_mem_orthogonal (gramProjVec_mem X S j) (gramResVec_mem_orthogonal X S i)

omit [DecidableEq n] in
/-- Orthogonal decomposition of inner products:
$\langle X_i, X_j \rangle = \langle P X_i, P X_j \rangle + \langle R_i, R_j \rangle$. -/
lemma inner_eq_inner_proj_add_inner_res (X : n → E) (S : Finset n) (i j : n) :
    ⟪X i, X j⟫_ℝ = ⟪gramProjVec X S i, gramProjVec X S j⟫_ℝ +
      ⟪gramResVec X S i, gramResVec X S j⟫_ℝ := by
  have hi : X i = gramProjVec X S i + gramResVec X S i := (add_sub_cancel _ _).symm
  have hj : X j = gramProjVec X S j + gramResVec X S j := (add_sub_cancel _ _).symm
  conv_lhs => rw [hi, hj]
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_gramProjVec_gramResVec, inner_gramResVec_gramProjVec]
  ring

omit [DecidableEq n] in
private lemma exists_proj_coeffs (X : n → E) (S : Finset n) (i : n) :
    ∃ c : S → ℝ, gramProjVec X S i = ∑ s : S, c s • X s.1 ∧
      (gramBlock X S) *ᵥ c = gramCrossVec X S i := by
  obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (gramProjVec_mem X S i)
  have hsum_eq : ∑ s : S, c₀ s • X s.1 = gramProjVec X S i := by
    rw [← hc₀, Finsupp.sum_fintype]
    intro _; simp
  refine ⟨fun s ↦ c₀ s, hsum_eq.symm, ?_⟩
  ext t
  have ht_mem : X t.1 ∈ conditioningSubspace X S := Submodule.subset_span ⟨t, rfl⟩
  have h_orth : ⟪X t.1, gramResVec X S i⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal ht_mem (gramResVec_mem_orthogonal X S i)
  have h_eq : ⟪X t.1, gramProjVec X S i⟫_ℝ = ⟪X i, X t.1⟫_ℝ := by
    have hsub : ⟪X t.1, X i⟫_ℝ - ⟪X t.1, gramProjVec X S i⟫_ℝ = 0 := by
      simpa [gramResVec, inner_sub_right] using h_orth
    have hcomm : ⟪X i, X t.1⟫_ℝ = ⟪X t.1, X i⟫_ℝ := real_inner_comm _ _
    linarith
  rw [Matrix.mulVec, dotProduct, gramCrossVec_apply, ← h_eq, ← hsum_eq, inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_right, gramBlock_apply, mul_comm]

/-- When $G_S$ is positive definite, the projection inner product satisfies
$\langle P X_i, P X_j \rangle = \pi_{ij \mid S} = g_i^T G_S^{-1} g_j$. -/
theorem gram_proj_inner_eq {X : n → E} {S : Finset n} (hGS : (gramBlock X S).PosDef) (i j : n) :
    ⟪gramProjVec X S i, gramProjVec X S j⟫_ℝ = gramProjInner X S i j := by
  obtain ⟨ci, hci_sum, hci_norm⟩ := exists_proj_coeffs X S i
  have hunit : IsUnit (gramBlock X S).det := hGS.det_pos.ne'.isUnit
  have hci_inv : ci = (gramBlock X S)⁻¹ *ᵥ gramCrossVec X S i := by
    calc ci = (1 : Matrix S S ℝ) *ᵥ ci := (Matrix.one_mulVec ci).symm
      _ = ((gramBlock X S)⁻¹ * gramBlock X S) *ᵥ ci := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (gramBlock X S)⁻¹ *ᵥ ((gramBlock X S) *ᵥ ci) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (gramBlock X S)⁻¹ *ᵥ gramCrossVec X S i := by rw [hci_norm]
  have h_inner : ⟪gramProjVec X S i, gramProjVec X S j⟫_ℝ = ci ⬝ᵥ gramCrossVec X S j := by
    rw [hci_sum, sum_inner, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs_mem : X s.1 ∈ conditioningSubspace X S := Submodule.subset_span ⟨s, rfl⟩
    have h_orth : ⟪X s.1, gramResVec X S j⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hs_mem (gramResVec_mem_orthogonal X S j)
    have h_eq : ⟪X s.1, gramProjVec X S j⟫_ℝ = ⟪X j, X s.1⟫_ℝ := by
      have hsub : ⟪X s.1, X j⟫_ℝ - ⟪X s.1, gramProjVec X S j⟫_ℝ = 0 := by
        simpa [gramResVec, inner_sub_right] using h_orth
      have hcomm : ⟪X j, X s.1⟫_ℝ = ⟪X s.1, X j⟫_ℝ := real_inner_comm _ _
      linarith
    rw [inner_smul_left, RCLike.conj_to_real, h_eq, gramCrossVec_apply]
  rw [h_inner, hci_inv, gramProjInner_def]
  have hsymm : ∀ s t : S, (gramBlock X S)⁻¹ s t = (gramBlock X S)⁻¹ t s := by
    intro s t
    have htr : (gramBlock X S)⁻¹ᵀ = (gramBlock X S)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, (gramBlock_isSymm X S).eq]
    exact congrFun (congrFun htr t) s
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hsymm s t]
  ring

/-- When $G_S$ is positive definite, the squared norm of the residual vector satisfies
$\|R_i\|^2 = \Delta_{i \mid S} = g_{ii} - g_i^T G_S^{-1} g_i$. -/
theorem gram_residual_norm_sq_eq {X : n → E} {S : Finset n} (hGS : (gramBlock X S).PosDef)
    (i : n) :
    ‖gramResVec X S i‖ ^ 2 = gramResidualSq X S i := by
  rw [← real_inner_self_eq_norm_sq, gramResidualSq_def, ← gram_proj_inner_eq hGS i i]
  have h := inner_eq_inner_proj_add_inner_res X S i i
  linarith

lemma gramResidualSq_nonneg {X : n → E} {S : Finset n} (hGS : (gramBlock X S).PosDef) (i : n) :
    0 ≤ gramResidualSq X S i := by
  rw [← gram_residual_norm_sq_eq hGS i]
  exact sq_nonneg _

/-- **Theorem 1, Equation (5)**: for any positive definite conditioning block
$G_S$, $(g_{ij} - \pi_{ij \mid S})^2 \le \Delta_{i \mid S} \Delta_{j \mid S}$. -/
theorem gram_residual_sq_le {X : n → E} {S : Finset n} (hGS : (gramBlock X S).PosDef) (i j : n) :
    (⟪X i, X j⟫_ℝ - gramProjInner X S i j) ^ 2 ≤ gramResidualSq X S i * gramResidualSq X S j := by
  have h_diff : ⟪X i, X j⟫_ℝ - gramProjInner X S i j = ⟪gramResVec X S i, gramResVec X S j⟫_ℝ := by
    rw [← gram_proj_inner_eq hGS i j, inner_eq_inner_proj_add_inner_res X S i j]
    ring
  rw [h_diff, ← gram_residual_norm_sq_eq hGS i, ← gram_residual_norm_sq_eq hGS j, ← mul_pow]
  have hcs : |⟪gramResVec X S i, gramResVec X S j⟫_ℝ| ≤ ‖gramResVec X S i‖ * ‖gramResVec X S j‖ :=
    abs_real_inner_le_norm _ _
  calc ⟪gramResVec X S i, gramResVec X S j⟫_ℝ ^ 2
      = |⟪gramResVec X S i, gramResVec X S j⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖gramResVec X S i‖ * ‖gramResVec X S j‖) ^ 2 := by gcongr

/-- **Theorem 1** (absolute-value form):
$|g_{ij}| \le |\pi_{ij \mid S}| + \sqrt{\Delta_{i \mid S} \Delta_{j \mid S}}$. -/
theorem gram_abs_entry_le {X : n → E} {S : Finset n} (hGS : (gramBlock X S).PosDef) (i j : n) :
    |⟪X i, X j⟫_ℝ| ≤ |gramProjInner X S i j| +
      Real.sqrt (gramResidualSq X S i * gramResidualSq X S j) := by
  have hres := gram_residual_sq_le hGS i j
  have habs_res : |⟪X i, X j⟫_ℝ - gramProjInner X S i j| ≤
      Real.sqrt (gramResidualSq X S i * gramResidualSq X S j) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hres
  have htri : |⟪X i, X j⟫_ℝ| ≤
      |gramProjInner X S i j| + |⟪X i, X j⟫_ℝ - gramProjInner X S i j| := by
    simpa [add_sub_cancel] using
      abs_add_le (gramProjInner X S i j) (⟪X i, X j⟫_ℝ - gramProjInner X S i j)
  linarith

/-- **Theorem 1, Equation (6)**:
$g_{ij}^2 \le \left(|\pi_{ij \mid S}| + \sqrt{\Delta_{i \mid S} \Delta_{j \mid S}}\right)^2$. -/
theorem gram_entry_sq_le {X : n → E} {S : Finset n} (hGS : (gramBlock X S).PosDef) (i j : n) :
    ⟪X i, X j⟫_ℝ ^ 2 ≤ (|gramProjInner X S i j| +
      Real.sqrt (gramResidualSq X S i * gramResidualSq X S j)) ^ 2 := by
  have habs := gram_abs_entry_le hGS i j
  calc ⟪X i, X j⟫_ℝ ^ 2
      = |⟪X i, X j⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (|gramProjInner X S i j| +
          Real.sqrt (gramResidualSq X S i * gramResidualSq X S j)) ^ 2 := by
        gcongr

/-- **Theorem 1, Equation (7)** ($L^2(\Omega, \mu)$ expectation form): for square-integrable
random variables $X_1, \dots, X_N \in L^2(\Omega, \mu)$ whose principal Gram block on $S_{ij}^-$
is positive definite:
$(E[X_i X_j])^2 \le
(|\pi_{ij \mid S_{ij}^-}| +
\sqrt{\Delta_{i \mid S_{ij}^-} \Delta_{j \mid S_{ij}^-}})^2$. -/
theorem lp_expectation_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype n] (X : n → Lp ℝ 2 μ) {i j : n}
    (hGS : (gramBlock X (offPairSet i j)).PosDef) :
    (∫ ω, X i ω * X j ω ∂μ) ^ 2 ≤
      (|gramProjInner X (offPairSet i j) i j| +
        Real.sqrt (gramResidualSq X (offPairSet i j) i *
          gramResidualSq X (offPairSet i j) j)) ^ 2 := by
  rw [← lp_inner_eq_integral (X i) (X j)]
  exact gram_entry_sq_le hGS i j

end GeneralGramTheorem

section Remarks

section Remark1

variable {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private lemma centered_memLp (X : n → Ω → ℝ) (hX : ∀ h, MemLp (X h) 2 μ) (h : n) :
    MemLp (fun ω ↦ X h ω - ∫ ω', X h ω' ∂μ) 2 μ :=
  (hX h).sub (memLp_const (∫ ω', X h ω' ∂μ))

/-- Centered random variable $\widetilde{X}_h = X_h - E[X_h]$ in $L^2(\mu)$. -/
@[nolint defsWithUnderscore]
noncomputable def centeredLp (X : n → Ω → ℝ) (hX : ∀ h, MemLp (X h) 2 μ) (h : n) : Lp ℝ 2 μ :=
  (centered_memLp X hX h).toLp (fun ω ↦ X h ω - ∫ ω', X h ω' ∂μ)

/-- **Remark 1 (Covariance matrix)**: since $\mathrm{Cov}(X, X) = G(X - E[X])$,
Theorem 1 bounds any off-diagonal covariance $\sigma_{ij}$ in terms of the remaining entries of
the covariance matrix whenever the conditioning block is positive definite. -/
theorem covariance_entry_sq_le (X : n → Ω → ℝ) (hX : ∀ h, MemLp (X h) 2 μ) {i j : n}
    (hCov : (gramBlock (centeredLp X hX) (offPairSet i j)).PosDef) :
    cov[X i, X j; μ] ^ 2 ≤
      (|gramProjInner (centeredLp X hX) (offPairSet i j) i j| +
        Real.sqrt (gramResidualSq (centeredLp X hX) (offPairSet i j) i *
          gramResidualSq (centeredLp X hX) (offPairSet i j) j)) ^ 2 := by
  have hcov : cov[X i, X j; μ] = ⟪centeredLp X hX i, centeredLp X hX j⟫_ℝ := by
    rw [covariance, lp_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(centered_memLp X hX i).coeFn_toLp,
      (centered_memLp X hX j).coeFn_toLp] with ω hωi hωj
    simp [centeredLp, hωi, hωj]
  rw [hcov]
  exact gram_entry_sq_le hCov i j

/-- Component-wise standardized random variable $Z_h = (X_h - E[X_h]) / \sqrt{\mathrm{Var}(X_h)}$
in $L^2(\mu)$. -/
@[nolint defsWithUnderscore]
noncomputable def standardizedLp (X : n → Ω → ℝ) (hX : ∀ h, MemLp (X h) 2 μ) (h : n) : Lp ℝ 2 μ :=
  (Real.sqrt (Var[X h; μ]))⁻¹ • centeredLp X hX h

/-- **Remark 1 (Correlation matrix)**: for standardized
$Z_h = (X_h - E[X_h])/\sqrt{\mathrm{Var}(X_h)}$ with $\mathrm{Var}(X_h) > 0$,
$R = \mathrm{Corr}(X, X) = G(Z)$, so Theorem 1 bounds any off-diagonal correlation $r_{ij}$ in
terms of the remaining entries of $R$. -/
theorem correlation_entry_sq_le (X : n → Ω → ℝ) (hX : ∀ h, MemLp (X h) 2 μ)
    (hvar : ∀ h, 0 < Var[X h; μ]) {i j : n}
    (hR : (gramBlock (standardizedLp X hX) (offPairSet i j)).PosDef) :
    (cov[X i, X j; μ] / Real.sqrt (Var[X i; μ] * Var[X j; μ])) ^ 2 ≤
      (|gramProjInner (standardizedLp X hX) (offPairSet i j) i j| +
        Real.sqrt (gramResidualSq (standardizedLp X hX) (offPairSet i j) i *
          gramResidualSq (standardizedLp X hX) (offPairSet i j) j)) ^ 2 := by
  have hcorr : cov[X i, X j; μ] / Real.sqrt (Var[X i; μ] * Var[X j; μ]) =
      ⟪standardizedLp X hX i, standardizedLp X hX j⟫_ℝ := by
    have hcov : cov[X i, X j; μ] = ⟪centeredLp X hX i, centeredLp X hX j⟫_ℝ := by
      rw [covariance, lp_inner_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [(centered_memLp X hX i).coeFn_toLp,
        (centered_memLp X hX j).coeFn_toLp] with ω hωi hωj
      simp [centeredLp, hωi, hωj]
    rw [standardizedLp, standardizedLp, inner_smul_left, inner_smul_right,
      ← hcov, Real.sqrt_mul (hvar i).le, div_eq_mul_inv, mul_inv]
    simp only [starRingEnd_apply, star_trivial]
    ring
  rw [hcorr]
  exact gram_entry_sq_le hR i j

end Remark1

section Remark2a

variable {n E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq n]

omit [DecidableEq n] in
lemma gramBlock_singleton_posDef {X : n → E} {k : n} (hk : 0 < ⟪X k, X k⟫_ℝ) :
    (gramBlock X {k}).PosDef := by
  rw [gramBlock_def, Matrix.posDef_gram_iff_linearIndependent]
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have hsum : c default • X k = 0 := by
    simpa using hc
  have hnorm : c default = 0 := by
    rcases smul_eq_zero.mp hsum with hc0 | hX0
    · exact hc0
    · exfalso
      rw [hX0, inner_zero_left] at hk
      exact lt_irrefl 0 hk
  have hs_eq : s = default := Subsingleton.elim s default
  simpa [hs_eq] using hnorm

lemma gramProjInner_singleton {X : n → E} {k : n} (hk : 0 < ⟪X k, X k⟫_ℝ) (i j : n) :
    gramProjInner X {k} i j = ⟪X i, X k⟫_ℝ * ⟪X j, X k⟫_ℝ / ⟪X k, X k⟫_ℝ := by
  let invMat : Matrix ({k} : Finset n) ({k} : Finset n) ℝ :=
    Matrix.of fun _ _ ↦ (⟪X k, X k⟫_ℝ)⁻¹
  have hmul : (gramBlock X {k}) * invMat = 1 := by
    ext a b
    have hb : b.1 = k := Finset.mem_singleton.mp b.2
    have hab : a = b := Subsingleton.elim a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [hab, ↓reduceIte]
    have huniv : (Finset.univ : Finset ({k} : Finset n)) = {b} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x b
    rw [huniv, Finset.sum_singleton]
    simp only [invMat, Matrix.of_apply, gramBlock_apply, hb, mul_inv_cancel₀ hk.ne']
  have hinv : (gramBlock X {k})⁻¹ = invMat := Matrix.inv_eq_right_inv hmul
  rw [gramProjInner_def, hinv]
  have huniv : (Finset.univ : Finset ({k} : Finset n)) = {⟨k, Finset.mem_singleton_self k⟩} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim x ⟨k, Finset.mem_singleton_self k⟩
  simp only [dotProduct, Matrix.mulVec, huniv, Finset.sum_singleton, invMat, Matrix.of_apply,
    gramCrossVec_apply, div_eq_mul_inv]
  ring

lemma gramResidualSq_singleton {X : n → E} {k : n} (hk : 0 < ⟪X k, X k⟫_ℝ) (i : n) :
    gramResidualSq X {k} i = ⟪X i, X i⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ := by
  rw [gramResidualSq_def, gramProjInner_singleton hk i i, sq]

omit [DecidableEq n] in
/-- **Remark 2(a), Equation (9)**: for $N=3$ with conditioning index $k$ and
$g_{kk} > 0$,
$$g_{ij}^2 g_{kk}^2 \le \left(|g_{ik} g_{jk}| +
\sqrt{(g_{ii} g_{kk} - g_{ik}^2)(g_{jj} g_{kk} - g_{jk}^2)}\right)^2.$$ -/
theorem gram_three_dim_ineq (X : n → E) (i j k : n) (hk : 0 < ⟪X k, X k⟫_ℝ) :
    ⟪X i, X j⟫_ℝ ^ 2 * ⟪X k, X k⟫_ℝ ^ 2 ≤
      (|⟪X i, X k⟫_ℝ * ⟪X j, X k⟫_ℝ| +
        Real.sqrt ((⟪X i, X i⟫_ℝ * ⟪X k, X k⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2) *
          (⟪X j, X j⟫_ℝ * ⟪X k, X k⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2))) ^ 2 := by
  classical
  have hGS := gramBlock_singleton_posDef (X := X) hk
  have h6 := gram_entry_sq_le hGS i j
  rw [gramProjInner_singleton hk i j, gramResidualSq_singleton hk i,
    gramResidualSq_singleton hk j] at h6
  have hi_div : 0 ≤ ⟪X i, X i⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ := by
    have hri := gramResidualSq_nonneg hGS i
    rwa [gramResidualSq_singleton hk i] at hri
  have hj_div : 0 ≤ ⟪X j, X j⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ := by
    have hrj := gramResidualSq_nonneg hGS j
    rwa [gramResidualSq_singleton hk j] at hrj
  have h_scale : (|⟪X i, X k⟫_ℝ * ⟪X j, X k⟫_ℝ / ⟪X k, X k⟫_ℝ| +
      Real.sqrt ((⟪X i, X i⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ) *
        (⟪X j, X j⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ))) * ⟪X k, X k⟫_ℝ =
      |⟪X i, X k⟫_ℝ * ⟪X j, X k⟫_ℝ| +
        Real.sqrt ((⟪X i, X i⟫_ℝ * ⟪X k, X k⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2) *
          (⟪X j, X j⟫_ℝ * ⟪X k, X k⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2)) := by
    rw [add_mul, abs_div, abs_of_pos hk, div_mul_cancel₀ _ hk.ne']
    congr 1
    calc Real.sqrt ((⟪X i, X i⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ) *
            (⟪X j, X j⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ)) * ⟪X k, X k⟫_ℝ
        = Real.sqrt ((⟪X i, X i⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ) *
            (⟪X j, X j⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ)) *
            Real.sqrt (⟪X k, X k⟫_ℝ ^ 2) := by rw [Real.sqrt_sq hk.le]
      _ = Real.sqrt (((⟪X i, X i⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ) *
            (⟪X j, X j⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ)) * ⟪X k, X k⟫_ℝ ^ 2) := by
            rw [← Real.sqrt_mul (mul_nonneg hi_div hj_div)]
      _ = Real.sqrt ((⟪X i, X i⟫_ℝ * ⟪X k, X k⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2) *
            (⟪X j, X j⟫_ℝ * ⟪X k, X k⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2)) := by
            congr 1
            field_simp [hk.ne']
  calc ⟪X i, X j⟫_ℝ ^ 2 * ⟪X k, X k⟫_ℝ ^ 2
      ≤ (|⟪X i, X k⟫_ℝ * ⟪X j, X k⟫_ℝ / ⟪X k, X k⟫_ℝ| +
          Real.sqrt ((⟪X i, X i⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ) *
            (⟪X j, X j⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ))) ^ 2 * ⟪X k, X k⟫_ℝ ^ 2 := by
        gcongr
    _ = ((|⟪X i, X k⟫_ℝ * ⟪X j, X k⟫_ℝ / ⟪X k, X k⟫_ℝ| +
          Real.sqrt ((⟪X i, X i⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ) *
            (⟪X j, X j⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2 / ⟪X k, X k⟫_ℝ))) * ⟪X k, X k⟫_ℝ) ^ 2 := by
        ring
    _ = (|⟪X i, X k⟫_ℝ * ⟪X j, X k⟫_ℝ| +
          Real.sqrt ((⟪X i, X i⟫_ℝ * ⟪X k, X k⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2) *
            (⟪X j, X j⟫_ℝ * ⟪X k, X k⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2))) ^ 2 := by
        rw [h_scale]

omit [DecidableEq n] in
/-- **Remark 2(a) algebraic identity** (`Sesca_Gram_CR.tex`, lines 115–128):
$$(|ab| + \sqrt{(Ac - a^2)(Bc - b^2)})^2 =
ABc^2 - (|a|\sqrt{Bc - b^2} - |b|\sqrt{Ac - a^2})^2.$$ -/
theorem lupu_tanase_algebraic_identity {A B c a b : ℝ} (ha : a ^ 2 ≤ A * c) (hb : b ^ 2 ≤ B * c) :
    (|a * b| + Real.sqrt ((A * c - a ^ 2) * (B * c - b ^ 2))) ^ 2 =
      A * B * c ^ 2 - (|a| * Real.sqrt (B * c - b ^ 2) - |b| * Real.sqrt (A * c - a ^ 2)) ^ 2 := by
  have ha0 : 0 ≤ A * c - a ^ 2 := sub_nonneg.mpr ha
  have hb0 : 0 ≤ B * c - b ^ 2 := sub_nonneg.mpr hb
  rw [Real.sqrt_mul ha0, abs_mul]
  set u := Real.sqrt (A * c - a ^ 2)
  set v := Real.sqrt (B * c - b ^ 2)
  have hu2 : u ^ 2 = A * c - a ^ 2 := Real.sq_sqrt ha0
  have hv2 : v ^ 2 = B * c - b ^ 2 := Real.sq_sqrt hb0
  have ha_sq : |a| ^ 2 = a ^ 2 := sq_abs a
  have hb_sq : |b| ^ 2 = b ^ 2 := sq_abs b
  calc (|a| * |b| + u * v) ^ 2
      = |a| ^ 2 * |b| ^ 2 + 2 * |a| * |b| * u * v + u ^ 2 * v ^ 2 := by ring
    _ = a ^ 2 * b ^ 2 + 2 * |a| * |b| * u * v + (A * c - a ^ 2) * (B * c - b ^ 2) := by
        rw [ha_sq, hb_sq, hu2, hv2]
    _ = A * B * c ^ 2 -
          (a ^ 2 * (B * c - b ^ 2) - 2 * |a| * |b| * u * v + b ^ 2 * (A * c - a ^ 2)) := by
        ring
    _ = A * B * c ^ 2 - (|a| ^ 2 * v ^ 2 - 2 * |a| * |b| * u * v + |b| ^ 2 * u ^ 2) := by
        rw [ha_sq, hb_sq, hu2, hv2]
    _ = A * B * c ^ 2 - (|a| * v - |b| * u) ^ 2 := by ring

omit [DecidableEq n] in
/-- **Remark 2(a)** (Lupu–Tănase Theorem 3.1 recovery):
$$g_{ij}^2 g_{kk}^2 \le g_{ii} g_{jj} g_{kk}^2 -
\left(|g_{ik}|\sqrt{g_{jj} g_{kk} - g_{jk}^2} -
|g_{jk}|\sqrt{g_{ii} g_{kk} - g_{ik}^2}\right)^2.$$ -/
theorem lupu_tanase_three_dim_ineq (X : n → E) (i j k : n) (hk : 0 < ⟪X k, X k⟫_ℝ) :
    ⟪X i, X j⟫_ℝ ^ 2 * ⟪X k, X k⟫_ℝ ^ 2 ≤
      ⟪X i, X i⟫_ℝ * ⟪X j, X j⟫_ℝ * ⟪X k, X k⟫_ℝ ^ 2 -
        (|⟪X i, X k⟫_ℝ| * Real.sqrt (⟪X j, X j⟫_ℝ * ⟪X k, X k⟫_ℝ - ⟪X j, X k⟫_ℝ ^ 2) -
          |⟪X j, X k⟫_ℝ| * Real.sqrt (⟪X i, X i⟫_ℝ * ⟪X k, X k⟫_ℝ - ⟪X i, X k⟫_ℝ ^ 2)) ^ 2 := by
  classical
  have hGS := gramBlock_singleton_posDef (X := X) hk
  have hi_le : ⟪X i, X k⟫_ℝ ^ 2 ≤ ⟪X i, X i⟫_ℝ * ⟪X k, X k⟫_ℝ := by
    have hri := gramResidualSq_nonneg hGS i
    rw [gramResidualSq_singleton hk i, sub_nonneg, div_le_iff₀ hk] at hri
    linarith
  have hj_le : ⟪X j, X k⟫_ℝ ^ 2 ≤ ⟪X j, X j⟫_ℝ * ⟪X k, X k⟫_ℝ := by
    have hrj := gramResidualSq_nonneg hGS j
    rw [gramResidualSq_singleton hk j, sub_nonneg, div_le_iff₀ hk] at hrj
    linarith
  rw [← lupu_tanase_algebraic_identity hi_le hj_le]
  exact gram_three_dim_ineq X i j k hk

omit [DecidableEq n] in
/-- **Remark 2(a)** (Walker's inequality): choosing the third variable in $L^2(\Omega, \mathbb{P})$
to be the constant $1$ recovers Walker's self-improvement of Cauchy–Schwarz,
$(E[U V])^2 \le (|E[U] E[V]| + \sqrt{(E[U^2] - (E[U])^2)(E[V^2] - (E[V])^2)})^2$. -/
theorem walker_three_dim_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (U V : Lp ℝ 2 μ) :
    (∫ ω, U ω * V ω ∂μ) ^ 2 ≤
      (|(∫ ω, U ω ∂μ) * (∫ ω, V ω ∂μ)| +
        Real.sqrt (((∫ ω, U ω ^ 2 ∂μ) - (∫ ω, U ω ∂μ) ^ 2) *
          ((∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2))) ^ 2 := by
  have h1_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let oneLp : Lp ℝ 2 μ := h1_mem.toLp (fun _ ↦ (1 : ℝ))
  let X : Fin 3 → Lp ℝ 2 μ := ![U, V, oneLp]
  have h1_inner : ⟪oneLp, oneLp⟫_ℝ = 1 := by
    rw [lp_inner_eq_integral]
    have h_ae : (fun ω ↦ oneLp ω * oneLp ω) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [h1_mem.coeFn_toLp] with ω _
      simp [oneLp]
    rw [integral_congr_ae h_ae]
    simp
  have hU1 : ⟪U, oneLp⟫_ℝ = ∫ ω, U ω ∂μ := by
    rw [lp_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [h1_mem.coeFn_toLp] with ω _
    simp [oneLp]
  have hV1 : ⟪V, oneLp⟫_ℝ = ∫ ω, V ω ∂μ := by
    rw [lp_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [h1_mem.coeFn_toLp] with ω _
    simp [oneLp]
  have hUU : ⟪U, U⟫_ℝ = ∫ ω, U ω ^ 2 ∂μ := by
    rw [lp_inner_eq_integral]
    simp [sq]
  have hVV : ⟪V, V⟫_ℝ = ∫ ω, V ω ^ 2 ∂μ := by
    rw [lp_inner_eq_integral]
    simp [sq]
  have hUV : ⟪U, V⟫_ℝ = ∫ ω, U ω * V ω ∂μ := lp_inner_eq_integral U V
  have hk : 0 < ⟪X 2, X 2⟫_ℝ := by
    change 0 < ⟪oneLp, oneLp⟫_ℝ
    rw [h1_inner]
    exact zero_lt_one
  have h3 : ⟪U, V⟫_ℝ ^ 2 * ⟪oneLp, oneLp⟫_ℝ ^ 2 ≤
      (|⟪U, oneLp⟫_ℝ * ⟪V, oneLp⟫_ℝ| +
        Real.sqrt ((⟪U, U⟫_ℝ * ⟪oneLp, oneLp⟫_ℝ - ⟪U, oneLp⟫_ℝ ^ 2) *
          (⟪V, V⟫_ℝ * ⟪oneLp, oneLp⟫_ℝ - ⟪V, oneLp⟫_ℝ ^ 2))) ^ 2 :=
    gram_three_dim_ineq X 0 1 2 hk
  rw [h1_inner, hU1, hV1, hUU, hVV, hUV] at h3
  simpa only [mul_one, one_pow] using h3

end Remark2a

section Remark2b

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit $2 \times 2$ Schur-complement projection inner product for $N = 4$, $(i,j) = (0,1)$,
and $S_{12}^- = \{2, 3\}$ (corresponding to 1-based indices $\{3, 4\}$ in Equation 10). -/
@[nolint defsWithUnderscore]
noncomputable def fourDimProjFormula (g13 g14 g23 g24 g33 g34 g44 : ℝ) : ℝ :=
  (g44 * g13 * g23 - g34 * g13 * g24 - g34 * g14 * g23 + g33 * g14 * g24) /
    (g33 * g44 - g34 ^ 2)

/-- Explicit $2 \times 2$ Schur-complement residual for $N = 4$ (Equation 10). -/
@[nolint defsWithUnderscore]
noncomputable def fourDimResidualFormula (g11 g13 g14 g33 g34 g44 : ℝ) : ℝ :=
  g11 - (g44 * g13 ^ 2 - 2 * g34 * g13 * g14 + g33 * g14 ^ 2) / (g33 * g44 - g34 ^ 2)

private lemma gramBlock_four_dim_inv (X : Fin 4 → E)
    (hd : 0 < ⟪X 2, X 2⟫_ℝ * ⟪X 3, X 3⟫_ℝ - ⟪X 2, X 3⟫_ℝ ^ 2) :
    let S : Finset (Fin 4) := {2, 3}
    let s2 : S := ⟨2, by simp [S]⟩
    (gramBlock X S)⁻¹ =
      (⟪X 2, X 2⟫_ℝ * ⟪X 3, X 3⟫_ℝ - ⟪X 2, X 3⟫_ℝ ^ 2)⁻¹ •
        Matrix.of fun a b : S ↦
          if a = b then (if a = s2 then ⟪X 3, X 3⟫_ℝ else ⟪X 2, X 2⟫_ℝ)
          else -⟪X 2, X 3⟫_ℝ := by
  intro S s2
  let s3 : S := ⟨3, by simp [S]⟩
  have h23 : s2 ≠ s3 := by decide
  have huniv : (Finset.univ : Finset S) = {s2, s3} := by
    ext x; fin_cases x <;> simp [s2, s3]
  have hmul : (gramBlock X S) *
      ((⟪X 2, X 2⟫_ℝ * ⟪X 3, X 3⟫_ℝ - ⟪X 2, X 3⟫_ℝ ^ 2)⁻¹ •
        Matrix.of fun a b : S ↦
          if a = b then (if a = s2 then ⟪X 3, X 3⟫_ℝ else ⟪X 2, X 2⟫_ℝ)
          else -⟪X 2, X 3⟫_ℝ) = 1 := by
    ext a b
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, huniv,
      Finset.sum_pair h23, Matrix.one_apply]
    fin_cases a <;> fin_cases b
    · rw [gramBlock_apply, gramBlock_apply]
      simp only [s2, s3, Matrix.of_apply, Subtype.mk.injEq, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
      field_simp [hd.ne']
      ring
    · rw [gramBlock_apply, gramBlock_apply]
      simp only [s2, s3, Matrix.of_apply, Subtype.mk.injEq, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
      ring
    · rw [gramBlock_apply, gramBlock_apply]
      simp only [s2, s3, Matrix.of_apply, Subtype.mk.injEq, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
        real_inner_comm (X 3) (X 2)]
      ring
    · rw [gramBlock_apply, gramBlock_apply]
      simp only [s2, s3, Matrix.of_apply, Subtype.mk.injEq, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
      field_simp [hd.ne']
      rw [real_inner_comm (X 3) (X 2)]
      ring
  exact Matrix.inv_eq_right_inv hmul

lemma gramProjInner_four_dim (X : Fin 4 → E)
    (hd : 0 < ⟪X 2, X 2⟫_ℝ * ⟪X 3, X 3⟫_ℝ - ⟪X 2, X 3⟫_ℝ ^ 2) :
    gramProjInner X ({2, 3} : Finset (Fin 4)) 0 1 =
      fourDimProjFormula ⟪X 0, X 2⟫_ℝ ⟪X 0, X 3⟫_ℝ ⟪X 1, X 2⟫_ℝ ⟪X 1, X 3⟫_ℝ
        ⟪X 2, X 2⟫_ℝ ⟪X 2, X 3⟫_ℝ ⟪X 3, X 3⟫_ℝ := by
  let S : Finset (Fin 4) := {2, 3}
  let s2 : S := ⟨2, by simp [S]⟩
  let s3 : S := ⟨3, by simp [S]⟩
  have h23 : s2 ≠ s3 := by decide
  have huniv : (Finset.univ : Finset S) = {s2, s3} := by
    ext x; fin_cases x <;> simp [s2, s3]
  rw [gramProjInner_def, gramBlock_four_dim_inv X hd]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply, gramCrossVec_apply,
    huniv, smul_eq_mul]
  rw [Finset.sum_pair h23, Finset.sum_pair h23, Finset.sum_pair h23]
  simp only [s2, s3, Subtype.mk.injEq, Fin.reduceEq, ↓reduceIte]
  rw [fourDimProjFormula]
  field_simp [hd.ne']
  ring

lemma gramResidualSq_four_dim (X : Fin 4 → E)
    (hd : 0 < ⟪X 2, X 2⟫_ℝ * ⟪X 3, X 3⟫_ℝ - ⟪X 2, X 3⟫_ℝ ^ 2) (i : Fin 4) :
    gramResidualSq X ({2, 3} : Finset (Fin 4)) i =
      fourDimResidualFormula ⟪X i, X i⟫_ℝ ⟪X i, X 2⟫_ℝ ⟪X i, X 3⟫_ℝ
        ⟪X 2, X 2⟫_ℝ ⟪X 2, X 3⟫_ℝ ⟪X 3, X 3⟫_ℝ := by
  let S : Finset (Fin 4) := {2, 3}
  let s2 : S := ⟨2, by simp [S]⟩
  let s3 : S := ⟨3, by simp [S]⟩
  have h23 : s2 ≠ s3 := by decide
  have huniv : (Finset.univ : Finset S) = {s2, s3} := by
    ext x; fin_cases x <;> simp [s2, s3]
  rw [gramResidualSq_def, gramProjInner_def, gramBlock_four_dim_inv X hd]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply, gramCrossVec_apply,
    huniv, smul_eq_mul]
  rw [Finset.sum_pair h23, Finset.sum_pair h23, Finset.sum_pair h23]
  simp only [s2, s3, Subtype.mk.injEq, Fin.reduceEq, ↓reduceIte]
  rw [fourDimResidualFormula]
  field_simp [hd.ne']
  ring

/-- **Remark 2(b), Equation (10)**: for $N=4$ and positive definite conditioning
block $G_{\{3,4\}}$, $|g_{12}|$ is bounded explicitly in terms of the $2 \times 2$ Schur-complement
determinant formulas (`fourDimProjFormula` and `fourDimResidualFormula`). -/
theorem gram_four_dim_ineq (X : Fin 4 → E)
    (hGS : (gramBlock X ({2, 3} : Finset (Fin 4))).PosDef) :
    |⟪X 0, X 1⟫_ℝ| ≤
      |fourDimProjFormula ⟪X 0, X 2⟫_ℝ ⟪X 0, X 3⟫_ℝ ⟪X 1, X 2⟫_ℝ ⟪X 1, X 3⟫_ℝ
        ⟪X 2, X 2⟫_ℝ ⟪X 2, X 3⟫_ℝ ⟪X 3, X 3⟫_ℝ| +
      Real.sqrt (fourDimResidualFormula ⟪X 0, X 0⟫_ℝ ⟪X 0, X 2⟫_ℝ ⟪X 0, X 3⟫_ℝ
        ⟪X 2, X 2⟫_ℝ ⟪X 2, X 3⟫_ℝ ⟪X 3, X 3⟫_ℝ) *
      Real.sqrt (fourDimResidualFormula ⟪X 1, X 1⟫_ℝ ⟪X 1, X 2⟫_ℝ ⟪X 1, X 3⟫_ℝ
        ⟪X 2, X 2⟫_ℝ ⟪X 2, X 3⟫_ℝ ⟪X 3, X 3⟫_ℝ) := by
  let S : Finset (Fin 4) := {2, 3}
  let s2 : S := ⟨2, by simp [S]⟩
  let s3 : S := ⟨3, by simp [S]⟩
  let e : Fin 2 ≃ S :=
    { toFun := ![s2, s3]
      invFun := fun s ↦ if s = s2 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by fin_cases s <;> rfl }
  have hdet_eq : (gramBlock X S).det = ⟪X 2, X 2⟫_ℝ * ⟪X 3, X 3⟫_ℝ - ⟪X 2, X 3⟫_ℝ ^ 2 := by
    rw [← Matrix.det_submatrix_equiv_self e (gramBlock X S), Matrix.det_fin_two]
    simp [e, s2, s3, gramBlock_apply, real_inner_comm (X 3) (X 2), sq]
  have hd : 0 < ⟪X 2, X 2⟫_ℝ * ⟪X 3, X 3⟫_ℝ - ⟪X 2, X 3⟫_ℝ ^ 2 := hdet_eq ▸ hGS.det_pos
  have h_abs := gram_abs_entry_le hGS 0 1
  have hr0 := gramResidualSq_nonneg hGS 0
  have hr1 := gramResidualSq_nonneg hGS 1
  rw [gramProjInner_four_dim X hd] at h_abs
  rw [gramResidualSq_four_dim X hd 0] at h_abs hr0
  rw [gramResidualSq_four_dim X hd 1] at h_abs hr1
  rwa [Real.sqrt_mul hr0] at h_abs

/-- **Remark 2(b) specialization** (`Sesca_Gram_CR.tex`, line 178): setting
$g_{14} = g_{24} = g_{34} = 0$ (with $g_{44} > 0$) in Equation (10) and multiplying by $|g_{33}|$
recovers Equation (9) (`N = 3`). -/
theorem gram_four_dim_reduces_to_three_dim
    {g11 g12 g13 g22 g23 g33 g44 : ℝ} (hg33 : 0 < g33) (hg44 : 0 < g44)
    (ha : g13 ^ 2 ≤ g11 * g33) (hb : g23 ^ 2 ≤ g22 * g33)
    (h10 : |g12| ≤ |fourDimProjFormula g13 0 g23 0 g33 0 g44| +
      Real.sqrt (fourDimResidualFormula g11 g13 0 g33 0 g44) *
      Real.sqrt (fourDimResidualFormula g22 g23 0 g33 0 g44)) :
    g12 ^ 2 * g33 ^ 2 ≤
      (|g13 * g23| + Real.sqrt ((g11 * g33 - g13 ^ 2) * (g22 * g33 - g23 ^ 2))) ^ 2 := by
  have ha0 : 0 ≤ g11 * g33 - g13 ^ 2 := sub_nonneg.mpr ha
  have hb0 : 0 ≤ g22 * g33 - g23 ^ 2 := sub_nonneg.mpr hb
  have hproj : fourDimProjFormula g13 0 g23 0 g33 0 g44 = g13 * g23 / g33 := by
    rw [fourDimProjFormula]
    field_simp [hg33.ne', hg44.ne']
    ring
  have hres1 : fourDimResidualFormula g11 g13 0 g33 0 g44 = (g11 * g33 - g13 ^ 2) / g33 := by
    rw [fourDimResidualFormula]
    field_simp [hg33.ne', hg44.ne']
    ring
  have hres2 : fourDimResidualFormula g22 g23 0 g33 0 g44 = (g22 * g33 - g23 ^ 2) / g33 := by
    rw [fourDimResidualFormula]
    field_simp [hg33.ne', hg44.ne']
    ring
  rw [hproj, hres1, hres2] at h10
  have hmul : |g12| * g33 ≤
      |g13 * g23| + Real.sqrt ((g11 * g33 - g13 ^ 2) * (g22 * g33 - g23 ^ 2)) := by
    have h1 : |g12| * g33 ≤
        (|g13 * g23 / g33| +
          Real.sqrt ((g11 * g33 - g13 ^ 2) / g33) * Real.sqrt ((g22 * g33 - g23 ^ 2) / g33)) *
          g33 := by gcongr
    have h2 : (|g13 * g23 / g33| +
        Real.sqrt ((g11 * g33 - g13 ^ 2) / g33) * Real.sqrt ((g22 * g33 - g23 ^ 2) / g33)) *
        g33 = |g13 * g23| + Real.sqrt ((g11 * g33 - g13 ^ 2) * (g22 * g33 - g23 ^ 2)) := by
      rw [add_mul, abs_div, abs_of_pos hg33, div_mul_cancel₀ _ hg33.ne']
      congr 1
      rw [← Real.sqrt_mul (div_nonneg ha0 hg33.le), div_mul_div_comm, ← sq,
        Real.sqrt_div (mul_nonneg ha0 hb0), Real.sqrt_sq hg33.le, div_mul_cancel₀ _ hg33.ne']
    linarith
  calc g12 ^ 2 * g33 ^ 2
      = (|g12| * g33) ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ (|g13 * g23| + Real.sqrt ((g11 * g33 - g13 ^ 2) * (g22 * g33 - g23 ^ 2))) ^ 2 := by
        gcongr

end Remark2b

section Remark3

variable {n E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq n]

/-- **Remark 3** (`Sesca_Gram_CR.tex`, lines 180–182): when $G_S$ is only positive semidefinite
(so $(X_h)_{h \in S}$ may be linearly dependent), there exists a linearly independent subset
$B \subseteq S$ spanning the same subspace $\mathrm{span}\{X_h : h \in B\} =
\mathrm{span}\{X_h : h \in S\}$, so $G_B$ is positive definite, the orthogonal projection coincides
with that onto $S$, and Theorem 1 holds with $B$ in place of $S$. -/
theorem gram_posSemidef_basis_reduction (X : n → E) (S : Finset n) :
    ∃ B : Finset n, B ⊆ S ∧ (gramBlock X B).PosDef ∧
      conditioningSubspace X B = conditioningSubspace X S ∧
      ∀ i j : n,
        (⟪X i, X j⟫_ℝ - gramProjInner X B i j) ^ 2 ≤
          gramResidualSq X B i * gramResidualSq X B j := by
  have hex : ∃ B : Finset n, B ⊆ S ∧ LinearIndependent ℝ (fun b : B ↦ X b.1) ∧
      conditioningSubspace X B = conditioningSubspace X S := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨∅, Finset.Subset.refl _, ?_, rfl⟩
      rw [Fintype.linearIndependent_iff]
      intro c _ s
      exact False.elim (Finset.notMem_empty s.1 s.2)
    | @insert a S ha ih =>
      obtain ⟨B, hBS, hli, hspan⟩ := ih
      by_cases hmem : X a ∈ conditioningSubspace X B
      · refine ⟨B, hBS.trans (Finset.subset_insert a S), hli, ?_⟩
        rw [conditioningSubspace_def, conditioningSubspace_def]
        have hrange : Set.range (fun s : (insert a S : Finset n) ↦ X s.1) =
            insert (X a) (Set.range (fun s : S ↦ X s.1)) := by
          ext x
          simp only [Set.mem_range, Finset.mem_insert, Subtype.exists, exists_prop,
            Set.mem_insert_iff]
          constructor
          · rintro ⟨y, rfl | hy, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨y, hy, rfl⟩
          · rintro (rfl | ⟨y, hy, rfl⟩)
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact ⟨y, Or.inr hy, rfl⟩
        rw [hrange]
        have hmemS : X a ∈ conditioningSubspace X S := hspan ▸ hmem
        rw [conditioningSubspace_def] at hspan hmemS
        exact hspan.trans (Submodule.span_insert_eq_span hmemS).symm
      · refine ⟨insert a B, Finset.insert_subset_insert a hBS, ?_, ?_⟩
        · have haB : a ∉ B := fun h ↦ ha (hBS h)
          rw [Fintype.linearIndependent_iff] at hli ⊢
          intro c hc
          have hsum : c ⟨a, Finset.mem_insert_self a B⟩ • X a +
              ∑ b : B, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • X b.1 = 0 := by
            have hpart : (Finset.univ : Finset (insert a B : Finset n)) =
                insert ⟨a, Finset.mem_insert_self a B⟩
                  (Finset.univ.image fun b : B ↦ ⟨b.1, Finset.mem_insert_of_mem b.2⟩) := by
              ext ⟨y, hy⟩
              simp only [Finset.mem_univ, Finset.mem_insert, Subtype.mk.injEq, Finset.mem_image,
                true_and]
              exact ⟨fun _ ↦ (Finset.mem_insert.mp hy).imp id fun hyB ↦ ⟨⟨y, hyB⟩, rfl⟩,
                fun _ ↦ trivial⟩
            rw [hpart, Finset.sum_insert, Finset.sum_image] at hc
            · exact hc
            · intro b₁ _ b₂ _ h
              exact Subtype.ext (Subtype.mk.inj h)
            · simp only [Finset.mem_image, Finset.mem_univ, Subtype.mk.injEq, true_and,
                Subtype.exists, not_exists]
              intro x hx rfl
              exact haB hx
          have hca : c ⟨a, Finset.mem_insert_self a B⟩ = 0 := by
            by_contra hca0
            have hXa : X a = (-(c ⟨a, Finset.mem_insert_self a B⟩)⁻¹) •
                ∑ b : B, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • X b.1 := by
              have h1 : c ⟨a, Finset.mem_insert_self a B⟩ • X a =
                  -∑ b : B, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • X b.1 :=
                eq_neg_of_add_eq_zero_left hsum
              calc X a = (c ⟨a, Finset.mem_insert_self a B⟩)⁻¹ •
                    (c ⟨a, Finset.mem_insert_self a B⟩ • X a) := by
                    rw [smul_smul, inv_mul_cancel₀ hca0, one_smul]
                _ = (-(c ⟨a, Finset.mem_insert_self a B⟩)⁻¹) •
                    ∑ b : B, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • X b.1 := by
                    rw [h1, neg_smul, smul_neg]
            apply hmem
            rw [hXa]
            exact Submodule.smul_mem _ _ (sum_mem fun b _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))
          have hcb : ∀ b : B, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ = 0 := by
            apply hli
            simpa [hca] using hsum
          intro x
          rcases x with ⟨y, hy⟩
          rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact hca
          · exact hcb ⟨y, hyB⟩
        · have hrange_B : Set.range (fun s : (insert a B : Finset n) ↦ X s.1) =
              insert (X a) (Set.range (fun s : B ↦ X s.1)) := by
            ext x
            simp only [Set.mem_range, Finset.mem_insert, Subtype.exists, exists_prop,
              Set.mem_insert_iff]
            constructor
            · rintro ⟨y, rfl | hy, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨y, hy, rfl⟩
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · exact ⟨a, Or.inl rfl, rfl⟩
              · exact ⟨y, Or.inr hy, rfl⟩
          have hrange_S : Set.range (fun s : (insert a S : Finset n) ↦ X s.1) =
              insert (X a) (Set.range (fun s : S ↦ X s.1)) := by
            ext x
            simp only [Set.mem_range, Finset.mem_insert, Subtype.exists, exists_prop,
              Set.mem_insert_iff]
            constructor
            · rintro ⟨y, rfl | hy, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨y, hy, rfl⟩
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · exact ⟨a, Or.inl rfl, rfl⟩
              · exact ⟨y, Or.inr hy, rfl⟩
          rw [conditioningSubspace_def, conditioningSubspace_def, hrange_B, hrange_S,
            Submodule.span_insert, Submodule.span_insert, ← conditioningSubspace_def,
            ← conditioningSubspace_def, hspan]
  obtain ⟨B, hBS, hli, hspan⟩ := hex
  have hGB : (gramBlock X B).PosDef := Matrix.posDef_gram_of_linearIndependent hli
  exact ⟨B, hBS, hGB, hspan, fun i j ↦ gram_residual_sq_le hGB i j⟩

end Remark3

end Remarks

end Papers.arxiv_2606_21636
