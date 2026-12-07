module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani,
"State-Dependent Metric Projection Neural Network for Variational Inequalities",
arXiv:2607.14519 (v1), https://arxiv.org/abs/2607.14519.
Original paper copyright (c) 2026 Mohammed Alshahrani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Topology.ContinuousMap.Compact

/-!
# State-Dependent Metric Projections and Matrix-Weighted Hilbert Geometry

This module formalizes the matrix-weighted Hilbert geometry, symmetric positive-definite
spectral calculus, and state-dependent metric projection operator on `EuclideanSpace ℝ (Fin n)`
for Mohammed Alshahrani,
*State-Dependent Metric Projection Neural Network for Variational Inequalities*
(`arXiv:2607.14519v1`).

## Main declarations

- **Weighted inner product, norm & SPD matrix calculus**:
  `sdMetricInner`, `sdMetricNorm`, `sdMetricInner_def`, `sdMetricNorm_def`,
  `sdMetricNorm_eq_metricNorm`, `sdMetricInner_one`, `sdMetricNorm_one`, `sdMetricInner_symm`,
  `sdMetricInner_symm_of_posDef`, `sdMetricInner_self_nonneg`, `sdMetricInner_self_pos`,
  `sdMetricNorm_sq`, `sdMetricNorm_eq_zero_iff`, `abs_sdMetricInner_le`, `sdMetricNorm_add_le`,
  `sdMetricNorm_sub_sq`, `sdMetricNorm_add_sq`, `two_mul_sdMetricInner_sub_eq_inner`,
  `two_mul_sdMetricInner_sub_eq`, `exists_isMetricOperator_of_posDef`,
  `exists_uniform_isMetricOperator_of_isCompact_posDef`, `posDef_inv_of_posDef`,
  `mul_inv_eq_one_of_posDef`, `inv_mul_eq_one_of_posDef`, `toEuclideanCLM_mul_inv_of_posDef`,
  `toEuclideanCLM_inv_mul_of_posDef`, `inv_sub_inv_of_posDef`,
  `norm_inv_sub_inv_le_of_posDef`, `isMetricOperator_of_posDef_of_norm_le`,
  `isMetricOperator_inv_of_posDef_of_norm_le`.
- **Metric projection, joint Lipschitz continuity & SPD compactness**:
  `sdMetricProj`, `sdMetricProj_def`, `sdMetricProj_mem`,
  `sdMetricInner_sdMetricProj_ge_zero`, `eq_sdMetricProj_iff`,
  `isMinOn_half_sdMetricNorm_sq_sdMetricProj`, `existsUnique_isMinOn_half_sdMetricNorm_sq`,
  `sdMetricProj_eq_self_of_mem`, `sdMetricProj_one_eq_hilbertProjection`,
  `sdMetricNorm_sdMetricProj_sub_le`, `norm_sdMetricProj_sub_le_of_isMetricOperator`,
  `norm_sdMetricProj_sub_sdMetricProj_metric_le`,
  `lipschitzOn_uncurry_sdMetricProj_of_isCompact`, `locallyLipschitzOn_uncurry_sdMetricProj`,
  `continuousOn_uncurry_sdMetricProj`, `exists_pos_norm_sdMetricProj_sub_le_of_isCompact`,
  `posDef_of_isMetricOperator`, `isCompact_setOf_isMetricOperator`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.14519v1`):

- Section 2 (`main.tex:228-260`): `sdMetricInner`, `sdMetricNorm`.
- Section 2, Eq. (2) and Lemma 1 / Eq. (3) (`main.tex:265-285`): `sdMetricProj`,
  `eq_sdMetricProj_iff`, `isMinOn_half_sdMetricNorm_sq_sdMetricProj`,
  `existsUnique_isMinOn_half_sdMetricNorm_sq`.
- Section 4.3, Lemma 8 (`main.tex:690-754`): `locallyLipschitzOn_uncurry_sdMetricProj`,
  `continuousOn_uncurry_sdMetricProj`, `lipschitzOn_uncurry_sdMetricProj_of_isCompact`,
  `exists_pos_norm_sdMetricProj_sub_le_of_isCompact`, `isCompact_setOf_isMetricOperator`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2607_14519

/-! ### Weighted Inner Product, Norm, and Symmetric Positive-Definite Matrix Calculus -/

section WeightedMetric

variable {n : ℕ}

/-- The matrix-weighted inner product $\langle x, y \rangle_Q := \langle x, Q y \rangle$ on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def sdMetricInner (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q y⟫_ℝ

/-- Definitional unfolding of `Optimization.sdMetricInner`. -/
theorem sdMetricInner_def (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q x y = ⟪x, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q y⟫_ℝ :=
  rfl

/-- The matrix-weighted norm $\|x\|_Q := \sqrt{\langle x, x \rangle_Q}$ on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def sdMetricNorm (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (sdMetricInner Q x x)

/-- Definitional unfolding of `Optimization.sdMetricNorm`. -/
theorem sdMetricNorm_def (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q x = Real.sqrt (sdMetricInner Q x x) :=
  rfl

/-- Identification of `Optimization.sdMetricNorm` with `MonotoneOperator.metricNorm`. -/
theorem sdMetricNorm_eq_metricNorm (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q x =
      MonotoneOperator.metricNorm (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) x :=
  rfl

@[simp, grind =]
theorem sdMetricInner_zero_left (Q : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q 0 y = 0 := by
  simp [sdMetricInner_def]

@[simp, grind =]
theorem sdMetricInner_zero_right (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q x 0 = 0 := by
  simp [sdMetricInner_def]

@[simp, grind =]
theorem sdMetricInner_zero_matrix (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner (0 : Matrix (Fin n) (Fin n) ℝ) x y = 0 := by
  simp [sdMetricInner_def]

@[simp, grind =]
theorem sdMetricInner_neg_left (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q (-x) y = -sdMetricInner Q x y := by
  simp [sdMetricInner_def]

@[simp, grind =]
theorem sdMetricInner_neg_right (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q x (-y) = -sdMetricInner Q x y := by
  simp [sdMetricInner_def]

@[simp, grind =]
theorem sdMetricInner_add_left (Q : Matrix (Fin n) (Fin n) ℝ)
    (x₁ x₂ y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q (x₁ + x₂) y = sdMetricInner Q x₁ y + sdMetricInner Q x₂ y := by
  rw [sdMetricInner_def, inner_add_left]
  rfl

@[simp, grind =]
theorem sdMetricInner_add_right (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q x (y₁ + y₂) = sdMetricInner Q x y₁ + sdMetricInner Q x y₂ := by
  rw [sdMetricInner_def, map_add, inner_add_right]
  rfl

@[simp, grind =]
theorem sdMetricInner_sub_left (Q : Matrix (Fin n) (Fin n) ℝ)
    (x₁ x₂ y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q (x₁ - x₂) y = sdMetricInner Q x₁ y - sdMetricInner Q x₂ y := by
  rw [sdMetricInner_def, inner_sub_left]
  rfl

@[simp, grind =]
theorem sdMetricInner_sub_right (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q x (y₁ - y₂) = sdMetricInner Q x y₁ - sdMetricInner Q x y₂ := by
  rw [sdMetricInner_def, map_sub, inner_sub_right]
  rfl

@[simp, grind =]
theorem sdMetricInner_smul_left (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q (c • x) y = c * sdMetricInner Q x y := by
  rw [sdMetricInner_def, real_inner_smul_left]
  rfl

@[simp, grind =]
theorem sdMetricInner_smul_right (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q x (c • y) = c * sdMetricInner Q x y := by
  rw [sdMetricInner_def, map_smul, real_inner_smul_right]
  rfl

@[simp, grind =]
theorem sdMetricInner_matrix_add (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner (Q₁ + Q₂) x y = sdMetricInner Q₁ x y + sdMetricInner Q₂ x y := by
  rw [sdMetricInner_def, map_add, add_apply, inner_add_right]
  rfl

@[simp, grind =]
theorem sdMetricInner_matrix_sub (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner (Q₁ - Q₂) x y = sdMetricInner Q₁ x y - sdMetricInner Q₂ x y := by
  rw [sdMetricInner_def, map_sub, sub_apply, inner_sub_right]
  rfl

/-- Under the identity matrix `1`, `sdMetricInner 1 x y` is the Euclidean inner product. -/
@[simp, grind =]
theorem sdMetricInner_one (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner (1 : Matrix (Fin n) (Fin n) ℝ) x y = ⟪x, y⟫_ℝ := by
  simp [sdMetricInner_def]

@[simp, grind =]
theorem sdMetricNorm_zero (Q : Matrix (Fin n) (Fin n) ℝ) :
    sdMetricNorm Q 0 = 0 := by
  simp [sdMetricNorm_def]

theorem sdMetricNorm_nonneg (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sdMetricNorm Q x :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sdMetricNorm_neg (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q (-x) = sdMetricNorm Q x := by
  simp [sdMetricNorm_def]

theorem sdMetricNorm_sub_comm (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q (x - y) = sdMetricNorm Q (y - x) := by
  rw [← sdMetricNorm_neg, neg_sub]

@[simp, grind =]
theorem sdMetricNorm_smul (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q (c • x) = |c| * sdMetricNorm Q x :=
  MonotoneOperator.metricNorm_smul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) c x

/-- Under the identity matrix `1`, `sdMetricNorm 1 x` equals the Euclidean norm `‖x‖`. -/
@[simp, grind =]
theorem sdMetricNorm_one (x : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ := by
  rw [sdMetricNorm_def, sdMetricInner_one, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)]

private lemma isSymmetric_toEuclideanCLM_of_isHermitian {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q x, y⟫_ℝ =
    ⟪x, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q y⟫_ℝ
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    show Qᵀ = Q from by simpa [Matrix.IsHermitian] using hQ.eq, dotProduct_comm]

/-- Symmetry of `sdMetricInner Q` for a symmetric (`Matrix.IsHermitian`) matrix `Q`. -/
theorem sdMetricInner_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q x y = sdMetricInner Q y x := by
  have hsym := isSymmetric_toEuclideanCLM_of_isHermitian hQ x y
  change ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q x, y⟫_ℝ =
    ⟪x, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q y⟫_ℝ at hsym
  rw [sdMetricInner_def, sdMetricInner_def, ← hsym, real_inner_comm]

/-- Symmetry of `sdMetricInner Q` for a symmetric positive-definite matrix `Q`. -/
theorem sdMetricInner_symm_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q x y = sdMetricInner Q y x :=
  sdMetricInner_symm hQ.isHermitian x y

/-- Three-point bilinear polarization identity for `sdMetricInner Q` under any symmetric matrix
`Q`. -/
theorem two_mul_sdMetricInner_sub_eq_inner {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    2 * sdMetricInner Q (x - y) (z - x) =
      sdMetricInner Q (z - y) (z - y) - sdMetricInner Q (x - y) (x - y) -
        sdMetricInner Q (z - x) (z - x) := by
  have hdecomp : z - y = (x - y) + (z - x) := by abel
  rw [hdecomp, sdMetricInner_add_left, sdMetricInner_add_right, sdMetricInner_add_right,
    sdMetricInner_symm hQ (z - x) (x - y)]
  ring

private lemma sdMetricInner_self_nonneg_of_posSemidef {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sdMetricInner Q x x := by
  rw [sdMetricInner_def, Matrix.inner_toEuclideanCLM]
  simpa using hQ.dotProduct_mulVec_nonneg x.ofLp

/-- Nonnegativity of `sdMetricInner Q x x` for a symmetric positive-definite matrix `Q`. -/
theorem sdMetricInner_self_nonneg {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sdMetricInner Q x x :=
  sdMetricInner_self_nonneg_of_posSemidef hQ.posSemidef x

/-- Strict positivity of `sdMetricInner Q x x` for nonzero `x` under `Q.PosDef`. -/
theorem sdMetricInner_self_pos {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < sdMetricInner Q x x := by
  rw [sdMetricInner_def, Matrix.inner_toEuclideanCLM]
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  simpa using hQ.dotProduct_mulVec_pos hx'

/-- Squared weighted norm equals the quadratic form `sdMetricInner Q x x` under `Q.PosDef`. -/
@[simp, grind =]
theorem sdMetricNorm_sq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q x ^ 2 = sdMetricInner Q x x :=
  Real.sq_sqrt (sdMetricInner_self_nonneg hQ x)

/-- Three-point norm polarization identity for `sdMetricInner` and `sdMetricNorm` under a positive
semidefinite matrix `Q` (in particular any `Q.PosDef`). -/
theorem two_mul_sdMetricInner_sub_eq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    2 * sdMetricInner Q (x - y) (z - x) =
      sdMetricNorm Q (z - y) ^ 2 - sdMetricNorm Q (x - y) ^ 2 - sdMetricNorm Q (z - x) ^ 2 := by
  rw [sdMetricNorm_def, sdMetricNorm_def, sdMetricNorm_def,
    Real.sq_sqrt (sdMetricInner_self_nonneg_of_posSemidef hQ _),
    Real.sq_sqrt (sdMetricInner_self_nonneg_of_posSemidef hQ _),
    Real.sq_sqrt (sdMetricInner_self_nonneg_of_posSemidef hQ _)]
  exact two_mul_sdMetricInner_sub_eq_inner hQ.isHermitian x y z

private lemma scale_sphere_quad_bound {Q : Matrix (Fin n) (Fin n) ℝ}
    (cMin cMax : ℝ) (hcMin : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      cMin ≤ sdMetricInner Q u u)
    (hcMax : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      sdMetricInner Q u u ≤ cMax)
    (x : EuclideanSpace ℝ (Fin n)) :
    cMin * ‖x‖ ^ 2 ≤ sdMetricInner Q x x ∧ sdMetricInner Q x x ≤ cMax * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have hqu : sdMetricInner Q u u = ‖x‖⁻¹ ^ 2 * sdMetricInner Q x x := by
      dsimp only [u]
      rw [sdMetricInner_smul_left, sdMetricInner_smul_right]
      ring
    have hcancel : ‖x‖⁻¹ ^ 2 * sdMetricInner Q x x * ‖x‖ ^ 2 = sdMetricInner Q x x := by
      field_simp [hx_pos.ne']
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right (hqu ▸ hcMin u hu_mem) (sq_nonneg ‖x‖)
      rwa [hcancel] at hmul
    · have hmul := mul_le_mul_of_nonneg_right (hqu ▸ hcMax u hu_mem) (sq_nonneg ‖x‖)
      rwa [hcancel] at hmul

/-- Every symmetric positive-definite matrix `Q : Matrix (Fin n) (Fin n) ℝ` induces a
`MonotoneOperator.IsMetricOperator` on `EuclideanSpace ℝ (Fin n)` with positive spectral bounds. -/
theorem exists_isMetricOperator_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ lMin lMax : ℝ,
      MonotoneOperator.IsMetricOperator
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) lMin lMax := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 1, isSymmetric_toEuclideanCLM_of_isHermitian hQ.isHermitian, zero_lt_one,
      fun x ↦ ?_, fun x ↦ ?_⟩
    · simp [Subsingleton.elim x 0]
    · simp [Subsingleton.elim x 0]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ 1
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := ⟨e₀, by simp [e₀]⟩
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_sphere 0 1
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ sdMetricInner Q u u
    have hq_cont : Continuous q :=
      continuous_id.inner (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q).continuous
    obtain ⟨uMin, huMin_mem, huMin⟩ := hcomp.exists_isMinOn hne hq_cont.continuousOn
    obtain ⟨uMax, _, huMax⟩ := hcomp.exists_isMaxOn hne hq_cont.continuousOn
    have huMin_ne : uMin ≠ 0 := by
      intro h0
      have h1 : ‖uMin‖ = 1 := by simpa using huMin_mem
      simp [h0] at h1
    refine ⟨q uMin, q uMax, isSymmetric_toEuclideanCLM_of_isHermitian hQ.isHermitian,
      sdMetricInner_self_pos hQ huMin_ne,
      fun x ↦ (scale_sphere_quad_bound (q uMin) (q uMax) (fun u hu ↦ huMin hu)
        (fun u hu ↦ huMax hu) x).1,
      fun x ↦ (scale_sphere_quad_bound (q uMin) (q uMax) (fun u hu ↦ huMin hu)
        (fun u hu ↦ huMax hu) x).2⟩

/-- Uniform positive spectral bounds across any compact family `𝒬` of symmetric positive-definite
matrices on `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_uniform_isMetricOperator_of_isCompact_posDef
    {𝒬 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒬_comp : IsCompact 𝒬)
    (h𝒬_pd : ∀ Q ∈ 𝒬, Q.PosDef) :
    ∃ m M₀ : ℝ, 0 < m ∧ m ≤ M₀ ∧
      ∀ Q ∈ 𝒬,
        MonotoneOperator.IsMetricOperator
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) m M₀ := by
  by_cases h𝒬_ne : 𝒬.Nonempty
  · by_cases hn : n = 0
    · subst hn
      refine ⟨1, 1, zero_lt_one, le_rfl, fun Q hQ ↦
        ⟨isSymmetric_toEuclideanCLM_of_isHermitian (h𝒬_pd Q hQ).isHermitian, zero_lt_one,
          fun x ↦ by simp [Subsingleton.elim x 0],
          fun x ↦ by simp [Subsingleton.elim x 0]⟩⟩
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let S₁ := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ 1
      have hprod_ne : (𝒬 ×ˢ S₁).Nonempty := h𝒬_ne.prod ⟨e₀, by simp [S₁, e₀]⟩
      have hprod_comp : IsCompact (𝒬 ×ˢ S₁) := h𝒬_comp.prod (isCompact_sphere 0 1)
      let φ : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
        fun p ↦ sdMetricInner p.1 p.2 p.2
      have hφ_cont : Continuous φ :=
        continuous_snd.inner (Matrix.continuous_uncurry_toEuclideanCLM.comp
          (continuous_fst.prodMk continuous_snd))
      obtain ⟨pMin, hpMin_mem, hpMin⟩ := hprod_comp.exists_isMinOn hprod_ne hφ_cont.continuousOn
      obtain ⟨pMax, hpMax_mem, hpMax⟩ := hprod_comp.exists_isMaxOn hprod_ne hφ_cont.continuousOn
      have hpMin_u_ne : pMin.2 ≠ 0 := by
        intro h0
        have h1 : ‖pMin.2‖ = 1 := by simpa [S₁] using hpMin_mem.2
        simp [h0] at h1
      have hm_pos : 0 < φ pMin := sdMetricInner_self_pos (h𝒬_pd pMin.1 hpMin_mem.1) hpMin_u_ne
      obtain ⟨lMin, hlMin⟩ : ∃ r : ℝ, r = φ pMin := ⟨φ pMin, rfl⟩
      obtain ⟨lMax, hlMax⟩ : ∃ r : ℝ, r = φ pMax := ⟨φ pMax, rfl⟩
      have hm_pos' : 0 < lMin := hlMin.symm ▸ hm_pos
      have hm_le' : lMin ≤ lMax := hlMin.symm ▸ hlMax.symm ▸ hpMin hpMax_mem
      have hMin_u : ∀ Q ∈ 𝒬, ∀ u ∈ S₁, lMin ≤ sdMetricInner Q u u := fun Q hQ u hu ↦ by
        rw [hlMin]
        change φ pMin ≤ φ (Q, u)
        exact hpMin ⟨hQ, hu⟩
      have hMax_u : ∀ Q ∈ 𝒬, ∀ u ∈ S₁, sdMetricInner Q u u ≤ lMax := fun Q hQ u hu ↦ by
        rw [hlMax]
        change φ (Q, u) ≤ φ pMax
        exact hpMax ⟨hQ, hu⟩
      have hMin_bound : ∀ Q ∈ 𝒬, ∀ x : EuclideanSpace ℝ (Fin n),
          lMin * ‖x‖ ^ 2 ≤ sdMetricInner Q x x :=
        fun Q hQ x ↦ (scale_sphere_quad_bound lMin lMax (hMin_u Q hQ) (hMax_u Q hQ) x).1
      have hMax_bound : ∀ Q ∈ 𝒬, ∀ x : EuclideanSpace ℝ (Fin n),
          sdMetricInner Q x x ≤ lMax * ‖x‖ ^ 2 :=
        fun Q hQ x ↦ (scale_sphere_quad_bound lMin lMax (hMin_u Q hQ) (hMax_u Q hQ) x).2
      exact ⟨lMin, lMax, hm_pos', hm_le', fun Q hQ ↦
        ⟨isSymmetric_toEuclideanCLM_of_isHermitian (h𝒬_pd Q hQ).isHermitian, hm_pos',
          hMin_bound Q hQ, hMax_bound Q hQ⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h𝒬_ne
    subst h𝒬_ne
    exact ⟨1, 1, zero_lt_one, le_rfl, fun _ h ↦ False.elim h⟩

/-- Definiteness of `sdMetricNorm Q` under `Q.PosDef`. -/
@[simp, grind =]
theorem sdMetricNorm_eq_zero_iff {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} :
    sdMetricNorm Q x = 0 ↔ x = 0 := by
  obtain ⟨m, M₀, hM⟩ := exists_isMetricOperator_of_posDef hQ
  exact MonotoneOperator.metricNorm_eq_zero_iff hM

/-- Weighted Cauchy–Schwarz inequality $|\langle x, y \rangle_Q| \le \|x\|_Q \|y\|_Q$ under
`Q.PosDef`. -/
theorem abs_sdMetricInner_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |sdMetricInner Q x y| ≤ sdMetricNorm Q x * sdMetricNorm Q y := by
  obtain ⟨m, M₀, hM⟩ := exists_isMetricOperator_of_posDef hQ
  exact MonotoneOperator.abs_inner_metric_le hM x y

/-- Triangle inequality for `sdMetricNorm Q` under `Q.PosDef`. -/
theorem sdMetricNorm_add_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q (x + y) ≤ sdMetricNorm Q x + sdMetricNorm Q y := by
  obtain ⟨m, M₀, hM⟩ := exists_isMetricOperator_of_posDef hQ
  exact MonotoneOperator.metricNorm_add_le hM x y

/-- Polarization identity for `sdMetricNorm Q (x - y) ^ 2` under `Q.PosDef`. -/
theorem sdMetricNorm_sub_sq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q (x - y) ^ 2 =
      sdMetricNorm Q x ^ 2 - 2 * sdMetricInner Q x y + sdMetricNorm Q y ^ 2 := by
  obtain ⟨m, M₀, hM⟩ := exists_isMetricOperator_of_posDef hQ
  exact MonotoneOperator.metricNorm_sub_sq hM x y

/-- Polarization identity for `sdMetricNorm Q (x + y) ^ 2` under `Q.PosDef`. -/
theorem sdMetricNorm_add_sq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q (x + y) ^ 2 =
      sdMetricNorm Q x ^ 2 + 2 * sdMetricInner Q x y + sdMetricNorm Q y ^ 2 := by
  obtain ⟨m, M₀, hM⟩ := exists_isMetricOperator_of_posDef hQ
  exact MonotoneOperator.metricNorm_add_sq hM x y

/-- Nonsingular inverse of a positive-definite real matrix is positive definite. -/
theorem posDef_inv_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Q⁻¹.PosDef :=
  hQ.inv

/-- Right inverse identity `Q * Q⁻¹ = 1` for a positive-definite real matrix `Q`. -/
theorem mul_inv_eq_one_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Q * Q⁻¹ = 1 :=
  Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)

/-- Left inverse identity `Q⁻¹ * Q = 1` for a positive-definite real matrix `Q`. -/
theorem inv_mul_eq_one_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Q⁻¹ * Q = 1 :=
  Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)

/-- Operator composition `toEuclideanCLM Q * toEuclideanCLM Q⁻¹ = 1` for `Q.PosDef`. -/
theorem toEuclideanCLM_mul_inv_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q *
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q⁻¹ = 1 := by
  rw [← map_mul, mul_inv_eq_one_of_posDef hQ, map_one]

/-- Operator composition `toEuclideanCLM Q⁻¹ * toEuclideanCLM Q = 1` for `Q.PosDef`. -/
theorem toEuclideanCLM_inv_mul_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q⁻¹ *
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q = 1 := by
  rw [← map_mul, inv_mul_eq_one_of_posDef hQ, map_one]

/-- Applying `toEuclideanCLM Q⁻¹` after `toEuclideanCLM Q` yields the identity for `Q.PosDef`. -/
theorem toEuclideanCLM_inv_apply_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q⁻¹
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q x) = x := by
  have h := ContinuousLinearMap.ext_iff.mp (toEuclideanCLM_inv_mul_of_posDef hQ) x
  simpa using h

/-- Applying `toEuclideanCLM Q` after `toEuclideanCLM Q⁻¹` yields the identity for `Q.PosDef`. -/
theorem toEuclideanCLM_apply_inv_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q⁻¹ x) = x := by
  have h := ContinuousLinearMap.ext_iff.mp (toEuclideanCLM_mul_inv_of_posDef hQ) x
  simpa using h

/-- Weighted-norm duality `sdMetricNorm Q⁻¹ (toEuclideanCLM Q x) = sdMetricNorm Q x` for
`Q.PosDef`. -/
theorem sdMetricNorm_inv_apply_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q⁻¹ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q x) = sdMetricNorm Q x := by
  rw [sdMetricNorm_def, sdMetricInner_def, toEuclideanCLM_inv_apply_of_posDef hQ,
    real_inner_comm, ← sdMetricInner_def, ← sdMetricNorm_def]

/-- Resolvent-type matrix identity `A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹` for positive-definite
matrices `A` and `B`. -/
theorem inv_sub_inv_of_posDef {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_inv_eq_one_of_posDef hB,
    Matrix.mul_one, inv_mul_eq_one_of_posDef hA, Matrix.one_mul]

/-- Spectral operator-norm perturbation bound `‖A⁻¹ - B⁻¹‖ ≤ ‖A⁻¹‖ * ‖A - B‖ * ‖B⁻¹‖` for
positive-definite matrices `A` and `B`. -/
theorem norm_inv_sub_inv_le_of_posDef {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ‖A⁻¹ - B⁻¹‖ ≤ ‖A⁻¹‖ * ‖A - B‖ * ‖B⁻¹‖ := by
  rw [inv_sub_inv_of_posDef hA hB]
  calc ‖A⁻¹ * (B - A) * B⁻¹‖
      ≤ ‖A⁻¹ * (B - A)‖ * ‖B⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖A⁻¹‖ * ‖B - A‖) * ‖B⁻¹‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖A⁻¹‖ * ‖A - B‖ * ‖B⁻¹‖ := by rw [norm_sub_rev]

private lemma sdMetricInner_self_le_norm_mul {Q : Matrix (Fin n) (Fin n) ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    sdMetricInner Q x x ≤ ‖Q‖ * ‖x‖ ^ 2 := by
  let Qclm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q
  calc sdMetricInner Q x x = ⟪x, Qclm x⟫_ℝ := rfl
    _ ≤ ‖x‖ * ‖Qclm x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖Qclm‖ * ‖x‖) := mul_le_mul_of_nonneg_left (Qclm.le_opNorm x) (norm_nonneg x)
    _ = ‖Q‖ * ‖x‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

private lemma norm_sq_le_norm_inv_mul_sdMetricInner {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 ≤ ‖Q⁻¹‖ * sdMetricInner Q x x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let Qclm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q
    have hnorm_sq : ‖x‖ ^ 2 = sdMetricInner Q⁻¹ x (Qclm x) := by
      rw [sdMetricInner_def, toEuclideanCLM_inv_apply_of_posDef hQ, real_inner_self_eq_norm_sq]
    have hcs : ‖x‖ ^ 2 ≤ sdMetricNorm Q⁻¹ x * sdMetricNorm Q⁻¹ (Qclm x) := by
      rw [hnorm_sq]
      exact (le_abs_self _).trans (abs_sdMetricInner_le hQ.inv x (Qclm x))
    rw [sdMetricNorm_inv_apply_of_posDef hQ] at hcs
    have hinv_le : sdMetricNorm Q⁻¹ x ≤ Real.sqrt ‖Q⁻¹‖ * ‖x‖ := by
      rw [sdMetricNorm_def, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (sdMetricInner_self_le_norm_mul x)
    have hcomb : ‖x‖ * ‖x‖ ≤ ‖x‖ * (Real.sqrt ‖Q⁻¹‖ * sdMetricNorm Q x) := by
      calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq ‖x‖).symm
        _ ≤ sdMetricNorm Q⁻¹ x * sdMetricNorm Q x := hcs
        _ ≤ (Real.sqrt ‖Q⁻¹‖ * ‖x‖) * sdMetricNorm Q x :=
            mul_le_mul_of_nonneg_right hinv_le (sdMetricNorm_nonneg Q x)
        _ = ‖x‖ * (Real.sqrt ‖Q⁻¹‖ * sdMetricNorm Q x) := by ring
    have hlin : ‖x‖ ≤ Real.sqrt ‖Q⁻¹‖ * sdMetricNorm Q x :=
      le_of_mul_le_mul_left hcomb hx_pos
    have hsq := pow_le_pow_left₀ (norm_nonneg x) hlin 2
    rwa [mul_pow, Real.sq_sqrt (norm_nonneg _), sdMetricNorm_sq hQ] at hsq

/-- Spectral metric operator bounds `(L⁻¹, L)` for a symmetric positive-definite matrix `Q`
satisfying `1 < L`, `‖Q‖ ≤ L`, and `‖Q⁻¹‖ ≤ L`. -/
theorem isMetricOperator_of_posDef_of_norm_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {L : ℝ} (hL_gt : 1 < L) (hQ_le : ‖Q‖ ≤ L) (hQinv_le : ‖Q⁻¹‖ ≤ L) :
    MonotoneOperator.IsMetricOperator
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) L⁻¹ L := by
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt
  refine ⟨isSymmetric_toEuclideanCLM_of_isHermitian hQ.isHermitian, inv_pos.mpr hL_pos,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ‖x‖ ^ 2 ≤ L * sdMetricInner Q x x :=
      (norm_sq_le_norm_inv_mul_sdMetricInner hQ x).trans
        (mul_le_mul_of_nonneg_right hQinv_le (sdMetricInner_self_nonneg hQ x))
    rw [inv_mul_eq_div, div_le_iff₀ hL_pos, mul_comm]
    exact h1
  · exact (sdMetricInner_self_le_norm_mul x).trans (mul_le_mul_of_nonneg_right hQ_le (sq_nonneg _))

/-- Spectral metric operator bounds `(L⁻¹, L)` for the inverse `Q⁻¹` of a symmetric
positive-definite matrix `Q` satisfying `1 < L`, `‖Q‖ ≤ L`, and `‖Q⁻¹‖ ≤ L`. -/
theorem isMetricOperator_inv_of_posDef_of_norm_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {L : ℝ} (hL_gt : 1 < L) (hQ_le : ‖Q‖ ≤ L) (hQinv_le : ‖Q⁻¹‖ ≤ L) :
    MonotoneOperator.IsMetricOperator
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q⁻¹) L⁻¹ L := by
  have hinv_inv : (Q⁻¹)⁻¹ = Q := by
    let _ := hQ.isUnit.invertible
    exact Matrix.inv_inv_of_invertible Q
  refine isMetricOperator_of_posDef_of_norm_le hQ.inv hL_gt hQinv_le ?_
  rwa [hinv_inv]

end WeightedMetric

/-! ### State-Dependent Metric Projection and Joint Continuity -/

section MetricProj

variable {n : ℕ}

/-- The $Q$-metric projection $P_{S, Q}(y) := \arg\min_{z \in S} \frac{1}{2}\|z - y\|_Q^2$ onto
`S : Set (EuclideanSpace ℝ (Fin n))` induced by `Q : Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] noncomputable def sdMetricProj (S : Set (EuclideanSpace ℝ (Fin n)))
    (Q : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  MonotoneOperator.metricProj (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) S y

/-- Definitional unfolding of `Optimization.sdMetricProj`. -/
theorem sdMetricProj_def (S : Set (EuclideanSpace ℝ (Fin n)))
    (Q : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    sdMetricProj S Q y =
      MonotoneOperator.metricProj (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) S y :=
  rfl

/-- Membership of `sdMetricProj S Q y` in `S` for nonempty closed convex `S` and `Q.PosDef`. -/
theorem sdMetricProj_mem {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    sdMetricProj S Q y ∈ S := by
  obtain ⟨m, M₀, hM⟩ := exists_isMetricOperator_of_posDef hQ
  exact MonotoneOperator.metricProj_mem hM hS_ne hS_closed hS_conv y

/-- First-order variational inequality satisfied by `sdMetricProj S Q y`:
$0 \le \langle P_{S,Q}(y) - y, w - P_{S,Q}(y) \rangle_Q$ for every `w ∈ S`. -/
theorem sdMetricInner_sdMetricProj_ge_zero {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (y : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ S) :
    0 ≤ sdMetricInner Q (sdMetricProj S Q y - y) (w - sdMetricProj S Q y) := by
  obtain ⟨m, M₀, hM⟩ := exists_isMetricOperator_of_posDef hQ
  have hspec := (MonotoneOperator.metricProj_spec hM hS_ne hS_closed hS_conv y).2 w hw
  have hneg :
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q (sdMetricProj S Q y - y) =
        -Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q (y - sdMetricProj S Q y) := by
    rw [← map_neg, neg_sub]
  rw [sdMetricInner_symm_of_posDef hQ, sdMetricInner_def, hneg, inner_neg_right, neg_nonneg,
    real_inner_comm]
  exact hspec

/-- Variational characterization of the metric projection: for `z ∈ S`, `z = P_{S, Q}(y)` if and
only if $0 \le \langle z - y, w - z \rangle_Q$ for all `w ∈ S`. -/
theorem eq_sdMetricProj_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (y : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ S) :
    z = sdMetricProj S Q y ↔ ∀ w ∈ S, 0 ≤ sdMetricInner Q (z - y) (w - z) := by
  refine ⟨fun h w hw ↦ h ▸ sdMetricInner_sdMetricProj_ge_zero hS_ne hS_closed hS_conv hQ y hw,
    fun h ↦ ?_⟩
  set p := sdMetricProj S Q y
  have hp_mem : p ∈ S := sdMetricProj_mem hS_ne hS_closed hS_conv hQ y
  have h₁ : 0 ≤ sdMetricInner Q (z - y) (p - z) := h p hp_mem
  have h₂ : 0 ≤ sdMetricInner Q (p - y) (z - p) :=
    sdMetricInner_sdMetricProj_ge_zero hS_ne hS_closed hS_conv hQ y hz
  have hpz : p - z = -(z - p) := by abel
  have hsub : (z - y) - (p - y) = z - p := by abel
  rw [hpz, sdMetricInner_neg_right] at h₁
  have hself : sdMetricInner Q (z - p) (z - p) ≤ 0 := by
    calc sdMetricInner Q (z - p) (z - p)
        = sdMetricInner Q ((z - y) - (p - y)) (z - p) := by rw [hsub]
      _ = sdMetricInner Q (z - y) (z - p) - sdMetricInner Q (p - y) (z - p) :=
          sdMetricInner_sub_left Q (z - y) (p - y) (z - p)
      _ ≤ 0 := by linarith [h₁, h₂]
  have hzero : sdMetricNorm Q (z - p) = 0 := by
    rw [sdMetricNorm_def, Real.sqrt_eq_zero (sdMetricInner_self_nonneg hQ _)]
    exact le_antisymm hself (sdMetricInner_self_nonneg hQ _)
  exact sub_eq_zero.mp ((sdMetricNorm_eq_zero_iff hQ).mp hzero)

/-- `sdMetricProj S Q y` minimizes $z \mapsto \frac{1}{2}\|z - y\|_Q^2$ over `S`. -/
theorem isMinOn_half_sdMetricNorm_sq_sdMetricProj {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun z ↦ (1 / 2 : ℝ) * sdMetricNorm Q (z - y) ^ 2) S (sdMetricProj S Q y) := by
  intro w hw
  set p := sdMetricProj S Q y
  have hdecomp : w - y = (w - p) + (p - y) := by abel
  have hadd := sdMetricNorm_add_sq hQ (w - p) (p - y)
  rw [← hdecomp] at hadd
  have hvi : 0 ≤ sdMetricInner Q (p - y) (w - p) :=
    sdMetricInner_sdMetricProj_ge_zero hS_ne hS_closed hS_conv hQ y hw
  rw [sdMetricInner_symm_of_posDef hQ] at hvi
  have hsq_nn : 0 ≤ sdMetricNorm Q (w - p) ^ 2 := sq_nonneg _
  dsimp only
  change (1 / 2 : ℝ) * sdMetricNorm Q (p - y) ^ 2 ≤ (1 / 2 : ℝ) * sdMetricNorm Q (w - y) ^ 2
  linarith

/-- Unique minimization characterization of `sdMetricProj S Q y`: `p = sdMetricProj S Q y` is the
unique minimizer in `S` of $z \mapsto \frac{1}{2}\|z - y\|_Q^2$. -/
theorem existsUnique_isMinOn_half_sdMetricNorm_sq {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    ∃! z : EuclideanSpace ℝ (Fin n),
      z ∈ S ∧ IsMinOn (fun u ↦ (1 / 2 : ℝ) * sdMetricNorm Q (u - y) ^ 2) S z := by
  set p := sdMetricProj S Q y
  refine ⟨p, ⟨sdMetricProj_mem hS_ne hS_closed hS_conv hQ y,
    isMinOn_half_sdMetricNorm_sq_sdMetricProj hS_ne hS_closed hS_conv hQ y⟩,
    fun z ⟨hz_mem, hz_min⟩ ↦ ?_⟩
  have hp_mem : p ∈ S := sdMetricProj_mem hS_ne hS_closed hS_conv hQ y
  have hp_le_z : (1 / 2 : ℝ) * sdMetricNorm Q (p - y) ^ 2 ≤
      (1 / 2 : ℝ) * sdMetricNorm Q (z - y) ^ 2 :=
    isMinOn_half_sdMetricNorm_sq_sdMetricProj hS_ne hS_closed hS_conv hQ y hz_mem
  have hz_le_p : (1 / 2 : ℝ) * sdMetricNorm Q (z - y) ^ 2 ≤
      (1 / 2 : ℝ) * sdMetricNorm Q (p - y) ^ 2 := hz_min hp_mem
  have hdecomp : z - y = (z - p) + (p - y) := by abel
  have hadd := sdMetricNorm_add_sq hQ (z - p) (p - y)
  rw [← hdecomp] at hadd
  have hvi : 0 ≤ sdMetricInner Q (p - y) (z - p) :=
    sdMetricInner_sdMetricProj_ge_zero hS_ne hS_closed hS_conv hQ y hz_mem
  rw [sdMetricInner_symm_of_posDef hQ] at hvi
  have hsq_le : sdMetricNorm Q (z - p) ^ 2 ≤ 0 := by linarith
  have hzero : sdMetricNorm Q (z - p) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  exact sub_eq_zero.mp ((sdMetricNorm_eq_zero_iff hQ).mp hzero)

/-- Points already in `S` are fixed by `sdMetricProj S Q`. -/
@[simp]
theorem sdMetricProj_eq_self_of_mem {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ S) :
    sdMetricProj S Q y = y :=
  ((eq_sdMetricProj_iff hS_ne hS_closed hS_conv hQ y hy).mpr (fun _ _ ↦ by simp)).symm

/-- For the identity matrix `1`, `sdMetricProj S 1 y` agrees with `GameTheory.hilbertProjection`. -/
theorem sdMetricProj_one_eq_hilbertProjection {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (y : EuclideanSpace ℝ (Fin n)) :
    sdMetricProj S 1 y =
      GameTheory.hilbertProjection S hS_ne hS_closed.isComplete hS_conv y := by
  have hOne : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    rw [Matrix.one_mulVec, star_trivial, dotProduct]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hp_mem : sdMetricProj S 1 y ∈ S :=
    sdMetricProj_mem hS_ne hS_closed hS_conv hOne y
  rw [GameTheory.eq_hilbertProjection_iff hS_ne hS_closed.isComplete hS_conv]
  refine ⟨hp_mem, fun w hw ↦ ?_⟩
  have hvi := sdMetricInner_sdMetricProj_ge_zero hS_ne hS_closed hS_conv hOne y hw
  rw [sdMetricInner_one] at hvi
  have hneg : y - sdMetricProj S 1 y = -(sdMetricProj S 1 y - y) := by abel
  rw [hneg, inner_neg_left]
  linarith

/-- Nonexpansiveness of `sdMetricProj S Q` in the `sdMetricNorm Q` norm. -/
theorem sdMetricNorm_sdMetricProj_sub_le {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm Q (sdMetricProj S Q y₁ - sdMetricProj S Q y₂) ≤ sdMetricNorm Q (y₁ - y₂) := by
  set p₁ := sdMetricProj S Q y₁
  set p₂ := sdMetricProj S Q y₂
  have hp₁ : p₁ ∈ S := sdMetricProj_mem hS_ne hS_closed hS_conv hQ y₁
  have hp₂ : p₂ ∈ S := sdMetricProj_mem hS_ne hS_closed hS_conv hQ y₂
  have h₁ : 0 ≤ sdMetricInner Q (p₁ - y₁) (p₂ - p₁) :=
    sdMetricInner_sdMetricProj_ge_zero hS_ne hS_closed hS_conv hQ y₁ hp₂
  have h₂ : 0 ≤ sdMetricInner Q (p₂ - y₂) (p₁ - p₂) :=
    sdMetricInner_sdMetricProj_ge_zero hS_ne hS_closed hS_conv hQ y₂ hp₁
  have hneg : p₂ - p₁ = -(p₁ - p₂) := by abel
  rw [hneg, sdMetricInner_neg_right] at h₁
  have hsplit : (p₁ - y₁) - (p₂ - y₂) = (p₁ - p₂) - (y₁ - y₂) := by abel
  have hdiff : sdMetricInner Q ((p₁ - p₂) - (y₁ - y₂)) (p₁ - p₂) ≤ 0 := by
    rw [← hsplit, sdMetricInner_sub_left]
    linarith
  rw [sdMetricInner_sub_left, ← sdMetricNorm_sq hQ (p₁ - p₂),
    sdMetricInner_symm_of_posDef hQ (y₁ - y₂) (p₁ - p₂)] at hdiff
  have hsq :
      sdMetricNorm Q (p₁ - p₂) ^ 2 ≤ sdMetricNorm Q (p₁ - p₂) * sdMetricNorm Q (y₁ - y₂) := by
    have hcs := (le_abs_self _).trans (abs_sdMetricInner_le hQ (p₁ - p₂) (y₁ - y₂))
    linarith
  by_cases h0 : sdMetricNorm Q (p₁ - p₂) = 0
  · rw [h0]
    exact sdMetricNorm_nonneg Q (y₁ - y₂)
  · have hpos : 0 < sdMetricNorm Q (p₁ - p₂) :=
      lt_of_le_of_ne (sdMetricNorm_nonneg Q (p₁ - p₂)) (Ne.symm h0)
    exact le_of_mul_le_mul_left (by nlinarith) hpos

/-- Euclidean Lipschitz estimate for `sdMetricProj S Q₁` given spectral metric operator bounds
`(m, M₀)` for `Q₁`. -/
theorem norm_sdMetricProj_sub_le_of_isMetricOperator {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁.PosDef) {m M₀ : ℝ}
    (hM₁ : MonotoneOperator.IsMetricOperator
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q₁) m M₀)
    (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    ‖sdMetricProj S Q₁ z₁ - sdMetricProj S Q₁ z₂‖ ≤ Real.sqrt (M₀ / m) * ‖z₁ - z₂‖ := by
  have hm_pos : 0 < m := hM₁.pos_lower
  by_cases hsub : ∀ v : EuclideanSpace ℝ (Fin n), v = 0
  · simp [hsub (sdMetricProj S Q₁ z₁ - sdMetricProj S Q₁ z₂), hsub (z₁ - z₂)]
  · push Not at hsub
    obtain ⟨v, hv⟩ := hsub
    have hM₀_nn : 0 ≤ M₀ := by
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      have hpos : 0 < M₀ * ‖v‖ ^ 2 :=
        lt_of_lt_of_le (mul_pos hm_pos hv_pos) ((hM₁.lower_le v).trans (hM₁.le_upper v))
      exact (pos_of_mul_pos_left hpos (sq_nonneg _)).le
    have hlow := MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM₁
      (sdMetricProj S Q₁ z₁ - sdMetricProj S Q₁ z₂)
    have hnonexp := sdMetricNorm_sdMetricProj_sub_le hS_ne hS_closed hS_conv hQ₁ z₁ z₂
    have hupp := MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM₁ (z₁ - z₂)
    rw [← sdMetricNorm_eq_metricNorm] at hlow hupp
    have hm_sqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hcomb : Real.sqrt m * ‖sdMetricProj S Q₁ z₁ - sdMetricProj S Q₁ z₂‖ ≤
        Real.sqrt M₀ * ‖z₁ - z₂‖ :=
      hlow.trans (hnonexp.trans hupp)
    rw [← le_div_iff₀' hm_sqrt_pos] at hcomb
    have hsqrt : Real.sqrt M₀ * ‖z₁ - z₂‖ / Real.sqrt m = Real.sqrt (M₀ / m) * ‖z₁ - z₂‖ := by
      rw [Real.sqrt_div hM₀_nn, div_mul_eq_mul_div]
    rwa [← hsqrt]

/-- Quantitative metric perturbation bound for `sdMetricProj`: if `Q₁` has lower spectral bound `m`
and `Q₂.PosDef`, then
`‖sdMetricProj S Q₁ z - sdMetricProj S Q₂ z‖ ≤ (‖sdMetricProj S Q₂ z - z‖ / m) * ‖Q₁ - Q₂‖`. -/
theorem norm_sdMetricProj_sub_sdMetricProj_metric_le {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef)
    {m M₀ : ℝ}
    (hM₁ : MonotoneOperator.IsMetricOperator
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q₁) m M₀)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖sdMetricProj S Q₁ z - sdMetricProj S Q₂ z‖ ≤
      (‖sdMetricProj S Q₂ z - z‖ / m) * ‖Q₁ - Q₂‖ := by
  set y₁ := sdMetricProj S Q₁ z
  set y₂ := sdMetricProj S Q₂ z
  have hy₁ : y₁ ∈ S := sdMetricProj_mem hS_ne hS_closed hS_conv hQ₁ z
  have hy₂ : y₂ ∈ S := sdMetricProj_mem hS_ne hS_closed hS_conv hQ₂ z
  have h₁ : 0 ≤ sdMetricInner Q₁ (y₁ - z) (y₂ - y₁) :=
    sdMetricInner_sdMetricProj_ge_zero hS_ne hS_closed hS_conv hQ₁ z hy₂
  have h₂ : 0 ≤ sdMetricInner Q₂ (y₂ - z) (y₁ - y₂) :=
    sdMetricInner_sdMetricProj_ge_zero hS_ne hS_closed hS_conv hQ₂ z hy₁
  have hneg : y₂ - y₁ = -(y₁ - y₂) := by abel
  rw [hneg, sdMetricInner_neg_right, neg_nonneg] at h₁
  have hid : sdMetricInner Q₁ (y₁ - y₂) (y₁ - y₂) =
      sdMetricInner Q₁ (y₁ - z) (y₁ - y₂) - sdMetricInner Q₁ (y₂ - z) (y₁ - y₂) := by
    have hsplit : y₁ - y₂ = (y₁ - z) - (y₂ - z) := by abel
    nth_rw 1 [hsplit]
    rw [sdMetricInner_sub_left]
  have hsum : sdMetricInner Q₁ (y₁ - y₂) (y₁ - y₂) ≤
      sdMetricInner (Q₂ - Q₁) (y₂ - z) (y₁ - y₂) := by
    rw [hid, sdMetricInner_matrix_sub]
    linarith
  have hlow : m * ‖y₁ - y₂‖ ^ 2 ≤ sdMetricInner Q₁ (y₁ - y₂) (y₁ - y₂) := hM₁.lower_le (y₁ - y₂)
  have hupp : sdMetricInner (Q₂ - Q₁) (y₂ - z) (y₁ - y₂) ≤
      ‖Q₁ - Q₂‖ * ‖y₂ - z‖ * ‖y₁ - y₂‖ := by
    let D := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q₂ - Q₁)
    calc sdMetricInner (Q₂ - Q₁) (y₂ - z) (y₁ - y₂)
        = ⟪y₁ - y₂, D (y₂ - z)⟫_ℝ := by
            rw [sdMetricInner_symm (hQ₂.isHermitian.sub hQ₁.isHermitian), sdMetricInner_def]
      _ ≤ ‖y₁ - y₂‖ * ‖D (y₂ - z)‖ := real_inner_le_norm _ _
      _ ≤ ‖y₁ - y₂‖ * (‖D‖ * ‖y₂ - z‖) :=
          mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _)
      _ = ‖Q₁ - Q₂‖ * ‖y₂ - z‖ * ‖y₁ - y₂‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, norm_sub_rev Q₂ Q₁]
          ring
  by_cases h0 : ‖y₁ - y₂‖ = 0
  · rw [h0]
    exact mul_nonneg (div_nonneg (norm_nonneg _) hM₁.pos_lower.le) (norm_nonneg _)
  · have hpos : 0 < ‖y₁ - y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hquad : m * (‖y₁ - y₂‖ * ‖y₁ - y₂‖) ≤ (‖Q₁ - Q₂‖ * ‖y₂ - z‖) * ‖y₁ - y₂‖ := by
      have hsq : ‖y₁ - y₂‖ ^ 2 = ‖y₁ - y₂‖ * ‖y₁ - y₂‖ := sq _
      linarith
    have hlin : m * ‖y₁ - y₂‖ ≤ ‖Q₁ - Q₂‖ * ‖y₂ - z‖ := by
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hM₁.pos_lower]
    nlinarith

private lemma norm_sdMetricProj_sub_self_le_of_isMetricOperator
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {m M₀ : ℝ}
    (hM : MonotoneOperator.IsMetricOperator
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) m M₀)
    {s₀ : EuclideanSpace ℝ (Fin n)} (hs₀ : s₀ ∈ S) (z : EuclideanSpace ℝ (Fin n)) :
    ‖sdMetricProj S Q z - z‖ ≤ (1 + Real.sqrt (M₀ / m)) * ‖s₀ - z‖ := by
  have h1 : ‖sdMetricProj S Q z - s₀‖ ≤ Real.sqrt (M₀ / m) * ‖z - s₀‖ := by
    have hs := sdMetricProj_eq_self_of_mem hS_ne hS_closed hS_conv hQ hs₀
    simpa [hs] using norm_sdMetricProj_sub_le_of_isMetricOperator hS_ne hS_closed hS_conv hQ hM z s₀
  have htri : ‖sdMetricProj S Q z - z‖ ≤ ‖sdMetricProj S Q z - s₀‖ + ‖s₀ - z‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (sdMetricProj S Q z - s₀) (s₀ - z)
  rw [norm_sub_rev z s₀] at h1
  linarith

/-- Global Lipschitz continuity of `(Q, z) ↦ sdMetricProj S Q z` on `𝒬 ×ˢ K` whenever `𝒬` is
a compact set of positive-definite matrices and `K` is a compact set in `EuclideanSpace ℝ (Fin n)`.
-/
theorem lipschitzOn_uncurry_sdMetricProj_of_isCompact
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {𝒬 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒬_comp : IsCompact 𝒬)
    (h𝒬_pd : ∀ Q ∈ 𝒬, Q.PosDef)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) :
    ∃ C : ℝ≥0,
      LipschitzOnWith C
        (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
          sdMetricProj S p.1 p.2)
        (𝒬 ×ˢ K) := by
  obtain ⟨m, M₀, hm_pos, hm_le, h𝒬_op⟩ :=
    exists_uniform_isMetricOperator_of_isCompact_posDef h𝒬_comp h𝒬_pd
  have hs₀_ex := hS_ne
  obtain ⟨s₀, hs₀⟩ := hs₀_ex
  have hK_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, ‖s₀ - z‖ ≤ R := by
    obtain ⟨r, hr⟩ := hK_comp.isBounded.subset_closedBall s₀
    refine ⟨max r 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have hz_ball : dist z s₀ ≤ r := Metric.mem_closedBall.mp (hr hz)
    rw [dist_comm, dist_eq_norm] at hz_ball
    exact hz_ball.trans (le_max_left _ _)
  obtain ⟨R, hR_nn, hR⟩ := hK_bdd
  let C₁ : ℝ := Real.sqrt (M₀ / m)
  let C₂ : ℝ := ((1 + Real.sqrt (M₀ / m)) * R) / m
  let C : ℝ≥0 := ⟨C₁ + C₂, by positivity⟩
  refine ⟨C, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro ⟨Q₁, z₁⟩ ⟨hQ₁, hz₁⟩ ⟨Q₂, z₂⟩ ⟨hQ₂, hz₂⟩
  have hM₁ := h𝒬_op Q₁ hQ₁
  have hM₂ := h𝒬_op Q₂ hQ₂
  have h_z : ‖sdMetricProj S Q₁ z₁ - sdMetricProj S Q₁ z₂‖ ≤ C₁ * ‖z₁ - z₂‖ :=
    norm_sdMetricProj_sub_le_of_isMetricOperator hS_ne hS_closed hS_conv
      (h𝒬_pd Q₁ hQ₁) hM₁ z₁ z₂
  have h_Q : ‖sdMetricProj S Q₁ z₂ - sdMetricProj S Q₂ z₂‖ ≤ C₂ * ‖Q₁ - Q₂‖ := by
    have hstep := norm_sdMetricProj_sub_sdMetricProj_metric_le hS_ne hS_closed hS_conv
      (h𝒬_pd Q₁ hQ₁) (h𝒬_pd Q₂ hQ₂) hM₁ z₂
    have hbd : ‖sdMetricProj S Q₂ z₂ - z₂‖ ≤ (1 + Real.sqrt (M₀ / m)) * R :=
      (norm_sdMetricProj_sub_self_le_of_isMetricOperator hS_ne hS_closed hS_conv
        (h𝒬_pd Q₂ hQ₂) hM₂ hs₀ z₂).trans
        (mul_le_mul_of_nonneg_left (hR z₂ hz₂) (by positivity))
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hbd hm_pos.le) (norm_nonneg _))
  have htri : ‖sdMetricProj S Q₁ z₁ - sdMetricProj S Q₂ z₂‖ ≤
      ‖sdMetricProj S Q₁ z₁ - sdMetricProj S Q₁ z₂‖ +
        ‖sdMetricProj S Q₁ z₂ - sdMetricProj S Q₂ z₂‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      (sdMetricProj S Q₁ z₁ - sdMetricProj S Q₁ z₂)
      (sdMetricProj S Q₁ z₂ - sdMetricProj S Q₂ z₂)
  rw [dist_eq_norm]
  have hz_le_max : ‖z₁ - z₂‖ ≤ dist (Q₁, z₁) (Q₂, z₂) := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact le_max_right _ _
  have hQ_le_max : ‖Q₁ - Q₂‖ ≤ dist (Q₁, z₁) (Q₂, z₂) := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact le_max_left _ _
  have hC₁_nn : 0 ≤ C₁ := Real.sqrt_nonneg _
  have hC₂_nn : 0 ≤ C₂ := by positivity
  calc ‖sdMetricProj S Q₁ z₁ - sdMetricProj S Q₂ z₂‖
      ≤ C₁ * ‖z₁ - z₂‖ + C₂ * ‖Q₁ - Q₂‖ := by linarith
    _ ≤ C₁ * dist (Q₁, z₁) (Q₂, z₂) + C₂ * dist (Q₁, z₁) (Q₂, z₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hz_le_max hC₁_nn)
          (mul_le_mul_of_nonneg_left hQ_le_max hC₂_nn)
    _ = (C : ℝ) * dist (Q₁, z₁) (Q₂, z₂) := by
        change C₁ * dist (Q₁, z₁) (Q₂, z₂) + C₂ * dist (Q₁, z₁) (Q₂, z₂) =
          (C₁ + C₂) * dist (Q₁, z₁) (Q₂, z₂)
        ring

/-- Local Lipschitz continuity of `(Q, z) ↦ sdMetricProj S Q z` on `𝒬 ×ˢ Set.univ` for any
compact family `𝒬` of symmetric positive-definite matrices. -/
theorem locallyLipschitzOn_uncurry_sdMetricProj
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {𝒬 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒬_comp : IsCompact 𝒬)
    (h𝒬_pd : ∀ Q ∈ 𝒬, Q.PosDef) :
    LocallyLipschitzOn (𝒬 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
      (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        sdMetricProj S p.1 p.2) := by
  rintro ⟨Q, z⟩ ⟨hQ, -⟩
  obtain ⟨C, hC⟩ := lipschitzOn_uncurry_sdMetricProj_of_isCompact hS_ne hS_closed hS_conv
    h𝒬_comp h𝒬_pd (isCompact_closedBall z 1)
  refine ⟨C, 𝒬 ×ˢ Metric.closedBall z 1, ?_, hC⟩
  have hnhds : (Set.univ ×ˢ Metric.closedBall z 1 :
      Set (Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n))) ∈ 𝓝 (Q, z) :=
    prod_mem_nhds Filter.univ_mem (Metric.closedBall_mem_nhds z zero_lt_one)
  have hinter : (𝒬 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) ∩
      (Set.univ ×ˢ Metric.closedBall z 1) = 𝒬 ×ˢ Metric.closedBall z 1 := by
    ext ⟨Q', z'⟩
    simp
  rw [← hinter]
  exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hnhds)

/-- Continuity of `(Q, z) ↦ sdMetricProj S Q z` on `𝒬 ×ˢ Set.univ` for any compact family `𝒬`
of symmetric positive-definite matrices. -/
theorem continuousOn_uncurry_sdMetricProj
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {𝒬 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒬_comp : IsCompact 𝒬)
    (h𝒬_pd : ∀ Q ∈ 𝒬, Q.PosDef) :
    ContinuousOn
      (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        sdMetricProj S p.1 p.2)
      (𝒬 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
  (locallyLipschitzOn_uncurry_sdMetricProj hS_ne hS_closed hS_conv h𝒬_comp h𝒬_pd).continuousOn

/-- Uniform Lipschitz bound in the metric matrix `Q` on `K` for compact `𝒬 ⊆ {Q | Q.PosDef}`
and compact `K ⊆ EuclideanSpace ℝ (Fin n)`. -/
theorem exists_pos_norm_sdMetricProj_sub_le_of_isCompact
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {𝒬 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒬_comp : IsCompact 𝒬)
    (h𝒬_pd : ∀ Q ∈ 𝒬, Q.PosDef)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) :
    ∃ C > 0, ∀ z ∈ K, ∀ Q₁ ∈ 𝒬, ∀ Q₂ ∈ 𝒬,
      ‖sdMetricProj S Q₁ z - sdMetricProj S Q₂ z‖ ≤ C * ‖Q₁ - Q₂‖ := by
  obtain ⟨m, M₀, hm_pos, -, h𝒬_op⟩ :=
    exists_uniform_isMetricOperator_of_isCompact_posDef h𝒬_comp h𝒬_pd
  have hs₀_ex := hS_ne
  obtain ⟨s₀, hs₀⟩ := hs₀_ex
  obtain ⟨r, hr⟩ := hK_comp.isBounded.subset_closedBall s₀
  let R : ℝ := max r 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  let C : ℝ := ((1 + Real.sqrt (M₀ / m)) * R) / m + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun z hz Q₁ hQ₁ Q₂ hQ₂ ↦ ?_⟩
  have hM₁ := h𝒬_op Q₁ hQ₁
  have hM₂ := h𝒬_op Q₂ hQ₂
  have hz_ball : ‖s₀ - z‖ ≤ R := by
    have hd : dist z s₀ ≤ r := Metric.mem_closedBall.mp (hr hz)
    rw [dist_comm, dist_eq_norm] at hd
    exact hd.trans (le_max_left _ _)
  have hstep := norm_sdMetricProj_sub_sdMetricProj_metric_le hS_ne hS_closed hS_conv
    (h𝒬_pd Q₁ hQ₁) (h𝒬_pd Q₂ hQ₂) hM₁ z
  have hbd : ‖sdMetricProj S Q₂ z - z‖ ≤ (1 + Real.sqrt (M₀ / m)) * R :=
    (norm_sdMetricProj_sub_self_le_of_isMetricOperator hS_ne hS_closed hS_conv
      (h𝒬_pd Q₂ hQ₂) hM₂ hs₀ z).trans (mul_le_mul_of_nonneg_left hz_ball (by positivity))
  have hdiv : ‖sdMetricProj S Q₂ z - z‖ / m ≤ C := by
    calc ‖sdMetricProj S Q₂ z - z‖ / m
        ≤ ((1 + Real.sqrt (M₀ / m)) * R) / m := div_le_div_of_nonneg_right hbd hm_pos.le
      _ ≤ C := le_add_of_nonneg_right zero_le_one
  exact hstep.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))

/-- A matrix `Q : Matrix (Fin n) (Fin n) ℝ` whose induced `toEuclideanCLM` satisfies
`MonotoneOperator.IsMetricOperator` with positive lower bound is symmetric positive definite. -/
theorem posDef_of_isMetricOperator {Q : Matrix (Fin n) (Fin n) ℝ} {m M₀ : ℝ}
    (hQ : MonotoneOperator.IsMetricOperator
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) m M₀) :
    Q.PosDef := by
  have hHerm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have hsym := hQ.isSymmetric ei ej
    change ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q ei, ej⟫_ℝ =
      ⟪ei, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q ej⟫_ℝ at hsym
    have hij : ⟪ei, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q ej⟫_ℝ = Q i j := by
      rw [Matrix.inner_toEuclideanCLM]
      simp [ei, ej, Matrix.mulVec, dotProduct]
    have hji : ⟪ej, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q ei⟫_ℝ = Q j i := by
      rw [Matrix.inner_toEuclideanCLM]
      simp [ei, ej, Matrix.mulVec, dotProduct]
    rw [Matrix.transpose_apply, ← hij, ← hji, real_inner_comm, hsym]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h ↦ hx (by simpa [v] using congrArg WithLp.ofLp h)
  have hpos : 0 < m * ‖v‖ ^ 2 := mul_pos hQ.pos_lower (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hle : m * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v⟫_ℝ :=
    hQ.lower_le v
  have hinner : ⟪v, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v⟫_ℝ = star x ⬝ᵥ Q *ᵥ x := by
    rw [Matrix.inner_toEuclideanCLM]
    simp [v]
  linarith

private lemma continuous_toEuclideanCLM_apply (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun Q ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v
      map_add' := fun Q₁ Q₂ ↦ by simp
      map_smul' := fun c Q ↦ by simp }
  exact L.continuous_of_finiteDimensional

private lemma isClosed_setOf_isMetricOperator (n : ℕ) {m M₀ : ℝ} (hm : 0 < m) :
    IsClosed {Q : Matrix (Fin n) (Fin n) ℝ |
      MonotoneOperator.IsMetricOperator
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) m M₀} := by
  let S₁ : Set (Matrix (Fin n) (Fin n) ℝ) :=
    ⋂ x : EuclideanSpace ℝ (Fin n), ⋂ y : EuclideanSpace ℝ (Fin n),
      {Q | ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q x, y⟫_ℝ =
        ⟪x, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q y⟫_ℝ}
  let S₂ : Set (Matrix (Fin n) (Fin n) ℝ) :=
    ⋂ x : EuclideanSpace ℝ (Fin n),
      {Q | m * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q x⟫_ℝ}
  let S₃ : Set (Matrix (Fin n) (Fin n) ℝ) :=
    ⋂ x : EuclideanSpace ℝ (Fin n),
      {Q | ⟪x, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q x⟫_ℝ ≤ M₀ * ‖x‖ ^ 2}
  have heq : {Q : Matrix (Fin n) (Fin n) ℝ |
      MonotoneOperator.IsMetricOperator
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) m M₀} = (S₁ ∩ S₂) ∩ S₃ := by
    ext Q
    simp only [S₁, S₂, S₃, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hQ
      exact ⟨⟨fun x y ↦ hQ.isSymmetric x y, hQ.lower_le⟩, hQ.le_upper⟩
    · rintro ⟨⟨hsym, hlow⟩, hupp⟩
      exact ⟨fun x y ↦ hsym x y, hm, hlow, hupp⟩
  have hS₁ : IsClosed S₁ := isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_eq ((continuous_toEuclideanCLM_apply x).inner continuous_const)
      (continuous_const.inner (continuous_toEuclideanCLM_apply y))
  have hS₂ : IsClosed S₂ := isClosed_iInter fun x ↦
    isClosed_le continuous_const (continuous_const.inner (continuous_toEuclideanCLM_apply x))
  have hS₃ : IsClosed S₃ := isClosed_iInter fun x ↦
    isClosed_le (continuous_const.inner (continuous_toEuclideanCLM_apply x)) continuous_const
  rw [heq]
  exact (hS₁.inter hS₂).inter hS₃

private lemma norm_le_of_isMetricOperator {Q : Matrix (Fin n) (Fin n) ℝ} {m M₀ : ℝ}
    (hQ : MonotoneOperator.IsMetricOperator
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) m M₀) :
    ‖Q‖ ≤ max 0 M₀ := by
  have hm := hQ.pos_lower
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _) fun y ↦ ?_
  by_cases hy : y = 0
  · simp [hy]
  · let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q
    by_cases hTy : T y = 0
    · simp only [T] at hTy
      rw [hTy, norm_zero]
      exact mul_nonneg (le_max_left _ _) (norm_nonneg y)
    · have hpol : ∀ u v : EuclideanSpace ℝ (Fin n),
          4 * ⟪u, T v⟫_ℝ = ⟪u + v, T (u + v)⟫_ℝ - ⟪u - v, T (u - v)⟫_ℝ := by
        intro u v
        have hsym : ⟪v, T u⟫_ℝ = ⟪u, T v⟫_ℝ := by
          rw [real_inner_comm]
          exact hQ.isSymmetric u v
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, hsym]
        ring
      have hbound_unit : ∀ u v : EuclideanSpace ℝ (Fin n),
          ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, T v⟫_ℝ ≤ M₀ := by
        intro u v hu hv
        have h1 : ⟪u + v, T (u + v)⟫_ℝ ≤ M₀ * ‖u + v‖ ^ 2 := hQ.le_upper (u + v)
        have h2 : 0 ≤ ⟪u - v, T (u - v)⟫_ℝ :=
          (mul_nonneg hm.le (sq_nonneg _)).trans (hQ.lower_le (u - v))
        have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
          parallelogram_law_with_norm ℝ u v
        have hM₀_nn : 0 ≤ M₀ := by
          have hpos := lt_of_lt_of_le (mul_pos hm (by rw [hu]; norm_num))
            ((hQ.lower_le u).trans (hQ.le_upper u))
          rw [hu, one_pow, mul_one] at hpos
          exact hpos.le
        have h3 : 4 * ⟪u, T v⟫_ℝ ≤ M₀ * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by
          have hle : M₀ * ‖u + v‖ ^ 2 ≤ M₀ * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hM₀_nn
          linarith [hpol u v]
        rw [hpar, hu, hv] at h3
        linarith
      let v := ‖y‖⁻¹ • y
      let u := ‖T v‖⁻¹ • T v
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hy_pos.ne']
      have hTv_ne : T v ≠ 0 := by
        intro h0
        apply hTy
        have hscaled : T y = ‖y‖ • T v := by
          simp [v, map_smul, smul_smul, mul_inv_cancel₀ hy_pos.ne']
        rw [hscaled, h0, smul_zero]
      have hTv_pos : 0 < ‖T v‖ := norm_pos_iff.mpr hTv_ne
      have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hTv_pos.ne']
      have huTv : ⟪u, T v⟫_ℝ = ‖T v‖ := by
        dsimp only [u]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hTv_pos.ne', one_mul]
      have hTv_le : ‖T v‖ ≤ max 0 M₀ :=
        (huTv ▸ hbound_unit u v hu_norm hv_norm).trans (le_max_right _ _)
      have hTy_eq : ‖T y‖ = ‖y‖ * ‖T v‖ := by
        have hscaled : T y = ‖y‖ • T v := by
          simp [v, map_smul, smul_smul, mul_inv_cancel₀ hy_pos.ne']
        rw [hscaled, norm_smul, Real.norm_of_nonneg hy_pos.le]
      rw [hTy_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right hTv_le hy_pos.le

/-- The spectral-interval family of matrices `Q` satisfying
`MonotoneOperator.IsMetricOperator (Matrix.toEuclideanCLM Q) m M₀` is compact. -/
theorem isCompact_setOf_isMetricOperator (n : ℕ) (m M₀ : ℝ) :
    IsCompact {Q : Matrix (Fin n) (Fin n) ℝ |
      MonotoneOperator.IsMetricOperator
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) m M₀} := by
  let 𝒬 : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {Q | MonotoneOperator.IsMetricOperator
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) m M₀}
  by_cases hm : 0 < m
  · have hclosed : IsClosed 𝒬 := isClosed_setOf_isMetricOperator n hm
    have hsub : 𝒬 ⊆ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) (max 0 M₀) := by
      intro Q hQ
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_isMetricOperator hQ
    exact (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) (max 0 M₀)).of_isClosed_subset
      hclosed hsub
  · have hemp : {Q : Matrix (Fin n) (Fin n) ℝ |
        MonotoneOperator.IsMetricOperator
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q) m M₀} = ∅ := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hQ
      exact hm hQ.pos_lower
    rw [hemp]
    exact isCompact_empty

end MetricProj

end Papers.arxiv_2607_14519
