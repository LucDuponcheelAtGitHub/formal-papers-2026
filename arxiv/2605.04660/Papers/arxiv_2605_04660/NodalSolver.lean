module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Papers.arxiv_2605_04660.EulerGoverning
import Papers.arxiv_2605_04660.IsoparametricReconstruction

/-!
# General Star Solver, Maire 2D Nodal Solver, and Augmented 2D Nodal Solver

Formalization of Sections 4.2 and 4.4 (local nodal solver) of Zhang, Wang, Shen, and Yang, *A
third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an accurate 2D
nodal solver* (`main.tex`), covering:
1. **General star solver & Maire 2D nodal solver (Sec. 4.2)**: `nodalSystemMatrix`,
   `nodalSystemRHS`, `nodalLSQObj`, `nodalVel`, `PosSemidef`/`PosDef`, least-squares optimality,
   and Maire's solver (`maireVel`, `maireBalance`, `maireVel_smooth_eq`).
2. **Augmented 2D nodal solver (Sec. 4.4)**: `ansPointPressureLeft`/`MidSplit`/`Right`,
   `ansVelCorrection`, `ansDeltaP`, `ansHalfPressureLeft`/`Right`, Simpson/symmetry identities,
   `ansNormalVel`, `ansVel`, `ansBalance`, and `ansVel_smooth_ne_witness`.

## Main declarations

- **General star solver**: `Papers.arxiv_2605_04660.LagrangianMCV.nodalSystemMatrix`,
  `Papers.arxiv_2605_04660.LagrangianMCV.nodalSystemRHS`,
  `Papers.arxiv_2605_04660.LagrangianMCV.nodalLSQObj`,
  `Papers.arxiv_2605_04660.LagrangianMCV.nodalVel`,
  `Papers.arxiv_2605_04660.LagrangianMCV.nodalSystemMatrix_isSymm`,
  `Papers.arxiv_2605_04660.LagrangianMCV.nodalSystemMatrix_posSemidef`,
  `Papers.arxiv_2605_04660.LagrangianMCV.nodalSystemMatrix_posDef`,
  `Papers.arxiv_2605_04660.LagrangianMCV.det_nodalSystemMatrix_pos`,
  `Papers.arxiv_2605_04660.LagrangianMCV.nodalBalance_iff_nodalVel`,
  `Papers.arxiv_2605_04660.LagrangianMCV.nodalLSQObj_eq_add_quad`,
  `Papers.arxiv_2605_04660.LagrangianMCV.nodalLSQObj_strict_min`.
- **Maire 2D nodal solver**:
  `Papers.arxiv_2605_04660.LagrangianMCV.maireHalfPressurePos`,
  `Papers.arxiv_2605_04660.LagrangianMCV.maireHalfPressureNeg`,
  `Papers.arxiv_2605_04660.LagrangianMCV.maireNormalVel`,
  `Papers.arxiv_2605_04660.LagrangianMCV.maireVel`,
  `Papers.arxiv_2605_04660.LagrangianMCV.maireBalance`,
  `Papers.arxiv_2605_04660.LagrangianMCV.maireBalance_iff_maireVel`,
  `Papers.arxiv_2605_04660.LagrangianMCV.maireVel_unique`,
  `Papers.arxiv_2605_04660.LagrangianMCV.maireVel_lsq_min`,
  `Papers.arxiv_2605_04660.LagrangianMCV.maireVel_smooth_eq`.
- **Augmented 2D nodal solver**:
  `Papers.arxiv_2605_04660.LagrangianMCV.ansPointPressureLeft`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansPointPressureMidSplit`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansPointPressureMidSplit_eq`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansPointPressureRight`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansVelCorrection`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansDeltaP`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansHalfPressureLeft`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansHalfPressureRight`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansHalfPressure_eq_raw_of_deltaP`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ans_simpson_pressure_identity`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ans_line1003_erratum_counterexample`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ans_line1215_line1226_erratum_counterexample`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansEffPressure`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansEffImpedance`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansNormalVel`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansVel`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansBalance`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansBalance_iff_ansVel`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansVel_unique`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansVel_lsq_min`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansVel_smooth_ne_witness`.

## Source correspondence

- `main.tex`: Sec. 4.2 (eqs. 731–781); Sec. 4.4 (eqs. 998–1006,
  1198–1437, 1464).

## Formalization Notes

- Line 1003 writes `\tilde{\mathbf{v}}^i_r` instead of `\tilde{\mathbf{v}}^i_{r+1}` in
  `\tilde{P}^i_{r+1}`; `ansPointPressureRight` uses `\tilde{\mathbf{v}}^i_{r+1}`, and
  `ans_line1003_erratum_counterexample` disproves the literal formula against eq. (1198).
- Lines 1215, 1217, 1224, and 1226 flip signs relative to eqs. (1204) and (1236);
  `ans_line1215_line1226_erratum_counterexample` checks the resulting `-\alpha w` sign error.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open scoped Matrix

private lemma inner_e2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma sum_e2_apply {α : Type*} (s : Finset α) (f : α → EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) : (∑ a ∈ s, f a) k = ∑ a ∈ s, (f a) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### 1. General Star Solver and Maire 2D Nodal Solver (Sec. 4.2, Eqs. 731–781) -/

section MaireNodalSolver

section GeneralStarSolver
variable {ι : Type*}

/-- Symmetric $2 \times 2$ star system matrix `M = ∑ e ∈ E, w e • (n e ⊗ n e)`. -/
def nodalSystemMatrix (E : Finset ι) (w : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ ∑ e ∈ E, w e * (n e i * n e j)

theorem nodalSystemMatrix_def (E : Finset ι) (w : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2)) :
    nodalSystemMatrix E w n = Matrix.of fun i j ↦ ∑ e ∈ E, w e * (n e i * n e j) := by rfl

@[simp, grind =] theorem nodalSystemMatrix_apply (E : Finset ι) (w : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    nodalSystemMatrix E w n i j = ∑ e ∈ E, w e * (n e i * n e j) := by rfl

/-- Star system right-hand side vector `b = ∑ e ∈ E, (w e * c e) • n e`. -/
def nodalSystemRHS (E : Finset ι) (w : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (c : ι → ℝ) : EuclideanSpace ℝ (Fin 2) := ∑ e ∈ E, (w e * c e) • n e

theorem nodalSystemRHS_def (E : Finset ι) (w : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (c : ι → ℝ) : nodalSystemRHS E w n c = ∑ e ∈ E, (w e * c e) • n e := by rfl

/-- Weighted normal-velocity least-squares objective `∑ e ∈ E, w e * (⟨v, n e⟩ - c e)^2`. -/
def nodalLSQObj (E : Finset ι) (w : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (c : ι → ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ e ∈ E, w e * (inner ℝ v (n e) - c e) ^ 2

theorem nodalLSQObj_def (E : Finset ι) (w : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (c : ι → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    nodalLSQObj E w n c v = ∑ e ∈ E, w e * (inner ℝ v (n e) - c e) ^ 2 := by rfl

/-- Nodal velocity `M⁻¹ *ᵥ b` solving `∑ e ∈ E, (w e * (⟨v, n e⟩ - c e)) • n e = 0`. -/
def nodalVel (E : Finset ι) (w : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (c : ι → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ((nodalSystemMatrix E w n)⁻¹ *ᵥ (nodalSystemRHS E w n c).ofLp)

theorem nodalVel_def (E : Finset ι) (w : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (c : ι → ℝ) : nodalVel E w n c =
      WithLp.toLp 2 ((nodalSystemMatrix E w n)⁻¹ *ᵥ (nodalSystemRHS E w n c).ofLp) := by rfl

/-- Symmetry of `nodalSystemMatrix`. -/
theorem nodalSystemMatrix_isSymm (E : Finset ι) (w : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) : (nodalSystemMatrix E w n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, nodalSystemMatrix_apply, mul_comm (n _ i) (n _ j)]

private lemma nodalSystemMatrix_quad_eq (E : Finset ι) (w : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (nodalSystemMatrix E w n *ᵥ x) =
      ∑ e ∈ E, w e * (x 0 * n e 0 + x 1 * n e 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, nodalSystemMatrix_apply,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

private lemma nodalSystemMatrix_mulVec_eq (E : Finset ι) (w : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 (nodalSystemMatrix E w n *ᵥ v.ofLp) =
      ∑ e ∈ E, (w e * inner ℝ v (n e)) • n e := by
  ext i; rw [WithLp.ofLp_toLp]
  have hrhs : (∑ e ∈ E, (w e * inner ℝ v (n e)) • n e) i =
      ∑ e ∈ E, w e * (v 0 * n e 0 + v 1 * n e 1) * n e i := by
    induction E using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
        rw [Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih, Finset.sum_cons,
          inner_e2]
  rw [hrhs]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nodalSystemMatrix_apply,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- Positive semidefiniteness of `nodalSystemMatrix` under nonnegative weights. -/
theorem nodalSystemMatrix_posSemidef (E : Finset ι) {w : ι → ℝ} (hw : ∀ e ∈ E, 0 ≤ w e)
    (n : ι → EuclideanSpace ℝ (Fin 2)) : (nodalSystemMatrix E w n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (nodalSystemMatrix_isSymm E w n)) fun x ↦ ?_
  rw [nodalSystemMatrix_quad_eq]
  exact Finset.sum_nonneg fun e he ↦ mul_nonneg (hw e he) (sq_nonneg _)

/-- Positive definiteness of `nodalSystemMatrix` under positive weights and at least two
non-collinear normals `n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0 ≠ 0`. -/
theorem nodalSystemMatrix_posDef (E : Finset ι) {w : ι → ℝ} (hw : ∀ e ∈ E, 0 < w e)
    {n : ι → EuclideanSpace ℝ (Fin 2)}
    (hnc : ∃ e₁ ∈ E, ∃ e₂ ∈ E, n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0 ≠ 0) :
    (nodalSystemMatrix E w n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (nodalSystemMatrix_isSymm E w n)) fun x hx ↦ ?_
  rw [nodalSystemMatrix_quad_eq]
  have hnonneg : ∀ e ∈ E, 0 ≤ w e * (x 0 * n e 0 + x 1 * n e 1) ^ 2 := fun e he ↦
    mul_nonneg (hw e he).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun hsum ↦ ?_
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum.symm
  obtain ⟨e₁, he₁, e₂, he₂, hdet⟩ := hnc
  have h1 : x 0 * n e₁ 0 + x 1 * n e₁ 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero e₁ he₁)).resolve_left (hw e₁ he₁).ne')
  have h2 : x 0 * n e₂ 0 + x 1 * n e₂ 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero e₂ he₂)).resolve_left (hw e₂ he₂).ne')
  have hx0 : x 0 = 0 := (mul_eq_zero.mp (show (n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0) * x 0 = 0 by
    linear_combination n e₂ 1 * h1 - n e₁ 1 * h2)).resolve_left hdet
  have hx1 : x 1 = 0 := (mul_eq_zero.mp (show (n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0) * x 1 = 0 by
    linear_combination -n e₂ 0 * h1 + n e₁ 0 * h2)).resolve_left hdet
  exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])

/-- Strict positivity of `det (nodalSystemMatrix E w n)` under `PosDef`. -/
theorem det_nodalSystemMatrix_pos {E : Finset ι} {w : ι → ℝ} (hw : ∀ e ∈ E, 0 < w e)
    {n : ι → EuclideanSpace ℝ (Fin 2)} (hnc : ∃ e₁ ∈ E, ∃ e₂ ∈ E, n e₁ 0 * n e₂ 1 - n e₁ 1 *
      n e₂ 0 ≠ 0) :
    0 < (nodalSystemMatrix E w n).det := (nodalSystemMatrix_posDef E hw hnc).det_pos

/-- Characterization of `nodalVel` by the linear balance system `∑ e, (w e * (⟨v, n e⟩ - c e)) •
n e = 0` whenever `nodalSystemMatrix E w n` is positive definite. -/
theorem nodalBalance_iff_nodalVel {E : Finset ι} {w : ι → ℝ} {n : ι → EuclideanSpace ℝ (Fin 2)}
    (hM : (nodalSystemMatrix E w n).PosDef) (c : ι → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (∑ e ∈ E, (w e * (inner ℝ v (n e) - c e)) • n e = 0) ↔ v = nodalVel E w n c := by
  have hdet : IsUnit (nodalSystemMatrix E w n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hsplit : ∑ e ∈ E, (w e * (inner ℝ v (n e) - c e)) • n e =
      WithLp.toLp 2 (nodalSystemMatrix E w n *ᵥ v.ofLp) - nodalSystemRHS E w n c := by
    rw [nodalSystemMatrix_mulVec_eq, nodalSystemRHS_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [← sub_smul]; congr 1; ring
  rw [hsplit, sub_eq_zero]; constructor
  · intro h; ext i
    have hmul := congrFun (congrArg ((nodalSystemMatrix E w n)⁻¹ *ᵥ ·) (congrArg WithLp.ofLp h)) i
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
  · rintro rfl; ext i; simp only [nodalVel_def, WithLp.ofLp_toLp]
    have hmul : nodalSystemMatrix E w n *ᵥ ((nodalSystemMatrix E w n)⁻¹ *ᵥ
        (nodalSystemRHS E w n c).ofLp) = (nodalSystemRHS E w n c).ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    exact congrFun hmul i

/-- Exact quadratic expansion of `nodalLSQObj` around `v* = nodalVel E w n c`. -/
theorem nodalLSQObj_eq_add_quad {E : Finset ι} {w : ι → ℝ} {n : ι → EuclideanSpace ℝ (Fin 2)}
    (hM : (nodalSystemMatrix E w n).PosDef) (c : ι → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    nodalLSQObj E w n c v = nodalLSQObj E w n c (nodalVel E w n c) +
      (v - nodalVel E w n c).ofLp ⬝ᵥ
        (nodalSystemMatrix E w n *ᵥ (v - nodalVel E w n c).ofLp) := by
  set v0 := nodalVel E w n c
  have hbal : ∑ e ∈ E, (w e * (inner ℝ v0 (n e) - c e)) • n e = 0 :=
    (nodalBalance_iff_nodalVel hM c v0).mpr rfl
  have hcross : ∑ e ∈ E, w e * (inner ℝ v0 (n e) - c e) * inner ℝ (v - v0) (n e) = 0 := by
    have hsum : ∑ e ∈ E, w e * (inner ℝ v0 (n e) - c e) * inner ℝ (v - v0) (n e) =
        inner ℝ (v - v0) (∑ e ∈ E, (w e * (inner ℝ v0 (n e) - c e)) • n e) := by
      rw [inner_sum]; exact Finset.sum_congr rfl fun e _ ↦ by rw [real_inner_smul_right]
    rw [hsum, hbal, inner_zero_right]
  have hq : (v - v0).ofLp ⬝ᵥ (nodalSystemMatrix E w n *ᵥ (v - v0).ofLp) =
      ∑ e ∈ E, w e * (inner ℝ (v - v0) (n e)) ^ 2 := by
    have h0 := nodalSystemMatrix_quad_eq E w n (v - v0).ofLp
    simp only [star_trivial] at h0; rw [h0]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [inner_e2]
  rw [nodalLSQObj_def, nodalLSQObj_def, hq]
  have hterm : ∑ e ∈ E, w e * (inner ℝ v (n e) - c e) ^ 2 = ∑ e ∈ E, (w e * (inner ℝ v0 (n e) -
      c e) ^ 2 + 2 * (w e * (inner ℝ v0 (n e) - c e) * inner ℝ (v - v0) (n e)) +
      w e * (inner ℝ (v - v0) (n e)) ^ 2) := Finset.sum_congr rfl fun e _ ↦ by
    have hin : inner ℝ v (n e) - c e = (inner ℝ v0 (n e) - c e) + inner ℝ (v - v0) (n e) := by
      rw [inner_sub_left]; ring
    rw [hin]; ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero,
    add_zero]

/-- Strict global least-squares optimality and uniqueness of `nodalVel`. -/
theorem nodalLSQObj_strict_min {E : Finset ι} {w : ι → ℝ} {n : ι → EuclideanSpace ℝ (Fin 2)}
    (hM : (nodalSystemMatrix E w n).PosDef) (c : ι → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    nodalLSQObj E w n c (nodalVel E w n c) ≤ nodalLSQObj E w n c v ∧
      (nodalLSQObj E w n c v = nodalLSQObj E w n c (nodalVel E w n c) ↔
        v = nodalVel E w n c) := by
  have hexp := nodalLSQObj_eq_add_quad hM c v
  have hq_nonneg : 0 ≤ (v - nodalVel E w n c).ofLp ⬝ᵥ
      (nodalSystemMatrix E w n *ᵥ (v - nodalVel E w n c).ofLp) := by
    simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (v - nodalVel E w n c).ofLp
  refine ⟨by linarith, ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩⟩; by_contra hne
  have hsub : (v - nodalVel E w n c).ofLp ≠ 0 := fun hz ↦
    hne (by ext i; exact sub_eq_zero.mp (congrFun hz i))
  have hpos := hM.dotProduct_mulVec_pos hsub; simp only [star_trivial] at hpos; linarith

end GeneralStarSolver

section MaireSpecific
variable {ι : Type*}

/-- Maire's `+`-side half-edge pressure `\tilde{P}_{e+}` (eq. 734). -/
def maireHalfPressurePos (P_pos α_pos : ℝ) (v_pos v_tilde n_e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  P_pos - α_pos * inner ℝ (v_tilde - v_pos) n_e

theorem maireHalfPressurePos_def (P_pos α_pos : ℝ)
    (v_pos v_tilde n_e : EuclideanSpace ℝ (Fin 2)) :
    maireHalfPressurePos P_pos α_pos v_pos v_tilde n_e =
      P_pos - α_pos * inner ℝ (v_tilde - v_pos) n_e := by rfl

/-- Maire's `-`-side half-edge pressure `\tilde{P}_{e-}` (eq. 738). -/
def maireHalfPressureNeg (P_neg α_neg : ℝ) (v_neg v_tilde n_e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  P_neg + α_neg * inner ℝ (v_tilde - v_neg) n_e

theorem maireHalfPressureNeg_def (P_neg α_neg : ℝ)
    (v_neg v_tilde n_e : EuclideanSpace ℝ (Fin 2)) :
    maireHalfPressureNeg P_neg α_neg v_neg v_tilde n_e =
      P_neg + α_neg * inner ℝ (v_tilde - v_neg) n_e := by rfl

/-- 1D acoustic Riemann normal velocity `\mathcal{V}_e` for Maire's solver (eq. 766). -/
def maireNormalVel (P_pos P_neg α_pos α_neg : ℝ) (v_pos v_neg n_e : EuclideanSpace ℝ (Fin 2)) :
    ℝ := (α_pos * inner ℝ v_pos n_e + α_neg * inner ℝ v_neg n_e + P_pos - P_neg) /
      (α_pos + α_neg)

theorem maireNormalVel_def (P_pos P_neg α_pos α_neg : ℝ)
    (v_pos v_neg n_e : EuclideanSpace ℝ (Fin 2)) : maireNormalVel P_pos P_neg α_pos α_neg v_pos
      v_neg n_e = (α_pos * inner ℝ v_pos n_e + α_neg * inner ℝ v_neg n_e + P_pos - P_neg) /
      (α_pos + α_neg) := by rfl

/-- Maire's nodal velocity `\tilde{\mathbf{v}}^i_r` (eq. 760). -/
def maireVel (E : Finset ι) (L : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (P_pos P_neg α_pos α_neg : ι → ℝ) (v_pos v_neg : ι → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := nodalVel E (fun e ↦ L e * (α_pos e + α_neg e)) n fun e ↦
  maireNormalVel (P_pos e) (P_neg e) (α_pos e) (α_neg e) (v_pos e) (v_neg e) (n e)

theorem maireVel_def (E : Finset ι) (L : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (P_pos P_neg α_pos α_neg : ι → ℝ) (v_pos v_neg : ι → EuclideanSpace ℝ (Fin 2)) :
    maireVel E L n P_pos P_neg α_pos α_neg v_pos v_neg =
      nodalVel E (fun e ↦ L e * (α_pos e + α_neg e)) n fun e ↦ maireNormalVel
        (P_pos e) (P_neg e) (α_pos e) (α_neg e) (v_pos e) (v_neg e) (n e) := by rfl

/-- Maire's nodal pressure balance residual `∑ e ∈ E, L_e (\tilde{P}_{e+} - \tilde{P}_{e-}) n_e`
(eq. 754). -/
def maireBalance (E : Finset ι) (L : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (P_pos P_neg α_pos α_neg : ι → ℝ) (v_pos v_neg : ι → EuclideanSpace ℝ (Fin 2))
    (v_tilde : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ e ∈ E, (L e * (maireHalfPressurePos (P_pos e) (α_pos e) (v_pos e) v_tilde (n e) -
    maireHalfPressureNeg (P_neg e) (α_neg e) (v_neg e) v_tilde (n e))) • n e

theorem maireBalance_def (E : Finset ι) (L : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (P_pos P_neg α_pos α_neg : ι → ℝ) (v_pos v_neg : ι → EuclideanSpace ℝ (Fin 2))
    (v_tilde : EuclideanSpace ℝ (Fin 2)) :
    maireBalance E L n P_pos P_neg α_pos α_neg v_pos v_neg v_tilde =
      ∑ e ∈ E, (L e * (maireHalfPressurePos (P_pos e) (α_pos e) (v_pos e) v_tilde (n e) -
        maireHalfPressureNeg (P_neg e) (α_neg e) (v_neg e) v_tilde (n e))) • n e := by rfl

private lemma maire_balance_term_eq {L P_pos P_neg α_pos α_neg : ℝ} (hα : α_pos + α_neg ≠ 0)
    (v_pos v_neg v_tilde n_e : EuclideanSpace ℝ (Fin 2)) :
    L * (maireHalfPressurePos P_pos α_pos v_pos v_tilde n_e -
        maireHalfPressureNeg P_neg α_neg v_neg v_tilde n_e) = -(L * (α_pos + α_neg) *
      (inner ℝ v_tilde n_e - maireNormalVel P_pos P_neg α_pos α_neg v_pos v_neg n_e)) := by
  rw [maireHalfPressurePos_def, maireHalfPressureNeg_def, maireNormalVel_def, inner_sub_left,
    inner_sub_left]; field_simp [hα]; ring

/-- Equivalence between `maireBalance = 0` and `v = maireVel` (eqs. 754, 760). -/
theorem maireBalance_iff_maireVel {E : Finset ι} {L : ι → ℝ} {n : ι → EuclideanSpace ℝ (Fin 2)}
    {P_pos P_neg α_pos α_neg : ι → ℝ} (hL : ∀ e ∈ E, 0 < L e)
    (hα_pos : ∀ e ∈ E, 0 < α_pos e) (hα_neg : ∀ e ∈ E, 0 < α_neg e)
    (hnc : ∃ e₁ ∈ E, ∃ e₂ ∈ E, n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0 ≠ 0)
    (v_pos v_neg : ι → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    maireBalance E L n P_pos P_neg α_pos α_neg v_pos v_neg v = 0 ↔
      v = maireVel E L n P_pos P_neg α_pos α_neg v_pos v_neg := by
  have hw : ∀ e ∈ E, 0 < L e * (α_pos e + α_neg e) := fun e he ↦
    mul_pos (hL e he) (add_pos (hα_pos e he) (hα_neg e he))
  have hM := nodalSystemMatrix_posDef E hw hnc
  have hbal_eq : maireBalance E L n P_pos P_neg α_pos α_neg v_pos v_neg v =
      -(∑ e ∈ E, (L e * (α_pos e + α_neg e) * (inner ℝ v (n e) - maireNormalVel
        (P_pos e) (P_neg e) (α_pos e) (α_neg e) (v_pos e) (v_neg e) (n e))) • n e) := by
    rw [maireBalance_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [maire_balance_term_eq (add_pos (hα_pos e he) (hα_neg e he)).ne', neg_smul]
  rw [hbal_eq, neg_eq_zero]; exact nodalBalance_iff_nodalVel hM _ v

/-- Uniqueness of Maire's nodal velocity `maireVel` among solutions to `maireBalance = 0`. -/
theorem maireVel_unique {E : Finset ι} {L : ι → ℝ} {n : ι → EuclideanSpace ℝ (Fin 2)}
    {P_pos P_neg α_pos α_neg : ι → ℝ} (hL : ∀ e ∈ E, 0 < L e)
    (hα_pos : ∀ e ∈ E, 0 < α_pos e) (hα_neg : ∀ e ∈ E, 0 < α_neg e)
    (hnc : ∃ e₁ ∈ E, ∃ e₂ ∈ E, n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0 ≠ 0)
    (v_pos v_neg : ι → EuclideanSpace ℝ (Fin 2)) {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : maireBalance E L n P_pos P_neg α_pos α_neg v_pos v_neg v₁ = 0)
    (h2 : maireBalance E L n P_pos P_neg α_pos α_neg v_pos v_neg v₂ = 0) : v₁ = v₂ :=
  ((maireBalance_iff_maireVel hL hα_pos hα_neg hnc v_pos v_neg v₁).mp h1).trans
    ((maireBalance_iff_maireVel hL hα_pos hα_neg hnc v_pos v_neg v₂).mp h2).symm

/-- Least-squares optimality characterization of `maireVel` (eq. 776). -/
theorem maireVel_lsq_min {E : Finset ι} {L : ι → ℝ} {n : ι → EuclideanSpace ℝ (Fin 2)}
    {P_pos P_neg α_pos α_neg : ι → ℝ} (hL : ∀ e ∈ E, 0 < L e)
    (hα_pos : ∀ e ∈ E, 0 < α_pos e) (hα_neg : ∀ e ∈ E, 0 < α_neg e)
    (hnc : ∃ e₁ ∈ E, ∃ e₂ ∈ E, n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0 ≠ 0)
    (v_pos v_neg : ι → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    let w := fun e ↦ L e * (α_pos e + α_neg e)
    let c := fun e ↦ maireNormalVel (P_pos e) (P_neg e) (α_pos e) (α_neg e)
      (v_pos e) (v_neg e) (n e)
    nodalLSQObj E w n c (maireVel E L n P_pos P_neg α_pos α_neg v_pos v_neg) ≤
        nodalLSQObj E w n c v ∧ (nodalLSQObj E w n c v =
      nodalLSQObj E w n c (maireVel E L n P_pos P_neg α_pos α_neg v_pos v_neg) ↔
        v = maireVel E L n P_pos P_neg α_pos α_neg v_pos v_neg) :=
  nodalLSQObj_strict_min (nodalSystemMatrix_posDef E (fun e he ↦
    mul_pos (hL e he) (add_pos (hα_pos e he) (hα_neg e he))) hnc) _ v

/-- Smooth-field exactness of Maire's solver (line 781): when `P_pos = P_neg` and `v_pos = v_neg
= v₀` on every half-edge, `maireVel = v₀`. -/
theorem maireVel_smooth_eq {E : Finset ι} {L : ι → ℝ} {n : ι → EuclideanSpace ℝ (Fin 2)}
    {P_pos P_neg α_pos α_neg : ι → ℝ} (hL : ∀ e ∈ E, 0 < L e)
    (hα_pos : ∀ e ∈ E, 0 < α_pos e) (hα_neg : ∀ e ∈ E, 0 < α_neg e)
    (hnc : ∃ e₁ ∈ E, ∃ e₂ ∈ E, n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0 ≠ 0)
    {v_pos v_neg : ι → EuclideanSpace ℝ (Fin 2)} {v₀ : EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ e ∈ E, P_pos e = P_neg e) (hv : ∀ e ∈ E, v_pos e = v₀ ∧ v_neg e = v₀) :
    maireVel E L n P_pos P_neg α_pos α_neg v_pos v_neg = v₀ := by
  symm; rw [← maireBalance_iff_maireVel hL hα_pos hα_neg hnc v_pos v_neg v₀, maireBalance_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_; obtain ⟨hv1, hv2⟩ := hv e he
  simp only [maireHalfPressurePos_def, maireHalfPressureNeg_def, hP e he, hv1, hv2, sub_self,
    inner_zero_left, mul_zero, sub_zero, add_zero, zero_smul]

end MaireSpecific

end MaireNodalSolver

/-! ### 2. Augmented 2D Nodal Solver (Sec. 4.4, Eqs. 998–1006, 1198–1437, 1464) -/

section AugmentedNodalSolver

/-- Endpoint point pressure `\tilde{P}^i_r` (eq. 1001). -/
def ansPointPressureLeft (P_r α_r : ℝ) (v_r v_tilde_r n_e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  P_r - α_r * inner ℝ (v_tilde_r - v_r) n_e

theorem ansPointPressureLeft_def (P_r α_r : ℝ) (v_r v_tilde_r n_e : EuclideanSpace ℝ (Fin 2)) :
    ansPointPressureLeft P_r α_r v_r v_tilde_r n_e =
      P_r - α_r * inner ℝ (v_tilde_r - v_r) n_e := by rfl

/-- Split midpoint point pressure `\tilde{P}^i_{r+1/2}` (eq. 1002 / eq. 1204). -/
def ansPointPressureMidSplit (P_m α_m : ℝ)
    (v_m v_tilde_r v_tilde_r1 n_e : EuclideanSpace ℝ (Fin 2)) (δP : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (P_m - α_m * inner ℝ (v_tilde_r - v_m) n_e - δP) +
    (1 / 2 : ℝ) * (P_m - α_m * inner ℝ (v_tilde_r1 - v_m) n_e + δP)

theorem ansPointPressureMidSplit_def (P_m α_m : ℝ)
    (v_m v_tilde_r v_tilde_r1 n_e : EuclideanSpace ℝ (Fin 2)) (δP : ℝ) :
    ansPointPressureMidSplit P_m α_m v_m v_tilde_r v_tilde_r1 n_e δP =
      (1 / 2 : ℝ) * (P_m - α_m * inner ℝ (v_tilde_r - v_m) n_e - δP) +
        (1 / 2 : ℝ) * (P_m - α_m * inner ℝ (v_tilde_r1 - v_m) n_e + δP) := by rfl

/-- Midpoint split `ansPointPressureMidSplit` collapses to eq. (1002) for any `δP`. -/
theorem ansPointPressureMidSplit_eq (P_m α_m : ℝ)
    (v_m v_tilde_r v_tilde_r1 n_e : EuclideanSpace ℝ (Fin 2)) (δP : ℝ) :
    ansPointPressureMidSplit P_m α_m v_m v_tilde_r v_tilde_r1 n_e δP =
      P_m - α_m * inner ℝ ((1 / 2 : ℝ) • v_tilde_r + (1 / 2 : ℝ) • v_tilde_r1 - v_m) n_e := by
  rw [ansPointPressureMidSplit_def, inner_sub_left, inner_sub_left, inner_sub_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring

/-- Corrected right-endpoint point pressure `\tilde{P}^i_{r+1}` using `\tilde{\mathbf{v}}^i_{r+1}`
(repaired eq. 1003). -/
def ansPointPressureRight (P_r1 α_r1 : ℝ)
    (v_r1 v_tilde_r1 n_e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  P_r1 - α_r1 * inner ℝ (v_tilde_r1 - v_r1) n_e

theorem ansPointPressureRight_def (P_r1 α_r1 : ℝ)
    (v_r1 v_tilde_r1 n_e : EuclideanSpace ℝ (Fin 2)) :
    ansPointPressureRight P_r1 α_r1 v_r1 v_tilde_r1 n_e =
      P_r1 - α_r1 * inner ℝ (v_tilde_r1 - v_r1) n_e := by rfl

/-- Velocity curvature correction `w^i_{r+1/2}` (eq. 1248). -/
def ansVelCorrection (v_r v_m v_r1 n_e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 / 3 : ℝ) * inner ℝ (v_m - (1 / 2 : ℝ) • v_r - (1 / 2 : ℝ) • v_r1) n_e

theorem ansVelCorrection_def (v_r v_m v_r1 n_e : EuclideanSpace ℝ (Fin 2)) :
    ansVelCorrection v_r v_m v_r1 n_e =
      (2 / 3 : ℝ) * inner ℝ (v_m - (1 / 2 : ℝ) • v_r - (1 / 2 : ℝ) • v_r1) n_e := by rfl

/-- Symmetric midpoint splitting pressure jump `\delta\tilde{P}^i_{r+1/2} = \frac{1}{2}
\alpha^i_{r+1/2}(\mathbf{v}^i_{r+1} - \mathbf{v}^i_r)\cdot \mathbf{n}^i_{r,r+1}` (repaired
eq. 1226). -/
def ansDeltaP (α_m : ℝ) (v_r v_r1 n_e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * α_m * inner ℝ (v_r1 - v_r) n_e

theorem ansDeltaP_def (α_m : ℝ) (v_r v_r1 n_e : EuclideanSpace ℝ (Fin 2)) :
    ansDeltaP α_m v_r v_r1 n_e = (1 / 2 : ℝ) * α_m * inner ℝ (v_r1 - v_r) n_e := by rfl

/-- Left half-surface pressure `\tilde{P}^i_{r,r+1/2}` (eq. 1236). -/
def ansHalfPressureLeft (P_r P_m α_r α_m : ℝ)
    (v_r v_m v_r1 v_tilde_r n_e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((1 / 3 : ℝ) * P_r + (2 / 3 : ℝ) * P_m + α_m * ansVelCorrection v_r v_m v_r1 n_e) -
    ((1 / 3 : ℝ) * α_r + (2 / 3 : ℝ) * α_m) * inner ℝ (v_tilde_r - v_r) n_e

theorem ansHalfPressureLeft_def (P_r P_m α_r α_m : ℝ)
    (v_r v_m v_r1 v_tilde_r n_e : EuclideanSpace ℝ (Fin 2)) :
    ansHalfPressureLeft P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n_e =
      ((1 / 3 : ℝ) * P_r + (2 / 3 : ℝ) * P_m + α_m * ansVelCorrection v_r v_m v_r1 n_e) -
        ((1 / 3 : ℝ) * α_r + (2 / 3 : ℝ) * α_m) * inner ℝ (v_tilde_r - v_r) n_e := by rfl

/-- Right half-surface pressure `\tilde{P}^i_{r+1/2,r+1}` (symmetric counterpart of eq. 1236).
-/
def ansHalfPressureRight (P_m P_r1 α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r1 n_e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((1 / 3 : ℝ) * P_r1 + (2 / 3 : ℝ) * P_m + α_m * ansVelCorrection v_r v_m v_r1 n_e) -
    ((1 / 3 : ℝ) * α_r1 + (2 / 3 : ℝ) * α_m) * inner ℝ (v_tilde_r1 - v_r1) n_e

theorem ansHalfPressureRight_def (P_m P_r1 α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r1 n_e : EuclideanSpace ℝ (Fin 2)) :
    ansHalfPressureRight P_m P_r1 α_m α_r1 v_r v_m v_r1 v_tilde_r1 n_e =
      ((1 / 3 : ℝ) * P_r1 + (2 / 3 : ℝ) * P_m + α_m * ansVelCorrection v_r v_m v_r1 n_e) -
        ((1 / 3 : ℝ) * α_r1 + (2 / 3 : ℝ) * α_m) * inner ℝ (v_tilde_r1 - v_r1) n_e := by rfl

/-- Symmetry derivation of `ansHalfPressureLeft` and `ansHalfPressureRight` from `ansDeltaP`
(repaired eqs. 1215–1236). -/
theorem ansHalfPressure_eq_raw_of_deltaP (P_r P_m P_r1 α_r α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r v_tilde_r1 n_e : EuclideanSpace ℝ (Fin 2)) :
    let δP := ansDeltaP α_m v_r v_r1 n_e
    ansHalfPressureLeft P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n_e =
        ((1 / 3 : ℝ) * P_r + (2 / 3 : ℝ) * P_m) -
          ((1 / 3 : ℝ) * α_r + (2 / 3 : ℝ) * α_m) * inner ℝ (v_tilde_r - v_r) n_e +
          (2 / 3 : ℝ) * (α_m * inner ℝ (v_m - v_r) n_e - δP) ∧
      ansHalfPressureRight P_m P_r1 α_m α_r1 v_r v_m v_r1 v_tilde_r1 n_e =
        ((1 / 3 : ℝ) * P_r1 + (2 / 3 : ℝ) * P_m) -
          ((1 / 3 : ℝ) * α_r1 + (2 / 3 : ℝ) * α_m) * inner ℝ (v_tilde_r1 - v_r1) n_e +
          (2 / 3 : ℝ) * (α_m * inner ℝ (v_m - v_r1) n_e + δP) ∧
      α_m * inner ℝ (v_m - v_r) n_e - δP = α_m * inner ℝ (v_m - v_r1) n_e + δP := by
  dsimp only
  simp only [ansHalfPressureLeft_def, ansHalfPressureRight_def, ansVelCorrection_def,
    ansDeltaP_def, inner_sub_left, real_inner_smul_left]
  refine ⟨by ring, by ring, by ring⟩

/-- Exact Simpson pressure assignment identity (eq. 1198). -/
theorem ans_simpson_pressure_identity (P_r P_m P_r1 α_r α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r v_tilde_r1 n_e : EuclideanSpace ℝ (Fin 2)) (δP : ℝ) :
    (1 / 6 : ℝ) * ansPointPressureLeft P_r α_r v_r v_tilde_r n_e +
        (2 / 3 : ℝ) * ansPointPressureMidSplit P_m α_m v_m v_tilde_r v_tilde_r1 n_e δP +
        (1 / 6 : ℝ) * ansPointPressureRight P_r1 α_r1 v_r1 v_tilde_r1 n_e =
      (1 / 2 : ℝ) * ansHalfPressureLeft P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n_e +
        (1 / 2 : ℝ) * ansHalfPressureRight P_m P_r1 α_m α_r1 v_r v_m v_r1 v_tilde_r1 n_e := by
  simp only [ansPointPressureLeft_def, ansPointPressureMidSplit_def, ansPointPressureRight_def,
    ansHalfPressureLeft_def, ansHalfPressureRight_def, ansVelCorrection_def, inner_sub_left,
    real_inner_smul_left]
  ring

/-- Counterexample showing that the literal `eq. 1003` typo `\tilde{\mathbf{v}}^i_r` in
`\tilde{P}^i_{r+1}` violates Simpson pressure assignment eq. (1198). -/
theorem ans_line1003_erratum_counterexample :
    let P : ℝ := 1; let α : ℝ := 1
    let v_r : EuclideanSpace ℝ (Fin 2) := 0; let v_m : EuclideanSpace ℝ (Fin 2) := 0
    let v_r1 : EuclideanSpace ℝ (Fin 2) := 0; let v_tilde_r : EuclideanSpace ℝ (Fin 2) := 0
    let v_tilde_r1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let n_e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let lit1003 := P - α * inner ℝ (v_tilde_r - v_r1) n_e
    (1 / 6 : ℝ) * ansPointPressureLeft P α v_r v_tilde_r n_e +
        (2 / 3 : ℝ) * ansPointPressureMidSplit P α v_m v_tilde_r v_tilde_r1 n_e 0 +
        (1 / 6 : ℝ) * lit1003 ≠
      (1 / 2 : ℝ) * ansHalfPressureLeft P P α α v_r v_m v_r1 v_tilde_r n_e +
        (1 / 2 : ℝ) * ansHalfPressureRight P P α α v_r v_m v_r1 v_tilde_r1 n_e := by
  intro P α v_r v_m v_r1 v_tilde_r v_tilde_r1 n_e lit1003
  simp only [lit1003, ansPointPressureLeft_def, ansPointPressureMidSplit_def,
    ansHalfPressureLeft_def, ansHalfPressureRight_def, ansVelCorrection_def, inner_e2,
    PiLp.zero_apply, PiLp.sub_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    P, α, v_r, v_m, v_r1, v_tilde_r, v_tilde_r1, n_e]
  norm_num

/-- Counterexample showing that substituting the literal sign choices in lines 1215 and 1226
of `main.tex` yields `-\alpha^i_{r+1/2} w^i_{r+1/2}` instead of `+\alpha^i_{r+1/2} w^i_{r+1/2}`
in eq. (1236). -/
theorem ans_line1215_line1226_erratum_counterexample :
    let P_r : ℝ := 1; let P_m : ℝ := 1; let α_r : ℝ := 1; let α_m : ℝ := 1
    let v_r : EuclideanSpace ℝ (Fin 2) := 0
    let v_m : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v_r1 : EuclideanSpace ℝ (Fin 2) := 0; let v_tilde_r : EuclideanSpace ℝ (Fin 2) := 0
    let n_e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let δP_lit1226 := (1 / 2 : ℝ) * α_m * inner ℝ (v_r - v_r1) n_e
    let P_left_lit1215 := ((1 / 3 : ℝ) * P_r + (2 / 3 : ℝ) * P_m) -
      ((1 / 3 : ℝ) * α_r + (2 / 3 : ℝ) * α_m) * inner ℝ (v_tilde_r - v_r) n_e -
      (2 / 3 : ℝ) * (α_m * inner ℝ (v_m - v_r) n_e + δP_lit1226)
    P_left_lit1215 =
        ((1 / 3 : ℝ) * P_r + (2 / 3 : ℝ) * P_m - α_m * ansVelCorrection v_r v_m v_r1 n_e) -
          ((1 / 3 : ℝ) * α_r + (2 / 3 : ℝ) * α_m) * inner ℝ (v_tilde_r - v_r) n_e ∧
      P_left_lit1215 ≠ ansHalfPressureLeft P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n_e := by
  intro P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n_e δP_lit1226 P_left_lit1215
  simp only [P_left_lit1215, δP_lit1226, ansHalfPressureLeft_def, ansVelCorrection_def,
    inner_e2, PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, P_r, P_m, α_r, α_m, v_r, v_m, v_r1, v_tilde_r, n_e]
  norm_num

section AugmentedSpecific
variable {ι : Type*}

/-- Simpson-weighted `+`-side effective pressure `P_{e+}` (line 1405). -/
def ansEffPressure (P_r P_m α_m : ℝ) (v_r v_m v_r1 n_e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 3 : ℝ) * P_r + (2 / 3 : ℝ) * P_m + α_m * ansVelCorrection v_r v_m v_r1 n_e

theorem ansEffPressure_def (P_r P_m α_m : ℝ) (v_r v_m v_r1 n_e : EuclideanSpace ℝ (Fin 2)) :
    ansEffPressure P_r P_m α_m v_r v_m v_r1 n_e =
      (1 / 3 : ℝ) * P_r + (2 / 3 : ℝ) * P_m + α_m * ansVelCorrection v_r v_m v_r1 n_e := by rfl

/-- Simpson-weighted effective acoustic impedance `\alpha_{e+}` (line 1407). -/
def ansEffImpedance (α_r α_m : ℝ) : ℝ := (1 / 3 : ℝ) * α_r + (2 / 3 : ℝ) * α_m

theorem ansEffImpedance_def (α_r α_m : ℝ) :
    ansEffImpedance α_r α_m = (1 / 3 : ℝ) * α_r + (2 / 3 : ℝ) * α_m := by rfl

/-- Augmented nodal solver half-surface normal velocity `\tilde{\mathcal{V}}_e` (eq. 1421). -/
def ansNormalVel (P_ep P_em α_ep α_em : ℝ) (v_r_pos v_k_neg n_e : EuclideanSpace ℝ (Fin 2)) :
    ℝ := (α_ep * inner ℝ v_r_pos n_e + α_em * inner ℝ v_k_neg n_e + P_ep - P_em) /
      (α_ep + α_em)

theorem ansNormalVel_def (P_ep P_em α_ep α_em : ℝ)
    (v_r_pos v_k_neg n_e : EuclideanSpace ℝ (Fin 2)) : ansNormalVel P_ep P_em α_ep α_em v_r_pos
      v_k_neg n_e = (α_ep * inner ℝ v_r_pos n_e + α_em * inner ℝ v_k_neg n_e + P_ep - P_em) /
      (α_ep + α_em) := by rfl

/-- Augmented nodal velocity `\tilde{\mathbf{v}}^i_r` (eq. 1415). -/
def ansVel (E : Finset ι) (L : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg : ι → ℝ)
    (v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg : ι → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := nodalVel E (fun e ↦ L e *
  (ansEffImpedance (α_r_pos e) (α_m_pos e) + ansEffImpedance (α_k_neg e) (α_m_neg e))) n
  fun e ↦ ansNormalVel (ansEffPressure (P_r_pos e) (P_m_pos e) (α_m_pos e) (v_r_pos e)
    (v_m_pos e) (v_r1_pos e) (n e)) (ansEffPressure (P_k_neg e) (P_m_neg e) (α_m_neg e)
    (v_k_neg e) (v_m_neg e) (v_k1_neg e) (-n e)) (ansEffImpedance (α_r_pos e) (α_m_pos e))
    (ansEffImpedance (α_k_neg e) (α_m_neg e)) (v_r_pos e) (v_k_neg e) (n e)

theorem ansVel_def (E : Finset ι) (L : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg : ι → ℝ)
    (v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg : ι → EuclideanSpace ℝ (Fin 2)) :
    ansVel E L n P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg v_r_pos
      v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg = nodalVel E (fun e ↦ L e *
        (ansEffImpedance (α_r_pos e) (α_m_pos e) + ansEffImpedance (α_k_neg e) (α_m_neg e))) n
      fun e ↦ ansNormalVel (ansEffPressure (P_r_pos e) (P_m_pos e) (α_m_pos e) (v_r_pos e)
        (v_m_pos e) (v_r1_pos e) (n e)) (ansEffPressure (P_k_neg e) (P_m_neg e) (α_m_neg e)
        (v_k_neg e) (v_m_neg e) (v_k1_neg e) (-n e)) (ansEffImpedance (α_r_pos e) (α_m_pos e))
        (ansEffImpedance (α_k_neg e) (α_m_neg e)) (v_r_pos e) (v_k_neg e) (n e) := by rfl

/-- Augmented nodal balance residual `∑ e ∈ E, L_e (\tilde{P}_{e+} - \tilde{P}_{e-}) n_e`
(eq. 1257). -/
def ansBalance (E : Finset ι) (L : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg : ι → ℝ)
    (v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg : ι → EuclideanSpace ℝ (Fin 2))
    (v_tilde : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ e ∈ E, (L e * (ansHalfPressureLeft (P_r_pos e) (P_m_pos e) (α_r_pos e) (α_m_pos e)
    (v_r_pos e) (v_m_pos e) (v_r1_pos e) v_tilde (n e) - ansHalfPressureLeft (P_k_neg e)
    (P_m_neg e) (α_k_neg e) (α_m_neg e) (v_k_neg e) (v_m_neg e) (v_k1_neg e) v_tilde (-n e))) •
    n e

theorem ansBalance_def (E : Finset ι) (L : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg : ι → ℝ)
    (v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg : ι → EuclideanSpace ℝ (Fin 2))
    (v_tilde : EuclideanSpace ℝ (Fin 2)) :
    ansBalance E L n P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg v_r_pos
        v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg v_tilde =
      ∑ e ∈ E, (L e * (ansHalfPressureLeft (P_r_pos e) (P_m_pos e) (α_r_pos e) (α_m_pos e)
        (v_r_pos e) (v_m_pos e) (v_r1_pos e) v_tilde (n e) - ansHalfPressureLeft (P_k_neg e)
        (P_m_neg e) (α_k_neg e) (α_m_neg e) (v_k_neg e) (v_m_neg e) (v_k1_neg e) v_tilde
        (-n e))) • n e := by rfl

private lemma ans_balance_term_eq (L P_ep P_em α_ep α_em : ℝ) (hα : α_ep + α_em ≠ 0)
    (v_r_pos v_k_neg v_tilde n_e : EuclideanSpace ℝ (Fin 2)) :
    L * ((P_ep - α_ep * inner ℝ (v_tilde - v_r_pos) n_e) -
        (P_em - α_em * inner ℝ (v_tilde - v_k_neg) (-n_e))) =
      -(L * (α_ep + α_em) * (inner ℝ v_tilde n_e -
        ansNormalVel P_ep P_em α_ep α_em v_r_pos v_k_neg n_e)) := by
  rw [ansNormalVel_def, inner_neg_right, inner_sub_left, inner_sub_left]; field_simp [hα]; ring

/-- Equivalence between `ansBalance = 0` and `v = ansVel` (eqs. 1257, 1415). -/
theorem ansBalance_iff_ansVel {E : Finset ι} {L : ι → ℝ} {n : ι → EuclideanSpace ℝ (Fin 2)}
    {P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg : ι → ℝ}
    (hL : ∀ e ∈ E, 0 < L e) (hα_r : ∀ e ∈ E, 0 < α_r_pos e) (hα_mp : ∀ e ∈ E, 0 < α_m_pos e)
    (hα_k : ∀ e ∈ E, 0 < α_k_neg e) (hα_mn : ∀ e ∈ E, 0 < α_m_neg e)
    (hnc : ∃ e₁ ∈ E, ∃ e₂ ∈ E, n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0 ≠ 0)
    (v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg : ι → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    ansBalance E L n P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg
        v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg v = 0 ↔
      v = ansVel E L n P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg
        v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg := by
  have hαp : ∀ e ∈ E, 0 < ansEffImpedance (α_r_pos e) (α_m_pos e) := fun e he ↦ by
    rw [ansEffImpedance_def]; linarith [hα_r e he, hα_mp e he]
  have hαn : ∀ e ∈ E, 0 < ansEffImpedance (α_k_neg e) (α_m_neg e) := fun e he ↦ by
    rw [ansEffImpedance_def]; linarith [hα_k e he, hα_mn e he]
  have hw : ∀ e ∈ E, 0 < L e * (ansEffImpedance (α_r_pos e) (α_m_pos e) +
      ansEffImpedance (α_k_neg e) (α_m_neg e)) := fun e he ↦
    mul_pos (hL e he) (add_pos (hαp e he) (hαn e he))
  have hM := nodalSystemMatrix_posDef E hw hnc
  let Pep := fun e ↦ ansEffPressure (P_r_pos e) (P_m_pos e) (α_m_pos e)
    (v_r_pos e) (v_m_pos e) (v_r1_pos e) (n e)
  let Pem := fun e ↦ ansEffPressure (P_k_neg e) (P_m_neg e) (α_m_neg e)
    (v_k_neg e) (v_m_neg e) (v_k1_neg e) (-n e)
  let αep := fun e ↦ ansEffImpedance (α_r_pos e) (α_m_pos e)
  let αem := fun e ↦ ansEffImpedance (α_k_neg e) (α_m_neg e)
  have hbal_eq : ansBalance E L n P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg
        v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg v =
      -(∑ e ∈ E, (L e * (αep e + αem e) *
        (inner ℝ v (n e) - ansNormalVel (Pep e) (Pem e) (αep e) (αem e)
          (v_r_pos e) (v_k_neg e) (n e))) • n e) := by
    rw [ansBalance_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← neg_smul]
    have hterm := ans_balance_term_eq (L e) (Pep e) (Pem e) (αep e) (αem e)
      (add_pos (hαp e he) (hαn e he)).ne' (v_r_pos e) (v_k_neg e) v (n e)
    change (L e * ((Pep e - αep e * inner ℝ (v - v_r_pos e) (n e)) -
      (Pem e - αem e * inner ℝ (v - v_k_neg e) (-n e)))) • n e = _
    rw [hterm]
  rw [hbal_eq, neg_eq_zero, ansVel_def]; exact nodalBalance_iff_nodalVel hM _ v

/-- Uniqueness of the augmented nodal velocity `ansVel`. -/
theorem ansVel_unique {E : Finset ι} {L : ι → ℝ} {n : ι → EuclideanSpace ℝ (Fin 2)}
    {P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg : ι → ℝ}
    (hL : ∀ e ∈ E, 0 < L e) (hα_r : ∀ e ∈ E, 0 < α_r_pos e) (hα_mp : ∀ e ∈ E, 0 < α_m_pos e)
    (hα_k : ∀ e ∈ E, 0 < α_k_neg e) (hα_mn : ∀ e ∈ E, 0 < α_m_neg e)
    (hnc : ∃ e₁ ∈ E, ∃ e₂ ∈ E, n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0 ≠ 0)
    (v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg : ι → EuclideanSpace ℝ (Fin 2))
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : ansBalance E L n P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg
      v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg v₁ = 0)
    (h2 : ansBalance E L n P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg
      v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg v₂ = 0) : v₁ = v₂ :=
  ((ansBalance_iff_ansVel hL hα_r hα_mp hα_k hα_mn hnc _ _ _ _ _ _ v₁).mp h1).trans
    ((ansBalance_iff_ansVel hL hα_r hα_mp hα_k hα_mn hnc _ _ _ _ _ _ v₂).mp h2).symm

/-- Least-squares optimality characterization of `ansVel` (eq. 1437). -/
theorem ansVel_lsq_min {E : Finset ι} {L : ι → ℝ} {n : ι → EuclideanSpace ℝ (Fin 2)}
    {P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg : ι → ℝ}
    (hL : ∀ e ∈ E, 0 < L e) (hα_r : ∀ e ∈ E, 0 < α_r_pos e) (hα_mp : ∀ e ∈ E, 0 < α_m_pos e)
    (hα_k : ∀ e ∈ E, 0 < α_k_neg e) (hα_mn : ∀ e ∈ E, 0 < α_m_neg e)
    (hnc : ∃ e₁ ∈ E, ∃ e₂ ∈ E, n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0 ≠ 0)
    (v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg : ι → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    let w := fun e ↦ L e * (ansEffImpedance (α_r_pos e) (α_m_pos e) +
      ansEffImpedance (α_k_neg e) (α_m_neg e))
    let c := fun e ↦ ansNormalVel
      (ansEffPressure (P_r_pos e) (P_m_pos e) (α_m_pos e) (v_r_pos e) (v_m_pos e) (v_r1_pos e)
        (n e))
      (ansEffPressure (P_k_neg e) (P_m_neg e) (α_m_neg e) (v_k_neg e) (v_m_neg e) (v_k1_neg e)
        (-n e))
      (ansEffImpedance (α_r_pos e) (α_m_pos e)) (ansEffImpedance (α_k_neg e) (α_m_neg e))
      (v_r_pos e) (v_k_neg e) (n e)
    let vStar := ansVel E L n P_r_pos P_m_pos P_k_neg P_m_neg α_r_pos α_m_pos α_k_neg α_m_neg
      v_r_pos v_m_pos v_r1_pos v_k_neg v_m_neg v_k1_neg
    nodalLSQObj E w n c vStar ≤ nodalLSQObj E w n c v ∧
      (nodalLSQObj E w n c v = nodalLSQObj E w n c vStar ↔ v = vStar) := by
  have hw : ∀ e ∈ E, 0 < L e * (ansEffImpedance (α_r_pos e) (α_m_pos e) +
      ansEffImpedance (α_k_neg e) (α_m_neg e)) := fun e he ↦ by
    refine mul_pos (hL e he) (add_pos ?_ ?_)
    · rw [ansEffImpedance_def]; linarith [hα_r e he, hα_mp e he]
    · rw [ansEffImpedance_def]; linarith [hα_k e he, hα_mn e he]
  exact nodalLSQObj_strict_min (nodalSystemMatrix_posDef E hw hnc) _ v

end AugmentedSpecific

/-- Non-degenerate smooth-field non-degeneracy witness (line 1464): on a 4-edge star around the
origin with `v(x, y) = (x² + y², 0)` (`v_0 = 0`), `α ≡ 1`, `P ≡ 1`, and `L ≡ 1 / 2`, the augmented
nodal solver gives `ansVel = (-1 / 6, 0) ≠ 0`. -/
theorem ansVel_smooth_ne_witness :
    let E : Finset (Fin 4) := Finset.univ; let L : Fin 4 → ℝ := fun _ ↦ 1 / 2
    let n : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, -1],
      WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, 0]]
    let v_field : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2, 0]
    let endpt : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1]]
    let midpt : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun e ↦ (1 / 2 : ℝ) • endpt e
    let vStar := ansVel E L n (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ v_field 0) (fun e ↦ v_field (midpt e)) (fun e ↦ v_field (endpt e))
      (fun _ ↦ v_field 0) (fun e ↦ v_field (midpt e)) (fun e ↦ v_field (endpt e))
    vStar = WithLp.toLp 2 ![-1 / 6, 0] ∧ vStar ≠ v_field 0 := by
  intro E L n v_field endpt midpt vStar
  have hnc : ∃ e₁ ∈ E, ∃ e₂ ∈ E, n e₁ 0 * n e₂ 1 - n e₁ 1 * n e₂ 0 ≠ 0 :=
    ⟨1, Finset.mem_univ 1, 2, Finset.mem_univ 2, by simp [n]⟩
  have hbal : ansBalance E L n (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ v_field 0) (fun e ↦ v_field (midpt e)) (fun e ↦ v_field (endpt e))
      (fun _ ↦ v_field 0) (fun e ↦ v_field (midpt e)) (fun e ↦ v_field (endpt e))
      (WithLp.toLp 2 ![-1 / 6, 0]) = 0 := by
    rw [ansBalance_def]; ext i; rw [sum_e2_apply, Fin.sum_univ_four]
    fin_cases i
    · simp [ansHalfPressureLeft_def, ansVelCorrection_def, inner_e2, v_field, endpt, midpt, L, n]
      norm_num
    · simp [ansHalfPressureLeft_def, ansVelCorrection_def, inner_e2, v_field, endpt, midpt, L, n]
  have hv_eq := (ansBalance_iff_ansVel (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    hnc _ _ _ _ _ _ _).mp hbal
  refine ⟨hv_eq.symm, fun hne ↦ ?_⟩
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (hv_eq.trans hne)
  simp [v_field] at h0

end AugmentedNodalSolver

end LagrangianMCV

end Papers.arxiv_2605_04660

end
