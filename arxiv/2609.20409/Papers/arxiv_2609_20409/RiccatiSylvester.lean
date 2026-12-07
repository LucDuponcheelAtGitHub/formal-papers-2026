module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry, and
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.MetricSpace.Contracting

import Papers.arxiv_2609_20409.LyapunovContraction
import PaperLib.Analysis.ODE.RouthHurwitz
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Algebraic Riccati and Sylvester Equations and Block Diagonalization

This module formalizes the singular-perturbation Riccati and Sylvester equations, uniform
existence and ball-containment bounds, and two-stage block-triangular / block-diagonal similarity
transformations from Appendix D (Proof of Theorem 3, `proof_thm_bias.tex`) and Appendix E
(Supporting Lemmas, `lemmas.tex`) of Djamel Rassem Lamouri, Dorian Baudry, and Nicolas Gast,
*"The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant Step-Sizes"*
(`arXiv:2609.20409v1`):

- **Lemma 3**:
  `Papers.arxiv_2609_20409.uniform_bound_riccati`, establishing existence, uniqueness in the
  closed ball `B(U_0, R_U)`, and norm bound `‖U‖ ≤ R_U + ‖U_0‖` for the nonsymmetric algebraic
  Riccati equation `ε U J_{yx} U + J_{xx} U - ε U J_{yy} = J_{xy}` when
  `0 ≤ ε < min {ε_0^*, ε_1^*}`.
- **Lemma 4**:
  `Papers.arxiv_2609_20409.uniform_bound_sylvester`, establishing existence, uniqueness in the
  closed ball `B(0, ε R_X)` with `R_X = 2 ‖J_{yx}‖ ‖J_{xx}^{-1}‖`, and norm bound `‖X‖ ≤ ε R_X`
  for the coupled Sylvester equation `X (J_{xx} + ε U J_{yx}) - ε (J_{yy} - J_{yx} U) X = -ε J_{yx}`
  when `0 ≤ ε < min {ε_2^*, ε_3^*}` (using the sharp threshold `ε_2^* = (2 A)^{-1}`).
- **Hurwitz invertibility and two-stage similarity transformations `T`, `S`**:
  `Papers.arxiv_2609_20409.isUnit_of_neg_isHurwitzStable`,
  `Papers.arxiv_2609_20409.riccatiTransformMatrix`,
  `Papers.arxiv_2609_20409.sylvesterTransformMatrix`,
  `Papers.arxiv_2609_20409.riccati_triangularization` (`T H T⁻¹ = Π`),
  `Papers.arxiv_2609_20409.sylvester_diagonalization` (`S Π S⁻¹ = Λ`),
  `Papers.arxiv_2609_20409.sylvester_conjugation_linearizedBias` (`(S T) H (T⁻¹ S⁻¹) = Λ`), and
  explicit operator-norm bounds on `T⁻¹ S⁻¹` and `S T`.

## Source correspondence

- Lemma 3 (`Sections/Appendix_Sections/lemmas.tex:322-336`):
  `riccatiInit`, `riccatiEps0`, `riccatiEps1`, `IsRiccatiSolution`, `uniform_bound_riccati`.
- Lemma 4 (`Sections/Appendix_Sections/lemmas.tex:399-409`):
  `sylvesterRadius`, `sylvesterEps2`, `sylvesterEps3`, `IsSylvesterSolution`,
  `uniform_bound_sylvester`.
- Appendix D (`Sections/Appendix_Sections/proof_thm_bias.tex:132,175,313,425,454,609`):
  `blockVec`, `linearizedBiasMatrix`, `riccatiTransformMatrix`, `sylvesterTransformMatrix`,
  `riccatiTriangularMatrix`, `sylvesterDiagonalMatrix`, `riccati_triangularization`,
  `sylvester_diagonalization`, `sylvester_conjugation_linearizedBias`.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. Nonsymmetric Algebraic Riccati Equation -/

section RiccatiEquation

open scoped Matrix.Norms.L2Operator

variable {ι_x ι_y : Type*}

/-- Leading-order Riccati approximation `U_0 = J_{xx}^{-1} J_{xy}` (`\tilde{U}_0` in Lemma 3). -/
def riccatiInit [Fintype ι_x] [DecidableEq ι_x]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ) : Matrix ι_x ι_y ℝ :=
  J_xx⁻¹ * J_xy

/-- Definitional expansion of `Papers.arxiv_2609_20409.riccatiInit`. -/
theorem riccatiInit_def [Fintype ι_x] [DecidableEq ι_x]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ) :
    riccatiInit J_xx J_xy = J_xx⁻¹ * J_xy := by rfl

/-- Step-size ratio threshold `\varepsilon_0^*` (`lemmas.tex:325`) ensuring the Riccati fixed-point
map leaves `B(U_0, R_U)` invariant. -/
def riccatiEps0 [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (R_U : ℝ) : ℝ :=
  R_U /
    (‖J_xx⁻¹‖ * (R_U + ‖riccatiInit J_xx J_xy‖) *
      (‖J_yy‖ + (R_U + ‖riccatiInit J_xx J_xy‖) * ‖J_yx‖))

/-- Definitional expansion of `Papers.arxiv_2609_20409.riccatiEps0`. -/
theorem riccatiEps0_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (R_U : ℝ) :
    riccatiEps0 J_xx J_xy J_yx J_yy R_U =
      R_U /
        (‖J_xx⁻¹‖ * (R_U + ‖riccatiInit J_xx J_xy‖) *
          (‖J_yy‖ + (R_U + ‖riccatiInit J_xx J_xy‖) * ‖J_yx‖)) := by rfl

/-- Step-size ratio threshold `\varepsilon_1^*` (`lemmas.tex:326`) ensuring the Riccati fixed-point
map is a contraction on `B(U_0, R_U)`. -/
def riccatiEps1 [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (R_U : ℝ) : ℝ :=
  1 / (‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * (R_U + ‖riccatiInit J_xx J_xy‖)))

/-- Definitional expansion of `Papers.arxiv_2609_20409.riccatiEps1`. -/
theorem riccatiEps1_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (R_U : ℝ) :
    riccatiEps1 J_xx J_xy J_yx J_yy R_U =
      1 / (‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * (R_U + ‖riccatiInit J_xx J_xy‖))) := by rfl

/-- For any invertible matrix `A` on a nonempty finite index type, `0 < ‖A⁻¹‖`. -/
theorem l2_opNorm_inv_pos_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : 0 < ‖A⁻¹‖ := by
  by_contra hle
  have h0 : ‖A⁻¹‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg A⁻¹)
  have hmul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have h1 : (1 : ℝ) ≤ 0 := by
    calc (1 : ℝ) ≤ ‖(1 : Matrix ι ι ℝ)‖ := one_le_l2_opNorm_one
      _ = ‖A * A⁻¹‖ := by rw [hmul]
      _ ≤ ‖A‖ * ‖A⁻¹‖ := Matrix.l2_opNorm_mul A A⁻¹
      _ = 0 := by rw [h0, mul_zero]
  linarith

/-- If `-A` is Hurwitz stable, then `A` is a unit in `Matrix ι ι ℝ`. -/
theorem isUnit_of_neg_isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : (-A).IsHurwitzStable) : IsUnit A := by
  simpa using hA.isUnit.neg

/-- If the Schur complement `J_yy - J_yx * J_xx⁻¹ * J_xy` is a unit on a nonempty slow index type,
then `J_yy` and `J_yx` cannot both vanish. -/
theorem ne_zero_or_ne_zero_of_isUnit_schur [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] [Nonempty ι_y]
    {J_xx : Matrix ι_x ι_x ℝ} {J_xy : Matrix ι_x ι_y ℝ} {J_yx : Matrix ι_y ι_x ℝ}
    {J_yy : Matrix ι_y ι_y ℝ} (hDelta : IsUnit (J_yy - J_yx * J_xx⁻¹ * J_xy)) :
    J_yy ≠ 0 ∨ J_yx ≠ 0 := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hyy, hyx⟩
  have h0 : J_yy - J_yx * J_xx⁻¹ * J_xy = 0 := by
    rw [hyy, hyx, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  rw [h0] at hDelta
  exact hDelta.ne_zero rfl

/-- Strict positivity of `riccatiEps0` when `J_xx` is invertible, `0 < R_U`, and
`J_yy ≠ 0 ∨ J_yx ≠ 0`. -/
theorem riccatiEps0_pos [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [Nonempty ι_x] {J_xx : Matrix ι_x ι_x ℝ} (hJxx : IsUnit J_xx)
    (J_xy : Matrix ι_x ι_y ℝ) {J_yx : Matrix ι_y ι_x ℝ} {J_yy : Matrix ι_y ι_y ℝ}
    (hnondeg : J_yy ≠ 0 ∨ J_yx ≠ 0) {R_U : ℝ} (hRU : 0 < R_U) :
    0 < riccatiEps0 J_xx J_xy J_yx J_yy R_U := by
  rw [riccatiEps0_def]
  have hinv_pos : 0 < ‖J_xx⁻¹‖ := l2_opNorm_inv_pos_of_isUnit hJxx
  have hrad_pos : 0 < R_U + ‖riccatiInit J_xx J_xy‖ := by positivity
  have hsum_pos : 0 < ‖J_yy‖ + (R_U + ‖riccatiInit J_xx J_xy‖) * ‖J_yx‖ := by
    rcases hnondeg with hyy | hyx
    · have : 0 < ‖J_yy‖ := norm_pos_iff.mpr hyy
      positivity
    · have : 0 < ‖J_yx‖ := norm_pos_iff.mpr hyx
      positivity
  positivity

/-- Strict positivity of `riccatiEps1` when `J_xx` is invertible, `0 < R_U`, and
`J_yy ≠ 0 ∨ J_yx ≠ 0`. -/
theorem riccatiEps1_pos [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [Nonempty ι_x] {J_xx : Matrix ι_x ι_x ℝ} (hJxx : IsUnit J_xx)
    (J_xy : Matrix ι_x ι_y ℝ) {J_yx : Matrix ι_y ι_x ℝ} {J_yy : Matrix ι_y ι_y ℝ}
    (hnondeg : J_yy ≠ 0 ∨ J_yx ≠ 0) {R_U : ℝ} (hRU : 0 < R_U) :
    0 < riccatiEps1 J_xx J_xy J_yx J_yy R_U := by
  rw [riccatiEps1_def]
  have hinv_pos : 0 < ‖J_xx⁻¹‖ := l2_opNorm_inv_pos_of_isUnit hJxx
  have hrad_pos : 0 < R_U + ‖riccatiInit J_xx J_xy‖ := by positivity
  have hsum_pos : 0 < ‖J_yy‖ + 2 * ‖J_yx‖ * (R_U + ‖riccatiInit J_xx J_xy‖) := by
    rcases hnondeg with hyy | hyx
    · have : 0 < ‖J_yy‖ := norm_pos_iff.mpr hyy
      positivity
    · have : 0 < ‖J_yx‖ := norm_pos_iff.mpr hyx
      positivity
  positivity

/-- Nonsymmetric algebraic Riccati equation
`\varepsilon U J_{yx} U + J_{xx} U - \varepsilon U J_{yy} = J_{xy}`
(`lemmas.tex:334` and `proof_thm_bias.tex:228`). -/
@[expose]
def IsRiccatiSolution [Fintype ι_x] [Fintype ι_y] (ε : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) : Prop :=
  ε • (U * J_yx * U) + J_xx * U - ε • (U * J_yy) = J_xy

/-- Unfolding equivalence for `Papers.arxiv_2609_20409.IsRiccatiSolution`. -/
@[simp, grind =]
theorem isRiccatiSolution_iff [Fintype ι_x] [Fintype ι_y] {ε : ℝ}
    {J_xx : Matrix ι_x ι_x ℝ} {J_xy : Matrix ι_x ι_y ℝ}
    {J_yx : Matrix ι_y ι_x ℝ} {J_yy : Matrix ι_y ι_y ℝ} {U : Matrix ι_x ι_y ℝ} :
    IsRiccatiSolution ε J_xx J_xy J_yx J_yy U ↔
      ε • (U * J_yx * U) + J_xx * U - ε • (U * J_yy) = J_xy :=
  Iff.rfl

/-- Fixed-point operator `T(U) = U_0 + \varepsilon (J_{xx}^{-1} U J_{yy} - J_{xx}^{-1} U J_{yx} U)`
associated with the algebraic Riccati equation (`lemmas.tex:344`). -/
def riccatiMap [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] (ε : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) :
    Matrix ι_x ι_y ℝ :=
  riccatiInit J_xx J_xy + ε • (J_xx⁻¹ * U * J_yy - J_xx⁻¹ * U * J_yx * U)

/-- Definitional expansion of `Papers.arxiv_2609_20409.riccatiMap`. -/
theorem riccatiMap_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] (ε : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) :
    riccatiMap ε J_xx J_xy J_yx J_yy U =
      riccatiInit J_xx J_xy + ε • (J_xx⁻¹ * U * J_yy - J_xx⁻¹ * U * J_yx * U) := by rfl

/-- When `J_xx` is invertible, solutions of the Riccati equation are precisely fixed points of
`riccatiMap`. -/
theorem isRiccatiSolution_iff_isFixedPt [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y]
    {ε : ℝ} {J_xx : Matrix ι_x ι_x ℝ} (hJxx : IsUnit J_xx)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (U : Matrix ι_x ι_y ℝ) :
    IsRiccatiSolution ε J_xx J_xy J_yx J_yy U ↔
      Function.IsFixedPt (riccatiMap ε J_xx J_xy J_yx J_yy) U := by
  have hdet : IsUnit J_xx.det := (Matrix.isUnit_iff_isUnit_det J_xx).mp hJxx
  have hinv_left : J_xx⁻¹ * J_xx = 1 := Matrix.nonsing_inv_mul J_xx hdet
  have hinv_right : J_xx * J_xx⁻¹ = 1 := Matrix.mul_nonsing_inv J_xx hdet
  rw [isRiccatiSolution_iff, Function.IsFixedPt, riccatiMap_def, riccatiInit_def]
  constructor
  · intro hsol
    have hmul := congrArg (fun M ↦ J_xx⁻¹ * M) hsol
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc J_xx⁻¹ J_xx U, hinv_left, Matrix.one_mul] at hmul
    have hassoc1 : J_xx⁻¹ * (U * J_yx * U) = J_xx⁻¹ * U * J_yx * U := by
      simp only [Matrix.mul_assoc]
    have hassoc2 : J_xx⁻¹ * (U * J_yy) = J_xx⁻¹ * U * J_yy := by
      simp only [Matrix.mul_assoc]
    rw [hassoc1, hassoc2] at hmul
    rw [← hmul, smul_sub]
    abel
  · intro hfp
    have hmul := congrArg (fun M ↦ J_xx * M) hfp
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, hinv_right,
      Matrix.one_mul] at hmul
    have hassoc1 : J_xx * (J_xx⁻¹ * U * J_yy) = U * J_yy := by
      calc J_xx * (J_xx⁻¹ * U * J_yy) = (J_xx * J_xx⁻¹) * U * J_yy := by
            simp only [Matrix.mul_assoc]
        _ = U * J_yy := by rw [hinv_right, Matrix.one_mul]
    have hassoc2 : J_xx * (J_xx⁻¹ * U * J_yx * U) = U * J_yx * U := by
      calc J_xx * (J_xx⁻¹ * U * J_yx * U) = (J_xx * J_xx⁻¹) * U * J_yx * U := by
            simp only [Matrix.mul_assoc]
        _ = U * J_yx * U := by rw [hinv_right, Matrix.one_mul]
    rw [hassoc1, hassoc2] at hmul
    rw [← hmul, smul_sub]
    abel

/-- Any matrix `U` in `Metric.closedBall (riccatiInit J_xx J_xy) R_U` satisfies
`‖U‖ ≤ R_U + ‖riccatiInit J_xx J_xy‖`. -/
theorem l2_opNorm_le_of_mem_riccatiBall [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] {J_xx : Matrix ι_x ι_x ℝ} {J_xy : Matrix ι_x ι_y ℝ}
    {R_U : ℝ} {U : Matrix ι_x ι_y ℝ}
    (hU : U ∈ Metric.closedBall (riccatiInit J_xx J_xy) R_U) :
    ‖U‖ ≤ R_U + ‖riccatiInit J_xx J_xy‖ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hU
  calc ‖U‖ = ‖(U - riccatiInit J_xx J_xy) + riccatiInit J_xx J_xy‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖U - riccatiInit J_xx J_xy‖ + ‖riccatiInit J_xx J_xy‖ := norm_add_le _ _
    _ ≤ R_U + ‖riccatiInit J_xx J_xy‖ := add_le_add_left hU _

/-- Forward invariance of `Metric.closedBall (riccatiInit J_xx J_xy) R_U` under `riccatiMap`
when `0 ≤ ε ≤ riccatiEps0`. -/
theorem riccatiMap_mapsTo_closedBall [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] {ε : ℝ} (hε_nonneg : 0 ≤ ε)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) {R_U : ℝ} (hRU : 0 ≤ R_U)
    (hε_le : ε ≤ riccatiEps0 J_xx J_xy J_yx J_yy R_U) :
    Set.MapsTo (riccatiMap ε J_xx J_xy J_yx J_yy)
      (Metric.closedBall (riccatiInit J_xx J_xy) R_U)
      (Metric.closedBall (riccatiInit J_xx J_xy) R_U) := by
  intro M hM
  rw [Metric.mem_closedBall, dist_eq_norm, riccatiMap_def,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_nonneg]
  have hM_norm : ‖M‖ ≤ R_U + ‖riccatiInit J_xx J_xy‖ := l2_opNorm_le_of_mem_riccatiBall hM
  set B := R_U + ‖riccatiInit J_xx J_xy‖
  have hB_nonneg : 0 ≤ B := by positivity
  have hdiff_bound :
      ‖J_xx⁻¹ * M * J_yy - J_xx⁻¹ * M * J_yx * M‖ ≤
        ‖J_xx⁻¹‖ * B * (‖J_yy‖ + B * ‖J_yx‖) := by
    have h1 : ‖J_xx⁻¹ * M * J_yy‖ ≤ ‖J_xx⁻¹‖ * B * ‖J_yy‖ := by
      calc ‖J_xx⁻¹ * M * J_yy‖
          ≤ ‖J_xx⁻¹ * M‖ * ‖J_yy‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖J_xx⁻¹‖ * ‖M‖) * ‖J_yy‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (‖J_xx⁻¹‖ * B) * ‖J_yy‖ := by gcongr
    have h2 : ‖J_xx⁻¹ * M * J_yx * M‖ ≤ ‖J_xx⁻¹‖ * B * (B * ‖J_yx‖) := by
      calc ‖J_xx⁻¹ * M * J_yx * M‖
          ≤ ‖J_xx⁻¹ * M * J_yx‖ * ‖M‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖J_xx⁻¹ * M‖ * ‖J_yx‖) * ‖M‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ((‖J_xx⁻¹‖ * ‖M‖) * ‖J_yx‖) * ‖M‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
              (norm_nonneg _)
        _ ≤ ((‖J_xx⁻¹‖ * B) * ‖J_yx‖) * B := by gcongr
        _ = ‖J_xx⁻¹‖ * B * (B * ‖J_yx‖) := by ring
    calc ‖J_xx⁻¹ * M * J_yy - J_xx⁻¹ * M * J_yx * M‖
        ≤ ‖J_xx⁻¹ * M * J_yy‖ + ‖J_xx⁻¹ * M * J_yx * M‖ := norm_sub_le _ _
      _ ≤ ‖J_xx⁻¹‖ * B * ‖J_yy‖ + ‖J_xx⁻¹‖ * B * (B * ‖J_yx‖) := add_le_add h1 h2
      _ = ‖J_xx⁻¹‖ * B * (‖J_yy‖ + B * ‖J_yx‖) := by ring
  set D₀ := ‖J_xx⁻¹‖ * B * (‖J_yy‖ + B * ‖J_yx‖)
  have hD₀_nonneg : 0 ≤ D₀ := by positivity
  by_cases hD₀ : D₀ = 0
  · calc ε * ‖J_xx⁻¹ * M * J_yy - J_xx⁻¹ * M * J_yx * M‖
        ≤ ε * D₀ := mul_le_mul_of_nonneg_left hdiff_bound hε_nonneg
      _ = 0 := by rw [hD₀, mul_zero]
      _ ≤ R_U := hRU
  · have hD₀_pos : 0 < D₀ := lt_of_le_of_ne hD₀_nonneg (Ne.symm hD₀)
    have hε' : ε ≤ R_U / D₀ := hε_le
    calc ε * ‖J_xx⁻¹ * M * J_yy - J_xx⁻¹ * M * J_yx * M‖
        ≤ ε * D₀ := mul_le_mul_of_nonneg_left hdiff_bound hε_nonneg
      _ ≤ (R_U / D₀) * D₀ := mul_le_mul_of_nonneg_right hε' hD₀_nonneg
      _ = R_U := div_mul_cancel₀ R_U hD₀_pos.ne'

/-- Contraction property of `riccatiMap` on `Metric.closedBall (riccatiInit J_xx J_xy) R_U`
when `0 ≤ ε < riccatiEps1`. -/
theorem riccatiMap_contractingWith [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] {ε : ℝ} (hε_nonneg : 0 ≤ ε)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) {R_U : ℝ} (hRU : 0 ≤ R_U)
    (hε_lt : ε < riccatiEps1 J_xx J_xy J_yx J_yy R_U)
    (hsf : Set.MapsTo (riccatiMap ε J_xx J_xy J_yx J_yy)
      (Metric.closedBall (riccatiInit J_xx J_xy) R_U)
      (Metric.closedBall (riccatiInit J_xx J_xy) R_U)) :
    let B := R_U + ‖riccatiInit J_xx J_xy‖
    let r := ε * (‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * B))
    ∃ hr : 0 ≤ r,
      ContractingWith ⟨r, hr⟩
        (hsf.restrict (riccatiMap ε J_xx J_xy J_yx J_yy)
          (Metric.closedBall (riccatiInit J_xx J_xy) R_U)
          (Metric.closedBall (riccatiInit J_xx J_xy) R_U)) := by
  intro B r
  have hB_nonneg : 0 ≤ B := by positivity
  set D₁ := ‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * B)
  have hD₁_nonneg : 0 ≤ D₁ := by positivity
  have hr_nonneg : 0 ≤ r := mul_nonneg hε_nonneg hD₁_nonneg
  have hr_lt_one : r < 1 := by
    by_cases hD₁ : D₁ = 0
    · change ε * D₁ < 1; rw [hD₁, mul_zero]; exact zero_lt_one
    · have hD₁_pos : 0 < D₁ := lt_of_le_of_ne hD₁_nonneg (Ne.symm hD₁)
      have hε' : ε < 1 / D₁ := hε_lt
      calc r = ε * D₁ := rfl
        _ < (1 / D₁) * D₁ := mul_lt_mul_of_pos_right hε' hD₁_pos
        _ = 1 := div_mul_cancel₀ 1 hD₁_pos.ne'
  refine ⟨hr_nonneg, Subtype.mk_lt_mk.mpr hr_lt_one, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, Set.MapsTo.val_restrict_apply,
    Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  change ‖riccatiMap ε J_xx J_xy J_yx J_yy a.1 - riccatiMap ε J_xx J_xy J_yx J_yy b.1‖ ≤
    r * ‖a.1 - b.1‖
  have ha_norm : ‖a.1‖ ≤ B := l2_opNorm_le_of_mem_riccatiBall a.2
  have hb_norm : ‖b.1‖ ≤ B := l2_opNorm_le_of_mem_riccatiBall b.2
  have hdiff_eq :
      riccatiMap ε J_xx J_xy J_yx J_yy a.1 - riccatiMap ε J_xx J_xy J_yx J_yy b.1 =
        ε • (J_xx⁻¹ * ((a.1 - b.1) * J_yy -
          (a.1 * J_yx * (a.1 - b.1) + (a.1 - b.1) * J_yx * b.1))) := by
    simp only [riccatiMap_def]
    have hsub :
        (riccatiInit J_xx J_xy + ε • (J_xx⁻¹ * a.1 * J_yy - J_xx⁻¹ * a.1 * J_yx * a.1)) -
          (riccatiInit J_xx J_xy + ε • (J_xx⁻¹ * b.1 * J_yy - J_xx⁻¹ * b.1 * J_yx * b.1)) =
        ε • ((J_xx⁻¹ * a.1 * J_yy - J_xx⁻¹ * b.1 * J_yy) -
          (J_xx⁻¹ * a.1 * J_yx * a.1 - J_xx⁻¹ * b.1 * J_yx * b.1)) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
      congr 1
      abel
    rw [hsub]
    congr 1
    have hlin : J_xx⁻¹ * a.1 * J_yy - J_xx⁻¹ * b.1 * J_yy = J_xx⁻¹ * ((a.1 - b.1) * J_yy) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have hquad :
        J_xx⁻¹ * a.1 * J_yx * a.1 - J_xx⁻¹ * b.1 * J_yx * b.1 =
          J_xx⁻¹ * (a.1 * J_yx * (a.1 - b.1) + (a.1 - b.1) * J_yx * b.1) := by
      calc J_xx⁻¹ * a.1 * J_yx * a.1 - J_xx⁻¹ * b.1 * J_yx * b.1
          = J_xx⁻¹ * (a.1 * J_yx * a.1 - b.1 * J_yx * b.1) := by
            simp only [Matrix.mul_sub, Matrix.mul_assoc]
        _ = J_xx⁻¹ * (a.1 * J_yx * (a.1 - b.1) + (a.1 - b.1) * J_yx * b.1) := by
            congr 1
            simp only [Matrix.mul_sub, Matrix.sub_mul]
            abel
    rw [hlin, hquad, ← Matrix.mul_sub]
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hε_nonneg]
  dsimp only [r]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hε_nonneg
  calc ‖J_xx⁻¹ * ((a.1 - b.1) * J_yy -
          (a.1 * J_yx * (a.1 - b.1) + (a.1 - b.1) * J_yx * b.1))‖
      ≤ ‖J_xx⁻¹‖ * ‖(a.1 - b.1) * J_yy -
          (a.1 * J_yx * (a.1 - b.1) + (a.1 - b.1) * J_yx * b.1)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖J_xx⁻¹‖ * (‖(a.1 - b.1) * J_yy‖ +
          ‖a.1 * J_yx * (a.1 - b.1) + (a.1 - b.1) * J_yx * b.1‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖J_xx⁻¹‖ * (‖a.1 - b.1‖ * ‖J_yy‖ +
          (‖a.1 * J_yx * (a.1 - b.1)‖ + ‖(a.1 - b.1) * J_yx * b.1‖)) := by
        gcongr
        · exact Matrix.l2_opNorm_mul _ _
        · exact norm_add_le _ _
    _ ≤ ‖J_xx⁻¹‖ * (‖a.1 - b.1‖ * ‖J_yy‖ +
          (‖a.1‖ * ‖J_yx‖ * ‖a.1 - b.1‖ + ‖a.1 - b.1‖ * ‖J_yx‖ * ‖b.1‖)) := by
        have ht1 : ‖a.1 * J_yx * (a.1 - b.1)‖ ≤ ‖a.1‖ * ‖J_yx‖ * ‖a.1 - b.1‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        have ht2 : ‖(a.1 - b.1) * J_yx * b.1‖ ≤ ‖a.1 - b.1‖ * ‖J_yx‖ * ‖b.1‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        gcongr
    _ ≤ ‖J_xx⁻¹‖ * (‖a.1 - b.1‖ * ‖J_yy‖ +
          (B * ‖J_yx‖ * ‖a.1 - b.1‖ + ‖a.1 - b.1‖ * ‖J_yx‖ * B)) := by
        gcongr
    _ = D₁ * ‖a.1 - b.1‖ := by dsimp only [D₁]; ring

/-- **Lemma 3**: if `J_{xx}` is invertible, `0 ≤ R_U`,
and `0 ≤ \varepsilon < \min \{\varepsilon_0^*, \varepsilon_1^*\}`, then there exists a unique
solution `U` in the closed ball `B(U_0, R_U)` (`U_0 = J_{xx}^{-1} J_{xy}`) to the algebraic
Riccati equation `\varepsilon U J_{yx} U + J_{xx} U - \varepsilon U J_{yy} = J_{xy}`. -/
theorem uniform_bound_riccati [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] {J_xx : Matrix ι_x ι_x ℝ} (hJxx : IsUnit J_xx)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    {R_U ε : ℝ} (hRU : 0 ≤ R_U) (hε_nonneg : 0 ≤ ε)
    (hε_lt : ε < min (riccatiEps0 J_xx J_xy J_yx J_yy R_U)
      (riccatiEps1 J_xx J_xy J_yx J_yy R_U)) :
    ∃ U ∈ Metric.closedBall (riccatiInit J_xx J_xy) R_U,
      IsRiccatiSolution ε J_xx J_xy J_yx J_yy U ∧
        ∀ U' ∈ Metric.closedBall (riccatiInit J_xx J_xy) R_U,
          IsRiccatiSolution ε J_xx J_xy J_yx J_yy U' → U' = U := by
  have hε0 : ε ≤ riccatiEps0 J_xx J_xy J_yx J_yy R_U := (lt_min_iff.mp hε_lt).1.le
  have hε1 : ε < riccatiEps1 J_xx J_xy J_yx J_yy R_U := (lt_min_iff.mp hε_lt).2
  have hsf := riccatiMap_mapsTo_closedBall hε_nonneg J_xx J_xy J_yx J_yy hRU hε0
  obtain ⟨hr, hcontract⟩ := riccatiMap_contractingWith hε_nonneg J_xx J_xy J_yx J_yy hRU hε1 hsf
  obtain ⟨U, hU_mem, hU_fp, _, _⟩ :=
    hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
      (Metric.mem_closedBall_self hRU) (edist_ne_top _ _)
  refine ⟨U, hU_mem, (isRiccatiSolution_iff_isFixedPt hJxx J_xy J_yx J_yy U).mpr hU_fp, ?_⟩
  intro U' hU'_mem hU'_sol
  have hU'_fp : Function.IsFixedPt (riccatiMap ε J_xx J_xy J_yx J_yy) U' :=
    (isRiccatiSolution_iff_isFixedPt hJxx J_xy J_yx J_yy U').mp hU'_sol
  have hsub1 : Function.IsFixedPt
      (hsf.restrict (riccatiMap ε J_xx J_xy J_yx J_yy)
        (Metric.closedBall (riccatiInit J_xx J_xy) R_U)
        (Metric.closedBall (riccatiInit J_xx J_xy) R_U)) ⟨U', hU'_mem⟩ :=
    Subtype.ext hU'_fp
  have hsub2 : Function.IsFixedPt
      (hsf.restrict (riccatiMap ε J_xx J_xy J_yx J_yy)
        (Metric.closedBall (riccatiInit J_xx J_xy) R_U)
        (Metric.closedBall (riccatiInit J_xx J_xy) R_U)) ⟨U, hU_mem⟩ :=
    Subtype.ext hU_fp
  exact congrArg Subtype.val (hcontract.fixedPoint_unique' hsub1 hsub2)

end RiccatiEquation

/-! ### 2. Coupled Sylvester Equation -/

section SylvesterEquation

open scoped Matrix.Norms.L2Operator

variable {ι_x ι_y : Type*}

/-- Sylvester ball scaling radius `R_X = 2 ‖J_{yx}‖ ‖J_{xx}^{-1}‖` (`lemmas.tex:400`). -/
def sylvesterRadius [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ) : ℝ :=
  2 * ‖J_yx‖ * ‖J_xx⁻¹‖

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterRadius`. -/
theorem sylvesterRadius_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ) :
    sylvesterRadius J_xx J_yx = 2 * ‖J_yx‖ * ‖J_xx⁻¹‖ := by rfl

/-- Nonnegativity of `Papers.arxiv_2609_20409.sylvesterRadius`. -/
theorem sylvesterRadius_nonneg [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ) :
    0 ≤ sylvesterRadius J_xx J_yx := by
  rw [sylvesterRadius_def]; positivity

/-- Sharp step-size ratio threshold `\varepsilon_2^*` (`lemmas.tex:402`, repaired with the factor
`2` in the denominator) ensuring the Sylvester fixed-point map leaves `B(0, \varepsilon R_X)`
invariant. -/
def sylvesterEps2 [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (R_U : ℝ) : ℝ :=
  1 / (2 * (‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * (R_U + ‖riccatiInit J_xx J_xy‖))))

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterEps2`. -/
theorem sylvesterEps2_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (R_U : ℝ) :
    sylvesterEps2 J_xx J_xy J_yx J_yy R_U =
      1 / (2 * (‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * (R_U + ‖riccatiInit J_xx J_xy‖)))) := by rfl

/-- Un-halved expression
`1 / (‖J_{yy}‖ ‖J_{xx}^{-1}‖ + 2 (R_U + ‖U_0‖) ‖J_{yx}‖ ‖J_{xx}^{-1}‖)` printed in
`lemmas.tex:402` (retained for the Erratum 1 counterexample). -/
def sylvesterEps2Paper [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (R_U : ℝ) : ℝ :=
  1 / (‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * (R_U + ‖riccatiInit J_xx J_xy‖)))

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterEps2Paper`. -/
theorem sylvesterEps2Paper_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (R_U : ℝ) :
    sylvesterEps2Paper J_xx J_xy J_yx J_yy R_U =
      1 / (‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * (R_U + ‖riccatiInit J_xx J_xy‖))) := by rfl

/-- Step-size ratio threshold `\varepsilon_3^*` (`lemmas.tex:403`) ensuring the Sylvester
fixed-point map is a contraction on `B(0, \varepsilon R_X)`. -/
def sylvesterEps3 [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (R_U : ℝ) : ℝ :=
  1 / (‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * (R_U + ‖riccatiInit J_xx J_xy‖)))

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterEps3`. -/
theorem sylvesterEps3_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (R_U : ℝ) :
    sylvesterEps3 J_xx J_xy J_yx J_yy R_U =
      1 / (‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * (R_U + ‖riccatiInit J_xx J_xy‖))) := by rfl

/-- Strict positivity of `sylvesterEps2` when `J_xx` is invertible, `0 < R_U`, and
`J_yy ≠ 0 ∨ J_yx ≠ 0`. -/
theorem sylvesterEps2_pos [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [Nonempty ι_x] {J_xx : Matrix ι_x ι_x ℝ} (hJxx : IsUnit J_xx)
    (J_xy : Matrix ι_x ι_y ℝ) {J_yx : Matrix ι_y ι_x ℝ} {J_yy : Matrix ι_y ι_y ℝ}
    (hnondeg : J_yy ≠ 0 ∨ J_yx ≠ 0) {R_U : ℝ} (hRU : 0 < R_U) :
    0 < sylvesterEps2 J_xx J_xy J_yx J_yy R_U := by
  have h1 : 0 < riccatiEps1 J_xx J_xy J_yx J_yy R_U :=
    riccatiEps1_pos hJxx J_xy hnondeg hRU
  rw [riccatiEps1_def, one_div, inv_pos] at h1
  rw [sylvesterEps2_def, one_div, inv_pos]
  linarith

/-- Strict positivity of `sylvesterEps3` when `J_xx` is invertible, `0 < R_U`, and
`J_yy ≠ 0 ∨ J_yx ≠ 0`. -/
theorem sylvesterEps3_pos [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [Nonempty ι_x] {J_xx : Matrix ι_x ι_x ℝ} (hJxx : IsUnit J_xx)
    (J_xy : Matrix ι_x ι_y ℝ) {J_yx : Matrix ι_y ι_x ℝ} {J_yy : Matrix ι_y ι_y ℝ}
    (hnondeg : J_yy ≠ 0 ∨ J_yx ≠ 0) {R_U : ℝ} (hRU : 0 < R_U) :
    0 < sylvesterEps3 J_xx J_xy J_yx J_yy R_U :=
  riccatiEps1_pos hJxx J_xy hnondeg hRU

/-- Coupled Sylvester equation
`X (J_{xx} + \varepsilon U J_{yx}) - \varepsilon (J_{yy} - J_{yx} U) X = -\varepsilon J_{yx}`
(`lemmas.tex:407` and `proof_thm_bias.tex:454`). -/
@[expose]
def IsSylvesterSolution [Fintype ι_x] [Fintype ι_y] (ε : ℝ) (J_xx : Matrix ι_x ι_x ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ)
    (X : Matrix ι_y ι_x ℝ) : Prop :=
  X * (J_xx + ε • (U * J_yx)) - ε • ((J_yy - J_yx * U) * X) = -ε • J_yx

/-- Unfolding equivalence for `Papers.arxiv_2609_20409.IsSylvesterSolution`. -/
@[simp, grind =]
theorem isSylvesterSolution_iff [Fintype ι_x] [Fintype ι_y] {ε : ℝ}
    {J_xx : Matrix ι_x ι_x ℝ} {J_yx : Matrix ι_y ι_x ℝ}
    {J_yy : Matrix ι_y ι_y ℝ} {U : Matrix ι_x ι_y ℝ} {X : Matrix ι_y ι_x ℝ} :
    IsSylvesterSolution ε J_xx J_yx J_yy U X ↔
      X * (J_xx + ε • (U * J_yx)) - ε • ((J_yy - J_yx * U) * X) = -ε • J_yx :=
  Iff.rfl

/-- Fixed-point operator
`T(X) = \varepsilon (J_{yy} X J_{xx}^{-1} - X U J_{yx} J_{xx}^{-1} - J_{yx} U X J_{xx}^{-1}`
`- J_{yx} J_{xx}^{-1})` associated with the Sylvester equation (`lemmas.tex:417`). -/
def sylvesterMap [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] (ε : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) :
    Matrix ι_y ι_x ℝ :=
  ε • (J_yy * X * J_xx⁻¹ - X * U * J_yx * J_xx⁻¹ - J_yx * U * X * J_xx⁻¹ - J_yx * J_xx⁻¹)

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterMap`. -/
theorem sylvesterMap_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] (ε : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) :
    sylvesterMap ε J_xx J_yx J_yy U X =
      ε • (J_yy * X * J_xx⁻¹ - X * U * J_yx * J_xx⁻¹ -
        J_yx * U * X * J_xx⁻¹ - J_yx * J_xx⁻¹) := by rfl

/-- When `J_xx` is invertible, solutions of the Sylvester equation are precisely fixed points of
`sylvesterMap`. -/
theorem isSylvesterSolution_iff_isFixedPt [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y]
    {ε : ℝ} {J_xx : Matrix ι_x ι_x ℝ} (hJxx : IsUnit J_xx)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ)
    (X : Matrix ι_y ι_x ℝ) :
    IsSylvesterSolution ε J_xx J_yx J_yy U X ↔
      Function.IsFixedPt (sylvesterMap ε J_xx J_yx J_yy U) X := by
  have hdet : IsUnit J_xx.det := (Matrix.isUnit_iff_isUnit_det J_xx).mp hJxx
  have hinv_left : J_xx⁻¹ * J_xx = 1 := Matrix.nonsing_inv_mul J_xx hdet
  have hinv_right : J_xx * J_xx⁻¹ = 1 := Matrix.mul_nonsing_inv J_xx hdet
  rw [isSylvesterSolution_iff, Function.IsFixedPt, sylvesterMap_def]
  constructor
  · intro hsol
    have hmul := congrArg (fun M ↦ M * J_xx⁻¹) hsol
    rw [Matrix.mul_add X, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc X J_xx J_xx⁻¹,
      hinv_right, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul] at hmul
    have hassoc1 : X * (U * J_yx) * J_xx⁻¹ = X * U * J_yx * J_xx⁻¹ := by
      simp only [Matrix.mul_assoc]
    have hassoc2 : J_yy * X * J_xx⁻¹ - J_yx * U * X * J_xx⁻¹ =
        J_yy * X * J_xx⁻¹ - J_yx * (U * X) * J_xx⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc1, Matrix.sub_mul, Matrix.sub_mul, hassoc2, sub_eq_iff_eq_add] at hmul
    calc ε • (J_yy * X * J_xx⁻¹ - X * U * J_yx * J_xx⁻¹ - J_yx * U * X * J_xx⁻¹ - J_yx * J_xx⁻¹)
        = (-ε • J_yx * J_xx⁻¹ +
            ε • (J_yy * X * J_xx⁻¹ - J_yx * (U * X) * J_xx⁻¹)) -
            ε • (X * U * J_yx * J_xx⁻¹) := by
          rw [Matrix.smul_mul]
          simp only [smul_sub, neg_smul, Matrix.mul_assoc]
          abel
      _ = (X + ε • (X * U * J_yx * J_xx⁻¹)) - ε • (X * U * J_yx * J_xx⁻¹) := by rw [← hmul]
      _ = X := add_sub_cancel_right _ _
  · intro hfp
    have hmul := congrArg (fun M ↦ M * J_xx) hfp
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul] at hmul
    have h1 : J_yy * X * J_xx⁻¹ * J_xx = J_yy * X := by
      calc J_yy * X * J_xx⁻¹ * J_xx = J_yy * X * (J_xx⁻¹ * J_xx) := by
            simp only [Matrix.mul_assoc]
        _ = J_yy * X := by rw [hinv_left, Matrix.mul_one]
    have h2 : X * U * J_yx * J_xx⁻¹ * J_xx = X * U * J_yx := by
      calc X * U * J_yx * J_xx⁻¹ * J_xx = X * U * J_yx * (J_xx⁻¹ * J_xx) := by
            simp only [Matrix.mul_assoc]
        _ = X * U * J_yx := by rw [hinv_left, Matrix.mul_one]
    have h3 : J_yx * U * X * J_xx⁻¹ * J_xx = J_yx * U * X := by
      calc J_yx * U * X * J_xx⁻¹ * J_xx = J_yx * U * X * (J_xx⁻¹ * J_xx) := by
            simp only [Matrix.mul_assoc]
        _ = J_yx * U * X := by rw [hinv_left, Matrix.mul_one]
    have h4 : J_yx * J_xx⁻¹ * J_xx = J_yx := by
      calc J_yx * J_xx⁻¹ * J_xx = J_yx * (J_xx⁻¹ * J_xx) := by
            simp only [Matrix.mul_assoc]
        _ = J_yx := by rw [hinv_left, Matrix.mul_one]
    rw [h1, h2, h3, h4] at hmul
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul, smul_sub, neg_smul]
    have hmul' :
        ε • (J_yy * X) - ε • (X * U * J_yx) - ε • (J_yx * U * X) - ε • J_yx = X * J_xx := by
      simpa only [smul_sub] using hmul
    calc X * J_xx + ε • (X * (U * J_yx)) - (ε • (J_yy * X) - ε • (J_yx * U * X))
        = (ε • (J_yy * X) - ε • (X * U * J_yx) - ε • (J_yx * U * X) - ε • J_yx) +
            ε • (X * U * J_yx) - (ε • (J_yy * X) - ε • (J_yx * U * X)) := by
          rw [hmul']
          simp only [Matrix.mul_assoc]
      _ = -(ε • J_yx) := by abel

/-- Any matrix `X` in `Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx)`
satisfies `‖X‖ ≤ ε * sylvesterRadius J_xx J_yx`. -/
theorem l2_opNorm_le_of_mem_sylvesterBall [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] {ε : ℝ} {J_xx : Matrix ι_x ι_x ℝ}
    {J_yx : Matrix ι_y ι_x ℝ} {X : Matrix ι_y ι_x ℝ}
    (hX : X ∈ Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx)) :
    ‖X‖ ≤ ε * sylvesterRadius J_xx J_yx := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hX
  exact hX

/-- Forward invariance of `Metric.closedBall 0 (ε * sylvesterRadius J_xx J_yx)` under
`sylvesterMap` when `‖U‖ ≤ R_U + ‖U₀‖` and `0 ≤ ε ≤ sylvesterEps2`. -/
theorem sylvesterMap_mapsTo_closedBall [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] {ε : ℝ} (hε_nonneg : 0 ≤ ε)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) {R_U : ℝ} {U : Matrix ι_x ι_y ℝ}
    (hU : ‖U‖ ≤ R_U + ‖riccatiInit J_xx J_xy‖)
    (hε_le : ε ≤ sylvesterEps2 J_xx J_xy J_yx J_yy R_U) :
    Set.MapsTo (sylvesterMap ε J_xx J_yx J_yy U)
      (Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx))
      (Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx)) := by
  intro M hM
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero,
    sylvesterMap_def, norm_smul, Real.norm_of_nonneg hε_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ hε_nonneg
  have hM_norm : ‖M‖ ≤ ε * sylvesterRadius J_xx J_yx := l2_opNorm_le_of_mem_sylvesterBall hM
  set B := R_U + ‖riccatiInit J_xx J_xy‖
  have hB_nonneg : 0 ≤ B := (norm_nonneg U).trans hU
  set A := ‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * B)
  have hA_nonneg : 0 ≤ A := by positivity
  set R_X := sylvesterRadius J_xx J_yx
  have hRX_nonneg : 0 ≤ R_X := sylvesterRadius_nonneg J_xx J_yx
  have ht1 : ‖J_yy * M * J_xx⁻¹‖ ≤ ‖J_yy‖ * ‖M‖ * ‖J_xx⁻¹‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have ht2 : ‖M * U * J_yx * J_xx⁻¹‖ ≤ ‖M‖ * B * ‖J_yx‖ * ‖J_xx⁻¹‖ := by
    calc ‖M * U * J_yx * J_xx⁻¹‖
        ≤ ‖M * U * J_yx‖ * ‖J_xx⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖M * U‖ * ‖J_yx‖) * ‖J_xx⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖M‖ * ‖U‖) * ‖J_yx‖) * ‖J_xx⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((‖M‖ * B) * ‖J_yx‖) * ‖J_xx⁻¹‖ := by gcongr
  have ht3 : ‖J_yx * U * M * J_xx⁻¹‖ ≤ ‖M‖ * B * ‖J_yx‖ * ‖J_xx⁻¹‖ := by
    calc ‖J_yx * U * M * J_xx⁻¹‖
        ≤ ‖J_yx * U * M‖ * ‖J_xx⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖J_yx * U‖ * ‖M‖) * ‖J_xx⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖J_yx‖ * ‖U‖) * ‖M‖) * ‖J_xx⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((‖J_yx‖ * B) * ‖M‖) * ‖J_xx⁻¹‖ := by gcongr
      _ = ‖M‖ * B * ‖J_yx‖ * ‖J_xx⁻¹‖ := by ring
  have ht4 : ‖J_yx * J_xx⁻¹‖ ≤ ‖J_yx‖ * ‖J_xx⁻¹‖ := Matrix.l2_opNorm_mul _ _
  have hinner :
      ‖J_yy * M * J_xx⁻¹ - M * U * J_yx * J_xx⁻¹ - J_yx * U * M * J_xx⁻¹ - J_yx * J_xx⁻¹‖ ≤
        ‖M‖ * A + ‖J_yx‖ * ‖J_xx⁻¹‖ := by
    calc ‖J_yy * M * J_xx⁻¹ - M * U * J_yx * J_xx⁻¹ - J_yx * U * M * J_xx⁻¹ - J_yx * J_xx⁻¹‖
        ≤ ‖J_yy * M * J_xx⁻¹ - M * U * J_yx * J_xx⁻¹ - J_yx * U * M * J_xx⁻¹‖ +
            ‖J_yx * J_xx⁻¹‖ := norm_sub_le _ _
      _ ≤ (‖J_yy * M * J_xx⁻¹ - M * U * J_yx * J_xx⁻¹‖ + ‖J_yx * U * M * J_xx⁻¹‖) +
            ‖J_yx * J_xx⁻¹‖ := add_le_add_left (norm_sub_le _ _) _
      _ ≤ ((‖J_yy * M * J_xx⁻¹‖ + ‖M * U * J_yx * J_xx⁻¹‖) + ‖J_yx * U * M * J_xx⁻¹‖) +
            ‖J_yx * J_xx⁻¹‖ := add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _
      _ ≤ ((‖J_yy‖ * ‖M‖ * ‖J_xx⁻¹‖ + ‖M‖ * B * ‖J_yx‖ * ‖J_xx⁻¹‖) +
            ‖M‖ * B * ‖J_yx‖ * ‖J_xx⁻¹‖) + ‖J_yx‖ * ‖J_xx⁻¹‖ := by gcongr
      _ = ‖M‖ * A + ‖J_yx‖ * ‖J_xx⁻¹‖ := by dsimp only [A]; ring
  have hεA : ε * A ≤ 1 / 2 := by
    by_cases hA0 : A = 0
    · rw [hA0, mul_zero]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have h2A_pos : 0 < 2 * A := by positivity
      have hle : ε ≤ 1 / (2 * A) := hε_le
      have hmul := mul_le_mul_of_nonneg_right hle hA_nonneg
      calc ε * A ≤ (1 / (2 * A)) * A := hmul
        _ = 1 / 2 := by field_simp [hA_pos.ne']
  calc ‖J_yy * M * J_xx⁻¹ - M * U * J_yx * J_xx⁻¹ - J_yx * U * M * J_xx⁻¹ - J_yx * J_xx⁻¹‖
      ≤ ‖M‖ * A + ‖J_yx‖ * ‖J_xx⁻¹‖ := hinner
    _ ≤ (ε * R_X) * A + ‖J_yx‖ * ‖J_xx⁻¹‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_right hM_norm hA_nonneg) _
    _ = R_X * (ε * A) + R_X * (1 / 2) := by dsimp only [R_X]; rw [sylvesterRadius_def]; ring
    _ ≤ R_X * (1 / 2) + R_X * (1 / 2) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hεA hRX_nonneg) _
    _ = R_X := by ring

/-- Contraction property of `sylvesterMap` on `Metric.closedBall 0 (ε * sylvesterRadius J_xx J_yx)`
when `‖U‖ ≤ R_U + ‖U₀‖` and `0 ≤ ε < sylvesterEps3`. -/
theorem sylvesterMap_contractingWith [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] {ε : ℝ} (hε_nonneg : 0 ≤ ε)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) {R_U : ℝ} {U : Matrix ι_x ι_y ℝ}
    (hU : ‖U‖ ≤ R_U + ‖riccatiInit J_xx J_xy‖)
    (hε_lt : ε < sylvesterEps3 J_xx J_xy J_yx J_yy R_U)
    (hsf : Set.MapsTo (sylvesterMap ε J_xx J_yx J_yy U)
      (Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx))
      (Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx))) :
    let B := R_U + ‖riccatiInit J_xx J_xy‖
    let r := ε * (‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * B))
    ∃ hr : 0 ≤ r,
      ContractingWith ⟨r, hr⟩
        (hsf.restrict (sylvesterMap ε J_xx J_yx J_yy U)
          (Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx))
          (Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx))) := by
  intro B r
  have hB_nonneg : 0 ≤ B := (norm_nonneg U).trans hU
  set A := ‖J_xx⁻¹‖ * (‖J_yy‖ + 2 * ‖J_yx‖ * B)
  have hA_nonneg : 0 ≤ A := by positivity
  have hr_nonneg : 0 ≤ r := mul_nonneg hε_nonneg hA_nonneg
  have hr_lt_one : r < 1 := by
    by_cases hA0 : A = 0
    · change ε * A < 1; rw [hA0, mul_zero]; exact zero_lt_one
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hε' : ε < 1 / A := hε_lt
      calc r = ε * A := rfl
        _ < (1 / A) * A := mul_lt_mul_of_pos_right hε' hA_pos
        _ = 1 := div_mul_cancel₀ 1 hA_pos.ne'
  refine ⟨hr_nonneg, Subtype.mk_lt_mk.mpr hr_lt_one, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, Set.MapsTo.val_restrict_apply,
    Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  change ‖sylvesterMap ε J_xx J_yx J_yy U a.1 - sylvesterMap ε J_xx J_yx J_yy U b.1‖ ≤
    r * ‖a.1 - b.1‖
  have hdiff_eq :
      sylvesterMap ε J_xx J_yx J_yy U a.1 - sylvesterMap ε J_xx J_yx J_yy U b.1 =
        ε • (J_yy * (a.1 - b.1) * J_xx⁻¹ - (a.1 - b.1) * U * J_yx * J_xx⁻¹ -
          J_yx * U * (a.1 - b.1) * J_xx⁻¹) := by
    simp only [sylvesterMap_def, ← smul_sub]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hε_nonneg]
  dsimp only [r]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hε_nonneg
  have ht1 : ‖J_yy * (a.1 - b.1) * J_xx⁻¹‖ ≤ ‖J_yy‖ * ‖a.1 - b.1‖ * ‖J_xx⁻¹‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have ht2 : ‖(a.1 - b.1) * U * J_yx * J_xx⁻¹‖ ≤ ‖a.1 - b.1‖ * B * ‖J_yx‖ * ‖J_xx⁻¹‖ := by
    calc ‖(a.1 - b.1) * U * J_yx * J_xx⁻¹‖
        ≤ ‖(a.1 - b.1) * U * J_yx‖ * ‖J_xx⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(a.1 - b.1) * U‖ * ‖J_yx‖) * ‖J_xx⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖a.1 - b.1‖ * ‖U‖) * ‖J_yx‖) * ‖J_xx⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((‖a.1 - b.1‖ * B) * ‖J_yx‖) * ‖J_xx⁻¹‖ := by gcongr
  have ht3 : ‖J_yx * U * (a.1 - b.1) * J_xx⁻¹‖ ≤ ‖a.1 - b.1‖ * B * ‖J_yx‖ * ‖J_xx⁻¹‖ := by
    calc ‖J_yx * U * (a.1 - b.1) * J_xx⁻¹‖
        ≤ ‖J_yx * U * (a.1 - b.1)‖ * ‖J_xx⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖J_yx * U‖ * ‖a.1 - b.1‖) * ‖J_xx⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖J_yx‖ * ‖U‖) * ‖a.1 - b.1‖) * ‖J_xx⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((‖J_yx‖ * B) * ‖a.1 - b.1‖) * ‖J_xx⁻¹‖ := by gcongr
      _ = ‖a.1 - b.1‖ * B * ‖J_yx‖ * ‖J_xx⁻¹‖ := by ring
  calc ‖J_yy * (a.1 - b.1) * J_xx⁻¹ - (a.1 - b.1) * U * J_yx * J_xx⁻¹ -
          J_yx * U * (a.1 - b.1) * J_xx⁻¹‖
      ≤ ‖J_yy * (a.1 - b.1) * J_xx⁻¹ - (a.1 - b.1) * U * J_yx * J_xx⁻¹‖ +
          ‖J_yx * U * (a.1 - b.1) * J_xx⁻¹‖ := norm_sub_le _ _
    _ ≤ (‖J_yy * (a.1 - b.1) * J_xx⁻¹‖ + ‖(a.1 - b.1) * U * J_yx * J_xx⁻¹‖) +
          ‖J_yx * U * (a.1 - b.1) * J_xx⁻¹‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ (‖J_yy‖ * ‖a.1 - b.1‖ * ‖J_xx⁻¹‖ + ‖a.1 - b.1‖ * B * ‖J_yx‖ * ‖J_xx⁻¹‖) +
          ‖a.1 - b.1‖ * B * ‖J_yx‖ * ‖J_xx⁻¹‖ := by gcongr
    _ = A * ‖a.1 - b.1‖ := by dsimp only [A]; ring

/-- **Lemma 4** (`Sections/Appendix_Sections/lemmas.tex:399-409`, with the sharp threshold
`sylvesterEps2 = (2 A)^{-1}`): if `J_{xx}` is invertible, `‖U‖ ≤ R_U + ‖U_0‖`, and
`0 ≤ \varepsilon < \min \{\varepsilon_2^*, \varepsilon_3^*\}`, then there exists a unique solution
`X` in the closed ball `B(0, \varepsilon R_X)` (`R_X = 2 ‖J_{yx}‖ ‖J_{xx}^{-1}‖`) to the
Sylvester equation
`X (J_{xx} + \varepsilon U J_{yx}) - \varepsilon (J_{yy} - J_{yx} U) X = -\varepsilon J_{yx}`. -/
theorem uniform_bound_sylvester [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] {J_xx : Matrix ι_x ι_x ℝ} (hJxx : IsUnit J_xx)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    {R_U ε : ℝ} {U : Matrix ι_x ι_y ℝ} (hU : ‖U‖ ≤ R_U + ‖riccatiInit J_xx J_xy‖)
    (hε_nonneg : 0 ≤ ε)
    (hε_lt : ε < min (sylvesterEps2 J_xx J_xy J_yx J_yy R_U)
      (sylvesterEps3 J_xx J_xy J_yx J_yy R_U)) :
    ∃ X ∈ Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx),
      IsSylvesterSolution ε J_xx J_yx J_yy U X ∧
        ∀ X' ∈ Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx),
          IsSylvesterSolution ε J_xx J_yx J_yy U X' → X' = X := by
  have hε2 : ε ≤ sylvesterEps2 J_xx J_xy J_yx J_yy R_U := (lt_min_iff.mp hε_lt).1.le
  have hε3 : ε < sylvesterEps3 J_xx J_xy J_yx J_yy R_U := (lt_min_iff.mp hε_lt).2
  have hrad_nonneg : 0 ≤ ε * sylvesterRadius J_xx J_yx :=
    mul_nonneg hε_nonneg (sylvesterRadius_nonneg J_xx J_yx)
  have hsf := sylvesterMap_mapsTo_closedBall hε_nonneg J_xx J_xy J_yx J_yy hU hε2
  obtain ⟨hr, hcontract⟩ :=
    sylvesterMap_contractingWith hε_nonneg J_xx J_xy J_yx J_yy hU hε3 hsf
  obtain ⟨X, hX_mem, hX_fp, _, _⟩ :=
    hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
      (Metric.mem_closedBall_self hrad_nonneg) (edist_ne_top _ _)
  refine ⟨X, hX_mem, (isSylvesterSolution_iff_isFixedPt hJxx J_yx J_yy U X).mpr hX_fp, ?_⟩
  intro X' hX'_mem hX'_sol
  have hX'_fp : Function.IsFixedPt (sylvesterMap ε J_xx J_yx J_yy U) X' :=
    (isSylvesterSolution_iff_isFixedPt hJxx J_yx J_yy U X').mp hX'_sol
  have hsub1 : Function.IsFixedPt
      (hsf.restrict (sylvesterMap ε J_xx J_yx J_yy U)
        (Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx))
        (Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx))) ⟨X', hX'_mem⟩ :=
    Subtype.ext hX'_fp
  have hsub2 : Function.IsFixedPt
      (hsf.restrict (sylvesterMap ε J_xx J_yx J_yy U)
        (Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx))
        (Metric.closedBall (0 : Matrix ι_y ι_x ℝ) (ε * sylvesterRadius J_xx J_yx))) ⟨X, hX_mem⟩ :=
    Subtype.ext hX_fp
  exact congrArg Subtype.val (hcontract.fixedPoint_unique' hsub1 hsub2)

end SylvesterEquation

/-! ### 3. Block-Triangular and Block-Diagonal Similarity Transformations -/

section BlockDiagonalization

open scoped Matrix.Norms.L2Operator

variable {ι_x ι_y : Type*}

/-- Concatenation `(v_x, v_y) ↦ blockVec v_x v_y` into `EuclideanSpace ℝ (ι_x ⊕ ι_y)`. -/
def blockVec (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) :
    EuclideanSpace ℝ (ι_x ⊕ ι_y) :=
  WithLp.toLp 2 (Sum.elim v_x.ofLp v_y.ofLp)

/-- Definitional expansion of `Papers.arxiv_2609_20409.blockVec`. -/
theorem blockVec_def (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) :
    blockVec v_x v_y = WithLp.toLp 2 (Sum.elim v_x.ofLp v_y.ofLp) := by rfl

/-- Left-block coordinate evaluation of `blockVec`. -/
@[simp, grind =]
theorem blockVec_inl (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) (i : ι_x) :
    blockVec v_x v_y (Sum.inl i) = v_x i := by rfl

/-- Right-block coordinate evaluation of `blockVec`. -/
@[simp, grind =]
theorem blockVec_inr (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) (j : ι_y) :
    blockVec v_x v_y (Sum.inr j) = v_y j := by rfl

/-- Addition compatibility of `blockVec`. -/
@[simp]
theorem blockVec_add (u_x v_x : EuclideanSpace ℝ ι_x) (u_y v_y : EuclideanSpace ℝ ι_y) :
    blockVec (u_x + v_x) (u_y + v_y) = blockVec u_x u_y + blockVec v_x v_y := by
  ext (i | j) <;> rfl

/-- Subtraction compatibility of `blockVec`. -/
@[simp]
theorem blockVec_sub (u_x v_x : EuclideanSpace ℝ ι_x) (u_y v_y : EuclideanSpace ℝ ι_y) :
    blockVec (u_x - v_x) (u_y - v_y) = blockVec u_x u_y - blockVec v_x v_y := by
  ext (i | j) <;> rfl

/-- Scalar-multiplication compatibility of `blockVec`. -/
@[simp]
theorem blockVec_smul (c : ℝ) (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) :
    blockVec (c • v_x) (c • v_y) = c • blockVec v_x v_y := by
  ext (i | j) <;> rfl

/-- Pythagorean identity `‖blockVec v_x v_y‖^2 = ‖v_x‖^2 + ‖v_y‖^2`. -/
theorem norm_blockVec_sq [Fintype ι_x] [Fintype ι_y]
    (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) :
    ‖blockVec v_x v_y‖ ^ 2 = ‖v_x‖ ^ 2 + ‖v_y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, blockVec_inl, blockVec_inr]

/-- First block norm bound `‖v_x‖ ≤ ‖blockVec v_x v_y‖`. -/
theorem norm_fst_le_norm_blockVec [Fintype ι_x] [Fintype ι_y]
    (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) :
    ‖v_x‖ ≤ ‖blockVec v_x v_y‖ := by
  have hsq : ‖v_x‖ ^ 2 ≤ ‖blockVec v_x v_y‖ ^ 2 := by
    rw [norm_blockVec_sq]; linarith [sq_nonneg ‖v_y‖]
  exact (sq_le_sq₀ (norm_nonneg v_x) (norm_nonneg _)).mp hsq

/-- Second block norm bound `‖v_y‖ ≤ ‖blockVec v_x v_y‖`. -/
theorem norm_snd_le_norm_blockVec [Fintype ι_x] [Fintype ι_y]
    (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) :
    ‖v_y‖ ≤ ‖blockVec v_x v_y‖ := by
  have hsq : ‖v_y‖ ^ 2 ≤ ‖blockVec v_x v_y‖ ^ 2 := by
    rw [norm_blockVec_sq]; linarith [sq_nonneg ‖v_x‖]
  exact (sq_le_sq₀ (norm_nonneg v_y) (norm_nonneg _)).mp hsq

/-- Maximum block norm bound `max ‖v_x‖ ‖v_y‖ ≤ ‖blockVec v_x v_y‖`. -/
theorem max_norm_le_norm_blockVec [Fintype ι_x] [Fintype ι_y]
    (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) :
    max ‖v_x‖ ‖v_y‖ ≤ ‖blockVec v_x v_y‖ :=
  max_le (norm_fst_le_norm_blockVec v_x v_y) (norm_snd_le_norm_blockVec v_x v_y)

/-- Triangle inequality `‖blockVec v_x v_y‖ ≤ ‖v_x‖ + ‖v_y‖`. -/
theorem norm_blockVec_le_add [Fintype ι_x] [Fintype ι_y]
    (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) :
    ‖blockVec v_x v_y‖ ≤ ‖v_x‖ + ‖v_y‖ := by
  have hsq : ‖blockVec v_x v_y‖ ^ 2 ≤ (‖v_x‖ + ‖v_y‖) ^ 2 := by
    rw [norm_blockVec_sq]
    nlinarith [norm_nonneg v_x, norm_nonneg v_y]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Action of a `2 × 2` block matrix on `blockVec v_x v_y`. -/
theorem fromBlocks_toEuclideanLin_blockVec [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y]
    (A : Matrix ι_x ι_x ℝ) (B : Matrix ι_x ι_y ℝ) (C : Matrix ι_y ι_x ℝ) (D : Matrix ι_y ι_y ℝ)
    (v_x : EuclideanSpace ℝ ι_x) (v_y : EuclideanSpace ℝ ι_y) :
    (Matrix.fromBlocks A B C D).toEuclideanLin (blockVec v_x v_y) =
      blockVec (A.toEuclideanLin v_x + B.toEuclideanLin v_y)
        (C.toEuclideanLin v_x + D.toEuclideanLin v_y) := by
  ext (i | j)
  · simp [blockVec_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
  · simp [blockVec_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]

/-- Linearized joint bias transition matrix `H_{\alpha, \beta}` (`proof_thm_bias.tex:132`):
`[[I - α J_{xx}, -α J_{xy}], [-β J_{yx}, I - β J_{yy}]]`. -/
def linearizedBiasMatrix [DecidableEq ι_x] [DecidableEq ι_y] (α β : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    Matrix (ι_x ⊕ ι_y) (ι_x ⊕ ι_y) ℝ :=
  Matrix.fromBlocks (1 - α • J_xx) (-α • J_xy) (-β • J_yx) (1 - β • J_yy)

/-- Definitional expansion of `Papers.arxiv_2609_20409.linearizedBiasMatrix`. -/
theorem linearizedBiasMatrix_def [DecidableEq ι_x] [DecidableEq ι_y] (α β : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    linearizedBiasMatrix α β J_xx J_xy J_yx J_yy =
      Matrix.fromBlocks (1 - α • J_xx) (-α • J_xy) (-β • J_yx) (1 - β • J_yy) := by rfl

/-- Riccati upper-triangular similarity matrix `T = [[I, U], [0, I]]` (`proof_thm_bias.tex:175`). -/
def riccatiTransformMatrix [DecidableEq ι_x] [DecidableEq ι_y]
    (U : Matrix ι_x ι_y ℝ) : Matrix (ι_x ⊕ ι_y) (ι_x ⊕ ι_y) ℝ :=
  Matrix.fromBlocks 1 U 0 1

/-- Definitional expansion of `Papers.arxiv_2609_20409.riccatiTransformMatrix`. -/
theorem riccatiTransformMatrix_def [DecidableEq ι_x] [DecidableEq ι_y]
    (U : Matrix ι_x ι_y ℝ) :
    riccatiTransformMatrix U = Matrix.fromBlocks 1 U 0 1 := by rfl

/-- Inverse Riccati upper-triangular matrix `[[I, -U], [0, I]]` (`proof_thm_bias.tex:175`). -/
def riccatiTransformInvMatrix [DecidableEq ι_x] [DecidableEq ι_y]
    (U : Matrix ι_x ι_y ℝ) : Matrix (ι_x ⊕ ι_y) (ι_x ⊕ ι_y) ℝ :=
  Matrix.fromBlocks 1 (-U) 0 1

/-- Definitional expansion of `Papers.arxiv_2609_20409.riccatiTransformInvMatrix`. -/
theorem riccatiTransformInvMatrix_def [DecidableEq ι_x] [DecidableEq ι_y]
    (U : Matrix ι_x ι_y ℝ) :
    riccatiTransformInvMatrix U = Matrix.fromBlocks 1 (-U) 0 1 := by rfl

/-- Right inverse identity `T * T⁻¹ = 1` for `riccatiTransformMatrix`. -/
@[simp]
theorem riccatiTransformMatrix_mul_inv [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (U : Matrix ι_x ι_y ℝ) :
    riccatiTransformMatrix U * riccatiTransformInvMatrix U = 1 := by
  rw [riccatiTransformMatrix_def, riccatiTransformInvMatrix_def, Matrix.fromBlocks_multiply]
  simp

/-- Left inverse identity `T⁻¹ * T = 1` for `riccatiTransformMatrix`. -/
@[simp]
theorem riccatiTransformInvMatrix_mul [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (U : Matrix ι_x ι_y ℝ) :
    riccatiTransformInvMatrix U * riccatiTransformMatrix U = 1 := by
  rw [riccatiTransformMatrix_def, riccatiTransformInvMatrix_def, Matrix.fromBlocks_multiply]
  simp

/-- Invertibility of `riccatiTransformMatrix U`. -/
theorem isUnit_riccatiTransformMatrix [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (U : Matrix ι_x ι_y ℝ) :
    IsUnit (riccatiTransformMatrix U) :=
  ⟨⟨riccatiTransformMatrix U, riccatiTransformInvMatrix U,
    riccatiTransformMatrix_mul_inv U, riccatiTransformInvMatrix_mul U⟩, rfl⟩

/-- Matrix inverse formula `(riccatiTransformMatrix U)⁻¹ = riccatiTransformInvMatrix U`. -/
@[simp]
theorem riccatiTransformMatrix_inv [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (U : Matrix ι_x ι_y ℝ) :
    (riccatiTransformMatrix U)⁻¹ = riccatiTransformInvMatrix U :=
  Matrix.inv_eq_right_inv (riccatiTransformMatrix_mul_inv U)

/-- Sylvester lower-triangular similarity matrix `S = [[I, 0], [X, I]]`
(`proof_thm_bias.tex:425`). -/
def sylvesterTransformMatrix [DecidableEq ι_x] [DecidableEq ι_y]
    (X : Matrix ι_y ι_x ℝ) : Matrix (ι_x ⊕ ι_y) (ι_x ⊕ ι_y) ℝ :=
  Matrix.fromBlocks 1 0 X 1

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterTransformMatrix`. -/
theorem sylvesterTransformMatrix_def [DecidableEq ι_x] [DecidableEq ι_y]
    (X : Matrix ι_y ι_x ℝ) :
    sylvesterTransformMatrix X = Matrix.fromBlocks 1 0 X 1 := by rfl

/-- Inverse Sylvester lower-triangular matrix `[[I, 0], [-X, I]]` (`proof_thm_bias.tex:425`). -/
def sylvesterTransformInvMatrix [DecidableEq ι_x] [DecidableEq ι_y]
    (X : Matrix ι_y ι_x ℝ) : Matrix (ι_x ⊕ ι_y) (ι_x ⊕ ι_y) ℝ :=
  Matrix.fromBlocks 1 0 (-X) 1

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterTransformInvMatrix`. -/
theorem sylvesterTransformInvMatrix_def [DecidableEq ι_x] [DecidableEq ι_y]
    (X : Matrix ι_y ι_x ℝ) :
    sylvesterTransformInvMatrix X = Matrix.fromBlocks 1 0 (-X) 1 := by rfl

/-- Right inverse identity `S * S⁻¹ = 1` for `sylvesterTransformMatrix`. -/
@[simp]
theorem sylvesterTransformMatrix_mul_inv [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (X : Matrix ι_y ι_x ℝ) :
    sylvesterTransformMatrix X * sylvesterTransformInvMatrix X = 1 := by
  rw [sylvesterTransformMatrix_def, sylvesterTransformInvMatrix_def, Matrix.fromBlocks_multiply]
  simp

/-- Left inverse identity `S⁻¹ * S = 1` for `sylvesterTransformMatrix`. -/
@[simp]
theorem sylvesterTransformInvMatrix_mul [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (X : Matrix ι_y ι_x ℝ) :
    sylvesterTransformInvMatrix X * sylvesterTransformMatrix X = 1 := by
  rw [sylvesterTransformMatrix_def, sylvesterTransformInvMatrix_def, Matrix.fromBlocks_multiply]
  simp

/-- Invertibility of `sylvesterTransformMatrix X`. -/
theorem isUnit_sylvesterTransformMatrix [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (X : Matrix ι_y ι_x ℝ) :
    IsUnit (sylvesterTransformMatrix X) :=
  ⟨⟨sylvesterTransformMatrix X, sylvesterTransformInvMatrix X,
    sylvesterTransformMatrix_mul_inv X, sylvesterTransformInvMatrix_mul X⟩, rfl⟩

/-- Matrix inverse formula `(sylvesterTransformMatrix X)⁻¹ = sylvesterTransformInvMatrix X`. -/
@[simp]
theorem sylvesterTransformMatrix_inv [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (X : Matrix ι_y ι_x ℝ) :
    (sylvesterTransformMatrix X)⁻¹ = sylvesterTransformInvMatrix X :=
  Matrix.inv_eq_right_inv (sylvesterTransformMatrix_mul_inv X)

/-- Block lower-triangular matrix `\Pi` (`proof_thm_bias.tex:313`):
`[[I - α J_{xx} - β U J_{yx}, 0], [-β J_{yx}, I - β (J_{yy} - J_{yx} U)]]`. -/
def riccatiTriangularMatrix [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (α β : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) :
    Matrix (ι_x ⊕ ι_y) (ι_x ⊕ ι_y) ℝ :=
  Matrix.fromBlocks (1 - α • J_xx - β • (U * J_yx)) 0 (-β • J_yx)
    (1 - β • (J_yy - J_yx * U))

/-- Definitional expansion of `Papers.arxiv_2609_20409.riccatiTriangularMatrix`. -/
theorem riccatiTriangularMatrix_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (α β : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) :
    riccatiTriangularMatrix α β J_xx J_yx J_yy U =
      Matrix.fromBlocks (1 - α • J_xx - β • (U * J_yx)) 0 (-β • J_yx)
        (1 - β • (J_yy - J_yx * U)) := by rfl

/-- Block-triangularization identity `T H T⁻¹ = \Pi` when `α ≠ 0` and `U` solves the Riccati
equation at ratio `β / α`. -/
theorem riccati_triangularization [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] {α β : ℝ} (hα : α ≠ 0) (J_xx : Matrix ι_x ι_x ℝ)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    {U : Matrix ι_x ι_y ℝ} (hU : IsRiccatiSolution (β / α) J_xx J_xy J_yx J_yy U) :
    riccatiTransformMatrix U * linearizedBiasMatrix α β J_xx J_xy J_yx J_yy *
      riccatiTransformInvMatrix U =
      riccatiTriangularMatrix α β J_xx J_yx J_yy U := by
  rw [riccatiTransformMatrix_def, linearizedBiasMatrix_def, riccatiTransformInvMatrix_def,
    riccatiTriangularMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]
    rw [Matrix.mul_smul, neg_smul]
    abel
  · simp only [Matrix.one_mul, Matrix.mul_one]
    have hric : (β / α) • (U * J_yx * U) + J_xx * U - (β / α) • (U * J_yy) = J_xy := hU
    have hmul := congrArg (fun M ↦ α • M) hric
    rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ β hα] at hmul
    calc (1 - α • J_xx + U * (-β • J_yx)) * -U + (-α • J_xy + U * (1 - β • J_yy))
        = -U + α • (J_xx * U) + β • (U * J_yx * U) - α • J_xy + U - β • (U * J_yy) := by
          simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
            neg_smul, Matrix.mul_assoc]
          abel
      _ = (β • (U * J_yx * U) + α • (J_xx * U) - β • (U * J_yy)) - α • J_xy := by abel
      _ = 0 := by rw [hmul, sub_self]
  · simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.mul_one, Matrix.mul_zero, add_zero]
  · simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_neg, smul_sub, smul_zero]
    abel

/-- Block-diagonal matrix `\Lambda` (`proof_thm_bias.tex:609`):
`[[I - α J_{xx} - β U J_{yx}, 0], [0, I - β (J_{yy} - J_{yx} U)]]`. -/
def sylvesterDiagonalMatrix [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (α β : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) :
    Matrix (ι_x ⊕ ι_y) (ι_x ⊕ ι_y) ℝ :=
  Matrix.fromBlocks (1 - α • J_xx - β • (U * J_yx)) 0 0 (1 - β • (J_yy - J_yx * U))

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterDiagonalMatrix`. -/
theorem sylvesterDiagonalMatrix_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (α β : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) :
    sylvesterDiagonalMatrix α β J_xx J_yx J_yy U =
      Matrix.fromBlocks (1 - α • J_xx - β • (U * J_yx)) 0 0 (1 - β • (J_yy - J_yx * U)) := by rfl

/-- Power formula `\Lambda^k` for the block-diagonal transformed matrix. -/
theorem sylvesterDiagonalMatrix_pow [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (α β : ℝ) (J_xx : Matrix ι_x ι_x ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) (k : ℕ) :
    sylvesterDiagonalMatrix α β J_xx J_yx J_yy U ^ k =
      Matrix.fromBlocks ((1 - α • J_xx - β • (U * J_yx)) ^ k) 0 0
        ((1 - β • (J_yy - J_yx * U)) ^ k) := by
  rw [sylvesterDiagonalMatrix_def, Matrix.fromBlocks_diagonal_pow]

/-- Block-diagonalization identity `S \Pi S⁻¹ = \Lambda` when `α ≠ 0` and `X` solves the
Sylvester equation at ratio `β / α`. -/
theorem sylvester_diagonalization [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] {α β : ℝ} (hα : α ≠ 0) (J_xx : Matrix ι_x ι_x ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ)
    {X : Matrix ι_y ι_x ℝ} (hX : IsSylvesterSolution (β / α) J_xx J_yx J_yy U X) :
    sylvesterTransformMatrix X * riccatiTriangularMatrix α β J_xx J_yx J_yy U *
      sylvesterTransformInvMatrix X =
      sylvesterDiagonalMatrix α β J_xx J_yx J_yy U := by
  rw [sylvesterTransformMatrix_def, riccatiTriangularMatrix_def, sylvesterTransformInvMatrix_def,
    sylvesterDiagonalMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · simp
  · simp only [Matrix.mul_zero, zero_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg]
    have hsyl :
        X * (J_xx + (β / α) • (U * J_yx)) - (β / α) • ((J_yy - J_yx * U) * X) =
          -(β / α) • J_yx := hX
    have hmul := congrArg (fun M ↦ α • M) hsyl
    rw [smul_sub, Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul, smul_smul, smul_smul,
      mul_neg, mul_div_cancel₀ β hα] at hmul
    have hexpand :
        X * (1 - α • J_xx - β • (U * J_yx)) + -β • J_yx +
          -((1 - β • (J_yy - J_yx * U)) * X) =
          -(α • (X * J_xx) + β • (X * (U * J_yx)) - β • ((J_yy - J_yx * U) * X)) +
            -β • J_yx := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [hexpand, hmul]
    abel
  · simp

/-- Full two-stage conjugation `(S T) H (T⁻¹ S⁻¹) = \Lambda` (`proof_thm_bias.tex:485`). -/
theorem sylvester_conjugation_linearizedBias [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] {α β : ℝ} (hα : α ≠ 0) (J_xx : Matrix ι_x ι_x ℝ)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    {U : Matrix ι_x ι_y ℝ} (hU : IsRiccatiSolution (β / α) J_xx J_xy J_yx J_yy U)
    {X : Matrix ι_y ι_x ℝ} (hX : IsSylvesterSolution (β / α) J_xx J_yx J_yy U X) :
    (sylvesterTransformMatrix X * riccatiTransformMatrix U) *
      linearizedBiasMatrix α β J_xx J_xy J_yx J_yy *
      (riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X) =
      sylvesterDiagonalMatrix α β J_xx J_yx J_yy U := by
  calc (sylvesterTransformMatrix X * riccatiTransformMatrix U) *
        linearizedBiasMatrix α β J_xx J_xy J_yx J_yy *
        (riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X)
      = sylvesterTransformMatrix X *
          (riccatiTransformMatrix U * linearizedBiasMatrix α β J_xx J_xy J_yx J_yy *
            riccatiTransformInvMatrix U) * sylvesterTransformInvMatrix X := by
          simp only [Matrix.mul_assoc]
    _ = sylvesterTransformMatrix X * riccatiTriangularMatrix α β J_xx J_yx J_yy U *
          sylvesterTransformInvMatrix X := by
          rw [riccati_triangularization hα J_xx J_xy J_yx J_yy hU]
    _ = sylvesterDiagonalMatrix α β J_xx J_yx J_yy U :=
          sylvester_diagonalization hα J_xx J_yx J_yy U hX

/-- Block formula `S T = [[I, U], [X, X U + I]]` (`proof_thm_bias.tex:581`). -/
theorem sylvesterTransform_mul_riccatiTransform [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) :
    sylvesterTransformMatrix X * riccatiTransformMatrix U =
      Matrix.fromBlocks 1 U X (X * U + 1) := by
  rw [sylvesterTransformMatrix_def, riccatiTransformMatrix_def, Matrix.fromBlocks_multiply]
  simp

/-- Block formula `T⁻¹ S⁻¹ = [[I + U X, -U], [-X, I]]`. -/
theorem riccatiTransformInv_mul_sylvesterTransformInv [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) :
    riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X =
      Matrix.fromBlocks (1 + U * X) (-U) (-X) 1 := by
  rw [riccatiTransformInvMatrix_def, sylvesterTransformInvMatrix_def, Matrix.fromBlocks_multiply]
  simp

private theorem l2_opNorm_fromBlocks_le [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (A : Matrix ι_x ι_x ℝ) (B : Matrix ι_x ι_y ℝ)
    (C : Matrix ι_y ι_x ℝ) (D : Matrix ι_y ι_y ℝ) :
    ‖Matrix.fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let v_x : EuclideanSpace ℝ ι_x := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
  let v_y : EuclideanSpace ℝ ι_y := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
  have hv : v = blockVec v_x v_y := by ext (i | j) <;> rfl
  have hv_x : ‖v_x‖ ≤ ‖v‖ := by rw [hv]; exact norm_fst_le_norm_blockVec v_x v_y
  have hv_y : ‖v_y‖ ≤ ‖v‖ := by rw [hv]; exact norm_snd_le_norm_blockVec v_x v_y
  have h1 : ‖A.toEuclideanLin v_x + B.toEuclideanLin v_y‖ ≤ ‖A‖ * ‖v‖ + ‖B‖ * ‖v‖ := by
    calc ‖A.toEuclideanLin v_x + B.toEuclideanLin v_y‖
        ≤ ‖A.toEuclideanLin v_x‖ + ‖B.toEuclideanLin v_y‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖v_x‖ + ‖B‖ * ‖v_y‖ :=
          add_le_add (A.l2_opNorm_mulVec v_x) (B.l2_opNorm_mulVec v_y)
      _ ≤ ‖A‖ * ‖v‖ + ‖B‖ * ‖v‖ := by gcongr
  have h2 : ‖C.toEuclideanLin v_x + D.toEuclideanLin v_y‖ ≤ ‖C‖ * ‖v‖ + ‖D‖ * ‖v‖ := by
    calc ‖C.toEuclideanLin v_x + D.toEuclideanLin v_y‖
        ≤ ‖C.toEuclideanLin v_x‖ + ‖D.toEuclideanLin v_y‖ := norm_add_le _ _
      _ ≤ ‖C‖ * ‖v_x‖ + ‖D‖ * ‖v_y‖ :=
          add_le_add (C.l2_opNorm_mulVec v_x) (D.l2_opNorm_mulVec v_y)
      _ ≤ ‖C‖ * ‖v‖ + ‖D‖ * ‖v‖ := by gcongr
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks A B C D) v‖
      = ‖(Matrix.fromBlocks A B C D).toEuclideanLin (blockVec v_x v_y)‖ := by
        conv_lhs => rw [hv]
        rw [Matrix.toEuclideanCLM_apply]
    _ = ‖blockVec (A.toEuclideanLin v_x + B.toEuclideanLin v_y)
          (C.toEuclideanLin v_x + D.toEuclideanLin v_y)‖ := by
        rw [fromBlocks_toEuclideanLin_blockVec]
    _ ≤ ‖A.toEuclideanLin v_x + B.toEuclideanLin v_y‖ +
          ‖C.toEuclideanLin v_x + D.toEuclideanLin v_y‖ := norm_blockVec_le_add _ _
    _ ≤ (‖A‖ * ‖v‖ + ‖B‖ * ‖v‖) + (‖C‖ * ‖v‖ + ‖D‖ * ‖v‖) := add_le_add h1 h2
    _ = (‖A‖ + ‖B‖ + ‖C‖ + ‖D‖) * ‖v‖ := by ring

/-- Operator-norm bound `‖T⁻¹ S⁻¹‖ ≤ 2 + ‖U‖ + ‖X‖ + ‖U‖ * ‖X‖`. -/
theorem l2_opNorm_riccatiTransformInv_mul_sylvesterTransformInv_le
    [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) :
    ‖riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X‖ ≤
      2 + ‖U‖ + ‖X‖ + ‖U‖ * ‖X‖ := by
  rw [riccatiTransformInv_mul_sylvesterTransformInv]
  refine (l2_opNorm_fromBlocks_le _ _ _ _).trans ?_
  have h1 : ‖1 + U * X‖ ≤ 1 + ‖U‖ * ‖X‖ :=
    (norm_add_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le (Matrix.l2_opNorm_mul U X))
  have h2 : ‖-U‖ = ‖U‖ := norm_neg U
  have h3 : ‖-X‖ = ‖X‖ := norm_neg X
  have h4 : ‖(1 : Matrix ι_y ι_y ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  linarith

/-- Operator-norm bound `‖S T‖ ≤ 2 + ‖U‖ + ‖X‖ + ‖X‖ * ‖U‖`. -/
theorem l2_opNorm_sylvesterTransform_mul_riccatiTransform_le
    [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) :
    ‖sylvesterTransformMatrix X * riccatiTransformMatrix U‖ ≤
      2 + ‖U‖ + ‖X‖ + ‖X‖ * ‖U‖ := by
  rw [sylvesterTransform_mul_riccatiTransform]
  refine (l2_opNorm_fromBlocks_le _ _ _ _).trans ?_
  have h1 : ‖(1 : Matrix ι_x ι_x ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have h2 : ‖X * U + 1‖ ≤ ‖X‖ * ‖U‖ + 1 :=
    (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul X U) Matrix.l2_opNorm_one_le)
  linarith

/-- Unwrapping bound (`bias.tex:24`): if `s = S T b` in block coordinates, then
`max ‖b_x‖ ‖b_y‖ ≤ ‖T⁻¹ S⁻¹‖ * (‖s_x‖ + ‖s_y‖)`. -/
theorem max_norm_le_l2_opNorm_inv_mul_add_transformed
    [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ)
    (b_x s_x : EuclideanSpace ℝ ι_x) (b_y s_y : EuclideanSpace ℝ ι_y)
    (hs : blockVec s_x s_y =
      (sylvesterTransformMatrix X * riccatiTransformMatrix U).toEuclideanLin (blockVec b_x b_y)) :
    max ‖b_x‖ ‖b_y‖ ≤
      ‖riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X‖ * (‖s_x‖ + ‖s_y‖) := by
  have hb : blockVec b_x b_y =
      (riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X).toEuclideanLin
        (blockVec s_x s_y) := by
    rw [hs, ← Matrix.mul_toEuclideanLin_apply]
    have hinv :
        (riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X) *
          (sylvesterTransformMatrix X * riccatiTransformMatrix U) = 1 := by
      calc (riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X) *
            (sylvesterTransformMatrix X * riccatiTransformMatrix U)
          = riccatiTransformInvMatrix U *
              (sylvesterTransformInvMatrix X * sylvesterTransformMatrix X) *
              riccatiTransformMatrix U := by simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [sylvesterTransformInvMatrix_mul, Matrix.mul_one, riccatiTransformInvMatrix_mul]
    rw [hinv, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  calc max ‖b_x‖ ‖b_y‖ ≤ ‖blockVec b_x b_y‖ := max_norm_le_norm_blockVec b_x b_y
    _ = ‖(riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X).toEuclideanLin
          (blockVec s_x s_y)‖ := by rw [hb]
    _ ≤ ‖riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X‖ * ‖blockVec s_x s_y‖ := by
        rw [← Matrix.toEuclideanCLM_apply]
        refine ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X)).le_opNorm
            (blockVec s_x s_y)).trans ?_
        rw [Matrix.l2_opNorm_toEuclideanCLM]
    _ ≤ ‖riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X‖ * (‖s_x‖ + ‖s_y‖) :=
        mul_le_mul_of_nonneg_left (norm_blockVec_le_add s_x s_y) (norm_nonneg _)

end BlockDiagonalization

/-! ### 4. Counterexample to Un-halved Threshold `sylvesterEps2Paper` (Erratum 1) -/

section Erratum1Counterexample

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ = |M 0 0| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_) ?_
  · have hv : ‖v‖ = |v.ofLp 0| := by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    have hMv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M v‖ = |M 0 0 * v.ofLp 0| := by
      simp [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [hMv, hv, abs_mul]
  · let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hMe : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M e‖ = |M 0 0| := by
      simp [e, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm e
    rwa [he, mul_one, hMe] at h

/-- **Erratum 1 Counterexample**: under all hypotheses of Lemma 4 with the un-halved threshold
`sylvesterEps2Paper` printed in `lemmas.tex:402` (`1 × 1` matrices `J_{xx} = 1`, `J_{xy} = 0`,
`J_{yx} = 1`, `J_{yy} = 2`, `R_U = 1/2`, `U = 0`, `\varepsilon = 3/10`), `-J_{xx}` and
`-(J_{yy} - J_{yx} J_{xx}^{-1} J_{xy})` are Hurwitz stable and `\varepsilon` is strictly below
`riccatiEps0`, `riccatiEps1`, `sylvesterEps2Paper`, and `sylvesterEps3`, yet the unique Sylvester
solution `X = -3/4` satisfies `‖X‖ = 3/4 > 3/5 = \varepsilon R_X`. -/
theorem sylvesterEps2Paper_counterexample :
    let J_xx : Matrix (Fin 1) (Fin 1) ℝ := 1
    let J_xy : Matrix (Fin 1) (Fin 1) ℝ := 0
    let J_yx : Matrix (Fin 1) (Fin 1) ℝ := 1
    let J_yy : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let R_U : ℝ := 1 / 2
    let ε : ℝ := 3 / 10
    let U : Matrix (Fin 1) (Fin 1) ℝ := 0
    (-J_xx).IsHurwitzStable ∧
      (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable ∧
      0 < R_U ∧ 0 < ε ∧
      U ∈ Metric.closedBall (riccatiInit J_xx J_xy) R_U ∧
      IsRiccatiSolution ε J_xx J_xy J_yx J_yy U ∧
      ε < riccatiEps0 J_xx J_xy J_yx J_yy R_U ∧
      ε < riccatiEps1 J_xx J_xy J_yx J_yy R_U ∧
      ε < sylvesterEps2Paper J_xx J_xy J_yx J_yy R_U ∧
      ε < sylvesterEps3 J_xx J_xy J_yx J_yy R_U ∧
      ¬ ∃ X ∈ Metric.closedBall (0 : Matrix (Fin 1) (Fin 1) ℝ)
          (ε * sylvesterRadius J_xx J_yx),
          IsSylvesterSolution ε J_xx J_yx J_yy U X := by
  dsimp only
  have h1_inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := inv_one
  have hinit : riccatiInit (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    simp [riccatiInit_def]
  have hn1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by rw [l2_opNorm_fin1]; norm_num
  have hn0 : ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 0 := norm_zero
  have hn2 : ‖((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))‖ = 2 := by
    rw [l2_opNorm_fin1, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]; norm_num
  have hhurw1 : (-(1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hhurw2 :
      (-(((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) - 1 * 1⁻¹ * 0)).IsHurwitzStable := by
    have heq : -(((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) - 1 * 1⁻¹ * 0) =
        (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [heq]
    exact (Matrix.isHurwitzStable_smul_one_iff (-2)).mpr (by norm_num)
  refine ⟨hhurw1, hhurw2, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinit]; exact Metric.mem_closedBall_self (by norm_num)
  · simp [isRiccatiSolution_iff]
  · rw [riccatiEps0_def, h1_inv, hinit, hn1, hn0, hn2]; norm_num
  · rw [riccatiEps1_def, h1_inv, hinit, hn1, hn0, hn2]; norm_num
  · rw [sylvesterEps2Paper_def, h1_inv, hinit, hn1, hn0, hn2]; norm_num
  · rw [sylvesterEps3_def, h1_inv, hinit, hn1, hn0, hn2]; norm_num
  · rintro ⟨X, hX_ball, hX_sol⟩
    rw [Metric.mem_closedBall, dist_zero_right, l2_opNorm_fin1, sylvesterRadius_def,
      h1_inv, hn1] at hX_ball
    rw [isSylvesterSolution_iff] at hX_sol
    have hent := congrFun (congrFun hX_sol 0) 0
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.zero_apply, smul_eq_mul] at hent
    have hXval : X 0 0 = -3 / 4 := by linarith
    rw [hXval] at hX_ball
    norm_num at hX_ball

end Erratum1Counterexample

end Papers.arxiv_2609_20409
