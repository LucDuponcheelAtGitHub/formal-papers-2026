module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OptimalSubalgebra
public import Papers.arxiv_2607_02534.LieAlgebras

import Papers.arxiv_2607_02534.OptimalSystemSolvers

/-!
# Optimal One-Dimensional and Subalgebra Systems for All Six Admitted Algebras

This module instantiates the generic solvers from `OptimalSystemSolvers.lean` on the six admitted
Lie algebras `algG1_1`..`algG23` from `LieAlgebras.lean`, proving both
`LieAlgebra.IsOptimalOneDimSystem` and `LieSubalgebra.IsOptimalSubalgebraSystem` for each algebra
under repaired generic parameter exclusions, together with Lean counterexamples for every
discrepancy in Section 3 of Manjit Singh and Radhika (`arXiv:2607.02534`).

## Main declarations

* `Papers.arxiv_2607_02534.optVec1_1`, `optAlg1_1`, `isOptimalOneDim_G1_1`,
  `isOptimalSubalgebra_G1_1`.
* `Papers.arxiv_2607_02534.optVec21Repaired`, `optAlg21Repaired`, `isOptimalOneDim_G2_1`,
  `isOptimalSubalgebra_G2_1`.
* `Papers.arxiv_2607_02534.optVec1_2`, `optAlg1_2`, `isOptimalOneDim_G1_2`,
  `isOptimalSubalgebra_G1_2`.
* `Papers.arxiv_2607_02534.optVec22Repaired`, `optAlg22Repaired`, `isOptimalOneDim_G2_2`,
  `isOptimalSubalgebra_G2_2`.
* `Papers.arxiv_2607_02534.optVec13Repaired`, `optAlg13Repaired`, `isOptimalOneDim_G1_3`,
  `isOptimalSubalgebra_G1_3`.
* `Papers.arxiv_2607_02534.optVec23Repaired`, `optAlg23Repaired`, `isOptimalOneDim_G2_3`,
  `isOptimalSubalgebra_G2_3`.
* `Papers.arxiv_2607_02534.not_isOptimal_printedO1_1_at_q_eq_2p`,
  `not_isOptimal_printedO2_1`, `printedO2_2_alpha_zero_redundant`,
  `not_isOptimal_printedO2_2_at_p_eq_neg_one`, `not_isOptimal_printedO1_3`,
  `not_isOptimal_printedO1_3_at_p_eq_q`, `not_isOptimal_printedO2_3`.

## Source correspondence

* `main.tex` (`arXiv:2607.02534`, Section 3):
  - `O^(1)_1` (`main.tex:910-918`): `optVec1_1`, `isOptimalOneDim_G1_1`.
  - `O^(2)_1` (`main.tex:936-950`): `optVec21Repaired`, `isOptimalOneDim_G2_1`.
  - `O^(1)_2` (`main.tex:962-970`): `optVec1_2`, `isOptimalOneDim_G1_2`.
  - `O^(2)_2` (`main.tex:983-996`): `optVec22Repaired`, `isOptimalOneDim_G2_2`.
  - `O^(1)_3` (`main.tex:1015-1029`): `optVec13Repaired`, `isOptimalOneDim_G1_3`.
  - `O^(2)_3` (`main.tex:1046-1071`): `optVec23Repaired`, `isOptimalOneDim_G2_3`.

## Formalization Notes

* `O^(1)_1` omits `q ≠ 2p` (`not_isOptimal_printedO1_1_at_q_eq_2p`).
* `O^(2)_1` restricts the 3-component class to `±1` coefficients and omits `q ≠ 2p`
  (`not_isOptimal_printedO2_1`).
* `O^(2)_2` allows `α = 0` (colliding with `⟨∂_t⟩` and `⟨∂_t + ε ∂_w⟩`) and omits `p ≠ 0, -1`
  (`printedO2_2_alpha_zero_redundant`, `not_isOptimal_printedO2_2_at_p_eq_neg_one`).
* `O^(1)_3` restricts the 3-component class to `±1` coefficients and omits `p ≠ q`
  (`not_isOptimal_printedO1_3`, `not_isOptimal_printedO1_3_at_p_eq_q`).
* `O^(2)_3` misses `[∂_z, z ∂_w] = ∂_w`, retains conjugate subalgebras such as `⟨∂_z + ∂_w⟩`
  and `⟨∂_z⟩`, allows `α = 0`, and omits `p ≠ q` (`not_isOptimal_printedO2_3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

open Module

/-! ### 1. Adjoint Weights and Bracket Verification Helpers -/
section BracketSetup

/-- Adjoint weights of `X^(1)` on `(X^(1), ∂_t, ∂_w)` in `g^(1)_1`. -/
def weightsG1_1 (p q : ℝ) : Fin 3 → ℝ := ![0, (p + q) / 3, p]

/-- Adjoint weights of `X^(1)` on `(X^(1), ∂_t, ∂_z, ∂_w)` in `g^(2)_1`. -/
def weightsG2_1 (p q : ℝ) : Fin 4 → ℝ := ![0, (p + q) / 3, (2 * q - p) / 3, p]

/-- Adjoint weights of `X^(2)` on `(X^(2), ∂_t, ∂_w)` in `g^(1)_2`. -/
def weightsG1_2 (p : ℝ) : Fin 3 → ℝ := ![0, p, p + 1]

/-- Adjoint weights of `X^(2)` on `(X^(2), ∂_t, ∂_z, ∂_w)` in `g^(2)_2`. -/
def weightsG2_2 (p : ℝ) : Fin 4 → ℝ := ![0, p, p, p + 1]

/-- Adjoint weights of `X^(3)` on `(X^(3), ∂_t, ∂_w, z ∂_w)` in `g^(1)_3`. -/
def weightsG13 (p q : ℝ) : Fin 4 → ℝ := ![0, p, p + q, q]

/-- Adjoint weights of `X^(3)` on `(X^(3), ∂_t, ∂_z, ∂_w, z ∂_w)` in `g^(2)_3`. -/
def weightsG23 (p q : ℝ) : Fin 5 → ℝ := ![0, p, p, p + q, q]

lemma g1_1_br0 (p q : ℝ) (i : Fin 3) :
    ⁅basisG1_1 p q 0, basisG1_1 p q i⁆ = -(weightsG1_1 p q i) • basisG1_1 p q i := by
  apply Subtype.ext; simp only [LieSubalgebra.coe_bracket, SetLike.val_smul, basisG1_1_apply]
  fin_cases i
  · simp [weightsG1_1]
  · simp [weightsG1_1, lie_vfX1_vfT]
  · simp [weightsG1_1, lie_vfX1_vfW]

private lemma lie_eq_zero_symm {V₁ V₂ : SmoothVecField4} (h : ⁅V₁, V₂⁆ = 0) : ⁅V₂, V₁⁆ = 0 := by
  rw [← lie_skew, h, neg_zero]

@[simp] private lemma lie_vfW_vfT : ⁅vfW, vfT⁆ = 0 := lie_eq_zero_symm lie_vfT_vfW
@[simp] private lemma lie_vfZ_vfT : ⁅vfZ, vfT⁆ = 0 := lie_eq_zero_symm lie_vfT_vfZ
@[simp] private lemma lie_vfW_vfZ : ⁅vfW, vfZ⁆ = 0 := lie_eq_zero_symm lie_vfZ_vfW
@[simp] private lemma lie_vfZW_vfT : ⁅vfZW, vfT⁆ = 0 := lie_eq_zero_symm lie_vfT_vfZW
@[simp] private lemma lie_vfZW_vfW : ⁅vfZW, vfW⁆ = 0 := lie_eq_zero_symm lie_vfW_vfZW

lemma g1_1_br_nil (p q : ℝ) (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) :
    ⁅basisG1_1 p q i, basisG1_1 p q j⁆ = 0 := by
  apply Subtype.ext
  simp only [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, basisG1_1_apply]
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢

lemma g2_1_br0 (p q : ℝ) (i : Fin 4) :
    ⁅basisG2_1 p q 0, basisG2_1 p q i⁆ = -(weightsG2_1 p q i) • basisG2_1 p q i := by
  apply Subtype.ext; simp only [LieSubalgebra.coe_bracket, SetLike.val_smul, basisG2_1_apply]
  fin_cases i
  · simp [weightsG2_1]
  · simp [weightsG2_1, lie_vfX1_vfT]
  · simp [weightsG2_1, lie_vfX1_vfZ]
  · simp [weightsG2_1, lie_vfX1_vfW]

lemma g2_1_br_nil (p q : ℝ) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
    ⁅basisG2_1 p q i, basisG2_1 p q j⁆ = 0 := by
  apply Subtype.ext
  simp only [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, basisG2_1_apply]
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢

lemma g1_2_br0 (p : ℝ) (i : Fin 3) :
    ⁅basisG1_2 p 0, basisG1_2 p i⁆ = -(weightsG1_2 p i) • basisG1_2 p i := by
  apply Subtype.ext; simp only [LieSubalgebra.coe_bracket, SetLike.val_smul, basisG1_2_apply]
  fin_cases i
  · simp [weightsG1_2]
  · simp [weightsG1_2, lie_vfX2_vfT]
  · simp [weightsG1_2, lie_vfX2_vfW]

lemma g1_2_br_nil (p : ℝ) (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) :
    ⁅basisG1_2 p i, basisG1_2 p j⁆ = 0 := by
  apply Subtype.ext
  simp only [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, basisG1_2_apply]
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢

lemma g2_2_br0 (p : ℝ) (i : Fin 4) :
    ⁅basisG2_2 p 0, basisG2_2 p i⁆ = -(weightsG2_2 p i) • basisG2_2 p i := by
  apply Subtype.ext; simp only [LieSubalgebra.coe_bracket, SetLike.val_smul, basisG2_2_apply]
  fin_cases i
  · simp [weightsG2_2]
  · simp [weightsG2_2, lie_vfX2_vfT]
  · simp [weightsG2_2, lie_vfX2_vfZ]
  · simp [weightsG2_2, lie_vfX2_vfW]

lemma g2_2_br_nil (p : ℝ) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
    ⁅basisG2_2 p i, basisG2_2 p j⁆ = 0 := by
  apply Subtype.ext
  simp only [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, basisG2_2_apply]
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢

lemma g1_3_br0 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) (i : Fin 4) :
    ⁅basisG13 p q n hpqn 0, basisG13 p q n hpqn i⁆ =
      -(weightsG13 p q i) • basisG13 p q n hpqn i := by
  apply Subtype.ext; simp only [LieSubalgebra.coe_bracket, SetLike.val_smul, basisG1_3_apply]
  fin_cases i
  · simp [weightsG13]
  · simp [weightsG13, lie_vfX3_vfT]
  · simp [weightsG13, lie_vfX3_vfW]
  · simp [weightsG13, lie_vfX3_vfZW]

lemma g1_3_br_nil (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) :
    ⁅basisG13 p q n hpqn i, basisG13 p q n hpqn j⁆ = 0 := by
  apply Subtype.ext
  simp only [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, basisG1_3_apply]
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢

lemma g2_3_br0 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) (i : Fin 5) :
    ⁅basisG23 p q n hpqn 0, basisG23 p q n hpqn i⁆ =
      -(weightsG23 p q i) • basisG23 p q n hpqn i := by
  apply Subtype.ext; simp only [LieSubalgebra.coe_bracket, SetLike.val_smul, basisG2_3_apply]
  fin_cases i
  · simp [weightsG23]
  · simp [weightsG23, lie_vfX3_vfT]
  · simp [weightsG23, lie_vfX3_vfZ]
  · simp [weightsG23, lie_vfX3_vfW]
  · simp [weightsG23, lie_vfX3_vfZW]

lemma g2_3_br24 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) :
    ⁅basisG23 p q n hpqn 2, basisG23 p q n hpqn 4⁆ = basisG23 p q n hpqn 3 := by
  apply Subtype.ext; simp [basisG2_3_apply, lie_vfZ_vfZW]

lemma g2_3_br_nil (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) (i j : Fin 5)
    (hi : i ≠ 0) (hj : j ≠ 0) (h24 : ¬(i = 2 ∧ j = 4)) (h42 : ¬(i = 4 ∧ j = 2)) :
    ⁅basisG23 p q n hpqn i, basisG23 p q n hpqn j⁆ = 0 := by
  apply Subtype.ext
  simp only [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, basisG2_3_apply]
  fin_cases i <;> fin_cases j <;> simp at hi hj h24 h42 ⊢

end BracketSetup

/-! ### 2. Inner Automorphism Groups and Repaired Optimal Systems -/
section RepairedOptimalSystems

/-- Inner automorphism group `Int(g^(1)_1)`. -/
def innerAutG1_1 (p q : ℝ) : Set (↥(algG1_1 p q) ≃ₗ⁅ℝ⁆ ↥(algG1_1 p q)) :=
  innerAutGroup (basisG1_1 p q) (weightsG1_1 p q)
    (hw_of_abelian_nil _ _ (by decide) rfl (g1_1_br0 p q) (g1_1_br_nil p q))

/-- Optimal 1-dimensional representative set `O^(1)_1` for `algG1_1 p q`. -/
def optVec1_1 (p q : ℝ) : Set ↥(algG1_1 p q) :=
  {basisG1_1 p q 0, basisG1_1 p q 1, basisG1_1 p q 2,
    basisG1_1 p q 1 + basisG1_1 p q 2, basisG1_1 p q 1 - basisG1_1 p q 2}

/-- Optimal 1-dimensional Lie subalgebra system for `algG1_1 p q`. -/
def optAlg1_1 (p q : ℝ) : Set (LieSubalgebra ℝ ↥(algG1_1 p q)) :=
  LieAlgebra.oneDimSubalgebra ℝ '' optVec1_1 p q

/-- `optVec1_1 p q` is a 1-dimensional optimal system of `algG1_1 p q` for `p ≠ 0`, `p + q ≠ 0`,
and `q ≠ 2 * p`. -/
theorem isOptimalOneDim_G1_1 (p q : ℝ) (hp : p ≠ 0) (hpq : p + q ≠ 0) (hq2p : q ≠ 2 * p) :
    LieAlgebra.IsOptimalOneDimSystem (innerAutG1_1 p q) (optVec1_1 p q) :=
  isOptimalOneDimSystem_fin3_distinct (basisG1_1 p q) (weightsG1_1 p q) rfl
    (g1_1_br0 p q) (g1_1_br_nil p q)
    (div_ne_zero hpq (by norm_num)) hp
    (fun h ↦ hq2p (by change (p + q) / 3 = p at h; linarith))

/-- `optAlg1_1 p q` is an optimal subalgebra system among 1-dimensional subalgebras of
`algG1_1 p q` for `p ≠ 0`, `p + q ≠ 0`, and `q ≠ 2 * p`. -/
theorem isOptimalSubalgebra_G1_1 (p q : ℝ) (hp : p ≠ 0) (hpq : p + q ≠ 0) (hq2p : q ≠ 2 * p) :
    LieSubalgebra.IsOptimalSubalgebraSystem (innerAutG1_1 p q)
      (LieAlgebra.oneDimSubalgebras ℝ ↥(algG1_1 p q)) (optAlg1_1 p q) :=
  (isOptimalOneDim_G1_1 p q hp hpq hq2p).isOptimalSubalgebraSystem
    (isAutSubgroup_innerAutGroup _ _ _).refl_mem

/-- Inner automorphism group `Int(g^(2)_1)`. -/
def innerAutG2_1 (p q : ℝ) : Set (↥(algG2_1 p q) ≃ₗ⁅ℝ⁆ ↥(algG2_1 p q)) :=
  innerAutGroup (basisG2_1 p q) (weightsG2_1 p q)
    (hw_of_abelian_nil _ _ (by decide) rfl (g2_1_br0 p q) (g2_1_br_nil p q))

/-- Repaired optimal 1-dimensional representative set `O^(2)_1` for `algG2_1 p q`. -/
def optVec21Repaired (p q : ℝ) : Set ↥(algG2_1 p q) := optVecFin4Distinct (basisG2_1 p q)

/-- Repaired optimal 1-dimensional Lie subalgebra system for `algG2_1 p q`. -/
def optAlg21Repaired (p q : ℝ) : Set (LieSubalgebra ℝ ↥(algG2_1 p q)) :=
  LieAlgebra.oneDimSubalgebra ℝ '' optVec21Repaired p q

/-- `optVec21Repaired p q` is a 1-dimensional optimal system of `algG2_1 p q` for `p ≠ 0`,
`p + q ≠ 0`, `2 * q - p ≠ 0`, and `q ≠ 2 * p`. -/
theorem isOptimalOneDim_G2_1 (p q : ℝ) (hp : p ≠ 0) (hpq : p + q ≠ 0)
    (h2qp : 2 * q - p ≠ 0) (hq2p : q ≠ 2 * p) :
    LieAlgebra.IsOptimalOneDimSystem (innerAutG2_1 p q) (optVec21Repaired p q) :=
  isOptimalOneDimSystem_fin4_distinct (basisG2_1 p q) (weightsG2_1 p q) rfl
    (g2_1_br0 p q) (g2_1_br_nil p q)
    (div_ne_zero hpq (by norm_num))
    (div_ne_zero h2qp (by norm_num))
    hp
    (fun h ↦ hq2p (by change (p + q) / 3 = (2 * q - p) / 3 at h; linarith))
    (fun h ↦ hq2p (by change (p + q) / 3 = p at h; linarith))
    (fun h ↦ hq2p (by change (2 * q - p) / 3 = p at h; linarith))

/-- `optAlg21Repaired p q` is an optimal subalgebra system of `algG2_1 p q`. -/
theorem isOptimalSubalgebra_G2_1 (p q : ℝ) (hp : p ≠ 0) (hpq : p + q ≠ 0)
    (h2qp : 2 * q - p ≠ 0) (hq2p : q ≠ 2 * p) :
    LieSubalgebra.IsOptimalSubalgebraSystem (innerAutG2_1 p q)
      (LieAlgebra.oneDimSubalgebras ℝ ↥(algG2_1 p q)) (optAlg21Repaired p q) :=
  (isOptimalOneDim_G2_1 p q hp hpq h2qp hq2p).isOptimalSubalgebraSystem
    (isAutSubgroup_innerAutGroup _ _ _).refl_mem

/-- Inner automorphism group `Int(g^(1)_2)`. -/
def innerAutG1_2 (p : ℝ) : Set (↥(algG1_2 p) ≃ₗ⁅ℝ⁆ ↥(algG1_2 p)) :=
  innerAutGroup (basisG1_2 p) (weightsG1_2 p)
    (hw_of_abelian_nil _ _ (by decide) rfl (g1_2_br0 p) (g1_2_br_nil p))

/-- Optimal 1-dimensional representative set `O^(1)_2` for `algG1_2 p`. -/
def optVec1_2 (p : ℝ) : Set ↥(algG1_2 p) :=
  {basisG1_2 p 0, basisG1_2 p 1, basisG1_2 p 2,
    basisG1_2 p 1 + basisG1_2 p 2, basisG1_2 p 1 - basisG1_2 p 2}

/-- Optimal 1-dimensional Lie subalgebra system for `algG1_2 p`. -/
def optAlg1_2 (p : ℝ) : Set (LieSubalgebra ℝ ↥(algG1_2 p)) :=
  LieAlgebra.oneDimSubalgebra ℝ '' optVec1_2 p

/-- `optVec1_2 p` is a 1-dimensional optimal system of `algG1_2 p` for `p ≠ 0` and `p + 1 ≠ 0`. -/
theorem isOptimalOneDim_G1_2 (p : ℝ) (hp : p ≠ 0) (hp1 : p + 1 ≠ 0) :
    LieAlgebra.IsOptimalOneDimSystem (innerAutG1_2 p) (optVec1_2 p) :=
  isOptimalOneDimSystem_fin3_distinct (basisG1_2 p) (weightsG1_2 p) rfl
    (g1_2_br0 p) (g1_2_br_nil p) hp hp1 (by simp [weightsG1_2])

/-- `optAlg1_2 p` is an optimal subalgebra system of `algG1_2 p` for `p ≠ 0` and `p + 1 ≠ 0`. -/
theorem isOptimalSubalgebra_G1_2 (p : ℝ) (hp : p ≠ 0) (hp1 : p + 1 ≠ 0) :
    LieSubalgebra.IsOptimalSubalgebraSystem (innerAutG1_2 p)
      (LieAlgebra.oneDimSubalgebras ℝ ↥(algG1_2 p)) (optAlg1_2 p) :=
  (isOptimalOneDim_G1_2 p hp hp1).isOptimalSubalgebraSystem
    (isAutSubgroup_innerAutGroup _ _ _).refl_mem

/-- Inner automorphism group `Int(g^(2)_2)`. -/
def innerAutG2_2 (p : ℝ) : Set (↥(algG2_2 p) ≃ₗ⁅ℝ⁆ ↥(algG2_2 p)) :=
  innerAutGroup (basisG2_2 p) (weightsG2_2 p)
    (hw_of_abelian_nil _ _ (by decide) rfl (g2_2_br0 p) (g2_2_br_nil p))

/-- Repaired optimal 1-dimensional representative set `O^(2)_2` for `algG2_2 p` (`α ≠ 0`). -/
def optVec22Repaired (p : ℝ) : Set ↥(algG2_2 p) := optVecFin4Equal12 (basisG2_2 p)

/-- Repaired optimal 1-dimensional Lie subalgebra system for `algG2_2 p`. -/
def optAlg22Repaired (p : ℝ) : Set (LieSubalgebra ℝ ↥(algG2_2 p)) :=
  LieAlgebra.oneDimSubalgebra ℝ '' optVec22Repaired p

/-- `optVec22Repaired p` is a 1-dimensional optimal system of `algG2_2 p` for `p ≠ 0` and
`p + 1 ≠ 0`. -/
theorem isOptimalOneDim_G2_2 (p : ℝ) (hp : p ≠ 0) (hp1 : p + 1 ≠ 0) :
    LieAlgebra.IsOptimalOneDimSystem (innerAutG2_2 p) (optVec22Repaired p) :=
  isOptimalOneDimSystem_fin4_eq12 (basisG2_2 p) (weightsG2_2 p) rfl
    (g2_2_br0 p) (g2_2_br_nil p) hp hp1 rfl (by simp [weightsG2_2])

/-- `optAlg22Repaired p` is an optimal subalgebra system of `algG2_2 p`. -/
theorem isOptimalSubalgebra_G2_2 (p : ℝ) (hp : p ≠ 0) (hp1 : p + 1 ≠ 0) :
    LieSubalgebra.IsOptimalSubalgebraSystem (innerAutG2_2 p)
      (LieAlgebra.oneDimSubalgebras ℝ ↥(algG2_2 p)) (optAlg22Repaired p) :=
  (isOptimalOneDim_G2_2 p hp hp1).isOptimalSubalgebraSystem
    (isAutSubgroup_innerAutGroup _ _ _).refl_mem

/-- Inner automorphism group `Int(g^(1)_3)`. -/
def innerAutG13 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) :
    Set (↥(algG13 p q n) ≃ₗ⁅ℝ⁆ ↥(algG13 p q n)) :=
  innerAutGroup (basisG13 p q n hpqn) (weightsG13 p q)
    (hw_of_abelian_nil _ _ (by decide) rfl (g1_3_br0 p q n hpqn) (g1_3_br_nil p q n hpqn))

/-- Repaired optimal 1-dimensional representative set `O^(1)_3` for `algG13 p q n`. -/
def optVec13Repaired (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) : Set ↥(algG13 p q n) :=
  optVecFin4Distinct (basisG13 p q n hpqn)

/-- Repaired optimal 1-dimensional Lie subalgebra system for `algG13 p q n`. -/
def optAlg13Repaired (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) :
    Set (LieSubalgebra ℝ ↥(algG13 p q n)) :=
  LieAlgebra.oneDimSubalgebra ℝ '' optVec13Repaired p q n hpqn

/-- `optVec13Repaired` is a 1-dimensional optimal system of `algG13 p q n` for `p ≠ 0`,
`q ≠ 0`, `p + q ≠ 0`, and `p ≠ q`. -/
theorem isOptimalOneDim_G1_3 (p q n : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0)
    (hneq : p ≠ q) :
    LieAlgebra.IsOptimalOneDimSystem (innerAutG13 p q n (.inl hp))
      (optVec13Repaired p q n (.inl hp)) :=
  isOptimalOneDimSystem_fin4_distinct (basisG13 p q n (.inl hp)) (weightsG13 p q) rfl
    (g1_3_br0 p q n (.inl hp)) (g1_3_br_nil p q n (.inl hp))
    hp hpq hq
    (fun h ↦ hq (by change p = p + q at h; linarith))
    hneq
    (fun h ↦ hp (by change p + q = q at h; linarith))

/-- `optAlg13Repaired` is an optimal subalgebra system of `algG13 p q n`. -/
theorem isOptimalSubalgebra_G1_3 (p q n : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0)
    (hneq : p ≠ q) :
    LieSubalgebra.IsOptimalSubalgebraSystem (innerAutG13 p q n (.inl hp))
      (LieAlgebra.oneDimSubalgebras ℝ ↥(algG13 p q n)) (optAlg13Repaired p q n (.inl hp)) :=
  (isOptimalOneDim_G1_3 p q n hp hq hpq hneq).isOptimalSubalgebraSystem
    (isAutSubgroup_innerAutGroup _ _ _).refl_mem

/-- Inner automorphism group `Int(g^(2)_3)`. -/
def innerAutG23 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) :
    Set (↥(algG23 p q n) ≃ₗ⁅ℝ⁆ ↥(algG23 p q n)) :=
  innerAutGroup (basisG23 p q n hpqn) (weightsG23 p q)
    (hw_of_g23 _ _ rfl rfl
      (g2_3_br0 p q n hpqn) (g2_3_br24 p q n hpqn) (g2_3_br_nil p q n hpqn))

/-- Repaired optimal 1-dimensional representative set `O^(2)_3` for `algG23 p q n`. -/
def optVec23Repaired (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) : Set ↥(algG23 p q n) :=
  optVecFin5G23 (basisG23 p q n hpqn)

/-- Repaired optimal 1-dimensional Lie subalgebra system for `algG23 p q n`. -/
def optAlg23Repaired (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) :
    Set (LieSubalgebra ℝ ↥(algG23 p q n)) :=
  LieAlgebra.oneDimSubalgebra ℝ '' optVec23Repaired p q n hpqn

/-- `optVec23Repaired` is a 1-dimensional optimal system of `algG23 p q n` for `p ≠ 0`,
`q ≠ 0`, `p + q ≠ 0`, and `p ≠ q`. -/
theorem isOptimalOneDim_G2_3 (p q n : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0)
    (hneq : p ≠ q) :
    LieAlgebra.IsOptimalOneDimSystem (innerAutG23 p q n (.inl hp))
      (optVec23Repaired p q n (.inl hp)) :=
  isOptimalOneDimSystem_fin5_g23 (basisG23 p q n (.inl hp)) (weightsG23 p q) rfl rfl
    (g2_3_br0 p q n (.inl hp)) (g2_3_br24 p q n (.inl hp)) (g2_3_br_nil p q n (.inl hp))
    hp hq rfl hneq hpq

/-- `optAlg23Repaired` is an optimal subalgebra system of `algG23 p q n`. -/
theorem isOptimalSubalgebra_G2_3 (p q n : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0)
    (hneq : p ≠ q) :
    LieSubalgebra.IsOptimalSubalgebraSystem (innerAutG23 p q n (.inl hp))
      (LieAlgebra.oneDimSubalgebras ℝ ↥(algG23 p q n)) (optAlg23Repaired p q n (.inl hp)) :=
  (isOptimalOneDim_G2_3 p q n hp hq hpq hneq).isOptimalSubalgebraSystem
    (isAutSubgroup_innerAutGroup _ _ _).refl_mem

end RepairedOptimalSystems

/-! ### 3. Section 3 Printed-List Definitions and Lean Counterexamples -/
section Section3Counterexamples

private lemma abelian_conj_coord_eq {k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin k) ℝ L) (w : Fin k → ℝ) (hk : 0 < k) {ε c : ℝ} {x y : L} {g : L ≃ₗ⁅ℝ⁆ L}
    (hgx : g x = c • y) (hx0 : B.repr x ⟨0, hk⟩ = 0)
    (hgε : ∀ v : L, B.repr v ⟨0, hk⟩ = 0 → ∀ i : Fin k,
      B.repr (g v) i = Real.exp (ε * w i) * B.repr v i) (i : Fin k) :
    Real.exp (ε * w i) * B.repr x i = c * B.repr y i := by
  have hi := congrArg (fun z ↦ B.repr z i) hgx
  rw [hgε _ hx0 i, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
  exact hi

private lemma abelian_conj_coord0_eq {k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin k) ℝ L) (hk : 0 < k) {c : ℝ} {x y : L} {g : L ≃ₗ⁅ℝ⁆ L}
    (hgx : g x = c • y) (hg0 : ∀ v : L, B.repr (g v) ⟨0, hk⟩ = B.repr v ⟨0, hk⟩) :
    B.repr x ⟨0, hk⟩ = c * B.repr y ⟨0, hk⟩ := by
  have h0 := congrArg (fun z ↦ B.repr z ⟨0, hk⟩) hgx
  rw [hg0 _, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
  exact h0

/-- Printed candidate set `O^(2)_1` in Section 3 of `main.tex` (with `±1` coefficients). -/
def printedO2_1 (p q : ℝ) : Set ↥(algG2_1 p q) :=
  let B := basisG2_1 p q
  {B 0, B 1, B 2, B 3, B 1 + B 2, B 1 - B 2, B 1 + B 3, B 1 - B 3, B 2 + B 3, B 2 - B 3,
    B 1 + B 2 + B 3, B 1 + B 2 - B 3, B 1 - B 2 + B 3, B 1 - B 2 - B 3}

/-- Printed candidate set `O^(2)_2` in Section 3 of `main.tex` (allowing `α ∈ ℝ`). -/
def printedO2_2 (p : ℝ) : Set ↥(algG2_2 p) :=
  let B := basisG2_2 p
  { v | v ∈ ({B 0, B 1, B 2, B 3, B 1 + B 3, B 1 - B 3, B 2 + B 3, B 2 - B 3} : Set _) ∨
    (∃ α : ℝ, v = B 1 + α • B 2) ∨
    (∃ α : ℝ, ∃ s ∈ ({1, -1} : Set ℝ), v = B 1 + α • B 2 + s • B 3) }

/-- Printed candidate set `O^(1)_3` in Section 3 of `main.tex` (with `±1` coefficients). -/
def printedO13 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) : Set ↥(algG13 p q n) :=
  let B := basisG13 p q n hpqn
  {B 0, B 1, B 2, B 3, B 1 + B 2, B 1 - B 2, B 1 + B 3, B 1 - B 3, B 2 + B 3, B 2 - B 3,
    B 1 + B 2 + B 3, B 1 + B 2 - B 3, B 1 - B 2 + B 3, B 1 - B 2 - B 3}

/-- Printed candidate set `O^(2)_3` in Section 3 of `main.tex` (retaining `∂_z + ∂_w` and `∂_z`).
-/
def printedO23 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) : Set ↥(algG23 p q n) :=
  let B := basisG23 p q n hpqn
  { v | v ∈ ({B 0, B 1, B 2, B 3, B 4, B 1 + B 3, B 1 - B 3, B 1 + B 4, B 1 - B 4,
        B 2 + B 3, B 2 - B 3, B 2 + B 4, B 2 - B 4, B 3 + B 4, B 3 - B 4} : Set _) ∨
    (∃ α : ℝ, v = B 1 + α • B 2) ∨
    (∃ α : ℝ, ∃ s ∈ ({1, -1} : Set ℝ), v = B 1 + α • B 2 + s • B 3) ∨
    (∃ α : ℝ, ∃ s ∈ ({1, -1} : Set ℝ), v = B 1 + α • B 2 + s • B 4) ∨
    (∃ s₁ ∈ ({1, -1} : Set ℝ), ∃ s₂ ∈ ({1, -1} : Set ℝ), v = B 1 + s₁ • B 3 + s₂ • B 4) ∨
    (∃ s₁ ∈ ({1, -1} : Set ℝ), ∃ s₂ ∈ ({1, -1} : Set ℝ), v = B 2 + s₁ • B 3 + s₂ • B 4) ∨
    (∃ α : ℝ, ∃ s₁ ∈ ({1, -1} : Set ℝ), ∃ s₂ ∈ ({1, -1} : Set ℝ),
      v = B 1 + α • B 2 + s₁ • B 3 + s₂ • B 4) }

/-- When `q = 2 * p` (`p ≠ 0`, so `p + q ≠ 0` still holds), `optVec1_1 p q` fails to cover
`∂_t + 2 ∂_w` under `Int(g^(1)_1)`, proving that `q ≠ 2 * p` is essential. -/
theorem not_isOptimal_printedO1_1_at_q_eq_2p (p : ℝ) (hp : p ≠ 0) :
    ¬ LieAlgebra.IsOptimalOneDimSystem (innerAutG1_1 p (2 * p)) (optVec1_1 p (2 * p)) := by
  let B := basisG1_1 p (2 * p)
  intro hopt
  have hcover := ((LieAlgebra.isOptimalOneDimSystem_def _ _).mp hopt).2.1
  have hv_ne : B 1 + (2 : ℝ) • B 2 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z ↦ B.repr z 1) h; simp [B] at h1
  obtain ⟨y, hy, g, hg, c, hc, hgv⟩ := hcover (B 1 + (2 : ℝ) • B 2) hv_ne
  obtain ⟨hg0, ε, hgε⟩ := innerAutGroup_abelian_invariant B (weightsG1_1 p (2 * p)) _ (by decide)
    rfl (g1_1_br0 p (2 * p)) (g1_1_br_nil p (2 * p))
    ⟨2, by decide, by simp [weightsG1_1, hp]⟩ hg
  have hx0 : B.repr (B 1 + (2 : ℝ) • B 2) ⟨0, by decide⟩ = 0 := by simp [B]
  have h0 := abelian_conj_coord0_eq B (by decide) hgv hg0
  have h1 := abelian_conj_coord_eq B (weightsG1_1 p (2 * p)) (by decide) hgv hx0 hgε 1
  have h2 := abelian_conj_coord_eq B (weightsG1_1 p (2 * p)) (by decide) hgv hx0 hgε 2
  have hw12 : weightsG1_1 p (2 * p) 1 = weightsG1_1 p (2 * p) 2 := by
    simp [weightsG1_1]; ring
  have h0_eq : (0 : Fin 3) = ⟨0, by decide⟩ := rfl
  rw [← h0_eq] at h0
  simp only [B, map_add, map_smul, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Basis.repr_self, Finsupp.single_apply] at h0 h1 h2
  norm_num at h0 h1 h2
  rw [← hw12] at h2
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · simp [hc] at h0
  · simp at h2
  · simp at h1
  · simp at h1 h2; linarith [Real.exp_pos (ε * weightsG1_1 p (2 * p) 1)]
  · simp at h1 h2; linarith [Real.exp_pos (ε * weightsG1_1 p (2 * p) 1)]

private lemma not_isOptimal_fin4_printed14 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 4) ℝ L) (w : Fin 4 → ℝ)
    (hw_eq : ∀ i j m : Fin 4, B.repr ⁅B i, B j⁆ m ≠ 0 → w m = w i + w j)
    (hw0 : w 0 = 0) (hbr0 : ∀ i : Fin 4, ⁅B 0, B i⁆ = -(w i) • B i)
    (hbr_nil : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → ⁅B i, B j⁆ = 0)
    (hw3 : w 3 ≠ 0) (hw12 : w 1 ≠ w 2) :
    ¬ LieAlgebra.IsOptimalOneDimSystem (innerAutGroup B w hw_eq)
      ({B 0, B 1, B 2, B 3, B 1 + B 2, B 1 - B 2, B 1 + B 3, B 1 - B 3, B 2 + B 3, B 2 - B 3,
        B 1 + B 2 + B 3, B 1 + B 2 - B 3, B 1 - B 2 + B 3, B 1 - B 2 - B 3} : Set L) := by
  intro hopt
  have hcover := ((LieAlgebra.isOptimalOneDimSystem_def _ _).mp hopt).2.1
  have hv_ne : B 1 + B 2 + (2 : ℝ) • B 3 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z ↦ B.repr z 1) h; simp at h1
  obtain ⟨y, hy, g, hg, c, hc, hgv⟩ := hcover (B 1 + B 2 + (2 : ℝ) • B 3) hv_ne
  obtain ⟨hg0, ε, hgε⟩ := innerAutGroup_abelian_invariant B w hw_eq (by decide) hw0 hbr0 hbr_nil
    ⟨3, by decide, hw3⟩ hg
  have hx0 : B.repr (B 1 + B 2 + (2 : ℝ) • B 3) ⟨0, by decide⟩ = 0 := by
    change B.repr (B 1 + B 2 + (2 : ℝ) • B 3) 0 = 0
    simp [map_add, map_smul, Basis.repr_self]
  have h0 := abelian_conj_coord0_eq B (by decide) hgv hg0
  have h0_eq : (0 : Fin 4) = ⟨0, by decide⟩ := rfl
  rw [← h0_eq] at h0
  have h1 := abelian_conj_coord_eq B w (by decide) hgv hx0 hgε 1
  have h2 := abelian_conj_coord_eq B w (by decide) hgv hx0 hgε 2
  have h3 := abelian_conj_coord_eq B w (by decide) hgv hx0 hgε 3
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Basis.repr_self, Finsupp.single_apply] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals simp only [map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply,
    Basis.repr_self, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    add_zero, zero_add, sub_zero, zero_sub, mul_zero, mul_one, mul_neg] at h0 h1 h2 h3
  all_goals try exact Real.exp_ne_zero _ h1
  all_goals try exact Real.exp_ne_zero _ h2
  all_goals try exact Real.exp_ne_zero _ ((mul_eq_zero.mp h3).resolve_right two_ne_zero)
  · have hε : ε = 0 := by
      by_contra hne
      exact hw12 (mul_left_cancel₀ hne (Real.exp_injective (h1.trans h2.symm)))
    rw [hε, zero_mul, Real.exp_zero] at h1 h3; linarith
  · linarith [Real.exp_pos (ε * w 1), Real.exp_pos (ε * w 3)]
  · linarith [Real.exp_pos (ε * w 1), Real.exp_pos (ε * w 2)]
  · linarith [Real.exp_pos (ε * w 1), Real.exp_pos (ε * w 2)]

/-- Even for generic parameters `p ≠ 0`, `p + q ≠ 0`, `2 * q - p ≠ 0`, `q ≠ 2 * p`, the printed
finite list `printedO2_1` fails to cover `∂_t + ∂_z + 2 ∂_w` under `Int(g^(2)_1)`. -/
theorem not_isOptimal_printedO2_1 (p q : ℝ) (hp : p ≠ 0) (hq2p : q ≠ 2 * p) :
    ¬ LieAlgebra.IsOptimalOneDimSystem (innerAutG2_1 p q) (printedO2_1 p q) :=
  not_isOptimal_fin4_printed14 (basisG2_1 p q) (weightsG2_1 p q)
    (hw_of_abelian_nil _ _ (by decide) rfl (g2_1_br0 p q) (g2_1_br_nil p q)) rfl
    (g2_1_br0 p q) (g2_1_br_nil p q) (by simp [weightsG2_1, hp])
    (fun h ↦ hq2p (by simp [weightsG2_1] at h; linarith))

/-- In printed `O^(2)_2`, allowing `α = 0` duplicates the subalgebras `⟨∂_t⟩` and
`⟨∂_t + ε ∂_w⟩`. -/
theorem printedO2_2_alpha_zero_redundant (p ε : ℝ) :
    LieAlgebra.oneDimSubalgebra ℝ (basisG2_2 p 1 + (0 : ℝ) • basisG2_2 p 2) =
      LieAlgebra.oneDimSubalgebra ℝ (basisG2_2 p 1) ∧
    LieAlgebra.oneDimSubalgebra ℝ (basisG2_2 p 1 + (0 : ℝ) • basisG2_2 p 2 +
        ε • basisG2_2 p 3) =
      LieAlgebra.oneDimSubalgebra ℝ (basisG2_2 p 1 + ε • basisG2_2 p 3) := by
  simp

/-- Because `O^(2)_2` omits `p + 1 ≠ 0`, at `p = -1` the generator `∂_w` becomes central and
`printedO2_2 (-1)` fails to cover `X^(2) + ∂_w` under `Int(g^(2)_2)`. -/
theorem not_isOptimal_printedO2_2_at_p_eq_neg_one :
    ¬ LieAlgebra.IsOptimalOneDimSystem (innerAutG2_2 (-1)) (printedO2_2 (-1)) := by
  intro hopt
  have hcover := ((LieAlgebra.isOptimalOneDimSystem_def _ _).mp hopt).2.1
  have hv_ne : basisG2_2 (-1) 0 + basisG2_2 (-1) 3 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z ↦ (basisG2_2 (-1)).repr z 0) h; simp at h0
  obtain ⟨y, hy, g, hg, c, hc, hgv⟩ := hcover (basisG2_2 (-1) 0 + basisG2_2 (-1) 3) hv_ne
  have hg_inv : ∀ g' ∈ innerAutG2_2 (-1),
      ∀ v : ↥(algG2_2 (-1)),
        (basisG2_2 (-1)).repr (g' v) 0 = (basisG2_2 (-1)).repr v 0 ∧
        (basisG2_2 (-1)).repr (g' v) 3 = (basisG2_2 (-1)).repr v 3 := by
    intro g' hg'; induction hg' with
    | expAd hV =>
      rename_i V
      have hpow : ∀ n : ℕ,
          (basisG2_2 (-1)).repr (((LieAlgebra.ad ℝ _ V) ^ n) (basisG2_2 (-1) 1)) 1 =
            (-(basisG2_2 (-1)).repr V 0 * (-1)) ^ n ∧
          (basisG2_2 (-1)).repr (((LieAlgebra.ad ℝ _ V) ^ n) (basisG2_2 (-1) 1)) 0 = 0 := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, LieAlgebra.ad_apply]
          have hstep :
              (basisG2_2 (-1)).repr ⁅V, ((LieAlgebra.ad ℝ _ V) ^ n) (basisG2_2 (-1) 1)⁆ 1 =
              (-(basisG2_2 (-1)).repr V 0 * (-1)) *
                (basisG2_2 (-1)).repr (((LieAlgebra.ad ℝ _ V) ^ n) (basisG2_2 (-1) 1)) 1 := by
            have hbr_eq : ⁅V, ((LieAlgebra.ad ℝ _ V) ^ n) (basisG2_2 (-1) 1)⁆ =
                ⁅∑ i, (basisG2_2 (-1)).repr V i • basisG2_2 (-1) i,
                  ∑ j, (basisG2_2 (-1)).repr (((LieAlgebra.ad ℝ _ V) ^ n) (basisG2_2 (-1) 1)) j •
                    basisG2_2 (-1) j⁆ := by
              conv_lhs =>
                arg 2
                rw [← (basisG2_2 (-1)).sum_repr (((LieAlgebra.ad ℝ _ V) ^ n) (basisG2_2 (-1) 1))]
              conv_lhs =>
                arg 1
                rw [← (basisG2_2 (-1)).sum_repr V]
            rw [hbr_eq, sum_lie, repr_sum_apply]
            simp only [lie_sum, repr_sum_apply, smul_lie, lie_smul, map_smul, Finsupp.coe_smul,
              Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single 0 (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
                by_cases hj : j = 0
                · subst hj; simp [ih.2]
                · rw [g2_2_br_nil (-1) i j hi hj]; simp) (by simp), Finset.sum_eq_single 1]
            · rw [g2_2_br0]; simp [weightsG2_2]; ring
            · intro j _ hj; rw [g2_2_br0]; simp [Finsupp.single_eq_of_ne hj.symm]
            · simp
          exact ⟨by rw [hstep, ih.1, pow_succ'],
            abelian_bracket_coord0 (basisG2_2 (-1)) (weightsG2_2 (-1)) (by decide) (g2_2_br0 (-1))
              (g2_2_br_nil (-1)) _ _⟩
      obtain ⟨n, hn⟩ := hV (basisG2_2 (-1) 1); have hpn := (hpow n).1
      rw [hn, map_zero, Finsupp.zero_apply] at hpn
      have hV0 : (basisG2_2 (-1)).repr V 0 = 0 := by
        have h := eq_zero_of_pow_eq_zero hpn.symm; linarith
      have hV2 : ∀ z : ↥(algG2_2 (-1)), ⁅V, ⁅V, z⁆⁆ = 0 := fun z ↦
        abelian_bracket_nil (basisG2_2 (-1)) (by decide) (g2_2_br_nil (-1)) hV0
          (abelian_bracket_coord0 (basisG2_2 (-1)) (weightsG2_2 (-1)) (by decide) (g2_2_br0 (-1))
            (g2_2_br_nil (-1)) V z)
      have hbr3 : ∀ z : ↥(algG2_2 (-1)), (basisG2_2 (-1)).repr ⁅V, z⁆ 3 = 0 := fun z ↦ by
        rw [← (basisG2_2 (-1)).sum_repr V, ← (basisG2_2 (-1)).sum_repr z, sum_lie, repr_sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i = 0
        · subst hi; simp [hV0]
        · rw [smul_lie, map_smul, Finsupp.coe_smul, Pi.smul_apply, lie_sum, repr_sum_apply]
          refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
          by_cases hj : j = 0
          · subst hj; rw [lie_smul, ← lie_skew, g2_2_br0]
            have hw3 : weightsG2_2 (-1) 3 = 0 := by simp [weightsG2_2]
            by_cases hi3 : i = 3
            · subst hi3; simp [hw3]
            · simp [Finsupp.single_eq_of_ne (Ne.symm hi3)]
          · rw [lie_smul, g2_2_br_nil (-1) i j hi hj]; simp
      intro v; rw [expAdReal_apply_of_lie_lie_eq_zero hV (hV2 v)]
      have hbr0_v : (basisG2_2 (-1)).repr ⁅V, v⁆ 0 = 0 :=
        abelian_bracket_coord0 (basisG2_2 (-1)) (weightsG2_2 (-1)) (by decide) (g2_2_br0 (-1))
          (g2_2_br_nil (-1)) V v
      simp [map_add, hbr0_v, hbr3 v]
    | scale ε =>
      intro v; rw [repr_scaleAut, repr_scaleAut]
      have hw0 : weightsG2_2 (-1) 0 = 0 := rfl
      have hw3 : weightsG2_2 (-1) 3 = 0 := by simp [weightsG2_2]
      simp [hw0, hw3]
    | refl => intro v; exact ⟨rfl, rfl⟩
    | symm _ ih =>
      rename_i g' _; intro v
      have h0 := (ih (g'.symm v)).1; have h3 := (ih (g'.symm v)).2
      rw [LieEquiv.apply_symm_apply] at h0 h3; exact ⟨h0.symm, h3.symm⟩
    | trans _ _ ih1 ih2 =>
      rename_i g₁ g₂ _ _; intro v
      exact ⟨(ih2 (g₁ v)).1.trans (ih1 v).1, (ih2 (g₁ v)).2.trans (ih1 v).2⟩
  obtain ⟨hg0, hg3⟩ := hg_inv g hg (basisG2_2 (-1) 0 + basisG2_2 (-1) 3)
  have h0 := congrArg (fun z ↦ (basisG2_2 (-1)).repr z 0) hgv
  have h3 := congrArg (fun z ↦ (basisG2_2 (-1)).repr z 3) hgv
  rw [hg0, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
  rw [hg3, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h3
  simp only [map_add, Finsupp.add_apply, Basis.repr_self, Finsupp.single_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add] at h0 h3
  rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨α, rfl⟩ |
      ⟨α, s, hs, rfl⟩
  all_goals simp only [map_add, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, sub_zero, zero_sub,
    mul_zero, mul_one] at h0 h3
  all_goals first | exact one_ne_zero h0 | exact one_ne_zero h3

/-- Under generic parameters `p ≠ 0, q ≠ 0, p + q ≠ 0, p ≠ q`, the printed finite list
`printedO13` fails to cover `∂_t + ∂_w + 2 z ∂_w` under `Int(g^(1)_3)`. -/
theorem not_isOptimal_printedO1_3 (p q n : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    ¬ LieAlgebra.IsOptimalOneDimSystem (innerAutG13 p q n (.inl hp))
      (printedO13 p q n (.inl hp)) :=
  not_isOptimal_fin4_printed14 (basisG13 p q n (.inl hp)) (weightsG13 p q)
    (hw_of_abelian_nil _ _ (by decide) rfl (g1_3_br0 p q n (.inl hp))
      (g1_3_br_nil p q n (.inl hp))) rfl
    (g1_3_br0 p q n (.inl hp)) (g1_3_br_nil p q n (.inl hp))
    (by simp [weightsG13, hq]) (fun h ↦ hq (by simp [weightsG13] at h; linarith))

private lemma fin4_printed14_not_13_only {L : Type*} [AddCommGroup L] [Module ℝ L]
    (B : Basis (Fin 4) ℝ L) {y : L}
    (hy : y ∈ ({B 0, B 1, B 2, B 3, B 1 + B 2, B 1 - B 2, B 1 + B 3, B 1 - B 3, B 2 + B 3,
      B 2 - B 3, B 1 + B 2 + B 3, B 1 + B 2 - B 3, B 1 - B 2 + B 3, B 1 - B 2 - B 3} : Set L))
    (h0 : B.repr y 0 = 0) (h1 : B.repr y 1 ≠ 0) (h2 : B.repr y 2 = 0) (h3 : B.repr y 3 ≠ 0) :
    (B.repr y 1 = 1 ∧ B.repr y 3 = 1) ∨ (B.repr y 1 = 1 ∧ B.repr y 3 = -1) ∨
      (B.repr y 1 = -1 ∧ B.repr y 3 = 1) ∨ (B.repr y 1 = -1 ∧ B.repr y 3 = -1) := by
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> simp_all

/-- When `p = q ≠ 0` (satisfying `p ≠ 0, q ≠ 0, p + q ≠ 0` in `main.tex`), `printedO13` also
fails to cover `∂_t + 2 z ∂_w`, showing that `p ≠ q` is necessary. -/
theorem not_isOptimal_printedO1_3_at_p_eq_q (p n : ℝ) (hp : p ≠ 0) :
    ¬ LieAlgebra.IsOptimalOneDimSystem (innerAutG13 p p n (.inl hp))
      (printedO13 p p n (.inl hp)) := by
  let B := basisG13 p p n (.inl hp)
  intro hopt
  have hcover := ((LieAlgebra.isOptimalOneDimSystem_def _ _).mp hopt).2.1
  have hv_ne : B 1 + (2 : ℝ) • B 3 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z ↦ B.repr z 1) h; simp [B] at h1
  obtain ⟨y, hy, g, hg, c, hc, hgv⟩ := hcover (B 1 + (2 : ℝ) • B 3) hv_ne
  obtain ⟨hg0, ε, hgε⟩ := innerAutGroup_abelian_invariant B (weightsG13 p p) _ (by decide)
    rfl (g1_3_br0 p p n (.inl hp)) (g1_3_br_nil p p n (.inl hp))
    ⟨1, by decide, by simp [weightsG13, hp]⟩ hg
  have h0 := abelian_conj_coord0_eq B (by decide) hgv hg0
  have h1 := abelian_conj_coord_eq B (weightsG13 p p) (by decide) hgv (by simp [B]) hgε 1
  have h2 := abelian_conj_coord_eq B (weightsG13 p p) (by decide) hgv (by simp [B]) hgε 2
  have h3 := abelian_conj_coord_eq B (weightsG13 p p) (by decide) hgv (by simp [B]) hgε 3
  have hx0 : B.repr (B 1 + (2 : ℝ) • B 3) ⟨0, by decide⟩ = 0 := by simp [B]
  have hx1 : B.repr (B 1 + (2 : ℝ) • B 3) 1 = 1 := by simp [B]
  have hx2 : B.repr (B 1 + (2 : ℝ) • B 3) 2 = 0 := by simp [B]
  have hx3 : B.repr (B 1 + (2 : ℝ) • B 3) 3 = 2 := by simp [B]
  rw [hx0] at h0; rw [hx1, mul_one] at h1; rw [hx2, mul_zero] at h2; rw [hx3] at h3
  have h0_eq : (0 : Fin 4) = ⟨0, by decide⟩ := rfl
  rw [← h0_eq] at h0
  have hy0 : B.repr y 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hc
  have hy2 : B.repr y 2 = 0 := (mul_eq_zero.mp h2.symm).resolve_left hc
  have hy1 : B.repr y 1 ≠ 0 := fun hz ↦ Real.exp_ne_zero _ (by rw [h1, hz, mul_zero])
  have hy3 : B.repr y 3 ≠ 0 := fun hz ↦ by
    have hz' : Real.exp (ε * weightsG13 p p 3) * 2 = 0 := by rw [h3, hz, mul_zero]
    exact Real.exp_ne_zero _ ((mul_eq_zero.mp hz').resolve_right two_ne_zero)
  have hw13 : weightsG13 p p 1 = weightsG13 p p 3 := by simp [weightsG13]
  rw [← hw13] at h3
  rcases fin4_printed14_not_13_only B hy hy0 hy1 hy2 hy3 with
      ⟨r1, r3⟩ | ⟨r1, r3⟩ | ⟨r1, r3⟩ | ⟨r1, r3⟩ <;>
    rw [r1] at h1 <;> rw [r3] at h3 <;>
    linarith [Real.exp_pos (ε * weightsG13 p p 1)]

/-- Because `main.tex` omits `[∂_z, z ∂_w] = ∂_w`, the printed list `printedO23` retains both
`∂_z` and `∂_z + ∂_w`, which are conjugate via `expAd (-z ∂_w)`, so `printedO23` fails to be an
optimal system for every `(p, q, n) ≠ (0, 0, 0)`. -/
theorem not_isOptimal_printedO2_3 (p q n : ℝ) (hpqn : p ≠ 0 ∨ q ≠ 0 ∨ n ≠ 0) :
    ¬ LieAlgebra.IsOptimalOneDimSystem (innerAutG23 p q n hpqn) (printedO23 p q n hpqn) := by
  intro hopt
  have hdisj := ((LieAlgebra.isOptimalOneDimSystem_def _ _).mp hopt).2.2
  have h2_mem : basisG23 p q n hpqn 2 ∈ printedO23 p q n hpqn := by simp [printedO23]
  have h23_mem : basisG23 p q n hpqn 2 + basisG23 p q n hpqn 3 ∈ printedO23 p q n hpqn := by
    simp [printedO23]
  have hnil : ∀ y : ↥(algG23 p q n),
      ∃ m, ((LieAlgebra.ad ℝ _ (-basisG23 p q n hpqn 4)) ^ m) y = 0 := by
    intro y; refine ⟨2, ?_⟩
    have hy0 : ⁅-basisG23 p q n hpqn 4, ⁅-basisG23 p q n hpqn 4, y⁆⁆ = 0 := by
      have hs : y = (basisG23 p q n hpqn).repr y 0 • basisG23 p q n hpqn 0 +
          (y - (basisG23 p q n hpqn).repr y 0 • basisG23 p q n hpqn 0) := by abel
      have h40 : ⁅basisG23 p q n hpqn 4, basisG23 p q n hpqn 0⁆ =
          (weightsG23 p q 4) • basisG23 p q n hpqn 4 := by
        rw [← lie_skew, g2_3_br0, neg_smul, neg_neg]
      rw [neg_lie, neg_lie, lie_neg, neg_neg]
      conv_lhs => arg 2; rw [hs]
      rw [lie_add, lie_smul, h40, lie_add, lie_smul, lie_smul]
      have h44 : ⁅basisG23 p q n hpqn 4, basisG23 p q n hpqn 4⁆ = 0 := lie_self _
      have hsub : (basisG23 p q n hpqn).repr
          (y - (basisG23 p q n hpqn).repr y 0 • basisG23 p q n hpqn 0) 0 = 0 := by simp
      have hnil2 : ⁅basisG23 p q n hpqn 4,
            y - (basisG23 p q n hpqn).repr y 0 • basisG23 p q n hpqn 0⁆ =
          (-(basisG23 p q n hpqn).repr
            (y - (basisG23 p q n hpqn).repr y 0 • basisG23 p q n hpqn 0) 2) •
            basisG23 p q n hpqn 3 := by
        conv_lhs => arg 2; rw [← (basisG23 p q n hpqn).sum_repr
          (y - (basisG23 p q n hpqn).repr y 0 • basisG23 p q n hpqn 0)]
        rw [lie_sum, Fin.sum_univ_five]
        simp only [lie_smul, hsub, zero_smul, lie_zero, zero_add]
        have h41 : ⁅basisG23 p q n hpqn 4, basisG23 p q n hpqn 1⁆ = 0 :=
          g2_3_br_nil p q n hpqn 4 1 (by decide) (by decide) (by decide) (by decide)
        have h42 : ⁅basisG23 p q n hpqn 4, basisG23 p q n hpqn 2⁆ = -basisG23 p q n hpqn 3 := by
          rw [← lie_skew, g2_3_br24 p q n hpqn]
        have h43 : ⁅basisG23 p q n hpqn 4, basisG23 p q n hpqn 3⁆ = 0 :=
          g2_3_br_nil p q n hpqn 4 3 (by decide) (by decide) (by decide) (by decide)
        rw [h41, h42, h43, h44, smul_zero, zero_add, smul_zero, add_zero, smul_zero, add_zero,
          smul_neg, neg_smul]
      have h43 : ⁅basisG23 p q n hpqn 4, basisG23 p q n hpqn 3⁆ = 0 :=
        g2_3_br_nil p q n hpqn 4 3 (by decide) (by decide) (by decide) (by decide)
      rw [h44, smul_zero, smul_zero, zero_add, hnil2, lie_smul, h43, smul_zero]
    rw [pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, hy0]
  have hbr : ⁅-basisG23 p q n hpqn 4, basisG23 p q n hpqn 2⁆ = basisG23 p q n hpqn 3 := by
    rw [neg_lie, ← lie_skew, g2_3_br24 p q n hpqn, neg_neg]
  have hconj : expAdReal (-basisG23 p q n hpqn 4) hnil (basisG23 p q n hpqn 2) =
      basisG23 p q n hpqn 2 + basisG23 p q n hpqn 3 := by
    rw [expAdReal_apply_of_lie_lie_eq_zero hnil (by
      rw [hbr, neg_lie, ← lie_skew, g2_3_br_nil p q n hpqn 3 4 (by decide) (by decide)
        (by decide) (by decide), neg_zero, neg_zero]),
      hbr]
  have heq := hdisj _ h2_mem _ h23_mem
    ⟨expAdReal (-basisG23 p q n hpqn 4) hnil, .expAd hnil, (1 : ℝ), one_ne_zero,
      by simpa using hconj⟩
  have h3 := congrArg (fun z ↦ (basisG23 p q n hpqn).repr z 3) heq
  simp at h3

end Section3Counterexamples

end Papers.arxiv_2607_02534
