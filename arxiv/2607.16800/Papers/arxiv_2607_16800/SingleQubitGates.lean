module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_16800.PauliRotations

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Clifford Conjugations, Commutators, and $\mathrm{SU}(2)$ Euler Surjectivity

This module formalizes Clifford axis conjugations, commutator generation of single-axis rotations,
and surjectivity of both forward ($YZX$) and inverse ($XZY$) single-qubit Euler parameterizations
onto $\mathrm{SU}(2)$ from Appendix A.1 of Hadjidimoulas, Patel, and Kyrillidis,
*Identity-Paired Progressive Depth Training: When Trainability Persists Beyond Expressibility*
(`arXiv:2607.16800v2`).

## Main declarations

* `Papers.arxiv_2607_16800.rotX_eq_commutator`, `Papers.arxiv_2607_16800.rotY_eq_commutator`,
  `Papers.arxiv_2607_16800.rotZ_eq_commutator`:
  realization of every single-axis Pauli rotation as a single commutator in $\mathrm{SU}(2)$.
* `Papers.arxiv_2607_16800.zyz_surjective`, `Papers.arxiv_2607_16800.yzy_surjective`,
  `Papers.arxiv_2607_16800.rotFwd_surjective`, `Papers.arxiv_2607_16800.rotInv_surjective`,
  `Papers.arxiv_2607_16800.range_rotFwd_eq_specialUnitaryGroup`,
  `Papers.arxiv_2607_16800.range_rotInv_eq_specialUnitaryGroup`:
  Clifford axis conjugations, $ZYZ$ and $YZY$ Euler decompositions, and surjectivity of both
  $\mathbf{R}^{\mathrm{fwd}}$ and $\mathbf{R}^{\mathrm{inv}}$ onto $\mathrm{SU}(2)$.

## Source correspondence

Read against `IP-PDT_new.tex` (`arXiv:2607.16800v2`):

* Appendix A.1 Lemma A.1:
  `rotX_neg_pi_div_two_mul_pauliZ_mul_conjTranspose`,
  `rotX_pi_div_two_conj_pauliZ_counterexample`,
  `rotY_pi_div_two_mul_pauliZ_mul_conjTranspose`,
  `rotX_neg_pi_div_two_mul_rotZ_mul_rotX_pi_div_two`,
  `rotZ_neg_pi_div_two_mul_rotY_mul_rotZ_pi_div_two`,
  `zyz_surjective`, `yzy_surjective`, `rotFwd_surjective`, `rotInv_surjective`,
  `range_rotFwd_eq_specialUnitaryGroup`, `range_rotInv_eq_specialUnitaryGroup`.

## Formalization Notes

See `README.md#formalization-notes` (Item 2) regarding the sign in
(`IP-PDT_new.tex:2687-2696`), refuted by `rotX_pi_div_two_conj_pauliZ_counterexample` and repaired
by `rotX_neg_pi_div_two_mul_pauliZ_mul_conjTranspose`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2607_16800

/-! ### 4. Surjectivity onto $\mathrm{SU}(2)$ and Commutator Generation -/

/-- Conjugation of `pauliRot σ θ` by matrices $U, V$ with $U V = \mathbf{I}_2$ conjugates the
generator $\sigma$: $U \mathbf{R}_\sigma(\theta) V = \mathbf{R}_{U\sigma V}(\theta)$. -/
lemma mul_pauliRot_mul {U V σ : Matrix (Fin 2) (Fin 2) ℂ} (hUV : U * V = 1) (θ : ℝ) :
    U * pauliRot σ θ * V = pauliRot (U * σ * V) θ := by
  rw [pauliRot_def, pauliRot_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUV]

/-- If $\sigma$ and $\tau$ anticommute ($\sigma\tau + \tau\sigma = 0$), pulling $\tau$ past
$\mathbf{R}_\sigma(-\theta)$ negates the rotation angle:
$\tau \mathbf{R}_\sigma(-\theta) = \mathbf{R}_\sigma(\theta)\tau$. -/
lemma mul_pauliRot_neg_of_anticommute {σ τ : Matrix (Fin 2) (Fin 2) ℂ}
    (hστ : σ * τ + τ * σ = 0) (θ : ℝ) :
    τ * pauliRot σ (-θ) = pauliRot σ θ * τ := by
  rw [pauliRot_def, pauliRot_def]
  have hhalf : -θ / 2 = -(θ / 2) := by ring
  have hts : τ * σ = -(σ * τ) := eq_neg_of_add_eq_zero_right hστ
  rw [hhalf, Real.cos_neg, Real.sin_neg, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, hts, Complex.ofReal_neg, mul_neg, neg_smul, smul_neg,
    sub_neg_eq_add, ← sub_eq_add_neg]

/-- Conjugating an anticommuting matrix $\tau$ by $\mathbf{R}_\sigma(\theta)$ doubles the rotation
angle on the left: $\mathbf{R}_\sigma(\theta)\tau\mathbf{R}_\sigma(-\theta) =
  \mathbf{R}_\sigma(\theta + \theta)\tau$. -/
lemma pauliRot_mul_mul_pauliRot_neg_of_anticommute {σ τ : Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : σ * σ = 1) (hστ : σ * τ + τ * σ = 0) (θ : ℝ) :
    pauliRot σ θ * τ * pauliRot σ (-θ) = pauliRot σ (θ + θ) * τ := by
  rw [mul_assoc, mul_pauliRot_neg_of_anticommute hστ, ← mul_assoc, ← pauliRot_add hσ]

@[simp] lemma pauliRot_pi (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliRot σ Real.pi = (-Complex.I) • σ := by
  rw [pauliRot_def, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp [neg_smul]

@[simp] lemma pauliRot_neg_pi (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliRot σ (-Real.pi) = Complex.I • σ := by
  rw [← pauliRot_neg_matrix, pauliRot_pi, smul_neg, neg_smul, neg_neg]

/-- Every $\mathbf{R}_X(\theta)$ is a single commutator in $\mathrm{SU}(2)$:
$\mathbf{R}_X(\theta) = \mathbf{R}_X(\theta/2)\mathbf{R}_Z(\pi)
  \mathbf{R}_X(-\theta/2)\mathbf{R}_Z(-\pi)$. -/
theorem rotX_eq_commutator (θ : ℝ) :
    rotX θ = rotX (θ / 2) * rotZ Real.pi * rotX (-(θ / 2)) * rotZ (-Real.pi) := by
  simp_rw [rotX_def, rotZ_def]
  have hanti : pauliX * pauliZ + pauliZ * pauliX = 0 := by
    rw [add_comm, pauliZ_mul_pauliX_add_pauliX_mul_pauliZ]
  simp only [pauliRot_pi, pauliRot_neg_pi, Matrix.mul_smul, Matrix.smul_mul]
  rw [pauliRot_mul_mul_pauliRot_neg_of_anticommute pauliX_mul_self hanti, add_halves,
    mul_assoc (pauliRot pauliX θ), pauliZ_mul_self, mul_one, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]

/-- Every $\mathbf{R}_Y(\theta)$ is a single commutator in $\mathrm{SU}(2)$:
$\mathbf{R}_Y(\theta) = \mathbf{R}_Y(\theta/2)\mathbf{R}_Z(\pi)
  \mathbf{R}_Y(-\theta/2)\mathbf{R}_Z(-\pi)$. -/
theorem rotY_eq_commutator (θ : ℝ) :
    rotY θ = rotY (θ / 2) * rotZ Real.pi * rotY (-(θ / 2)) * rotZ (-Real.pi) := by
  simp_rw [rotY_def, rotZ_def]
  simp only [pauliRot_pi, pauliRot_neg_pi, Matrix.mul_smul, Matrix.smul_mul]
  rw [pauliRot_mul_mul_pauliRot_neg_of_anticommute pauliY_mul_self
      pauliY_mul_pauliZ_add_pauliZ_mul_pauliY, add_halves,
    mul_assoc (pauliRot pauliY θ), pauliZ_mul_self, mul_one, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]

/-- Every $\mathbf{R}_Z(\theta)$ is a single commutator in $\mathrm{SU}(2)$:
$\mathbf{R}_Z(\theta) = \mathbf{R}_Z(\theta/2)\mathbf{R}_X(\pi)
  \mathbf{R}_Z(-\theta/2)\mathbf{R}_X(-\pi)$. -/
theorem rotZ_eq_commutator (θ : ℝ) :
    rotZ θ = rotZ (θ / 2) * rotX Real.pi * rotZ (-(θ / 2)) * rotX (-Real.pi) := by
  simp_rw [rotZ_def, rotX_def]
  simp only [pauliRot_pi, pauliRot_neg_pi, Matrix.mul_smul, Matrix.smul_mul]
  rw [pauliRot_mul_mul_pauliRot_neg_of_anticommute pauliZ_mul_self
      pauliZ_mul_pauliX_add_pauliX_mul_pauliZ, add_halves,
    mul_assoc (pauliRot pauliZ θ), pauliX_mul_self, mul_one, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]

/-- Clifford conjugation identity $\mathbf{R}_X(-\pi/2)\mathbf{Z}\mathbf{R}_X(-\pi/2)^\dagger =
\mathbf{Y}$. -/
lemma rotX_neg_pi_div_two_mul_pauliZ_mul_conjTranspose :
    rotX (-Real.pi / 2) * pauliZ * (rotX (-Real.pi / 2)).conjTranspose = pauliY := by
  rw [rotX_conjTranspose, rotX_def, rotX_def]
  have hanti : pauliX * pauliZ + pauliZ * pauliX = 0 := by
    rw [add_comm, pauliZ_mul_pauliX_add_pauliX_mul_pauliZ]
  rw [pauliRot_mul_mul_pauliRot_neg_of_anticommute pauliX_mul_self hanti,
    (by ring : -Real.pi / 2 + -Real.pi / 2 = -Real.pi), pauliRot_neg_pi,
    Matrix.smul_mul, pauliX_mul_pauliZ, smul_neg, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_neg]

/-- Sign-corrected counterpart for $\mathbf{S} = \mathbf{R}_X(\pi/2)$:
$\mathbf{R}_X(\pi/2)\mathbf{Z}\mathbf{R}_X(\pi/2)^\dagger = -\mathbf{Y} \ne \mathbf{Y}$
and $\mathbf{R}_X(\pi/2)\mathbf{R}_Z(\pi)\mathbf{R}_X(\pi/2)^\dagger \ne \mathbf{R}_Y(\pi)$
(refuting the sign in `IP-PDT_new.tex:2688-2696`, ; see
`README.md#formalization-notes`). -/
theorem rotX_pi_div_two_conj_pauliZ_counterexample :
    rotX (Real.pi / 2) * pauliZ * (rotX (Real.pi / 2)).conjTranspose = -pauliY ∧
      rotX (Real.pi / 2) * pauliZ * (rotX (Real.pi / 2)).conjTranspose ≠ pauliY ∧
      rotX (Real.pi / 2) * rotZ Real.pi * (rotX (Real.pi / 2)).conjTranspose ≠ rotY Real.pi := by
  have hanti : pauliX * pauliZ + pauliZ * pauliX = 0 := by
    rw [add_comm, pauliZ_mul_pauliX_add_pauliX_mul_pauliZ]
  have hZ : rotX (Real.pi / 2) * pauliZ * (rotX (Real.pi / 2)).conjTranspose = -pauliY := by
    rw [rotX_conjTranspose, rotX_def, rotX_def,
      pauliRot_mul_mul_pauliRot_neg_of_anticommute pauliX_mul_self hanti, add_halves,
      pauliRot_pi, Matrix.smul_mul, pauliX_mul_pauliZ, smul_neg, neg_smul, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  refine ⟨hZ, ?_, ?_⟩
  · intro hEq
    have h01 := congr_fun (congr_fun (hZ.symm.trans hEq) 0) 1
    simp only [Matrix.neg_apply, pauliY_apply_zero_one, neg_neg] at h01
    exact Complex.I_ne_zero (by linear_combination h01 / 2)
  · intro hEq
    have hinv : rotX (Real.pi / 2) * (rotX (Real.pi / 2)).conjTranspose = 1 := by
      rw [rotX_conjTranspose, rotX_mul_neg]
    rw [rotZ_def, rotY_def, mul_pauliRot_mul hinv, hZ, pauliRot_neg_matrix,
      pauliRot_neg_pi, pauliRot_pi] at hEq
    have h01 := congr_fun (congr_fun hEq 0) 1
    simp only [Matrix.smul_apply, pauliY_apply_zero_one, smul_eq_mul, mul_neg, neg_mul,
      Complex.I_mul_I, neg_neg] at h01
    norm_num at h01

/-- Clifford conjugation identity $\mathbf{R}_Y(\pi/2)\mathbf{Z}\mathbf{R}_Y(\pi/2)^\dagger =
\mathbf{X}$. -/
lemma rotY_pi_div_two_mul_pauliZ_mul_conjTranspose :
    rotY (Real.pi / 2) * pauliZ * (rotY (Real.pi / 2)).conjTranspose = pauliX := by
  rw [rotY_conjTranspose, rotY_def, rotY_def]
  rw [pauliRot_mul_mul_pauliRot_neg_of_anticommute pauliY_mul_self
      pauliY_mul_pauliZ_add_pauliZ_mul_pauliY, add_halves, pauliRot_pi,
    Matrix.smul_mul, pauliY_mul_pauliZ, neg_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_neg]

/-- Clifford conjugation of $\mathbf{R}_Y(\gamma)$ by $\mathbf{R}_Z(\mp \pi/2)$ yields
$\mathbf{R}_X(\gamma)$. -/
lemma rotZ_neg_pi_div_two_mul_rotY_mul_rotZ_pi_div_two (γ : ℝ) :
    rotZ (-Real.pi / 2) * rotY γ * rotZ (Real.pi / 2) = rotX γ := by
  have hneg : -(Real.pi / 2) = -Real.pi / 2 := by ring
  have hinv : rotZ (-Real.pi / 2) * rotZ (Real.pi / 2) = 1 := by rw [← hneg, rotZ_neg_mul]
  have hY : rotZ (-Real.pi / 2) * pauliY * rotZ (Real.pi / 2) = pauliX := by
    have h2 : -(-Real.pi / 2) = Real.pi / 2 := by ring
    have hanti : pauliZ * pauliY + pauliY * pauliZ = 0 := by
      rw [add_comm, pauliY_mul_pauliZ_add_pauliZ_mul_pauliY]
    rw [← h2, rotZ_def, rotZ_def]
    rw [pauliRot_mul_mul_pauliRot_neg_of_anticommute pauliZ_mul_self hanti,
      (by ring : -Real.pi / 2 + -Real.pi / 2 = -Real.pi), pauliRot_neg_pi,
      Matrix.smul_mul, pauliZ_mul_pauliY, smul_neg, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_neg]
  rw [rotY_def, rotX_def, mul_pauliRot_mul hinv, hY]

/-- Clifford conjugation of $\mathbf{R}_Z(\psi)$ by $\mathbf{R}_X(\mp \pi/2)$ yields
$\mathbf{R}_Y(\psi)$. -/
lemma rotX_neg_pi_div_two_mul_rotZ_mul_rotX_pi_div_two (ψ : ℝ) :
    rotX (-Real.pi / 2) * rotZ ψ * rotX (Real.pi / 2) = rotY ψ := by
  have hneg : -(-Real.pi / 2) = Real.pi / 2 := by ring
  have hinv : rotX (-Real.pi / 2) * rotX (Real.pi / 2) = 1 := by rw [← hneg, rotX_mul_neg]
  have hZ : rotX (-Real.pi / 2) * pauliZ * rotX (Real.pi / 2) = pauliY := by
    rw [← hneg, ← rotX_conjTranspose, rotX_neg_pi_div_two_mul_pauliZ_mul_conjTranspose]
  rw [rotZ_def, rotY_def, mul_pauliRot_mul hinv, hZ]

/-- Clifford conjugation of $\mathbf{R}_Y(\theta)$ by $\mathbf{R}_X(\mp \pi/2)$ yields
$\mathbf{R}_Z(-\theta)$. -/
lemma rotX_neg_pi_div_two_mul_rotY_mul_rotX_pi_div_two (θ : ℝ) :
    rotX (-Real.pi / 2) * rotY θ * rotX (Real.pi / 2) = rotZ (-θ) := by
  have hneg : -(-Real.pi / 2) = Real.pi / 2 := by ring
  have hinv : rotX (-Real.pi / 2) * rotX (Real.pi / 2) = 1 := by rw [← hneg, rotX_mul_neg]
  have hY : rotX (-Real.pi / 2) * pauliY * rotX (Real.pi / 2) = -pauliZ := by
    rw [← hneg, rotX_def, rotX_def]
    rw [pauliRot_mul_mul_pauliRot_neg_of_anticommute pauliX_mul_self
        pauliX_mul_pauliY_add_pauliY_mul_pauliX,
      (by ring : -Real.pi / 2 + -Real.pi / 2 = -Real.pi), pauliRot_neg_pi,
      Matrix.smul_mul, pauliX_mul_pauliY, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [rotY_def, rotZ_def, mul_pauliRot_mul hinv, hY, pauliRot_neg_matrix]

/-- For any $U \in \mathrm{SU}(2)$, its conjugate transpose equals its adjugate matrix:
$U^\dagger = \mathrm{adj}(U)$. -/
lemma conjTranspose_eq_adjugate_of_mem_specialUnitaryGroup
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U.conjTranspose = U.adjugate := by
  have hunit : U.conjTranspose * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hdet : U.det = 1 := hU.2
  have hadj : U * U.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  calc
    U.conjTranspose = U.conjTranspose * (U * U.adjugate) := by rw [hadj, mul_one]
    _ = (U.conjTranspose * U) * U.adjugate := by rw [mul_assoc]
    _ = U.adjugate := by rw [hunit, one_mul]

/-- Entry relationship for $U \in \mathrm{SU}(2)$: $U_{1,1} = \overline{U_{0,0}}$. -/
lemma specialUnitaryGroup_apply_one_one
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U 1 1 = star (U 0 0) := by
  have h := congr_fun (congr_fun (conjTranspose_eq_adjugate_of_mem_specialUnitaryGroup hU) 0) 0
  simpa [Matrix.adjugate_fin_two] using h.symm

/-- Entry relationship for $U \in \mathrm{SU}(2)$: $U_{0,1} = -\overline{U_{1,0}}$. -/
lemma specialUnitaryGroup_apply_zero_one
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U 0 1 = -star (U 1 0) := by
  have h := congr_fun (congr_fun (conjTranspose_eq_adjugate_of_mem_specialUnitaryGroup hU) 0) 1
  simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linear_combination h

/-- First-column unit-norm identity for $U \in \mathrm{SU}(2)$:
$\|U_{0,0}\|^2 + \|U_{1,0}\|^2 = 1$. -/
lemma specialUnitaryGroup_norm_sq_add_norm_sq
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
  have hunit : U.conjTranspose * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have h00 := congr_fun (congr_fun hunit 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.star_def, Complex.conj_mul'] at h00
  exact_mod_cast h00

/-- Every unitary matrix $U \in \mathrm{U}(\iota)$ is closed under conjugate transposition. -/
lemma conjTranspose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U.conjTranspose ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change U.conjTranspose * U.conjTranspose.conjTranspose = 1
  rw [Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

/-- Every $U \in \mathrm{SU}(2)$ is closed under conjugate transposition:
$U^\dagger \in \mathrm{SU}(2)$. -/
lemma conjTranspose_mem_specialUnitaryGroup
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U.conjTranspose ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨conjTranspose_mem_unitaryGroup hU.1, ?_⟩
  change U.conjTranspose.det = 1
  have hdet : U.det = 1 := hU.2
  rw [Matrix.det_conjTranspose, hdet, star_one]

private lemma norm_mul_exp_neg_arg_mul_I (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) = star z := by
  have h := congr_arg star (Complex.norm_mul_exp_arg_mul_I z)
  rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg] at h
  exact h

private lemma rotZ_mul_mul_rotZ_apply (ψ φ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (rotZ ψ * A * rotZ φ) i j = rotZ ψ i i * A i j * rotZ φ j j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma exp_mul_mul_exp (e₁ z e₂ : ℂ) :
    Complex.exp e₁ * z * Complex.exp e₂ = z * Complex.exp (e₁ + e₂) := by
  rw [mul_comm (Complex.exp e₁) z, mul_assoc, ← Complex.exp_add]

/-- $ZYZ$ Euler decomposition of $\mathrm{SU}(2)$: for every $U \in \mathrm{SU}(2)$, there exist
real angles $\psi, \theta, \varphi \in \mathbb{R}$ with $\theta \in [0, \pi]$ such that
$\mathbf{R}_Z(\psi)\mathbf{R}_Y(\theta)\mathbf{R}_Z(\varphi) = U$. -/
theorem zyz_surjective (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ ψ θ φ : ℝ, θ ∈ Set.Icc 0 Real.pi ∧ rotZ ψ * rotY θ * rotZ φ = U := by
  let a : ℂ := U 0 0
  let c : ℂ := U 1 0
  have hnorm : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := specialUnitaryGroup_norm_sq_add_norm_sq hU
  have ha_sq_le : ‖a‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖c‖]
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, ha_sq_le]
  have ha_ge : -1 ≤ ‖a‖ := by linarith [norm_nonneg a]
  let θ : ℝ := 2 * Real.arccos ‖a‖
  let ψ : ℝ := Complex.arg c - Complex.arg a
  let φ : ℝ := -(Complex.arg c + Complex.arg a)
  have hθ : θ / 2 = Real.arccos ‖a‖ := by dsimp [θ]; ring
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := by
    refine ⟨by linarith [Real.arccos_nonneg ‖a‖], ?_⟩
    have hle : Real.arccos ‖a‖ ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (norm_nonneg a)
    dsimp [θ]; linarith
  have hcos : Real.cos (θ / 2) = ‖a‖ := by rw [hθ, Real.cos_arccos ha_ge ha_le]
  have hsin : Real.sin (θ / 2) = ‖c‖ := by
    rw [hθ, Real.sin_arccos, (by linarith : 1 - ‖a‖ ^ 2 = ‖c‖ ^ 2), Real.sqrt_sq (norm_nonneg c)]
  refine ⟨ψ, θ, φ, hθ_mem, ?_⟩
  ext i j; rw [rotZ_mul_mul_rotZ_apply]
  fin_cases i <;> fin_cases j
  · change rotZ ψ 0 0 * rotY θ 0 0 * rotZ φ 0 0 = U 0 0
    rw [rotZ_apply_zero_zero_eq_exp, rotZ_apply_zero_zero_eq_exp, rotY_apply_zero_zero, hcos,
      exp_mul_mul_exp, (by dsimp [ψ, φ]; push_cast; ring :
        -Complex.I * (ψ / 2) + -Complex.I * (φ / 2) = (Complex.arg a : ℂ) * Complex.I)]
    exact Complex.norm_mul_exp_arg_mul_I a
  · change rotZ ψ 0 0 * rotY θ 0 1 * rotZ φ 1 1 = U 0 1
    rw [specialUnitaryGroup_apply_zero_one hU, rotZ_apply_zero_zero_eq_exp,
      rotZ_apply_one_one_eq_exp, rotY_apply_zero_one, hsin,
      exp_mul_mul_exp, neg_mul, (by dsimp [ψ, φ]; push_cast; ring :
        -Complex.I * (ψ / 2) + Complex.I * (φ / 2) = -((Complex.arg c : ℂ) * Complex.I)),
      norm_mul_exp_neg_arg_mul_I c]
  · change rotZ ψ 1 1 * rotY θ 1 0 * rotZ φ 0 0 = U 1 0
    rw [rotZ_apply_one_one_eq_exp, rotZ_apply_zero_zero_eq_exp, rotY_apply_one_zero, hsin,
      exp_mul_mul_exp, (by dsimp [ψ, φ]; push_cast; ring :
        Complex.I * (ψ / 2) + -Complex.I * (φ / 2) = (Complex.arg c : ℂ) * Complex.I)]
    exact Complex.norm_mul_exp_arg_mul_I c
  · change rotZ ψ 1 1 * rotY θ 1 1 * rotZ φ 1 1 = U 1 1
    rw [specialUnitaryGroup_apply_one_one hU, rotZ_apply_one_one_eq_exp,
      rotZ_apply_one_one_eq_exp, rotY_apply_one_one, hcos, exp_mul_mul_exp,
      (by dsimp [ψ, φ]; push_cast; ring :
        Complex.I * (ψ / 2) + Complex.I * (φ / 2) = -((Complex.arg a : ℂ) * Complex.I))]
    exact norm_mul_exp_neg_arg_mul_I a

/-- $YZY$ Euler decomposition of $\mathrm{SU}(2)$: for every $V \in \mathrm{SU}(2)$, there exist
real angles $\alpha, \beta, \delta \in \mathbb{R}$ such that
$\mathbf{R}_Y(\alpha)\mathbf{R}_Z(\beta)\mathbf{R}_Y(\delta) = V$. -/
theorem yzy_surjective (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hV : V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α β δ : ℝ, rotY α * rotZ β * rotY δ = V := by
  let W := rotX (Real.pi / 2) * V * rotX (-Real.pi / 2)
  have hW : W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (rotX_mem_specialUnitaryGroup (Real.pi / 2)) hV)
      (rotX_mem_specialUnitaryGroup (-Real.pi / 2))
  obtain ⟨ψ, θ, φ, _, hW_eq⟩ := zyz_surjective W hW
  refine ⟨ψ, -θ, φ, ?_⟩
  have hneg : -(Real.pi / 2) = -Real.pi / 2 := by ring
  have hneg' : -(-Real.pi / 2) = Real.pi / 2 := by ring
  have hinv1 : rotX (-Real.pi / 2) * rotX (Real.pi / 2) = 1 := by rw [← hneg', rotX_mul_neg]
  have hinv2 : rotX (Real.pi / 2) * rotX (-Real.pi / 2) = 1 := by rw [← hneg, rotX_mul_neg]
  calc
    rotY ψ * rotZ (-θ) * rotY φ
      = (rotX (-Real.pi / 2) * rotZ ψ * rotX (Real.pi / 2)) *
          (rotX (-Real.pi / 2) * rotY θ * rotX (Real.pi / 2)) *
          (rotX (-Real.pi / 2) * rotZ φ * rotX (Real.pi / 2)) := by
            rw [rotX_neg_pi_div_two_mul_rotZ_mul_rotX_pi_div_two,
              rotX_neg_pi_div_two_mul_rotY_mul_rotX_pi_div_two,
              rotX_neg_pi_div_two_mul_rotZ_mul_rotX_pi_div_two]
    _ = rotX (-Real.pi / 2) * rotZ ψ * (rotX (Real.pi / 2) * rotX (-Real.pi / 2)) *
          rotY θ * (rotX (Real.pi / 2) * rotX (-Real.pi / 2)) *
          rotZ φ * rotX (Real.pi / 2) := by simp only [mul_assoc]
    _ = rotX (-Real.pi / 2) * (rotZ ψ * rotY θ * rotZ φ) * rotX (Real.pi / 2) := by
          rw [hinv2, mul_one, mul_one]; simp only [mul_assoc]
    _ = rotX (-Real.pi / 2) * W * rotX (Real.pi / 2) := by rw [hW_eq]
    _ = (rotX (-Real.pi / 2) * rotX (Real.pi / 2)) * V *
          (rotX (-Real.pi / 2) * rotX (Real.pi / 2)) := by dsimp [W]; simp only [mul_assoc]
    _ = V := by rw [hinv1, one_mul, mul_one]

/-- Surjectivity of $\mathbf{R}^{\mathrm{fwd}}$ onto $\mathrm{SU}(2)$: for every
$U \in \mathrm{SU}(2)$, there exists $\theta \in \mathbb{R}^3$ such that
$\mathbf{R}^{\mathrm{fwd}}(\theta) = U$. -/
theorem rotFwd_surjective (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ θ : EulerAngles, rotFwd θ = U := by
  let V := U * rotZ (-Real.pi / 2)
  have hV : V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ hU (rotZ_mem_specialUnitaryGroup (-Real.pi / 2))
  obtain ⟨α, β, δ, hV_eq⟩ := yzy_surjective V hV
  refine ⟨![α, β + Real.pi / 2, δ], ?_⟩
  rw [rotFwd_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hneg : -(Real.pi / 2) = -Real.pi / 2 := by ring
  have hinv : rotZ (-Real.pi / 2) * rotZ (Real.pi / 2) = 1 := by rw [← hneg, rotZ_neg_mul]
  have hβ : β = (β + Real.pi / 2) + (-Real.pi / 2) := by ring
  calc
    rotY α * rotZ (β + Real.pi / 2) * rotX δ
      = rotY α * rotZ (β + Real.pi / 2) *
          (rotZ (-Real.pi / 2) * rotY δ * rotZ (Real.pi / 2)) := by
            rw [rotZ_neg_pi_div_two_mul_rotY_mul_rotZ_pi_div_two]
    _ = rotY α * (rotZ (β + Real.pi / 2) * rotZ (-Real.pi / 2)) *
          rotY δ * rotZ (Real.pi / 2) := by simp only [mul_assoc]
    _ = (rotY α * rotZ β * rotY δ) * rotZ (Real.pi / 2) := by rw [← rotZ_add, ← hβ]
    _ = U * (rotZ (-Real.pi / 2) * rotZ (Real.pi / 2)) := by rw [hV_eq, mul_assoc]
    _ = U := by rw [hinv, mul_one]

/-- Surjectivity of $\mathbf{R}^{\mathrm{inv}}$ onto $\mathrm{SU}(2)$: for every
$U \in \mathrm{SU}(2)$, there exists $\varphi \in \mathbb{R}^3$ such that
$\mathbf{R}^{\mathrm{inv}}(\varphi) = U$. -/
theorem rotInv_surjective (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ φ : EulerAngles, rotInv φ = U := by
  obtain ⟨φ, hφ⟩ := rotFwd_surjective U.conjTranspose (conjTranspose_mem_specialUnitaryGroup hU)
  refine ⟨φ, ?_⟩
  rw [rotInv_eq_conjTranspose_rotFwd, hφ, Matrix.conjTranspose_conjTranspose]

/-- The image of $\mathbf{R}^{\mathrm{fwd}}$ is the special unitary group $\mathrm{SU}(2)$. -/
theorem range_rotFwd_eq_specialUnitaryGroup :
    Set.range rotFwd =
      (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext U; simp only [Set.mem_range, SetLike.mem_coe]
  exact ⟨fun ⟨θ, hθ⟩ ↦ hθ ▸ rotFwd_mem_specialUnitaryGroup θ, rotFwd_surjective U⟩

/-- The image of $\mathbf{R}^{\mathrm{inv}}$ is the special unitary group $\mathrm{SU}(2)$. -/
theorem range_rotInv_eq_specialUnitaryGroup :
    Set.range rotInv =
      (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext U; simp only [Set.mem_range, SetLike.mem_coe]
  exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ rotInv_mem_specialUnitaryGroup φ, rotInv_surjective U⟩

end Papers.arxiv_2607_16800
