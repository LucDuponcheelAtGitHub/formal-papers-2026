module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Humpherys, "Riccati Stability
   Without Auxiliary Matrices", arXiv:2609.06275, https://arxiv.org/abs/2609.06275v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_06275.MainCharacterization

import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Two-Dimensional Benchmark Example: Exact Resolvent and Metric Identity

Formalizes the first half of Section 4 (`Example 4.1`,
`Riccati_final.tex`, lines 316–353) of Jeffrey Humpherys, *Riccati Stability Without Auxiliary
Matrices* (`arXiv:2609.06275v2`):

1. Benchmark matrices `exampleA`, `exampleB`, and `exampleQ`, Hurwitz stability of `exampleA`,
   its exact spectrum `{-2 ± 2√2 i}`, and positive definiteness of `exampleQ`.
2. Explicit algebraic resolvent formula `G_{A,B}(ω) = (12 - ω^2 + 4 i ω)⁻¹ • exampleNumMat ω`,
   the intertwining identity `(G_{A,B}(ω))ᴴ * Q = Q * G_{A,B}(-ω)`, and the exact
   metric-spectral identity
   `‖Q^{1/2} G_{A,B}(ω) Q^{-1/2}‖₂ ^ 2 = r(G_{A,B}(-ω) G_{A,B}(ω))` (`\eqref{eq:example_exact}`).
3. Exact covariance radius formula `ρ_R(A, B) = sup_ω r(G_{A,B}(-ω) G_{A,B}(ω)) ^ (1 / 2)`.

## Main declarations

- `Papers.arxiv_2609_06275.exampleA`, `exampleB`, `exampleQ`, `exampleA_isHurwitzStable`,
  `exampleA_charpoly`, `exampleA_spectrum`, `exampleQ_posDef`.
- `Papers.arxiv_2609_06275.exampleDelta`, `exampleNumMat`, `resolventFamily_example_eq`,
  `example_resolvent_intertwining`, `exampleQ_ellipsoidalConj_gram`,
  `example_ellipsoidalNorm_sq_eq_spectralRadius`, `example_riccatiCovRadius_eq_sSup_pair_word`.

## Source correspondence & errata

`arXiv:2609.06275v2`, Section 4 (`Riccati_final.tex`:316–353), `\label{ex:2d}` and
`\label{eq:example_exact}`. Source discrepancies: none.
-/

public section

noncomputable section

open Filter Matrix Polynomial Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2609_06275

/-! ### 1. Benchmark Matrices, Hurwitz Spectrum, and Positive Definiteness -/

section ExampleMatrices

/-- State matrix `A` of Example 4.1 (`Riccati_final.tex`:323). -/
def exampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -3 else 3) else (if j = 0 then -3 else -1)

/-- Definitional expansion of `exampleA`. -/
theorem exampleA_def :
    exampleA = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -3 else 3) else (if j = 0 then -3 else -1) := by
  rfl

/-- Entrywise evaluation of `exampleA`. -/
@[simp, grind =]
theorem exampleA_apply (i j : Fin 2) :
    exampleA i j =
      if i = 0 then (if j = 0 then -3 else 3) else (if j = 0 then -3 else -1) := by
  rfl

/-- Delay coupling matrix `B` of Example 4.1 (`Riccati_final.tex`:325). -/
def exampleB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else -(1 / 2 : ℝ))
    else (if j = 0 then -(1 / 2 : ℝ) else -(1 / 2 : ℝ))

/-- Definitional expansion of `exampleB`. -/
theorem exampleB_def :
    exampleB = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else -(1 / 2 : ℝ))
      else (if j = 0 then -(1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
  rfl

/-- Entrywise evaluation of `exampleB`. -/
@[simp, grind =]
theorem exampleB_apply (i j : Fin 2) :
    exampleB i j =
      if i = 0 then (if j = 0 then 1 else -(1 / 2 : ℝ))
      else (if j = 0 then -(1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
  rfl

/-- Ellipsoidal weight matrix `Q` of Example 4.1 (`Riccati_final.tex`:339). -/
def exampleQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 28 else -5) else (if j = 0 then -5 else 13)

/-- Definitional expansion of `exampleQ`. -/
theorem exampleQ_def :
    exampleQ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 28 else -5) else (if j = 0 then -5 else 13) := by
  rfl

/-- Entrywise evaluation of `exampleQ`. -/
@[simp, grind =]
theorem exampleQ_apply (i j : Fin 2) :
    exampleQ i j =
      if i = 0 then (if j = 0 then 28 else -5) else (if j = 0 then -5 else 13) := by
  rfl

/-- `exampleA` is Hurwitz stable (certified via `P = 1`, `-(Aᵀ + A) = diag(6, 2) ≻ 0`). -/
theorem exampleA_isHurwitzStable : exampleA.IsHurwitzStable := by
  have hL_eq : -(exampleAᵀ * 1 + 1 * exampleA) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (6 : ℝ) else 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hL : (-(exampleAᵀ * 1 + 1 * exampleA)).PosDef := by
    rw [hL_eq]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  exact Matrix.isHurwitzStable_of_posDef_lyapunov Matrix.PosDef.one hL

/-- Characteristic polynomial of `exampleA.map Complex.ofReal` is `X^2 + 4 X + 12`. -/
theorem exampleA_charpoly :
    (exampleA.map Complex.ofReal).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (4 : ℂ) * Polynomial.X + Polynomial.C (12 : ℂ) := by
  set Ac : Matrix (Fin 2) (Fin 2) ℂ := exampleA.map Complex.ofReal
  have htr : Ac.trace = (-4 : ℂ) := by
    simp only [Ac, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.map_apply,
      exampleA_apply]
    norm_num
  have hdet : Ac.det = (12 : ℂ) := by
    simp only [Ac, Matrix.det_fin_two, Matrix.map_apply, exampleA_apply]
    norm_num
  rw [Matrix.charpoly_fin_two, htr, hdet, map_neg, neg_mul, sub_neg_eq_add]

/-- The eigenvalues (complex spectrum) of `exampleA` are `-2 ± 2√2 i` (`Riccati_final.tex`:327). -/
theorem exampleA_spectrum :
    spectrum ℂ (exampleA.map Complex.ofReal) =
      {-2 + (2 * Real.sqrt 2 : ℂ) * Complex.I,
        -2 - (2 * Real.sqrt 2 : ℂ) * Complex.I} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, exampleA_charpoly]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsqrt : ((2 * Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (8 : ℂ) := by
    rw [← Complex.ofReal_pow]
    norm_num [mul_pow]
  have hfact : μ ^ 2 + 4 * μ + 12 =
      (μ - (-2 + (2 * Real.sqrt 2 : ℂ) * Complex.I)) *
        (μ - (-2 - (2 * Real.sqrt 2 : ℂ) * Complex.I)) := by
    calc μ ^ 2 + 4 * μ + 12
        = (μ + 2) ^ 2 - (8 : ℂ) * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = (μ + 2) ^ 2 - (((2 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
          rw [mul_pow, ← hsqrt]
      _ = (μ - (-2 + (2 * Real.sqrt 2 : ℂ) * Complex.I)) *
            (μ - (-2 - (2 * Real.sqrt 2 : ℂ) * Complex.I)) := by
          push_cast; ring
  rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- `exampleQ` is symmetric positive definite (`Riccati_final.tex`:339). -/
theorem exampleQ_posDef : exampleQ.PosDef := by
  have hsymm : exampleQ.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hquad : x ⬝ᵥ (exampleQ *ᵥ x) =
      28 * x 0 ^ 2 - 10 * x 0 * x 1 + 13 * x 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, exampleQ_apply]
    norm_num; ring
  have hpos : 0 < x ⬝ᵥ (exampleQ *ᵥ x) := by
    have hsq : 28 * (x ⬝ᵥ (exampleQ *ᵥ x)) =
        (28 * x 0 - 5 * x 1) ^ 2 + 339 * x 1 ^ 2 := by
      rw [hquad]; ring
    by_contra! hle
    have h1 : (28 * x 0 - 5 * x 1) ^ 2 + 339 * x 1 ^ 2 ≤ 0 := by linarith
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (28 * x 0 - 5 * x 1)]
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
  simpa [star_trivial] using hpos

end ExampleMatrices

/-! ### 2. Explicit Resolvent Formula and Exact Metric-Spectral Identity (`eq:example_exact`) -/

section ExactIdentity

/-- Characteristic denominator `det(i ω I - exampleA) = 12 - ω^2 + 4 i ω` of Example 4.1. -/
def exampleDelta (ω : ℝ) : ℂ :=
  ((12 - ω ^ 2 : ℝ) : ℂ) + ((4 * ω : ℝ) : ℂ) * Complex.I

/-- Definitional expansion of `exampleDelta`. -/
theorem exampleDelta_def :
    exampleDelta = fun ω : ℝ ↦ ((12 - ω ^ 2 : ℝ) : ℂ) + ((4 * ω : ℝ) : ℂ) * Complex.I := by
  rfl

/-- Pointwise evaluation of `exampleDelta`. -/
theorem exampleDelta_apply (ω : ℝ) :
    exampleDelta ω = ((12 - ω ^ 2 : ℝ) : ℂ) + ((4 * ω : ℝ) : ℂ) * Complex.I := by
  rfl

/-- Conjugation symmetry `exampleDelta (-ω) = star (exampleDelta ω)`. -/
theorem exampleDelta_neg (ω : ℝ) : exampleDelta (-ω) = star (exampleDelta ω) := by
  apply Complex.ext <;> simp [exampleDelta_apply]

/-- Nonvanishing of `exampleDelta ω` on the real frequency axis `ω : ℝ`. -/
theorem exampleDelta_ne_zero (ω : ℝ) : exampleDelta ω ≠ 0 := by
  intro h0
  have hsq : ‖exampleDelta ω‖ ^ 2 = 0 := by simp [h0]
  have hval : ‖exampleDelta ω‖ ^ 2 = (ω ^ 2 - 4) ^ 2 + 128 := by
    rw [← Complex.normSq_eq_norm_sq, exampleDelta_apply, Complex.normSq_add_mul_I]
    ring
  nlinarith

/-- Squared modulus `‖exampleDelta ω‖ ^ 2 = (ω ^ 2 - 4) ^ 2 + 128`. -/
theorem norm_sq_exampleDelta (ω : ℝ) :
    ‖exampleDelta ω‖ ^ 2 = (ω ^ 2 - 4) ^ 2 + 128 := by
  rw [← Complex.normSq_eq_norm_sq, exampleDelta_apply, Complex.normSq_add_mul_I]
  ring

/-- Polynomial numerator matrix `adj(i ω I - exampleA) * exampleB` of Example 4.1. -/
def exampleNumMat (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then (-(1 / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        else (-2 : ℂ) - ((1 / 2 : ℝ) * ω : ℝ) * Complex.I)
    else
      (if j = 0 then (-(9 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) * ω : ℝ) * Complex.I
        else -(((1 / 2 : ℝ) * ω : ℝ) : ℂ) * Complex.I)

/-- Definitional expansion of `exampleNumMat`. -/
theorem exampleNumMat_def (ω : ℝ) :
    exampleNumMat ω = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then (-(1 / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I
          else (-2 : ℂ) - ((1 / 2 : ℝ) * ω : ℝ) * Complex.I)
      else
        (if j = 0 then (-(9 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) * ω : ℝ) * Complex.I
          else -(((1 / 2 : ℝ) * ω : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Entrywise evaluation of `exampleNumMat`. -/
theorem exampleNumMat_apply (ω : ℝ) (i j : Fin 2) :
    exampleNumMat ω i j =
      if i = 0 then
        (if j = 0 then (-(1 / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I
          else (-2 : ℂ) - ((1 / 2 : ℝ) * ω : ℝ) * Complex.I)
      else
        (if j = 0 then (-(9 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) * ω : ℝ) * Complex.I
          else -(((1 / 2 : ℝ) * ω : ℝ) : ℂ) * Complex.I) := by
  rfl

private lemma example_resolvent_mul_num (ω : ℝ) :
    ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - exampleA.map Complex.ofReal) *
        exampleNumMat ω =
      exampleDelta ω • exampleB.map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, exampleA_apply, exampleB_apply, exampleNumMat_apply, exampleDelta_apply,
      Fin.sum_univ_two, Fin.isValue, smul_eq_mul, ↓reduceIte, Fin.reduceEq]
  all_goals push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- Explicit rational resolvent formula `G_{exampleA, exampleB}(ω) = Δ(ω)⁻¹ • N(ω)`. -/
theorem resolventFamily_example_eq (ω : ℝ) :
    resolventFamily exampleA exampleB ω = (exampleDelta ω)⁻¹ • exampleNumMat ω := by
  set R : Matrix (Fin 2) (Fin 2) ℂ :=
    (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - exampleA.map Complex.ofReal
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp
    (isUnit_I_smul_sub_ofReal_of_isHurwitzStable exampleA_isHurwitzStable ω)
  have hRinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
  have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ R⁻¹ * M)
    (example_resolvent_mul_num ω)
  change R⁻¹ * (R * exampleNumMat ω) =
    R⁻¹ * (exampleDelta ω • exampleB.map Complex.ofReal) at hmul
  rw [← Matrix.mul_assoc, hRinv, Matrix.one_mul, Matrix.mul_smul, ← resolventFamily_eq] at hmul
  calc resolventFamily exampleA exampleB ω
      = (exampleDelta ω)⁻¹ • (exampleDelta ω • resolventFamily exampleA exampleB ω) := by
          rw [smul_smul, inv_mul_cancel₀ (exampleDelta_ne_zero ω), one_smul]
    _ = (exampleDelta ω)⁻¹ • exampleNumMat ω := by rw [← hmul]

private lemma isSymm_exampleQ_mul_resolvent (ω : ℝ) :
    (exampleQ.map Complex.ofReal * resolventFamily exampleA exampleB ω).IsSymm := by
  rw [resolventFamily_example_eq, Matrix.mul_smul]
  have hQN : (exampleQ.map Complex.ofReal * exampleNumMat ω).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply, exampleQ_apply,
        exampleNumMat_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    all_goals push_cast; ring
  rw [Matrix.IsSymm, Matrix.transpose_smul, hQN.eq]

/-- **Intertwining identity**: `(G_{A,B}(ω))ᴴ * Q = Q * G_{A,B}(-ω)` for all `ω : ℝ`. -/
theorem example_resolvent_intertwining (ω : ℝ) :
    (resolventFamily exampleA exampleB ω)ᴴ * exampleQ.map Complex.ofReal =
      exampleQ.map Complex.ofReal * resolventFamily exampleA exampleB (-ω) := by
  have hGh : (resolventFamily exampleA exampleB ω)ᴴ =
      (resolventFamily exampleA exampleB (-ω))ᵀ := by
    rw [resolventFamily_neg_freq]
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hQsymm : (exampleQ.map Complex.ofReal)ᵀ = exampleQ.map Complex.ofReal := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  rw [hGh]
  calc (resolventFamily exampleA exampleB (-ω))ᵀ * exampleQ.map Complex.ofReal
      = (resolventFamily exampleA exampleB (-ω))ᵀ * (exampleQ.map Complex.ofReal)ᵀ := by
          conv_lhs => rhs; rw [← hQsymm]
    _ = (exampleQ.map Complex.ofReal * resolventFamily exampleA exampleB (-ω))ᵀ := by
          rw [Matrix.transpose_mul]
    _ = exampleQ.map Complex.ofReal * resolventFamily exampleA exampleB (-ω) :=
          (isSymm_exampleQ_mul_resolvent (-ω)).eq

/-- Complexification `exampleQ.map Complex.ofReal` is Hermitian positive definite. -/
theorem posDef_map_ofReal_exampleQ : (exampleQ.map Complex.ofReal).PosDef := by
  have hsymm : (exampleQ.map Complex.ofReal).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  let x : Fin 2 → ℝ := fun i ↦ (v i).re
  let y : Fin 2 → ℝ := fun i ↦ (v i).im
  have hre : (star v ⬝ᵥ (exampleQ.map Complex.ofReal *ᵥ v)).re =
      x ⬝ᵥ (exampleQ *ᵥ x) + y ⬝ᵥ (exampleQ *ᵥ y) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
      Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_mul, sub_neg_eq_add,
      ← Finset.sum_add_distrib, Complex.im_ofReal_mul, x, y]
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hall
    exact hv (funext fun i ↦ Complex.ext (congrFun hall.1 i) (congrFun hall.2 i))
  refine RCLike.pos_iff.mpr ⟨?_, by simpa using hsymm.im_star_dotProduct_mulVec_self v⟩
  rw [RCLike.re_to_complex, hre]
  rcases hxy with hx | hy
  exacts [add_pos_of_pos_of_nonneg (by simpa using exampleQ_posDef.dotProduct_mulVec_pos hx)
      (by simpa using exampleQ_posDef.posSemidef.dotProduct_mulVec_nonneg y),
    add_pos_of_nonneg_of_pos (by simpa using exampleQ_posDef.posSemidef.dotProduct_mulVec_nonneg x)
      (by simpa using exampleQ_posDef.dotProduct_mulVec_pos hy)]

private lemma spectralRadius_conj_eq_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : IsUnit S.det) (X : Matrix n n ℂ) :
    spectralRadius ℂ (S * X * S⁻¹) = spectralRadius ℂ X := by
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hspec : spectrum ℂ (S * X * S⁻¹) = spectrum ℂ X := by
    ext μ
    simp only [spectrum.mem_iff, not_iff_not]
    have heq : algebraMap ℂ (Matrix n n ℂ) μ - S * X * S⁻¹ =
        S * (algebraMap ℂ (Matrix n n ℂ) μ - X) * S⁻¹ := by
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hSS]
    rw [heq]
    constructor
    · intro h
      let U : (Matrix n n ℂ)ˣ := ⟨S, S⁻¹, hSS, hSS'⟩
      have hmid := (U⁻¹.isUnit.mul h).mul U.isUnit
      have hsimp : (↑U⁻¹ : Matrix n n ℂ) * (S * (algebraMap ℂ (Matrix n n ℂ) μ - X) * S⁻¹) *
          (↑U : Matrix n n ℂ) = algebraMap ℂ (Matrix n n ℂ) μ - X := by
        simp only [U, Units.inv_mk, Units.val_mk, Matrix.mul_assoc]
        rw [hSS', Matrix.mul_one, ← Matrix.mul_assoc, hSS', Matrix.one_mul]
      rwa [hsimp] at hmid
    · intro h
      let U : (Matrix n n ℂ)ˣ := ⟨S, S⁻¹, hSS, hSS'⟩
      exact (U.isUnit.mul h).mul U⁻¹.isUnit
  have hq : quasispectrum ℂ (S * X * S⁻¹) = quasispectrum ℂ X := by
    simp [quasispectrum_eq_spectrum_union_zero, hspec]
  simp only [spectralRadius, hq]

/-- Gram identity `Mᴴ * M = S * (G_{A,B}(-ω) * G_{A,B}(ω)) * S⁻¹` for `S = CFC.sqrt Qℂ` and
`M = S * G_{A,B}(ω) * S⁻¹`. -/
theorem exampleQ_ellipsoidalConj_gram (ω : ℝ) :
    let Qℂ := exampleQ.map Complex.ofReal
    let S := CFC.sqrt Qℂ
    let M := S * resolventFamily exampleA exampleB ω * S⁻¹
    Mᴴ * M = S * (resolventFamily exampleA exampleB (-ω) * resolventFamily exampleA exampleB ω) *
      S⁻¹ := by
  intro Qℂ S M
  have hQℂ := posDef_map_ofReal_exampleQ
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Qℂ)).isHermitian.eq
  have hSinv_herm : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hS_herm]
  have hSS : S * S = Qℂ := CFC.sqrt_mul_sqrt_self Qℂ hQℂ.posSemidef.nonneg
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (hQℂ.isStrictlyPositive.isUnit_cfcSqrt Qℂ)
  have hSSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  calc Mᴴ * M
      = S⁻¹ * (resolventFamily exampleA exampleB ω)ᴴ * S *
          (S * resolventFamily exampleA exampleB ω * S⁻¹) := by
          simp only [M, Matrix.conjTranspose_mul, hS_herm, hSinv_herm, Matrix.mul_assoc]
    _ = S⁻¹ * ((resolventFamily exampleA exampleB ω)ᴴ * Qℂ) *
          resolventFamily exampleA exampleB ω * S⁻¹ := by
          rw [← hSS]; simp only [Matrix.mul_assoc]
    _ = S⁻¹ * (Qℂ * resolventFamily exampleA exampleB (-ω)) *
          resolventFamily exampleA exampleB ω * S⁻¹ := by
          rw [example_resolvent_intertwining]
    _ = (S⁻¹ * S) * S *
          (resolventFamily exampleA exampleB (-ω) * resolventFamily exampleA exampleB ω) *
          S⁻¹ := by
          rw [← hSS]; simp only [Matrix.mul_assoc]
    _ = S * (resolventFamily exampleA exampleB (-ω) * resolventFamily exampleA exampleB ω) *
          S⁻¹ := by
          rw [hSSinv, Matrix.one_mul]

/-- **Exact metric-spectral identity (`\eqref{eq:example_exact}`, `Riccati_final.tex`:342–346)**:
for every `ω : ℝ`,
`‖Q^{1/2} G_{A,B}(ω) Q^{-1/2}‖₂ ^ 2 = r(G_{A,B}(-ω) G_{A,B}(ω))`. -/
theorem example_ellipsoidalNorm_sq_eq_spectralRadius (ω : ℝ) :
    ‖CFC.sqrt (exampleQ.map Complex.ofReal) * resolventFamily exampleA exampleB ω *
        (CFC.sqrt (exampleQ.map Complex.ofReal))⁻¹‖ ^ 2 =
      (spectralRadius ℂ
        (resolventFamily exampleA exampleB (-ω) * resolventFamily exampleA exampleB ω)).toReal := by
  set Qℂ := exampleQ.map Complex.ofReal
  set S := CFC.sqrt Qℂ
  set M := S * resolventFamily exampleA exampleB ω * S⁻¹
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp
      (posDef_map_ofReal_exampleQ.isStrictlyPositive.isUnit_cfcSqrt Qℂ)
  calc ‖M‖ ^ 2
      = (spectralRadius ℂ (star M * M)).toReal :=
          (CStarAlgebra.toReal_spectralRadius_star_mul_self_eq_norm_sq M).symm
    _ = (spectralRadius ℂ (Mᴴ * M)).toReal := rfl
    _ = (spectralRadius ℂ
          (S * (resolventFamily exampleA exampleB (-ω) * resolventFamily exampleA exampleB ω) *
            S⁻¹)).toReal := by
          rw [exampleQ_ellipsoidalConj_gram]
    _ = (spectralRadius ℂ
          (resolventFamily exampleA exampleB (-ω) *
            resolventFamily exampleA exampleB ω)).toReal := by
          rw [spectralRadius_conj_eq_of_isUnit hS_det]

/-- **Exact covariance radius evaluation (`Riccati_final.tex`:347–353)**:
`ρ_R(A, B) = sup_{ω ∈ ℝ} r(G_{A,B}(-ω) G_{A,B}(ω)) ^ (1 / 2)`. -/
theorem example_riccatiCovRadius_eq_sSup_pair_word :
    riccatiCovRadius exampleA exampleB =
      sSup (Set.range fun ω : ℝ ↦
        ((spectralRadius ℂ
          (resolventFamily exampleA exampleB (-ω) *
            resolventFamily exampleA exampleB ω)).toReal) ^ (1 / 2 : ℝ)) := by
  set Qℂ := exampleQ.map Complex.ofReal
  set S := CFC.sqrt Qℂ
  have hbdd_word : BddAbove (Set.range fun ω : ℝ ↦
      ((spectralRadius ℂ
        (resolventFamily exampleA exampleB (-ω) *
          resolventFamily exampleA exampleB ω)).toReal) ^ (1 / 2 : ℝ)) := by
    refine ⟨sSup (Set.range fun ω : ℝ ↦ ‖S * resolventFamily exampleA exampleB ω * S⁻¹‖), ?_⟩
    rintro _ ⟨ω, rfl⟩
    dsimp only
    rw [← example_ellipsoidalNorm_sq_eq_spectralRadius ω, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)]
    exact le_csSup (bddAbove_ellipsoidalNorm_resolventRange exampleA_isHurwitzStable Qℂ) ⟨ω, rfl⟩
  have hbdd_H : BddBelow ((fun H : Matrix (Fin 2) (Fin 2) ℂ ↦
      sSup (Set.range fun ω : ℝ ↦
        ‖CFC.sqrt H * resolventFamily exampleA exampleB ω * (CFC.sqrt H)⁻¹‖)) ''
      {H : Matrix (Fin 2) (Fin 2) ℂ | H.PosDef}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨H, _, rfl⟩
    exact le_csSup_of_le
      (bddAbove_ellipsoidalNorm_resolventRange exampleA_isHurwitzStable H) ⟨0, rfl⟩
      (norm_nonneg _)
  refine le_antisymm ?_ ?_
  · rw [riccatiCovRadius_eq_sInf_sSup_ellipsoidalNorm_range exampleA_isHurwitzStable]
    refine (csInf_le hbdd_H ⟨Qℂ, posDef_map_ofReal_exampleQ, rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ω, rfl⟩
    have hnorm : ‖CFC.sqrt Qℂ * resolventFamily exampleA exampleB ω * (CFC.sqrt Qℂ)⁻¹‖ =
        ((spectralRadius ℂ
          (resolventFamily exampleA exampleB (-ω) *
            resolventFamily exampleA exampleB ω)).toReal) ^ (1 / 2 : ℝ) := by
      rw [← example_ellipsoidalNorm_sq_eq_spectralRadius ω, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (norm_nonneg _)]
    dsimp only
    rw [hnorm]
    exact le_csSup hbdd_word ⟨ω, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ω, rfl⟩
    let ωSeq : Fin 2 → ℝ := fun j ↦ if j = 0 then -ω else ω
    have hprod : (List.ofFn fun j : Fin 2 ↦ resolventFamily exampleA exampleB (ωSeq j)).prod =
        resolventFamily exampleA exampleB (-ω) * resolventFamily exampleA exampleB ω := by
      simp [List.ofFn_succ, ωSeq]
    simpa only [Nat.cast_ofNat, hprod] using
      spectralRadius_prod_rpow_resolventFamily_le_riccatiCovRadius
        exampleA_isHurwitzStable (B := exampleB) (k := 2) (by decide) ωSeq

end ExactIdentity

end Papers.arxiv_2609_06275
