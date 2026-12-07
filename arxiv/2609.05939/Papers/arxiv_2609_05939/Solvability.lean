module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Rahuldev Ghorai, "A
   structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order
   PDEs", arXiv:2609.05939, https://arxiv.org/abs/2609.05939. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_05939.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algebraic Solvability and Schur-Complement Reduction (`arXiv:2609.05939`)

This module formalizes the solvability analysis: Schur-complement
elimination of $w^*$, symmetric positive definiteness of $L_w$, $L_w^{-1}$, $A_{\psi^*}$, and
$A_{\mathbf{q}^*}$, and equivalence with the coupled linear system for $(\psi^*, \mathbf{q}^*)$
from Barthwal and Ghorai, *"A structure-preserving implicit-explicit method for a hyperbolic
approximation of fourth-order PDEs"* (`arXiv:2609.05939`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_05939.lwMatrix`, `Papers.arxiv_2609_05939.L_w_posDef`,
  `Papers.arxiv_2609_05939.L_w_isUnit`, `Papers.arxiv_2609_05939.L_w_inv_posDef`,
  `Papers.arxiv_2609_05939.wstar_recovery`: positive definiteness and invertibility of $L_w$
  and recovery formula Eq. (3.58) (`main.tex:1462`) for $w^*$.
* `Papers.arxiv_2609_05939.aPsiMatrix`, `Papers.arxiv_2609_05939.A_psi_posDef`,
  `Papers.arxiv_2609_05939.A_psi_isUnit`,
  `Papers.arxiv_2609_05939.aQScalarMatrix`, `Papers.arxiv_2609_05939.aQMatrix`,
  `Papers.arxiv_2609_05939.A_q_posDef`, `Papers.arxiv_2609_05939.A_q_isUnit`:
  positive definiteness and invertibility of $A_{\psi^*}$ and $A_{\mathbf{q}^*}$.
* `Papers.arxiv_2609_05939.coupledLinMap`, `Papers.arxiv_2609_05939.coupledRhs`,
  `Papers.arxiv_2609_05939.predictorStep_iff_coupledSystem`,
  `Papers.arxiv_2609_05939.coupledLinMap_injective`,
  `Papers.arxiv_2609_05939.coupledLinMap_bijective`,
  `Papers.arxiv_2609_05939.coupledSystem_existsUnique`: coupled linear system
  Eq. (3.59) (`main.tex:1519`) and its equivalence and invertibility.

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * Section 3.4 (`main.tex:1447-1557`): `lwMatrix`, `L_w_posDef`, `L_w_isUnit`,
    `L_w_inv_posDef`, `wstar_recovery`, `aPsiMatrix`,
    `A_psi_posDef`, `A_psi_isUnit`, `aQMatrix`, `A_q_posDef`, `A_q_isUnit`,
    `rhsPsi`, `rhsQ`, `coupledLinMap`, `coupledRhs`, `predictorStep_iff_coupledSystem`,
    `coupledLinMap_injective`, `coupledLinMap_bijective`, `coupledSystem_existsUnique`.

## Formalization Notes

None in formal claims (prose on L1461 of `main.tex` momentarily refers to a negative definite
matrix before concluding that $L_w$ is positive definite and invertible; under periodic boundary
conditions $-\Delta_h$ is positive semidefinite, so $L_w = I - \frac{\Delta t}{\epsilon} s
\Delta_h$ is symmetric positive definite and invertible).
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### Algebraic Solvability and Schur-Complement Reduction -/

/-- The implicit $w^*$-operator matrix $L_w = I - \frac{\Delta t}{\epsilon} s\,\Delta_h$
(`main.tex` L1459). -/
noncomputable def lwMatrix {d N : ℕ} (S : SchemeParams d N) :
    Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ :=
  1 - ((S.dt / S.eps) * S.s) • laplacianMatrix (d := d) (N := N) S.dx

/-- Explicit defining formula for `lwMatrix`. -/
lemma lwMatrix_def {d N : ℕ} (S : SchemeParams d N) :
    lwMatrix S = 1 - ((S.dt / S.eps) * S.s) • laplacianMatrix (d := d) (N := N) S.dx := by
  rfl

/-- Matrix-vector action of `lwMatrix S`. -/
lemma lwMatrix_mulVec {d N : ℕ} [NeZero N] (S : SchemeParams d N) (w : (Fin d → ZMod N) → ℝ) :
    lwMatrix S *ᵥ w = fun j ↦ w j - (S.dt / S.eps) * S.s * laplacian S.dx w j := by
  rw [lwMatrix_def S, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    laplacianMatrix_mulVec]
  ext j
  simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- The matrix $L_w = I - \frac{\Delta t}{\epsilon} s\,\Delta_h$ is symmetric positive definite
(`main.tex` L1461). -/
theorem L_w_posDef {d N : ℕ} [NeZero N] (S : SchemeParams d N) :
    (lwMatrix S).PosDef := by
  have hα : 0 ≤ (S.dt / S.eps) * S.s := mul_nonneg (div_pos S.dt_pos S.eps_pos).le S.s_pos.le
  exact posDef_one_sub_smul_laplacianMatrix S.dx_pos hα

/-- The matrix $L_w$ is invertible (`IsUnit`, `main.tex` L1461). -/
theorem L_w_isUnit {d N : ℕ} [NeZero N] (S : SchemeParams d N) :
    IsUnit (lwMatrix S) :=
  (L_w_posDef S).isUnit

/-- The inverse $L_w^{-1}$ is symmetric positive definite (`main.tex` L1503). -/
theorem L_w_inv_posDef {d N : ℕ} [NeZero N] (S : SchemeParams d N) :
    (lwMatrix S)⁻¹.PosDef :=
  (L_w_posDef S).inv

/-- Recovery formula Eq. (3.58) (`main.tex:1462-1470`): the predictor
$w^*$-update equation is equivalent to
$w^* = L_w^{-1}\left(w^n + \frac{\Delta t}{\epsilon}\psi^*
+ \frac{\Delta t}{\epsilon}\gamma(1-\epsilon)\nabla_h^- \cdot \mathbf{p}^*\right)$. -/
theorem wstar_recovery {d N : ℕ} [NeZero N] (S : SchemeParams d N) (Un Ustar : GridState d N) :
    (∀ j : Fin d → ZMod N,
        (Ustar.w j - Un.w j) / S.dt =
          (1 / S.eps) *
            (Ustar.ψ j + S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j +
              S.s * laplacian S.dx Ustar.w j)) ↔
      Ustar.w =
        (lwMatrix S)⁻¹ *ᵥ
          (fun j ↦ Un.w j + (S.dt / S.eps) * Ustar.ψ j +
            (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j) := by
  have hdt : S.dt ≠ 0 := S.dt_pos.ne'
  have hdet : IsUnit (lwMatrix S).det := (Matrix.isUnit_iff_isUnit_det _).mp (L_w_isUnit S)
  let rhs : (Fin d → ZMod N) → ℝ := fun j ↦
    Un.w j + (S.dt / S.eps) * Ustar.ψ j +
      (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j
  have heq_mulVec :
      (∀ j : Fin d → ZMod N,
          (Ustar.w j - Un.w j) / S.dt =
            (1 / S.eps) *
              (Ustar.ψ j + S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j +
                S.s * laplacian S.dx Ustar.w j)) ↔
        lwMatrix S *ᵥ Ustar.w = rhs := by
    rw [lwMatrix_mulVec, funext_iff]
    refine forall_congr' fun j ↦ ?_
    constructor <;> intro hj
    · have hmul := (div_eq_iff hdt).mp hj
      dsimp only [rhs]
      linarith [show (1 / S.eps) *
          (Ustar.ψ j + S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j +
            S.s * laplacian S.dx Ustar.w j) * S.dt =
          (S.dt / S.eps) * Ustar.ψ j +
            (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j +
            (S.dt / S.eps) * S.s * laplacian S.dx Ustar.w j by ring]
    · dsimp only [rhs] at hj
      refine (div_eq_iff hdt).mpr ?_
      linarith [show (1 / S.eps) *
          (Ustar.ψ j + S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j +
            S.s * laplacian S.dx Ustar.w j) * S.dt =
          (S.dt / S.eps) * Ustar.ψ j +
            (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j +
            (S.dt / S.eps) * S.s * laplacian S.dx Ustar.w j by ring]
  rw [heq_mulVec]
  constructor
  · intro h
    calc
      Ustar.w = (1 : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) *ᵥ Ustar.w := by
        rw [Matrix.one_mulVec]
      _ = ((lwMatrix S)⁻¹ * lwMatrix S) *ᵥ Ustar.w := by
        rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (lwMatrix S)⁻¹ *ᵥ (lwMatrix S *ᵥ Ustar.w) := by
        rw [Matrix.mulVec_mulVec]
      _ = (lwMatrix S)⁻¹ *ᵥ rhs := by rw [h]
  · intro h
    calc
      lwMatrix S *ᵥ Ustar.w = lwMatrix S *ᵥ ((lwMatrix S)⁻¹ *ᵥ rhs) := by rw [h]
      _ = (lwMatrix S * (lwMatrix S)⁻¹) *ᵥ rhs := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) *ᵥ rhs := by
        rw [Matrix.mul_nonsing_inv _ hdet]
      _ = rhs := Matrix.one_mulVec rhs

/-- Schur-complement operator $A_{\psi^*} = I + \frac{\Delta t^2}{\epsilon^2} L_w^{-1}$
(`main.tex` L1490, L1537). -/
noncomputable def aPsiMatrix {d N : ℕ} [NeZero N] (S : SchemeParams d N) :
    Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ :=
  1 + (S.dt ^ 2 / S.eps ^ 2) • (lwMatrix S)⁻¹

/-- Explicit defining formula for `aPsiMatrix`. -/
lemma aPsiMatrix_def {d N : ℕ} [NeZero N] (S : SchemeParams d N) :
    aPsiMatrix S = 1 + (S.dt ^ 2 / S.eps ^ 2) • (lwMatrix S)⁻¹ := by rfl

/-- The operator $A_{\psi^*} = I + \frac{\Delta t^2}{\epsilon^2} L_w^{-1}$ is symmetric positive
definite (`main.tex` L1503–1505). -/
theorem A_psi_posDef {d N : ℕ} [NeZero N] (S : SchemeParams d N) :
    (aPsiMatrix S).PosDef := by
  have hc : 0 < S.dt ^ 2 / S.eps ^ 2 :=
    div_pos (sq_pos_of_pos S.dt_pos) (sq_pos_of_pos S.eps_pos)
  exact Matrix.PosDef.one.add ((L_w_inv_posDef S).smul hc)

/-- The operator $A_{\psi^*}$ is invertible (`IsUnit`, `main.tex` L1505). -/
theorem A_psi_isUnit {d N : ℕ} [NeZero N] (S : SchemeParams d N) :
    IsUnit (aPsiMatrix S) :=
  (A_psi_posDef S).isUnit

/-- Scalar diagonal block of $A_{\mathbf{q}^*}$ acting on each spatial component:
$I + \frac{\Delta t}{\epsilon} \mathrm{diag}(\mathcal{M}(u^n)^{-1})
- \frac{\Delta t}{\epsilon} r\,\Delta_h$ (`main.tex` L1510–1511, L1538). -/
noncomputable def aQScalarMatrix {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ :=
  1 + Matrix.diagonal (fun j ↦ (S.dt / S.eps) * (1 / P.M (Un.u j))) -
    ((S.dt / S.eps) * S.r) • laplacianMatrix (d := d) (N := N) S.dx

/-- Explicit defining formula for `aQScalarMatrix`. -/
lemma aQScalarMatrix_def {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) :
    aQScalarMatrix P S Un =
      1 + Matrix.diagonal (fun j ↦ (S.dt / S.eps) * (1 / P.M (Un.u j))) -
        ((S.dt / S.eps) * S.r) • laplacianMatrix S.dx := by rfl

/-- Matrix-vector action of `aQScalarMatrix`. -/
lemma aQScalarMatrix_mulVec {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) (f : (Fin d → ZMod N) → ℝ) :
    aQScalarMatrix P S Un *ᵥ f =
      fun j ↦ f j + (S.dt / S.eps) * (1 / P.M (Un.u j)) * f j -
        (S.dt / S.eps) * S.r * laplacian S.dx f j := by
  rw [aQScalarMatrix_def P S Un, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, laplacianMatrix_mulVec]
  ext j
  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]

/-- The scalar block `aQScalarMatrix` is symmetric positive definite whenever
`∀ j, 0 < P.M (Un.u j)`. -/
theorem A_q_scalar_posDef {d N : ℕ} [NeZero N] {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    (aQScalarMatrix P S Un).PosDef := by
  have heq : aQScalarMatrix P S Un =
      (1 - ((S.dt / S.eps) * S.r) • laplacianMatrix (d := d) (N := N) S.dx) +
        Matrix.diagonal (fun j ↦ (S.dt / S.eps) * (1 / P.M (Un.u j))) := by
    rw [aQScalarMatrix_def]
    abel
  rw [heq]
  have h1 : (1 - ((S.dt / S.eps) * S.r) • laplacianMatrix (d := d) (N := N) S.dx).PosDef :=
    posDef_one_sub_smul_laplacianMatrix S.dx_pos
      (mul_nonneg (div_pos S.dt_pos S.eps_pos).le S.r_pos.le)
  have h2 : (Matrix.diagonal (fun j ↦ (S.dt / S.eps) * (1 / P.M (Un.u j)))).PosDef := by
    refine Matrix.PosDef.diagonal fun j ↦ ?_
    exact mul_pos (div_pos S.dt_pos S.eps_pos) (one_div_pos.mpr (hM j))
  exact h1.add h2

/-- Full vector-field operator matrix
$A_{\mathbf{q}^*} = I + \frac{\Delta t}{\epsilon}\frac{1}{\mathcal{M}(u^n)}
- \frac{\Delta t}{\epsilon} r\,\Delta_h$ on `(Fin d → ZMod N) × Fin d` (`main.tex` L1538). -/
noncomputable def aQMatrix {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) :
    Matrix ((Fin d → ZMod N) × Fin d) ((Fin d → ZMod N) × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then aQScalarMatrix P S Un p.1 q.1 else 0

/-- Explicit defining formula for `aQMatrix`. -/
lemma aQMatrix_def {d N : ℕ} (P : ModelParams) (S : SchemeParams d N) (Un : GridState d N) :
    aQMatrix P S Un =
      Matrix.of fun p q ↦ if p.2 = q.2 then aQScalarMatrix P S Un p.1 q.1 else 0 := by rfl

@[simp]
lemma aQMatrix_apply {d N : ℕ} (P : ModelParams) (S : SchemeParams d N) (Un : GridState d N)
    (p q : (Fin d → ZMod N) × Fin d) :
    aQMatrix P S Un p q = if p.2 = q.2 then aQScalarMatrix P S Un p.1 q.1 else 0 := by rfl

/-- Componentwise matrix-vector action of `aQMatrix` via `aQScalarMatrix`. -/
lemma aQMatrix_mulVec_apply {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) (x : (Fin d → ZMod N) × Fin d → ℝ) (j : Fin d → ZMod N) (β : Fin d) :
    (aQMatrix P S Un *ᵥ x) (j, β) =
      (aQScalarMatrix P S Un *ᵥ (fun k ↦ x (k, β))) j := by
  simp only [Matrix.mulVec, dotProduct, aQMatrix_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ γ : Fin d,
      (if β = γ then aQScalarMatrix P S Un j k else 0) * x (k, γ) =
        if γ = β then aQScalarMatrix P S Un j k * x (k, γ) else 0 := by
    intro γ
    by_cases h : γ = β
    · subst h; simp
    · have h' : β ≠ γ := Ne.symm h
      simp [h, h']
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Action of `aQMatrix` on a flattened vector grid function `q`. -/
lemma aQMatrix_mulVec_vec {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) (q : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) (β : Fin d) :
    (aQMatrix P S Un *ᵥ (fun p ↦ q p.1 p.2)) (j, β) =
      q j β + (S.dt / S.eps) * (1 / P.M (Un.u j)) * q j β -
        (S.dt / S.eps) * S.r * vecLaplacian S.dx q j β := by
  rw [aQMatrix_mulVec_apply P S Un, aQScalarMatrix_mulVec P S Un]
  rfl

/-- The full block-diagonal operator matrix $A_{\mathbf{q}^*}$ is symmetric positive definite
whenever `∀ j, 0 < P.M (Un.u j)` (`main.tex` L1538). -/
theorem A_q_posDef {d N : ℕ} [NeZero N] {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    (aQMatrix P S Un).PosDef := by
  have hsc : (aQScalarMatrix P S Un).PosDef := A_q_scalar_posDef hM
  have hsymm_sc : (aQScalarMatrix P S Un).IsSymm := by
    have hh := hsc.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.IsSymm] using hh
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext ⟨j, α⟩ ⟨k, β⟩
    simp only [Matrix.transpose_apply, aQMatrix_apply]
    by_cases h : α = β
    · subst h
      simp only [↓reduceIte]
      exact congrFun (congrFun hsymm_sc.eq j) k
    · have h' : β ≠ α := Ne.symm h
      simp [h, h']
  · intro x hx
    have hquad : star x ⬝ᵥ (aQMatrix P S Un *ᵥ x) =
        ∑ β : Fin d, star (fun j ↦ x (j, β)) ⬝ᵥ
          (aQScalarMatrix P S Un *ᵥ (fun j ↦ x (j, β))) := by
      simp only [dotProduct, star_trivial, Pi.star_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [aQMatrix_mulVec_apply]
    rw [hquad]
    have hex : ∃ p : (Fin d → ZMod N) × Fin d, x p ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨⟨j₀, β₀⟩, hj₀⟩ := hex
    have hslice_ne : (fun j ↦ x (j, β₀)) ≠ 0 := fun h0 ↦ hj₀ (congrFun h0 j₀)
    have hpos_β₀ : 0 < star (fun j ↦ x (j, β₀)) ⬝ᵥ
        (aQScalarMatrix P S Un *ᵥ (fun j ↦ x (j, β₀))) :=
      hsc.dotProduct_mulVec_pos hslice_ne
    have hnn : ∀ β ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ star (fun j ↦ x (j, β)) ⬝ᵥ (aQScalarMatrix P S Un *ᵥ (fun j ↦ x (j, β))) :=
      fun β _ ↦ hsc.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ x (j, β))
    exact Finset.sum_pos' hnn ⟨β₀, Finset.mem_univ β₀, hpos_β₀⟩

/-- The matrix $A_{\mathbf{q}^*}$ is invertible (`IsUnit`, `main.tex` L1538). -/
theorem A_q_isUnit {d N : ℕ} [NeZero N] {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    IsUnit (aQMatrix P S Un) :=
  (A_q_posDef hM).isUnit

/-- Unknown pair `(\psi^*, \mathbf{q}^*)` of the coupled reduced linear system
Eq. (3.59) (`main.tex:1519`). -/
abbrev CoupledUnknown (d N : ℕ) :=
  ((Fin d → ZMod N) → ℝ) × ((Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))

/-- Right-hand side $f_{\psi^n} = \psi^n - \frac{\Delta t}{\epsilon} L_w^{-1}(w^n +
\frac{\Delta t}{\epsilon}\gamma(1-\epsilon)\nabla_h^- \cdot \mathbf{p}^n)$
(`main.tex` L1542–1547). -/
noncomputable def rhsPsi {d N : ℕ} [NeZero N] (S : SchemeParams d N) (Un : GridState d N) :
    (Fin d → ZMod N) → ℝ :=
  fun j ↦ Un.ψ j -
    (S.dt / S.eps) *
      ((lwMatrix S)⁻¹ *ᵥ
        (fun k ↦ Un.w k + (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Un.p k)) j

/-- Explicit defining formula for `rhsPsi`. -/
lemma rhsPsi_def {d N : ℕ} [NeZero N] (S : SchemeParams d N) (Un : GridState d N) :
    rhsPsi S Un =
      fun j ↦ Un.ψ j -
        (S.dt / S.eps) *
          ((lwMatrix S)⁻¹ *ᵥ
            (fun k ↦ Un.w k +
              (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Un.p k)) j := by rfl

/-- Right-hand side $f_{\mathbf{q}^n} = \mathbf{q}^n - \frac{\Delta t}{\epsilon}(1-\epsilon)
\nabla_h^+ \Pi(u^n)$ (`main.tex` L1547–1549). -/
noncomputable def rhsQ {d N : ℕ} (P : ModelParams) (S : SchemeParams d N) (Un : GridState d N) :
    (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ Un.q j - ((S.dt / S.eps) * (1 - S.eps)) • gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j

/-- Explicit defining formula for `rhsQ`. -/
lemma rhsQ_def {d N : ℕ} (P : ModelParams) (S : SchemeParams d N) (Un : GridState d N) :
    rhsQ P S Un =
      fun j ↦ Un.q j -
        ((S.dt / S.eps) * (1 - S.eps)) • gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j := by rfl

/-- Block linear operator of the coupled reduced system Eq. (3.59) (`main.tex:1519-1534`)
acting on `(\psi^*, \mathbf{q}^*)`. -/
noncomputable def coupledLinMap {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) : CoupledUnknown d N →ₗ[ℝ] CoupledUnknown d N where
  toFun pq :=
    (fun j ↦ (aPsiMatrix S *ᵥ pq.1) j + (S.dt / S.eps) * (1 - S.eps) * divBwd S.dx pq.2 j,
     fun j ↦ ((S.dt / S.eps) * (1 - S.eps)) • gradFwd S.dx pq.1 j +
       WithLp.toLp 2 (fun β ↦ (aQMatrix P S Un *ᵥ (fun p ↦ pq.2 p.1 p.2)) (j, β)))
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · ext j
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add, divBwd_add]
      ring
    · ext j β
      have hflat : (fun p : (Fin d → ZMod N) × Fin d ↦ (x.2 p.1 + y.2 p.1) p.2) =
          (fun p ↦ x.2 p.1 p.2) + (fun p ↦ y.2 p.1 p.2) := by
        ext p; simp
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, gradFwd_add]
      rw [hflat, Matrix.mulVec_add]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
  map_smul' c x := by
    refine Prod.ext ?_ ?_
    · ext j
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Matrix.mulVec_smul, divBwd_smul]
      ring
    · ext j β
      have hflat : (fun p : (Fin d → ZMod N) × Fin d ↦ (c • x.2 p.1) p.2) =
          c • (fun p ↦ x.2 p.1 p.2) := by
        ext p; simp
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, gradFwd_smul]
      rw [hflat, Matrix.mulVec_smul]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply]
      ring

@[simp]
lemma coupledLinMap_apply {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) (pq : CoupledUnknown d N) :
    coupledLinMap P S Un pq =
      (fun j ↦ (aPsiMatrix S *ᵥ pq.1) j + (S.dt / S.eps) * (1 - S.eps) * divBwd S.dx pq.2 j,
       fun j ↦ ((S.dt / S.eps) * (1 - S.eps)) • gradFwd S.dx pq.1 j +
         WithLp.toLp 2 (fun β ↦ (aQMatrix P S Un *ᵥ (fun p ↦ pq.2 p.1 p.2)) (j, β))) := by rfl

/-- Right-hand side pair `(f_{\psi^n}, f_{\mathbf{q}^n})` of Eq. (3.59) (`main.tex:1519`). -/
noncomputable def coupledRhs {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) : CoupledUnknown d N :=
  (rhsPsi S Un, rhsQ P S Un)

/-- Explicit defining formula for `coupledRhs`. -/
lemma coupledRhs_def {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) :
    coupledRhs P S Un = (rhsPsi S Un, rhsQ P S Un) := by rfl

/-- Exact equivalence (`main.tex` L1449–1551): `PredictorStep P S Un Ustar` holds if and only if
`u^* = u^n`, `p^* = p^n`, `(\psi^*, \mathbf{q}^*)` solves the coupled linear system
Eq. (3.59), and `w^*` is given by Eq. (3.58). -/
theorem predictorStep_iff_coupledSystem {d N : ℕ} [NeZero N] (P : ModelParams)
    (S : SchemeParams d N) (Un Ustar : GridState d N) (hgamma : S.gamma = P.gamma) :
    PredictorStep P S Un Ustar ↔
      Ustar.u = Un.u ∧ Ustar.p = Un.p ∧
        coupledLinMap P S Un (Ustar.ψ, Ustar.q) = coupledRhs P S Un ∧
        Ustar.w =
          (lwMatrix S)⁻¹ *ᵥ
            (fun j ↦ Un.w j + (S.dt / S.eps) * Ustar.ψ j +
              (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j) := by
  have hdt : S.dt ≠ 0 := S.dt_pos.ne'
  have hsplit_Lw :
      (fun j ↦ Un.w j + (S.dt / S.eps) * Ustar.ψ j +
          (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Un.p j) =
        (S.dt / S.eps) • Ustar.ψ +
          (fun k ↦ Un.w k + (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Un.p k) := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hApsi_mul : ∀ ψ : (Fin d → ZMod N) → ℝ, ∀ j,
      (aPsiMatrix S *ᵥ ψ) j =
        ψ j + (S.dt ^ 2 / S.eps ^ 2) * ((lwMatrix S)⁻¹ *ᵥ ψ) j := by
    intro ψ j
    rw [aPsiMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h
    have hu : Ustar.u = Un.u := funext h.u_eq
    have hp : Ustar.p = Un.p := funext h.p_eq_vec
    have hw_rec := (wstar_recovery S Un Ustar).mp h.w_eq
    refine ⟨hu, hp, ?_, hw_rec⟩
    rw [coupledLinMap_apply, coupledRhs_def]
    refine Prod.ext ?_ ?_
    · ext j
      dsimp only
      have hψ := (div_eq_iff hdt).mp (h.ψ_eq j)
      have hw_j : Ustar.w j =
          (S.dt / S.eps) * ((lwMatrix S)⁻¹ *ᵥ Ustar.ψ) j +
            ((lwMatrix S)⁻¹ *ᵥ
              (fun k ↦ Un.w k +
                (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Un.p k)) j := by
        have h1 := congrFun hw_rec j
        rw [hp, hsplit_Lw, Matrix.mulVec_add, Matrix.mulVec_smul] at h1
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1
      rw [hApsi_mul, rhsPsi_def]
      rw [hw_j] at hψ
      linarith [show -(1 / S.eps) *
          ((S.dt / S.eps) * ((lwMatrix S)⁻¹ *ᵥ Ustar.ψ) j +
            ((lwMatrix S)⁻¹ *ᵥ
              (fun k ↦ Un.w k +
                (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Un.p k)) j +
            (1 - S.eps) * divBwd S.dx Ustar.q j) * S.dt =
          -(S.dt ^ 2 / S.eps ^ 2) * ((lwMatrix S)⁻¹ *ᵥ Ustar.ψ) j -
            (S.dt / S.eps) *
              ((lwMatrix S)⁻¹ *ᵥ
                (fun k ↦ Un.w k +
                  (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Un.p k)) j -
            (S.dt / S.eps) * (1 - S.eps) * divBwd S.dx Ustar.q j by ring]
    · ext j β
      dsimp only
      have hq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v β) (h.q_eq j)
      have hgf : gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j =
          gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j + gradFwd S.dx Ustar.ψ j := by
        rw [hu]
        exact gradFwd_add S.dx (fun k ↦ P.pressure (Un.u k)) Ustar.ψ j
      rw [hgf] at hq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, aQMatrix_mulVec_vec, rhsQ_def] at hq ⊢
      have hmul : Ustar.q j β - Un.q j β =
          S.dt * (-(1 / S.eps) *
            ((1 / P.M (Un.u j)) * Ustar.q j β +
              (1 - S.eps) *
                (gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j β + gradFwd S.dx Ustar.ψ j β) -
              S.r * vecLaplacian S.dx Ustar.q j β)) := by
        have := congrArg (fun z ↦ S.dt * z) hq
        have hdt_cancel :
            S.dt * (1 / S.dt * (Ustar.q j β - Un.q j β)) = Ustar.q j β - Un.q j β := by
          field_simp [hdt]
        linarith
      linarith [show S.dt * (-(1 / S.eps) *
          ((1 / P.M (Un.u j)) * Ustar.q j β +
            (1 - S.eps) *
              (gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j β + gradFwd S.dx Ustar.ψ j β) -
            S.r * vecLaplacian S.dx Ustar.q j β)) =
          -((S.dt / S.eps) * (1 / P.M (Un.u j)) * Ustar.q j β) -
            (S.dt / S.eps) * (1 - S.eps) * gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j β -
            (S.dt / S.eps) * (1 - S.eps) * gradFwd S.dx Ustar.ψ j β +
            (S.dt / S.eps) * S.r * vecLaplacian S.dx Ustar.q j β by ring]
  · rintro ⟨hu, hp, hsys, hw_rec⟩
    rw [coupledLinMap_apply, coupledRhs_def] at hsys
    have hψ_sys : ∀ j,
        (aPsiMatrix S *ᵥ Ustar.ψ) j +
          (S.dt / S.eps) * (1 - S.eps) * divBwd S.dx Ustar.q j = rhsPsi S Un j :=
      fun j ↦ congrFun (congrArg Prod.fst hsys) j
    have hq_sys : ∀ j,
        ((S.dt / S.eps) * (1 - S.eps)) • gradFwd S.dx Ustar.ψ j +
          WithLp.toLp 2 (fun β ↦ (aQMatrix P S Un *ᵥ (fun p ↦ Ustar.q p.1 p.2)) (j, β)) =
          rhsQ P S Un j :=
      fun j ↦ congrFun (congrArg Prod.snd hsys) j
    refine ⟨hgamma, ?_, ?_, ?_, (wstar_recovery S Un Ustar).mpr hw_rec, ?_⟩
    · intro j; rw [hu]; simp
    · intro j
      have hψ := hψ_sys j
      rw [hApsi_mul, rhsPsi_def] at hψ
      have hw_j : Ustar.w j =
          (S.dt / S.eps) * ((lwMatrix S)⁻¹ *ᵥ Ustar.ψ) j +
            ((lwMatrix S)⁻¹ *ᵥ
              (fun k ↦ Un.w k +
                (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Un.p k)) j := by
        have h1 := congrFun hw_rec j
        rw [hp, hsplit_Lw, Matrix.mulVec_add, Matrix.mulVec_smul] at h1
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1
      rw [hw_j]
      refine (div_eq_iff hdt).mpr ?_
      linarith [show -(1 / S.eps) *
          ((S.dt / S.eps) * ((lwMatrix S)⁻¹ *ᵥ Ustar.ψ) j +
            ((lwMatrix S)⁻¹ *ᵥ
              (fun k ↦ Un.w k +
                (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Un.p k)) j +
            (1 - S.eps) * divBwd S.dx Ustar.q j) * S.dt =
          -(S.dt ^ 2 / S.eps ^ 2) * ((lwMatrix S)⁻¹ *ᵥ Ustar.ψ) j -
            (S.dt / S.eps) *
              ((lwMatrix S)⁻¹ *ᵥ
                (fun k ↦ Un.w k +
                  (S.dt / S.eps) * S.gamma * (1 - S.eps) * divBwd S.dx Un.p k)) j -
            (S.dt / S.eps) * (1 - S.eps) * divBwd S.dx Ustar.q j by ring]
    · intro j
      ext β
      have hq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v β) (hq_sys j)
      have hgf : gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j =
          gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j + gradFwd S.dx Ustar.ψ j := by
        rw [hu]
        exact gradFwd_add S.dx (fun k ↦ P.pressure (Un.u k)) Ustar.ψ j
      rw [hgf]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, aQMatrix_mulVec_vec, rhsQ_def] at hq ⊢
      have hmul : Ustar.q j β - Un.q j β =
          S.dt * (-(1 / S.eps) *
            ((1 / P.M (Un.u j)) * Ustar.q j β +
              (1 - S.eps) *
                (gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j β + gradFwd S.dx Ustar.ψ j β) -
              S.r * vecLaplacian S.dx Ustar.q j β)) := by
        linarith [show S.dt * (-(1 / S.eps) *
            ((1 / P.M (Un.u j)) * Ustar.q j β +
              (1 - S.eps) *
                (gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j β + gradFwd S.dx Ustar.ψ j β) -
              S.r * vecLaplacian S.dx Ustar.q j β)) =
            -((S.dt / S.eps) * (1 / P.M (Un.u j)) * Ustar.q j β) -
              (S.dt / S.eps) * (1 - S.eps) * gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j β -
              (S.dt / S.eps) * (1 - S.eps) * gradFwd S.dx Ustar.ψ j β +
              (S.dt / S.eps) * S.r * vecLaplacian S.dx Ustar.q j β by ring]
      have hdiv := congrArg (fun z ↦ (1 / S.dt) * z) hmul
      have hcancel : (1 / S.dt) * (S.dt * (-(1 / S.eps) *
            ((1 / P.M (Un.u j)) * Ustar.q j β +
              (1 - S.eps) *
                (gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j β + gradFwd S.dx Ustar.ψ j β) -
              S.r * vecLaplacian S.dx Ustar.q j β))) =
          -(1 / S.eps) *
            ((1 / P.M (Un.u j)) * Ustar.q j β +
              (1 - S.eps) *
                (gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j β + gradFwd S.dx Ustar.ψ j β) -
              S.r * vecLaplacian S.dx Ustar.q j β) := by field_simp [hdt]
      linarith
    · intro j; rw [hp]; simp

/-- The coupled linear operator of Eq. (3.59) has trivial kernel whenever
`∀ j, 0 < P.M (Un.u j)` (proved directly via positive definiteness of $A_{\psi^*}$ and
$A_{\mathbf{q}^*}$ and the SBP skew-adjointness of $\nabla_h^+$ and $\nabla_h^- \cdot$). -/
theorem coupledLinMap_ker_eq_bot {d N : ℕ} [NeZero N] {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    LinearMap.ker (coupledLinMap P S Un) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ⟨ψ, q⟩ hpq
  rw [LinearMap.mem_ker, coupledLinMap_apply] at hpq
  have h1 : ∀ j, (aPsiMatrix S *ᵥ ψ) j + (S.dt / S.eps) * (1 - S.eps) * divBwd S.dx q j = 0 :=
    fun j ↦ congrFun (congrArg Prod.fst hpq) j
  have h2 : ∀ j β,
      (S.dt / S.eps) * (1 - S.eps) * gradFwd S.dx ψ j β +
        (aQMatrix P S Un *ᵥ (fun p ↦ q p.1 p.2)) (j, β) = 0 := by
    intro j β
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v β)
      (congrFun (congrArg Prod.snd hpq) j)
    simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      WithLp.ofLp_toLp] using hj
  let c : ℝ := (S.dt / S.eps) * (1 - S.eps)
  have hdx_pow : 0 < S.dx ^ d := pow_pos S.dx_pos d
  have hq1 : S.dx ^ d * (star ψ ⬝ᵥ (aPsiMatrix S *ᵥ ψ)) +
      c * discreteInner S.dx ψ (divBwd S.dx q) = 0 := by
    simp only [dotProduct, star_trivial, Pi.star_apply, discreteInner_def]
    have hpt : ∀ j : Fin d → ZMod N,
        ψ j * (aPsiMatrix S *ᵥ ψ) j + c * (ψ j * divBwd S.dx q j) = 0 := by
      intro j
      have hj := h1 j
      have hmul : ψ j * ((aPsiMatrix S *ᵥ ψ) j + c * divBwd S.dx q j) = 0 := by
        rw [hj, mul_zero]
      linarith
    calc
      S.dx ^ d * ∑ j, ψ j * (aPsiMatrix S *ᵥ ψ) j +
          c * (S.dx ^ d * ∑ j, ψ j * divBwd S.dx q j)
          = S.dx ^ d * ∑ j, (ψ j * (aPsiMatrix S *ᵥ ψ) j + c * (ψ j * divBwd S.dx q j)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ = S.dx ^ d * ∑ _j : Fin d → ZMod N, (0 : ℝ) := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ hpt j
      _ = 0 := by simp
  let qFlat : (Fin d → ZMod N) × Fin d → ℝ := fun p ↦ q p.1 p.2
  have hq2 : c * discreteVecInner S.dx (gradFwd S.dx ψ) q +
      S.dx ^ d * (star qFlat ⬝ᵥ (aQMatrix P S Un *ᵥ qFlat)) = 0 := by
    rw [discreteVecInner_eq_sum_coord]
    simp only [dotProduct, star_trivial, Pi.star_apply, discreteInner_def, gradFwd_apply,
      Fintype.sum_prod_type]
    have hpt : ∀ j : Fin d → ZMod N, ∀ β : Fin d,
        c * (diffFwd S.dx β ψ j * q j β) +
          q j β * (aQMatrix P S Un *ᵥ qFlat) (j, β) = 0 := by
      intro j β
      have hjb := h2 j β
      have hmul : q j β * (c * gradFwd S.dx ψ j β + (aQMatrix P S Un *ᵥ qFlat) (j, β)) = 0 := by
        rw [hjb, mul_zero]
      simpa [gradFwd_apply] using (by linarith :
        c * (gradFwd S.dx ψ j β * q j β) + q j β * (aQMatrix P S Un *ᵥ qFlat) (j, β) = 0)
    have hswap : ∑ β : Fin d, S.dx ^ d * ∑ j, diffFwd S.dx β ψ j * q j β =
        S.dx ^ d * ∑ j, ∑ β : Fin d, diffFwd S.dx β ψ j * q j β := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hswap]
    calc
      c * (S.dx ^ d * ∑ j, ∑ β : Fin d, diffFwd S.dx β ψ j * q j β) +
          S.dx ^ d * ∑ j, ∑ β : Fin d, qFlat (j, β) * (aQMatrix P S Un *ᵥ qFlat) (j, β)
          = S.dx ^ d * ∑ j, ∑ β : Fin d,
              (c * (diffFwd S.dx β ψ j * q j β) +
                q j β * (aQMatrix P S Un *ᵥ qFlat) (j, β)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ = S.dx ^ d * ∑ _j : Fin d → ZMod N, ∑ _β : Fin d, (0 : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ hpt j β
      _ = 0 := by simp
  rw [discreteInner_gradFwd_eq_neg_divBwd] at hq2
  have hquad_sum :
      S.dx ^ d * (star ψ ⬝ᵥ (aPsiMatrix S *ᵥ ψ)) +
        S.dx ^ d * (star qFlat ⬝ᵥ (aQMatrix P S Un *ᵥ qFlat)) = 0 := by linarith
  have hApsi : (aPsiMatrix S).PosDef := A_psi_posDef S
  have hAq : (aQMatrix P S Un).PosDef := A_q_posDef hM
  have hψ_nn : 0 ≤ star ψ ⬝ᵥ (aPsiMatrix S *ᵥ ψ) :=
    hApsi.posSemidef.dotProduct_mulVec_nonneg ψ
  have hq_nn : 0 ≤ star qFlat ⬝ᵥ (aQMatrix P S Un *ᵥ qFlat) :=
    hAq.posSemidef.dotProduct_mulVec_nonneg qFlat
  have hψ_zero : ψ = 0 := by
    by_contra hne
    have hpos := hApsi.dotProduct_mulVec_pos hne
    nlinarith
  have hqFlat_zero : qFlat = 0 := by
    by_contra hne
    have hpos := hAq.dotProduct_mulVec_pos hne
    nlinarith
  have hq_zero : q = 0 := by
    ext j β
    exact congrFun hqFlat_zero (j, β)
  exact Prod.ext hψ_zero hq_zero

/-- The coupled linear operator `coupledLinMap P S Un` is injective whenever
`∀ j, 0 < P.M (Un.u j)`. -/
theorem coupledLinMap_injective {d N : ℕ} [NeZero N] {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    Function.Injective (coupledLinMap P S Un) :=
  LinearMap.ker_eq_bot.mp (coupledLinMap_ker_eq_bot hM)

/-- The coupled linear operator `coupledLinMap P S Un` is bijective (invertible) on the
finite-dimensional space `CoupledUnknown d N` whenever `∀ j, 0 < P.M (Un.u j)`. -/
theorem coupledLinMap_bijective {d N : ℕ} [NeZero N] {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    Function.Bijective (coupledLinMap P S Un) := by
  have hinj := coupledLinMap_injective (S := S) hM
  have hsurj : Function.Surjective (coupledLinMap P S Un) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  exact ⟨hinj, hsurj⟩

/-- Existence and uniqueness of the solution `(\psi^*, \mathbf{q}^*)` to the coupled linear system
Eq. (3.59) (`main.tex` L1519–1551). -/
theorem coupledSystem_existsUnique {d N : ℕ} [NeZero N] {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    ∃! pq : CoupledUnknown d N, coupledLinMap P S Un pq = coupledRhs P S Un := by
  have hbij := coupledLinMap_bijective (S := S) hM
  obtain ⟨pq, hpq⟩ := hbij.surjective (coupledRhs P S Un)
  exact ⟨pq, hpq, fun pq' hpq' ↦ hbij.injective (hpq'.trans hpq.symm)⟩

end Papers.arxiv_2609_05939
