module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger, Thomas
   Schuster, "Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
   Materials", arXiv:2605.19896 (v1), https://arxiv.org/abs/2605.19896. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Discrete Bochner Inner Products, $\zeta$-Time-Stepping, and FOM Primal Solver
(`arXiv:2605.19896v1`)

Formalization of the finite-element space-time discretization framework, Gram-matrix inner products,
trapezoidal and $\zeta$-weighted discrete Bochner inner products (`\eqref{eq:disc_bochner_prods}`),
generalized $\zeta$-scheme primal evolution (`\eqref{eq:FOM_primal_PDE_system}`), repaired
block-step equivalence (Remark 3.1 with $\Delta t^2$ forcing scaling), explicit time-stepping
solver, and discrete energy dissipation from Section 3.1 of *Adaptive Reduced-Basis Trust-Region
Methods for Defect Identification in Elastic Materials* (`arXiv:2605.19896v1`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_19896.Q_h`, `Papers.arxiv_2605_19896.FOMData`,
  `Papers.arxiv_2605_19896.IsWellPosedFOM`, `Papers.arxiv_2605_19896.IsAdmissibleFOMSet`,
  `Papers.arxiv_2605_19896.mInner`, `Papers.arxiv_2605_19896.mNormSq`,
  `Papers.arxiv_2605_19896.A_h`, `Papers.arxiv_2605_19896.dA`,
  `Papers.arxiv_2605_19896.S_h`: discrete FEM spaces, Gram matrices, and effective operators.
* `Papers.arxiv_2605_19896.discBochnerInner`,
  `Papers.arxiv_2605_19896.discBochnerInner_eq_trapWeights`,
  `Papers.arxiv_2605_19896.rightBochnerInner`, `Papers.arxiv_2605_19896.zetaStep`,
  `Papers.arxiv_2605_19896.zetaStep_eq_thetaWeight`, `Papers.arxiv_2605_19896.zetaBochnerInner`,
  `Papers.arxiv_2605_19896.mInner_sub_zetaStep`,
  `Papers.arxiv_2605_19896.half_mNormSq_sub_le_mInner_sub_zetaStep`: discrete Bochner inner
  products (`\eqref{eq:disc_bochner_prods}`) and $\zeta$-step energy identities.
* `Papers.arxiv_2605_19896.IsPrimalODE`, `Papers.arxiv_2605_19896.IsPrimalBlockSystem`,
  `Papers.arxiv_2605_19896.isPrimalODE_iff_blockSystem`,
  `Papers.arxiv_2605_19896.isPrimalODE_implies_u_step`,
  `Papers.arxiv_2605_19896.eq_div_zeta_sub_of_zetaStep`,
  `Papers.arxiv_2605_19896.primalSolveU`, `Papers.arxiv_2605_19896.primalSolveV`,
  `Papers.arxiv_2605_19896.IsFOMPrimalODE`, `Papers.arxiv_2605_19896.fomPrimalU`,
  `Papers.arxiv_2605_19896.fomPrimalV`, `Papers.arxiv_2605_19896.existsUnique_fomPrimal`,
  `Papers.arxiv_2605_19896.fomPrimal_energy_dissipation`,
  `Papers.arxiv_2605_19896.sum_fomPrimal_energy_dissipation`: FOM primal $\zeta$-scheme
  well-posedness and mechanical energy dissipation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19896v1`), Section 3.1: `\eqref{eq:disc_bochner_prods}`,
`\eqref{eq:FOM_primal_PDE_system}`, and Remark 3.1.

## Formalization Notes

* Remark 3.1 (`main.tex:675`, `731`, `744`, `752`, `843`): the block-step equations in `main.tex`
  write $\zeta \Delta t \bm{R}$ instead of $\zeta (\Delta t)^2 \bm{R}$;
  `isPrimalODE_implies_u_step` formalizes the exact $(\Delta t)^2$-scaled identity equivalent to
  `\eqref{eq:FOM_primal_PDE_system}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open Matrix
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Discrete Finite-Element Operators & Symmetric Positive-Definite Gram Matrices -/

section DiscreteOperators

/-- Finite-element parameter space `Q_h = ℝ^{N_Q}` equipped with the Euclidean norm topology. -/
abbrev Q_h (N_Q : ℕ) : Type := EuclideanSpace ℝ (Fin N_Q)

/-- Pure data bundle for the finite-element discretization of the elastic wave inverse problem. -/
structure FOMData where
  /-- Parameter space dimension `N_Q`. -/
  N_Q : ℕ
  /-- Finite-element state space dimension `N_V`. -/
  N_V : ℕ
  /-- Finite-element observation space dimension `N_C`. -/
  N_C : ℕ
  /-- Number of uniform time steps `K`. -/
  K : ℕ
  /-- Uniform time-step size `\Delta t`. -/
  dt : ℝ
  /-- Generalized trapezoidal time-stepping weight `\zeta`. -/
  ζ : ℝ
  /-- Homogeneous mass density `\rho`. -/
  ρ : ℝ
  /-- Parameter Gram matrix `M_Q`. -/
  M_Q : Matrix (Fin N_Q) (Fin N_Q) ℝ
  /-- Pivot `L^2` mass Gram matrix `M_H`. -/
  M_H : Matrix (Fin N_V) (Fin N_V) ℝ
  /-- Energy `V` Gram matrix `M_V`. -/
  M_V : Matrix (Fin N_V) (Fin N_V) ℝ
  /-- Observation `C` Gram matrix `M_C`. -/
  M_C : Matrix (Fin N_C) (Fin N_C) ℝ
  /-- Discrete observation matrix `C_mat : ℝ^{N_C × N_V}`. -/
  C_mat : Matrix (Fin N_C) (Fin N_V) ℝ
  /-- Baseline stiffness matrix block `A_0`. -/
  A₀ : Matrix (Fin N_V) (Fin N_V) ℝ
  /-- Directional affine stiffness matrix blocks `A_p`. -/
  Ap : Fin N_Q → Matrix (Fin N_V) (Fin N_V) ℝ
  /-- Discrete initial displacement `u_h^0`. -/
  u₀ : Fin N_V → ℝ
  /-- Discrete initial velocity `\dot{u}_h^0`. -/
  v₀ : Fin N_V → ℝ
  /-- Discrete nodal load trajectory `L_h^k`. -/
  l_h : Fin (K + 1) → (Fin N_V → ℝ)
  /-- Discrete noisy observation trajectory `y_h^{\delta,k}`. -/
  y_h_delta : Fin (K + 1) → (Fin N_C → ℝ)

/-- Well-posedness conditions on `F : FOMData` (`0 < K`, `0 < dt`, `ζ ∈ [1/2, 1]`, `0 < ρ`,
positive-definite Gram matrices, and symmetric affine stiffness blocks). -/
@[expose] def IsWellPosedFOM (F : FOMData) : Prop :=
  0 < F.K ∧ 0 < F.dt ∧ F.ζ ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ 0 < F.ρ ∧
    F.M_Q.PosDef ∧ F.M_H.PosDef ∧ F.M_V.PosDef ∧ F.M_C.PosDef ∧
    F.A₀.IsSymm ∧ ∀ p : Fin F.N_Q, (F.Ap p).IsSymm

lemma isWellPosedFOM_def (F : FOMData) :
    IsWellPosedFOM F ↔
      0 < F.K ∧ 0 < F.dt ∧ F.ζ ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ 0 < F.ρ ∧
        F.M_Q.PosDef ∧ F.M_H.PosDef ∧ F.M_V.PosDef ∧ F.M_C.PosDef ∧
        F.A₀.IsSymm ∧ ∀ p : Fin F.N_Q, (F.Ap p).IsSymm := Iff.rfl

/-- Gram-matrix inner product `mInner M x y = x ⬝ᵥ M *ᵥ y`. -/
@[expose] def mInner {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x y : n → ℝ) : ℝ :=
  dotProduct x (M *ᵥ y)

/-- Gram-matrix squared norm `mNormSq M x = mInner M x x`. -/
@[expose] def mNormSq {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  mInner M x x

lemma mInner_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x y : n → ℝ) :
    mInner M x y = dotProduct x (M *ᵥ y) := rfl

lemma mNormSq_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    mNormSq M x = mInner M x x := rfl

lemma mInner_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm) (x y : n → ℝ) :
    mInner M x y = mInner M y x := by
  rw [mInner_def, mInner_def, dotProduct_mulVec, ← vecMul_transpose, hM.eq, dotProduct_comm]

@[simp] lemma mInner_add_left {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x₁ x₂ y : n → ℝ) :
    mInner M (x₁ + x₂) y = mInner M x₁ y + mInner M x₂ y := by simp [mInner_def, add_dotProduct]

@[simp] lemma mInner_add_right {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x y₁ y₂ : n → ℝ) :
    mInner M x (y₁ + y₂) = mInner M x y₁ + mInner M x y₂ := by
  simp [mInner_def, mulVec_add, dotProduct_add]

@[simp] lemma mInner_sub_left {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x₁ x₂ y : n → ℝ) :
    mInner M (x₁ - x₂) y = mInner M x₁ y - mInner M x₂ y := by simp [mInner_def, sub_dotProduct]

@[simp] lemma mInner_sub_right {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x y₁ y₂ : n → ℝ) :
    mInner M x (y₁ - y₂) = mInner M x y₁ - mInner M x y₂ := by
  simp [mInner_def, mulVec_sub, dotProduct_sub]

@[simp] lemma mInner_smul_left {n : Type*} [Fintype n] (M : Matrix n n ℝ) (c : ℝ) (x y : n → ℝ) :
    mInner M (c • x) y = c * mInner M x y := by simp [mInner_def, smul_dotProduct]

@[simp] lemma mInner_smul_right {n : Type*} [Fintype n] (M : Matrix n n ℝ) (c : ℝ) (x y : n → ℝ) :
    mInner M x (c • y) = c * mInner M x y := by simp [mInner_def, mulVec_smul, dotProduct_smul]

@[simp] lemma mInner_neg_left {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x y : n → ℝ) :
    mInner M (-x) y = -mInner M x y := by simp [mInner_def]

@[simp] lemma mInner_neg_right {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x y : n → ℝ) :
    mInner M x (-y) = -mInner M x y := by simp [mInner_def, mulVec_neg, dotProduct_neg]

@[simp] lemma mInner_zero_left {n : Type*} [Fintype n] (M : Matrix n n ℝ) (y : n → ℝ) :
    mInner M 0 y = 0 := by simp [mInner_def]

@[simp] lemma mInner_zero_right {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    mInner M x 0 = 0 := by simp [mInner_def]

@[simp] lemma mNormSq_zero {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    mNormSq M 0 = 0 := by simp [mNormSq_def]

@[simp] lemma mNormSq_neg {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    mNormSq M (-x) = mNormSq M x := by simp [mNormSq_def]

@[simp] lemma mNormSq_smul {n : Type*} [Fintype n] (M : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    mNormSq M (c • x) = c ^ 2 * mNormSq M x := by
  simp only [mNormSq_def, mInner_smul_left, mInner_smul_right]; ring

lemma mNormSq_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosSemidef) (x : n → ℝ) :
    0 ≤ mNormSq M x := by simpa [mNormSq_def, mInner_def] using hM.dotProduct_mulVec_nonneg x

lemma mNormSq_pos {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosDef) {x : n → ℝ}
    (hx : x ≠ 0) : 0 < mNormSq M x := by
  simpa [mNormSq_def, mInner_def] using hM.dotProduct_mulVec_pos hx

lemma mNormSq_eq_zero_iff {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosDef) (x : n → ℝ) :
    mNormSq M x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (mNormSq_pos hM hx).ne' h,
    fun hx ↦ by rw [hx]; simp [mNormSq_def, mInner_def]⟩

lemma mNormSq_add {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm) (x y : n → ℝ) :
    mNormSq M (x + y) = mNormSq M x + 2 * mInner M x y + mNormSq M y := by
  simp only [mNormSq_def, mInner_add_left, mInner_add_right, mInner_symm hM y x]; ring

lemma mNormSq_sub {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm) (x y : n → ℝ) :
    mNormSq M (x - y) = mNormSq M x - 2 * mInner M x y + mNormSq M y := by
  simp only [mNormSq_def, mInner_sub_left, mInner_sub_right, mInner_symm hM y x]; ring

/-- Affine stiffness matrix `A_h(q) = A_0 + ∑ p, q_p A_p`. -/
def A_h (F : FOMData) (q : Fin F.N_Q → ℝ) : Matrix (Fin F.N_V) (Fin F.N_V) ℝ :=
  F.A₀ + ∑ p : Fin F.N_Q, q p • F.Ap p

/-- Directional derivative stiffness matrix `dA(d) = ∑ p, d_p A_p`. -/
def dA (F : FOMData) (d : Fin F.N_Q → ℝ) : Matrix (Fin F.N_V) (Fin F.N_V) ℝ :=
  ∑ p : Fin F.N_Q, d p • F.Ap p

/-- Effective `\zeta`-scheme matrix `S_h(q, χ) = \rho M_H + (\Delta t)^2 \zeta \chi A_h(q)`. -/
def S_h (F : FOMData) (q : Fin F.N_Q → ℝ) (χ : ℝ) : Matrix (Fin F.N_V) (Fin F.N_V) ℝ :=
  F.ρ • F.M_H + (F.dt ^ 2 * F.ζ * χ) • A_h F q

lemma A_h_def (F : FOMData) (q : Fin F.N_Q → ℝ) :
    A_h F q = F.A₀ + ∑ p : Fin F.N_Q, q p • F.Ap p := by rfl

lemma dA_def (F : FOMData) (d : Fin F.N_Q → ℝ) :
    dA F d = ∑ p : Fin F.N_Q, d p • F.Ap p := by rfl

lemma S_h_def (F : FOMData) (q : Fin F.N_Q → ℝ) (χ : ℝ) :
    S_h F q χ = F.ρ • F.M_H + (F.dt ^ 2 * F.ζ * χ) • A_h F q := by rfl

@[simp] lemma A_h_zero (F : FOMData) : A_h F 0 = F.A₀ := by simp [A_h_def]

@[simp] lemma A_h_add_smul (F : FOMData) (q d : Fin F.N_Q → ℝ) (t : ℝ) :
    A_h F (q + t • d) = A_h F q + t • dA F d := by
  simp only [A_h_def, dA_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, mul_smul]; abel

lemma A_h_sub (F : FOMData) (q₁ q₂ : Fin F.N_Q → ℝ) :
    A_h F q₁ - A_h F q₂ = dA F (q₁ - q₂) := by
  simp only [A_h_def, dA_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; abel

@[simp] lemma dA_zero (F : FOMData) : dA F 0 = 0 := by simp [dA_def]

@[simp] lemma dA_add (F : FOMData) (d₁ d₂ : Fin F.N_Q → ℝ) :
    dA F (d₁ + d₂) = dA F d₁ + dA F d₂ := by
  simp [dA_def, add_smul, Finset.sum_add_distrib]

@[simp] lemma dA_neg (F : FOMData) (d : Fin F.N_Q → ℝ) :
    dA F (-d) = -dA F d := by simp [dA_def, Finset.sum_neg_distrib]

@[simp] lemma dA_sub (F : FOMData) (d₁ d₂ : Fin F.N_Q → ℝ) :
    dA F (d₁ - d₂) = dA F d₁ - dA F d₂ := by
  simp [dA_def, sub_smul, Finset.sum_sub_distrib]

@[simp] lemma dA_smul (F : FOMData) (c : ℝ) (d : Fin F.N_Q → ℝ) :
    dA F (c • d) = c • dA F d := by simp [dA_def, Finset.smul_sum, mul_smul]

lemma A_h_isSymm {F : FOMData} (hA₀ : F.A₀.IsSymm) (hAp : ∀ p, (F.Ap p).IsSymm)
    (q : Fin F.N_Q → ℝ) : (A_h F q).IsSymm := by
  rw [A_h_def, IsSymm, transpose_add, transpose_sum]
  simp only [transpose_smul, hA₀.eq]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [(hAp p).eq]

lemma S_h_isSymm {F : FOMData} {q : Fin F.N_Q → ℝ} (hMH : F.M_H.IsSymm)
    (hA : (A_h F q).IsSymm) (χ : ℝ) : (S_h F q χ).IsSymm := by
  rw [S_h_def, IsSymm, transpose_add, transpose_smul, transpose_smul, hMH.eq, hA.eq]

lemma S_h_posDef {F : FOMData} (hρ : 0 < F.ρ) (hMH : F.M_H.PosDef) {q : Fin F.N_Q → ℝ}
    (hAq : (A_h F q).PosSemidef) {χ : ℝ} (hζχ : 0 ≤ F.ζ * χ) :
    (S_h F q χ).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (S_h_isSymm
    (isHermitian_iff_isSymm.mp hMH.isHermitian)
    (isHermitian_iff_isSymm.mp hAq.isHermitian) χ)) fun x hx ↦ ?_
  have h1 := hMH.dotProduct_mulVec_pos hx
  have h2 := hAq.dotProduct_mulVec_nonneg x
  have hsc : 0 ≤ F.dt ^ 2 * F.ζ * χ := by rw [mul_assoc]; exact mul_nonneg (sq_nonneg F.dt) hζχ
  simp only [S_h_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    star_trivial] at h1 h2 ⊢
  nlinarith

/-- Admissibility conditions on a parameter constraint set `Qad_h ⊆ Q_h`. -/
@[expose] def IsAdmissibleFOMSet (F : FOMData) (Qad_h : Set (Q_h F.N_Q)) : Prop :=
  Qad_h.Nonempty ∧ IsClosed Qad_h ∧ Convex ℝ Qad_h ∧ ∀ q ∈ Qad_h, (A_h F q.ofLp).PosDef

lemma isAdmissibleFOMSet_def (F : FOMData) (Qad_h : Set (Q_h F.N_Q)) :
    IsAdmissibleFOMSet F Qad_h ↔
      Qad_h.Nonempty ∧ IsClosed Qad_h ∧ Convex ℝ Qad_h ∧ ∀ q ∈ Qad_h, (A_h F q.ofLp).PosDef :=
  Iff.rfl

/-- Dual `FOMData` bundle with transposed spatial mass and stiffness matrices. -/
abbrev FOMData.transposeOp (F : FOMData) : FOMData :=
  { F with M_H := F.M_Hᵀ, A₀ := F.A₀ᵀ, Ap := fun p ↦ (F.Ap p)ᵀ }

lemma A_h_transposeOp (F : FOMData) (q : Fin F.N_Q → ℝ) :
    A_h F.transposeOp q = (A_h F q)ᵀ := by
  simp [A_h_def, transpose_add, transpose_sum, transpose_smul]

lemma S_h_transposeOp (F : FOMData) (q : Fin F.N_Q → ℝ) (χ : ℝ) :
    S_h F.transposeOp q χ = (S_h F q χ)ᵀ := by
  simp only [S_h_def, transpose_add, transpose_smul, A_h_transposeOp]

end DiscreteOperators

/-! ### 2. Discrete Bochner Inner Products & $\zeta$-Weighted Energy Calculus -/

section DiscreteBochnerAndTheta

/-- Trapezoidal discrete Bochner inner product over `K` steps with endpoint weights `dt / 2` and
interior weights `dt`. -/
def discBochnerInner {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ) (M : Matrix n n ℝ)
    (u w : Fin (K + 1) → (n → ℝ)) : ℝ :=
  ∑ k : Fin K, (dt / 2) * (mInner M (u k.castSucc) (w k.castSucc) +
    mInner M (u k.succ) (w k.succ))

/-- Right-endpoint discrete Bochner inner product `dt * ∑_{k=1}^K ⟨u^k, w^k⟩_M`. -/
def rightBochnerInner {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ) (M : Matrix n n ℝ)
    (u w : Fin (K + 1) → (n → ℝ)) : ℝ :=
  dt * ∑ k : Fin K, mInner M (u k.succ) (w k.succ)

/-- Generalized trapezoidal weighted step `zetaStep ζ x₀ x₁ = (1 - ζ) • x₀ + ζ • x₁`. -/
def zetaStep {E : Type*} [AddCommMonoid E] [Module ℝ E] (ζ : ℝ) (x₀ x₁ : E) : E :=
  (1 - ζ) • x₀ + ζ • x₁

/-- Midpoint `\zeta`-weighted `L^2`-in-time discrete Bochner inner product. -/
def zetaBochnerInner {n : Type*} [Fintype n] (K : ℕ) (dt ζ : ℝ) (M : Matrix n n ℝ)
    (u w : Fin (K + 1) → (n → ℝ)) : ℝ :=
  ∑ k : Fin K, dt * mInner M (zetaStep ζ (u k.castSucc) (u k.succ))
    (zetaStep ζ (w k.castSucc) (w k.succ))

lemma discBochnerInner_def {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ) (M : Matrix n n ℝ)
    (u w : Fin (K + 1) → (n → ℝ)) :
    discBochnerInner K dt M u w = ∑ k : Fin K, (dt / 2) *
      (mInner M (u k.castSucc) (w k.castSucc) + mInner M (u k.succ) (w k.succ)) := by rfl

lemma rightBochnerInner_def {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ) (M : Matrix n n ℝ)
    (u w : Fin (K + 1) → (n → ℝ)) :
    rightBochnerInner K dt M u w = dt * ∑ k : Fin K, mInner M (u k.succ) (w k.succ) := by rfl

lemma zetaStep_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (ζ : ℝ) (x₀ x₁ : E) :
    zetaStep ζ x₀ x₁ = (1 - ζ) • x₀ + ζ • x₁ := by rfl

lemma zetaBochnerInner_def {n : Type*} [Fintype n] (K : ℕ) (dt ζ : ℝ) (M : Matrix n n ℝ)
    (u w : Fin (K + 1) → (n → ℝ)) :
    zetaBochnerInner K dt ζ M u w = ∑ k : Fin K, dt *
      mInner M (zetaStep ζ (u k.castSucc) (u k.succ))
        (zetaStep ζ (w k.castSucc) (w k.succ)) := by rfl

/-- Exact bridge `zetaStep ζ a b = NumericalAnalysis.thetaWeight (2 * ζ - 1) a b`. -/
lemma zetaStep_eq_thetaWeight {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ζ : ℝ) (a b : E) :
    zetaStep ζ a b = NumericalAnalysis.thetaWeight (2 * ζ - 1) a b := by
  rw [zetaStep_def, NumericalAnalysis.thetaWeight_def]
  rw [show (1 + (2 * ζ - 1)) / 2 = ζ from by ring, show (1 - (2 * ζ - 1)) / 2 = 1 - ζ from by ring,
    add_comm]

@[simp] lemma zetaStep_self {E : Type*} [AddCommMonoid E] [Module ℝ E] (ζ : ℝ) (a : E) :
    zetaStep ζ a a = a := by rw [zetaStep_eq_thetaWeight, NumericalAnalysis.thetaWeight_self]

@[simp] lemma zetaStep_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (a b : E) :
    zetaStep 1 a b = b := by rw [zetaStep_def]; simp

@[simp] lemma zetaStep_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (a b : E) :
    zetaStep 0 a b = a := by rw [zetaStep_def]; simp

lemma zetaStep_add {E : Type*} [AddCommMonoid E] [Module ℝ E] (ζ : ℝ) (a₁ a₂ b₁ b₂ : E) :
    zetaStep ζ (a₁ + a₂) (b₁ + b₂) = zetaStep ζ a₁ b₁ + zetaStep ζ a₂ b₂ := by
  simp [zetaStep_eq_thetaWeight, NumericalAnalysis.thetaWeight_add]

lemma zetaStep_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (ζ : ℝ) (a₁ a₂ b₁ b₂ : E) :
    zetaStep ζ (a₁ - a₂) (b₁ - b₂) = zetaStep ζ a₁ b₁ - zetaStep ζ a₂ b₂ := by
  simp [zetaStep_eq_thetaWeight, NumericalAnalysis.thetaWeight_sub]

lemma zetaStep_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] (ζ c : ℝ) (a b : E) :
    zetaStep ζ (c • a) (c • b) = c • zetaStep ζ a b := by
  simp [zetaStep_eq_thetaWeight, NumericalAnalysis.thetaWeight_smul]

/-- Explicit trapezoidal quadrature weights for `discBochnerInner` when `0 < K`. -/
theorem discBochnerInner_eq_trapWeights {n : Type*} [Fintype n] {K : ℕ} (hK : 0 < K) (dt : ℝ)
    (M : Matrix n n ℝ) (u w : Fin (K + 1) → (n → ℝ)) :
    discBochnerInner K dt M u w =
      ∑ k : Fin (K + 1), (if k = 0 ∨ k = Fin.last K then dt / 2 else dt) *
        mInner M (u k) (w k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  let f : Fin (m + 2) → ℝ := fun k ↦ mInner M (u k) (w k)
  change (∑ k : Fin (m + 1), (dt / 2) * (f k.castSucc + f k.succ)) =
    ∑ k : Fin (m + 2), (if k = 0 ∨ k = Fin.last (m + 1) then dt / 2 else dt) * f k
  have hL : (∑ k : Fin (m + 1), (dt / 2) * (f k.castSucc + f k.succ)) =
      (dt / 2) * f 0 + dt * (∑ j : Fin m, f j.castSucc.succ) +
        (dt / 2) * f (Fin.last (m + 1)) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (f := fun k : Fin (m + 1) ↦ (dt / 2) * f k.castSucc),
      Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) ↦ (dt / 2) * f k.succ),
      Fin.castSucc_zero, Fin.succ_last]
    have hidx : (∑ i : Fin m, (dt / 2) * f i.succ.castSucc) =
        ∑ i : Fin m, (dt / 2) * f i.castSucc.succ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hidx, Finset.mul_sum]
    have h2 : (∑ i : Fin m, (dt / 2) * f i.castSucc.succ) +
        ∑ i : Fin m, (dt / 2) * f i.castSucc.succ = ∑ x : Fin m, dt * f x.castSucc.succ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [h2]
  have hR : (∑ k : Fin (m + 2), (if k = 0 ∨ k = Fin.last (m + 1) then dt / 2 else dt) * f k) =
      (dt / 2) * f 0 + dt * (∑ j : Fin m, f j.castSucc.succ) +
        (dt / 2) * f (Fin.last (m + 1)) := by
    rw [Fin.sum_univ_succ, ite_eq_left (Or.inl rfl), Fin.sum_univ_castSucc, Fin.succ_last,
      ite_eq_left (Or.inr rfl), Finset.mul_sum]
    have hmid : ∑ j : Fin m, (if (j.castSucc.succ : Fin (m + 2)) = 0 ∨
        j.castSucc.succ = Fin.last (m + 1) then dt / 2 else dt) * f j.castSucc.succ =
        ∑ j : Fin m, dt * f j.castSucc.succ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rcases h with h | h
        · exact absurd h (Fin.succ_ne_zero _)
        · exact absurd (Fin.succ_inj.mp (h.trans (Fin.succ_last m).symm))
            (Fin.castSucc_lt_last j).ne
      · rfl
    rw [hmid]; ring
  rw [hL, hR]

@[simp] lemma discBochnerInner_zero_left {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ)
    (M : Matrix n n ℝ) (w : Fin (K + 1) → (n → ℝ)) :
    discBochnerInner K dt M 0 w = 0 := by simp [discBochnerInner_def]

@[simp] lemma discBochnerInner_zero_right {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ)
    (M : Matrix n n ℝ) (u : Fin (K + 1) → (n → ℝ)) :
    discBochnerInner K dt M u 0 = 0 := by simp [discBochnerInner_def]

lemma discBochnerInner_add_left {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ) (M : Matrix n n ℝ)
    (u₁ u₂ w : Fin (K + 1) → (n → ℝ)) :
    discBochnerInner K dt M (u₁ + u₂) w =
      discBochnerInner K dt M u₁ w + discBochnerInner K dt M u₂ w := by
  simp only [discBochnerInner_def, Pi.add_apply, mInner_add_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

lemma discBochnerInner_smul_left {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ) (M : Matrix n n ℝ)
    (c : ℝ) (u w : Fin (K + 1) → (n → ℝ)) :
    discBochnerInner K dt M (c • u) w = c * discBochnerInner K dt M u w := by
  simp only [discBochnerInner_def, Pi.smul_apply, mInner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] lemma rightBochnerInner_zero_left {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ)
    (M : Matrix n n ℝ) (w : Fin (K + 1) → (n → ℝ)) :
    rightBochnerInner K dt M 0 w = 0 := by simp [rightBochnerInner_def]

@[simp] lemma rightBochnerInner_zero_right {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ)
    (M : Matrix n n ℝ) (u : Fin (K + 1) → (n → ℝ)) :
    rightBochnerInner K dt M u 0 = 0 := by simp [rightBochnerInner_def]

lemma rightBochnerInner_add_left {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ) (M : Matrix n n ℝ)
    (u₁ u₂ w : Fin (K + 1) → (n → ℝ)) :
    rightBochnerInner K dt M (u₁ + u₂) w =
      rightBochnerInner K dt M u₁ w + rightBochnerInner K dt M u₂ w := by
  simp only [rightBochnerInner_def, Pi.add_apply, mInner_add_left, Finset.sum_add_distrib, mul_add]

lemma rightBochnerInner_smul_left {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ) (M : Matrix n n ℝ)
    (c : ℝ) (u w : Fin (K + 1) → (n → ℝ)) :
    rightBochnerInner K dt M (c • u) w = c * rightBochnerInner K dt M u w := by
  simp only [rightBochnerInner_def, Pi.smul_apply, mInner_smul_left, ← Finset.mul_sum]; ring

lemma rightBochnerInner_symm {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ) {M : Matrix n n ℝ}
    (hM : M.IsSymm) (u w : Fin (K + 1) → (n → ℝ)) :
    rightBochnerInner K dt M u w = rightBochnerInner K dt M w u := by
  simp only [rightBochnerInner_def]; refine congr_arg (dt * ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [mInner_symm hM]

lemma rightBochnerInner_nonneg {n : Type*} [Fintype n] (K : ℕ) {dt : ℝ} (hdt : 0 ≤ dt)
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (u : Fin (K + 1) → (n → ℝ)) :
    0 ≤ rightBochnerInner K dt M u u :=
  mul_nonneg hdt (Finset.sum_nonneg fun _ _ ↦ mNormSq_nonneg hM _)

lemma discBochnerInner_symm {n : Type*} [Fintype n] (K : ℕ) (dt : ℝ) {M : Matrix n n ℝ}
    (hM : M.IsSymm) (u w : Fin (K + 1) → (n → ℝ)) :
    discBochnerInner K dt M u w = discBochnerInner K dt M w u := by
  simp only [discBochnerInner_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mInner_symm hM (u k.castSucc), mInner_symm hM (u k.succ)]

@[simp] lemma zetaBochnerInner_zero_left {n : Type*} [Fintype n] (K : ℕ) (dt ζ : ℝ)
    (M : Matrix n n ℝ) (w : Fin (K + 1) → (n → ℝ)) :
    zetaBochnerInner K dt ζ M 0 w = 0 := by simp [zetaBochnerInner_def]

@[simp] lemma zetaBochnerInner_zero_right {n : Type*} [Fintype n] (K : ℕ) (dt ζ : ℝ)
    (M : Matrix n n ℝ) (u : Fin (K + 1) → (n → ℝ)) :
    zetaBochnerInner K dt ζ M u 0 = 0 := by simp [zetaBochnerInner_def]

lemma zetaBochnerInner_symm {n : Type*} [Fintype n] (K : ℕ) (dt ζ : ℝ) {M : Matrix n n ℝ}
    (hM : M.IsSymm) (u w : Fin (K + 1) → (n → ℝ)) :
    zetaBochnerInner K dt ζ M u w = zetaBochnerInner K dt ζ M w u := by
  simp only [zetaBochnerInner_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mInner_symm hM]

lemma discBochnerInner_nonneg {n : Type*} [Fintype n] (K : ℕ) {dt : ℝ} (hdt : 0 ≤ dt)
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (u : Fin (K + 1) → (n → ℝ)) :
    0 ≤ discBochnerInner K dt M u u :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (by positivity) (add_nonneg (mNormSq_nonneg hM _) (mNormSq_nonneg hM _))

lemma zetaBochnerInner_nonneg {n : Type*} [Fintype n] (K : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) (ζ : ℝ)
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (u : Fin (K + 1) → (n → ℝ)) :
    0 ≤ zetaBochnerInner K dt ζ M u u :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg hdt (mNormSq_nonneg hM _)

/-- Positive-definiteness of `discBochnerInner` for `0 < K`, `0 < dt`, and `M.PosDef`. -/
theorem discBochnerInner_pos {n : Type*} [Fintype n] {K : ℕ} (hK : 0 < K) {dt : ℝ} (hdt : 0 < dt)
    {M : Matrix n n ℝ} (hM : M.PosDef) {u : Fin (K + 1) → (n → ℝ)} (hu : u ≠ 0) :
    0 < discBochnerInner K dt M u u := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (K + 1), u k₀ ≠ 0 :=
    by_contra fun h ↦ hu (funext fun k ↦ by_contra fun hk ↦ h ⟨k, hk⟩)
  have hj : ∃ j : Fin K, k₀ = j.castSucc ∨ k₀ = j.succ := by
    by_cases hlast : k₀ = Fin.last K
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
      exact ⟨Fin.last m, Or.inr (by rw [hlast, Fin.succ_last])⟩
    · refine ⟨⟨k₀.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp k₀.2) ?_⟩, Or.inl (Fin.ext rfl)⟩
      intro heq; exact hlast (Fin.ext heq)
  obtain ⟨j, hj⟩ := hj
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (by positivity)
    (add_nonneg (mNormSq_nonneg hM.posSemidef _) (mNormSq_nonneg hM.posSemidef _)))
    ⟨j, Finset.mem_univ j, mul_pos (by positivity) ?_⟩
  rcases hj with rfl | rfl
  · exact add_pos_of_pos_of_nonneg (mNormSq_pos hM hk₀) (mNormSq_nonneg hM.posSemidef _)
  · exact add_pos_of_nonneg_of_pos (mNormSq_nonneg hM.posSemidef _) (mNormSq_pos hM hk₀)

/-- Hilbert-space energy identity pairing `b - a` with `zetaStep ζ a b`. -/
theorem inner_sub_zetaStep {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ζ : ℝ) (a b : H) :
    ⟪b - a, zetaStep ζ a b⟫_ℝ =
      (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) + ((2 * ζ - 1) / 2) * ‖b - a‖ ^ 2 := by
  rw [zetaStep_eq_thetaWeight, NumericalAnalysis.inner_sub_thetaWeight]

/-- Hilbert-space lower energy bound for `zetaStep ζ a b` when `1 / 2 ≤ ζ`. -/
theorem half_norm_sq_sub_le_inner_sub_zetaStep {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ζ : ℝ} (hζ : 1 / 2 ≤ ζ) (a b : H) :
    (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) ≤ ⟪b - a, zetaStep ζ a b⟫_ℝ := by
  rw [zetaStep_eq_thetaWeight]
  exact NumericalAnalysis.half_norm_sq_sub_le_inner_sub_thetaWeight (by linarith) a b

/-- Symmetric Gram-matrix energy identity pairing `b - a` with `zetaStep ζ a b`. -/
theorem mInner_sub_zetaStep {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (ζ : ℝ) (a b : n → ℝ) :
    mInner M (b - a) (zetaStep ζ a b) =
      (1 / 2) * (mNormSq M b - mNormSq M a) + (ζ - 1 / 2) * mNormSq M (b - a) := by
  simp only [zetaStep_def, mInner_sub_left, mInner_add_right, mInner_smul_right,
    mNormSq_sub hM, mNormSq_def]
  rw [mInner_symm hM b a]; ring

/-- Positive-semidefinite Gram-matrix lower energy bound for `zetaStep ζ a b` when `1 / 2 ≤ ζ`. -/
theorem half_mNormSq_sub_le_mInner_sub_zetaStep {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {ζ : ℝ} (hζ : 1 / 2 ≤ ζ) (a b : n → ℝ) :
    (1 / 2) * (mNormSq M b - mNormSq M a) ≤ mInner M (b - a) (zetaStep ζ a b) := by
  rw [mInner_sub_zetaStep (isHermitian_iff_isSymm.mp hM.isHermitian)]
  nlinarith [mNormSq_nonneg hM (b - a)]

end DiscreteBochnerAndTheta

/-! ### 3. Primal $\zeta$-Scheme, Block System Equivalence, Uniqueness & Energy Dissipation -/

section PrimalSystem

lemma fin_sum_sub {K : ℕ} (E : Fin (K + 1) → ℝ) :
    ∑ k : Fin K, (E k.succ - E k.castSucc) = E (Fin.last K) - E 0 := by
  induction K with
  | zero => simp
  | succ m ih =>
    have h := ih (fun j ↦ E j.castSucc)
    simp_rw [← Fin.succ_castSucc, Fin.castSucc_zero] at h
    rw [Fin.sum_univ_castSucc, h, Fin.succ_last]; ring

/-- Generalized `\zeta`-scheme first-order discrete evolution system for displacement `u` and
velocity `v` with initial data `(u0, v0)` and forcing `f`. -/
@[expose] def IsPrimalODE (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) : Prop :=
  u 0 = u0 ∧ v 0 = v0 ∧ ∀ k : Fin F.K,
    (F.ρ / F.dt) • F.M_H *ᵥ (v k.succ - v k.castSucc) +
        (A_h F q) *ᵥ zetaStep F.ζ (u k.castSucc) (u k.succ) = f k ∧
      (1 / F.dt) • (u k.succ - u k.castSucc) = zetaStep F.ζ (v k.castSucc) (v k.succ)

lemma isPrimalODE_iff (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsPrimalODE F q u0 v0 f u v ↔
      u 0 = u0 ∧ v 0 = v0 ∧ ∀ k : Fin F.K,
        (F.ρ / F.dt) • F.M_H *ᵥ (v k.succ - v k.castSucc) +
            (A_h F q) *ᵥ zetaStep F.ζ (u k.castSucc) (u k.succ) = f k ∧
          (1 / F.dt) • (u k.succ - u k.castSucc) = zetaStep F.ζ (v k.castSucc) (v k.succ) :=
  Iff.rfl

/-- Equivalent block-step formulation of the primal `\zeta`-scheme solving for `v^{k+1}` via
`S_h(q, ζ)` and updating `u^{k+1}` explicitly. -/
@[expose] def IsPrimalBlockSystem (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) : Prop :=
  u 0 = u0 ∧ v 0 = v0 ∧ ∀ k : Fin F.K,
    S_h F q F.ζ *ᵥ v k.succ = S_h F q (F.ζ - 1) *ᵥ v k.castSucc -
        F.dt • (A_h F q) *ᵥ u k.castSucc + F.dt • f k ∧
      u k.succ = u k.castSucc + F.dt • zetaStep F.ζ (v k.castSucc) (v k.succ)

lemma isPrimalBlockSystem_iff (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsPrimalBlockSystem F q u0 v0 f u v ↔
      u 0 = u0 ∧ v 0 = v0 ∧ ∀ k : Fin F.K,
        S_h F q F.ζ *ᵥ v k.succ = S_h F q (F.ζ - 1) *ᵥ v k.castSucc -
            F.dt • (A_h F q) *ᵥ u k.castSucc + F.dt • f k ∧
          u k.succ = u k.castSucc + F.dt • zetaStep F.ζ (v k.castSucc) (v k.succ) :=
  Iff.rfl

/-- Equivalence between `IsPrimalODE` and `IsPrimalBlockSystem` when `F.dt ≠ 0`. -/
theorem isPrimalODE_iff_blockSystem {F : FOMData} (hdt : F.dt ≠ 0) (q : Fin F.N_Q → ℝ)
    (u0 v0 : Fin F.N_V → ℝ) (f : Fin F.K → (Fin F.N_V → ℝ))
    (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsPrimalODE F q u0 v0 f u v ↔ IsPrimalBlockSystem F q u0 v0 f u v := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hk_eq : (1 / F.dt) • (u k.succ - u k.castSucc) = zetaStep F.ζ (v k.castSucc) (v k.succ) ↔
      u k.succ = u k.castSucc + F.dt • zetaStep F.ζ (v k.castSucc) (v k.succ) := by
    constructor <;> intro h
    · have := congr_arg (F.dt • ·) h
      rw [smul_smul, mul_one_div_cancel hdt, one_smul] at this; rw [← this]; abel
    · rw [h, add_sub_cancel_left, smul_smul, one_div_mul_cancel hdt, one_smul]
  have hzeta : ∀ hu : u k.succ = u k.castSucc + F.dt • zetaStep F.ζ (v k.castSucc) (v k.succ),
      zetaStep F.ζ (u k.castSucc) (u k.succ) =
        u k.castSucc + (F.ζ * (1 - F.ζ) * F.dt) • v k.castSucc + (F.ζ ^ 2 * F.dt) • v k.succ :=
    fun hu ↦ by ext i; simp only [hu, zetaStep_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hu := hk_eq.1 h2; refine ⟨?_, hu⟩
    have hdt1 := congr_arg (F.dt • ·) h1
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hdt, ← mulVec_smul] at hdt1
    rw [hzeta hu, smul_add, smul_add, smul_smul, smul_smul] at hdt1
    ext i; have hi := congr_fun hdt1 i
    simp only [S_h_def, add_mulVec, smul_mulVec, mulVec_sub, mulVec_add, mulVec_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  · have h2' := hk_eq.2 h2; refine ⟨?_, h2'⟩
    ext i; have hi := congr_fun h1 i
    simp only [S_h_def, add_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    have hzero : F.dt * ((F.ρ / F.dt) * (F.M_H *ᵥ (v k.succ - v k.castSucc)) i +
        ((A_h F q) *ᵥ zetaStep F.ζ (u k.castSucc) (u k.succ)) i - f k i) = 0 := by
      rw [hzeta h2, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_sub]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hdt]; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hdt)

/-- Displacement-step reformulation of `IsPrimalODE` with exact `\zeta (\Delta t)^2` forcing
scaling. -/
theorem isPrimalODE_implies_u_step {F : FOMData} (hdt : F.dt ≠ 0) {q : Fin F.N_Q → ℝ}
    {u0 v0 : Fin F.N_V → ℝ} {f : Fin F.K → (Fin F.N_V → ℝ)}
    {u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)} (h : IsPrimalODE F q u0 v0 f u v) (k : Fin F.K) :
    F.ρ • F.M_H *ᵥ v k.succ = F.ρ • F.M_H *ᵥ v k.castSucc -
        F.dt • (A_h F q) *ᵥ zetaStep F.ζ (u k.castSucc) (u k.succ) + F.dt • f k ∧
      S_h F q F.ζ *ᵥ u k.succ = S_h F q (F.ζ - 1) *ᵥ u k.castSucc +
        (F.ρ * F.dt) • F.M_H *ᵥ v k.castSucc + (F.ζ * F.dt ^ 2) • f k := by
  obtain ⟨h1, h2⟩ := h.2.2 k
  have hdt1 := congr_arg (F.dt • ·) h1
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ hdt, mulVec_sub] at hdt1
  have hv : F.ρ • F.M_H *ᵥ v k.succ = F.ρ • F.M_H *ᵥ v k.castSucc -
      F.dt • (A_h F q) *ᵥ zetaStep F.ζ (u k.castSucc) (u k.succ) + F.dt • f k := by
    ext i; have hi := congr_fun hdt1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  have hu : u k.succ - u k.castSucc = F.dt • zetaStep F.ζ (v k.castSucc) (v k.succ) := by
    have := congr_arg (F.dt • ·) h2; rwa [smul_smul, mul_one_div_cancel hdt, one_smul] at this
  refine ⟨hv, ?_⟩
  ext i
  have hMi := congr_fun (congr_arg (fun x ↦ F.ρ • F.M_H *ᵥ x) hu) i
  have hvi := congr_fun hv i
  simp only [S_h_def, add_mulVec, smul_mulVec, mulVec_sub, mulVec_add, mulVec_smul, zetaStep_def,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hMi hvi ⊢
  have hstep1 : F.ρ * (F.M_H *ᵥ u k.succ) i = F.ρ * (F.M_H *ᵥ u k.castSucc) i +
      F.dt * (1 - F.ζ) * (F.ρ * (F.M_H *ᵥ v k.castSucc) i) +
      F.dt * F.ζ * (F.ρ * (F.M_H *ᵥ v k.succ) i) := by linarith
  rw [hstep1, hvi]; ring

/-- Explicit recovery of the endpoint state `x₁` from the intermediate state `zetaStep ζ x₀ x₁`
when `ζ ≠ 0`. -/
theorem eq_div_zeta_sub_of_zetaStep {E : Type*} [AddCommGroup E] [Module ℝ E] {ζ : ℝ}
    (hζ : ζ ≠ 0) (x₀ x₁ : E) :
    x₁ = (1 / ζ) • (zetaStep ζ x₀ x₁ - (1 - ζ) • x₀) := by
  rw [zetaStep_def, add_sub_cancel_left, smul_smul, one_div_mul_cancel hζ, one_smul]

/-- Forward recursive time-stepping sequence for `(u^k, v^k)` of the primal `\zeta`-scheme. -/
def primalSolveSeq (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) : ℕ → (Fin F.N_V → ℝ) × (Fin F.N_V → ℝ)
  | 0 => (u0, v0)
  | k + 1 =>
    let uv := primalSolveSeq F q u0 v0 f k
    if hk : k < F.K then
      let v' := (S_h F q F.ζ)⁻¹ *ᵥ (S_h F q (F.ζ - 1) *ᵥ uv.2 -
        F.dt • (A_h F q) *ᵥ uv.1 + F.dt • f ⟨k, hk⟩)
      (uv.1 + F.dt • zetaStep F.ζ uv.2 v', v')
    else uv

/-- Explicit forward time-stepping displacement trajectory `u^k` of the primal `\zeta`-scheme. -/
def primalSolveU (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (k : Fin (F.K + 1)) : Fin F.N_V → ℝ :=
  (primalSolveSeq F q u0 v0 f k.1).1

/-- Explicit forward time-stepping velocity trajectory `v^k` of the primal `\zeta`-scheme. -/
def primalSolveV (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (k : Fin (F.K + 1)) : Fin F.N_V → ℝ :=
  (primalSolveSeq F q u0 v0 f k.1).2

lemma primalSolveU_def (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (k : Fin (F.K + 1)) :
    primalSolveU F q u0 v0 f k = (primalSolveSeq F q u0 v0 f k.1).1 := by rfl

lemma primalSolveV_def (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (k : Fin (F.K + 1)) :
    primalSolveV F q u0 v0 f k = (primalSolveSeq F q u0 v0 f k.1).2 := by rfl

@[simp] lemma primalSolveU_zero (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) :
    primalSolveU F q u0 v0 f 0 = u0 := by rfl

@[simp] lemma primalSolveV_zero (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) :
    primalSolveV F q u0 v0 f 0 = v0 := by rfl

lemma primalSolve_succ (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (k : Fin F.K) :
    primalSolveV F q u0 v0 f k.succ = (S_h F q F.ζ)⁻¹ *ᵥ (S_h F q (F.ζ - 1) *ᵥ
        primalSolveV F q u0 v0 f k.castSucc - F.dt • (A_h F q) *ᵥ
        primalSolveU F q u0 v0 f k.castSucc + F.dt • f k) ∧
      primalSolveU F q u0 v0 f k.succ = primalSolveU F q u0 v0 f k.castSucc +
        F.dt • zetaStep F.ζ (primalSolveV F q u0 v0 f k.castSucc)
          (primalSolveV F q u0 v0 f k.succ) := by
  simp [primalSolveU, primalSolveV, primalSolveSeq, k.isLt]

lemma primalSolveV_succ (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (k : Fin F.K) :
    primalSolveV F q u0 v0 f k.succ = (S_h F q F.ζ)⁻¹ *ᵥ (S_h F q (F.ζ - 1) *ᵥ
      primalSolveV F q u0 v0 f k.castSucc - F.dt • (A_h F q) *ᵥ
      primalSolveU F q u0 v0 f k.castSucc + F.dt • f k) :=
  (primalSolve_succ F q u0 v0 f k).1

lemma primalSolveU_succ (F : FOMData) (q : Fin F.N_Q → ℝ) (u0 v0 : Fin F.N_V → ℝ)
    (f : Fin F.K → (Fin F.N_V → ℝ)) (k : Fin F.K) :
    primalSolveU F q u0 v0 f k.succ = primalSolveU F q u0 v0 f k.castSucc +
      F.dt • zetaStep F.ζ (primalSolveV F q u0 v0 f k.castSucc)
        (primalSolveV F q u0 v0 f k.succ) :=
  (primalSolve_succ F q u0 v0 f k).2

lemma isPrimalBlockSystem_primalSolve {F : FOMData} {q : Fin F.N_Q → ℝ}
    (hS : IsUnit (S_h F q F.ζ)) (u0 v0 : Fin F.N_V → ℝ) (f : Fin F.K → (Fin F.N_V → ℝ)) :
    IsPrimalBlockSystem F q u0 v0 f (primalSolveU F q u0 v0 f) (primalSolveV F q u0 v0 f) := by
  refine ⟨rfl, rfl, fun k ↦ ?_⟩
  obtain ⟨hv, hu⟩ := primalSolve_succ F q u0 v0 f k
  exact ⟨by rw [hv, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hS),
    one_mulVec], hu⟩

lemma eq_primalSolve_of_isPrimalBlockSystem {F : FOMData} {q : Fin F.N_Q → ℝ}
    (hS : IsUnit (S_h F q F.ζ)) {u0 v0 : Fin F.N_V → ℝ} {f : Fin F.K → (Fin F.N_V → ℝ)}
    {u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)} (h : IsPrimalBlockSystem F q u0 v0 f u v) :
    u = primalSolveU F q u0 v0 f ∧ v = primalSolveV F q u0 v0 f := by
  have hstep : ∀ m : ℕ, ∀ hm : m ≤ F.K,
      u ⟨m, Nat.lt_succ_of_le hm⟩ = primalSolveU F q u0 v0 f ⟨m, Nat.lt_succ_of_le hm⟩ ∧
      v ⟨m, Nat.lt_succ_of_le hm⟩ = primalSolveV F q u0 v0 f ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m; induction m with
    | zero => intro _; exact ⟨h.1, h.2.1⟩
    | succ m ih =>
      intro hm; have hmlt : m < F.K := Nat.lt_of_succ_le hm
      obtain ⟨ihu, ihv⟩ := ih hmlt.le
      let k : Fin F.K := ⟨m, hmlt⟩
      obtain ⟨h1, h2⟩ := h.2.2 k; obtain ⟨hv_sol, hu_sol⟩ := primalSolve_succ F q u0 v0 f k
      have hv_eq : v k.succ = primalSolveV F q u0 v0 f k.succ := by
        have := congr_arg ((S_h F q F.ζ)⁻¹ *ᵥ ·) h1
        rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hS), one_mulVec] at this
        change v k.succ = _ at this ⊢
        rw [this, hv_sol, show k.castSucc = ⟨m, Nat.lt_succ_of_le hmlt.le⟩ from rfl, ihu, ihv]
      have hu_eq : u k.succ = primalSolveU F q u0 v0 f k.succ := by
        rw [h2, hu_sol, show k.castSucc = ⟨m, Nat.lt_succ_of_le hmlt.le⟩ from rfl, ihu, ihv, hv_eq]
      exact ⟨hu_eq, hv_eq⟩
  exact ⟨funext fun k ↦ (hstep k.1 (Nat.lt_succ_iff.mp k.2)).1,
    funext fun k ↦ (hstep k.1 (Nat.lt_succ_iff.mp k.2)).2⟩

/-- Existence and uniqueness of solutions to `IsPrimalODE` when `F.dt ≠ 0` and `S_h(q, ζ)` is
invertible. -/
theorem existsUnique_primal {F : FOMData} (hdt : F.dt ≠ 0) {q : Fin F.N_Q → ℝ}
    (hS : IsUnit (S_h F q F.ζ)) (u0 v0 : Fin F.N_V → ℝ) (f : Fin F.K → (Fin F.N_V → ℝ)) :
    ∃! uv : (Fin (F.K + 1) → (Fin F.N_V → ℝ)) × (Fin (F.K + 1) → (Fin F.N_V → ℝ)),
      IsPrimalODE F q u0 v0 f uv.1 uv.2 := by
  refine ⟨⟨primalSolveU F q u0 v0 f, primalSolveV F q u0 v0 f⟩,
    (isPrimalODE_iff_blockSystem hdt _ _ _ _ _ _).2 (isPrimalBlockSystem_primalSolve hS u0 v0 f),
    fun uv huv ↦ ?_⟩
  obtain ⟨h1, h2⟩ := eq_primalSolve_of_isPrimalBlockSystem hS
    ((isPrimalODE_iff_blockSystem hdt _ _ _ _ _ _).1 huv)
  exact Prod.ext h1 h2

lemma primalSolve_add {F : FOMData} {q : Fin F.N_Q → ℝ} (hS : IsUnit (S_h F q F.ζ))
    (u0₁ u0₂ v0₁ v0₂ : Fin F.N_V → ℝ) (f₁ f₂ : Fin F.K → (Fin F.N_V → ℝ)) :
    primalSolveU F q (u0₁ + u0₂) (v0₁ + v0₂) (f₁ + f₂) =
        primalSolveU F q u0₁ v0₁ f₁ + primalSolveU F q u0₂ v0₂ f₂ ∧
      primalSolveV F q (u0₁ + u0₂) (v0₁ + v0₂) (f₁ + f₂) =
        primalSolveV F q u0₁ v0₁ f₁ + primalSolveV F q u0₂ v0₂ f₂ := by
  have hb1 := isPrimalBlockSystem_primalSolve hS u0₁ v0₁ f₁
  have hb2 := isPrimalBlockSystem_primalSolve hS u0₂ v0₂ f₂
  have hsum : IsPrimalBlockSystem F q (u0₁ + u0₂) (v0₁ + v0₂) (f₁ + f₂)
      (primalSolveU F q u0₁ v0₁ f₁ + primalSolveU F q u0₂ v0₂ f₂)
      (primalSolveV F q u0₁ v0₁ f₁ + primalSolveV F q u0₂ v0₂ f₂) := by
    refine ⟨by simp [hb1.1, hb2.1], by simp [hb1.2.1, hb2.2.1], fun k ↦ ?_⟩
    obtain ⟨h1a, h1b⟩ := hb1.2.2 k; obtain ⟨h2a, h2b⟩ := hb2.2.2 k
    exact ⟨by simp only [Pi.add_apply, mulVec_add, h1a, h2a, smul_add]; abel,
      by simp only [Pi.add_apply, zetaStep_add, smul_add, h1b, h2b]; abel⟩
  obtain ⟨e1, e2⟩ := eq_primalSolve_of_isPrimalBlockSystem hS hsum
  exact ⟨e1.symm, e2.symm⟩

lemma primalSolve_smul {F : FOMData} {q : Fin F.N_Q → ℝ} (hS : IsUnit (S_h F q F.ζ)) (c : ℝ)
    (u0 v0 : Fin F.N_V → ℝ) (f : Fin F.K → (Fin F.N_V → ℝ)) :
    primalSolveU F q (c • u0) (c • v0) (c • f) = c • primalSolveU F q u0 v0 f ∧
      primalSolveV F q (c • u0) (c • v0) (c • f) = c • primalSolveV F q u0 v0 f := by
  have hb := isPrimalBlockSystem_primalSolve hS u0 v0 f
  have hsmul : IsPrimalBlockSystem F q (c • u0) (c • v0) (c • f)
      (c • primalSolveU F q u0 v0 f) (c • primalSolveV F q u0 v0 f) := by
    refine ⟨by simp [hb.1], by simp [hb.2.1], fun k ↦ ?_⟩
    obtain ⟨ha, hb'⟩ := hb.2.2 k
    exact ⟨by simp only [Pi.smul_apply, mulVec_smul, ha, smul_add, smul_sub, smul_comm c F.dt],
      by simp only [Pi.smul_apply, zetaStep_smul, smul_add, smul_comm c F.dt, hb']⟩
  obtain ⟨e1, e2⟩ := eq_primalSolve_of_isPrimalBlockSystem hS hsmul
  exact ⟨e1.symm, e2.symm⟩

/-- `\zeta`-weighted nodal load forcing `R_{1,h}^{k + \zeta}` for the FOM primal system. -/
def fomPrimalForcing (F : FOMData) (k : Fin F.K) : Fin F.N_V → ℝ :=
  zetaStep F.ζ (F.l_h k.castSucc) (F.l_h k.succ)

lemma fomPrimalForcing_def (F : FOMData) (k : Fin F.K) :
    fomPrimalForcing F k = zetaStep F.ζ (F.l_h k.castSucc) (F.l_h k.succ) := by rfl

/-- First-order `\zeta`-scheme predicate for the FOM primal state trajectory `(u, v)` at `q`. -/
@[expose] def IsFOMPrimalODE (F : FOMData) (q : Q_h F.N_Q)
    (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) : Prop :=
  IsPrimalODE F q.ofLp F.u₀ F.v₀ (fomPrimalForcing F) u v

lemma isFOMPrimalODE_iff (F : FOMData) (q : Q_h F.N_Q)
    (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsFOMPrimalODE F q u v ↔ IsPrimalODE F q.ofLp F.u₀ F.v₀ (fomPrimalForcing F) u v :=
  Iff.rfl

/-- Block-step `\zeta`-scheme predicate for the FOM primal state trajectory `(u, v)` at `q`. -/
@[expose] def IsFOMPrimalBlockSystem (F : FOMData) (q : Q_h F.N_Q)
    (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) : Prop :=
  IsPrimalBlockSystem F q.ofLp F.u₀ F.v₀ (fomPrimalForcing F) u v

lemma isFOMPrimalBlockSystem_iff (F : FOMData) (q : Q_h F.N_Q)
    (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsFOMPrimalBlockSystem F q u v ↔
      IsPrimalBlockSystem F q.ofLp F.u₀ F.v₀ (fomPrimalForcing F) u v :=
  Iff.rfl

/-- FOM primal displacement trajectory `u_h(q)` computed by forward `\zeta`-time-stepping. -/
def fomPrimalU (F : FOMData) (q : Fin F.N_Q → ℝ) :
    Fin (F.K + 1) → (Fin F.N_V → ℝ) :=
  primalSolveU F q F.u₀ F.v₀ (fomPrimalForcing F)

/-- FOM primal velocity trajectory `\dot{u}_h(q)` computed by forward `\zeta`-time-stepping. -/
def fomPrimalV (F : FOMData) (q : Fin F.N_Q → ℝ) :
    Fin (F.K + 1) → (Fin F.N_V → ℝ) :=
  primalSolveV F q F.u₀ F.v₀ (fomPrimalForcing F)

lemma fomPrimalU_def (F : FOMData) (q : Fin F.N_Q → ℝ) :
    fomPrimalU F q = primalSolveU F q F.u₀ F.v₀ (fomPrimalForcing F) := by rfl

lemma fomPrimalV_def (F : FOMData) (q : Fin F.N_Q → ℝ) :
    fomPrimalV F q = primalSolveV F q F.u₀ F.v₀ (fomPrimalForcing F) := by rfl

@[simp] lemma fomPrimalU_zero (F : FOMData) (q : Fin F.N_Q → ℝ) :
    fomPrimalU F q 0 = F.u₀ := by rfl

@[simp] lemma fomPrimalV_zero (F : FOMData) (q : Fin F.N_Q → ℝ) :
    fomPrimalV F q 0 = F.v₀ := by rfl

lemma fomPrimalV_succ (F : FOMData) (q : Fin F.N_Q → ℝ) (k : Fin F.K) :
    fomPrimalV F q k.succ = (S_h F q F.ζ)⁻¹ *ᵥ (S_h F q (F.ζ - 1) *ᵥ
      fomPrimalV F q k.castSucc - F.dt • (A_h F q) *ᵥ
      fomPrimalU F q k.castSucc + F.dt • fomPrimalForcing F k) :=
  (primalSolve_succ F q F.u₀ F.v₀ (fomPrimalForcing F) k).1

lemma fomPrimalU_succ (F : FOMData) (q : Fin F.N_Q → ℝ) (k : Fin F.K) :
    fomPrimalU F q k.succ = fomPrimalU F q k.castSucc +
      F.dt • zetaStep F.ζ (fomPrimalV F q k.castSucc) (fomPrimalV F q k.succ) :=
  (primalSolve_succ F q F.u₀ F.v₀ (fomPrimalForcing F) k).2

lemma isFOMPrimalBlockSystem_fomPrimal {F : FOMData} {q : Q_h F.N_Q}
    (hS : IsUnit (S_h F q.ofLp F.ζ)) :
    IsFOMPrimalBlockSystem F q (fomPrimalU F q.ofLp) (fomPrimalV F q.ofLp) :=
  isPrimalBlockSystem_primalSolve hS F.u₀ F.v₀ (fomPrimalForcing F)

lemma isFOMPrimalODE_fomPrimal {F : FOMData} (hdt : F.dt ≠ 0) {q : Q_h F.N_Q}
    (hS : IsUnit (S_h F q.ofLp F.ζ)) :
    IsFOMPrimalODE F q (fomPrimalU F q.ofLp) (fomPrimalV F q.ofLp) :=
  (isPrimalODE_iff_blockSystem hdt _ _ _ _ _ _).2 (isFOMPrimalBlockSystem_fomPrimal hS)

/-- Equivalence between `IsFOMPrimalODE` and `IsFOMPrimalBlockSystem` when `F.dt ≠ 0`. -/
theorem isFOMPrimalODE_iff_blockSystem {F : FOMData} (hdt : F.dt ≠ 0) (q : Q_h F.N_Q)
    (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsFOMPrimalODE F q u v ↔ IsFOMPrimalBlockSystem F q u v :=
  isPrimalODE_iff_blockSystem hdt _ _ _ _ _ _

/-- Unique solvability of the FOM primal `\zeta`-scheme for positive-semidefinite `A_h(q)`. -/
theorem existsUnique_fomPrimal {F : FOMData} (hdt : 0 < F.dt) (hρ : 0 < F.ρ) (hMH : F.M_H.PosDef)
    (hζ : 0 ≤ F.ζ) {q : Q_h F.N_Q} (hAq : (A_h F q.ofLp).PosSemidef) :
    ∃! uv : (Fin (F.K + 1) → (Fin F.N_V → ℝ)) × (Fin (F.K + 1) → (Fin F.N_V → ℝ)),
      IsFOMPrimalODE F q uv.1 uv.2 :=
  existsUnique_primal hdt.ne' (S_h_posDef hρ hMH hAq (mul_nonneg hζ hζ)).isUnit _ _ _

/-- Per-step discrete mechanical work-energy inequality for `IsFOMPrimalODE`. -/
theorem fomPrimal_energy_dissipation {F : FOMData} (hdt : 0 < F.dt) (hζ : 1 / 2 ≤ F.ζ)
    (hρ : 0 ≤ F.ρ) (hMH : F.M_H.PosSemidef) {q : Q_h F.N_Q} (hAq : (A_h F q.ofLp).PosSemidef)
    {u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)} (h : IsFOMPrimalODE F q u v) (k : Fin F.K) :
    (1 / 2) * (F.ρ * mNormSq F.M_H (v k.succ) + mNormSq (A_h F q.ofLp) (u k.succ)) -
      (1 / 2) * (F.ρ * mNormSq F.M_H (v k.castSucc) + mNormSq (A_h F q.ofLp) (u k.castSucc)) ≤
      F.dt * dotProduct (zetaStep F.ζ (v k.castSucc) (v k.succ)) (fomPrimalForcing F k) := by
  obtain ⟨h1, h2⟩ := h.2.2 k
  have hdt_u : u k.succ - u k.castSucc = F.dt • zetaStep F.ζ (v k.castSucc) (v k.succ) := by
    have := congr_arg (F.dt • ·) h2; rwa [smul_smul, mul_one_div_cancel hdt.ne', one_smul] at this
  have hdot := congr_arg (dotProduct (u k.succ - u k.castSucc)) h1
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdt_u, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul] at hdot
  have hsymm : zetaStep F.ζ (v k.castSucc) (v k.succ) ⬝ᵥ F.M_H *ᵥ (v k.succ - v k.castSucc) =
      mInner F.M_H (v k.succ - v k.castSucc) (zetaStep F.ζ (v k.castSucc) (v k.succ)) := by
    rw [← mInner_def, mInner_symm (isHermitian_iff_isSymm.mp hMH.isHermitian)]
  have hsc : (F.ρ / F.dt) * (F.dt * mInner F.M_H (v k.succ - v k.castSucc)
      (zetaStep F.ζ (v k.castSucc) (v k.succ))) = F.ρ * mInner F.M_H (v k.succ - v k.castSucc)
      (zetaStep F.ζ (v k.castSucc) (v k.succ)) := by field_simp [hdt.ne']
  have heq : F.ρ * mInner F.M_H (v k.succ - v k.castSucc) (zetaStep F.ζ (v k.castSucc) (v k.succ)) +
      mInner (A_h F q.ofLp) (u k.succ - u k.castSucc) (zetaStep F.ζ (u k.castSucc) (u k.succ)) =
      F.dt * dotProduct (zetaStep F.ζ (v k.castSucc) (v k.succ)) (fomPrimalForcing F k) := by
    rw [← hsc, ← hsymm]; simpa only [mInner_def, hdt_u, smul_dotProduct, smul_eq_mul] using hdot
  nlinarith [half_mNormSq_sub_le_mInner_sub_zetaStep hMH hζ (v k.castSucc) (v k.succ),
    half_mNormSq_sub_le_mInner_sub_zetaStep hAq hζ (u k.castSucc) (u k.succ)]

/-- Cumulative discrete mechanical energy dissipation inequality over `K` steps for
`IsFOMPrimalODE`. -/
theorem sum_fomPrimal_energy_dissipation {F : FOMData} (hdt : 0 < F.dt) (hζ : 1 / 2 ≤ F.ζ)
    (hρ : 0 ≤ F.ρ) (hMH : F.M_H.PosSemidef) {q : Q_h F.N_Q} (hAq : (A_h F q.ofLp).PosSemidef)
    {u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)} (h : IsFOMPrimalODE F q u v) :
    (1 / 2) * (F.ρ * mNormSq F.M_H (v (Fin.last F.K)) + mNormSq (A_h F q.ofLp) (u (Fin.last F.K))) -
      (1 / 2) * (F.ρ * mNormSq F.M_H F.v₀ + mNormSq (A_h F q.ofLp) F.u₀) ≤
      ∑ k : Fin F.K,
        F.dt * dotProduct (zetaStep F.ζ (v k.castSucc) (v k.succ)) (fomPrimalForcing F k) := by
  let E : Fin (F.K + 1) → ℝ :=
    fun k ↦ (1 / 2) * (F.ρ * mNormSq F.M_H (v k) + mNormSq (A_h F q.ofLp) (u k))
  have htele := fin_sum_sub E
  simp only [E, h.1, h.2.1] at htele; rw [← htele]
  exact Finset.sum_le_sum fun k _ ↦ fomPrimal_energy_dissipation hdt hζ hρ hMH hAq h k

end PrimalSystem

end Papers.arxiv_2605_19896

end
