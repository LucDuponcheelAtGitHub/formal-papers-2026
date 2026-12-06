module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aashutosh Sharma, Andreas Bartel, Manuel
   Schaller, "Goal-Oriented Time Adaptivity for Linear Port-Hamiltonian Differential-Algebraic
   Equations of Index 1", arXiv:2605.14082, https://arxiv.org/abs/2605.14082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Core Definitions for Linear Index-1 Port-Hamiltonian DAEs

This module introduces the structural definitions and shared linear-algebraic and Sobolev-space
machinery for linear index-1 port-Hamiltonian differential-algebraic equations (pH-DAEs) from
Section 1 and Section 2.1 of Sharma, Bartel, and Schaller (`arXiv:2605.14082`).

## Main definitions
* `LinearPHDAE`: descriptor matrices `(E, J, R, Q, B)` under repaired Assumption 2.1.
* `KernelSplitting`: kernel-splitting pair `(V, W)` transforming the pH-DAE into semi-explicit form.
* `ReducedPHSystem`: reduced differential system `E₁₁ x₁' + S x₁ = F` obtained via Schur complement.
* `TimeGrid`: strictly increasing temporal partition `0 = t₀ < t₁ < ⋯ < t_N = T`.
* `IsH1On` and `BrokenH1`: 1D Sobolev space `H¹(a, b; ℝʳ)` and broken space `Z`.

## Main results
* `assumption_2_1_literal_inconsistent`: proves that literal Assumption 2.1(a)+(b) (`rk E = r < n`,
  `Q` nonsingular, `Eᵀ Q > 0`) is inconsistent, motivating the sharp repair `Eᵀ Q ≥ 0`.
* `LinearPHDAE.power_balance` and `LinearPHDAE.energy_balance`: Eqs. (2)–(3) for smooth solutions.
* `KernelSplitting.posDef_E₁₁`, `KernelSplitting.posSemidef_symPart_S`: inherited pH structure.
* `ReducedPHSystem.isUnit_stepMatrix`, `ReducedPHSystem.isUnit_adjointStepMatrix`: Remarks 3.3, 3.7.
* `IsH1On.integral_inner_add_integral_inner`: integration by parts for `H¹` functions via Fubini.
-/

namespace Papers.arxiv_2605_14082

open Matrix MeasureTheory
open scoped InnerProductSpace BigOperators

public section

/-- Euclidean state space `ℝʳ` equipped with the standard inner product and `ℓ²` norm. -/
abbrev StateVec (r : ℕ) := EuclideanSpace ℝ (Fin r)

/-- Apply a real `m × n` matrix to a Euclidean vector `v : StateVec n`. -/
noncomputable def matApply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : StateVec n) :
    StateVec m :=
  Matrix.toEuclideanLin M v

theorem matApply_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : StateVec n) :
    matApply M v = Matrix.toEuclideanLin M v := by rfl

theorem matApply_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : StateVec n) (i : Fin m) :
    matApply M v i = (M *ᵥ v.ofLp) i := by
  rw [matApply_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp only [Matrix.toLin_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, mul_one]
    refine congrArg (fun w => (M *ᵥ w) i) ?_
    ext j
    simp [EuclideanSpace.basisFun_repr]
  · intro b _ hbi
    simp [EuclideanSpace.single, hbi.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

@[simp]
theorem matApply_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matApply M 0 = 0 :=
  map_zero _

@[simp]
theorem matApply_add {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (u v : StateVec n) :
    matApply M (u + v) = matApply M u + matApply M v :=
  map_add _ u v

@[simp]
theorem matApply_sub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (u v : StateVec n) :
    matApply M (u - v) = matApply M u - matApply M v :=
  map_sub _ u v

@[simp]
theorem matApply_smul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (v : StateVec n) :
    matApply M (c • v) = c • matApply M v :=
  map_smul _ c v

@[simp]
theorem matApply_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : StateVec n) :
    matApply M (-v) = -matApply M v :=
  map_neg _ v

@[simp]
theorem matApply_one {n : ℕ} (v : StateVec n) :
    matApply (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  ext i
  simp [matApply_apply]

@[simp]
theorem matApply_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (v : StateVec n) :
    matApply (A * B) v = matApply A (matApply B v) := by
  have hB : (matApply B v).ofLp = B *ᵥ v.ofLp := by
    ext j
    exact matApply_apply B v j
  ext i
  rw [matApply_apply, matApply_apply, hB, Matrix.mulVec_mulVec]

@[simp]
theorem matApply_add_matrix {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (v : StateVec n) :
    matApply (A + B) v = matApply A v + matApply B v := by
  simp [matApply_def]

@[simp]
theorem matApply_sub_matrix {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (v : StateVec n) :
    matApply (A - B) v = matApply A v - matApply B v := by
  simp [matApply_def]

@[simp]
theorem matApply_smul_matrix {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (v : StateVec n) :
    matApply (c • A) v = c • matApply A v := by
  simp [matApply_def]

@[simp]
theorem matApply_zero_matrix {m n : ℕ} (v : StateVec n) :
    matApply (0 : Matrix (Fin m) (Fin n) ℝ) v = 0 := by
  simp [matApply_def]

@[simp]
theorem matApply_neg_matrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : StateVec n) :
    matApply (-A) v = -matApply A v := by
  simp [matApply_def]

theorem inner_matApply_eq_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : StateVec m) (v : StateVec n) :
    ⟪u, matApply A v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matApply_apply]
  ring

theorem inner_matApply_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : StateVec n) (v : StateVec m) :
    ⟪matApply A u, v⟫_ℝ = ⟪u, matApply Aᵀ v⟫_ℝ := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  have h1 : Aᴴ = Aᵀ := rfl
  rw [matApply_def, matApply_def, ← h1, h, LinearMap.adjoint_inner_right]

theorem inner_matApply_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : StateVec m) (v : StateVec n) :
    ⟪u, matApply A v⟫_ℝ = ⟪matApply Aᵀ u, v⟫_ℝ := by
  rw [real_inner_comm, inner_matApply_left, real_inner_comm]

/-- Symmetric part `S̃ = (1/2) (S + Sᵀ)` of a square matrix (Eq. (12), `eq:Stilde-def`). -/
noncomputable def symPart {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / 2 : ℝ) • (S + Sᵀ)

theorem symPart_def {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    symPart S = (1 / 2 : ℝ) • (S + Sᵀ) := by rfl

theorem symPart_isHermitian {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    (symPart S).IsHermitian := by
  rw [Matrix.IsHermitian, symPart_def]
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

@[simp]
theorem symPart_transpose {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    symPart Sᵀ = symPart S := by
  simp only [symPart_def, Matrix.transpose_transpose, add_comm]

theorem inner_matApply_symPart {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (v : StateVec r) :
    ⟪matApply (symPart S) v, v⟫_ℝ = ⟪matApply S v, v⟫_ℝ := by
  rw [symPart_def, matApply_smul_matrix, matApply_add_matrix, inner_smul_left, inner_add_left]
  simp only [conj_trivial]
  rw [inner_matApply_left Sᵀ, Matrix.transpose_transpose, real_inner_comm]
  ring

theorem inner_matApply_transpose_self {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (v : StateVec r) :
    ⟪matApply Sᵀ v, v⟫_ℝ = ⟪matApply S v, v⟫_ℝ := by
  rw [inner_matApply_left, Matrix.transpose_transpose, real_inner_comm]

theorem inner_matApply_skew_self {r : ℕ} {J : Matrix (Fin r) (Fin r) ℝ}
    (hJ : Jᵀ = -J) (v : StateVec r) :
    ⟪matApply J v, v⟫_ℝ = 0 := by
  have h1 : ⟪matApply J v, v⟫_ℝ = -⟪matApply J v, v⟫_ℝ := by
    calc ⟪matApply J v, v⟫_ℝ = ⟪v, matApply Jᵀ v⟫_ℝ := inner_matApply_left J v v
      _ = ⟪v, matApply (-J) v⟫_ℝ := by rw [hJ]
      _ = -⟪v, matApply J v⟫_ℝ := by rw [matApply_neg_matrix, inner_neg_right]
      _ = -⟪matApply J v, v⟫_ℝ := by rw [real_inner_comm]
  linarith

/-- Squared energy norm `‖v‖_{E₁₁}² = ⟨E₁₁ v, v⟩` (Proposition 2.3). -/
noncomputable def energyNormSq {r : ℕ} (E₁₁ : Matrix (Fin r) (Fin r) ℝ) (v : StateVec r) : ℝ :=
  ⟪matApply E₁₁ v, v⟫_ℝ

theorem energyNormSq_def {r : ℕ} (E₁₁ : Matrix (Fin r) (Fin r) ℝ) (v : StateVec r) :
    energyNormSq E₁₁ v = ⟪matApply E₁₁ v, v⟫_ℝ := by rfl

/-- Energy norm `‖v‖_{E₁₁} = √⟨E₁₁ v, v⟩`. -/
noncomputable def energyNorm {r : ℕ} (E₁₁ : Matrix (Fin r) (Fin r) ℝ) (v : StateVec r) : ℝ :=
  Real.sqrt (energyNormSq E₁₁ v)

theorem energyNorm_def {r : ℕ} (E₁₁ : Matrix (Fin r) (Fin r) ℝ) (v : StateVec r) :
    energyNorm E₁₁ v = Real.sqrt (energyNormSq E₁₁ v) := by rfl

theorem energyNormSq_nonneg {r : ℕ} {E₁₁ : Matrix (Fin r) (Fin r) ℝ}
    (hE : E₁₁.PosSemidef) (v : StateVec r) :
    0 ≤ energyNormSq E₁₁ v := by
  rw [energyNormSq_def, real_inner_comm, inner_matApply_eq_dotProduct]
  simpa only [star_trivial] using hE.dotProduct_mulVec_nonneg v.ofLp

theorem energyNormSq_pos {r : ℕ} {E₁₁ : Matrix (Fin r) (Fin r) ℝ}
    (hE : E₁₁.PosDef) {v : StateVec r} (hv : v ≠ 0) :
    0 < energyNormSq E₁₁ v := by
  rw [energyNormSq_def, real_inner_comm, inner_matApply_eq_dotProduct]
  have hv' : v.ofLp ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congrFun h0 i
  simpa only [star_trivial] using hE.dotProduct_mulVec_pos hv'

@[simp]
theorem energyNorm_sq {r : ℕ} {E₁₁ : Matrix (Fin r) (Fin r) ℝ}
    (hE : E₁₁.PosSemidef) (v : StateVec r) :
    (energyNorm E₁₁ v) ^ 2 = energyNormSq E₁₁ v :=
  Real.sq_sqrt (energyNormSq_nonneg hE v)

@[simp]
theorem energyNormSq_zero {r : ℕ} (E₁₁ : Matrix (Fin r) (Fin r) ℝ) :
    energyNormSq E₁₁ 0 = 0 := by
  simp [energyNormSq_def]

@[simp]
theorem energyNorm_zero {r : ℕ} (E₁₁ : Matrix (Fin r) (Fin r) ℝ) :
    energyNorm E₁₁ 0 = 0 := by
  simp [energyNorm_def]

theorem energyNorm_nonneg {r : ℕ} (E₁₁ : Matrix (Fin r) (Fin r) ℝ) (v : StateVec r) :
    0 ≤ energyNorm E₁₁ v :=
  Real.sqrt_nonneg _

/-- Polarization/telescoping identity used in Step 1 of Lemma 3.4 and Lemma 3.8:
`⟨A (a - b), a⟩ = (1/2) (‖a‖_A² - ‖b‖_A² + ‖a - b‖_A²)` for symmetric `A`. -/
theorem inner_sub_self_eq_energyNormSq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (a b : StateVec r) :
    ⟪matApply A (a - b), a⟫_ℝ =
      (1 / 2 : ℝ) * (energyNormSq A a - energyNormSq A b + energyNormSq A (a - b)) := by
  have hsym : ⟪matApply A b, a⟫_ℝ = ⟪matApply A a, b⟫_ℝ := by
    have hAt : Aᵀ = A := hA.eq
    rw [inner_matApply_left, hAt, real_inner_comm]
  simp only [energyNormSq_def, matApply_sub, inner_sub_left, inner_sub_right]
  linarith

/-- Expansion `‖w + d‖_A² = ‖w‖_A² + 2 ⟨A d, w⟩ + ‖d‖_A²` for symmetric `A` (Proposition 5.1). -/
theorem energyNormSq_add {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (w d : StateVec r) :
    energyNormSq A (w + d) =
      energyNormSq A w + 2 * ⟪matApply A d, w⟫_ℝ + energyNormSq A d := by
  have hsym : ⟪matApply A w, d⟫_ℝ = ⟪matApply A d, w⟫_ℝ := by
    have hAt : Aᵀ = A := hA.eq
    rw [inner_matApply_left, hAt, real_inner_comm]
  simp only [energyNormSq_def, matApply_add, inner_add_left, inner_add_right]
  linarith

/-- Minimum eigenvalue `λ_min(M)` of a symmetric `r × r` matrix (`0` when `r = 0`). -/
noncomputable def minEig {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.IsHermitian) : ℝ :=
  if h : 0 < r then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) hM.eigenvalues
  else 0

/-- Maximum eigenvalue `λ_max(M)` of a symmetric `r × r` matrix (`0` when `r = 0`). -/
noncomputable def maxEig {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.IsHermitian) : ℝ :=
  if h : 0 < r then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) hM.eigenvalues
  else 0

theorem minEig_le_eigenvalues {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsHermitian)
    (i : Fin r) :
    minEig M hM ≤ hM.eigenvalues i := by
  have hr : 0 < r := Fin.pos i
  simp only [minEig, hr, ↓reduceDIte]
  exact Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)

theorem eigenvalues_le_maxEig {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsHermitian)
    (i : Fin r) :
    hM.eigenvalues i ≤ maxEig M hM := by
  have hr : 0 < r := Fin.pos i
  simp only [maxEig, hr, ↓reduceDIte]
  exact Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)

theorem minEig_mul_norm_sq_le_inner {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsHermitian)
    (v : StateVec r) :
    minEig M hM * ‖v‖ ^ 2 ≤ ⟪matApply M v, v⟫_ℝ := by
  let b := hM.eigenvectorBasis
  have hv : v = ∑ j : Fin r, ⟪b j, v⟫_ℝ • b j := (b.sum_repr' v).symm
  have hnorm : ‖v‖ ^ 2 = ∑ j : Fin r, ‖⟪b j, v⟫_ℝ‖ ^ 2 := by
    have h1 : ‖v‖ = ‖b.repr v‖ := (b.repr.norm_map v).symm
    rw [h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [b.repr_apply_apply]
  have hinner : ⟪matApply M v, v⟫_ℝ = ∑ j : Fin r, hM.eigenvalues j * ‖⟪b j, v⟫_ℝ‖ ^ 2 := by
    rw [matApply_def, real_inner_comm]
    conv_lhs => rw [hv]
    simpa [b] using hM.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j => ⟪b j, v⟫_ℝ)
  rw [hnorm, hinner, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (minEig_le_eigenvalues hM j) (sq_nonneg _)

theorem inner_le_maxEig_mul_norm_sq {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsHermitian)
    (v : StateVec r) :
    ⟪matApply M v, v⟫_ℝ ≤ maxEig M hM * ‖v‖ ^ 2 := by
  let b := hM.eigenvectorBasis
  have hv : v = ∑ j : Fin r, ⟪b j, v⟫_ℝ • b j := (b.sum_repr' v).symm
  have hnorm : ‖v‖ ^ 2 = ∑ j : Fin r, ‖⟪b j, v⟫_ℝ‖ ^ 2 := by
    have h1 : ‖v‖ = ‖b.repr v‖ := (b.repr.norm_map v).symm
    rw [h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [b.repr_apply_apply]
  have hinner : ⟪matApply M v, v⟫_ℝ = ∑ j : Fin r, hM.eigenvalues j * ‖⟪b j, v⟫_ℝ‖ ^ 2 := by
    rw [matApply_def, real_inner_comm]
    conv_lhs => rw [hv]
    simpa [b] using hM.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j => ⟪b j, v⟫_ℝ)
  rw [hnorm, hinner, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_maxEig hM j) (sq_nonneg _)

theorem minEig_pos_of_posDef {r : ℕ} (hr : 0 < r) {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.PosDef) :
    0 < minEig M hM.isHermitian := by
  simp only [minEig, hr, ↓reduceDIte, Finset.lt_inf'_iff]
  intro i _
  exact hM.eigenvalues_pos i

theorem minEig_nonneg_of_posSemidef {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.PosSemidef) :
    0 ≤ minEig M hM.isHermitian := by
  by_cases hr : 0 < r
  · simp only [minEig, hr, ↓reduceDIte, Finset.le_inf'_iff]
    intro i _
    exact hM.eigenvalues_nonneg i
  · simp only [minEig, hr, ↓reduceDIte, le_rfl]

theorem maxEig_pos_of_posDef {r : ℕ} (hr : 0 < r) {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.PosDef) :
    0 < maxEig M hM.isHermitian := by
  have hle : minEig M hM.isHermitian ≤ maxEig M hM.isHermitian := by
    let i0 : Fin r := ⟨0, hr⟩
    exact (minEig_le_eigenvalues hM.isHermitian i0).trans
      (eigenvalues_le_maxEig hM.isHermitian i0)
  exact lt_of_lt_of_le (minEig_pos_of_posDef hr hM) hle

/-! ### Assumption 2.1, Erratum 1, and Port-Hamiltonian DAE Structure -/

/-- **Erratum 1 (Assumption 2.1(a)+(b) inconsistency)**:
If `E ∈ ℝ^{n × n}` has `rk(E) = r < n`, then for any `Q ∈ ℝ^{n × n}` the product `Eᵀ Q` cannot
be symmetric positive definite (`(Eᵀ * Q).PosDef`). The sharp intended condition in Assumption
2.1(b) is positive semi-definiteness `(Eᵀ * Q).PosSemidef`, which matches Eq. (6). -/
theorem assumption_2_1_literal_inconsistent {n r : ℕ} {E Q : Matrix (Fin n) (Fin n) ℝ}
    (hrk : E.rank = r) (hr : r < n) (hEQ : (Eᵀ * Q).PosDef) :
    False := by
  have hunit : IsUnit (Eᵀ * Q) := hEQ.isUnit
  have hdet_ne : (Eᵀ * Q).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
  have hdetE_ne : E.det ≠ 0 := by
    intro h0
    apply hdet_ne
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul]
  have hunitE : IsUnit E.det := isUnit_iff_ne_zero.mpr hdetE_ne
  have hbij : Function.Bijective (Matrix.toEuclideanLin E) := by
    have hinj : Function.Injective E.mulVecLin := by
      intro x y hxy
      change E *ᵥ x = E *ᵥ y at hxy
      have h1 : E⁻¹ *ᵥ (E *ᵥ x) = E⁻¹ *ᵥ (E *ᵥ y) := congrArg (E⁻¹ *ᵥ ·) hxy
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E hunitE,
        Matrix.one_mulVec, Matrix.one_mulVec] at h1
    have hsurj : Function.Surjective E.mulVecLin := LinearMap.surjective_of_injective hinj
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h1 : E.mulVecLin x.ofLp = E.mulVecLin y.ofLp := by
        ext i
        have := congrArg (fun z : StateVec n => z i) hxy
        simpa only [← matApply_def, matApply_apply, Matrix.mulVecLin_apply] using this
      have h2 := hinj h1
      ext i
      exact congrFun h2 i
    · intro y
      obtain ⟨x, hx⟩ := hsurj y.ofLp
      refine ⟨WithLp.toLp 2 x, ?_⟩
      ext i
      have := congrFun hx i
      simpa only [← matApply_def, matApply_apply, Matrix.mulVecLin_apply] using this
  have hrange : LinearMap.range (Matrix.toEuclideanLin E) = ⊤ :=
    LinearMap.range_eq_top.mpr hbij.2
  have hrank : E.rank = n := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hrange, finrank_top,
      finrank_euclideanSpace_fin]
  omega

/-- Linear port-Hamiltonian DAE of index 1 under repaired Assumption 2.1 (`ass:ph-structure`).
The descriptor system is `d/dt (E x(t)) = (J - R) Q x(t) + B u(t)`, `y(t) = Bᵀ Q x(t)`. -/
structure LinearPHDAE (n m r : ℕ) where
  /-- Descriptor mass matrix `E ∈ ℝ^{n × n}` (singular of rank `r < n`). -/
  E : Matrix (Fin n) (Fin n) ℝ
  /-- Skew-symmetric interconnection matrix `J = -Jᵀ ∈ ℝ^{n × n}`. -/
  J : Matrix (Fin n) (Fin n) ℝ
  /-- Symmetric positive semi-definite dissipation matrix `R = Rᵀ ≥ 0`. -/
  R : Matrix (Fin n) (Fin n) ℝ
  /-- Nonsingular energy metric matrix `Q ∈ ℝ^{n × n}` with `Eᵀ Q = Qᵀ E ≥ 0`. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- Input/port matrix `B ∈ ℝ^{n × m}`. -/
  B : Matrix (Fin n) (Fin m) ℝ
  rank_E : E.rank = r
  hr_lt : r < n
  isUnit_Q : IsUnit Q
  posSemidef_EQ : (Eᵀ * Q).PosSemidef
  skew_J : Jᵀ = -J
  posSemidef_R : R.PosSemidef

/-- Quadratic DAE Hamiltonian `ℋ_DAE(x) = (1/2) xᵀ Eᵀ Q x` (Section 1). -/
noncomputable def LinearPHDAE.hamiltonian {n m r : ℕ} (sys : LinearPHDAE n m r)
    (x : StateVec n) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, matApply (sys.Eᵀ * sys.Q) x⟫_ℝ

theorem LinearPHDAE.hamiltonian_def {n m r : ℕ} (sys : LinearPHDAE n m r) (x : StateVec n) :
    sys.hamiltonian x = (1 / 2 : ℝ) * ⟪x, matApply (sys.Eᵀ * sys.Q) x⟫_ℝ := by rfl

/-- Conjugated output `y = Bᵀ Q x` (Eq. (1b), `eq:ph-dae-output`). -/
noncomputable def LinearPHDAE.output {n m r : ℕ} (sys : LinearPHDAE n m r)
    (x : StateVec n) : StateVec m :=
  matApply (sys.Bᵀ * sys.Q) x

theorem LinearPHDAE.output_def {n m r : ℕ} (sys : LinearPHDAE n m r) (x : StateVec n) :
    sys.output x = matApply (sys.Bᵀ * sys.Q) x := by rfl

/-- **Power balance** (Eq. (2), `eq:power-balance`):
for a differentiable trajectory solving `E x'(t) = (J - R) Q x(t) + B u(t)`,
`d/dt ℋ_DAE(x(t)) = ⟨y(t), u(t)⟩ - ⟨Q x(t), R Q x(t)⟩`. -/
theorem LinearPHDAE.power_balance {n m r : ℕ} (sys : LinearPHDAE n m r)
    {x : ℝ → StateVec n} {x' : StateVec n} {u : StateVec m} {t : ℝ}
    (hx : HasDerivAt x x' t)
    (hdae : matApply sys.E x' = matApply ((sys.J - sys.R) * sys.Q) (x t) + matApply sys.B u) :
    HasDerivAt (fun τ => sys.hamiltonian (x τ))
      (⟪sys.output (x t), u⟫_ℝ -
        ⟪matApply sys.Q (x t), matApply sys.R (matApply sys.Q (x t))⟫_ℝ) t := by
  have hsym : (sys.Eᵀ * sys.Q)ᵀ = sys.Eᵀ * sys.Q := sys.posSemidef_EQ.isHermitian.eq
  let L : StateVec n →L[ℝ] StateVec n := (sys.Eᵀ * sys.Q).toEuclideanLin.toContinuousLinearMap
  have hL : ∀ v, L v = matApply (sys.Eᵀ * sys.Q) v := fun _ => rfl
  have hderiv_inner : HasDerivAt (fun τ => ⟪x τ, L (x τ)⟫_ℝ)
      (⟪x t, L x'⟫_ℝ + ⟪x', L (x t)⟫_ℝ) t :=
    hx.inner ℝ (L.hasFDerivAt.comp_hasDerivAt t hx)
  have hderiv_H : HasDerivAt (fun τ => sys.hamiltonian (x τ))
      ((1 / 2 : ℝ) * (⟪x t, L x'⟫_ℝ + ⟪x', L (x t)⟫_ℝ)) t := by
    simpa [LinearPHDAE.hamiltonian_def, hL] using hderiv_inner.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (⟪x t, L x'⟫_ℝ + ⟪x', L (x t)⟫_ℝ) =
      ⟪sys.output (x t), u⟫_ℝ -
        ⟪matApply sys.Q (x t), matApply sys.R (matApply sys.Q (x t))⟫_ℝ := by
    have h1 : ⟪x', L (x t)⟫_ℝ = ⟪x t, L x'⟫_ℝ := by
      rw [hL, hL, real_inner_comm, inner_matApply_left, hsym]
    have h2 : ⟪x t, L x'⟫_ℝ = ⟪matApply sys.Q (x t), matApply sys.E x'⟫_ℝ := by
      have hQE : sys.Qᵀ * sys.E = sys.Eᵀ * sys.Q := by
        simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hsym
      rw [hL, ← hQE, matApply_mul, inner_matApply_right, Matrix.transpose_transpose]
    rw [h1, h2, hdae, inner_add_right, matApply_mul, matApply_sub_matrix, inner_sub_right]
    have hJ0 : ⟪matApply sys.Q (x t), matApply sys.J (matApply sys.Q (x t))⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact inner_matApply_skew_self sys.skew_J _
    have hB : ⟪matApply sys.Q (x t), matApply sys.B u⟫_ℝ = ⟪sys.output (x t), u⟫_ℝ := by
      rw [LinearPHDAE.output_def, matApply_mul, inner_matApply_right]
    rw [hJ0, hB]
    ring
  rwa [hval] at hderiv_H

/-- **Energy balance** (Eq. (3), `eq:energy-balance`): integrating power balance over `[s, t]`. -/
theorem LinearPHDAE.energy_balance {n m r : ℕ} (sys : LinearPHDAE n m r)
    {x x' : ℝ → StateVec n} {u : ℝ → StateVec m} {s t : ℝ} (hst : s ≤ t)
    (hcont : ContinuousOn x (Set.Icc s t))
    (hx : ∀ τ ∈ Set.Ioo s t, HasDerivAt x (x' τ) τ)
    (hdae : ∀ τ ∈ Set.Ioo s t,
      matApply sys.E (x' τ) = matApply ((sys.J - sys.R) * sys.Q) (x τ) + matApply sys.B (u τ))
    (hint : IntervalIntegrable
      (fun τ => ⟪sys.output (x τ), u τ⟫_ℝ -
        ⟪matApply sys.Q (x τ), matApply sys.R (matApply sys.Q (x τ))⟫_ℝ) volume s t) :
    sys.hamiltonian (x t) - sys.hamiltonian (x s) =
      ∫ τ in s..t, (⟪sys.output (x τ), u τ⟫_ℝ -
        ⟪matApply sys.Q (x τ), matApply sys.R (matApply sys.Q (x τ))⟫_ℝ) := by
  have hcontH : ContinuousOn (fun τ => sys.hamiltonian (x τ)) (Set.Icc s t) := by
    let L : StateVec n →L[ℝ] StateVec n := (sys.Eᵀ * sys.Q).toEuclideanLin.toContinuousLinearMap
    exact continuousOn_const.mul (hcont.inner (L.continuous.comp_continuousOn hcont))
  have hderivH : ∀ τ ∈ Set.Ioo s t, HasDerivAt (fun τ => sys.hamiltonian (x τ))
      (⟪sys.output (x τ), u τ⟫_ℝ -
        ⟪matApply sys.Q (x τ), matApply sys.R (matApply sys.Q (x τ))⟫_ℝ) τ :=
    fun τ hτ => sys.power_balance (hx τ hτ) (hdae τ hτ)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hcontH hderivH hint).symm

/-! ### Kernel Splitting Pair and Schur-Complement Reduction (Section 2.1) -/

/-- Kernel splitting pair `(V, W)` for a `LinearPHDAE n m r` (Section 2.1, Eq. (6)):
`E W = 0`, `(V, W)` is invertible (with `n = r + (n - r)`), and the index-1 block `A₂₂`
is invertible. -/
structure KernelSplitting {n m r : ℕ} (sys : LinearPHDAE n m r) where
  /-- Differential-subspace basis matrix `V ∈ ℝ^{n × r}`. -/
  V : Matrix (Fin n) (Fin r) ℝ
  /-- Kernel-subspace basis matrix `W ∈ ℝ^{n × (n - r)}` satisfying `E W = 0`. -/
  W : Matrix (Fin n) (Fin (n - r)) ℝ
  EW_zero : sys.E * W = 0
  VW_inj : ∀ (v₁ : Fin r → ℝ) (v₂ : Fin (n - r) → ℝ),
    V *ᵥ v₁ + W *ᵥ v₂ = 0 → v₁ = 0 ∧ v₂ = 0
  isUnit_A₂₂ : IsUnit (Wᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * W)

/-- Block `E₁₁ = Vᵀ Qᵀ E V` (Eq. (6)). -/
def KernelSplitting.E₁₁ {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin r) (Fin r) ℝ :=
  ks.Vᵀ * sys.Qᵀ * sys.E * ks.V

/-- Block `A₁₁ = Vᵀ Qᵀ (J - R) Q V`. -/
def KernelSplitting.A₁₁ {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin r) (Fin r) ℝ :=
  ks.Vᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * ks.V

/-- Block `A₁₂ = Vᵀ Qᵀ (J - R) Q W`. -/
def KernelSplitting.A₁₂ {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin r) (Fin (n - r)) ℝ :=
  ks.Vᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * ks.W

/-- Block `A₂₁ = Wᵀ Qᵀ (J - R) Q V`. -/
def KernelSplitting.A₂₁ {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin (n - r)) (Fin r) ℝ :=
  ks.Wᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * ks.V

/-- Block `A₂₂ = Wᵀ Qᵀ (J - R) Q W`. -/
def KernelSplitting.A₂₂ {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin (n - r)) (Fin (n - r)) ℝ :=
  ks.Wᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * ks.W

/-- Reduced input block `B₁ = Vᵀ Qᵀ B`. -/
def KernelSplitting.B₁ {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin r) (Fin m) ℝ :=
  ks.Vᵀ * sys.Qᵀ * sys.B

/-- Algebraic input block `B₂ = Wᵀ Qᵀ B`. -/
def KernelSplitting.B₂ {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin (n - r)) (Fin m) ℝ :=
  ks.Wᵀ * sys.Qᵀ * sys.B

/-- Schur complement operator `S = -(A₁₁ - A₁₂ A₂₂⁻¹ A₂₁)` (Eq. (9), `eq:S-and-F-def`). -/
noncomputable def KernelSplitting.S {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin r) (Fin r) ℝ :=
  -(ks.A₁₁ - ks.A₁₂ * ks.A₂₂⁻¹ * ks.A₂₁)

/-- Reduced forcing matrix `B_red = B₁ - A₁₂ A₂₂⁻¹ B₂` (Eq. (9), `eq:S-and-F-def`). -/
noncomputable def KernelSplitting.B_red {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin r) (Fin m) ℝ :=
  ks.B₁ - ks.A₁₂ * ks.A₂₂⁻¹ * ks.B₂

/-- Algebraic reconstruction `x̂₂(x₁, u) = -A₂₂⁻¹ (A₂₁ x₁ + B₂ u)` (Eq. (8)). -/
noncomputable def KernelSplitting.x₂Hat {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) (x₁ : StateVec r) (u : StateVec m) : StateVec (n - r) :=
  -matApply ks.A₂₂⁻¹ (matApply ks.A₂₁ x₁ + matApply ks.B₂ u)

theorem KernelSplitting.x₂Hat_def {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) (x₁ : StateVec r) (u : StateVec m) :
    ks.x₂Hat x₁ u = -matApply ks.A₂₂⁻¹ (matApply ks.A₂₁ x₁ + matApply ks.B₂ u) := by rfl

theorem KernelSplitting.E₁₁_def {n m r : ℕ} {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.E₁₁ = ks.Vᵀ * sys.Qᵀ * sys.E * ks.V := by rfl

theorem KernelSplitting.A₁₁_def {n m r : ℕ} {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.A₁₁ = ks.Vᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * ks.V := by rfl

theorem KernelSplitting.A₁₂_def {n m r : ℕ} {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.A₁₂ = ks.Vᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * ks.W := by rfl

theorem KernelSplitting.A₂₁_def {n m r : ℕ} {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.A₂₁ = ks.Wᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * ks.V := by rfl

theorem KernelSplitting.A₂₂_def {n m r : ℕ} {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.A₂₂ = ks.Wᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * ks.W := by rfl

theorem KernelSplitting.B₁_def {n m r : ℕ} {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.B₁ = ks.Vᵀ * sys.Qᵀ * sys.B := by rfl

theorem KernelSplitting.B₂_def {n m r : ℕ} {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.B₂ = ks.Wᵀ * sys.Qᵀ * sys.B := by rfl

theorem KernelSplitting.S_def {n m r : ℕ} {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.S = -(ks.A₁₁ - ks.A₁₂ * ks.A₂₂⁻¹ * ks.A₂₁) := by rfl

theorem KernelSplitting.B_red_def {n m r : ℕ} {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.B_red = ks.B₁ - ks.A₁₂ * ks.A₂₂⁻¹ * ks.B₂ := by rfl

/-- The off-diagonal blocks of `(V, W)ᵀ Qᵀ E (V, W)` vanish (Eq. (6)). -/
theorem KernelSplitting.E_blocks_zero {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) :
    ks.Vᵀ * sys.Qᵀ * sys.E * ks.W = 0 ∧
    ks.Wᵀ * sys.Qᵀ * sys.E * ks.V = 0 ∧
    ks.Wᵀ * sys.Qᵀ * sys.E * ks.W = 0 := by
  have hQE : sys.Qᵀ * sys.E = sys.Eᵀ * sys.Q := by
    have h := sys.posSemidef_EQ.isHermitian.eq
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  refine ⟨?_, ?_, ?_⟩
  · calc ks.Vᵀ * sys.Qᵀ * sys.E * ks.W = ks.Vᵀ * sys.Qᵀ * (sys.E * ks.W) := by
          simp [Matrix.mul_assoc]
      _ = 0 := by rw [ks.EW_zero, Matrix.mul_zero]
  · calc ks.Wᵀ * sys.Qᵀ * sys.E * ks.V = ks.Wᵀ * (sys.Qᵀ * sys.E) * ks.V := by
          simp [Matrix.mul_assoc]
      _ = ks.Wᵀ * (sys.Eᵀ * sys.Q) * ks.V := by rw [hQE]
      _ = (sys.E * ks.W)ᵀ * sys.Q * ks.V := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [ks.EW_zero, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul]
  · calc ks.Wᵀ * sys.Qᵀ * sys.E * ks.W = ks.Wᵀ * sys.Qᵀ * (sys.E * ks.W) := by
          simp [Matrix.mul_assoc]
      _ = 0 := by rw [ks.EW_zero, Matrix.mul_zero]

/-- **Inherited positive definiteness of `E₁₁`** (Section 2.1, line 339):
`E₁₁ = Vᵀ Qᵀ E V` is symmetric positive definite (`E₁₁.PosDef`). -/
theorem KernelSplitting.posDef_E₁₁ {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : ks.E₁₁.PosDef := by
  have hQE_eq : sys.Qᵀ * sys.E = sys.Eᵀ * sys.Q := by
    have h := sys.posSemidef_EQ.isHermitian.eq
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  have hrewrite : ks.E₁₁ = ks.Vᵀ * (sys.Eᵀ * sys.Q) * ks.V := by
    rw [KernelSplitting.E₁₁, Matrix.mul_assoc ks.Vᵀ, hQE_eq, Matrix.mul_assoc]
  have hpsd : (ks.E₁₁).PosSemidef := by
    rw [hrewrite]
    exact sys.posSemidef_EQ.conjTranspose_mul_mul_same ks.V
  have hW_inj : Function.Injective ks.W.mulVecLin := by
    intro w₁ w₂ hw
    change ks.W *ᵥ w₁ = ks.W *ᵥ w₂ at hw
    have h0 : ks.V *ᵥ 0 + ks.W *ᵥ (w₁ - w₂) = 0 := by
      rw [Matrix.mulVec_zero, zero_add, Matrix.mulVec_sub, hw, sub_self]
    exact sub_eq_zero.mp (ks.VW_inj 0 (w₁ - w₂) h0).2
  have hW_sub : LinearMap.range ks.W.mulVecLin ≤ LinearMap.ker sys.E.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    change sys.E *ᵥ (ks.W *ᵥ w) = 0
    rw [Matrix.mulVec_mulVec, ks.EW_zero, Matrix.zero_mulVec]
  have hdim_ker : Module.finrank ℝ (LinearMap.ker sys.E.mulVecLin) = n - r := by
    have h1 := LinearMap.finrank_range_add_finrank_ker sys.E.mulVecLin
    have h2 : Module.finrank ℝ (LinearMap.range sys.E.mulVecLin) = r := by
      simpa [Matrix.rank] using sys.rank_E
    have h3 : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    omega
  have hdim_W : Module.finrank ℝ (LinearMap.range ks.W.mulVecLin) = n - r := by
    rw [LinearMap.finrank_range_of_inj hW_inj, Module.finrank_fin_fun]
  have hker_eq : LinearMap.range ks.W.mulVecLin = LinearMap.ker sys.E.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hW_sub (by rw [hdim_W, hdim_ker])
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun v hv => ?_⟩
  have hnonneg : 0 ≤ star v ⬝ᵥ (ks.E₁₁ *ᵥ v) := hpsd.dotProduct_mulVec_nonneg v
  by_contra hle
  have hzero : star v ⬝ᵥ (ks.E₁₁ *ᵥ v) = 0 := le_antisymm (not_lt.mp hle) hnonneg
  have hEQ_v : (sys.Eᵀ * sys.Q) *ᵥ (ks.V *ᵥ v) = 0 := by
    have h1 : (ks.V *ᵥ v) ⬝ᵥ ((sys.Eᵀ * sys.Q) *ᵥ (ks.V *ᵥ v)) = 0 := by
      have hquad : star v ⬝ᵥ (ks.E₁₁ *ᵥ v) =
          (ks.V *ᵥ v) ⬝ᵥ ((sys.Eᵀ * sys.Q) *ᵥ (ks.V *ᵥ v)) := by
        rw [hrewrite]
        simp only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      linarith
    have hsymM : (sys.Eᵀ * sys.Q)ᵀ = sys.Eᵀ * sys.Q := sys.posSemidef_EQ.isHermitian.eq
    set u := ks.V *ᵥ v
    set M := sys.Eᵀ * sys.Q
    ext i
    have hquad_pert : ∀ (y : Fin n → ℝ) (t : ℝ),
        0 ≤ 2 * t * (y ⬝ᵥ (M *ᵥ u)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
      intro y t
      have hnn := sys.posSemidef_EQ.dotProduct_mulVec_nonneg (u + t • y)
      simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hnn
      have hsym_uy : u ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ u) := by
        have h2 := inner_matApply_left M (WithLp.toLp 2 u) (WithLp.toLp 2 y)
        rw [hsymM, real_inner_comm] at h2
        rw [← inner_matApply_eq_dotProduct M (WithLp.toLp 2 u) (WithLp.toLp 2 y),
          ← inner_matApply_eq_dotProduct M (WithLp.toLp 2 y) (WithLp.toLp 2 u)]
        exact h2.symm
      change 0 ≤ u ⬝ᵥ (M *ᵥ u) + t * (y ⬝ᵥ (M *ᵥ u)) +
        t * (u ⬝ᵥ (M *ᵥ y) + t * (y ⬝ᵥ (M *ᵥ y))) at hnn
      rw [h1, hsym_uy] at hnn
      linarith [show 0 + t * (y ⬝ᵥ M *ᵥ u) + t * (y ⬝ᵥ M *ᵥ u + t * (y ⬝ᵥ M *ᵥ y)) =
        2 * t * (y ⬝ᵥ M *ᵥ u) + t ^ 2 * (y ⬝ᵥ M *ᵥ y) by ring]
    have horth : ∀ y : Fin n → ℝ, y ⬝ᵥ (M *ᵥ u) = 0 := by
      intro y
      by_contra hne
      set a := y ⬝ᵥ (M *ᵥ y)
      set b := y ⬝ᵥ (M *ᵥ u)
      have ha : 0 ≤ a := by
        simpa only [star_trivial] using sys.posSemidef_EQ.dotProduct_mulVec_nonneg y
      have hquad := hquad_pert y (-(b / (a + 1)))
      have hpos : 0 < a + 1 := by linarith
      have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hne
      have hcalc : 2 * -(b / (a + 1)) * b + (-(b / (a + 1))) ^ 2 * a =
          -(b ^ 2 * (a + 2) / (a + 1) ^ 2) := by
        field_simp
        ring
      rw [hcalc] at hquad
      have hnum : 0 < b ^ 2 * (a + 2) / (a + 1) ^ 2 :=
        div_pos (mul_pos hsq (by linarith)) (sq_pos_of_pos hpos)
      linarith
    have hdot := horth (Pi.single i 1)
    rw [dotProduct_comm, dotProduct_single, mul_one] at hdot
    exact hdot
  have hEv : sys.E *ᵥ (ks.V *ᵥ v) = 0 := by
    have h1 : sys.Qᵀ *ᵥ (sys.E *ᵥ (ks.V *ᵥ v)) = 0 := by
      rw [Matrix.mulVec_mulVec, hQE_eq]
      exact hEQ_v
    have hQdet : IsUnit sys.Qᵀ.det := by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det sys.Q).mp sys.isUnit_Q
    have h2 : (sys.Qᵀ)⁻¹ *ᵥ (sys.Qᵀ *ᵥ (sys.E *ᵥ (ks.V *ᵥ v))) = 0 := by
      rw [h1, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec] at h2
  have hmem : ks.V *ᵥ v ∈ LinearMap.range ks.W.mulVecLin := by
    rw [hker_eq]
    exact hEv
  obtain ⟨w, hw⟩ := hmem
  have hcomb : ks.V *ᵥ v + ks.W *ᵥ (-w) = 0 := by
    change ks.V *ᵥ v + ks.W.mulVecLin (-w) = 0
    rw [map_neg, hw, add_neg_cancel]
  exact hv (ks.VW_inj v (-w) hcomb).1

/-- **Dissipativity of the Schur complement `S`** (Section 2.1, Eq. (12)):
the symmetric part `S̃ = (1/2)(S + Sᵀ)` is positive semi-definite (`(symPart ks.S).PosSemidef`). -/
theorem KernelSplitting.posSemidef_symPart_S {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : (symPart ks.S).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨symPart_isHermitian ks.S, fun v => ?_⟩
  let w : Fin (n - r) → ℝ := -(ks.A₂₂⁻¹ *ᵥ (ks.A₂₁ *ᵥ v))
  let z : Fin n → ℝ := sys.Q *ᵥ (ks.V *ᵥ v + ks.W *ᵥ w)
  have hA22_det : IsUnit ks.A₂₂.det :=
    (Matrix.isUnit_iff_isUnit_det ks.A₂₂).mp ks.isUnit_A₂₂
  have hA2_zero : ks.A₂₁ *ᵥ v + ks.A₂₂ *ᵥ w = 0 := by
    dsimp only [w]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hA22_det, Matrix.one_mulVec, add_neg_cancel]
  have hquad : v ⬝ᵥ (ks.S *ᵥ v) = -(z ⬝ᵥ ((sys.J - sys.R) *ᵥ z)) := by
    have hA1 : v ⬝ᵥ (ks.A₁₁ *ᵥ v + ks.A₁₂ *ᵥ w) = -(v ⬝ᵥ (ks.S *ᵥ v)) := by
      dsimp only [w, KernelSplitting.S]
      simp only [Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        dotProduct_neg, dotProduct_sub, dotProduct_add, Matrix.mul_assoc]
      ring
    have ht : ∀ {k l : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (K : Matrix (Fin n) (Fin l) ℝ)
        (a : Fin k → ℝ) (b : Fin l → ℝ),
        (sys.Q * P) *ᵥ a ⬝ᵥ ((sys.J - sys.R) * (sys.Q * K)) *ᵥ b =
        a ⬝ᵥ (Pᵀ * (sys.Qᵀ * ((sys.J - sys.R) * (sys.Q * K)))) *ᵥ b := by
      intro k l P K a b
      have h1 : ⟪matApply (sys.Q * P) (WithLp.toLp 2 a),
          matApply ((sys.J - sys.R) * (sys.Q * K)) (WithLp.toLp 2 b)⟫_ℝ =
          ⟪WithLp.toLp 2 a,
            matApply ((sys.Q * P)ᵀ * ((sys.J - sys.R) * (sys.Q * K))) (WithLp.toLp 2 b)⟫_ℝ := by
        rw [inner_matApply_left, ← matApply_mul]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, inner_matApply_eq_dotProduct,
        inner_matApply_eq_dotProduct] at h1
      have hqp : (matApply (sys.Q * P) (WithLp.toLp 2 a)).ofLp = (sys.Q * P) *ᵥ a := by
        ext j
        exact matApply_apply (sys.Q * P) (WithLp.toLp 2 a) j
      simpa only [hqp] using h1
    have hz_expand : z ⬝ᵥ ((sys.J - sys.R) *ᵥ z) =
        v ⬝ᵥ (ks.A₁₁ *ᵥ v + ks.A₁₂ *ᵥ w) + w ⬝ᵥ (ks.A₂₁ *ᵥ v + ks.A₂₂ *ᵥ w) := by
      dsimp only [z, KernelSplitting.A₁₁, KernelSplitting.A₁₂, KernelSplitting.A₂₁,
        KernelSplitting.A₂₂]
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, dotProduct_add, add_dotProduct,
        Matrix.mul_assoc]
      rw [ht ks.V ks.V, ht ks.V ks.W, ht ks.W ks.V, ht ks.W ks.W]
      ring
    rw [hz_expand, hA2_zero, dotProduct_zero, add_zero, hA1, neg_neg]
  have hJ0 : z ⬝ᵥ (sys.J *ᵥ z) = 0 := by
    have h := inner_matApply_skew_self sys.skew_J (WithLp.toLp 2 z)
    rwa [real_inner_comm, inner_matApply_eq_dotProduct] at h
  have hR : 0 ≤ z ⬝ᵥ (sys.R *ᵥ z) := by
    simpa only [star_trivial] using sys.posSemidef_R.dotProduct_mulVec_nonneg z
  have hS_nonneg : 0 ≤ v ⬝ᵥ (ks.S *ᵥ v) := by
    rw [hquad, Matrix.sub_mulVec, dotProduct_sub, hJ0]
    linarith
  have hsym_eq : star v ⬝ᵥ (symPart ks.S *ᵥ v) = v ⬝ᵥ (ks.S *ᵥ v) := by
    have h := inner_matApply_symPart ks.S (WithLp.toLp 2 v)
    rw [real_inner_comm, inner_matApply_eq_dotProduct, real_inner_comm,
      inner_matApply_eq_dotProduct] at h
    simpa only [star_trivial] using h
  rw [hsym_eq]
  exact hS_nonneg

/-- Abstract reduced port-Hamiltonian ODE system `E₁₁ x₁' + S x₁ = F` (Section 2.1, Eq. (9)):
`E₁₁` is symmetric positive definite and `S̃ = (1/2)(S + Sᵀ)` is positive semi-definite. -/
structure ReducedPHSystem (r : ℕ) where
  /-- Reduced symmetric positive definite mass matrix `E₁₁ ∈ ℝ^{r × r}`. -/
  E₁₁ : Matrix (Fin r) (Fin r) ℝ
  /-- Schur-complement system matrix `S ∈ ℝ^{r × r}` with positive semi-definite symmetric part. -/
  S : Matrix (Fin r) (Fin r) ℝ
  posDef_E₁₁ : E₁₁.PosDef
  posSemidef_symS : (symPart S).PosSemidef

/-- Construct the `ReducedPHSystem` from a `LinearPHDAE` and a `KernelSplitting`. -/
noncomputable def KernelSplitting.toReduced {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : ReducedPHSystem r where
  E₁₁ := ks.E₁₁
  S := ks.S
  posDef_E₁₁ := ks.posDef_E₁₁
  posSemidef_symS := ks.posSemidef_symPart_S

@[simp]
theorem KernelSplitting.toReduced_E₁₁ {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : ks.toReduced.E₁₁ = ks.E₁₁ := by rfl

@[simp]
theorem KernelSplitting.toReduced_S {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : ks.toReduced.S = ks.S := by rfl

/-- Reduced Hamiltonian `ℋ(x₁) = (1/2) ⟨E₁₁ x₁, x₁⟩` (Eq. (11), `eq:reduced-H`). -/
noncomputable def ReducedPHSystem.reducedH {r : ℕ} (red : ReducedPHSystem r)
    (x₁ : StateVec r) : ℝ :=
  (1 / 2 : ℝ) * energyNormSq red.E₁₁ x₁

theorem ReducedPHSystem.reducedH_def {r : ℕ} (red : ReducedPHSystem r) (x₁ : StateVec r) :
    red.reducedH x₁ = (1 / 2 : ℝ) * energyNormSq red.E₁₁ x₁ := by rfl

/-- Smallest eigenvalue `α = λ_min(S̃) ≥ 0` of the symmetric part `S̃` of `S`. -/
noncomputable def ReducedPHSystem.alpha {r : ℕ} (red : ReducedPHSystem r) : ℝ :=
  minEig (symPart red.S) red.posSemidef_symS.isHermitian

theorem ReducedPHSystem.alpha_nonneg {r : ℕ} (red : ReducedPHSystem r) : 0 ≤ red.alpha :=
  minEig_nonneg_of_posSemidef red.posSemidef_symS

/-- Smallest eigenvalue `λ_min(E₁₁) > 0` (for `r > 0`). -/
noncomputable def ReducedPHSystem.lambdaMinE {r : ℕ} (red : ReducedPHSystem r) : ℝ :=
  minEig red.E₁₁ red.posDef_E₁₁.isHermitian

/-- Largest eigenvalue `λ_max(E₁₁) > 0` (for `r > 0`). -/
noncomputable def ReducedPHSystem.lambdaMaxE {r : ℕ} (red : ReducedPHSystem r) : ℝ :=
  maxEig red.E₁₁ red.posDef_E₁₁.isHermitian

theorem ReducedPHSystem.lambdaMinE_pos {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r) :
    0 < red.lambdaMinE :=
  minEig_pos_of_posDef hr red.posDef_E₁₁

theorem ReducedPHSystem.lambdaMaxE_pos {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r) :
    0 < red.lambdaMaxE :=
  maxEig_pos_of_posDef hr red.posDef_E₁₁

theorem ReducedPHSystem.alpha_mul_norm_sq_le {r : ℕ} (red : ReducedPHSystem r) (v : StateVec r) :
    red.alpha * ‖v‖ ^ 2 ≤ ⟪matApply red.S v, v⟫_ℝ := by
  rw [← inner_matApply_symPart]
  exact minEig_mul_norm_sq_le_inner red.posSemidef_symS.isHermitian v

theorem ReducedPHSystem.le_alpha {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r) {c : ℝ}
    (hc : ∀ v : StateVec r, c * ‖v‖ ^ 2 ≤ ⟪matApply red.S v, v⟫_ℝ) : c ≤ red.alpha := by
  let hH := red.posSemidef_symS.isHermitian
  simp only [ReducedPHSystem.alpha, minEig, hr, ↓reduceDIte, Finset.le_inf'_iff]
  intro i _
  have hv := hc (hH.eigenvectorBasis i)
  rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, ← inner_matApply_symPart] at hv
  have heig : ⟪matApply (symPart red.S) (hH.eigenvectorBasis i), hH.eigenvectorBasis i⟫_ℝ =
      hH.eigenvalues i := by
    have hmul : matApply (symPart red.S) (hH.eigenvectorBasis i) =
        hH.eigenvalues i • hH.eigenvectorBasis i := by
      ext j; rw [matApply_apply]; simpa using congrFun (hH.mulVec_eigenvectorBasis i) j
    rw [hmul, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      hH.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
  linarith

theorem ReducedPHSystem.inner_S_nonneg {r : ℕ} (red : ReducedPHSystem r) (v : StateVec r) :
    0 ≤ ⟪matApply red.S v, v⟫_ℝ := by
  calc 0 ≤ red.alpha * ‖v‖ ^ 2 := mul_nonneg red.alpha_nonneg (sq_nonneg _)
    _ ≤ ⟪matApply red.S v, v⟫_ℝ := red.alpha_mul_norm_sq_le v

theorem ReducedPHSystem.lambdaMinE_mul_norm_sq_le {r : ℕ} (red : ReducedPHSystem r)
    (v : StateVec r) :
    red.lambdaMinE * ‖v‖ ^ 2 ≤ energyNormSq red.E₁₁ v :=
  minEig_mul_norm_sq_le_inner red.posDef_E₁₁.isHermitian v

theorem ReducedPHSystem.energyNormSq_le_lambdaMaxE {r : ℕ} (red : ReducedPHSystem r)
    (v : StateVec r) :
    energyNormSq red.E₁₁ v ≤ red.lambdaMaxE * ‖v‖ ^ 2 :=
  inner_le_maxEig_mul_norm_sq red.posDef_E₁₁.isHermitian v

/-- **Remark 2.2 (Scaling coercivity)**:
`⟨(S + μ E₁₁) v, v⟩ ≥ (α + μ λ_min(E₁₁)) ‖v‖² ≥ μ λ_min(E₁₁) ‖v‖²` for `μ ≥ 0`. -/
theorem ReducedPHSystem.shifted_coercivity {r : ℕ} (red : ReducedPHSystem r) {μ : ℝ} (hμ : 0 ≤ μ)
    (v : StateVec r) :
    (red.alpha + μ * red.lambdaMinE) * ‖v‖ ^ 2 ≤
      ⟪matApply (red.S + μ • red.E₁₁) v, v⟫_ℝ := by
  rw [matApply_add_matrix, matApply_smul_matrix, inner_add_left, inner_smul_left]
  simp only [conj_trivial]
  have h1 := red.alpha_mul_norm_sq_le v
  have h2 := mul_le_mul_of_nonneg_left (red.lambdaMinE_mul_norm_sq_le v) hμ
  rw [energyNormSq_def] at h2
  linarith

/-- **Remark 3.3 (Primal step well-posedness)**:
`E₁₁ + k S` is invertible for every `k ≥ 0`. -/
theorem ReducedPHSystem.isUnit_stepMatrix {r : ℕ} (red : ReducedPHSystem r) {k : ℝ} (hk : 0 ≤ k) :
    IsUnit (red.E₁₁ + k • red.S) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u : StateVec r := WithLp.toLp 2 v
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hv_ne
    ext i
    exact congrArg (fun z : StateVec r => z i) h0
  have hzero : ⟪matApply (red.E₁₁ + k • red.S) u, u⟫_ℝ = 0 := by
    have hmul : matApply (red.E₁₁ + k • red.S) u = 0 := by
      ext i
      have := congrFun hv_ker i
      simpa only [matApply_apply, PiLp.zero_apply, Pi.zero_apply, u] using this
    rw [hmul, inner_zero_left]
  rw [matApply_add_matrix, matApply_smul_matrix, inner_add_left, inner_smul_left] at hzero
  simp only [conj_trivial] at hzero
  have hpos : 0 < ⟪matApply red.E₁₁ u, u⟫_ℝ := energyNormSq_pos red.posDef_E₁₁ hu_ne
  have hnonneg : 0 ≤ k * ⟪matApply red.S u, u⟫_ℝ := mul_nonneg hk (red.inner_S_nonneg u)
  linarith

/-- **Remark 3.7 (Adjoint step well-posedness)**:
`E₁₁ + k Sᵀ` is invertible for every `k ≥ 0`. -/
theorem ReducedPHSystem.isUnit_adjointStepMatrix {r : ℕ} (red : ReducedPHSystem r)
    {k : ℝ} (hk : 0 ≤ k) :
    IsUnit (red.E₁₁ + k • red.Sᵀ) := by
  have hE : red.E₁₁ᵀ = red.E₁₁ := red.posDef_E₁₁.isHermitian.eq
  have htr : (red.E₁₁ + k • red.S)ᵀ = red.E₁₁ + k • red.Sᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, hE]
  rw [← htr, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (red.isUnit_stepMatrix hk)

/-- The shifted operator `E₁₁ + k (S + μ E₁₁)` is invertible for `k ≥ 0`, `μ ≥ 0`. -/
theorem ReducedPHSystem.isUnit_shiftedStepMatrix {r : ℕ} (red : ReducedPHSystem r)
    {k μ : ℝ} (hk : 0 ≤ k) (hμ : 0 ≤ μ) :
    IsUnit (red.E₁₁ + k • (red.S + μ • red.E₁₁)) := by
  let red' : ReducedPHSystem r :=
    { E₁₁ := red.E₁₁
      S := red.S + μ • red.E₁₁
      posDef_E₁₁ := red.posDef_E₁₁
      posSemidef_symS := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        have hsym : symPart (red.S + μ • red.E₁₁) = symPart red.S + μ • red.E₁₁ := by
          ext i j
          have hE := congrFun (congrFun red.posDef_E₁₁.isHermitian.eq i) j
          simp only [symPart_def, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
            smul_eq_mul]
          have hE' : red.E₁₁ j i = red.E₁₁ i j := hE
          rw [hE']
          ring
        refine ⟨symPart_isHermitian _, fun v => ?_⟩
        rw [hsym, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        exact add_nonneg (red.posSemidef_symS.dotProduct_mulVec_nonneg v)
          (mul_nonneg hμ (red.posDef_E₁₁.posSemidef.dotProduct_mulVec_nonneg v)) }
  exact red'.isUnit_stepMatrix hk

/-! ### Temporal Grids and 1D Sobolev Spaces `H¹` and `Z` -/

/-- Strictly increasing temporal partition `0 = t₀ < t₁ < ⋯ < t_N = T` (Eq. (11), `eq:timegrid`). -/
structure TimeGrid (N : ℕ) (T : ℝ) where
  /-- Strictly increasing grid points `t₀, t₁, …, t_N` with `t₀ = 0` and `t_N = T`. -/
  nodes : Fin (N + 1) → ℝ
  node_zero : nodes 0 = 0
  node_last : nodes (Fin.last N) = T
  strictMono : StrictMono nodes

/-- Length `k_i = t_{i+1} - t_i` of the `i`-th time interval `I_i = (t_i, t_{i+1}]`. -/
def TimeGrid.step {N : ℕ} {T : ℝ} (G : TimeGrid N T) (i : Fin N) : ℝ :=
  G.nodes i.succ - G.nodes i.castSucc

theorem TimeGrid.step_def {N : ℕ} {T : ℝ} (G : TimeGrid N T) (i : Fin N) :
    G.step i = G.nodes i.succ - G.nodes i.castSucc := by rfl

theorem TimeGrid.step_pos {N : ℕ} {T : ℝ} (G : TimeGrid N T) (i : Fin N) :
    0 < G.step i :=
  sub_pos.mpr (G.strictMono i.castSucc_lt_succ)

theorem TimeGrid.step_nonneg {N : ℕ} {T : ℝ} (G : TimeGrid N T) (i : Fin N) :
    0 ≤ G.step i :=
  (G.step_pos i).le

theorem TimeGrid.node_le_succ {N : ℕ} {T : ℝ} (G : TimeGrid N T) (i : Fin N) :
    G.nodes i.castSucc ≤ G.nodes i.succ :=
  (G.strictMono i.castSucc_lt_succ).le

theorem TimeGrid.sum_steps {N : ℕ} {T : ℝ} (G : TimeGrid N T) :
    ∑ i : Fin N, G.step i = T := by
  have h := Fin.sum_univ_castSucc_sub_succ G.nodes
  have hneg : ∑ i : Fin N, G.step i = -(∑ i : Fin N, (G.nodes i.castSucc - G.nodes i.succ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TimeGrid.step_def, neg_sub]
  rw [hneg, h, G.node_zero, G.node_last]
  ring

theorem TimeGrid.T_nonneg {N : ℕ} {T : ℝ} (G : TimeGrid N T) : 0 ≤ T := by
  rw [← G.sum_steps]
  exact Finset.sum_nonneg fun i _ => G.step_nonneg i

theorem TimeGrid.T_pos {N : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N) : 0 < T := by
  have hlt : (0 : Fin (N + 1)) < Fin.last N := by
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]
    exact hN
  have := G.strictMono hlt
  rwa [G.node_zero, G.node_last] at this

theorem TimeGrid.node_nonneg {N : ℕ} {T : ℝ} (G : TimeGrid N T) (j : Fin (N + 1)) :
    0 ≤ G.nodes j := by
  calc (0 : ℝ) = G.nodes 0 := G.node_zero.symm
    _ ≤ G.nodes j := G.strictMono.monotone (Fin.zero_le j)

theorem TimeGrid.node_le_T {N : ℕ} {T : ℝ} (G : TimeGrid N T) (j : Fin (N + 1)) :
    G.nodes j ≤ T := by
  calc G.nodes j ≤ G.nodes (Fin.last N) := G.strictMono.monotone (Fin.le_last j)
    _ = T := G.node_last

/-- Maximum time step `k = max_i k_i` (`0` when `N = 0`). -/
noncomputable def TimeGrid.maxStep {N : ℕ} {T : ℝ} (G : TimeGrid N T) : ℝ :=
  if h : 0 < N then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) G.step
  else 0

theorem TimeGrid.step_le_maxStep {N : ℕ} {T : ℝ} (G : TimeGrid N T) (i : Fin N) :
    G.step i ≤ G.maxStep := by
  have hN : 0 < N := Fin.pos i
  simp only [TimeGrid.maxStep, hN, ↓reduceDIte]
  exact Finset.le_sup' G.step (Finset.mem_univ i)

/-- Sum of interval integrals across a `TimeGrid` equals the global integral over `0..T`. -/
theorem TimeGrid.sum_intervalIntegral {N : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (G : TimeGrid N T) {f : ℝ → E}
    (hf : ∀ i : Fin N, IntervalIntegrable f volume (G.nodes i.castSucc) (G.nodes i.succ)) :
    ∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, f t = ∫ t in (0 : ℝ)..T, f t := by
  let a : ℕ → ℝ := fun k => if h : k ≤ N then G.nodes ⟨k, Nat.lt_succ_of_le h⟩ else T
  have ha_eq : ∀ (k : ℕ) (hk : k ≤ N), a k = G.nodes ⟨k, Nat.lt_succ_of_le hk⟩ := fun k hk => by
    simp only [a, hk, ↓reduceDIte]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N) (f := f)
    (μ := volume) fun k hk => by
      rw [ha_eq k (Nat.le_of_lt hk), ha_eq (k + 1) hk]
      exact hf ⟨k, hk⟩
  rw [ha_eq 0 (Nat.zero_le N), ha_eq N le_rfl] at hsum
  have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 := rfl
  have hN' : (⟨N, Nat.lt_succ_of_le le_rfl⟩ : Fin (N + 1)) = Fin.last N := rfl
  rw [h0, hN', G.node_zero, G.node_last] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha_eq i.val (Nat.le_of_lt i.isLt), ha_eq (i.val + 1) i.isLt]
  rfl

/-- 1D Sobolev regularity `x ∈ H¹(a, b; ℝʳ)` with weak derivative `x' ∈ L²(a, b; ℝʳ)`:
`x'` is square-integrable on `(a, b]` and `x(t) = x(a) + ∫_a^t x'(s) ds` for all `t ∈ [a, b]`. -/
def IsH1On {r : ℕ} (a b : ℝ) (x x' : ℝ → StateVec r) : Prop :=
  MemLp x' 2 (volume.restrict (Set.Ioc a b)) ∧
    ∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, x' s

theorem isH1On_def {r : ℕ} (a b : ℝ) (x x' : ℝ → StateVec r) :
    IsH1On a b x x' = (MemLp x' 2 (volume.restrict (Set.Ioc a b)) ∧
      ∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, x' s) := by rfl

theorem IsH1On.intervalIntegrable_deriv {r : ℕ} {a b : ℝ} (hab : a ≤ b)
    {x x' : ℝ → StateVec r} (hx : IsH1On a b x x') :
    IntervalIntegrable x' volume a b := by
  have h1 : IntegrableOn x' (Set.Ioc a b) volume := hx.1.integrable one_le_two
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr h1

theorem IsH1On.sub_eq_integral {r : ℕ} {a b : ℝ} (hab : a ≤ b)
    {x x' : ℝ → StateVec r} (hx : IsH1On a b x x') {s t : ℝ}
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    x t - x s = ∫ τ in s..t, x' τ := by
  have hint := hx.intervalIntegrable_deriv hab
  have h1 := hx.2 t ht
  have h2 := hx.2 s hs
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hs.1 hs.2)))
    (hint.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hs.1 hs.2)
      (Set.mem_uIcc_of_le ht.1 ht.2)))
  rw [h1, h2]
  abel_nf
  rw [← hadd]
  abel

theorem IsH1On.continuousOn {r : ℕ} {a b : ℝ} (hab : a ≤ b)
    {x x' : ℝ → StateVec r} (hx : IsH1On a b x x') :
    ContinuousOn x (Set.Icc a b) := by
  have hint := hx.intervalIntegrable_deriv hab
  have hcont : ContinuousOn (fun t => x a + ∫ s in a..t, x' s) (Set.Icc a b) := by
    refine continuousOn_const.add ?_
    have h := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
    simpa [Set.uIcc_of_le hab] using h
  exact hcont.congr fun t ht => hx.2 t ht

theorem IsH1On.memLp {r : ℕ} {a b : ℝ} (hab : a ≤ b)
    {x x' : ℝ → StateVec r} (hx : IsH1On a b x x') :
    MemLp x 2 (volume.restrict (Set.Ioc a b)) := by
  have hcont : ContinuousOn x (Set.Icc a b) := hx.continuousOn hab
  have hmeas : AEStronglyMeasurable x (volume.restrict (Set.Ioc a b)) :=
    (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound hmeas C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Set.Ioc_subset_Icc_self ht)

theorem IsH1On.const {r : ℕ} (a b : ℝ) (c : StateVec r) :
    IsH1On a b (fun _ => c) (fun _ => 0) :=
  ⟨memLp_const 0, fun _ _ => by simp⟩

theorem IsH1On.add {r : ℕ} {a b : ℝ} (hab : a ≤ b)
    {x x' y y' : ℝ → StateVec r} (hx : IsH1On a b x x') (hy : IsH1On a b y y') :
    IsH1On a b (fun t => x t + y t) (fun t => x' t + y' t) := by
  refine ⟨hx.1.add hy.1, fun t ht => ?_⟩
  dsimp only
  have hix := (hx.intervalIntegrable_deriv hab).mono_set
    (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ht.1 ht.2))
  have hiy := (hy.intervalIntegrable_deriv hab).mono_set
    (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ht.1 ht.2))
  rw [hx.2 t ht, hy.2 t ht, intervalIntegral.integral_add hix hiy]
  abel

theorem IsH1On.sub {r : ℕ} {a b : ℝ} (hab : a ≤ b)
    {x x' y y' : ℝ → StateVec r} (hx : IsH1On a b x x') (hy : IsH1On a b y y') :
    IsH1On a b (fun t => x t - y t) (fun t => x' t - y' t) := by
  refine ⟨hx.1.sub hy.1, fun t ht => ?_⟩
  dsimp only
  have hix := (hx.intervalIntegrable_deriv hab).mono_set
    (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ht.1 ht.2))
  have hiy := (hy.intervalIntegrable_deriv hab).mono_set
    (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ht.1 ht.2))
  rw [hx.2 t ht, hy.2 t ht, intervalIntegral.integral_sub hix hiy]
  abel

theorem IsH1On.smul {r : ℕ} {a b : ℝ} (c : ℝ)
    {x x' : ℝ → StateVec r} (hx : IsH1On a b x x') :
    IsH1On a b (fun t => c • x t) (fun t => c • x' t) := by
  refine ⟨hx.1.const_smul c, fun t ht => ?_⟩
  dsimp only
  rw [hx.2 t ht, intervalIntegral.integral_smul, smul_add]

theorem IsH1On.mono {r : ℕ} {a b c d : ℝ} (hab : a ≤ b) (hca : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    {x x' : ℝ → StateVec r} (hx : IsH1On a b x x') :
    IsH1On c d x x' := by
  refine ⟨hx.1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc hca hdb) le_rfl),
    fun t ht => ?_⟩
  have hsub := hx.sub_eq_integral hab ⟨hca, hcd.trans hdb⟩ ⟨hca.trans ht.1, ht.2.trans hdb⟩
  exact eq_add_of_sub_eq' hsub

/-- **Integration by parts for `H¹` functions via Fubini's theorem**:
for `x, z ∈ H¹(a, b; ℝʳ)` and any `M : Matrix (Fin r) (Fin r) ℝ`,
`∫_a^b ⟨M x'(t), z(t)⟩ dt + ∫_a^b ⟨M x(t), z'(t)⟩ dt = ⟨M x(b), z(b)⟩ - ⟨M x(a), z(a)⟩`. -/
theorem IsH1On.integral_inner_add_integral_inner {r : ℕ} {a b : ℝ} (hab : a ≤ b)
    (M : Matrix (Fin r) (Fin r) ℝ)
    {x x' z z' : ℝ → StateVec r} (hx : IsH1On a b x x') (hz : IsH1On a b z z') :
    (∫ t in a..b, ⟪matApply M (x' t), z t⟫_ℝ) + (∫ t in a..b, ⟪matApply M (x t), z' t⟫_ℝ) =
      ⟪matApply M (x b), z b⟫_ℝ - ⟪matApply M (x a), z a⟫_ℝ := by
  let μ := volume.restrict (Set.Ioc a b)
  let L : StateVec r →L[ℝ] StateVec r := M.toEuclideanLin.toContinuousLinearMap
  have hL : ∀ v, L v = matApply M v := fun _ => rfl
  have hx'_int : Integrable x' μ := hx.1.integrable one_le_two
  have hz'_int : Integrable z' μ := hz.1.integrable one_le_two
  have hMx'_int : Integrable (fun t => L (x' t)) μ := L.integrable_comp hx'_int
  let K : ℝ → ℝ → ℝ := fun t s => if s ≤ t then ⟪L (x' t), z' s⟫_ℝ else 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ⟪L (x' p.1), z' p.2⟫_ℝ) (μ.prod μ) :=
      (hMx'_int.aestronglyMeasurable.comp_fst).inner (hz'_int.aestronglyMeasurable.comp_snd)
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    exact (h1.indicator hset).congr (Filter.Eventually.of_forall fun p => by
      simp [K, Function.uncurry, Set.indicator])
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    have hdom : Integrable (fun p : ℝ × ℝ => ‖L (x' p.1)‖ * ‖z' p.2‖) (μ.prod μ) :=
      hMx'_int.norm.mul_prod hz'_int.norm
    refine hdom.mono' hK_meas (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [K, Function.uncurry]
    split_ifs
    · exact abs_real_inner_le_norm _ _
    · simp [mul_nonneg]
  have hfub := MeasureTheory.integral_integral_swap hK_int
  have hlhs : ∫ t, ∫ s, K t s ∂μ ∂μ =
      ∫ t in a..b, ⟪matApply M (x' t), z t - z a⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hts : ∫ s, K t s ∂μ = ∫ s in a..t, ⟪L (x' t), z' s⟫_ℝ := by
      rw [intervalIntegral.integral_of_le ht.1.le]
      have h1 : ∫ s in Set.Ioc a b, (if s ≤ t then ⟪L (x' t), z' s⟫_ℝ else 0) =
          ∫ s in Set.Ioc a b, Set.indicator (Set.Iic t) (fun s => ⟪L (x' t), z' s⟫_ℝ) s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
        simp [Set.indicator, Set.mem_Iic]
      rw [h1, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right ht.2]
    rw [hts]
    have hiz : IntervalIntegrable z' volume a t :=
      (hz.intervalIntegrable_deriv hab).mono_set
        (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ht.1.le ht.2))
    have hpull : ∫ s in a..t, ⟪L (x' t), z' s⟫_ℝ = ⟪L (x' t), ∫ s in a..t, z' s⟫_ℝ :=
      (innerSL ℝ (L (x' t))).intervalIntegral_comp_comm hiz
    rw [hpull, hz.2 t (Set.Ioc_subset_Icc_self ht), add_sub_cancel_left, hL]
  have hrhs : ∫ s, ∫ t, K t s ∂μ ∂μ =
      ∫ s in a..b, ⟪matApply M (x b - x s), z' s⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hst : ∫ t, K t s ∂μ = ∫ t in s..b, ⟪L (x' t), z' s⟫_ℝ := by
      rw [intervalIntegral.integral_of_le hs.2]
      have h1 : ∫ t in Set.Ioc a b, (if s ≤ t then ⟪L (x' t), z' s⟫_ℝ else 0) =
          ∫ t in Set.Ioc a b, Set.indicator (Set.Ici s) (fun t => ⟪L (x' t), z' s⟫_ℝ) t := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        simp [Set.indicator, Set.mem_Ici]
      rw [h1, setIntegral_indicator measurableSet_Ici]
      have hset : Set.Ioc a b ∩ Set.Ici s = Set.Icc s b := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        constructor
        · rintro ⟨⟨_, htb⟩, hst⟩; exact ⟨hst, htb⟩
        · rintro ⟨hst, htb⟩; exact ⟨⟨lt_of_lt_of_le hs.1 hst, htb⟩, hst⟩
      rw [hset, integral_Icc_eq_integral_Ioc]
    rw [hst]
    have hix : IntervalIntegrable x' volume s b :=
      (hx.intervalIntegrable_deriv hab).mono_set
        (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hs.1.le hs.2) Set.right_mem_uIcc)
    let φ : StateVec r →L[ℝ] ℝ := (innerSL ℝ (z' s)).comp L
    have hpull : ∫ t in s..b, ⟪L (x' t), z' s⟫_ℝ = ⟪L (∫ t in s..b, x' t), z' s⟫_ℝ := by
      have := φ.intervalIntegral_comp_comm hix
      simpa only [φ, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_comm] using this
    rw [hpull, ← hx.sub_eq_integral hab (Set.Ioc_subset_Icc_self hs) ⟨hab, le_rfl⟩, hL]
  have hswap : ∫ t in a..b, ⟪matApply M (x' t), z t - z a⟫_ℝ =
      ∫ s in a..b, ⟪matApply M (x b - x s), z' s⟫_ℝ := by
    rw [← hlhs, ← hrhs, hfub]
  have hint_inner_of_memLp : ∀ {f g : ℝ → StateVec r},
      MemLp f 2 μ → MemLp g 2 μ → Integrable (fun t => ⟪f t, g t⟫_ℝ) μ := by
    intro f g hf hg
    have hprod : Integrable (fun t => ‖f t‖ * ‖g t‖) μ := hf.norm.integrable_mul hg.norm
    exact hprod.mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => abs_real_inner_le_norm (f t) (g t))
  have hint_x'z : IntervalIntegrable (fun t => ⟪matApply M (x' t), z t⟫_ℝ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint_inner_of_memLp (L.comp_memLp' hx.1) (hz.memLp hab)
  have hint_x'za : IntervalIntegrable (fun t => ⟪matApply M (x' t), z a⟫_ℝ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (((innerSL ℝ (z a)).comp L).integrable_comp hx'_int).congr
      (Filter.Eventually.of_forall fun t => by simp [real_inner_comm, hL])
  have hint_xbz' : IntervalIntegrable (fun s => ⟪matApply M (x b), z' s⟫_ℝ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (innerSL ℝ (matApply M (x b))).integrable_comp hz'_int
  have hint_xz' : IntervalIntegrable (fun s => ⟪matApply M (x s), z' s⟫_ℝ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint_inner_of_memLp (L.comp_memLp' (hx.memLp hab)) hz.1
  have hL_split : ∫ t in a..b, ⟪matApply M (x' t), z t - z a⟫_ℝ =
      (∫ t in a..b, ⟪matApply M (x' t), z t⟫_ℝ) - ⟪matApply M (x b - x a), z a⟫_ℝ := by
    simp_rw [inner_sub_right]
    rw [intervalIntegral.integral_sub hint_x'z hint_x'za]
    congr 1
    let φ : StateVec r →L[ℝ] ℝ := (innerSL ℝ (z a)).comp L
    have h1 := φ.intervalIntegral_comp_comm (hx.intervalIntegrable_deriv hab)
    have h2 : ∫ t in a..b, x' t = x b - x a :=
      (hx.sub_eq_integral hab ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩).symm
    rw [h2] at h1
    simpa only [φ, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm, hL] using h1
  have hR_split : ∫ s in a..b, ⟪matApply M (x b - x s), z' s⟫_ℝ =
      ⟪matApply M (x b), z b - z a⟫_ℝ - ∫ s in a..b, ⟪matApply M (x s), z' s⟫_ℝ := by
    simp_rw [matApply_sub, inner_sub_left]
    rw [intervalIntegral.integral_sub hint_xbz' hint_xz']
    congr 1
    have h1 := (innerSL ℝ (matApply M (x b))).intervalIntegral_comp_comm
      (hz.intervalIntegrable_deriv hab)
    have h2 : ∫ s in a..b, z' s = z b - z a :=
      (hz.sub_eq_integral hab ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩).symm
    rw [h2] at h1
    exact h1
  rw [hL_split, hR_split] at hswap
  simp only [matApply_sub, inner_sub_left, inner_sub_right] at hswap
  linarith

/-- Broken `H¹` space `Z = { z ∈ L²(0,T; ℝʳ) | z|_{I_i} ∈ H¹(I_i; ℝʳ) }` (Eq. (20),
`eq:broken-space`) represented by its subinterval pieces `piece i` and derivatives
`deriv i` on `[t_i, t_{i+1}]`. -/
structure BrokenH1 {N : ℕ} {T : ℝ} (G : TimeGrid N T) (r : ℕ) where
  /-- Subinterval trajectories `z|_{I_i} : ℝ → StateVec r` for `i : Fin N`. -/
  piece : Fin N → ℝ → StateVec r
  /-- Subinterval weak derivatives `(z|_{I_i})' : ℝ → StateVec r` for `i : Fin N`. -/
  deriv : Fin N → ℝ → StateVec r
  h1 : ∀ i : Fin N, IsH1On (G.nodes i.castSucc) (G.nodes i.succ) (piece i) (deriv i)

/-- Right limit `z(t_i⁺)` on interval `i : Fin N`. -/
def BrokenH1.rightLim {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (z : BrokenH1 G r) (i : Fin N) : StateVec r :=
  z.piece i (G.nodes i.castSucc)

theorem BrokenH1.rightLim_def {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (z : BrokenH1 G r) (i : Fin N) :
    z.rightLim i = z.piece i (G.nodes i.castSucc) := by rfl

/-- Left limit `z(t_{i+1}⁻)` on interval `i : Fin N`. -/
def BrokenH1.leftLim {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (z : BrokenH1 G r) (i : Fin N) : StateVec r :=
  z.piece i (G.nodes i.succ)

theorem BrokenH1.leftLim_def {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (z : BrokenH1 G r) (i : Fin N) :
    z.leftLim i = z.piece i (G.nodes i.succ) := by rfl

/-- Jump `[z]_{i+1} = z(t_{i+1}⁺) - z(t_{i+1}⁻)` at interior node `t_{i+1}` (`0 ≤ i < N - 1`,
Eq. (21), `eq:jumps`). -/
def BrokenH1.jump {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (z : BrokenH1 G r) (i : ℕ) (hi : i + 1 < N) : StateVec r :=
  z.rightLim ⟨i + 1, hi⟩ - z.leftLim ⟨i, Nat.lt_of_succ_lt hi⟩

theorem BrokenH1.jump_def {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (z : BrokenH1 G r) (i : ℕ) (hi : i + 1 < N) :
    z.jump i hi = z.rightLim ⟨i + 1, hi⟩ - z.leftLim ⟨i, Nat.lt_of_succ_lt hi⟩ := by rfl

/-- Embed a globally `H¹(0, T; ℝʳ)` function into the broken space `BrokenH1 G r`. -/
def BrokenH1.ofH1 {N : ℕ} {T : ℝ} (G : TimeGrid N T) {r : ℕ}
    {x x' : ℝ → StateVec r} (hx : IsH1On 0 T x x') : BrokenH1 G r where
  piece := fun _ => x
  deriv := fun _ => x'
  h1 := fun i => hx.mono G.T_nonneg (G.node_nonneg i.castSucc) (G.node_le_succ i)
    (G.node_le_T i.succ)

@[simp]
theorem BrokenH1.ofH1_piece {N : ℕ} {T : ℝ} (G : TimeGrid N T) {r : ℕ}
    {x x' : ℝ → StateVec r} (hx : IsH1On 0 T x x') (i : Fin N) (t : ℝ) :
    (BrokenH1.ofH1 G hx).piece i t = x t := by rfl

@[simp]
theorem BrokenH1.ofH1_deriv {N : ℕ} {T : ℝ} (G : TimeGrid N T) {r : ℕ}
    {x x' : ℝ → StateVec r} (hx : IsH1On 0 T x x') (i : Fin N) (t : ℝ) :
    (BrokenH1.ofH1 G hx).deriv i t = x' t := by rfl

@[simp]
theorem BrokenH1.ofH1_rightLim {N : ℕ} {T : ℝ} (G : TimeGrid N T) {r : ℕ}
    {x x' : ℝ → StateVec r} (hx : IsH1On 0 T x x') (i : Fin N) :
    (BrokenH1.ofH1 G hx).rightLim i = x (G.nodes i.castSucc) := by rfl

@[simp]
theorem BrokenH1.ofH1_leftLim {N : ℕ} {T : ℝ} (G : TimeGrid N T) {r : ℕ}
    {x x' : ℝ → StateVec r} (hx : IsH1On 0 T x x') (i : Fin N) :
    (BrokenH1.ofH1 G hx).leftLim i = x (G.nodes i.succ) := by rfl

/-- Embed a piecewise constant discrete vector `v : Fin N → StateVec r` (space `X_k`, Eq. (24))
into `BrokenH1 G r`. -/
def BrokenH1.ofDiscrete {N : ℕ} {T : ℝ} (G : TimeGrid N T) {r : ℕ}
    (v : Fin N → StateVec r) : BrokenH1 G r where
  piece := fun i _ => v i
  deriv := fun _ _ => 0
  h1 := fun i => IsH1On.const _ _ (v i)

@[simp]
theorem BrokenH1.ofDiscrete_piece {N : ℕ} {T : ℝ} (G : TimeGrid N T) {r : ℕ}
    (v : Fin N → StateVec r) (i : Fin N) (t : ℝ) :
    (BrokenH1.ofDiscrete G v).piece i t = v i := by rfl

@[simp]
theorem BrokenH1.ofDiscrete_deriv {N : ℕ} {T : ℝ} (G : TimeGrid N T) {r : ℕ}
    (v : Fin N → StateVec r) (i : Fin N) (t : ℝ) :
    (BrokenH1.ofDiscrete G v).deriv i t = 0 := by rfl

@[simp]
theorem BrokenH1.ofDiscrete_rightLim {N : ℕ} {T : ℝ} (G : TimeGrid N T) {r : ℕ}
    (v : Fin N → StateVec r) (i : Fin N) :
    (BrokenH1.ofDiscrete G v).rightLim i = v i := by rfl

@[simp]
theorem BrokenH1.ofDiscrete_leftLim {N : ℕ} {T : ℝ} (G : TimeGrid N T) {r : ℕ}
    (v : Fin N → StateVec r) (i : Fin N) :
    (BrokenH1.ofDiscrete G v).leftLim i = v i := by rfl

/-- Pointwise sum of two elements in the broken space `BrokenH1 G r`. -/
def BrokenH1.add {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (v w : BrokenH1 G r) : BrokenH1 G r where
  piece := fun i t => v.piece i t + w.piece i t
  deriv := fun i t => v.deriv i t + w.deriv i t
  h1 := fun i => (v.h1 i).add (G.node_le_succ i) (w.h1 i)

/-- Pointwise difference of two elements in the broken space `BrokenH1 G r`. -/
def BrokenH1.sub {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (v w : BrokenH1 G r) : BrokenH1 G r where
  piece := fun i t => v.piece i t - w.piece i t
  deriv := fun i t => v.deriv i t - w.deriv i t
  h1 := fun i => (v.h1 i).sub (G.node_le_succ i) (w.h1 i)

/-- Scalar multiple of an element in the broken space `BrokenH1 G r`. -/
def BrokenH1.smul {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (c : ℝ) (v : BrokenH1 G r) : BrokenH1 G r where
  piece := fun i t => c • v.piece i t
  deriv := fun i t => c • v.deriv i t
  h1 := fun i => (v.h1 i).smul c

@[simp] theorem BrokenH1.add_piece {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (v w : BrokenH1 G r) (i : Fin N) (t : ℝ) :
    (v.add w).piece i t = v.piece i t + w.piece i t := by rfl
@[simp] theorem BrokenH1.add_deriv {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (v w : BrokenH1 G r) (i : Fin N) (t : ℝ) :
    (v.add w).deriv i t = v.deriv i t + w.deriv i t := by rfl
@[simp] theorem BrokenH1.add_rightLim {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (v w : BrokenH1 G r) (i : Fin N) :
    (v.add w).rightLim i = v.rightLim i + w.rightLim i := by rfl
@[simp] theorem BrokenH1.add_leftLim {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (v w : BrokenH1 G r) (i : Fin N) :
    (v.add w).leftLim i = v.leftLim i + w.leftLim i := by rfl
@[simp] theorem BrokenH1.sub_piece {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (v w : BrokenH1 G r) (i : Fin N) (t : ℝ) :
    (v.sub w).piece i t = v.piece i t - w.piece i t := by rfl
@[simp] theorem BrokenH1.sub_deriv {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (v w : BrokenH1 G r) (i : Fin N) (t : ℝ) :
    (v.sub w).deriv i t = v.deriv i t - w.deriv i t := by rfl
@[simp] theorem BrokenH1.sub_rightLim {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (v w : BrokenH1 G r) (i : Fin N) :
    (v.sub w).rightLim i = v.rightLim i - w.rightLim i := by rfl
@[simp] theorem BrokenH1.sub_leftLim {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (v w : BrokenH1 G r) (i : Fin N) :
    (v.sub w).leftLim i = v.leftLim i - w.leftLim i := by rfl
@[simp] theorem BrokenH1.smul_piece {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (c : ℝ) (v : BrokenH1 G r) (i : Fin N) (t : ℝ) :
    (v.smul c).piece i t = c • v.piece i t := by rfl
@[simp] theorem BrokenH1.smul_deriv {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (c : ℝ) (v : BrokenH1 G r) (i : Fin N) (t : ℝ) :
    (v.smul c).deriv i t = c • v.deriv i t := by rfl
@[simp] theorem BrokenH1.smul_rightLim {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (c : ℝ) (v : BrokenH1 G r) (i : Fin N) :
    (v.smul c).rightLim i = c • v.rightLim i := by rfl
@[simp] theorem BrokenH1.smul_leftLim {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (c : ℝ) (v : BrokenH1 G r) (i : Fin N) :
    (v.smul c).leftLim i = c • v.leftLim i := by rfl

/-- Pointwise evaluation of a `BrokenH1 G r` function on `(0, T]`, taking `piece i` on
`(t_i, t_{i+1}]` and `0` outside `(0, T]`. -/
noncomputable def BrokenH1.eval {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (z : BrokenH1 G r) (t : ℝ) : StateVec r :=
  if h : ∃ i : Fin N, G.nodes i.castSucc < t ∧ t ≤ G.nodes i.succ then
    z.piece h.choose t
  else 0

theorem BrokenH1.eval_eq_piece {N : ℕ} {T : ℝ} {G : TimeGrid N T} {r : ℕ}
    (z : BrokenH1 G r) (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ)) :
    z.eval t = z.piece i t := by
  have hex : ∃ j : Fin N, G.nodes j.castSucc < t ∧ t ≤ G.nodes j.succ := ⟨i, ht.1, ht.2⟩
  simp only [BrokenH1.eval, hex, ↓reduceDIte]
  have huniq : hex.choose = i := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : hex.choose.succ ≤ i.castSucc := by
        change (hex.choose : ℕ) + 1 ≤ (i : ℕ)
        exact Nat.succ_le_of_lt hlt
      have h2 := G.strictMono.monotone h1
      linarith [hex.choose_spec.2, ht.1]
    · have h1 : i.succ ≤ hex.choose.castSucc := by
        change (i : ℕ) + 1 ≤ (hex.choose : ℕ)
        exact Nat.succ_le_of_lt hgt
      have h2 := G.strictMono.monotone h1
      linarith [hex.choose_spec.1, ht.2]
  rw [huniq]

/-- Discrete piecewise constant space `X_k` (Eq. (24), `eq:discrete-space`), identified with
vectors `Fin N → StateVec r` of interval values `v_k^i` on `I_i = (t_i, t_{i+1}]`. -/
abbrev DiscreteSpace (N r : ℕ) := Fin N → StateVec r

/-- Evaluate a discrete piecewise-constant function `v_k ∈ X_k` at `t ∈ ℝ`. -/
noncomputable def discreteEval {N r : ℕ} {T : ℝ} (G : TimeGrid N T)
    (v : DiscreteSpace N r) (t : ℝ) : StateVec r :=
  (BrokenH1.ofDiscrete G v).eval t

theorem discreteEval_eq {N r : ℕ} {T : ℝ} (G : TimeGrid N T) (v : DiscreteSpace N r)
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ)) :
    discreteEval G v t = v i :=
  (BrokenH1.ofDiscrete G v).eval_eq_piece i ht

end

end Papers.arxiv_2605_14082
