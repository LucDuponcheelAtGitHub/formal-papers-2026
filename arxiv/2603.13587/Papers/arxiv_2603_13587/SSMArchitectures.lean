module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.Examples
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Structured and Selective State-Space Models: S4 and S6 (Section 2.3)

Formalization of the S4 and S6 state-space model architectures from Section 2.3
(`main.tex:370-465`):

1. **Structured SSM S4 (`main.tex:370-400`, Eq. (2.7), Eq. (2.8))**:
   `s4BlockDiagA`, `s4BlockB`, channel decomposition `s4ChannelEquiv`, `s4_ode_iff_channel_ode`,
   `s4_channel_independence`, and ZOH discretization `s4ZOH_exact_solution`.
2. **Selective SSM S6 (`main.tex:401-465`, Eq. (2.9), Eq. (2.10))**:
   `softplus` derivative bounds, discrete selective gates, `norm_s6RecStep_sub_s6EulerStep_le`,
   continuous S6 coefficients `s6BlockA`, `s6VectB`, `s6_channel_drift_eq`, and `s6_regularity`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`, Section 2.3):
S4 (Eq. (2.7)–(2.8), `main.tex:370-400`) and S6 (Eq. (2.9)–(2.10), `main.tex:401-465`).

## Formalization Notes

In `main.tex:464`, the joint operator-norm continuity of `\partial_\omega B` claimed for S6
matches `IsCurrentValRegular` (strong continuity `(t, ω, u, h) ↦ ∂_ω B[h]` and fixed-`t`
operator-norm continuity), rather than operator-norm continuity in `t`.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

private def splitFinAddLE (a b : ℕ) : (Fin (a + b) → ℝ) ≃ₗ[ℝ] (Fin a → ℝ) × (Fin b → ℝ) where
  toFun f := (fun i ↦ f (Fin.castAdd b i), fun j ↦ f (Fin.natAdd a j))
  invFun p k := Fin.addCases p.1 p.2 k
  left_inv f := by ext k; induction k using Fin.addCases <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private def matrixFinProdLE (p q : ℕ) : (Fin (p * q) → ℝ) ≃ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ where
  toFun f := Matrix.of fun i j ↦ f (finProdFinEquiv (i, j))
  invFun M k := M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv f := by ext k; exact congrArg f (finProdFinEquiv.apply_symm_apply k)
  right_inv M := by ext i j; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma isBoundedBilinearMap_matVec (p q : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun pair : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin q) ↦ matVec pair.1 pair.2) :=
  { add_left := matVec_add_left, smul_left := matVec_smul_left,
    add_right := matVec_add_right, smul_right := fun c M x ↦ matVec_smul_right M c x,
    bound := ⟨1, zero_lt_one, fun M x ↦ by simpa using norm_matVec_le M x⟩ }

/-! ### 3. Structured State-Space Model S4 (`main.tex:370-400`) -/

section S4Model

/-- Canonical reindexing `Fin d × Fin N ≃ Fin (N * d)` packing `d` channels of state
dimension `N` into `ℝ^{N d}`. -/
def s4IndexEquiv (N d : ℕ) : Fin d × Fin N ≃ Fin (N * d) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm d N))

theorem s4IndexEquiv_symm_self (N d : ℕ) (i : Fin d) (k : Fin N) :
    (s4IndexEquiv N d).symm (s4IndexEquiv N d (i, k)) = (i, k) :=
  (s4IndexEquiv N d).symm_apply_apply (i, k)

/-- Block-diagonal state transition matrix `diag(A_1, ..., A_d) ∈ ℝ^{Nd × Nd}` (`main.tex:372`). -/
def s4BlockDiagA {N d : ℕ} (A_blocks : Fin d → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N * d)) (Fin (N * d)) ℝ :=
  Matrix.of fun r c ↦
    let p := (s4IndexEquiv N d).symm r; let q := (s4IndexEquiv N d).symm c
    if p.1 = q.1 then A_blocks p.1 p.2 q.2 else 0

/-- Column vector in `ℝ^N` corresponding to `B̃ ∈ ℝ^{N × 1}`. -/
noncomputable def s4ColVec {N : ℕ} (B_tilde : Matrix (Fin N) (Fin 1) ℝ) :
    EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun k ↦ B_tilde k 0

@[simp] theorem s4ColVec_apply {N : ℕ} (B_tilde : Matrix (Fin N) (Fin 1) ℝ) (k : Fin N) :
    (s4ColVec B_tilde).ofLp k = B_tilde k 0 := by rfl

/-- Block-diagonal input matrix `diag(B̃, ..., B̃) ∈ ℝ^{Nd × d}` (`main.tex:380-388`). -/
def s4BlockB {N d : ℕ} (B_tilde : Matrix (Fin N) (Fin 1) ℝ) :
    Matrix (Fin (N * d)) (Fin d) ℝ :=
  Matrix.of fun r j ↦
    let p := (s4IndexEquiv N d).symm r; if p.1 = j then B_tilde p.2 0 else 0

/-- Continuous linear projection extracting the `i`-th channel state `x_i ∈ ℝ^N` from
`x ∈ ℝ^{Nd}`. -/
noncomputable def s4Channel {N d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin (N * d)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (s4IndexEquiv N d (i, k))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      calc ∑ k : Fin N, x.ofLp (s4IndexEquiv N d (i, k)) ^ 2
          ≤ ∑ p : Fin d × Fin N, x.ofLp (s4IndexEquiv N d p) ^ 2 := by
            simpa [Fintype.sum_prod_type] using Finset.single_le_sum
              (f := fun j : Fin d ↦ ∑ k : Fin N, x.ofLp (s4IndexEquiv N d (j, k)) ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ = ∑ r : Fin (N * d), x.ofLp r ^ 2 := Fintype.sum_equiv (s4IndexEquiv N d) _ _ fun _ ↦ rfl)

@[simp] theorem s4Channel_apply {N d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin (N * d)))
    (k : Fin N) : (s4Channel i x).ofLp k = x.ofLp (s4IndexEquiv N d (i, k)) := by rfl

/-- Linear isometric equivalence `EuclideanSpace ℝ (Fin (N * d)) ≃ₗᵢ[ℝ]
PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin N))`. -/
noncomputable def s4ChannelEquiv (N d : ℕ) :
    EuclideanSpace ℝ (Fin (N * d)) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin N)) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((Equiv.sigmaEquivProd (Fin d) (Fin N)).trans (s4IndexEquiv N d))).symm).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin d) (_ : Fin N) ↦ ℝ))

@[simp] theorem s4ChannelEquiv_apply {N d : ℕ} (x : EuclideanSpace ℝ (Fin (N * d))) (i : Fin d) :
    (s4ChannelEquiv N d x) i = s4Channel i x := by
  ext k; simp [s4ChannelEquiv, Equiv.piCongrLeft', Sigma.curry]

/-- Embedding of a single `N × N` matrix into the `i`-th diagonal block of `ℝ^{Nd × Nd}`. -/
noncomputable def s4SingleBlockA {N d : ℕ} (i : Fin d) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin (N * d)) (Fin (N * d)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.of fun r c ↦
        let p := (s4IndexEquiv N d).symm r; let q := (s4IndexEquiv N d).symm c
        if p.1 = i ∧ q.1 = i then M p.2 q.2 else 0
      map_add' := fun _ _ ↦ by
        ext r c; by_cases h : ((s4IndexEquiv N d).symm r).1 = i ∧
          ((s4IndexEquiv N d).symm c).1 = i <;> simp [h]
      map_smul' := fun _ _ ↦ by
        ext r c; by_cases h : ((s4IndexEquiv N d).symm r).1 = i ∧
          ((s4IndexEquiv N d).symm c).1 = i <;> simp [h] }

/-- Embedding of a single channel vector `v ∈ ℝ^N` into the `i`-th block of `ℝ^{Nd}`. -/
noncomputable def s4EmbedChannel {N d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N * d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun r ↦
        let p := (s4IndexEquiv N d).symm r; if p.1 = i then v.ofLp p.2 else 0
      map_add' := fun _ _ ↦ by ext r; by_cases h : ((s4IndexEquiv N d).symm r).1 = i <;> simp [h]
      map_smul' := fun _ _ ↦ by ext r; by_cases h : ((s4IndexEquiv N d).symm r).1 = i <;> simp [h] }

theorem s4BlockDiagA_eq_sum {N d : ℕ} (A_blocks : Fin d → Matrix (Fin N) (Fin N) ℝ) :
    s4BlockDiagA A_blocks = ∑ i : Fin d, s4SingleBlockA i (A_blocks i) := by
  ext r c; simp only [s4BlockDiagA, s4SingleBlockA, Matrix.of_apply, Matrix.sum_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  symm; rw [Finset.sum_eq_single ((s4IndexEquiv N d).symm r).1]
  · by_cases h : ((s4IndexEquiv N d).symm r).1 = ((s4IndexEquiv N d).symm c).1
    · simp [h]
    · simp [h, eq_comm]
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem s4Channel_s4EmbedChannel_same {N d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin N)) :
    s4Channel i (s4EmbedChannel i v) = v := by ext k; simp [s4EmbedChannel]

@[simp] theorem s4Channel_s4EmbedChannel_ne {N d : ℕ} {i j : Fin d} (hij : j ≠ i)
    (v : EuclideanSpace ℝ (Fin N)) :
    s4Channel j (s4EmbedChannel i v) = 0 := by ext k; simp [s4EmbedChannel, hij]

/-- Decomposition of any vector `x ∈ ℝ^{Nd}` into its channel embeddings. -/
theorem s4_sum_embed_channel {N d : ℕ} (x : EuclideanSpace ℝ (Fin (N * d))) :
    ∑ i : Fin d, s4EmbedChannel i (s4Channel i x) = x := by
  ext r; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single ((s4IndexEquiv N d).symm r).1]
  · simp [s4EmbedChannel, s4Channel_apply]
  · intro j _ hj; simp [s4EmbedChannel, hj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem s4Channel_blockDiagA {N d : ℕ} (A_blocks : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin (N * d))) (i : Fin d) :
    s4Channel i (matVec (s4BlockDiagA A_blocks) x) = matVec (A_blocks i) (s4Channel i x) := by
  ext k; rw [s4Channel_apply, matVec_apply, matVec_apply]; simp only [Matrix.mulVec, dotProduct]
  rw [← Fintype.sum_equiv (s4IndexEquiv N d)
    (fun p : Fin d × Fin N ↦ s4BlockDiagA A_blocks (s4IndexEquiv N d (i, k))
      (s4IndexEquiv N d p) * x.ofLp (s4IndexEquiv N d p))
    (fun r : Fin (N * d) ↦ s4BlockDiagA A_blocks (s4IndexEquiv N d (i, k)) r * x.ofLp r)
    (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [s4BlockDiagA]
  · intro j _ hj; refine Finset.sum_eq_zero fun l _ ↦ ?_; simp [s4BlockDiagA, hj.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

@[simp] theorem s4Channel_blockB {N d : ℕ} (B_tilde : Matrix (Fin N) (Fin 1) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    s4Channel i (matVec (s4BlockB B_tilde) ξ) =
      matVec B_tilde (EuclideanSpace.single 0 (ξ.ofLp i)) := by
  ext k; rw [s4Channel_apply, matVec_apply, matVec_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, PiLp.single_apply, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp [s4BlockB]
  · intro j _ hj; simp [s4BlockB, hj.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Diagonal channel matrices assemble into a diagonal `(N d) × (N d)` matrix. -/
theorem s4BlockDiagA_diagonal {N d : ℕ} (diagVals : Fin d → Fin N → ℝ) :
    s4BlockDiagA (fun i ↦ Matrix.diagonal (diagVals i)) =
      Matrix.diagonal (fun r ↦ diagVals ((s4IndexEquiv N d).symm r).1
        ((s4IndexEquiv N d).symm r).2) := by
  ext r c; by_cases hrc : r = c
  · subst hrc; simp [s4BlockDiagA]
  · have hpq : (s4IndexEquiv N d).symm r ≠ (s4IndexEquiv N d).symm c :=
      fun h ↦ hrc ((s4IndexEquiv N d).symm.injective h)
    simp only [s4BlockDiagA, Matrix.of_apply, Matrix.diagonal_apply, hrc, ↓reduceIte]
    by_cases h1 : ((s4IndexEquiv N d).symm r).1 = ((s4IndexEquiv N d).symm c).1
    · have h2 : ((s4IndexEquiv N d).symm r).2 ≠ ((s4IndexEquiv N d).symm c).2 :=
        fun h2 ↦ hpq (Prod.ext h1 h2)
      simp [h1, h2]
    · simp [h1]

/-- **S4 ODE Decoupling (Eq. (2.7))**: `x(t)` satisfies the full `Nd`-dimensional
S4 ODE at `t` iff each channel trajectory `x_i(t) = s4Channel i (x t)` satisfies
`\dot{x}_i = A_i x_i + \tilde{B} \omega_i(t)`. -/
theorem s4_ode_iff_channel_ode {N d : ℕ}
    (A_blocks : Fin d → Matrix (Fin N) (Fin N) ℝ) (B_tilde : Matrix (Fin N) (Fin 1) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (N * d))) (ω_t : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt x (matVec (s4BlockDiagA A_blocks) (x t) + matVec (s4BlockB B_tilde) ω_t) t ↔
      ∀ i : Fin d, HasDerivAt (fun s ↦ s4Channel i (x s))
        (matVec (A_blocks i) (s4Channel i (x t)) +
          matVec B_tilde (EuclideanSpace.single 0 (ω_t.ofLp i))) t := by
  constructor
  · intro hx i; have hi := (s4Channel i).hasFDerivAt.comp_hasDerivAt t hx
    change HasDerivAt (fun s ↦ s4Channel i (x s))
      (s4Channel i (matVec (s4BlockDiagA A_blocks) (x t) + matVec (s4BlockB B_tilde) ω_t)) t at hi
    rwa [map_add, s4Channel_blockDiagA, s4Channel_blockB] at hi
  · intro hch
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (s4EmbedChannel i).hasFDerivAt.comp_hasDerivAt t (hch i)
    have hfun : (fun y ↦ ∑ i : Fin d, ((s4EmbedChannel i) ∘ fun s ↦ s4Channel i (x s)) y) = x :=
      funext fun y ↦ s4_sum_embed_channel (x y)
    have hderiv : (∑ i : Fin d, s4EmbedChannel i (matVec (A_blocks i) (s4Channel i (x t)) +
        matVec B_tilde (EuclideanSpace.single 0 (ω_t.ofLp i)))) =
        matVec (s4BlockDiagA A_blocks) (x t) + matVec (s4BlockB B_tilde) ω_t := by
      rw [← s4_sum_embed_channel (matVec (s4BlockDiagA A_blocks) (x t) +
        matVec (s4BlockB B_tilde) ω_t)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; rw [map_add, s4Channel_blockDiagA, s4Channel_blockB]
    rwa [hfun, hderiv] at hsum

private lemma matVec_mul {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (N : Matrix (Fin q) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) : matVec (M * N) x = matVec M (matVec N x) := by
  ext i; rw [matVec_apply, matVec_apply, ← Matrix.mulVec_mulVec]
  congr 1; ext j; exact (matVec_apply N x j).symm

private lemma matVec_one {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    matVec (1 : Matrix (Fin p) (Fin p) ℝ) x = x := by ext i; simp [matVec_apply]

private lemma toEuclideanCLM_exp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A) := by
  let _ : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ))
    (AddMonoidHomClass.continuous_of_bound _ 1 fun M ↦ by
      rw [one_mul, Matrix.l2_opNorm_toEuclideanCLM]) A

private lemma hasDerivAt_matVecLI_exp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ matVecLI (NormedSpace.exp (r • A)))
      (matVecLI (NormedSpace.exp (s • A) * A)) s := by
  have heq : (fun r : ℝ ↦ matVecLI (NormedSpace.exp (r • A))) =
      fun r ↦ Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (NormedSpace.exp (r • A)) := by
    ext r x i; rw [matVecLI_apply, matVec_apply]; rfl
  have heq2 : matVecLI (NormedSpace.exp (s • A) * A) =
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (NormedSpace.exp (s • A) * A) := by
    ext x i; rw [matVecLI_apply, matVec_apply]; rfl
  rw [heq, heq2]; simp_rw [toEuclideanCLM_exp, map_smul, map_mul, toEuclideanCLM_exp]
  simpa [map_smul] using
    hasDerivAt_exp_smul_const (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A) s

/-- **S4 Channel Independence**: for `t ∈ [0, T]`, `x_i(t, ω)` depends only on `ω_i` and
`x_i(0)`. -/
theorem s4_channel_independence {N d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A_blocks : Fin d → Matrix (Fin N) (Fin N) ℝ) (B_tilde : Matrix (Fin N) (Fin 1) ℝ)
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin (N * d)))
    (ω₁ ω₂ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) (i : Fin d)
    (hx₁ : ∀ t ∈ Icc 0 T, HasDerivAt x₁
      (matVec (s4BlockDiagA A_blocks) (x₁ t) +
        matVec (s4BlockB B_tilde) (ω₁ (Set.projIcc 0 T hT t))) t)
    (hx₂ : ∀ t ∈ Icc 0 T, HasDerivAt x₂
      (matVec (s4BlockDiagA A_blocks) (x₂ t) +
        matVec (s4BlockB B_tilde) (ω₂ (Set.projIcc 0 T hT t))) t)
    (hω_eq : ∀ t ∈ Icc 0 T,
      (ω₁ (Set.projIcc 0 T hT t)).ofLp i = (ω₂ (Set.projIcc 0 T hT t)).ofLp i)
    (h0 : s4Channel i (x₁ 0) = s4Channel i (x₂ 0)) :
    ∀ t ∈ Icc 0 T, s4Channel i (x₁ t) = s4Channel i (x₂ t) := by
  intro t ht; let y := fun s ↦ s4Channel i (x₁ s) - s4Channel i (x₂ s)
  have hy_deriv : ∀ s ∈ Icc 0 T, HasDerivAt y (matVec (A_blocks i) (y s)) s := fun s hs ↦ by
    have hd := ((s4_ode_iff_channel_ode A_blocks B_tilde x₁ _ s).mp (hx₁ s hs) i).sub
      ((s4_ode_iff_channel_ode A_blocks B_tilde x₂ _ s).mp (hx₂ s hs) i)
    rwa [hω_eq s hs, add_sub_add_right_eq_sub, ← matVec_sub_right] at hd
  let E : ℝ → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun s ↦ matVecLI (NormedSpace.exp ((-s) • A_blocks i))
  have hE_deriv : ∀ s : ℝ, HasDerivAt E
      (matVecLI (-(NormedSpace.exp ((-s) • A_blocks i) * A_blocks i))) s := fun s ↦
    ((hasDerivAt_matVecLI_exp (A_blocks i) (-s)).scomp s (hasDerivAt_neg s)).congr_deriv
      (by rw [neg_one_smul, ← map_neg])
  let z := fun s ↦ E s (y s)
  have hz_deriv : ∀ s ∈ Icc 0 T, HasDerivAt z 0 s := fun s hs ↦ by
    convert (hE_deriv s).clm_apply (hy_deriv s hs) using 1
    simp only [E, matVecLI_apply, matVec_neg_left, matVec_mul, neg_add_cancel]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs ↦ (hz_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    (fun s hs ↦ hz_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  have hzt : z t = 0 := (sub_eq_zero.mp hint.symm).trans (by simp [z, E, y, h0])
  have hinv : NormedSpace.exp (t • A_blocks i) * NormedSpace.exp ((-t) • A_blocks i) = 1 := by
    have hc : Commute (t • A_blocks i) ((-t) • A_blocks i) :=
      (Commute.refl (A_blocks i)).smul_left t |>.smul_right (-t)
    rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hy_eq : y t = matVec (NormedSpace.exp (t • A_blocks i)) (z t) := by
    simp only [z, E, matVecLI_apply, ← matVec_mul, hinv, matVec_one]
  rw [hzt, matVec_zero_right] at hy_eq; exact sub_eq_zero.mp hy_eq

/-- Zero-order hold (ZOH) discrete state matrix `\bar{A}_i = \exp(\Delta_i A_i)`
(Eq. (2.8)). -/
noncomputable def s4ZOHMatA {N : ℕ} (Δ : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := NormedSpace.exp (Δ • A)

/-- Definitional formula for `s4ZOHMatA`. -/
theorem s4ZOHMatA_def {N : ℕ} (Δ : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    s4ZOHMatA Δ A = NormedSpace.exp (Δ • A) := by rfl

/-- Zero-order hold (ZOH) discrete input vector
`\bar{B}_i = (\int_0^{\Delta_i} \exp(s A_i)\,ds)\,\tilde{B}` (Eq. (2.8)). -/
noncomputable def s4ZOHVecB {N : ℕ} (Δ : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (B_tilde : Matrix (Fin N) (Fin 1) ℝ) : EuclideanSpace ℝ (Fin N) :=
  ∫ s in (0 : ℝ)..Δ, matVec (NormedSpace.exp (s • A)) (s4ColVec B_tilde)

/-- Single discrete S4 ZOH recurrence step
`x_{i, l} = \bar{A}_i x_{i, l-1} + \bar{B}_i \omega_{i, l}` (Eq. (2.8)). -/
noncomputable def s4ZOHStep {N : ℕ} (A_bar : Matrix (Fin N) (Fin N) ℝ)
    (B_bar x_prev : EuclideanSpace ℝ (Fin N)) (ω_val : ℝ) : EuclideanSpace ℝ (Fin N) :=
  matVec A_bar x_prev + ω_val • B_bar

/-- Multi-step S4 ZOH recurrence trajectory `l ↦ x_{i, l}` (Eq. (2.8)). -/
noncomputable def s4ZOHRun {N : ℕ} (A_bar : Matrix (Fin N) (Fin N) ℝ)
    (B_bar x_init : EuclideanSpace ℝ (Fin N)) (ω_seq : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => x_init
  | l + 1 => s4ZOHStep A_bar B_bar (s4ZOHRun A_bar B_bar x_init ω_seq l) (ω_seq l)

@[simp] theorem s4ZOHRun_zero {N : ℕ} (A_bar : Matrix (Fin N) (Fin N) ℝ)
    (B_bar x_init : EuclideanSpace ℝ (Fin N)) (ω_seq : ℕ → ℝ) :
    s4ZOHRun A_bar B_bar x_init ω_seq 0 = x_init := by rfl

@[simp] theorem s4ZOHRun_succ {N : ℕ} (A_bar : Matrix (Fin N) (Fin N) ℝ)
    (B_bar x_init : EuclideanSpace ℝ (Fin N)) (ω_seq : ℕ → ℝ) (l : ℕ) :
    s4ZOHRun A_bar B_bar x_init ω_seq (l + 1) =
      matVec A_bar (s4ZOHRun A_bar B_bar x_init ω_seq l) + ω_seq l • B_bar := by rfl

/-- Exact ZOH discretization identity: if `x(t)` solves `\dot{x} = A x + u_const \tilde{B}` on
`[0, Δ]` (`0 ≤ Δ`), then `x(Δ) = \bar{A} x(0) + u_const \bar{B}`. -/
theorem s4ZOH_exact_solution {N : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (A : Matrix (Fin N) (Fin N) ℝ) (B_tilde : Matrix (Fin N) (Fin 1) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (u_const : ℝ)
    (hx : ∀ t ∈ Icc 0 Δ, HasDerivAt x (matVec A (x t) + u_const • s4ColVec B_tilde) t) :
    x Δ = s4ZOHStep (s4ZOHMatA Δ A) (s4ZOHVecB Δ A B_tilde) (x 0) u_const := by
  let E : ℝ → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun s ↦ matVecLI (NormedSpace.exp ((Δ - s) • A))
  have hE_deriv : ∀ s : ℝ, HasDerivAt E
      (matVecLI (-(NormedSpace.exp ((Δ - s) • A) * A))) s := fun s ↦
    ((hasDerivAt_matVecLI_exp A (Δ - s)).scomp s ((hasDerivAt_id s).const_sub Δ)).congr_deriv
      (by rw [neg_one_smul, ← map_neg])
  let z := fun s ↦ E s (x s)
  let g := fun s ↦ matVec (NormedSpace.exp ((Δ - s) • A)) (u_const • s4ColVec B_tilde)
  have hz_deriv : ∀ s ∈ Icc 0 Δ, HasDerivAt z (g s) s := fun s hs ↦ by
    convert (hE_deriv s).clm_apply (hx s hs) using 1
    simp only [g, E, matVecLI_apply, matVec_neg_left, matVec_mul, matVec_add_right]; abel
  have hg_cont : Continuous g := by
    have hE_cont : Continuous E := by
      have heq : E = fun s ↦ Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
          (NormedSpace.exp ((Δ - s) • A)) := by
        ext s v i; simp [E, matVecLI_apply, matVec_apply]
      rw [heq]; simp_rw [toEuclideanCLM_exp, map_smul]
      let _ : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
        NormedAlgebra.restrictScalars ℚ ℝ _
      exact NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)
    have hg_eq : g = fun s ↦ E s (u_const • s4ColVec B_tilde) := by
      funext s; simp only [g, E, matVecLI_apply]
    rw [hg_eq]
    exact isBoundedBilinearMap_apply.continuous.comp (hE_cont.prodMk continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΔ
    (fun s hs ↦ (hz_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hz_deriv s ⟨hs.1.le, hs.2.le⟩) (hg_cont.intervalIntegrable 0 Δ)
  have hzΔ : z Δ = x Δ := by simp [z, E, matVecLI_apply, matVec_one]
  have hz0 : z 0 = matVec (s4ZOHMatA Δ A) (x 0) := by simp [z, E, s4ZOHMatA_def]
  have hint_eq : (∫ s in (0 : ℝ)..Δ, g s) = u_const • s4ZOHVecB Δ A B_tilde := by
    have hg_smul : g = fun s ↦ u_const • matVec (NormedSpace.exp ((Δ - s) • A))
        (s4ColVec B_tilde) := funext fun s ↦ matVec_smul_right _ _ _
    rw [hg_smul, intervalIntegral.integral_smul]
    congr 1; simpa [sub_zero, s4ZOHVecB] using
      (intervalIntegral.integral_comp_sub_left (fun r ↦ matVec (NormedSpace.exp (r • A))
        (s4ColVec B_tilde)) Δ (a := 0) (b := Δ))
  rw [hzΔ, hz0, hint_eq] at hftc; rw [s4ZOHStep, hftc]; abel

end S4Model

/-! ### 4. Selective State-Space Model S6 (`main.tex:401-465`, Eq. (2.9), Eq. (2.10)) -/

section S6Model

/-- Softplus activation function `\mathrm{softplus}(z) = \log(1 + \exp(z))` (`main.tex:410`). -/
noncomputable def softplus (z : ℝ) : ℝ := Real.log (1 + Real.exp z)

/-- Definitional formula for `softplus`. -/
theorem softplus_def (z : ℝ) : softplus z = Real.log (1 + Real.exp z) := by rfl

/-- Strict positivity `0 < softplus z` for all `z : ℝ`. -/
theorem softplus_pos (z : ℝ) : 0 < softplus z := Real.log_pos (by linarith [Real.exp_pos z])

/-- Real-analytic (`ContDiff ℝ ⊤`) smoothness of `softplus`. -/
theorem contDiff_softplus : ContDiff ℝ ⊤ softplus :=
  (contDiff_const.add Real.contDiff_exp).log fun z ↦ by positivity

/-- First derivative of `softplus`: `HasDerivAt softplus (1 + exp(-z))⁻¹ z`. -/
theorem hasDerivAt_softplus (z : ℝ) : HasDerivAt softplus (1 + Real.exp (-z))⁻¹ z := by
  have h2 := ((Real.hasDerivAt_exp z).const_add 1).log (by positivity : 1 + Real.exp z ≠ 0)
  have hval : Real.exp z / (1 + Real.exp z) = (1 + Real.exp (-z))⁻¹ := by
    rw [eq_comm, inv_eq_iff_eq_inv, inv_div, add_div, div_self (Real.exp_pos z).ne',
      one_div, Real.exp_neg, add_comm]
  rwa [hval] at h2

@[simp] theorem deriv_softplus (z : ℝ) : deriv softplus z = (1 + Real.exp (-z))⁻¹ :=
  (hasDerivAt_softplus z).deriv

/-- Strict positivity `0 < deriv softplus z`. -/
theorem deriv_softplus_pos (z : ℝ) : 0 < deriv softplus z := by rw [deriv_softplus]; positivity

/-- Upper bound `deriv softplus z < 1`, hence `|deriv softplus z| ≤ 1`. -/
theorem deriv_softplus_lt_one (z : ℝ) : deriv softplus z < 1 := by
  rw [deriv_softplus]; exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-z)])

theorem abs_deriv_softplus_le_one (z : ℝ) : |deriv softplus z| ≤ 1 := by
  rw [abs_of_pos (deriv_softplus_pos z)]; exact (deriv_softplus_lt_one z).le

/-- Second derivative of `softplus` and sharp bound `0 < softplus''(z) ≤ 1/4`. -/
theorem hasDerivAt_deriv_softplus (z : ℝ) :
    HasDerivAt (deriv softplus) (Real.exp (-z) / (1 + Real.exp (-z)) ^ 2) z := by
  rw [show deriv softplus = fun x ↦ (1 + Real.exp (-x))⁻¹ from funext deriv_softplus]
  have hc : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-z)) z := by
    have h := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z); rwa [mul_neg, mul_one] at h
  have hi := HasDerivAt.inv (hc.const_add 1) (by positivity : 1 + Real.exp (-z) ≠ 0)
  rwa [neg_neg] at hi

theorem deriv_deriv_softplus_le_quarter (z : ℝ) : |deriv (deriv softplus) z| ≤ 1 / 4 := by
  rw [(hasDerivAt_deriv_softplus z).deriv, abs_of_nonneg (by positivity)]
  have ha : 0 ≤ (1 - Real.exp (-z)) ^ 2 := sq_nonneg _
  exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)

/-- Scaled softplus gate `\sigma_\delta(z) = \mathrm{softplus}(z / \delta)` (`main.tex:428`). -/
noncomputable def s6Sigma (δ z : ℝ) : ℝ := softplus (z / δ)

/-- Definitional formula for `s6Sigma`. -/
theorem s6Sigma_def (δ z : ℝ) : s6Sigma δ z = softplus (z / δ) := by rfl

/-- Input-controlled S6 step size `\Delta_i(y) = \mathrm{softplus}(\alpha_i \cdot y + \beta_i)`
(`main.tex:410`). -/
noncomputable def s6StepSize {d : ℕ} (α : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := softplus (⟪α, y⟫_ℝ + β)

/-- Scaled S6 step size
`\Delta_i^{(\delta)}(y) = \delta \mathrm{softplus}((\alpha_i \cdot y + \beta_i)/\delta)`
(`main.tex:420`). -/
noncomputable def s6ScaledStepSize {d : ℕ} (δ : ℝ) (α : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := δ * s6Sigma δ (⟪α, y⟫_ℝ + β)

/-- Discrete S6 transition gate `\bar{A}_i(y) = \exp(\Delta_i(y) A_i)` (`main.tex:414`). -/
noncomputable def s6GateA {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (Δ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := NormedSpace.exp (Δ • A)

/-- Discrete S6 input gate `\bar{B}_i(y) = (B y) \Delta_i(y)` (`main.tex:416`). -/
noncomputable def s6GateB {N d : ℕ} (B : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (Δ : ℝ) : EuclideanSpace ℝ (Fin N) := Δ • matVec B y

/-- Single step of the discrete S6 recurrence Eq. (2.9) with step scale `δ > 0`. -/
noncomputable def s6RecStep {N d : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin d) ℝ) (α : EuclideanSpace ℝ (Fin d)) (β δ : ℝ)
    (x_prev : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d)) (y_i : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  let Δ := s6ScaledStepSize δ α β y
  matVec (s6GateA A Δ) x_prev + y_i • s6GateB B y Δ

/-- Forward Euler discretization step of Eq. (2.10) (`main.tex:422`). -/
noncomputable def s6EulerStep {N d : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin d) ℝ) (α : EuclideanSpace ℝ (Fin d)) (β δ : ℝ)
    (x_prev : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d)) (y_i : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  let σ := s6Sigma δ (⟪α, y⟫_ℝ + β)
  x_prev + (δ * σ) • matVec A x_prev + (y_i * δ * σ) • matVec B y

private lemma norm_exp_sub_one_sub_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖NormedSpace.exp M - (1 + M)‖ ≤ (1 / 2 : ℝ) * ‖M‖ ^ 2 * Real.exp ‖M‖ := by
  let _ : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hsum : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • M ^ n) (NormedSpace.exp M) := by
    simpa using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have hsum_shift : HasSum (fun n : ℕ ↦ ((Nat.factorial (n + 2) : ℝ)⁻¹) • M ^ (n + 2))
      (NormedSpace.exp M - (1 + M)) := by
    simpa [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one,
      add_comm, add_left_comm, add_assoc] using (hasSum_nat_add_iff' 2).mpr hsum
  have hmaj : ∀ n : ℕ, ‖((Nat.factorial (n + 2) : ℝ)⁻¹) • M ^ (n + 2)‖ ≤
      (1 / 2 : ℝ) * ‖M‖ ^ 2 * (((Nat.factorial n : ℝ)⁻¹) * ‖M‖ ^ n) := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfac : (2 : ℝ) * (Nat.factorial n : ℝ) ≤ (Nat.factorial (n + 2) : ℝ) := by
      have h2 : 2 ≤ (n + 2) * (n + 1) := by nlinarith
      exact_mod_cast (show 2 * Nat.factorial n ≤ Nat.factorial (n + 2) by
        rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ h2)
    have hinv : ((Nat.factorial (n + 2) : ℝ)⁻¹) ≤ (1 / 2 : ℝ) * ((Nat.factorial n : ℝ)⁻¹) := by
      rw [one_div, ← mul_inv]; exact inv_anti₀ (by positivity) hfac
    have hpow : ‖M ^ (n + 2)‖ ≤ ‖M‖ ^ 2 * ‖M‖ ^ n :=
      (norm_pow_le' M (Nat.succ_pos _)).trans_eq (by rw [Nat.succ_eq_add_one]; ring)
    calc ((Nat.factorial (n + 2) : ℝ)⁻¹) * ‖M ^ (n + 2)‖
        ≤ ((1 / 2 : ℝ) * ((Nat.factorial n : ℝ)⁻¹)) * (‖M‖ ^ 2 * ‖M‖ ^ n) :=
          mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * ‖M‖ ^ 2 * (((Nat.factorial n : ℝ)⁻¹) * ‖M‖ ^ n) := by ring
  have hbase : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) * ‖M‖ ^ n) (Real.exp ‖M‖) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖M‖
  exact hsum_shift.norm_le_of_bounded (hbase.mul_left _) hmaj

/-- Second-order `O(δ²)` remainder estimate between `s6RecStep` and `s6EulerStep`
(`main.tex:420-424`). -/
theorem norm_s6RecStep_sub_s6EulerStep_le {N d : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin d) ℝ)
    (α : EuclideanSpace ℝ (Fin d)) (β : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x_prev : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d)) (y_i : ℝ) :
    let σ := s6Sigma δ (⟪α, y⟫_ℝ + β)
    ‖s6RecStep A B α β δ x_prev y y_i - s6EulerStep A B α β δ x_prev y y_i‖ ≤
      (1 / 2 : ℝ) * δ ^ 2 * (σ * ‖A‖) ^ 2 * Real.exp (δ * σ * ‖A‖) * ‖x_prev‖ := by
  dsimp only; let σ := s6Sigma δ (⟪α, y⟫_ℝ + β); let Δ := s6ScaledStepSize δ α β y
  have hB_cancel : y_i • s6GateB B y Δ = (y_i * δ * σ) • matVec B y := by
    rw [s6GateB, smul_smul]; change (y_i * (δ * σ)) • matVec B y = _; ring_nf
  have hA_diff : s6RecStep A B α β δ x_prev y y_i - s6EulerStep A B α β δ x_prev y y_i =
      matVec (NormedSpace.exp (Δ • A) - (1 + Δ • A)) x_prev := by
    rw [s6RecStep, s6EulerStep, s6GateA, hB_cancel, matVec_sub_left, matVec_add_left,
      matVec_one, matVec_smul_left]
    change (matVec (NormedSpace.exp (Δ • A)) x_prev + (y_i * δ * σ) • matVec B y) -
        (x_prev + Δ • matVec A x_prev + (y_i * δ * σ) • matVec B y) =
      matVec (NormedSpace.exp (Δ • A)) x_prev - (x_prev + Δ • matVec A x_prev); abel
  rw [hA_diff]; have hΔ_nn : 0 ≤ Δ := mul_nonneg hδ.le (softplus_pos _).le
  have hnorm_ΔA : ‖Δ • A‖ = δ * σ * ‖A‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔ_nn]; change δ * σ * ‖A‖ = _; ring
  calc ‖matVec (NormedSpace.exp (Δ • A) - (1 + Δ • A)) x_prev‖
      ≤ ‖NormedSpace.exp (Δ • A) - (1 + Δ • A)‖ * ‖x_prev‖ := norm_matVec_le _ _
    _ ≤ ((1 / 2 : ℝ) * ‖Δ • A‖ ^ 2 * Real.exp ‖Δ • A‖) * ‖x_prev‖ :=
        mul_le_mul_of_nonneg_right (norm_exp_sub_one_sub_le (Δ • A)) (norm_nonneg _)
    _ = (1 / 2 : ℝ) * δ ^ 2 * (σ * ‖A‖) ^ 2 * Real.exp (δ * σ * ‖A‖) * ‖x_prev‖ := by
        rw [hnorm_ΔA]; ring

/-- Dimension `d * (N * N) + N * d + d * d + d` of the vectorized S6 parameter tuple
`({A_i}_{i=1}^d, B, {α_i}_{i=1}^d, {β_i}_{i=1}^d)` (`main.tex:430`). -/
def s6ParamDim (N d : ℕ) : ℕ := d * (N * N) + N * d + d * d + d

private def piMatrixFinProdLE (d N : ℕ) :
    (Fin (d * (N * N)) → ℝ) ≃ₗ[ℝ] (Fin d → Matrix (Fin N) (Fin N) ℝ) where
  toFun f i := Matrix.of fun r c ↦ f (finProdFinEquiv (i, finProdFinEquiv (r, c)))
  invFun M k := M (finProdFinEquiv.symm k).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2
  left_inv f := by
    ext k; exact congrArg f ((congrArg (fun p ↦ finProdFinEquiv (k.divNat, p))
      (finProdFinEquiv.apply_symm_apply k.modNat)).trans (finProdFinEquiv.apply_symm_apply k))
  right_inv M := by ext i r c; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def piEuclidFinProdLE (d : ℕ) :
    (Fin (d * d) → ℝ) ≃ₗ[ℝ] (Fin d → EuclideanSpace ℝ (Fin d)) where
  toFun f i := WithLp.toLp 2 fun j ↦ f (finProdFinEquiv (i, j))
  invFun v k := (v (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2
  left_inv f := by ext k; exact congrArg f (finProdFinEquiv.apply_symm_apply k)
  right_inv v := by ext i j; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin (s6ParamDim N d))` with the
structured S6 parameter tuple `({A_i}, B, {α_i}, {β_i})`. -/
noncomputable def s6ParamEquiv (N d : ℕ) :
    EuclideanSpace ℝ (Fin (s6ParamDim N d)) ≃L[ℝ]
      (Fin d → Matrix (Fin N) (Fin N) ℝ) × Matrix (Fin N) (Fin d) ℝ ×
        (Fin d → EuclideanSpace ℝ (Fin d)) × (Fin d → ℝ) :=
  let le0 : (Fin (s6ParamDim N d) → ℝ) ≃ₗ[ℝ]
      (Fin (d * (N * N)) → ℝ) × (Fin (N * d) → ℝ) × (Fin (d * d) → ℝ) × (Fin d → ℝ) :=
    (splitFinAddLE (d * (N * N) + N * d + d * d) d).trans
      (((splitFinAddLE (d * (N * N) + N * d) (d * d)).trans
        ((splitFinAddLE (d * (N * N)) (N * d)).prodCongr (LinearEquiv.refl ℝ _))).prodCongr
          (LinearEquiv.refl ℝ _)) |>.trans
      { toFun := fun ⟨⟨⟨a, b⟩, c⟩, e⟩ ↦ (a, b, c, e), invFun := fun ⟨a, b, c, e⟩ ↦ (((a, b), c), e)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let le := (WithLp.linearEquiv 2 ℝ (Fin (s6ParamDim N d) → ℝ)).trans
    (le0.trans ((piMatrixFinProdLE d N).prodCongr
      ((matrixFinProdLE N d).prodCongr ((piEuclidFinProdLE d).prodCongr (LinearEquiv.refl ℝ _)))))
  { toLinearEquiv := le
    continuous_toFun := le.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := le.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Continuous linear projection extracting `{A_i}_{i=1}^d` from `u`. -/
noncomputable def s6ParamA (N d : ℕ) :
    EuclideanSpace ℝ (Fin (s6ParamDim N d)) →L[ℝ] (Fin d → Matrix (Fin N) (Fin N) ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (s6ParamEquiv N d).toContinuousLinearMap

/-- Continuous linear projection extracting `B ∈ ℝ^{N × d}` from `u`. -/
noncomputable def s6ParamB (N d : ℕ) :
    EuclideanSpace ℝ (Fin (s6ParamDim N d)) →L[ℝ] Matrix (Fin N) (Fin d) ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (s6ParamEquiv N d).toContinuousLinearMap)

/-- Continuous linear projection extracting `{α_i}_{i=1}^d` from `u`. -/
noncomputable def s6ParamAlpha (N d : ℕ) :
    EuclideanSpace ℝ (Fin (s6ParamDim N d)) →L[ℝ] (Fin d → EuclideanSpace ℝ (Fin d)) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (s6ParamEquiv N d).toContinuousLinearMap))

/-- Continuous linear projection extracting `{β_i}_{i=1}^d` from `u`. -/
noncomputable def s6ParamBeta (N d : ℕ) :
    EuclideanSpace ℝ (Fin (s6ParamDim N d)) →L[ℝ] (Fin d → ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (s6ParamEquiv N d).toContinuousLinearMap))

/-- Current-value coefficient `A(ξ; u)` of the continuous-time S6 ODE (`main.tex:436-446`). -/
noncomputable def s6BlockAVal {N d : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin (s6ParamDim N d))) : Matrix (Fin (N * d)) (Fin (N * d)) ℝ :=
  ∑ i : Fin d,
    s6Sigma δ (⟪s6ParamAlpha N d u i, ξ⟫_ℝ + s6ParamBeta N d u i) •
      s4SingleBlockA i (s6ParamA N d u i)

/-- Current-value coefficient `B(ξ; u)` of the continuous-time S6 ODE (`main.tex:449-463`). -/
noncomputable def s6VectBVal {N d : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin (s6ParamDim N d))) : EuclideanSpace ℝ (Fin (N * d)) :=
  ∑ i : Fin d,
    (ξ.ofLp i * s6Sigma δ (⟪s6ParamAlpha N d u i, ξ⟫_ℝ + s6ParamBeta N d u i)) •
      s4EmbedChannel i (matVec (s6ParamB N d u) ξ)

/-- Continuous-time S6 state matrix `A(t, ω; u) = s6BlockAVal δ (ω(t)) u` (`main.tex:436`). -/
noncomputable def s6BlockA {N d : ℕ} {T : ℝ} (hT : 0 ≤ T) (δ : ℝ)
    (t : ℝ) (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin (s6ParamDim N d))) : Matrix (Fin (N * d)) (Fin (N * d)) ℝ :=
  currentValParam hT (s6BlockAVal δ) t ω u

/-- Continuous-time S6 input vector `B(t, ω; u) = s6VectBVal δ (ω(t)) u` (`main.tex:449`). -/
noncomputable def s6VectB {N d : ℕ} {T : ℝ} (hT : 0 ≤ T) (δ : ℝ)
    (t : ℝ) (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin (s6ParamDim N d))) : EuclideanSpace ℝ (Fin (N * d)) :=
  currentValParam hT (s6VectBVal δ) t ω u

/-- **S6 Channel Drift Formula (Eq. (2.10))**: on `[0, T]`, the `i`-th channel
block of `A(t, ω; u) x + B(t, ω; u)` equals
`σ_δ(α_i · ω(t) + β_i) A_i x_i + (ω_i(t) σ_δ(α_i · ω(t) + β_i)) B ω(t)`. -/
theorem s6_channel_drift_eq {N d : ℕ} {T : ℝ} (hT : 0 ≤ T) (δ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin (N * d)))
    (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin (s6ParamDim N d))) (i : Fin d) :
    s4Channel i (matVec (s6BlockA hT δ t ω u) x + s6VectB hT δ t ω u) =
      s6Sigma δ (⟪s6ParamAlpha N d u i, ω ⟨t, ht⟩⟫_ℝ + s6ParamBeta N d u i) •
        matVec (s6ParamA N d u i) (s4Channel i x) +
      ((ω ⟨t, ht⟩).ofLp i *
        s6Sigma δ (⟪s6ParamAlpha N d u i, ω ⟨t, ht⟩⟫_ℝ + s6ParamBeta N d u i)) •
        matVec (s6ParamB N d u) (ω ⟨t, ht⟩) := by
  rw [s6BlockA, s6VectB, currentValParam_of_mem hT _ ht, currentValParam_of_mem hT _ ht]
  have hA_eq : s6BlockAVal δ (ω ⟨t, ht⟩) u =
      s4BlockDiagA (fun j ↦ s6Sigma δ (⟪s6ParamAlpha N d u j, ω ⟨t, ht⟩⟫_ℝ +
        s6ParamBeta N d u j) • s6ParamA N d u j) := by
    rw [s4BlockDiagA_eq_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul]
  have hB_ch : s4Channel i (s6VectBVal δ (ω ⟨t, ht⟩) u) =
      ((ω ⟨t, ht⟩).ofLp i *
        s6Sigma δ (⟪s6ParamAlpha N d u i, ω ⟨t, ht⟩⟫_ℝ + s6ParamBeta N d u i)) •
        matVec (s6ParamB N d u) (ω ⟨t, ht⟩) := by
    rw [s6VectBVal, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, s4Channel_s4EmbedChannel_same]
    · intro j _ hj; rw [map_smul, s4Channel_s4EmbedChannel_ne hj.symm, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [map_add, hA_eq, s4Channel_blockDiagA, matVec_smul_left, hB_ch]

/-- Joint `C^∞` (`ContDiff ℝ ⊤`) regularity of `(ξ, u) ↦ s6BlockAVal δ ξ u` and
`(ξ, u) ↦ s6VectBVal δ ξ u`. -/
theorem contDiff_s6BlockAVal_vectBVal {N d : ℕ} (δ : ℝ) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (s6ParamDim N d)) ↦
      s6BlockAVal δ p.1 p.2) ∧
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (s6ParamDim N d)) ↦
      s6VectBVal δ p.1 p.2) := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin (s6ParamDim N d)))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin (s6ParamDim N d)))
  have hσ : ∀ i : Fin d, ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (s6ParamDim N d)) ↦
        s6Sigma δ (⟪s6ParamAlpha N d p.2 i, p.1⟫_ℝ + s6ParamBeta N d p.2 i)) := fun i ↦ by
    let αL := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d))
      i).comp ((s6ParamAlpha N d).comp sndL)
    let βL := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
      ((s6ParamBeta N d).comp sndL)
    exact contDiff_softplus.comp
      (((αL.contDiff.inner ℝ fstL.contDiff).add βL.contDiff).div_const δ)
  constructor
  · refine ContDiff.sum fun i _ ↦ ?_
    let AL := (s4SingleBlockA i).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Matrix (Fin N) (Fin N) ℝ) i).comp
        ((s6ParamA N d).comp sndL))
    exact (hσ i).smul AL.contDiff
  · refine ContDiff.sum fun i _ ↦ ?_
    let ξL := (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).comp fstL
    let BL := ((s6ParamB N d).comp sndL).prod fstL
    exact (ξL.contDiff.mul (hσ i)).smul
      ((s4EmbedChannel i).contDiff.comp
        (((isBoundedBilinearMap_matVec N d).contDiff (n := ⊤)).comp BL.contDiff))

/-- **Regularity of the Continuous-Time S6 Model (`main.tex:464`)**: both `s6BlockA` and `s6VectB`
satisfy `IsCurrentValRegular` on `[0, T] × ΩTilde × U` and equicontinuity on `ΩSet × U`. -/
theorem s6_regularity {N d : ℕ} {T : ℝ} (hT : 0 ≤ T) (δ : ℝ)
    {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded ΩTilde) (hΩ_comp : IsCompact ΩSet)
    {U : Set (EuclideanSpace ℝ (Fin (s6ParamDim N d)))} (hU_comp : IsCompact U) :
    IsCurrentValRegular hT (s6BlockA hT δ) ΩTilde ΩSet U ∧
    IsCurrentValRegular hT (s6VectB hT δ) ΩTilde ΩSet U := by
  obtain ⟨hA_cd, hB_cd⟩ := contDiff_s6BlockAVal_vectBVal (N := N) (d := d) δ
  exact ⟨currentValParam_regularity (hT := hT) (s6BlockAVal δ) (hA_cd.of_le (by decide))
      hΩ_bdd hΩ_comp hU_comp,
    currentValParam_regularity (hT := hT) (s6VectBVal δ) (hB_cd.of_le (by decide))
      hΩ_bdd hΩ_comp hU_comp⟩

end S6Model

/-! ### 5. End-to-End Instantiation of S6 on `SSMRepairedAssumption` -/

section S6EndToEnd

/-- Continuous-time selective state-space model S6 (Eq. (2.10)) realized as an
`SSMProblem` with state dimension `N * d` and vectorized parameter space
`ℝ^{d N^2 + N d + d^2 + d}`. -/
@[expose] noncomputable def s6SSMProblem {N d d' : ℕ}
    (T : ℝ) (hT : 0 < T) (δ α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β)
    (ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (hΩ_sub : ΩSet ⊆ ΩTilde) (μ : Measure ↥ΩSet) (isProb : IsProbabilityMeasure μ)
    (ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d')))
    (FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d')))
    (hF_maps : MapsTo FTarget ΩTilde ΩOut)
    (x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin (N * d)))
    (hx₀_cont : ContinuousOn x₀ ΩSet)
    (U : Set (EuclideanSpace ℝ (Fin (s6ParamDim N d))))
    (C : Matrix (Fin d') (Fin (N * d)) ℝ) : SSMProblem (N * d) (s6ParamDim N d) d d' where
  T := T; hT := hT; α := α; hα := hα; β := β; hβ := hβ
  ΩTilde := ΩTilde; ΩSet := ΩSet; hΩ_sub := hΩ_sub
  μ := μ; isProb := isProb; ΩOut := ΩOut
  FTarget := FTarget; hF_maps := hF_maps; x₀ := x₀; hx₀_cont := hx₀_cont; U := U
  A := s6BlockA hT.le δ
  B := s6VectB hT.le δ
  C := C

@[simp] theorem s6SSMProblem_T {N d d' : ℕ}
    (T : ℝ) (hT : 0 < T) (δ α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β)
    (ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (hΩ_sub : ΩSet ⊆ ΩTilde) (μ : Measure ↥ΩSet) (isProb : IsProbabilityMeasure μ)
    (ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d')))
    (FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d')))
    (hF_maps : MapsTo FTarget ΩTilde ΩOut)
    (x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin (N * d)))
    (hx₀_cont : ContinuousOn x₀ ΩSet)
    (U : Set (EuclideanSpace ℝ (Fin (s6ParamDim N d))))
    (C : Matrix (Fin d') (Fin (N * d)) ℝ) :
    (s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb ΩOut FTarget
      hF_maps x₀ hx₀_cont U C).T = T := by rfl

@[simp] theorem s6SSMProblem_A {N d d' : ℕ}
    (T : ℝ) (hT : 0 < T) (δ α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β)
    (ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (hΩ_sub : ΩSet ⊆ ΩTilde) (μ : Measure ↥ΩSet) (isProb : IsProbabilityMeasure μ)
    (ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d')))
    (FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d')))
    (hF_maps : MapsTo FTarget ΩTilde ΩOut)
    (x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin (N * d)))
    (hx₀_cont : ContinuousOn x₀ ΩSet)
    (U : Set (EuclideanSpace ℝ (Fin (s6ParamDim N d))))
    (C : Matrix (Fin d') (Fin (N * d)) ℝ) :
    (s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb ΩOut FTarget
      hF_maps x₀ hx₀_cont U C).A = s6BlockA hT.le δ := by rfl

@[simp] theorem s6SSMProblem_B {N d d' : ℕ}
    (T : ℝ) (hT : 0 < T) (δ α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β)
    (ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (hΩ_sub : ΩSet ⊆ ΩTilde) (μ : Measure ↥ΩSet) (isProb : IsProbabilityMeasure μ)
    (ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d')))
    (FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d')))
    (hF_maps : MapsTo FTarget ΩTilde ΩOut)
    (x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin (N * d)))
    (hx₀_cont : ContinuousOn x₀ ΩSet)
    (U : Set (EuclideanSpace ℝ (Fin (s6ParamDim N d))))
    (C : Matrix (Fin d') (Fin (N * d)) ℝ) :
    (s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb ΩOut FTarget
      hF_maps x₀ hx₀_cont U C).B = s6VectB hT.le δ := by rfl

/-- The continuous-time S6 SSM (`s6SSMProblem`) satisfies `SSMRepairedAssumption` under standard
domain, compactness, smoothness, and rank hypotheses. -/
theorem s6SSMProblem_repairedAssumption {N d d' : ℕ} {T : ℝ} {hT : 0 < T} {δ : ℝ}
    {α : ℝ} {hα : 0 < α} {β : ℝ} {hβ : 0 < β}
    {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    {hΩ_sub : ΩSet ⊆ ΩTilde} {μ : Measure ↥ΩSet} {isProb : IsProbabilityMeasure μ}
    {ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {hF_maps : MapsTo FTarget ΩTilde ΩOut}
    {x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin (N * d))}
    {hx₀_cont : ContinuousOn x₀ ΩSet} {U : Set (EuclideanSpace ℝ (Fin (s6ParamDim N d)))}
    {C : Matrix (Fin d') (Fin (N * d)) ℝ} {M_out : ℝ}
    (hOpen_tilde : IsOpen ΩTilde) (hBdd_tilde : Bornology.IsBounded ΩTilde)
    (hCmp_omega : IsCompact ΩSet) (hConv_omega : Convex ℝ ΩSet)
    (hCmp_out : IsCompact ΩOut) (hM_out_pos : 0 < M_out)
    (hBound_out : ∀ ω' ∈ ΩOut, ‖ω'‖ ≤ M_out)
    (hF_cd : ContDiffOn ℝ 1 FTarget ΩTilde) (hx0_cd : ContDiffOn ℝ 1 x₀ ΩTilde)
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_cmp : IsCompact U)
    (hdim : N * d ≤ d') (hinj_C : Function.Injective (Matrix.toEuclideanLin C)) :
    ∃ M_A M_B : ℝ,
      SSMRepairedAssumption (s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
        ΩOut FTarget hF_maps x₀ hx₀_cont U C) M_out M_A M_B := by
  obtain ⟨hA, hB⟩ := s6_regularity hT.le δ hBdd_tilde hCmp_omega hU_cmp
  exact exists_ssmRepairedAssumption_of_currentValRegular _ hOpen_tilde hBdd_tilde hCmp_omega
    hConv_omega hCmp_out hM_out_pos hBound_out hF_cd hx0_cd hU_ne hU_conv hU_cmp hA hB
    hdim hinj_C

/-- **Theorem 3.2 (PMP) instantiated on `s6SSMProblem`** via `SSMRepairedAssumption`. -/
theorem s6_pontryagin_maximum_principle {N d d' : ℕ} {T : ℝ} {hT : 0 < T} {δ : ℝ}
    {α : ℝ} {hα : 0 < α} {β : ℝ} {hβ : 0 < β}
    {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    {hΩ_sub : ΩSet ⊆ ΩTilde} {μ : Measure ↥ΩSet} {isProb : IsProbabilityMeasure μ}
    {ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {hF_maps : MapsTo FTarget ΩTilde ΩOut}
    {x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin (N * d))}
    {hx₀_cont : ContinuousOn x₀ ΩSet} {U : Set (EuclideanSpace ℝ (Fin (s6ParamDim N d)))}
    {C : Matrix (Fin d') (Fin (N * d)) ℝ} {M_out M_A M_B : ℝ}
    (h : SSMRepairedAssumption (s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C) M_out M_A M_B)
    {u_star : ℝ → EuclideanSpace ℝ (Fin (s6ParamDim N d))}
    {x_star : ℝ → ↥ΩSet → EuclideanSpace ℝ (Fin (N * d))}
    (hmin : IsW11LocalMinimizer (s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C).toEnsembleProblem u_star x_star) :
    let S := s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C
    ∃ p : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin (N * d)),
      (∀ ω : ↥S.ΩSet, AbsolutelyContinuousOnInterval (fun t ↦ p t ω) 0 S.T) ∧
      (∀ ω : ↥S.ΩSet,
        IsSSMAdjointTrajectory S u_star ω.val (fun t ↦ x_star t ω) (fun t ↦ p t ω)) ∧
      (∀ t ∈ Icc 0 S.T, Measurable (fun ω ↦ p t ω)) ∧
      (∀ ω : ↥S.ΩSet, ∀ t ∈ Icc 0 S.T, ‖p t ω‖ ≤ constMP S M_out M_A M_B) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 S.T),
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p t) u t) S.U (u_star t)) :=
  ssm_pontryagin_maximum_principle_repaired h hmin

/-- **Theorem 4.1 (Method of Successive Approximations) instantiated on `s6SSMProblem`** via
`SSMRepairedAssumption`. -/
theorem s6_conv_max_prin {N d d' : ℕ} {T : ℝ} {hT : 0 < T} {δ : ℝ}
    {α : ℝ} {hα : 0 < α} {β : ℝ} {hβ : 0 < β}
    {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    {hΩ_sub : ΩSet ⊆ ΩTilde} {μ : Measure ↥ΩSet} {isProb : IsProbabilityMeasure μ}
    {ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {hF_maps : MapsTo FTarget ΩTilde ΩOut}
    {x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin (N * d))}
    {hx₀_cont : ContinuousOn x₀ ΩSet} {U : Set (EuclideanSpace ℝ (Fin (s6ParamDim N d)))}
    {C : Matrix (Fin d') (Fin (N * d)) ℝ} {M_out M_A M_B : ℝ}
    (h : SSMRepairedAssumption (s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C) M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin (s6ParamDim N d)))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 T)) (hu₀_U : ∀ t ∈ Icc 0 T, u₀ t ∈ U)
    (hβ_gt : constBeta0 (s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C) M_out M_A M_B < β) :
    let S := s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C
    let hlam := constLambda_pos_of_constBeta0_lt S h hβ_gt
    ∃ (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin (s6ParamDim N d)))
      (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin (N * d))),
      IsSSMUniformSubseq S h u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ∧
      IsAdmissiblePair S.toEnsembleProblem u_star x_star ∧
      IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star ∧
      (∀ ω : ↥S.ΩSet, IsSSMStateTrajectory S u_star ω.val (fun t ↦ x_star t ω)) ∧
      (∀ ω : ↥S.ΩSet,
        IsSSMAdjointTrajectory S u_star ω.val (fun t ↦ x_star t ω) (fun t ↦ p_star t ω)) ∧
      (∀ t ∈ Icc 0 S.T,
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) :=
  thm_conv_max_prin_repaired _ h u₀ hu₀_cont hu₀_U hβ_gt

/-- **Corollary 5.1 (Global optimality of Algorithm 1 limit) instantiated on `s6SSMProblem`** via
`SSMRepairedAssumption`. -/
theorem s6_cor_ssm_global_optimality {N d d' : ℕ} {T : ℝ} {hT : 0 < T} {δ : ℝ}
    {α : ℝ} {hα : 0 < α} {β : ℝ} {hβ : 0 < β}
    {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    {hΩ_sub : ΩSet ⊆ ΩTilde} {μ : Measure ↥ΩSet} {isProb : IsProbabilityMeasure μ}
    {ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {hF_maps : MapsTo FTarget ΩTilde ΩOut}
    {x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin (N * d))}
    {hx₀_cont : ContinuousOn x₀ ΩSet} {U : Set (EuclideanSpace ℝ (Fin (s6ParamDim N d)))}
    {C : Matrix (Fin d') (Fin (N * d)) ℝ} {M_out M_A M_B : ℝ}
    (h : SSMRepairedAssumption (s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C) M_out M_A M_B)
    (hn : 0 < N * d) (hα_gt : 1 / (2 * minEigCtC C) < α)
    (hβ_gt :
      let S := s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
        ΩOut FTarget hF_maps x₀ hx₀_cont U C
      (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
        max (constCE S M_out M_A M_B) ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) <
          β)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin (s6ParamDim N d)))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 T)) (hu₀_U : ∀ t ∈ Icc 0 T, u₀ t ∈ U) :
    let S := s6SSMProblem T hT δ α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C
    let hβ₀ : constBeta0 S M_out M_A M_B < S.β := by
      rw [constBeta0_def]
      have hm := le_max_left (constCE S M_out M_A M_B)
        ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2)
      exact (add_le_add le_rfl hm).trans_lt hβ_gt
    let hlam := constLambda_pos_of_constBeta0_lt S h hβ₀
    ∃ (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin (s6ParamDim N d)))
      (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin (N * d))),
      IsSSMUniformSubseq S h u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ∧
      IsAdmissiblePair S.toEnsembleProblem u_star x_star ∧
      IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star ∧
      (∀ t ∈ Icc 0 S.T,
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) ∧
      IsOptimalPair S.toEnsembleProblem u_star x_star :=
  cor_ssm_global_optimality_repaired _ h hn hα_gt hβ_gt u₀ hu₀_cont hu₀_U

private noncomputable def s6ConstPath :
    ℝ →L[ℝ] C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ContinuousMap.const _ (WithLp.toLp 2 fun _ ↦ c)
      map_add' := fun _ _ ↦ by ext τ i; simp
      map_smul' := fun _ _ ↦ by ext τ i; simp }
    1 (fun c ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg c)]
      intro _; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs])

private noncomputable def s6ConstVecPath :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ContinuousMap.const _ v
      map_add' := fun _ _ ↦ by ext τ i; simp
      map_smul' := fun _ _ ↦ by ext τ i; simp }
    1 (fun v ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg v)]
      intro _; exact le_rfl)

private noncomputable def s6ProbMeasure :
    Measure ↥(s6ConstPath '' Icc (-1 : ℝ) 1) :=
  let ν₀ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)
  let φ : ℝ → ↥(s6ConstPath '' Icc (-1 : ℝ) 1) := fun c ↦
    let c' := (Set.projIcc (-1 : ℝ) 1 (by norm_num) c : ℝ)
    ⟨s6ConstPath c', c', (Set.projIcc (-1 : ℝ) 1 (by norm_num) c).2, rfl⟩
  Measure.map φ ν₀

private lemma isProbabilityMeasure_s6ProbMeasure :
    IsProbabilityMeasure s6ProbMeasure := by
  let ν₀ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)
  have hν₀ : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩; simp only [ν₀, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_neg_eq_add]
    norm_num; rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hφ : Continuous (fun c : ℝ ↦
      (⟨s6ConstPath (Set.projIcc (-1 : ℝ) 1 (by norm_num) c),
        (Set.projIcc (-1 : ℝ) 1 (by norm_num) c : ℝ),
        (Set.projIcc (-1 : ℝ) 1 (by norm_num) c).2, rfl⟩ :
        ↥(s6ConstPath '' Icc (-1 : ℝ) 1))) :=
    (s6ConstPath.continuous.comp (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
  refine ⟨?_⟩; change (Measure.map _ ν₀) univ = 1
  rw [Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ]; exact hν₀.measure_univ

private noncomputable def s6TargetCLM :
    C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
  s6ConstVecPath.comp (evalCLM ⟨0, left_mem_Icc.mpr zero_le_one⟩ 1)

private noncomputable def s6WitnessProblem (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β) :
    SSMProblem (1 * 1) (s6ParamDim 1 1) 1 1 :=
  s6SSMProblem 1 zero_lt_one 1 α hα β hβ (Metric.ball 0 2) (s6ConstPath '' Icc (-1 : ℝ) 1)
    (by
      rintro ω ⟨c, hc, rfl⟩; rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖s6ConstPath c‖ ≤ |c| := by
        simpa [Real.norm_eq_abs] using (s6ConstPath.le_opNorm c).trans
          (mul_le_of_le_one_left (norm_nonneg c) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
      linarith [abs_le.mpr ⟨hc.1, hc.2⟩])
    s6ProbMeasure isProbabilityMeasure_s6ProbMeasure
    (s6ConstVecPath '' Metric.closedBall 0 2) s6TargetCLM
    (fun ω hω ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hω
      refine ⟨evalCLM ⟨0, left_mem_Icc.mpr zero_le_one⟩ 1 ω, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((evalCLM ⟨0, left_mem_Icc.mpr zero_le_one⟩ 1).le_opNorm ω).trans
        ((mul_le_of_le_one_left (norm_nonneg ω) (norm_evalCLM_le_one _ 1)).trans hω.le))
    (fun _ ↦ 0) continuousOn_const (Metric.closedBall 0 1) (1 : Matrix (Fin 1) (Fin (1 * 1)) ℝ)

/-- **Non-degenerate witness for `s6SSMProblem`**: exhibits a concrete `s6SSMProblem` that
satisfies `SSMRepairedAssumption` and all hypotheses and weight thresholds of Theorems 3.2, 4.1,
and Corollary 5.1. -/
theorem exists_nondegenerate_s6_global_optimality :
    ∃ (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β)
      (ΩSet : Set C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
      (hΩ_sub : ΩSet ⊆ Metric.ball 0 2) (μ : Measure ↥ΩSet) (isProb : IsProbabilityMeasure μ)
      (ΩOut : Set C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
      (FTarget : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) →
        C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
      (hF_maps : MapsTo FTarget (Metric.ball 0 2) ΩOut)
      (M_out M_A M_B : ℝ) (u₀ : ℝ → EuclideanSpace ℝ (Fin (s6ParamDim 1 1))),
      let S := s6SSMProblem 1 zero_lt_one 1 α hα β hβ (Metric.ball 0 2) ΩSet hΩ_sub μ isProb
        ΩOut FTarget hF_maps (fun _ ↦ 0) continuousOn_const (Metric.closedBall 0 1)
        (1 : Matrix (Fin 1) (Fin (1 * 1)) ℝ)
      SSMRepairedAssumption S M_out M_A M_B ∧
      1 / (2 * minEigCtC S.C) < S.α ∧
      constBeta0 S M_out M_A M_B < S.β ∧
      (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
        max (constCE S M_out M_A M_B)
          ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) < S.β ∧
      ContinuousOn u₀ (Icc 0 S.T) ∧
      (∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U) ∧
      (∃ u₁ u₂, u₁ ∈ S.U ∧ u₂ ∈ S.U ∧ u₁ ≠ u₂) ∧
      (∃ ω₁ ω₂, ω₁ ∈ S.ΩSet ∧ ω₂ ∈ S.ΩSet ∧ ω₁ ≠ ω₂ ∧
        S.FTarget ω₁ ≠ S.FTarget ω₂) := by
  have hC_inj : Function.Injective
      (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin (1 * 1)) ℝ)) := fun x y hxy ↦ by
    ext i; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp i) hxy
    simpa [Matrix.toEuclideanLin] using this
  have hlamC : 0 < minEigCtC (1 : Matrix (Fin 1) (Fin (1 * 1)) ℝ) :=
    minEigCtC_pos_of_injective Nat.one_pos hC_inj
  let α_val : ℝ := 1 / (2 * minEigCtC (1 : Matrix (Fin 1) (Fin (1 * 1)) ℝ)) + 1
  have hα_pos : 0 < α_val := by positivity
  have hrep : ∀ (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β),
      ∃ M_A M_B : ℝ, SSMRepairedAssumption (s6WitnessProblem α hα β hβ) 2 M_A M_B :=
    fun α hα β hβ ↦ s6SSMProblem_repairedAssumption Metric.isOpen_ball Metric.isBounded_ball
      (isCompact_Icc.image s6ConstPath.continuous)
      ((convex_Icc (-1 : ℝ) 1).linear_image s6ConstPath.toLinearMap)
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2).image s6ConstVecPath.continuous)
      two_pos (by
        rintro _ ⟨v, hv, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hv
        exact ((s6ConstVecPath.le_opNorm v).trans
          (mul_le_of_le_one_left (norm_nonneg v)
            (LinearMap.mkContinuous_norm_le _ zero_le_one _))).trans hv)
      (s6TargetCLM.contDiff : ContDiff ℝ 1 s6TargetCLM).contDiffOn
      (contDiff_const : ContDiff ℝ 1 (fun _ ↦ (0 : EuclideanSpace ℝ (Fin (1 * 1))))).contDiffOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin (s6ParamDim 1 1))) 1)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (s6ParamDim 1 1))) 1)
      le_rfl hC_inj
  obtain ⟨M_A, M_B, h₁⟩ := hrep α_val hα_pos 1 one_pos
  let S₁ := s6WitnessProblem α_val hα_pos 1 one_pos
  let β_thresh : ℝ :=
    (1 / 2) * constMP S₁ 2 M_A M_B * (constHA S₁ * constMX S₁ M_A M_B + constHB S₁) +
      max (constCE S₁ 2 M_A M_B) ((1 / 2) * (constMP S₁ 2 M_A M_B * constGA S₁) ^ 2)
  have hβ_thresh_nn : 0 ≤ β_thresh := by
    have h1 := h₁.constMP_nonneg; have h2 := h₁.constHA_nonneg; have h3 := h₁.constMX_pos.le
    have h4 := h₁.constHB_nonneg; have h5 := h₁.constCE_nonneg
    have hmax : 0 ≤ max (constCE S₁ 2 M_A M_B)
        ((1 / 2) * (constMP S₁ 2 M_A M_B * constGA S₁) ^ 2) :=
      h5.trans (le_max_left _ _)
    dsimp only [β_thresh]; positivity
  let β_val : ℝ := β_thresh + 1
  have hβ_pos : 0 < β_val := by linarith
  let S := s6WitnessProblem α_val hα_pos β_val hβ_pos
  have hS : SSMRepairedAssumption S 2 M_A M_B :=
    { h₁ with
      isOpen_tilde := h₁.isOpen_tilde }
  have hα_gt : 1 / (2 * minEigCtC S.C) < S.α := by
    change 1 / (2 * minEigCtC (1 : Matrix (Fin 1) (Fin (1 * 1)) ℝ)) < α_val
    dsimp only [α_val]; linarith
  have hconst_eq :
      (1 / 2) * constMP S 2 M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
        max (constCE S 2 M_A M_B) ((1 / 2) * (constMP S 2 M_A M_B * constGA S) ^ 2) =
          β_thresh := by
    simp only [β_thresh, constMP_def, constCE_def, constCX_def, constMX_def, supNormX0_def,
      constGA_def, constGB_def, constHA_def, constHB_def, S, S₁, s6WitnessProblem,
      s6SSMProblem]
  have hβ_gt : (1 / 2) * constMP S 2 M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      max (constCE S 2 M_A M_B) ((1 / 2) * (constMP S 2 M_A M_B * constGA S) ^ 2) < S.β := by
    rw [hconst_eq]; change β_thresh < β_thresh + 1; linarith
  have hβ₀_gt : constBeta0 S 2 M_A M_B < S.β := by
    rw [constBeta0_def]
    have hm := le_max_left (constCE S 2 M_A M_B)
      ((1 / 2) * (constMP S 2 M_A M_B * constGA S) ^ 2)
    linarith
  let u₂ : EuclideanSpace ℝ (Fin (s6ParamDim 1 1)) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hu₁ : (0 : EuclideanSpace ℝ (Fin (s6ParamDim 1 1))) ∈ S.U :=
    Metric.mem_closedBall_self zero_le_one
  have hu₂ : u₂ ∈ S.U := by
    change dist u₂ 0 ≤ 1
    rw [dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin (s6ParamDim 1 1), ‖u₂.ofLp i‖ ^ 2) = 1 := by
      simp only [u₂, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [s6ParamDim]; norm_num
    rw [hsum, Real.sqrt_one]
  have hune : (0 : EuclideanSpace ℝ (Fin (s6ParamDim 1 1))) ≠ u₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (s6ParamDim 1 1)) ↦
      v.ofLp ⟨0, by dsimp [s6ParamDim]; decide⟩) h
    simp [u₂] at this
  let ω₁ := s6ConstPath 0
  let ω₂ := s6ConstPath 1
  have hω₁ : ω₁ ∈ S.ΩSet := ⟨0, by norm_num, rfl⟩
  have hω₂ : ω₂ ∈ S.ΩSet := ⟨1, by norm_num, rfl⟩
  have hωne : ω₁ ≠ ω₂ := fun h ↦ by
    have := congrArg (fun w : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ↦
      (w ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 0) h
    simp [ω₁, ω₂, s6ConstPath] at this
  have hFne : S.FTarget ω₁ ≠ S.FTarget ω₂ := fun h ↦ by
    have := congrArg (fun w : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ↦
      (w ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 0) h
    simp [S, s6WitnessProblem, s6SSMProblem, s6TargetCLM, s6ConstVecPath, evalCLM_apply,
      ω₁, ω₂, s6ConstPath] at this
  exact ⟨α_val, hα_pos, β_val, hβ_pos, s6ConstPath '' Icc (-1 : ℝ) 1,
    S.hΩ_sub, s6ProbMeasure, isProbabilityMeasure_s6ProbMeasure,
    s6ConstVecPath '' Metric.closedBall 0 2, s6TargetCLM, S.hF_maps,
    2, M_A, M_B, fun _ ↦ 0,
    hS, hα_gt, hβ₀_gt, hβ_gt, continuousOn_const, fun _ _ ↦ hu₁,
    ⟨0, u₂, hu₁, hu₂, hune⟩, ⟨ω₁, ω₂, hω₁, hω₂, hωne, hFne⟩⟩

end S6EndToEnd

end Papers.arxiv_2603_13587
