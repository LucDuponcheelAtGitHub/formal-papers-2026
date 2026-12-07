module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renjie Ding, Dongling Wang, and Jun Zou, "Average block nonlinear Kaczmarz methods with adaptive
momentum for nonlinear systems of equations", arXiv:2603.26381 (v1),
https://arxiv.org/abs/2603.26381. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Local Tangential Cone Condition, Greedy Block Selection, and Minimum-Norm Solutions

This file formalizes the local tangential cone condition, component gradients, greedy block
selection, minimum-norm solution existence and uniqueness, and computability nonvanishing
properties for nonlinear systems of equations $F(x) = 0$ on $\mathbb{R}^n \to \mathbb{R}^m$,
following Renjie Ding, Dongling Wang, and Jun Zou, *Average block nonlinear Kaczmarz methods with
adaptive momentum for nonlinear systems of equations*, `arXiv:2603.26381v1`.

## Main declarations

- `NonlinearKaczmarz.jacobianMatrix`: the $m \times n$ Jacobian matrix of $F$ at $x$.
- `NonlinearKaczmarz.compGrad`: the $i$-th component gradient $\nabla F_i(x) = F'(x)^\top e_i$.
- `NonlinearKaczmarz.greedyBlock`: the greedy block index set $\mathcal{J}_k$ controlled by
  $\theta$.
- `NonlinearKaczmarz.greedyBlock_sum_sq_ge`: greedy residual ratio lower bound.
- `NonlinearKaczmarz.LocalTangentialCone`, `NonlinearKaczmarz.HasNearZero`,
  `NonlinearKaczmarz.HasNonzeroRowGrad`, `NonlinearKaczmarz.StandingAssumptions`: modular
  hypothesis structures for the local tangential cone framework.
- `NonlinearKaczmarz.tangentialCone_block_sandwich`,
  `NonlinearKaczmarz.tangentialCone_block_residual_sq_le`,
  `NonlinearKaczmarz.tangentialCone_block_sq_lower_repaired`: block residual and linearized
  norm estimates under the local tangential cone condition.
- `NonlinearKaczmarz.counterexample_lemma_cy_third_ineq`: counterexample showing that the
  factor $1 / (1 + \eta^2)$ in the third block inequality fails under `StandingAssumptions`.
- `NonlinearKaczmarz.sub_mem_ker_and_ker_eq_of_eq`,
  `NonlinearKaczmarz.existsUnique_minNorm_sol`: kernel invariance on level sets and existence
  and uniqueness of the $x_0$-minimum-norm solution $x_*$.
- `NonlinearKaczmarz.exists_compGrad_eq_zero_iff_const`,
  `NonlinearKaczmarz.exists_compGrad_eq_zero_iff_zero_of_hasNearZero`,
  `NonlinearKaczmarz.counterexample_lemma_as_odd`,
  `NonlinearKaczmarz.compGrad_ne_zero_of_standingAssumptions`: characterization of vanishing
  component gradients and nonvanishing under `StandingAssumptions`.
- `NonlinearKaczmarz.blockGrad`, `NonlinearKaczmarz.blockGrad_ne_zero_of_ne_zero`,
  `NonlinearKaczmarz.blockGrad_mem_orthogonal_ker`: block residual-weighted gradient vector
  $(F'_{\mathcal{J}}(x))^\top F_{\mathcal{J}}(x)$, its nonvanishing, and kernel orthogonality.

## Source correspondence

- `Eq. (2.2)` (`ex_article.tex:188–191`):
  `NonlinearKaczmarz.greedyBlock`, `NonlinearKaczmarz.greedyBlock_sum_sq_ge`.
- `Hypothesis 3.1` (`ex_article.tex:415–445`):
  `NonlinearKaczmarz.LocalTangentialCone`, `NonlinearKaczmarz.HasNearZero`,
  `NonlinearKaczmarz.HasNonzeroRowGrad`, `NonlinearKaczmarz.StandingAssumptions`.
- `Lemma 3.1` (`ex_article.tex:457–464`): `NonlinearKaczmarz.tangentialCone_block_sandwich`,
  `NonlinearKaczmarz.tangentialCone_block_residual_sq_le`,
  `NonlinearKaczmarz.tangentialCone_block_sq_lower_repaired`,
  `NonlinearKaczmarz.counterexample_lemma_cy_third_ineq`.
- `Lemma 3.2` (`ex_article.tex:466–475`): `NonlinearKaczmarz.sub_mem_ker_and_ker_eq_of_eq`,
  `NonlinearKaczmarz.existsUnique_minNorm_sol`.
- `Lemma 3.3` (`ex_article.tex:486–488`): `NonlinearKaczmarz.exists_compGrad_eq_zero_iff_const`,
  `NonlinearKaczmarz.exists_compGrad_eq_zero_iff_zero_of_hasNearZero`,
  `NonlinearKaczmarz.counterexample_lemma_as_odd`,
  `NonlinearKaczmarz.compGrad_ne_zero_of_standingAssumptions`.
- `Lemma 3.5` (`ex_article.tex:504–508`) and `Corollary 3.6` (`ex_article.tex:510–512`):
  `NonlinearKaczmarz.blockGrad_ne_zero_of_ne_zero`.

## Formalization notes

- In `Lemma 3.1` (`ex_article.tex:462`), the third displayed inequality writes
  $\frac{1}{1 + \eta^2}$ instead of $\frac{1}{(1 + \eta)^2}$; refuted under `StandingAssumptions`
  by `NonlinearKaczmarz.counterexample_lemma_cy_third_ineq` and repaired in
  `NonlinearKaczmarz.tangentialCone_block_sq_lower_repaired`.
- In `Lemma 3.3` (`ex_article.tex:486–488`), the statement assumes only conditions (ii)–(iii)
  of `Hypothesis 3.1`, under which a vanishing component gradient characterizes constancy of $F_i$
  rather than $F_i \equiv 0$; refuted under `LocalTangentialCone` alone by
  `NonlinearKaczmarz.counterexample_lemma_as_odd`, repaired to constancy in
  `NonlinearKaczmarz.exists_compGrad_eq_zero_iff_const`, and proved with `HasNearZero` in
  `NonlinearKaczmarz.exists_compGrad_eq_zero_iff_zero_of_hasNearZero`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2603_26381

namespace NonlinearKaczmarz

/-! ### 1. Jacobian matrix, component gradients, and greedy block selection -/

section JacobianAndBlock

variable {n m : ℕ}

/-- The $m \times n$ Jacobian matrix of $F : \mathbb{R}^n \to \mathbb{R}^m$ at $x$, represented
with respect to the standard orthonormal bases of `EuclideanSpace ℝ (Fin n)` and
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def jacobianMatrix
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ F x).toLinearMap

theorem jacobianMatrix_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix F x = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ F x).toLinearMap := by
  rfl

@[simp]
theorem toEuclideanLin_jacobianMatrix
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix F x).toEuclideanLin v = fderiv ℝ F x v := by
  rw [jacobianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  rfl

/-- Applying the Euclidean linear map of the Jacobian matrix equals the Fréchet derivative as a
linear map. -/
theorem toEuclideanLin_jacobianMatrix_eq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix F x).toEuclideanLin = (fderiv ℝ F x).toLinearMap := by
  ext v i
  simp

/-- The kernel of `(jacobianMatrix F x).toEuclideanLin` equals the kernel of `fderiv ℝ F x`. -/
theorem ker_toEuclideanLin_jacobianMatrix
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.ker (jacobianMatrix F x).toEuclideanLin =
      LinearMap.ker (fderiv ℝ F x).toLinearMap := by
  rw [toEuclideanLin_jacobianMatrix_eq]

/-- Inner product of the $i$-th column of `jacobianMatrix F x` transposed with $v$ equals the
$i$-th coordinate of `fderiv ℝ F x v`. -/
theorem inner_transpose_jacobianMatrix_single
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪(jacobianMatrix F x)ᵀ.toEuclideanLin (EuclideanSpace.single i 1), v⟫_ℝ =
      (fderiv ℝ F x v) i := by
  have htr : (jacobianMatrix F x)ᵀ = (jacobianMatrix F x).conjTranspose := by
    ext r c
    simp
  rw [htr, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
    toEuclideanLin_jacobianMatrix, EuclideanSpace.inner_single_left]
  simp

/-- The $i$-th component gradient $\nabla F_i(x) = F'(x)^\top e_i$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def compGrad
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  (jacobianMatrix F x)ᵀ.toEuclideanLin (EuclideanSpace.single i 1)

theorem compGrad_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    compGrad F x i = (jacobianMatrix F x)ᵀ.toEuclideanLin (EuclideanSpace.single i 1) := by
  rfl

@[simp]
theorem inner_compGrad_eq_fderiv
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪compGrad F x i, v⟫_ℝ = (fderiv ℝ F x v) i := by
  rw [compGrad_def, inner_transpose_jacobianMatrix_single]

/-- When $F$ is differentiable at $x$, the inner product of `compGrad F x i` with $v$ equals the
directional Fréchet derivative of the $i$-th coordinate function $y \mapsto F(y)_i$. -/
theorem inner_compGrad_eq_fderiv_comp
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x)
    (i : Fin m) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪compGrad F x i, v⟫_ℝ = fderiv ℝ (fun y ↦ F y i) x v := by
  rw [inner_compGrad_eq_fderiv]
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ y i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i) (F x) :=
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (F x) i
  have hcomp : HasFDerivAt (fun y ↦ F y i)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i).comp (fderiv ℝ F x)) x :=
    hproj.comp x hF.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

/-- The greedy block index set
$\mathcal{J}(x) = \{i \in \{1,\dots,m\} \mid \forall j,\ \theta (F_j(x))^2 \le (F_i(x))^2\}$. -/
noncomputable def greedyBlock
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ j : Fin m, θ * (F x j) ^ 2 ≤ (F x i) ^ 2

theorem greedyBlock_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    greedyBlock F θ x =
      Finset.univ.filter fun i ↦ ∀ j : Fin m, θ * (F x j) ^ 2 ≤ (F x i) ^ 2 := by
  rfl

@[simp]
theorem mem_greedyBlock_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {θ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ greedyBlock F θ x ↔ ∀ j : Fin m, θ * (F x j) ^ 2 ≤ (F x i) ^ 2 := by
  simp [greedyBlock_def]

/-- When $\theta \le 1$ and $F(x) \neq 0$, the greedy block index set is nonempty. -/
theorem greedyBlock_nonempty_of_ne_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {θ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hθ : θ ≤ 1) (hF : F x ≠ 0) :
    (greedyBlock F θ x).Nonempty := by
  have hm : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hF
    ext i
    exact False.elim (Finset.notMem_empty i (hemp ▸ Finset.mem_univ i))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin m ↦ (F x j) ^ 2) hm
  refine ⟨i₀, mem_greedyBlock_iff.mpr fun j ↦ ?_⟩
  have hmax : (F x j) ^ 2 ≤ (F x i₀) ^ 2 := hi₀ j (Finset.mem_univ j)
  calc
    θ * (F x j) ^ 2 ≤ 1 * (F x j) ^ 2 :=
      mul_le_mul_of_nonneg_right hθ (sq_nonneg _)
    _ = (F x j) ^ 2 := one_mul _
    _ ≤ (F x i₀) ^ 2 := hmax

/-- When $\theta \le 1$ and $F(x) \neq 0$, there exists an index $i$ in the greedy block with
$F_i(x) \neq 0$. -/
theorem exists_mem_greedyBlock_ne_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {θ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hθ : θ ≤ 1) (hF : F x ≠ 0) :
    ∃ i ∈ greedyBlock F θ x, F x i ≠ 0 := by
  have hne : ∃ j : Fin m, F x j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hF
    ext j
    exact hall j
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin m ↦ (F x j) ^ 2) ⟨j₀, Finset.mem_univ j₀⟩
  refine ⟨i₀, mem_greedyBlock_iff.mpr fun j ↦ ?_, ?_⟩
  · calc
      θ * (F x j) ^ 2 ≤ 1 * (F x j) ^ 2 :=
        mul_le_mul_of_nonneg_right hθ (sq_nonneg _)
      _ = (F x j) ^ 2 := one_mul _
      _ ≤ (F x i₀) ^ 2 := hi₀ j (Finset.mem_univ j)
  · intro hzero
    have hpos : 0 < (F x j₀) ^ 2 := sq_pos_of_ne_zero hj₀
    have hle : (F x j₀) ^ 2 ≤ (F x i₀) ^ 2 := hi₀ j₀ (Finset.mem_univ j₀)
    have hzero_sq : (F x i₀) ^ 2 = 0 := by rw [hzero]; ring
    linarith

/-- When $\theta \le 1$ and $F(x) \neq 0$, the squared block residual sum over `greedyBlock F θ x`
is strictly positive. -/
theorem sum_sq_greedyBlock_pos
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {θ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hθ : θ ≤ 1) (hF : F x ≠ 0) :
    0 < ∑ i ∈ greedyBlock F θ x, (F x i) ^ 2 := by
  obtain ⟨i₀, hi₀, hne⟩ := exists_mem_greedyBlock_ne_zero hθ hF
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (F x i)) ⟨i₀, hi₀, sq_pos_of_ne_zero hne⟩

/-- Greedy residual ratio lower bound: if $0 < \theta \le 1$ and $F(x) \neq 0$, then
$\frac{1}{1 + (m - 1)\theta} \|F(x)\|^2 \le \sum_{i \in \mathcal{J}(x)} (F_i(x))^2$. -/
theorem greedyBlock_sum_sq_ge
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {θ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hF : F x ≠ 0) :
    (1 / (1 + ((m : ℝ) - 1) * θ)) * ‖F x‖ ^ 2 ≤ ∑ i ∈ greedyBlock F θ x, (F x i) ^ 2 := by
  classical
  set J := greedyBlock F θ x
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin m ↦ (F x j) ^ 2)
      ((greedyBlock_nonempty_of_ne_zero hθ_le hF).mono (Finset.subset_univ J))
  set M := (F x i₀) ^ 2
  have hi₀_mem : i₀ ∈ J := mem_greedyBlock_iff.mpr fun j ↦ by
    calc
      θ * (F x j) ^ 2 ≤ 1 * (F x j) ^ 2 :=
        mul_le_mul_of_nonneg_right hθ_le (sq_nonneg _)
      _ = (F x j) ^ 2 := one_mul _
      _ ≤ M := hi₀_max j (Finset.mem_univ j)
  have hJ_card_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨i₀, hi₀_mem⟩
  have hm_pos : 1 ≤ m := hJ_card_pos.trans (by simpa using J.card_le_univ)
  have hM_le_sum : M ≤ ∑ i ∈ J, (F x i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (F x i)) hi₀_mem
  have h_out : ∀ i ∈ Jᶜ, (F x i) ^ 2 ≤ θ * M := by
    intro i hi
    rw [Finset.mem_compl, mem_greedyBlock_iff] at hi
    push Not at hi
    obtain ⟨j, hj⟩ := hi
    exact (lt_of_lt_of_le hj
      (mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) hθ_pos.le)).le
  have hsum_out : ∑ i ∈ Jᶜ, (F x i) ^ 2 ≤ ((Jᶜ : Finset (Fin m)).card : ℝ) * (θ * M) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Jᶜ _ _ h_out
  have hcard_compl : ((Jᶜ : Finset (Fin m)).card : ℝ) ≤ (m : ℝ) - 1 := by
    have h1 : (Jᶜ : Finset (Fin m)).card = m - J.card := by simpa using Finset.card_compl J
    have h2 : m - J.card ≤ m - 1 := Nat.sub_le_sub_left hJ_card_pos m
    have h3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [Nat.cast_sub hm_pos]
    rw [h1, ← h3]
    exact Nat.cast_le.mpr h2
  have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  have hcompl_bound : ∑ i ∈ Jᶜ, (F x i) ^ 2 ≤ ((m : ℝ) - 1) * θ * ∑ i ∈ J, (F x i) ^ 2 := by
    calc
      ∑ i ∈ Jᶜ, (F x i) ^ 2 ≤ ((Jᶜ : Finset (Fin m)).card : ℝ) * (θ * M) := hsum_out
      _ ≤ ((m : ℝ) - 1) * (θ * M) :=
        mul_le_mul_of_nonneg_right hcard_compl (mul_nonneg hθ_pos.le (sq_nonneg _))
      _ = ((m : ℝ) - 1) * θ * M := by ring
      _ ≤ ((m : ℝ) - 1) * θ * ∑ i ∈ J, (F x i) ^ 2 :=
        mul_le_mul_of_nonneg_left hM_le_sum (mul_nonneg hm1_nonneg hθ_pos.le)
  have hnorm_sq : ‖F x‖ ^ 2 = ∑ i ∈ J, (F x i) ^ 2 + ∑ i ∈ Jᶜ, (F x i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    exact (Finset.sum_add_sum_compl J (fun i ↦ (F x i) ^ 2)).symm
  have hdenom_pos : 0 < 1 + ((m : ℝ) - 1) * θ := by
    linarith [mul_nonneg hm1_nonneg hθ_pos.le]
  rw [one_div_mul_eq_div, div_le_iff₀ hdenom_pos, hnorm_sq]
  linarith

end JacobianAndBlock

/-! ### 2. Hypothesis structures for the local tangential cone framework -/

section Hypotheses

variable {n m : ℕ}

/-- Local tangential cone assumptions corresponding to conditions (i)–(iii) of the standing
hypothesis: $D \subseteq \mathbb{R}^n$ is closed and bounded with $x_0 \in D$, $F$ is
differentiable on $D$, $B_{\delta_0}(x_0) \subseteq D$ with $\delta_0 > 0$, $0 \le \eta < 1/2$,
and each component $F_i$ satisfies the local tangential cone inequality on $B_{\delta_0}(x_0)$
with modulus $\eta_i \in [0, \eta]$. -/
structure LocalTangentialCone
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (δ₀ η : ℝ) : Prop where
  /-- The domain $D$ is closed. -/
  isClosed_D : IsClosed D
  /-- The domain $D$ is bounded. -/
  isBounded_D : Bornology.IsBounded D
  /-- The initial point $x_0$ belongs to $D$. -/
  x₀_mem_D : x₀ ∈ D
  /-- $F$ is differentiable on $D$. -/
  differentiableOn_D : DifferentiableOn ℝ F D
  /-- The ball radius $\delta_0$ is strictly positive. -/
  δ₀_pos : 0 < δ₀
  /-- The open ball $B_{\delta_0}(x_0)$ is contained in $D$. -/
  ball_subset_D : Metric.ball x₀ δ₀ ⊆ D
  /-- The tangential cone bound $\eta$ is nonnegative. -/
  η_nonneg : 0 ≤ η
  /-- The tangential cone bound satisfies $\eta < 1/2$. -/
  η_lt_half : η < 1 / 2
  /-- Componentwise local tangential cone condition on $B_{\delta_0}(x_0)$. -/
  tangentialCone :
    ∀ i : Fin m, ∃ ηᵢ : ℝ, 0 ≤ ηᵢ ∧ ηᵢ ≤ η ∧
      ∀ x ∈ Metric.ball x₀ δ₀, ∀ y ∈ Metric.ball x₀ δ₀,
        |F x i - F y i - (fderiv ℝ F x (x - y)) i| ≤ ηᵢ * |F x i - F y i|

/-- Near-zero existence assumption corresponding to condition (iv): there exists a root of $F$ in
$B_{\delta_0 / 4}(x_0)$. -/
structure HasNearZero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (δ₀ : ℝ) : Prop where
  /-- Existence of $x \in B_{\delta_0 / 4}(x_0)$ with $F(x) = 0$. -/
  exists_zero : ∃ x ∈ Metric.ball x₀ (δ₀ / 4), F x = 0

/-- Nonzero row-gradient assumption corresponding to condition (v): there exists a point in
$B_{\delta_0}(x_0)$ at which every component gradient $\nabla F_i(y) = F'(y)^\top e_i$ is
nonzero. -/
structure HasNonzeroRowGrad
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (δ₀ : ℝ) : Prop where
  /-- Existence of $y \in B_{\delta_0}(x_0)$ with `compGrad F y i ≠ 0` for all $i$. -/
  exists_nonzero_grad : ∃ y ∈ Metric.ball x₀ δ₀, ∀ i : Fin m, compGrad F y i ≠ 0

/-- Full standing assumptions combining `LocalTangentialCone`, `HasNearZero`, and
`HasNonzeroRowGrad`. -/
structure StandingAssumptions
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (δ₀ η : ℝ) : Prop
    extends LocalTangentialCone F D x₀ δ₀ η,
      HasNearZero F x₀ δ₀,
      HasNonzeroRowGrad F x₀ δ₀

/-- Under `LocalTangentialCone`, $F$ is differentiable at every point of $B_{\delta_0}(x_0)$. -/
theorem LocalTangentialCone.differentiableAt_of_mem_ball
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x₀ δ₀) :
    DifferentiableAt ℝ F x :=
  (h.differentiableOn_D.mono h.ball_subset_D).differentiableAt
    (Metric.isOpen_ball.mem_nhds hx)

/-- Under `LocalTangentialCone`, $F$ is continuous on $B_{\delta_0}(x_0)$. -/
theorem LocalTangentialCone.continuousOn_ball
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) :
    ContinuousOn F (Metric.ball x₀ δ₀) :=
  (h.differentiableOn_D.mono h.ball_subset_D).continuousOn

/-- Under `LocalTangentialCone`, each component satisfies the uniform tangential cone bound with
constant $\eta$ on $B_{\delta_0}(x_0)$. -/
theorem LocalTangentialCone.abs_sub_fderiv_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    (i : Fin m) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hy : y ∈ Metric.ball x₀ δ₀) :
    |F x i - F y i - (fderiv ℝ F x (x - y)) i| ≤ η * |F x i - F y i| := by
  obtain ⟨ηᵢ, _, hηᵢ_le, hcone⟩ := h.tangentialCone i
  exact (hcone x hx y hy).trans (mul_le_mul_of_nonneg_right hηᵢ_le (abs_nonneg _))

end Hypotheses

/-! ### 3. Block tangential cone estimates and counterexample -/

section BlockEstimates

variable {n m : ℕ}

private lemma sqrt_sum_sq_add_le {ι : Type*} (J : Finset ι) (u v : ι → ℝ) :
    Real.sqrt (∑ i ∈ J, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i ∈ J, (u i) ^ 2) + Real.sqrt (∑ i ∈ J, (v i) ^ 2) := by
  have hu : 0 ≤ Real.sqrt (∑ i ∈ J, (u i) ^ 2) := Real.sqrt_nonneg _
  have hv : 0 ≤ Real.sqrt (∑ i ∈ J, (v i) ^ 2) := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : ∑ i ∈ J, |u i| * |v i| ≤
      Real.sqrt (∑ i ∈ J, (u i) ^ 2) * Real.sqrt (∑ i ∈ J, (v i) ^ 2) := by
    simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt J (fun i ↦ |u i|) (fun i ↦ |v i|)
  have hpoint : ∀ i ∈ J, (u i + v i) ^ 2 ≤ (u i) ^ 2 + 2 * (|u i| * |v i|) + (v i) ^ 2 := by
    intro i _
    have hle : u i * v i ≤ |u i| * |v i| := by
      rw [← abs_mul]
      exact le_abs_self _
    nlinarith
  have hsum : ∑ i ∈ J, (u i + v i) ^ 2 ≤
      (∑ i ∈ J, (u i) ^ 2) + 2 * (∑ i ∈ J, |u i| * |v i|) + (∑ i ∈ J, (v i) ^ 2) := by
    calc
      ∑ i ∈ J, (u i + v i) ^ 2 ≤
          ∑ i ∈ J, ((u i) ^ 2 + 2 * (|u i| * |v i|) + (v i) ^ 2) :=
        Finset.sum_le_sum hpoint
      _ = (∑ i ∈ J, (u i) ^ 2) + 2 * (∑ i ∈ J, |u i| * |v i|) + (∑ i ∈ J, (v i) ^ 2) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hsq_u : (Real.sqrt (∑ i ∈ J, (u i) ^ 2)) ^ 2 = ∑ i ∈ J, (u i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hsq_v : (Real.sqrt (∑ i ∈ J, (v i) ^ 2)) ^ 2 = ∑ i ∈ J, (v i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  nlinarith

/-- Block tangential cone residual bound: under `LocalTangentialCone`, for any block
$J \subseteq \{1,\dots,m\}$ and $x, y \in B_{\delta_0}(x_0)$,
$\sum_{i \in J} (F_i(x) - F_i(y) - (F'(x)(x - y))_i)^2 \le
\eta^2 \sum_{i \in J} (F_i(x) - F_i(y))^2$. -/
theorem tangentialCone_block_residual_sq_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    (J : Finset (Fin m)) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hy : y ∈ Metric.ball x₀ δ₀) :
    ∑ i ∈ J, (F x i - F y i - (fderiv ℝ F x (x - y)) i) ^ 2 ≤
      η ^ 2 * ∑ i ∈ J, (F x i - F y i) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have habs := h.abs_sub_fderiv_le i hx hy
  have hnonneg : 0 ≤ |F x i - F y i - (fderiv ℝ F x (x - y)) i| := abs_nonneg _
  have hsq := mul_le_mul habs habs hnonneg (mul_nonneg h.η_nonneg (abs_nonneg _))
  calc
    (F x i - F y i - (fderiv ℝ F x (x - y)) i) ^ 2
      = |F x i - F y i - (fderiv ℝ F x (x - y)) i| *
          |F x i - F y i - (fderiv ℝ F x (x - y)) i| := by
        rw [← sq, sq_abs]
    _ ≤ (η * |F x i - F y i|) * (η * |F x i - F y i|) := hsq
    _ = η ^ 2 * |F x i - F y i| ^ 2 := by ring
    _ = η ^ 2 * (F x i - F y i) ^ 2 := by rw [sq_abs]

/-- Block tangential cone norm sandwich: under `LocalTangentialCone`, for any block
$J \subseteq \{1,\dots,m\}$ and $x, y \in B_{\delta_0}(x_0)$,
$\frac{1}{1+\eta} \|F'_J(x)(x - y)\|_2 \le \|F_J(x) - F_J(y)\|_2 \le
\frac{1}{1-\eta} \|F'_J(x)(x - y)\|_2$. -/
theorem tangentialCone_block_sandwich
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    (J : Finset (Fin m)) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hy : y ∈ Metric.ball x₀ δ₀) :
    (1 / (1 + η)) * Real.sqrt (∑ i ∈ J, ((fderiv ℝ F x (x - y)) i) ^ 2) ≤
        Real.sqrt (∑ i ∈ J, (F x i - F y i) ^ 2) ∧
      Real.sqrt (∑ i ∈ J, (F x i - F y i) ^ 2) ≤
        (1 / (1 - η)) * Real.sqrt (∑ i ∈ J, ((fderiv ℝ F x (x - y)) i) ^ 2) := by
  set a : Fin m → ℝ := fun i ↦ F x i - F y i
  set b : Fin m → ℝ := fun i ↦ (fderiv ℝ F x (x - y)) i
  set r : Fin m → ℝ := fun i ↦ a i - b i
  have hr_le : Real.sqrt (∑ i ∈ J, (r i) ^ 2) ≤ η * Real.sqrt (∑ i ∈ J, (a i) ^ 2) := by
    have hsq := tangentialCone_block_residual_sq_le h J hx hy
    calc
      Real.sqrt (∑ i ∈ J, (r i) ^ 2) ≤ Real.sqrt (η ^ 2 * ∑ i ∈ J, (a i) ^ 2) :=
        Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (η ^ 2) * Real.sqrt (∑ i ∈ J, (a i) ^ 2) :=
        Real.sqrt_mul (sq_nonneg η) _
      _ = η * Real.sqrt (∑ i ∈ J, (a i) ^ 2) := by
        rw [Real.sqrt_sq h.η_nonneg]
  have hb_le : Real.sqrt (∑ i ∈ J, (b i) ^ 2) ≤
      (1 + η) * Real.sqrt (∑ i ∈ J, (a i) ^ 2) := by
    have htri := sqrt_sum_sq_add_le J a (fun i ↦ -r i)
    have hb_eq : (∑ i ∈ J, (b i) ^ 2) = ∑ i ∈ J, (a i + -r i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [a, b, r]
      ring
    have hneg_r : (∑ i ∈ J, (-r i) ^ 2) = ∑ i ∈ J, (r i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hb_eq]
    rw [hneg_r] at htri
    linarith
  have ha_le : (1 - η) * Real.sqrt (∑ i ∈ J, (a i) ^ 2) ≤
      Real.sqrt (∑ i ∈ J, (b i) ^ 2) := by
    have htri := sqrt_sum_sq_add_le J b r
    have ha_eq : (∑ i ∈ J, (a i) ^ 2) = ∑ i ∈ J, (b i + r i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [a, b, r]
      ring
    rw [← ha_eq] at htri
    linarith
  have h1p : 0 < 1 + η := by linarith [h.η_nonneg]
  have h1m : 0 < 1 - η := by linarith [h.η_lt_half]
  constructor
  · rw [one_div_mul_eq_div, div_le_iff₀ h1p]
    linarith
  · rw [one_div_mul_eq_div, le_div_iff₀ h1m]
    linarith

/-- Repaired squared block lower bound: under `LocalTangentialCone`, for any block
$J \subseteq \{1,\dots,m\}$ and $x, y \in B_{\delta_0}(x_0)$,
$\frac{1}{(1 + \eta)^2} \sum_{i \in J} ((F'(x)(x - y))_i)^2 \le
\sum_{i \in J} (F_i(x) - F_i(y))^2$. -/
theorem tangentialCone_block_sq_lower_repaired
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    (J : Finset (Fin m)) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hy : y ∈ Metric.ball x₀ δ₀) :
    (1 / (1 + η) ^ 2) * (∑ i ∈ J, ((fderiv ℝ F x (x - y)) i) ^ 2) ≤
      ∑ i ∈ J, (F x i - F y i) ^ 2 := by
  set S_b := ∑ i ∈ J, ((fderiv ℝ F x (x - y)) i) ^ 2
  set S_a := ∑ i ∈ J, (F x i - F y i) ^ 2
  have hleft : (1 / (1 + η)) * Real.sqrt S_b ≤ Real.sqrt S_a :=
    (tangentialCone_block_sandwich h J hx hy).1
  have hnonneg : 0 ≤ (1 / (1 + η)) * Real.sqrt S_b := by
    have : 0 < 1 + η := by linarith [h.η_nonneg]
    positivity
  have hsq := mul_le_mul hleft hleft hnonneg (Real.sqrt_nonneg S_a)
  have hsq_b : Real.sqrt S_b * Real.sqrt S_b = S_b :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hsq_a : Real.sqrt S_a * Real.sqrt S_a = S_a :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hident : (1 / (1 + η) ^ 2) * S_b =
      ((1 / (1 + η)) * Real.sqrt S_b) * ((1 / (1 + η)) * Real.sqrt S_b) := by
    have : ((1 / (1 + η)) * Real.sqrt S_b) * ((1 / (1 + η)) * Real.sqrt S_b) =
        (1 / (1 + η)) ^ 2 * (Real.sqrt S_b * Real.sqrt S_b) := by ring
    rw [this, hsq_b, one_div_pow]
  linarith

private lemma hasFDerivAt_quad1D (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 1) ↦
        EuclideanSpace.single (0 : Fin 1) (z 0 + c * (z 0) ^ 2))
      ((1 + 2 * c * x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
  let π0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) π0 x :=
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0
  have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 * z 0)
      (x 0 • π0 + x 0 • π0) x := h0.mul h0
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2)
      (x 0 • π0 + x 0 • π0) x := by
    simpa only [sq] using hmul
  have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 + c * (z 0) ^ 2)
      (π0 + c • (x 0 • π0 + x 0 • π0)) x :=
    h0.add (hsq.const_smul c)
  let e1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) 1)
  have hcomp := e1.hasFDerivAt.comp x hquad
  have hfun : (e1 ∘ fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 + c * (z 0) ^ 2) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦
        EuclideanSpace.single (0 : Fin 1) (z 0 + c * (z 0) ^ 2) := by
    ext z i
    fin_cases i
    simp [e1]
  have hfderiv : e1.comp (π0 + c • (x 0 • π0 + x 0 • π0)) =
      (1 + 2 * c * x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v i
    fin_cases i
    simp [e1, π0]
    ring
  rwa [hfun, hfderiv] at hcomp

/-- Explicit counterexample showing that the un-squared denominator $1 / (1 + \eta^2)$ in the
block lower bound fails under `StandingAssumptions`: for $n = m = 1$,
$F(x) = x + \frac{1}{8} x^2$, $D = \overline{B}_1(0)$, $x_0 = 0$, $\delta_0 = 1$, and
$\eta = 1/3$, `StandingAssumptions F D x₀ δ₀ η` holds, yet there exist $x, y \in B_{\delta_0}(x_0)$
with $\sum_{i \in \mathrm{univ}} (F_i(x) - F_i(y))^2 <
\frac{1}{1 + \eta^2} \sum_{i \in \mathrm{univ}} ((F'(x)(x - y))_i)^2$. -/
theorem counterexample_lemma_cy_third_ineq :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ EuclideanSpace.single 0 (z 0 + (1 / 8 : ℝ) * (z 0) ^ 2)
    let D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let δ₀ : ℝ := 1
    let η : ℝ := 1 / 3
    StandingAssumptions F D x₀ δ₀ η ∧
      ∃ x ∈ Metric.ball x₀ δ₀, ∃ y ∈ Metric.ball x₀ δ₀,
        ∑ i ∈ (Finset.univ : Finset (Fin 1)), (F x i - F y i) ^ 2 <
          (1 / (1 + η ^ 2)) *
            ∑ i ∈ (Finset.univ : Finset (Fin 1)), ((fderiv ℝ F x (x - y)) i) ^ 2 := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ EuclideanSpace.single 0 (z 0 + (1 / 8 : ℝ) * (z 0) ^ 2)
  have hF0 : ∀ z : EuclideanSpace ℝ (Fin 1), F z 0 = z 0 + (1 / 8 : ℝ) * (z 0) ^ 2 := by
    intro z
    simp [F]
  have hF_deriv : ∀ z : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ F z =
        (1 + 2 * (1 / 8 : ℝ) * z 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    fun z ↦ (hasFDerivAt_quad1D (1 / 8 : ℝ) z).fderiv
  have hF_diff : Differentiable ℝ F :=
    fun z ↦ (hasFDerivAt_quad1D (1 / 8 : ℝ) z).differentiableAt
  have hnorm_1D : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := by
    intro z
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  have h_ltc : LocalTangentialCone F (Metric.closedBall 0 1) 0 1 (1 / 3) :=
    { isClosed_D := Metric.isClosed_closedBall
      isBounded_D := Metric.isBounded_closedBall
      x₀_mem_D := Metric.mem_closedBall_self (by norm_num)
      differentiableOn_D := hF_diff.differentiableOn
      δ₀_pos := by norm_num
      ball_subset_D := Metric.ball_subset_closedBall
      η_nonneg := by norm_num
      η_lt_half := by norm_num
      tangentialCone := by
        intro i
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        refine ⟨1 / 3, by norm_num, le_rfl, ?_⟩
        intro x hx y hy
        have hx_abs : |x 0| < 1 := by
          simpa [Metric.mem_ball, dist_zero_right, hnorm_1D] using hx
        have hy_abs : |y 0| < 1 := by
          simpa [Metric.mem_ball, dist_zero_right, hnorm_1D] using hy
        have hx_bounds := abs_lt.mp hx_abs
        have hy_bounds := abs_lt.mp hy_abs
        rw [hF0 x, hF0 y, hF_deriv x]
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hlhs :
            x 0 + 1 / 8 * x 0 ^ 2 - (y 0 + 1 / 8 * y 0 ^ 2) -
              (1 + 2 * (1 / 8) * x 0) * (x 0 - y 0) =
              -(1 / 8 : ℝ) * (x 0 - y 0) * (x 0 - y 0) := by ring
        have hrhs :
            x 0 + 1 / 8 * x 0 ^ 2 - (y 0 + 1 / 8 * y 0 ^ 2) =
              (x 0 - y 0) * (1 + (1 / 8 : ℝ) * (x 0 + y 0)) := by ring
        rw [hlhs, hrhs, abs_mul, abs_mul, abs_mul]
        have h1 : |-(1 / 8 : ℝ)| * |x 0 - y 0| * |x 0 - y 0| =
            ((1 / 8 : ℝ) * |x 0 - y 0|) * |x 0 - y 0| := by
          rw [abs_of_neg (by norm_num : -(1 / 8 : ℝ) < 0)]
          ring
        have h2 : (1 / 3 : ℝ) * (|x 0 - y 0| * |1 + 1 / 8 * (x 0 + y 0)|) =
            ((1 / 3 : ℝ) * |1 + 1 / 8 * (x 0 + y 0)|) * |x 0 - y 0| := by ring
        rw [h1, h2]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hdiff_le : |x 0 - y 0| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith
        have hpos_factor : 0 < 1 + (1 / 8 : ℝ) * (x 0 + y 0) := by linarith
        rw [abs_of_pos hpos_factor]
        linarith }
  have h_near : HasNearZero F 0 1 :=
    ⟨⟨0, Metric.mem_ball_self (by norm_num), by
      ext i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      simp [hF0]⟩⟩
  have h_grad : HasNonzeroRowGrad F 0 1 := by
    refine ⟨0, Metric.mem_ball_self (by norm_num), fun i ↦ ?_⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    intro hzero
    have h1 := inner_compGrad_eq_fderiv F 0 0 (EuclideanSpace.single 0 1)
    rw [hzero, inner_zero_left, hF_deriv 0] at h1
    simp at h1
  refine ⟨{ toLocalTangentialCone := h_ltc, exists_zero := h_near.exists_zero,
            exists_nonzero_grad := h_grad.exists_nonzero_grad }, ?_⟩
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (4 / 5 : ℝ)
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-(4 / 5 : ℝ))
  have hx0 : x 0 = 4 / 5 := by simp [x]
  have hy0 : y 0 = -(4 / 5) := by simp [y]
  have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hnorm_1D, hx0]
    norm_num
  have hy_mem : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hnorm_1D, hy0]
    norm_num
  refine ⟨x, hx_mem, y, hy_mem, ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hF0 x, hF0 y, hF_deriv x]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hx0, hy0]
  norm_num

end BlockEstimates

/-! ### 4. Kernel invariance and minimum-norm solution -/

section MinNormSolution

variable {n m : ℕ}

/-- Under `LocalTangentialCone`, if $x, y \in B_{\delta_0}(x_0)$ satisfy $F(x) = F(y)$, then
$x - y \in \ker(F'(x))$ and $\ker(F'(x)) = \ker(F'(y))$. -/
theorem sub_mem_ker_and_ker_eq_of_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hy : y ∈ Metric.ball x₀ δ₀)
    (hFxy : F x = F y) :
    x - y ∈ LinearMap.ker (fderiv ℝ F x).toLinearMap ∧
      LinearMap.ker (fderiv ℝ F x).toLinearMap = LinearMap.ker (fderiv ℝ F y).toLinearMap := by
  have hker_sub : x - y ∈ LinearMap.ker (fderiv ℝ F x).toLinearMap := by
    rw [LinearMap.mem_ker]
    ext i
    have habs := h.abs_sub_fderiv_le i hx hy
    rw [hFxy, sub_self, abs_zero, mul_zero, zero_sub, abs_neg] at habs
    exact abs_nonpos_iff.mp habs
  refine ⟨hker_sub, ?_⟩
  have hsubset : ∀ {u w : EuclideanSpace ℝ (Fin n)},
      u ∈ Metric.ball x₀ δ₀ → w ∈ Metric.ball x₀ δ₀ → F u = F w →
      LinearMap.ker (fderiv ℝ F u).toLinearMap ≤ LinearMap.ker (fderiv ℝ F w).toLinearMap := by
    intro u w hu hw hFuw v hv
    rw [LinearMap.mem_ker] at hv ⊢
    by_cases hv0 : v = 0
    · simp [hv0]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball u hu
    let t₀ : ℝ := r / (2 * ‖v‖)
    have ht₀_pos : 0 < t₀ := div_pos hr_pos (mul_pos zero_lt_two hv_pos)
    have hut_mem : ∀ t : ℝ, |t| ≤ t₀ → u + t • v ∈ Metric.ball x₀ δ₀ := by
      intro t ht
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h1 : |t| * ‖v‖ ≤ t₀ * ‖v‖ := mul_le_mul_of_nonneg_right ht hv_pos.le
      have h2 : t₀ * ‖v‖ = r / 2 := by
        dsimp [t₀]
        field_simp
      linarith
    ext i
    have ht1_le : |t₀ / 2| ≤ t₀ := by
      rw [abs_of_pos (half_pos ht₀_pos)]
      linarith
    have hut1 : u + (t₀ / 2) • v ∈ Metric.ball x₀ δ₀ := hut_mem (t₀ / 2) ht1_le
    have habs_u1 := h.abs_sub_fderiv_le i hu hut1
    have hlin_u1 : fderiv ℝ F u (u - (u + (t₀ / 2) • v)) = 0 := by
      have hsub : u - (u + (t₀ / 2) • v) = (-(t₀ / 2)) • v := by
        rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
      rw [hsub, map_smul, show fderiv ℝ F u v = 0 from hv, smul_zero]
    rw [hlin_u1] at habs_u1
    simp only [PiLp.zero_apply, sub_zero] at habs_u1
    have hzero_u1 : |F u i - F (u + (t₀ / 2) • v) i| = 0 := by
      nlinarith [h.η_lt_half, abs_nonneg (F u i - F (u + (t₀ / 2) • v) i)]
    have hFw_eq : F w i = F (u + (t₀ / 2) • v) i := by
      rw [← hFuw]
      exact sub_eq_zero.mp (abs_eq_zero.mp hzero_u1)
    have habs_w0 := h.abs_sub_fderiv_le i hw hu
    rw [hFuw, sub_self, abs_zero, mul_zero, zero_sub, abs_neg] at habs_w0
    have hfw0 : (fderiv ℝ F w (w - u)) i = 0 := abs_nonpos_iff.mp habs_w0
    have habs_w1 := h.abs_sub_fderiv_le i hw hut1
    rw [hFw_eq, sub_self, abs_zero, mul_zero, zero_sub, abs_neg] at habs_w1
    have hfw1 : (fderiv ℝ F w (w - (u + (t₀ / 2) • v))) i = 0 := abs_nonpos_iff.mp habs_w1
    have hsplit : w - (u + (t₀ / 2) • v) = (w - u) - (t₀ / 2) • v := sub_add_eq_sub_sub w u _
    rw [hsplit, map_sub, map_smul] at hfw1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hfw0, zero_sub, neg_eq_zero,
      mul_eq_zero] at hfw1
    rcases hfw1 with ht_zero | hfv_zero
    · exfalso; linarith [half_pos ht₀_pos]
    · exact hfv_zero
  exact le_antisymm (hsubset hx hy hFxy) (hsubset hy hx hFxy.symm)

private lemma minNorm_sol_properties
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    (hz : HasNearZero F x₀ δ₀)
    {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_ball : x_star ∈ Metric.ball x₀ δ₀)
    (hFx : F x_star = 0)
    (hmin : ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖) :
    x_star ∈ Metric.ball x₀ (δ₀ / 4) ∧
      x_star - x₀ ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ ∧
      (∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → z ≠ x_star → ‖x_star - x₀‖ < ‖z - x₀‖) ∧
      Metric.ball x_star (δ₀ / 2) ⊆ Metric.ball x₀ δ₀ := by
  obtain ⟨x_near, hx_near_ball, hFx_near⟩ := hz.exists_zero
  have hδ₀ : 0 < δ₀ := h.δ₀_pos
  have hx_near_big : x_near ∈ Metric.ball x₀ δ₀ :=
    Metric.ball_subset_ball (by linarith) hx_near_ball
  have hx_quarter : x_star ∈ Metric.ball x₀ (δ₀ / 4) := by
    rw [Metric.mem_ball, dist_eq_norm] at hx_near_ball ⊢
    exact (hmin x_near hx_near_big hFx_near).trans_lt hx_near_ball
  have hhalf_sub : Metric.ball x_star (δ₀ / 2) ⊆ Metric.ball x₀ δ₀ := by
    intro y hy
    rw [Metric.mem_ball] at hx_quarter hy ⊢
    calc
      dist y x₀ ≤ dist y x_star + dist x_star x₀ := dist_triangle y x_star x₀
      _ < δ₀ / 2 + δ₀ / 4 := add_lt_add hy hx_quarter
      _ < δ₀ := by linarith
  have horth : x_star - x₀ ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x_star hx_ball
    have hF_ray : ∀ t : ℝ, |t| * ‖v‖ < r →
        x_star + t • v ∈ Metric.ball x₀ δ₀ ∧ F (x_star + t • v) = 0 := by
      intro t ht
      have hmem : x_star + t • v ∈ Metric.ball x₀ δ₀ := by
        apply hr_sub
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact ht
      refine ⟨hmem, ?_⟩
      ext i
      have habs := h.abs_sub_fderiv_le i hx_ball hmem
      have hlin : fderiv ℝ F x_star (x_star - (x_star + t • v)) = 0 := by
        have hsub : x_star - (x_star + t • v) = (-t) • v := by
          rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
        have hv_eq : fderiv ℝ F x_star v = 0 := LinearMap.mem_ker.mp hv
        rw [hsub, map_smul, hv_eq, smul_zero]
      rw [hlin, hFx] at habs
      simp only [PiLp.zero_apply, zero_sub, abs_neg, sub_zero] at habs
      have hzero : |F (x_star + t • v) i| = 0 := by
        nlinarith [h.η_lt_half, abs_nonneg (F (x_star + t • v) i)]
      exact abs_eq_zero.mp hzero
    by_contra hinner_ne
    set p : ℝ := ⟪v, x_star - x₀⟫_ℝ
    have hp_abs : 0 < |p| := abs_pos.mpr hinner_ne
    let ε : ℝ := min (r / (2 * ‖v‖)) (|p| / ‖v‖ ^ 2)
    have hε_pos : 0 < ε :=
      lt_min (div_pos hr_pos (mul_pos zero_lt_two hv_pos)) (div_pos hp_abs (sq_pos_of_pos hv_pos))
    have hε_le1 : ε ≤ r / (2 * ‖v‖) := min_le_left _ _
    have hε_le2 : ε ≤ |p| / ‖v‖ ^ 2 := min_le_right _ _
    have hε_ray : |ε| * ‖v‖ < r := by
      rw [abs_of_pos hε_pos]
      have h1 : ε * ‖v‖ ≤ (r / (2 * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hε_le1 hv_pos.le
      have h2 : (r / (2 * ‖v‖)) * ‖v‖ = r / 2 := by field_simp
      linarith
    have hε_sq : ε * ‖v‖ ^ 2 ≤ |p| := by
      calc
        ε * ‖v‖ ^ 2 ≤ (|p| / ‖v‖ ^ 2) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hε_le2 (sq_nonneg _)
        _ = |p| := div_mul_cancel₀ |p| (ne_of_gt (sq_pos_of_pos hv_pos))
    rcases lt_or_gt_of_ne hinner_ne with hp_neg | hp_pos
    · obtain ⟨hmem, hzero⟩ := hF_ray ε hε_ray
      have hle := hmin (x_star + ε • v) hmem hzero
      have hsq : ‖x_star - x₀‖ ^ 2 ≤ ‖(x_star - x₀) + ε • v‖ ^ 2 := by
        have heq : x_star + ε • v - x₀ = (x_star - x₀) + ε • v := by abel
        rw [← heq]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos,
        real_inner_comm] at hsq
      have habs_p : |p| = -p := abs_of_neg hp_neg
      have hstep : (ε * ‖v‖) ^ 2 = ε * (ε * ‖v‖ ^ 2) := by ring
      nlinarith
    · have hnε_ray : |-ε| * ‖v‖ < r := by rw [abs_neg]; exact hε_ray
      obtain ⟨hmem, hzero⟩ := hF_ray (-ε) hnε_ray
      have hle := hmin (x_star + (-ε) • v) hmem hzero
      have hsq : ‖x_star - x₀‖ ^ 2 ≤ ‖(x_star - x₀) - ε • v‖ ^ 2 := by
        have heq : x_star + (-ε) • v - x₀ = (x_star - x₀) - ε • v := by
          rw [neg_smul]
          abel
        rw [← heq]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [norm_sub_sq_real (x_star - x₀) (ε • v), inner_smul_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos hε_pos, real_inner_comm] at hsq
      have habs_p : |p| = p := abs_of_pos hp_pos
      have hstep : (ε * ‖v‖) ^ 2 = ε * (ε * ‖v‖ ^ 2) := by ring
      nlinarith
  have hstrict : ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → z ≠ x_star → ‖x_star - x₀‖ < ‖z - x₀‖ := by
    intro z hz_ball hFz hzne
    have hdiff_ker : z - x_star ∈ LinearMap.ker (fderiv ℝ F x_star).toLinearMap := by
      have hsub := (sub_mem_ker_and_ker_eq_of_eq h hz_ball hx_ball (hFz.trans hFx.symm)).1
      have hker_eq := (sub_mem_ker_and_ker_eq_of_eq h hz_ball hx_ball (hFz.trans hFx.symm)).2
      rwa [← hker_eq]
    have hinner_zero : ⟪z - x_star, x_star - x₀⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp horth (z - x_star) hdiff_ker
    have hpyth : ‖z - x₀‖ ^ 2 = ‖z - x_star‖ ^ 2 + ‖x_star - x₀‖ ^ 2 := by
      have hsplit : z - x₀ = (z - x_star) + (x_star - x₀) := by abel
      rw [hsplit, norm_add_sq_real, hinner_zero]
      ring
    have hpos_diff : 0 < ‖z - x_star‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzne))
    have hlt_sq : ‖x_star - x₀‖ ^ 2 < ‖z - x₀‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (x_star - x₀), norm_nonneg (z - x₀)]
  exact ⟨hx_quarter, horth, hstrict, hhalf_sub⟩

/-- Existence and uniqueness of the $x_0$-minimum-norm solution in $B_{\delta_0}(x_0)$, together
with its localization in $B_{\delta_0 / 4}(x_0)$, orthogonality condition
$x_* - x_0 \in \ker(F'(x_*))^\perp$, strict minimality, and ball inclusion
$B_{\delta_0 / 2}(x_*) \subseteq B_{\delta_0}(x_0)$. -/
theorem existsUnique_minNorm_sol
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    (hz : HasNearZero F x₀ δ₀) :
    (∃! x_star : EuclideanSpace ℝ (Fin n),
      x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
        ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖) ∧
    (∀ x_star : EuclideanSpace ℝ (Fin n),
      x_star ∈ Metric.ball x₀ δ₀ → F x_star = 0 →
      (∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖) →
        x_star ∈ Metric.ball x₀ (δ₀ / 4) ∧
        x_star - x₀ ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ ∧
        (∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → z ≠ x_star → ‖x_star - x₀‖ < ‖z - x₀‖) ∧
        Metric.ball x_star (δ₀ / 2) ⊆ Metric.ball x₀ δ₀) := by
  obtain ⟨x_near, hx_near_ball, hFx_near⟩ := hz.exists_zero
  have hδ₀ : 0 < δ₀ := h.δ₀_pos
  have hr_lt : δ₀ / 4 < δ₀ := by linarith
  have hcb_sub_ball : Metric.closedBall x₀ (δ₀ / 4) ⊆ Metric.ball x₀ δ₀ :=
    Metric.closedBall_subset_ball hr_lt
  set S : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall x₀ (δ₀ / 4) ∩ F ⁻¹' {(0 : EuclideanSpace ℝ (Fin m))}
  have hS_ne : S.Nonempty := ⟨x_near, Metric.ball_subset_closedBall hx_near_ball, hFx_near⟩
  have hS_closed : IsClosed S :=
    (h.continuousOn_ball.mono hcb_sub_ball).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall isClosed_singleton
  have hS_compact : IsCompact S :=
    (isCompact_closedBall x₀ (δ₀ / 4)).of_isClosed_subset hS_closed Set.inter_subset_left
  have hcont_dist : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖) S :=
    ((continuous_id.sub continuous_const).norm).continuousOn
  obtain ⟨x_star, hx_star_S, hx_star_min⟩ := hS_compact.exists_isMinOn hS_ne hcont_dist
  have hx_star_ball : x_star ∈ Metric.ball x₀ δ₀ := hcb_sub_ball hx_star_S.1
  have hFx_star : F x_star = 0 := hx_star_S.2
  have hmin_all : ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖ := by
    intro z hz_ball hFz
    by_cases hz_cb : z ∈ Metric.closedBall x₀ (δ₀ / 4)
    · exact hx_star_min ⟨hz_cb, hFz⟩
    · have hz_gt : δ₀ / 4 < ‖z - x₀‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz_cb
        exact hz_cb
      have hx_le : ‖x_star - x₀‖ ≤ δ₀ / 4 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hx_star_S.1
      linarith
  refine ⟨⟨x_star, ⟨hx_star_ball, hFx_star, hmin_all⟩, ?_⟩,
    fun y hy_ball hFy hy_min ↦ minNorm_sol_properties h hz hy_ball hFy hy_min⟩
  intro y ⟨hy_ball, hFy, hy_min⟩
  by_contra hne
  have hstrict := (minNorm_sol_properties h hz hx_star_ball hFx_star hmin_all).2.2.1
    y hy_ball hFy hne
  have hle := hy_min x_star hx_star_ball hFx_star
  linarith

end MinNormSolution

/-! ### 5. Characterization of vanishing component gradients and counterexample -/

section ComponentGradientZero

variable {n m : ℕ}

/-- Characterization of vanishing component gradients under `LocalTangentialCone`: for each
component $i \in \{1,\dots,m\}$, $F_i$ is constant on $B_{\delta_0}(x_0)$ if and only if there
exists $y \in B_{\delta_0}(x_0)$ such that `compGrad F y i = 0`. -/
theorem exists_compGrad_eq_zero_iff_const
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (i : Fin m) :
    (∃ c : ℝ, ∀ x ∈ Metric.ball x₀ δ₀, F x i = c) ↔
      ∃ y ∈ Metric.ball x₀ δ₀, compGrad F y i = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have hx₀_ball : x₀ ∈ Metric.ball x₀ δ₀ := Metric.mem_ball_self h.δ₀_pos
    refine ⟨x₀, hx₀_ball, ?_⟩
    apply ext_inner_right ℝ
    intro v
    rw [inner_zero_left, inner_compGrad_eq_fderiv_comp (h.differentiableAt_of_mem_ball hx₀_ball)]
    have hev : (fun y ↦ F y i) =ᶠ[nhds x₀] fun _ ↦ c := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with y hy
      exact hc y hy
    have hfderiv : HasFDerivAt (fun y ↦ F y i)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x₀ :=
      (hasFDerivAt_const c x₀).congr_of_eventuallyEq hev
    rw [hfderiv.fderiv]
    simp
  · rintro ⟨y, hy_ball, hy_grad⟩
    refine ⟨F y i, fun x hx_ball ↦ ?_⟩
    have habs := h.abs_sub_fderiv_le i hy_ball hx_ball
    have hfderiv_zero : (fderiv ℝ F y (y - x)) i = 0 := by
      rw [← inner_compGrad_eq_fderiv, hy_grad, inner_zero_left]
    rw [hfderiv_zero, sub_zero] at habs
    have hzero : |F y i - F x i| = 0 := by
      nlinarith [h.η_lt_half, abs_nonneg (F y i - F x i)]
    exact (sub_eq_zero.mp (abs_eq_zero.mp hzero)).symm

/-- Under `LocalTangentialCone` together with `HasNearZero`, for each component
$i \in \{1,\dots,m\}$, $F_i(x) = 0$ for all $x \in B_{\delta_0}(x_0)$ if and only if there exists
$y \in B_{\delta_0}(x_0)$ such that `compGrad F y i = 0`. -/
theorem exists_compGrad_eq_zero_iff_zero_of_hasNearZero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    (hz : HasNearZero F x₀ δ₀) (i : Fin m) :
    (∀ x ∈ Metric.ball x₀ δ₀, F x i = 0) ↔
      ∃ y ∈ Metric.ball x₀ δ₀, compGrad F y i = 0 := by
  rw [← exists_compGrad_eq_zero_iff_const h i]
  constructor
  · intro hall
    exact ⟨0, hall⟩
  · rintro ⟨c, hc⟩ x hx
    obtain ⟨z, hz_quarter, hFz⟩ := hz.exists_zero
    have hz_ball : z ∈ Metric.ball x₀ δ₀ :=
      Metric.ball_subset_ball (by linarith [h.δ₀_pos]) hz_quarter
    have hc0 : c = 0 := by
      have h1 := hc z hz_ball
      rw [hFz] at h1
      simpa using h1.symm
    rw [hc x hx, hc0]

/-- Explicit counterexample showing that under `LocalTangentialCone` alone (without
`HasNearZero`), vanishing of `compGrad F y i` does not imply $F_i \equiv 0$: for $n = m = 1$,
$F(x) = 1$, $D = \overline{B}_1(0)$, $x_0 = 0$, $\delta_0 = 1/2$, and $\eta = 1/4$,
`LocalTangentialCone F D x₀ δ₀ η` holds and `compGrad F x₀ 0 = 0`, yet $F(x_0)_0 = 1 \neq 0$. -/
theorem counterexample_lemma_as_odd :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let δ₀ : ℝ := 1 / 2
    let η : ℝ := 1 / 4
    LocalTangentialCone F D x₀ δ₀ η ∧
      x₀ ∈ Metric.ball x₀ δ₀ ∧
      compGrad F x₀ 0 = 0 ∧
      F x₀ 0 ≠ 0 := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ EuclideanSpace.single 0 1
  have hF_deriv : ∀ z : EuclideanSpace ℝ (Fin 1), fderiv ℝ F z = 0 :=
    fun z ↦ (hasFDerivAt_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) z).fderiv
  have h_ltc : LocalTangentialCone F (Metric.closedBall 0 1) 0 (1 / 2) (1 / 4) :=
    { isClosed_D := Metric.isClosed_closedBall
      isBounded_D := Metric.isBounded_closedBall
      x₀_mem_D := Metric.mem_closedBall_self (by norm_num)
      differentiableOn_D := (differentiable_const _).differentiableOn
      δ₀_pos := by norm_num
      ball_subset_D :=
        (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
          Metric.ball_subset_closedBall
      η_nonneg := by norm_num
      η_lt_half := by norm_num
      tangentialCone := fun i ↦ ⟨0, le_rfl, by norm_num, fun x _ y _ ↦ by
        rw [hF_deriv x]
        dsimp [F]
        simp⟩ }
  refine ⟨h_ltc, Metric.mem_ball_self (by norm_num), ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro v
    rw [inner_zero_left, inner_compGrad_eq_fderiv, hF_deriv 0]
    simp
  · simp

/-- Under `StandingAssumptions`, every component gradient `compGrad F x i` is nonzero at every
point $x \in B_{\delta_0}(x_0)$. -/
theorem compGrad_ne_zero_of_standingAssumptions
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x₀ δ₀) (i : Fin m) :
    compGrad F x i ≠ 0 := by
  intro hzero
  obtain ⟨c, hc⟩ :=
    (exists_compGrad_eq_zero_iff_const h.toLocalTangentialCone i).mpr ⟨x, hx, hzero⟩
  obtain ⟨y, hy_ball, hy_ne⟩ := h.exists_nonzero_grad
  apply hy_ne i
  apply ext_inner_right ℝ
  intro v
  rw [inner_zero_left,
    inner_compGrad_eq_fderiv_comp (h.toLocalTangentialCone.differentiableAt_of_mem_ball hy_ball)]
  have hev : (fun z ↦ F z i) =ᶠ[nhds y] fun _ ↦ c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
    exact hc z hz
  rw [((hasFDerivAt_const c y).congr_of_eventuallyEq hev).fderiv]
  simp

end ComponentGradientZero

/-! ### 6. Block residual-weighted gradient and computability nonvanishing -/

section Computability

variable {n m : ℕ}

/-- The block residual-weighted gradient vector
$(F'_J(x))^\top F_J(x) = \sum_{i \in J} F_i(x) \nabla F_i(x)$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def blockGrad
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ J, (F x i) • compGrad F x i

theorem blockGrad_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    blockGrad F J x = ∑ i ∈ J, (F x i) • compGrad F x i := by
  rfl

@[simp]
theorem inner_blockGrad_eq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪blockGrad F J x, v⟫_ℝ = ∑ i ∈ J, F x i * (fderiv ℝ F x v) i := by
  rw [blockGrad_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_compGrad_eq_fderiv]
  simp

/-- For any block $J$, `blockGrad F J x` belongs to the orthogonal complement
$(\ker F'(x))^\perp$. -/
theorem blockGrad_mem_orthogonal_ker
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    blockGrad F J x ∈ (LinearMap.ker (fderiv ℝ F x).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro v hv
  rw [inner_blockGrad_eq]
  have hv0 : fderiv ℝ F x v = 0 := LinearMap.mem_ker.mp hv
  rw [hv0]
  simp

/-- Computability nonvanishing: under `LocalTangentialCone` and `HasNearZero`, if $\theta \le 1$,
$x \in B_{\delta_0}(x_0)$, and $F(x) \neq 0$, then the greedy block gradient
`blockGrad F (greedyBlock F θ x) x` is nonzero (and its squared norm is nonzero). -/
theorem blockGrad_ne_zero_of_ne_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η θ : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    (hz : HasNearZero F x₀ δ₀)
    (hθ : θ ≤ 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hFx : F x ≠ 0) :
    blockGrad F (greedyBlock F θ x) x ≠ 0 ∧
      ‖blockGrad F (greedyBlock F θ x) x‖ ^ 2 ≠ 0 := by
  obtain ⟨z, hz_quarter, hFz⟩ := hz.exists_zero
  have hz_ball : z ∈ Metric.ball x₀ δ₀ :=
    Metric.ball_subset_ball (by linarith [h.δ₀_pos]) hz_quarter
  set J := greedyBlock F θ x
  have hsum_pos : 0 < ∑ i ∈ J, (F x i) ^ 2 := sum_sq_greedyBlock_pos hθ hFx
  have hinner_ge : (1 - η) * ∑ i ∈ J, (F x i) ^ 2 ≤ ⟪blockGrad F J x, x - z⟫_ℝ := by
    rw [inner_blockGrad_eq]
    have hpoint : ∀ i ∈ J, (1 - η) * (F x i) ^ 2 ≤ F x i * (fderiv ℝ F x (x - z)) i := by
      intro i _
      have habs := h.abs_sub_fderiv_le i hx hz_ball
      rw [hFz] at habs
      simp only [PiLp.zero_apply, sub_zero] at habs
      -- |F x i - b| ≤ η |F x i|, so F x i * (F x i - b) ≤ |F x i| * |F x i - b| ≤ η * (F x i)^2!
      set a := F x i
      set b := (fderiv ℝ F x (x - z)) i
      have hmul1 : a * (a - b) ≤ |a| * |a - b| := by
        rw [← abs_mul]
        exact le_abs_self _
      have hmul2 : |a| * |a - b| ≤ |a| * (η * |a|) :=
        mul_le_mul_of_nonneg_left habs (abs_nonneg a)
      have hsq : |a| * (η * |a|) = η * a ^ 2 := by
        calc
          |a| * (η * |a|) = η * |a| ^ 2 := by ring
          _ = η * a ^ 2 := by rw [sq_abs]
      nlinarith
    calc
      (1 - η) * ∑ i ∈ J, (F x i) ^ 2 = ∑ i ∈ J, (1 - η) * (F x i) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ J, F x i * (fderiv ℝ F x (x - z)) i := Finset.sum_le_sum hpoint
  have h1m : 0 < 1 - η := by linarith [h.η_lt_half]
  have hinner_pos : 0 < ⟪blockGrad F J x, x - z⟫_ℝ :=
    lt_of_lt_of_le (mul_pos h1m hsum_pos) hinner_ge
  have hbg_ne : blockGrad F J x ≠ 0 := by
    intro hzero
    rw [hzero, inner_zero_left] at hinner_pos
    exact lt_irrefl 0 hinner_pos
  exact ⟨hbg_ne, pow_ne_zero 2 (norm_ne_zero_iff.mpr hbg_ne)⟩

/-- Computability nonvanishing specialized to `StandingAssumptions`. -/
theorem StandingAssumptions.blockGrad_ne_zero_of_ne_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η θ : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hθ : θ ≤ 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hFx : F x ≠ 0) :
    blockGrad F (greedyBlock F θ x) x ≠ 0 ∧
      ‖blockGrad F (greedyBlock F θ x) x‖ ^ 2 ≠ 0 :=
  NonlinearKaczmarz.blockGrad_ne_zero_of_ne_zero h.toLocalTangentialCone h.toHasNearZero hθ hx hFx

end Computability

end NonlinearKaczmarz

end Papers.arxiv_2603_26381
