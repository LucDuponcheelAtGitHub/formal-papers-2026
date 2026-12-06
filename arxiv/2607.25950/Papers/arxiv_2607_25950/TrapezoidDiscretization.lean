module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christopher W. Curtis and David M. Bortz,
"Weak-form Extended Dynamic Mode Decomposition", arXiv:2607.25950 (v1),
https://arxiv.org/abs/2607.25950. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Papers.arxiv_2607_25950.WeakKoopman

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Trapezoid Rule Quadrature Discretization of WEDMD Matrices

This module formalizes the Trapezoid Rule quadrature discretization of the Weak-form Extended
Dynamic Mode Decomposition (WEDMD) Gram and derivative matrices from Section 2 (ll. 114–143) of
Christopher W. Curtis and David M. Bortz, *Weak-form Extended Dynamic Mode Decomposition*
(`arXiv:2607.25950v1`):

1. **Composite Trapezoid Rule weights and discrete matrices**: endpoint-halved quadrature weights
   `trapezoidWeight` on `Fin (N + 1)` (totalized to $0$ on the zero-panel grid $N = 0$), discrete
   test-function and derivative matrices `wedmdDiscretePsi` ($\boldsymbol{\Psi}_d$) and
   `wedmdDiscretePsiDeriv` ($\dot{\boldsymbol{\Psi}}_d$), sampled dictionary matrix
   `wedmdDataTheta` ($\boldsymbol{\Theta}_d$), and matrix-product factorizations
   $\mathbf{G}_d = \boldsymbol{\Psi}_d \boldsymbol{\Theta}_d$ (`wedmdDiscreteGram_eq_mul`) and
   $\mathbf{D}_d = \dot{\boldsymbol{\Psi}}_d \boldsymbol{\Theta}_d$ (`wedmdDiscreteDeriv_eq_mul`).
2. **Bridge to `intervalIntegral.compositeTrapezoidal` and $O(\delta t^2)$ error control**:
   exact identification of `wedmdDiscreteGram` and `wedmdDiscreteDeriv` on sampled real
   trajectories $y_j = y(j\,\delta t)$ with `intervalIntegral.compositeTrapezoidal` over
   $[0, N\,\delta t]$, together with $O(\delta t^2)$ continuous-to-discrete quadrature error bounds
   (`abs_wedmdGramMatrix_sub_wedmdDiscreteGram_le`,
   `abs_wedmdDerivMatrix_sub_wedmdDiscreteDeriv_le`).
3. **Interior-grid reduction**: exact reduction of the composite Trapezoid Rule sum to the interior
   sum $\delta t \sum_{0 < j < N} \psi_k(j\,\delta t)\,\theta_l(y_j)$ when the test functions (or
   their derivatives, or closed supports `tsupport (ψ k) ⊆ Ioo 0 (N * dt)`) vanish at the endpoints
   $t_0 = 0$ and $t_N = N\,\delta t$.

## Main declarations

- `trapezoidWeight`, `trapezoidWeight_zero_panels`, `trapezoidWeight_zero_of_pos`,
  `trapezoidWeight_last_of_pos`, `trapezoidWeight_eq_one_of_interior`, `trapezoidWeight_nonneg`,
  `trapezoidWeight_pos`.
- `wedmdDiscretePsi`, `wedmdDiscretePsiDeriv`, `wedmdDataTheta`, `wedmdDiscreteGram`,
  `wedmdDiscreteDeriv`, `wedmdDiscreteGram_eq_mul`, `wedmdDiscreteDeriv_eq_mul`,
  `wedmdDiscreteGram_zero_panels`, `wedmdDiscreteDeriv_zero_panels`.
- `wedmdDiscreteGram_sampled_eq_compositeTrapezoidal`,
  `wedmdDiscreteDeriv_sampled_eq_compositeTrapezoidal`,
  `abs_wedmdGramMatrix_sub_wedmdDiscreteGram_le`,
  `abs_wedmdDerivMatrix_sub_wedmdDiscreteDeriv_le`.
- `wedmdDiscreteGram_apply_eq_interior_sum`, `wedmdDiscreteDeriv_apply_eq_interior_sum`,
  `wedmdDiscreteGram_and_deriv_eq_interior_sum_of_tsupport_subset`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.25950v1`):
- Section 2, Trapezoid Rule discretization $\mathbf{G} = \boldsymbol{\Psi}_d \boldsymbol{\Theta}_d$,
  $\mathbf{D} = \dot{\boldsymbol{\Psi}}_d \boldsymbol{\Theta}_d$, $O(\delta t^2)$ quadrature error
  bound, and interior sum $\delta t \sum_{j=1}^{N_T - 1}$ (ll. 114–143): `trapezoidWeight`,
  `wedmdDiscretePsi`, `wedmdDiscretePsiDeriv`, `wedmdDataTheta`, `wedmdDiscreteGram`,
  `wedmdDiscreteDeriv`, `wedmdDiscreteGram_eq_mul`, `wedmdDiscreteDeriv_eq_mul`,
  `wedmdDiscreteGram_sampled_eq_compositeTrapezoidal`,
  `wedmdDiscreteDeriv_sampled_eq_compositeTrapezoidal`,
  `abs_wedmdGramMatrix_sub_wedmdDiscreteGram_le`, `abs_wedmdDerivMatrix_sub_wedmdDiscreteDeriv_le`,
  `wedmdDiscreteGram_apply_eq_interior_sum`, `wedmdDiscreteDeriv_apply_eq_interior_sum`,
  `wedmdDiscreteGram_and_deriv_eq_interior_sum_of_tsupport_subset`.
-/

public section

namespace Papers.arxiv_2607_25950

open MeasureTheory Set
open scoped Matrix

section TrapezoidDiscretization

/-- Composite Trapezoid Rule weight on `Fin (N + 1)`: equal to $0$ on the degenerate zero-panel
grid $N = 0$, equal to $1/2$ at the endpoints $j = 0$ and $j = N$ when $0 < N$, and equal to $1$ at
all interior grid indices $0 < j < N$. -/
@[nolint defsWithUnderscore]
noncomputable def trapezoidWeight (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if N = 0 then 0 else if (j : ℕ) = 0 ∨ (j : ℕ) = N then 1 / 2 else 1

lemma trapezoidWeight_def (N : ℕ) (j : Fin (N + 1)) :
    trapezoidWeight N j =
      if N = 0 then 0 else if (j : ℕ) = 0 ∨ (j : ℕ) = N then 1 / 2 else 1 := by rfl

@[simp, grind =] lemma trapezoidWeight_zero_panels (j : Fin 1) : trapezoidWeight 0 j = 0 := by rfl

/-- At $j = 0$ for $0 < N$, the Trapezoid Rule weight equals $1/2$. -/
lemma trapezoidWeight_zero_of_pos {N : ℕ} (hN : 0 < N) : trapezoidWeight N 0 = 1 / 2 := by
  simp [trapezoidWeight, hN.ne']

/-- At $j = N$ for $0 < N$, the Trapezoid Rule weight equals $1/2$. -/
lemma trapezoidWeight_last_of_pos {N : ℕ} (hN : 0 < N) :
    trapezoidWeight N (Fin.last N) = 1 / 2 := by
  simp [trapezoidWeight, hN.ne']

/-- At every strictly interior grid point $0 < j < N$, the Trapezoid Rule weight equals $1$. -/
lemma trapezoidWeight_eq_one_of_interior {N : ℕ} {j : Fin (N + 1)}
    (h0 : 0 < (j : ℕ)) (hN : (j : ℕ) < N) : trapezoidWeight N j = 1 := by
  rw [trapezoidWeight_def]
  simp [show N ≠ 0 by omega, show (j : ℕ) ≠ 0 by omega, show (j : ℕ) ≠ N by omega]

/-- Every Trapezoid Rule weight on `Fin (N + 1)` is nonnegative for all $N \in \mathbb{N}$. -/
lemma trapezoidWeight_nonneg (N : ℕ) (j : Fin (N + 1)) : 0 ≤ trapezoidWeight N j := by
  rw [trapezoidWeight_def]
  split_ifs <;> norm_num

/-- For $0 < N$, every Trapezoid Rule weight on `Fin (N + 1)` is strictly positive. -/
lemma trapezoidWeight_pos {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) : 0 < trapezoidWeight N j := by
  rw [trapezoidWeight_def]
  simp only [hN.ne', ↓reduceIte]
  split_ifs <;> norm_num

/-- Trapezoid-weighted discrete test-function matrix $\Psi_d$ on the grid $t_j = j\,\delta t$
for $j \in \mathrm{Fin}(N + 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdDiscretePsi {κ : Type*} (N : ℕ) (dt : ℝ) (ψ : κ → ℝ → ℝ) :
    Matrix κ (Fin (N + 1)) ℝ :=
  Matrix.of fun k j ↦ dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt)

lemma wedmdDiscretePsi_def {κ : Type*} (N : ℕ) (dt : ℝ) (ψ : κ → ℝ → ℝ) :
    wedmdDiscretePsi N dt ψ =
      Matrix.of fun k j ↦ dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt) := by rfl

@[simp, grind =] lemma wedmdDiscretePsi_apply {κ : Type*} (N : ℕ) (dt : ℝ) (ψ : κ → ℝ → ℝ)
    (k : κ) (j : Fin (N + 1)) :
    wedmdDiscretePsi N dt ψ k j = dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt) := by rfl

/-- Trapezoid-weighted discrete test-derivative matrix $\dot{\Psi}_d$ on the uniform grid
$t_j = j\,\delta t$ for $j \in \mathrm{Fin}(N + 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdDiscretePsiDeriv {κ : Type*} (N : ℕ) (dt : ℝ) (ψ : κ → ℝ → ℝ) :
    Matrix κ (Fin (N + 1)) ℝ :=
  Matrix.of fun k j ↦ dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt)

lemma wedmdDiscretePsiDeriv_def {κ : Type*} (N : ℕ) (dt : ℝ) (ψ : κ → ℝ → ℝ) :
    wedmdDiscretePsiDeriv N dt ψ =
      Matrix.of fun k j ↦ dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt) := by rfl

@[simp, grind =] lemma wedmdDiscretePsiDeriv_apply {κ : Type*} (N : ℕ) (dt : ℝ) (ψ : κ → ℝ → ℝ)
    (k : κ) (j : Fin (N + 1)) :
    wedmdDiscretePsiDeriv N dt ψ k j =
      dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt) := by rfl

/-- Sampled dictionary matrix $\Theta_d$ with entries $(\Theta_d)_{j l} = \theta_l(y_j)$ for sampled
trajectory states `yData : Fin (N + 1) → E`. -/
@[nolint defsWithUnderscore]
def wedmdDataTheta {E η 𝕜 : Type*} (N : ℕ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) :
    Matrix (Fin (N + 1)) η 𝕜 :=
  Matrix.of fun j l ↦ θ (yData j) l

lemma wedmdDataTheta_def {E η 𝕜 : Type*} (N : ℕ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) :
    wedmdDataTheta N θ yData = Matrix.of fun j l ↦ θ (yData j) l := by rfl

@[simp, grind =] lemma wedmdDataTheta_apply {E η 𝕜 : Type*} (N : ℕ) (θ : E → η → 𝕜)
    (yData : Fin (N + 1) → E) (j : Fin (N + 1)) (l : η) :
    wedmdDataTheta N θ yData j l = θ (yData j) l := by rfl

/-- Discretized WEDMD Gram matrix obtained by applying the composite Trapezoid Rule on
$t_j = j\,\delta t$ ($0 \le j \le N$) to $\int_0^{N\,\delta t} \psi_k(t)\,\theta_l(y(t))\,dt$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdDiscreteGram {E κ η 𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) : Matrix κ η 𝕜 :=
  Matrix.of fun k l ↦
    ∑ j : Fin (N + 1), (dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt)) • θ (yData j) l

lemma wedmdDiscreteGram_def {E κ η 𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) :
    wedmdDiscreteGram N dt ψ θ yData = Matrix.of fun k l ↦
      ∑ j : Fin (N + 1), (dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt)) • θ (yData j) l := by rfl

@[simp, grind =] lemma wedmdDiscreteGram_apply {E κ η 𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) (k : κ) (l : η) :
    wedmdDiscreteGram N dt ψ θ yData k l =
      ∑ j : Fin (N + 1), (dt * trapezoidWeight N j * ψ k ((j : ℝ) * dt)) • θ (yData j) l := by rfl

/-- Discretized WEDMD derivative matrix obtained by applying the composite Trapezoid Rule on
$t_j = j\,\delta t$ ($0 \le j \le N$) to
$\int_0^{N\,\delta t} \dot{\psi}_k(t)\,\theta_l(y(t))\,dt$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdDiscreteDeriv {E κ η 𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) : Matrix κ η 𝕜 :=
  Matrix.of fun k l ↦
    ∑ j : Fin (N + 1), (dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt)) • θ (yData j) l

lemma wedmdDiscreteDeriv_def {E κ η 𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) :
    wedmdDiscreteDeriv N dt ψ θ yData = Matrix.of fun k l ↦ ∑ j : Fin (N + 1),
      (dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt)) • θ (yData j) l := by rfl

@[simp, grind =] lemma wedmdDiscreteDeriv_apply {E κ η 𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) (k : κ) (l : η) :
    wedmdDiscreteDeriv N dt ψ θ yData k l =
      ∑ j : Fin (N + 1),
        (dt * trapezoidWeight N j * deriv (ψ k) ((j : ℝ) * dt)) • θ (yData j) l := by
  rfl

/-- **Matrix-product factorization of the discrete Gram matrix** ($G_d = \Psi_d \Theta_d$). -/
theorem wedmdDiscreteGram_eq_mul {E κ η 𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) :
    wedmdDiscreteGram N dt ψ θ yData =
      (wedmdDiscretePsi N dt ψ).map (algebraMap ℝ 𝕜) * wedmdDataTheta N θ yData := by
  ext k l
  simp only [wedmdDiscreteGram_apply, Matrix.mul_apply, Matrix.map_apply, wedmdDiscretePsi_apply,
    wedmdDataTheta_apply, Algebra.smul_def]

/-- Real-valued factorization `wedmdDiscreteGram = wedmdDiscretePsi * wedmdDataTheta`. -/
theorem wedmdDiscreteGram_eq_mul_real {E κ η : Type*} (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → ℝ) (yData : Fin (N + 1) → E) :
    wedmdDiscreteGram N dt ψ θ yData = wedmdDiscretePsi N dt ψ * wedmdDataTheta N θ yData := by
  ext k l
  simp only [wedmdDiscreteGram_apply, Matrix.mul_apply, wedmdDiscretePsi_apply,
    wedmdDataTheta_apply, smul_eq_mul]

/-- **Matrix-product factorization of the discrete derivative matrix**
($D_d = \dot{\Psi}_d \Theta_d$). -/
theorem wedmdDiscreteDeriv_eq_mul {E κ η 𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) :
    wedmdDiscreteDeriv N dt ψ θ yData =
      (wedmdDiscretePsiDeriv N dt ψ).map (algebraMap ℝ 𝕜) * wedmdDataTheta N θ yData := by
  ext k l
  simp only [wedmdDiscreteDeriv_apply, Matrix.mul_apply, Matrix.map_apply,
    wedmdDiscretePsiDeriv_apply, wedmdDataTheta_apply, Algebra.smul_def]

/-- Real-valued factorization `wedmdDiscreteDeriv = wedmdDiscretePsiDeriv * wedmdDataTheta`. -/
theorem wedmdDiscreteDeriv_eq_mul_real {E κ η : Type*} (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → ℝ) (yData : Fin (N + 1) → E) :
    wedmdDiscreteDeriv N dt ψ θ yData =
      wedmdDiscretePsiDeriv N dt ψ * wedmdDataTheta N θ yData := by
  ext k l
  simp only [wedmdDiscreteDeriv_apply, Matrix.mul_apply, wedmdDiscretePsiDeriv_apply,
    wedmdDataTheta_apply, smul_eq_mul]

@[simp] theorem wedmdDiscreteGram_zero_panels {E κ η 𝕜 : Type*} [RCLike 𝕜] (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin 1 → E) :
    wedmdDiscreteGram 0 dt ψ θ yData = 0 := by
  ext k l; simp

@[simp] theorem wedmdDiscreteDeriv_zero_panels {E κ η 𝕜 : Type*} [RCLike 𝕜] (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin 1 → E) :
    wedmdDiscreteDeriv 0 dt ψ θ yData = 0 := by
  ext k l; simp

private lemma sum_trapezoidWeight_eq_compositeTrapezoidal (N : ℕ) (dt : ℝ) (g : ℝ → ℝ) :
    (∑ j : Fin (N + 1), dt * trapezoidWeight N j * g ((j : ℝ) * dt)) =
      intervalIntegral.compositeTrapezoidal g 0 ((N : ℝ) * dt) N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have hN0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hstep : intervalIntegral.trapezoidalStep 0 (((m + 1 : ℕ) : ℝ) * dt) (m + 1) = dt := by
      rw [intervalIntegral.trapezoidalStep_def, sub_zero, mul_div_cancel_left₀ _ hN0]
    rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico g 0 _ (Nat.succ_ne_zero m), hstep,
      Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hc0 : ((0 : Fin (m + 1)).castSucc : Fin (m + 2)) = 0 := by rfl
    rw [hc0, trapezoidWeight_zero_of_pos (Nat.succ_pos m),
      trapezoidWeight_last_of_pos (Nat.succ_pos m)]
    have hmid : (∑ i : Fin m,
        dt * trapezoidWeight (m + 1) i.succ.castSucc * g ((i.succ.castSucc : ℝ) * dt)) =
        dt * ∑ k ∈ Finset.Ico 1 (m + 1),
          g (intervalIntegral.trapezoidalNode 0 (((m + 1 : ℕ) : ℝ) * dt) (m + 1) k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (i : Fin m) _ ↦ (i : ℕ) + 1) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_Ico.mpr ⟨by omega, Nat.succ_lt_succ i.isLt⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by omega)
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hkm⟩
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
      · intro i _
        have hint : trapezoidWeight (m + 1) i.succ.castSucc = 1 :=
          trapezoidWeight_eq_one_of_interior
            (by simp [Fin.val_castSucc]) (by simp [Fin.val_castSucc])
        rw [hint, mul_one, intervalIntegral.trapezoidalNode_def, hstep, zero_add]
        simp [Fin.val_castSucc]
    rw [hmid]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_mul, Fin.val_last]
    ring

/-- **Exact bridge from `wedmdDiscreteGram` to `intervalIntegral.compositeTrapezoidal`** on sampled
real trajectories $y_j = y(j\,\delta t)$ over $[0, N\,\delta t]$. -/
theorem wedmdDiscreteGram_sampled_eq_compositeTrapezoidal {E κ η : Type*} (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → ℝ) (y : ℝ → E) (k : κ) (l : η) :
    wedmdDiscreteGram N dt ψ θ (fun j ↦ y ((j : ℝ) * dt)) k l =
      intervalIntegral.compositeTrapezoidal (fun t ↦ ψ k t * θ (y t) l) 0 ((N : ℝ) * dt) N := by
  simpa only [wedmdDiscreteGram_apply, smul_eq_mul, mul_assoc] using
    sum_trapezoidWeight_eq_compositeTrapezoidal N dt (fun t ↦ ψ k t * θ (y t) l)

/-- **Exact bridge from `wedmdDiscreteDeriv` to `intervalIntegral.compositeTrapezoidal`** on sampled
real trajectories $y_j = y(j\,\delta t)$ over $[0, N\,\delta t]$. -/
theorem wedmdDiscreteDeriv_sampled_eq_compositeTrapezoidal {E κ η : Type*} (N : ℕ) (dt : ℝ)
    (ψ : κ → ℝ → ℝ) (θ : E → η → ℝ) (y : ℝ → E) (k : κ) (l : η) :
    wedmdDiscreteDeriv N dt ψ θ (fun j ↦ y ((j : ℝ) * dt)) k l =
      intervalIntegral.compositeTrapezoidal (fun t ↦ deriv (ψ k) t * θ (y t) l) 0
        ((N : ℝ) * dt) N := by
  simpa only [wedmdDiscreteDeriv_apply, smul_eq_mul, mul_assoc] using
    sum_trapezoidWeight_eq_compositeTrapezoidal N dt (fun t ↦ deriv (ψ k) t * θ (y t) l)

/-- **$O(\delta t^2)$ Trapezoid Rule quadrature error bound for `wedmdDiscreteGram`**
(`main.tex` l. 124): if $0 < N$, $0 \le \delta t$, and $g(t) = \psi_k(t)\,\theta_l(y(t))$ has
second derivative bounded by $M$ on $[0, N\,\delta t]$, then
$|G_{kl} - (G_d)_{kl}| \le M (N\,\delta t)\,\delta t^2 / 12$. -/
theorem abs_wedmdGramMatrix_sub_wedmdDiscreteGram_le {E κ η : Type*} {N : ℕ} (hN : 0 < N)
    {dt M : ℝ} (hdt : 0 ≤ dt) (ψ : κ → ℝ → ℝ) (θ : E → η → ℝ) (y : ℝ → E) (k : κ) (l : η)
    {g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) * dt), HasDerivAt (fun s ↦ ψ k s * θ (y s) l) (g' t) t)
    (hg' : ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) * dt), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' volume 0 ((N : ℝ) * dt))
    (hM : ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) * dt), |g'' t| ≤ M) :
    |wedmdGramMatrix ((N : ℝ) * dt) ψ θ y k l -
        wedmdDiscreteGram N dt ψ θ (fun j ↦ y ((j : ℝ) * dt)) k l| ≤
      M * ((N : ℝ) * dt) * dt ^ 2 / 12 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [wedmdGramMatrix_apply_real, wedmdDiscreteGram_sampled_eq_compositeTrapezoidal]
  exact (intervalIntegral.abs_integral_sub_compositeTrapezoidal_le
    (mul_nonneg (Nat.cast_nonneg N) hdt) hN hg hg' hg'' hM).trans_eq
    (by field_simp [hN0]; ring)

/-- **$O(\delta t^2)$ Trapezoid Rule quadrature error bound for `wedmdDiscreteDeriv`**
(`main.tex` l. 124): if $0 < N$, $0 \le \delta t$, and $g(t) = \dot{\psi}_k(t)\,\theta_l(y(t))$
has second derivative bounded by $M$ on $[0, N\,\delta t]$, then
$|D_{kl} - (D_d)_{kl}| \le M (N\,\delta t)\,\delta t^2 / 12$. -/
theorem abs_wedmdDerivMatrix_sub_wedmdDiscreteDeriv_le {E κ η : Type*} {N : ℕ} (hN : 0 < N)
    {dt M : ℝ} (hdt : 0 ≤ dt) (ψ : κ → ℝ → ℝ) (θ : E → η → ℝ) (y : ℝ → E) (k : κ) (l : η)
    {g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) * dt),
      HasDerivAt (fun s ↦ deriv (ψ k) s * θ (y s) l) (g' t) t)
    (hg' : ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) * dt), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' volume 0 ((N : ℝ) * dt))
    (hM : ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) * dt), |g'' t| ≤ M) :
    |wedmdDerivMatrix ((N : ℝ) * dt) ψ θ y k l -
        wedmdDiscreteDeriv N dt ψ θ (fun j ↦ y ((j : ℝ) * dt)) k l| ≤
      M * ((N : ℝ) * dt) * dt ^ 2 / 12 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [wedmdDerivMatrix_apply_real, wedmdDiscreteDeriv_sampled_eq_compositeTrapezoidal]
  exact (intervalIntegral.abs_integral_sub_compositeTrapezoidal_le
    (mul_nonneg (Nat.cast_nonneg N) hdt) hN hg hg' hg'' hM).trans_eq
    (by field_simp [hN0]; ring)

private lemma trapezoid_sum_eq_interior_sum {V : Type*} [AddCommMonoid V]
    [Module ℝ V] (N : ℕ) (dt : ℝ) (φ : ℝ → ℝ) (v : Fin (N + 1) → V)
    (h0 : φ 0 = 0) (hN : φ ((N : ℝ) * dt) = 0) :
    (∑ j : Fin (N + 1), (dt * trapezoidWeight N j * φ ((j : ℝ) * dt)) • v j) =
      dt • ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
        (φ ((j : ℝ) * dt)) • v j := by
  rw [Finset.smul_sum,
    ← Finset.sum_subset (Finset.filter_subset (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N)
      Finset.univ)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [trapezoidWeight_eq_one_of_interior hj.2.1 hj.2.2, mul_one, mul_smul]
  · intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlt := j.isLt
    have hj_end : (j : ℕ) = 0 ∨ (j : ℕ) = N := by omega
    rcases hj_end with hj0 | hjN
    · simp [hj0, h0]
    · simp [hjN, hN]

/-- **Interior-grid Trapezoid Rule reduction for `wedmdDiscreteGram`.** When $\psi_k(0) = 0$ and
$\psi_k(N\,\delta t) = 0$, the endpoint $1/2$-weights drop out and the Trapezoid Rule sum reduces to
$\delta t \sum_{0 < j < N} \psi_k(j\,\delta t)\,\theta_l(y_j)$. -/
theorem wedmdDiscreteGram_apply_eq_interior_sum {E κ η 𝕜 : Type*} [RCLike 𝕜]
    (N : ℕ) (dt : ℝ) (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E)
    {k : κ} (h0 : ψ k 0 = 0) (hN : ψ k ((N : ℝ) * dt) = 0) (l : η) :
    wedmdDiscreteGram N dt ψ θ yData k l =
      dt • ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
        (ψ k ((j : ℝ) * dt)) • θ (yData j) l :=
  trapezoid_sum_eq_interior_sum N dt (ψ k) (fun j ↦ θ (yData j) l) h0 hN

/-- **Interior-grid Trapezoid Rule reduction for `wedmdDiscreteDeriv`.** When $\dot{\psi}_k(0) = 0$
and $\dot{\psi}_k(N\,\delta t) = 0$, the Trapezoid Rule sum reduces to
$\delta t \sum_{0 < j < N} \dot{\psi}_k(j\,\delta t)\,\theta_l(y_j)$. -/
theorem wedmdDiscreteDeriv_apply_eq_interior_sum {E κ η 𝕜 : Type*} [RCLike 𝕜]
    (N : ℕ) (dt : ℝ) (ψ : κ → ℝ → ℝ) (θ : E → η → 𝕜) (yData : Fin (N + 1) → E)
    {k : κ} (h0 : deriv (ψ k) 0 = 0) (hN : deriv (ψ k) ((N : ℝ) * dt) = 0) (l : η) :
    wedmdDiscreteDeriv N dt ψ θ yData k l =
      dt • ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
        (deriv (ψ k) ((j : ℝ) * dt)) • θ (yData j) l :=
  trapezoid_sum_eq_interior_sum N dt (deriv (ψ k)) (fun j ↦ θ (yData j) l) h0 hN

/-- When `tsupport (ψ k) ⊆ Ioo 0 (N * dt)` (closed support strictly inside $(0, N\,\delta t)$),
both $\psi_k$ and $\dot{\psi}_k$ vanish on neighborhoods of $0$ and $N\,\delta t$, so both
`wedmdDiscreteGram` and `wedmdDiscreteDeriv` reduce to interior sums. -/
theorem wedmdDiscreteGram_and_deriv_eq_interior_sum_of_tsupport_subset
    {E κ η 𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (dt : ℝ) (ψ : κ → ℝ → ℝ)
    (θ : E → η → 𝕜) (yData : Fin (N + 1) → E) {k : κ}
    (hsupp : tsupport (ψ k) ⊆ Ioo (0 : ℝ) ((N : ℝ) * dt)) (l : η) :
    wedmdDiscreteGram N dt ψ θ yData k l =
        dt • ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
          (ψ k ((j : ℝ) * dt)) • θ (yData j) l ∧
      wedmdDiscreteDeriv N dt ψ θ yData k l =
        dt • ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < N),
          (deriv (ψ k) ((j : ℝ) * dt)) • θ (yData j) l := by
  have h0_ev : ψ k =ᶠ[nhds (0 : ℝ)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hsupp h).1.false
  have hN_ev : ψ k =ᶠ[nhds ((N : ℝ) * dt)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hsupp h).2.false
  have hd0 : deriv (ψ k) 0 = 0 := by simp [h0_ev.deriv_eq]
  have hdN : deriv (ψ k) ((N : ℝ) * dt) = 0 := by simp [hN_ev.deriv_eq]
  exact ⟨wedmdDiscreteGram_apply_eq_interior_sum N dt ψ θ yData h0_ev.eq_of_nhds hN_ev.eq_of_nhds l,
    wedmdDiscreteDeriv_apply_eq_interior_sum N dt ψ θ yData hd0 hdN l⟩

end TrapezoidDiscretization

end Papers.arxiv_2607_25950
